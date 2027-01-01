module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0145

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketSources

/-! # Public words and private one-copy site strings in a cell packet

The public shape lists local boxes by ordinal. The initial wiring, relative bit numbers
and row tables of an original site are encoded only in its delivered string. A private
length header delimits the payload within the common public reservation. Repetitions
refer to the ordinal through `Record.box` and do not duplicate the string.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open BorderVNP.RoutingISA.CellPacket
open BorderVNP.RoutingISA.CellPacketEncode (packet)
open BorderVNP.CellMacro.Generator (records records_append)

private theorem frame_append (xs ys : List ℕ) : packet (xs ++ ys) = packet xs ++ packet ys := by
  simp only [packet, List.map_append, records_append]

/-- All relative wire numbers and tables in one original site, including the factor count. -/
def boxBody (fs : List Factor) : List Bool := packet (fieldList factor fs)

/-- A private site string begins with its true payload length in a fixed-width word.
Its tail is zero-filled to the public description width when read by `siteString`. -/
def siteData (width : ℕ) (fs : List Factor) : List Bool :=
  List.ofFn (fun i : Fin width => (boxBody fs).length.testBit i.val) ++ boxBody fs

/-- Original private string at the width reserved by the delivery directory. -/
def siteString {description : ℕ} (width : ℕ) (fs : List Factor) (b : Fin description) : Bool :=
  ((siteData width fs)[b.val]?).getD false

/-- Meaningful box bytes in the delivered reservation. A separate tally list may use
the rest of that reservation. -/
def Delivered {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor) : Prop :=
  ∀ b : Fin description, b.val < (siteData width fs).length → mem (slot + b.val) = (siteString width fs b).toNat

/-- The native opaque chunk reads its header and unpadded body from the delivered site.
No public descriptor exposes the used length. -/
theorem box_stored {description : ℕ} (mem : ℕ → ℕ) (slot width : ℕ) (fs : List Factor)
    (sent : Delivered (description := description) mem slot width fs)
    (room : width + (boxBody fs).length ≤ description) (fits : (boxBody fs).length < 2^width) :
    (Chunk.box slot width (boxBody fs)).Stored mem := by
  refine ⟨fits, fun i => ?_, fun i => ?_⟩
  · have h := sent ⟨i.val,by have := i.isLt; omega⟩ (by simp [siteData]; have := i.isLt; omega)
    simpa [siteString,siteData,List.getElem?_append_left, i.isLt] using h
  · have h := sent ⟨width+i.val,by have := i.isLt; omega⟩ (by simp [siteData])
    simpa [siteString,siteData,List.getElem?_append_right, i.isLt,Nat.add_assoc] using h

/-- Public blocks include shape words, profile records and any fixed crossing boxes.
An original bottom box is named only by its private-delivery key. -/
inductive Part (Site : Type) where
  | publicWords (xs : List ℕ)
  | original (site : Site)

/-- Words specified by geometry, excluding the contents of original site boxes. -/
def Part.publicBuffer {Site : Type} : Part Site → List ℕ
  | .publicWords xs => xs
  | .original _ => []

/-- The expected encoded stream of a single part. -/
def Part.denote {Site : Type} (fs : Site → List Factor) : Part Site → List Bool
  | .publicWords xs => packet xs
  | .original j => boxBody (fs j)

/-- Native chunks in final stream order. Only public groups consume addresses from the
public word buffer. Every original box descriptor uses the common header width. -/
def chunks {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor) :
    ℕ → List (Part Site) → List Chunk
  | _, [] => []
  | a, .publicWords xs :: ps => .words a xs :: chunks slot width fs (a + xs.length) ps
  | a, .original j :: ps => .box (slot j) width (boxBody (fs j)) :: chunks slot width fs a ps

/-- Changing arbitrary private wiring or table data does not alter any word of the
public descriptor array. -/
theorem descriptors_private {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs gs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    descriptors (chunks slot width fs base parts) = descriptors (chunks slot width gs base parts) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks, descriptors,List.flatMap_cons,Chunk.descriptor] at ih ⊢ <;> rw [ih]

/-- Each source meets the actual native reader's memory precondition. The required
inputs are a packed public word buffer and per-site delivery at its original slot. -/
theorem chunks_stored {Site : Type} {description : ℕ} (mem : ℕ → ℕ) (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (sent : ∀ j, Part.original j ∈ parts → Delivered (description := description) mem (slot j) width (fs j))
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description)
    (fits : ∀ j, (boxBody (fs j)).length < 2^width)
    (pub : WordsAt mem base (parts.flatMap Part.publicBuffer)) :
    ∀ c ∈ chunks slot width fs base parts, c.Stored mem := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons p ps ih =>
    intro c hc
    cases p with
    | publicWords xs =>
      change WordsAt mem base (xs ++ ps.flatMap Part.publicBuffer) at pub
      rcases List.mem_cons.mp hc with rfl | h
      · exact pub.left
      · exact ih _ (fun j hj => sent j (List.mem_cons_of_mem _ hj)) pub.right _ h
    | original j =>
      rcases List.mem_cons.mp hc with rfl | h
      · exact box_stored mem _ _ _ (sent j List.mem_cons_self) (room j) (fits j)
      · exact ih _ (fun k hk => sent k (List.mem_cons_of_mem _ hk)) pub _ h

private theorem chunks_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ) :
    (chunks slot width fs base parts).flatMap Chunk.bits = parts.flatMap (Part.denote fs) := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp only [chunks,List.flatMap_cons,Chunk.bits,Part.denote,ih]

/-- A box ordinal denotes either a fixed public crossing box or an original site box. -/
abbrev Box (Site : Type) := List Factor ⊕ Site

/-- Resolve a box ordinal to its one-copy factors. -/
def factors {Site : Type} (fs : Site → List Factor) : Box Site → List Factor := Sum.elim id fs

/-- Public words for a fixed box, or one opaque slice for an original site. -/
def boxPart {Site : Type} : Box Site → Part Site
  | .inl fs => .publicWords (fieldList factor fs)
  | .inr j => .original j

/-- The cell's canonical ordered chunk schedule. Box IDs in `rows` refer to indices
in `boxes`, independently of the processor or source-slot numbering. -/
def plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) : List (Part Site) :=
  .publicWords [privateWires,boxes.length] :: boxes.map boxPart ++
    [.publicWords (fieldList record rows ++ fieldList vector reports)]

private theorem box_parts {Site : Type} (fs : Site → List Factor) (boxes : List (Box Site)) :
    (boxes.map boxPart).flatMap (Part.denote fs) =
      packet ((boxes.map (factors fs)).flatMap (fieldList factor)) := by
  induction boxes with
  | nil => rfl
  | cons b bs ih => cases b <;> simp [boxPart,factors,Part.denote,boxBody,frame_append,ih]

/-- The physical assembly yields exactly the bit input of `CellSparse.Packet`, including
private local relative indices, public repeat counts, and multiplicity-bit addresses. -/
theorem packet_bits {Site : Type} (slot : Site → ℕ) (width : ℕ)
    (fs : Site → List Factor) (privateWires : ℕ) (boxes : List (Box Site)) (rows : List Record)
    (reports : List (List ℕ)) (base : ℕ) :
    (chunks slot width fs base (plan privateWires boxes rows reports)).flatMap Chunk.bits =
      bits ⟨boxes.map (factors fs),rows,reports⟩ privateWires := by
  rw [chunks_bits]
  simp only [plan, List.flatMap_cons, List.flatMap_append, List.flatMap_nil, List.append_nil,
    Part.denote, box_parts, bits, words, List.cons_append, List.nil_append, List.length_map, fieldList]
  change packet [_,_] ++ (_ ++ _) = packet _
  simp only [← frame_append, List.cons_append, List.nil_append, List.append_assoc]

/-- Original private IDs in the schedule, in order. -/
def privateKeys {Site : Type} (parts : List (Part Site)) : List Site :=
  parts.filterMap fun | .original j => some j | .publicWords _ => none

/-- Each original site entry appears once per box ordinal regardless of how many rows
and copies refer to that ordinal. -/
theorem privateKeys_plan {Site : Type} (privateWires : ℕ) (boxes : List (Box Site))
    (rows : List Record) (reports : List (List ℕ)) :
    privateKeys (plan privateWires boxes rows reports) = boxes.filterMap Sum.getRight? := by
  simp only [privateKeys, plan, List.filterMap_cons, List.filterMap_append, List.filterMap_map,
    List.filterMap_nil, List.append_nil]
  congr 1
  funext b; cases b <;> rfl

/-- Public slot order assigns every original site of the cell one box ordinal. -/
def cellSites (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell : ℕ) : List (Fin entries) :=
  (List.finRange entries).filter fun j => decide ((placed j.val).1 = cell)

/-- The bottom bundles' site directory never requests a private site twice. -/
theorem privateKeys_once (entries : ℕ) (placed : ℕ → ℕ × ℕ) (cell privateWires : ℕ)
    (paid : List (List Factor)) (rows : List Record) (reports : List (List ℕ)) :
    (privateKeys (plan privateWires (paid.map Sum.inl ++ (cellSites entries placed cell).map Sum.inr)
      rows reports)).Nodup := by
  rw [privateKeys_plan]
  simp [List.filterMap_map, Function.comp_def, Sum.getRight?,cellSites]
  exact (List.nodup_finRange entries).filter _

/-- Sparse reader work charged to each public word block and once per original site.
The box term uses the padded description cap, independent of all repeat counts. -/
theorem chunks_work_le {Site : Type} (slot : Site → ℕ) (width description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, width + (boxBody (fs j)).length ≤ description) :
    ((chunks slot width fs base parts).map (Chunk.work w)).sum ≤
      (parts.map (fun | .publicWords xs => 60*(xs.length+1)*(w+1)
                      | .original _ => 60*(description+1))).sum := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih =>
    cases p with
    | publicWords xs => exact Nat.add_le_add_left (ih _) _
    | original j => exact Nat.add_le_add (Nat.mul_le_mul_left 60 (Nat.succ_le_succ (room j))) (ih _)

/-- A public cap on the original bodies gives a single common header and padded
description width, chosen independently of the private wiring. -/
theorem siteData_room (fs : List Factor) (cap : ℕ) (bounded : (boxBody fs).length ≤ cap) :
    (siteData cap.size fs).length ≤ cap.size + cap ∧ (boxBody fs).length < 2^cap.size := by
  exact ⟨by simpa [siteData] using bounded,bounded.trans_lt (Nat.lt_size_self cap)⟩

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankEmit

/-! # Joint word output of the complete fixed seed-bank packet collection

One frame prepares the shared arithmetic, then emits each site's tagged record
sequence. The gate budget is linear in the seed count, quadratic in word width,
and independent of the matched multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open CellSparse Word Crossing Shortening.StaticRows ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m) (first : Fin D × Bool)

/-- One actual packet word of one fixed seed site. -/
noncomputable abbrev Output := Σ v : TemplateSite e, Fin (BankPacket.tape (rows e first v)).length

/-- Arithmetic expression for an emitted packet word. -/
noncomputable def expr (z : Output e first) : WidthExpr (Operands e z.1) :=
  (BankPacket.tape (rows e first z.1))[z.2]

/-- Number of arithmetic expression nodes of the final serialization phase. -/
noncomputable def nodes := ∑ z : Output e first, (expr e first z).nodes

/-- The actual merged-ID, relocated records of a single seed site at these public fields. -/
noncomputable def emitted (raw : Raw e → ℕ) (v : TemplateSite e) : List Record :=
  (rows e first v).map (BankPacket.RecordCode.read (fun i => word e raw (pin e v i)))

/-- The tagged numerical word is exactly its word in the serialized sparse record list. -/
theorem expr_packet (raw : Raw e → ℕ) (z : Output e first) :
    (expr e first z).eval (fun i => word e raw (pin e z.1 i)) =
      (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  unfold emitted
  rw [← BankPacket.tape_eval]
  simp [expr]

/-- One shared Boolean circuit produces every flat tagged packet word at every
paid seed site. The input consists of the matched size and guessed histogram
together with the earlier pass's concrete address columns. -/
theorem exists_packetFrame {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Output e first × Fin w),
      f.size ≤ source.size + 3 + Fintype.card S *
        ((BankCircuit.headerNodes D e.count m + PaidBox.nodeBound e + nodes e first) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun i => value (fun j => source.eval x (s,i,j))
        Fits e w raw → ∀ z : Output e first,
          (expr e first z).Fits w (fun i => word e raw (pin e z.1 i)) →
          value (fun j => f.eval x (s,z,j)) =
            (Packet.fieldList Packet.record (emitted e first raw z.1))[z.2.val]?.getD 0 := by
  classical
  obtain ⟨pre,hpre,pe⟩ := exists_prepare e w source
  let leaf (t : S × Output e first) := ((expr e first t.2).frame w).subst
    (Frame.initial (fun i : Operands e t.2.1 × Fin w => (t.1,pin e t.2.1 i.1,i.2)))
  obtain ⟨joint,hj,he⟩ := Crossing.exists_parallelFrames leaf
  let select (i : S × Output e first × Fin w) : Σ _ : S × Output e first, Fin w := ⟨(i.1,i.2.1),i.2.2⟩
  refine ⟨(joint.select select).subst pre, ?_, ?_⟩
  · have hl (t : S × Output e first) : (leaf t).size ≤ (expr e first t.2).nodes * (100*(w+1)^2) := by
      simp only [leaf,Frame.subst_size,Frame.initial_size,zero_add]
      exact (expr e first t.2).frame_size w
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
    have htotal : (∑ i : S × Output e first, (expr e first i.2).nodes * (100*(w+1)^2)) =
        Fintype.card S * (nodes e first * (100*(w+1)^2)) := by
      simp only [Fintype.sum_prod_type,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Nat.cast_id,
        nodes,← Finset.sum_mul,Nat.mul_assoc]
    rw [htotal] at hsum
    simp only [Frame.subst_size,Frame.select_size,Nat.add_mul,Nat.mul_add] at hpre ⊢
    omega
  · intro x s raw hfit z hword
    let input := fun i : Operands e z.1 × Fin w => pre.eval x (s,pin e z.1 i.1,i.2)
    have hinput : (fun i => value (fun j => input (i,j))) = (fun i => word e raw (pin e z.1 i)) :=
      funext fun i => pe x s hfit (pin e z.1 i)
    have hvalue : (fun j => ((joint.select select).subst pre).eval x (s,z,j)) =
        ((expr e first z).frame w).eval input := by
      funext j
      simp [select,he,leaf,input]
      congr 1
      funext k
      simp
    have hsafe : (expr e first z).Fits w (fun i => value (fun j => input (i,j))) := hinput.symm ▸ hword
    rw [hvalue,(expr e first z).frame_value w input hsafe,hinput,expr_packet]

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankReferences

/-! # Physical site and cable addresses of the seed packet operands

Selectors and feeders refer to the fixed bank rectangles of the actual sewn
network. An internal paid-site bundle is either one of its one-copy edges or
an attached terminal feeder. The same static endpoint choice works on every
histogram branch, including self-loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Shortening Shortening.StaticRows Shortening.CombiningStep
open ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private noncomputable def paidReference (a : Fin e.count) (v : (e.net a).Site) :
    PaidBox.Bundle (e.net a) v → Option (TemplateEdge e × Bool)
  | .inl z => some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v))
  | .inr u => some (.inr (.inl (a,u.val)),false)

/-- Canonical cable and end required by one physical site input. False selects
the destination end, true the source. Unused rectangular pins carry zero. -/
noncomputable def reference : (v : TemplateSite e) → Bases e v → Option (TemplateEdge e × Bool)
  | .inl _, .inl u => some (.inl u,true)
  | .inl _, .inr _ => none
  | .inr (.inl u), .inr (.inl _) => some (.inl u,false)
  | .inr (.inl u), .inr (.inr (.inr a)) => some (.inr (.inl (a,u)),true)
  | .inr (.inl _), _ => none
  | .inr (.inr ⟨a,v⟩), r =>
    paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r)

/-- Every physical reference picks an actual endpoint at its own template site. -/
theorem reference_at (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    (if source then templateSrc e u else templateDst e u) = v := by
  rcases v with o | z | ⟨a,v⟩
  · rcases o with ⟨⟩
    rcases r with s | r
    · cases h; rfl
    · cases h
  · rcases r with s | (_ | _ | t)
    · cases h
    · cases h; rfl
    · cases h
    · cases h; rfl
  · change paidReference e a v ((Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r) = _ at h
    generalize hz : (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r = z at h
    cases z with
    | inl z =>
      change some (.inr (.inr ⟨a,z.val⟩),decide ((e.net a).src z.val = v)) = some (u,source) at h
      cases h
      by_cases hs : (e.net a).src z.val = v
      · simp [hs,templateSrc]
      · have hd := z.property.resolve_left hs
        simp [hs,hd,templateDst]
    | inr z =>
      change some (.inr (.inl (a,z.val)),false) = some (u,source) at h
      cases h
      simp [templateDst,z.property]

/-- Absolute site slot in the bank rectangle, independent of the input pack. -/
noncomputable def siteSlot {n : ℕ} (old : ℕ) (seed : Fin n) (v : TemplateSite e) :
    Fin (siteCapacity e old n) :=
  finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateSite e) v)))

/-- Absolute edge slot after the two hook rectangles and the retained-band rectangle. -/
noncomputable def edgeSlot {n : ℕ} (old : ℕ) (seed : Fin n) (u : TemplateEdge e) :
    Fin (edgeCapacity e old n) :=
  finSumFinEquiv (.inr (finSumFinEquiv (.inr (finProdFinEquiv (seed,Fintype.equivFin (TemplateEdge e) u)))))

/-- The slot read by the public address pass is exactly the seed site's actual stable row. -/
theorem siteSlot_actual {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} {s n : ℕ} (old : p.layout.Site ↪ Fin s) (seed : A ↪ Fin n)
    (a : A) (v : TemplateSite e) : siteSlot e s (seed a) v = siteRows e p old seed (.inr ⟨a,v⟩) := rfl

/-- The slot queried for a selector, feeder or internal cable is its true physical
row in every branch, regardless of the count vector. -/
theorem edgeSlot_actual [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {k n : ℕ} (old : p.layout.Edge ↪ Fin k) (seed : A ↪ Fin n) (a : A) (u : TemplateEdge e) :
    edgeSlot e k (seed a) u = outputRows e p bin perm positive first q old seed (.inr (.inr ⟨a,u⟩)) := rfl

/-- The actual owner site of the selected end of the sewn edge. -/
theorem reference_site [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (a : A) (v : TemplateSite e) (r : Bases e v) (u : TemplateEdge e) (source : Bool)
    (h : reference e v r = some (u,source)) :
    let L := (output e p bin perm positive first q).layout
    let edge : L.Edge := .inr (.inr ⟨a,u⟩)
    (if source then L.src edge else L.dst edge) = .inr ⟨a,v⟩ := by
  have he := reference_at e v r u source h
  have hf := bank_fields e p bin perm positive first q a u
  cases source
  · change templateDst e u = v at he
    exact hf.2.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)
  · change templateSrc e u = v at he
    exact hf.1.trans (congrArg (fun z => (Sum.inr ⟨a,z⟩ : SiteShape e p A)) he)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedDense

/-! # Inherited site words in public sparse and dense cable order

The old private table uses its own cable addresses. Relabeling a cable in the
public array or compacting the occupied rows pulls back each original bit
with its original lane ordinal. Virtual rows have no lanes and introduce no
extra input or observation. The same formula holds for tagged and field tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep Shortening.SeedIntervals DirectoryCircuit
open Diagonal.CellEntries
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
  (rows : N.Edge ↪ Fin M) (dummy : Fin M → N.Site)

/-- Pull the site-local input words on a public cable array back to the live
old incidents and their actual bit indices. No virtual array entry is read. -/
noncomputable def liveWords (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) : Bool :=
  w ⟨Names.slot N rows z.val, z.property.imp (fun h => (Names.src_slot N rows dummy z.val).trans h)
    (fun h => (Names.dst_slot N rows dummy z.val).trans h)⟩
    (Fin.cast (Names.width_slot N rows dummy z.val).symm k)

/-- Exact old row of a named physical array, pointwise before any private contraction. -/
theorem named_table {R : Type*} (t : N.Tables R) (v : N.Site)
    (w : ∀ z : Incident (Names.layout N rows dummy) v, Fin ((Names.layout N rows dummy).width z.val) → Bool)
    (port : ∀ u : {u : P // N.attach u = v}, Fin (bits u.val) → Bool) :
    Names.tables N rows dummy t v w port = t v (liveWords N rows dummy v w) port := rfl

/-- Unoccupied virtual rows contribute no bit to any old site. -/
theorem no_virtual_input (r : Fin M) (hr : r ∉ Set.range rows) :
    IsEmpty (Fin ((Names.layout N rows dummy).width (Names.rowSlot r))) := by
  rw [(Names.unused_row N rows dummy r hr).2.2]
  infer_instance

variable {K : Type*} [Field K] {m : ℕ} [NeZero D] (e : PaidIdentity K D m) (p : Pack D P bits K)
    (slot : p.layout.Edge ↪ Fin M) {A : Type} [Fintype A]
    (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool)

private noncomputable abbrev dense := densePack p slot
private noncomputable abbrev which := CutCircuit.denseBin p.layout slot bin
private noncomputable abbrev orient := positive ∘ (Names.denseSlot p.layout slot).symm

variable (q : Counts e (dense p slot) (which p slot bin) perm)

private noncomputable abbrev next := output e (dense p slot) (which p slot bin) perm (orient p slot positive) first q

/-- The reconstructed input of the original site after the actual dense-save,
band split, cut and simultaneous profile insertion. -/
noncomputable def denseOldWords (y : (next e p slot bin perm positive first q).layout.Assignment)
    (v : p.layout.Site) : ∀ z : Incident p.layout v, Fin (p.layout.width z.val) → Bool :=
  liveWords p.layout (Names.denseRank p.layout slot).toEmbedding
    (fun k => p.layout.src ((Names.denseRank p.layout slot).symm k)) v
    (oldWireWords e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y v)

/-- The dense successor reads the original field table once at these old words
and at the original external port words, on every assignment. -/
theorem dense_old_read (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let out := next e p slot bin perm positive first q
    out.layout.read out.table y x (.inl v) =
      p.table v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_table_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q y x v

/-- Arbitrary original tagged rows survive dense-save and the actual tagged
combining round with their old internal and external input ordinals. -/
theorem dense_tagged_read {Param Gadget : Type*} (tags : p.layout.Tables (Entry Param Gadget))
    (position : e.Entry → Gadget) (y : (next e p slot bin perm positive first q).layout.Assignment)
    (x : Ports bits) (v : p.layout.Site) :
    let src : Pack D P bits (Entry Param Gadget) := densePack ⟨p.layout,tags⟩ slot
    let out := roundTags src (which p slot bin) perm e position (orient p slot positive) first q
    out.layout.read out.table y x (.inl v) =
      tags v (denseOldWords e p slot bin perm positive first q y v) (oldPortWords p x v) :=
  old_tagged_read e (dense p slot) (which p slot bin) perm (orient p slot positive) first q
    (densePack (⟨p.layout,tags⟩ : Pack D P bits (Entry Param Gadget)) slot).table position y x v

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeBatch

/-!
# Parallel site reconstruction on stable public row numbers

All retained sites of a copy read the very same selected motion and deck
translation. All inserted sites of a seed read the same bin and output tile.
A bank-site tag is hardwired by its row in the seed's fixed bank rectangle.
The batch uses one depth-polynomial gate allowance for each reserved site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Catalog Epoch Crossing Cover Cover.AddressCircuit BorderVNP.StackFrame RationalHitting
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {I : Type*} [Fintype I] {q D m : ℕ} {K : Type*} [Field K]

/-- Shared per-copy fields, retained per-site fields and shared per-seed fields. -/
abbrev BatchPorts (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d copies sites seeds : ℕ) :=
  (Fin copies × (Fin p.moves ⊕ ProductSlots q (d+2*p.depth))) ⊕
  (Fin sites × (↥S ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) ⊕
  (Fin seeds × (Fin p.bins ⊕ ProductSlots q (d+2*p.depth)))

/-- Numbering used by the packed site rows, including padding and all fixed bank sites. -/
noncomputable def siteOrdinal (e : PaidIdentity K D m) (sites seeds : ℕ) :
    Fin sites ⊕ (Fin seeds × BankSite e) ≃ Fin (StaticRows.siteCapacity e sites seeds) :=
  (Equiv.sumCongr (Equiv.refl _) ((Equiv.prodCongr (Equiv.refl _)
    (Fintype.equivFin (BankSite e))).trans finProdFinEquiv)).trans finSumFinEquiv

/-- Wiring of one old site. Its selected candidate and shift are shared with
all other sites whose stable numbers belong to the same copy. -/
def oldPin (q : ℕ) (p : Pattern I D) (S : Finset (HyperbolicHost I)) (d : ℕ)
    {copies sites seeds : ℕ} (home : Fin sites → Fin copies) (r : Fin sites) :
    Fin p.moves ⊕ (↥S ⊕ (ProductSlots q (d+2*p.depth) ⊕ ProductSlots q (d+2*p.depth+2*p.depth))) →
      BatchPorts q p S d copies sites seeds
  | .inl n => .inl (home r,.inl n)
  | .inr (.inl t) => .inr (.inl (r,.inl t))
  | .inr (.inr (.inl s)) => .inl (home r,.inr s)
  | .inr (.inr (.inr s)) => .inr (.inl (r,.inr s))

/-- Read the seed bin and tile and form the joint bin/site tag of this bank row. -/
noncomputable def bankRead (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    Frame (BatchPorts q p S d copies sites seeds) ((Fin p.bins × BankSite e) ⊕ ProductSlots q (d+2*p.depth)) :=
  (Frame.initial id).step fun j => match j with
    | .inl (k,u) => if u=v then .input (.inr (.inr (a,.inl k))) else .const false
    | .inr s => .input (.inr (.inr (a,.inr s)))

private theorem bankRead_size (q : ℕ) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds) (v : BankSite e) :
    (bankRead q p e S d copies sites a v).size ≤ p.bins*Fintype.card (BankSite e) + 90*q*(d+2*p.depth+1) := by
  unfold bankRead
  apply (Frame.step_size_le _ _ 1 ?_).trans_eq
  · simp [ProductSlots,Slots,OAI.Computability.BorderVNP.Cover.AddressCircuit.width]; ring
  · rintro (⟨k,u⟩ | s)
    · by_cases h : u=v <;> simp [h,Expr.size]
    · rfl

/-- Correctness of the hardwired bank-site tag requires only the seed bin and its tile. -/
theorem bankRead_eval (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d copies sites : ℕ) {seeds : ℕ} (a : Fin seeds)
    (v : BankSite e) (z : BatchPorts q p S d copies sites seeds → Bool)
    (k : Fin p.bins) (shift : I → gamma 1)
    (hz : ∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) :
    (bankRead q p e S d copies sites a v).eval z =
      Sum.elim (fun u => decide (u=(k,v))) (productWires _ fun i => (shift (enum i) : Deck _)) := by
  funext j
  rcases j with ⟨h,u⟩ | s
  · by_cases he : u=v
    · subst u
      simp [bankRead,Expr.eval,hz]
    · simp [bankRead,he,Expr.eval]
  · simp [bankRead,Expr.eval,hz]

/-- Physical output of any occupied site row. Each premise describes just the
fields read by this row, so arbitrary padding rows never require catalog data. -/
structure BatchRows (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) (d : ℕ) {copies sites seeds : ℕ} (home : Fin sites → Fin copies)
    (f : Frame (BatchPorts q p S d copies sites seeds) (Fin (StaticRows.siteCapacity e sites seeds) ×
      (ProductSlots q (d+2*p.depth) ⊕ ↥(p.nextSites e S)))) : Prop where
  /-- Semantics at an occupied retained row. -/
  old : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) r n shift x (hx : normalize x ∈ S),
    z ∘ oldPin q p S d home r = Sum.elim (fun u => decide (u=n)) (siteInput enum S _ _ shift x hx) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inl r),j) =
        Sum.elim (tileWord enum _ (moved p n shift x)) (fun t => decide (t = movedIndex p e S n shift x hx)) j
  /-- Semantics at an occupied seed rectangle. -/
  bank : ∀ (z : BatchPorts q p S d copies sites seeds → Bool) a v k (shift : I → gamma 1),
    (∀ s, z (.inr (.inr (a,s))) = Sum.elim (fun u => decide (u=k))
      (productWires _ fun i => (shift (enum i) : Deck _)) s) →
      ∀ j, f.eval z (siteOrdinal e sites seeds (.inr (a,v)),j) =
        Sum.elim (tileWord enum _ (translatePoint shift (bankPoint p e (k,v))))
          (fun t => decide (t = bankIndex p e S (k,v))) j

set_option maxHeartbeats 1200000 in
/-- The gate bound is linear in the number of reserved sites times a fixed
polynomial in the cover depth. There is no multiplicative bit-width or tile-count scan. -/
theorem batchRow_frames (enum : Fin q ≃ I) (p : Pattern I D) (e : PaidIdentity K D m)
    (S : Finset (HyperbolicHost I)) :
    ∃ C k : ℕ, ∀ d : ℕ, 1 ≤ d → ∀ (copies sites seeds : ℕ) (home : Fin sites → Fin copies),
      ∃ f, BatchRows enum p e S d (seeds := seeds) home f ∧
        f.size ≤ (1 + StaticRows.siteCapacity e sites seeds) * C * (d+1)^k := by
  obtain ⟨M,u,hM⟩ := motionRow_frames enum p e S
  obtain ⟨B,v,hB⟩ := bankRow_frames enum p e S
  let l : TimeBound := TimeBound.variable + .const (2*p.depth)
  let bound : TimeBound := 1 + .const M * TimeBound.variable^u + .const (p.bins*Fintype.card (BankSite e)) +
    .const (90*q)*l + .const B*l^v
  obtain ⟨C,k,hC,_,hc⟩ := bound.growth
  refine ⟨C,k,?_⟩
  intro d hd copies sites seeds home
  let o := d+2*p.depth
  obtain ⟨old,hold,hs⟩ := hM d hd
  obtain ⟨bank,hbank,ht⟩ := hB o (by dsimp [o]; omega)
  let Row := Fin sites ⊕ (Fin seeds × BankSite e)
  let Y := ProductSlots q o ⊕ ↥(p.nextSites e S)
  let lane : Row → Frame (BatchPorts q p S d copies sites seeds) Y := Sum.elim
    (fun r => old.subst (Frame.initial (oldPin q p S d home r)))
    (fun a => bank.subst (bankRead q p e S d copies sites a.1 a.2))
  obtain ⟨out,hout,he⟩ := exists_parallelFrames (out := fun _ : Row => Y) lane
  refine ⟨out.select (fun j => ⟨(siteOrdinal e sites seeds).symm j.1,j.2⟩),⟨?_,?_⟩,?_⟩
  · intro z r n shift x hx hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (old.subst (Frame.initial (oldPin q p S d home r))).eval z j = _
    have read : (Frame.initial (oldPin q p S d home r)).eval z = z ∘ oldPin q p S d home r :=
      funext (Frame.initial_eval _ _)
    rw [Frame.subst_eval,read,hz]
    exact congrFun (hold n shift x hx) j
  · intro z a v k shift hz j
    rw [Frame.select_eval,Equiv.symm_apply_apply,he]
    change (bank.subst (bankRead q p e S d copies sites a v)).eval z j = _
    rw [Frame.subst_eval,bankRead_eval enum p e S d copies sites a v z k shift hz]
    exact congrFun (hbank (k,v) shift) j
  · have hl : l.eval (d+1) = o+1 := by simp [l,o]; omega
    have hb := hc (d+1) (by omega)
    simp only [bound,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_pow,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,hl] at hb
    have hlane (r : Row) : (lane r).size ≤ C*(d+1)^k := by
      rcases r with r | ⟨a,v⟩
      · change (old.subst (Frame.initial _)).size ≤ _
        rw [Frame.subst_size,Frame.initial_size,zero_add]
        omega
      · change (bank.subst (bankRead q p e S d copies sites a v)).size ≤ _
        rw [Frame.subst_size]
        have h := bankRead_size q p e S d copies sites a v
        change _ ≤ p.bins*Fintype.card (BankSite e) + 90*q*(o+1) at h
        omega
    have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hlane i)
    have hcard : Fintype.card Row = StaticRows.siteCapacity e sites seeds :=
      (Fintype.card_congr (siteOrdinal e sites seeds)).trans (Fintype.card_fin _)
    simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcard] at hsum
    have hone : 1 ≤ C*(d+1)^k := Nat.one_le_iff_ne_zero.mpr (mul_ne_zero hC.ne' (pow_ne_zero _ (by omega)))
    rw [Frame.select_size,add_mul,one_mul,Nat.add_mul,Nat.mul_assoc]
    exact hout.trans (Nat.add_le_add hone hsum)

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueReaderRates

/-!
# A uniform resource bound for the residue reader

The input dimensions and logarithmic widths may vary with the branch, the
characteristic and the field. Maximizing over the finite box of such
parameters turns the individual polynomial estimates into one global
polynomial that serves all readers. The public board takes two padded pins
and unsigned parameter and gadget tallies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open VPVNP ResidueEntryBudget ResidueIndex DiagonalResidueRAM

/-- Numerical inputs to the board reader. The nine small inputs are the chart
dimension, chart gate count, gadget count, multiplicity width, padded pin width,
tally width, two finite-field ranks, and native word width. The five possibly
large inputs are the characteristic, extraction power, radius, interpolation
interval and interpolation field cardinality. -/
structure ReaderSizes where
  /-- Number of affine branch coordinates and chart equations. -/
  h : ℕ
  /-- Gate bound for each cleared equation. -/
  chartSize : ℕ
  /-- Number of entries in the multiplicative coefficient table. -/
  labels : ℕ
  /-- Binary exponent width for a coefficient-table entry. -/
  multiplicity : ℕ
  /-- Bits in one field of a padded row or column address. -/
  pin : ℕ
  /-- Binary width of a received unsigned team tally. -/
  tally : ℕ
  /-- Prime-field dimension of the branch constants. -/
  groundRank : ℕ
  /-- Prime-field dimension of the interpolation extension. -/
  gridRank : ℕ
  /-- Word width of the native advice loader. -/
  word : ℕ
  /-- Prime characteristic of the finite fields. -/
  p : ℕ
  /-- Selected Cartier extraction power. -/
  q : ℕ
  /-- Radius of the signed Laurent test box. -/
  H : ℕ
  /-- Degree interval of the powered chart product. -/
  width : ℕ
  /-- Cardinality of the interpolation field. -/
  gridCard : ℕ

/-- Named query wires of the shared residue matrix verifier. -/
def ReaderSizes.namedBits (x : ReaderSizes) :=
  queryWidth (x.h+1) (workWidth x.q x.H x.width) x.groundRank x.labels x.multiplicity

/-- Independent binary guesses of the finite grid and threshold counter. -/
def ReaderSizes.guessBits (x : ReaderSizes) :=
  guessWidth (x.h+1) x.gridRank (Nat.clog 2 x.p+1) (Nat.clog 2 x.p)

/-- Actual board addresses for the two pins and the serialized tally words. -/
def ReaderSizes.publicBits (x : ReaderSizes) :=
  2*((x.h+2)*x.pin)+(x.h+x.labels)*x.tally

/-- Gate bound for the native board, including its input decoder. -/
def ReaderSizes.boardGates (x : ReaderSizes) :=
  let h := x.h+1
  let idx := workWidth x.q x.H x.width
  let dag := gadgetBudget x.h h x.chartSize (x.q-1).size (x.gridCard-1-1).size idx x.labels x.multiplicity
  let gates := jointBudget h idx x.groundRank x.gridRank (Nat.clog 2 x.p+1) x.labels x.multiplicity dag
  boardBudget x.h idx x.groundRank x.multiplicity x.pin (x.namedBits+x.guessBits) gates

/-- Public board inputs, private guesses, actual gates, packed literal bits
and native time, charged together for a circuit with k gates. -/
def ReaderSizes.stagedCharge (x : ReaderSizes) (k : ℕ) :=
  let advice := (6+3*k+x.publicBits)*x.word
  let time := 128*(x.publicBits+x.guessBits+k+x.word+1)^2
  x.namedBits+x.guessBits+k+x.publicBits+advice+time

/-- Full worst-case cost for a single physical matrix-entry program. -/
def readerCharge (x : ReaderSizes) := x.stagedCharge x.boardGates

theorem stagedCharge_le {x : ReaderSizes} {k : ℕ} (hk : k ≤ x.boardGates) :
    x.stagedCharge k ≤ readerCharge x := by
  dsimp only [readerCharge, ReaderSizes.stagedCharge]
  gcongr

private abbrev InputBox (M : ℕ) := (Fin 9 → Fin (M+1)) × (Fin 5 → Fin (2^M+1))

private def sizesOfBox {M : ℕ} (x : InputBox M) : ReaderSizes :=
  ⟨x.1 0,x.1 1,x.1 2,x.1 3,x.1 4,x.1 5,x.1 6,x.1 7,x.1 8,x.2 0,x.2 1,x.2 2,x.2 3,x.2 4⟩

private theorem pred_bits_le {n M : ℕ} (h : n ≤ 2^M) : (n-1).size ≤ M := by
  apply Nat.size_le.mpr
  have := pow_pos (by decide : 0 < 2) M
  omega

private theorem boxCharge_polynomial (f : ∀ n, InputBox n) :
    PolynomiallyBounded (fun n => readerCharge (sizesOfBox (f n))) := by
  let small (j : Fin 9) (n : ℕ) := ((f n).1 j).val
  let large (j : Fin 5) (n : ℕ) := ((f n).2 j).val
  have sm (j) : PolynomiallyBounded (small j) := PolynomiallyBounded.id.of_le
    (fun n => Nat.le_of_lt_succ ((f n).1 j).isLt)
  have big (j) (n) : large j n ≤ 2^n := Nat.le_of_lt_succ ((f n).2 j).isLt
  have lg (j) : PolynomiallyBounded (fun n => Nat.clog 2 (large j n)) :=
    PolynomiallyBounded.id.of_le fun n => Nat.clog_le_of_le_pow (big j n)
  let c := PolynomiallyBounded.const
  have h := (sm 0).add (c 1)
  have idx := polynomiallyBounded_workWidth (lg 1) (lg 2) (lg 3)
  have b := lg 0
  have w := b.add (c 1)
  have named := polynomiallyBounded_queryWidth h idx (sm 6) (sm 2) (sm 3)
  have guess := polynomiallyBounded_guessWidth h (sm 7) w b
  have qbits := PolynomiallyBounded.id.of_le (fun n => pred_bits_le (big 1 n))
  have gridbits := PolynomiallyBounded.id.of_le (fun n =>
    (Nat.size_le_size (Nat.sub_le (large 4 n-1) 1)).trans (pred_bits_le (big 4 n)))
  have dag := polynomiallyBounded_gadgetBudget (sm 0) h (sm 1) qbits gridbits idx (sm 2) (sm 3)
  have gates := polynomiallyBounded_jointBudget h idx (sm 6) (sm 7) w (sm 2) (sm 3) dag
  have routing := (named.add guess).mul ((c 100).mul (((idx.add (sm 3)).add (sm 6).clog).add (c 1)))
  have guard := (c 2).mul (((sm 0).add (c 3)).mul (((c 100).mul (sm 4)).add (c 25)))
  have board := ((gates.add routing).add guard).add (c 2)
  have publicBits := ((c 2).mul (((sm 0).add (c 2)).mul (sm 4))).add (((sm 0).add (sm 2)).mul (sm 5))
  have advice := (((c 6).add ((c 3).mul board)).add publicBits).mul (sm 8)
  have time := (c 128).mul (((((publicBits.add guess).add board).add (sm 8)).add (c 1)).pow 2)
  exact ((((named.add guess).add board).add publicBits).add advice).add time

/-- One absolute polynomial bounds all resource terms of every actual board
reader whose dimensions and logarithmic inputs lie under the stated ceiling. -/
theorem uniform_reader_charge :
    ∃ A C : ℕ, ∀ (x : ReaderSizes) (M : ℕ),
      x.h ≤ M → x.chartSize ≤ M → x.labels ≤ M → x.multiplicity ≤ M →
      x.pin ≤ M → x.tally ≤ M → x.groundRank ≤ M → x.gridRank ≤ M → x.word ≤ M →
      x.p ≤ 2^M → x.q ≤ 2^M → x.H ≤ 2^M → x.width ≤ 2^M → x.gridCard ≤ 2^M →
      readerCharge x ≤ A*(M+1)^C := by
  classical
  have best (M : ℕ) : ∃ a : InputBox M, ∀ b : InputBox M, readerCharge (sizesOfBox b) ≤
      readerCharge (sizesOfBox a) := by
    obtain ⟨a, _, ha⟩ := Finset.exists_max_image Finset.univ (fun a : InputBox M => readerCharge (sizesOfBox a))
      Finset.univ_nonempty
    exact ⟨a, fun b => ha b (Finset.mem_univ b)⟩
  choose f hf using best
  obtain ⟨A,C,h⟩ := (boxCharge_polynomial f).exists_global_bound
  refine ⟨A,C,?_⟩
  intro x M hh hs hl hm hpin ht hD hd hW hp hq hH hw hN
  let i (n) (h : n ≤ M) : Fin (M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let j (n) (h : n ≤ 2^M) : Fin (2^M+1) := ⟨n,Nat.lt_succ_of_le h⟩
  let a : InputBox M := (![i _ hh,i _ hs,i _ hl,i _ hm,i _ hpin,i _ ht,i _ hD,i _ hd,i _ hW],
    ![j _ hp,j _ hq,j _ hH,j _ hw,j _ hN])
  exact (hf M a).trans (h M)

end ResidueRates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketLoad

/-! # Native reading of a three-word sparse cell descriptor -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellPacketEncode

/-- The table opcode distinguishing natural-word and opaque-site ranges. -/
def Chunk.kind : Chunk → ℕ | .words .. => 0 | .box .. => 1

/-- Physical base of this range in the team memory. -/
def Chunk.base : Chunk → ℕ | .words a _ | .box a _ _ => a

/-- The public count field denotes words or length-header bits. -/
def Chunk.count : Chunk → ℕ | .words _ xs => xs.length | .box _ h _ => h

/-- The scalar descriptor's exclusive input end is within the declared total input extent. -/
theorem Chunk.count_end_le (c : Chunk) : c.base+c.count ≤ c.endSource := by
  cases c <;> simp [Chunk.base, Chunk.count, Chunk.endSource]

/-- The packet loop retains the stop register, external input range, scratch and burst bases,
and the fixed arithmetic constants. Register 2 is the advancing directory cursor. -/
def Persistent (a b : Reg → ℕ) : Prop :=
  ∀ i : Reg, (i.val ≤ 9 ∧ i ≠ 2) ∨ i = 18 → b i = a i

theorem Persistent.trans {a b c : Reg → ℕ} (f : Persistent a b) (g : Persistent b c) :
    Persistent a c := fun i hi => (g i hi).trans (f i hi)

/-- The integer zero, one and two are invariant under a persistent-register update. -/
theorem Persistent.constants {a b : Reg → ℕ} (h : Persistent a b) (hc : Constants a) : Constants b :=
  ⟨(h 0 (by decide)).trans hc.1, (h 1 (by decide)).trans hc.2.1, (h 18 (by decide)).trans hc.2.2⟩

/-- The word and bit emitters retain all persistent packet controls. -/
theorem persistent_of_fixed {a b : Reg → ℕ} (h : Fixed a b) : Persistent a b := by
  intro i hi
  have small : i.val ≤ 9 ∨ i = 18 := hi.imp And.left id
  apply h <;> intro he <;> subst i <;> norm_num at small

/-- Read kind, source and length from consecutive table cells. The source end in register
15 is computed from the count; for a private box this is the end of the length header. -/
def loadChunk : Code := .block [
  .load 10 2, .binary .add 2 2 1, .load 14 2, .binary .add 2 2 1,
  .load 15 2, .binary .add 2 2 1, .binary .add 15 14 15]

/-- Execute the descriptor reads with the actual initialized shared memory and preserve
the packet writer's destination cursor. -/
theorem loadChunk_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (c : Chunk) (a : ℕ) (hs : readings s 2 = a)
    (const : Constants (readings s)) (row : WordsAt (readings m) a c.descriptor)
    (hdesc : a+3 < 2^w) (hsrc : c.endSource < 2^w) :
    BoundedRun pub macros loadChunk s m 7 (fun z =>
      Persistent (readings s) z.reg ∧ z.reg 2 = a+3 ∧ z.reg 10 = c.kind ∧
      z.reg 14 = c.base ∧ z.reg 15 = c.base+c.count ∧ z.reg 20 = readings s 20 ∧ z.mem = readings m) := by
  have len : c.descriptor.length = 3 := by cases c <;> rfl
  have h0 : readings m a = c.kind := by
    have h := row ⟨0,by omega⟩
    cases c <;> exact h
  have h1 : readings m (a+1) = c.base := by
    have h := row ⟨1,by omega⟩
    cases c <;> exact h
  have h2 : readings m (a+2) = c.count := by
    have h := row ⟨2,by omega⟩
    cases c <;> exact h
  have hsum := c.count_end_le.trans_lt hsrc
  have hsafe : loadChunk.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, addressOpFits, addressOp, NatState.ofWords,
      hs, const.2.1, h1, h2]
    omega
  apply (loadChunk.runFixed pub macros s m hsafe).mono (by decide)
  rintro z rfl
  constructor
  · intro i hi
    have n2 : i ≠ 2 := by rcases hi with h | rfl; exact h.2; decide
    have n10 : i ≠ 10 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n14 : i ≠ 14 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    have n15 : i ≠ 15 := by rcases hi with h | rfl; intro e; subst i; norm_num at h; decide
    simp [loadChunk, Code.block, Code.fixedEval, Code.evalNat, NatState.ofWords, n2, n10, n14, n15]
  · simp (config := {decide := true}) [loadChunk, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, NatState.ofWords, hs, const.2.1, h0, h1, h2]

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketEncodeInner

/-! # Binary length and physical loop execution for one sparse integer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacketEncode

open VPVNP.BurstRAM RationalHitting.StackLanguage

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- A false native loop guard accounts for exactly one tick and preserves the state. -/
theorem loop_done {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {P : NatState → Prop}
    (guard : ¬ s x < s y) (h : P (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m 1 P :=
  ⟨_,s,m,Runs.whileDone guard,le_rfl,h⟩

/-- A true guard adds one tick to the body and remaining loop execution. -/
theorem loop_step {x y : Reg} {body : Code} {s : Bank w} {m : Memory w} {d f : ℕ}
    {P Q : NatState → Prop} (guard : s x < s y) (first : BoundedRun pub macros body s m d P)
    (rest : ∀ t mt, P (.ofWords t mt) → BoundedRun pub macros (.whileLt x y body) t mt f Q) :
    BoundedRun pub macros (.whileLt x y body) s m (1+d+f) Q := by
  obtain ⟨es,t,mt,r,hr,h⟩ := first
  obtain ⟨fs,u,mu,g,hg,k⟩ := rest t mt h
  refine ⟨_,u,mu,Runs.whileStep guard r g,?_,k⟩
  change 1+traceCost (es++fs) ≤ _
  rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
  omega

/-- Execution of the inner loop consumes precisely the canonical little-endian binary
expansion. In particular zero emits no digits. -/
theorem inner_run (e : Bool) (a : ℕ) (s : Bank w) (m : Memory w)
    (c : Constants (readings s)) (hv : readings s 16 = a)
    (fit : readings s 20 + (tags e (pairWord a.bits)).length < 2^w) :
    BoundedRun pub macros (.whileLt 0 16 (digit e)) s m (11*a.bits.length+1) (fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (tags e (pairWord a.bits)).length ∧
      z.mem = putDigits (readings m) (readings s 20) (tags e (pairWord a.bits))) := by
  induction a using Nat.binaryRec' generalizing s m with
  | zero =>
    simp only [Nat.zero_bits, List.length_nil, Nat.mul_zero, Nat.zero_add,
      pairWord_nil, tags_nil, Nat.add_zero, putDigits]
    exact loop_done (show ¬readings s 0 < readings s 16 by rw [c.1,hv]; omega)
      ⟨fun _ _ _ _ => rfl,rfl,rfl⟩
  | bit b a normal ih =>
    let first := tags e [false,b]
    let tail := tags e (pairWord a.bits)
    have bits := Nat.bits_append_bit a b normal
    have split : tags e (pairWord (Nat.bit b a).bits) = first++tail := by
      rw [bits, pairWord_cons, show false :: b :: pairWord a.bits = [false,b] ++ pairWord a.bits by rfl,
        tags_append]
    have pos : 0 < Nat.bit b a := by
      cases b <;> simp [Nat.bit_val] at normal ⊢; omega
    have guard : s 0 < s 16 := show readings s 0 < readings s 16 by rw [c.1,hv]; exact pos
    rw [split, List.length_append] at fit
    have d := digit_run (pub := pub) (macros := macros) e s m (Nat.bit b a) c hv
      (by rw [Nat.bodd_bit]; change readings s 20+first.length < 2^w; omega)
    rw [Nat.bodd_bit, Nat.bit_div_two] at d
    have tailRun (t : Bank w) (mt : Memory w) (hq : readings t 16 = a)
        (hr : ∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → readings t j = readings s j)
        (hc : readings t 20 = readings s 20+first.length)
        (hm : readings mt = putDigits (readings m) (readings s 20) first) :=
      ih t mt ((show Fixed (readings s) (readings t) from fun j _ => hr j).constants c) hq
        (by change readings t 20 + tail.length < 2^w; omega)
    apply (loop_step (f := 11*a.bits.length+1) guard d (Q := fun z =>
      (∀ j, j ≠ 16 → j ≠ 17 → j ≠ 20 → z.reg j = readings s j) ∧
      z.reg 20 = readings s 20 + (first++tail).length ∧
      z.mem = putDigits (readings m) (readings s 20) (first++tail)) ?_).mono
    · rw [bits,List.length_cons,Nat.mul_add]; omega
    · intro z h
      simpa only [split] using h
    · rintro t mt ⟨hq,hr,hc,hm⟩
      apply (tailRun t mt hq hr hc hm).mono le_rfl
      rintro z ⟨regs,cursor,mem⟩
      change readings t 20 = readings s 20+first.length at hc
      change readings mt = putDigits (readings m) (readings s 20) first at hm
      exact ⟨fun j a' b' c' => (regs j a' b' c').trans (hr j a' b' c'),
        by rw [cursor,hc,List.length_append,Nat.add_assoc],
        by rw [putDigits_append, ← hm, ← hc, mem]⟩

end RoutingISA.CellPacketEncode

end BorderVNP
end Computability
end OAI

end
