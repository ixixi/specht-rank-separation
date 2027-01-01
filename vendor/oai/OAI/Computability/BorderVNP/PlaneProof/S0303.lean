module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0231

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerActive

/-! # Exact enable and owner bits of inherited sparse rows

The physical flags exclude unoccupied edges and ports. A present loop uses only its
source column. For every retained site the remaining columns with its pointer key
are exactly its incident cable bands and attached external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor

variable {x : σ → Bool}

/-- Boolean predicate applied to the actual enable wire and owner word of a rectangular slot. -/
noncomputable def selectedAt (key : ℕ) (r : Row old D np) : Bool :=
  (src).eval x (r,.inl ()) && decide (value (fun j => (src).eval x (r,.inr (.inl j))) = key)

private theorem owner (r : Row old D np) :
    value (fun j => (src).eval x (r,.inr (.inl j))) = value (x ∘ oldF.ptr (endpoint r)) := by
  simp only [inputs,Frame.subst_eval,source_owner,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem edge_live (i : Fin old) (b : Band D) (side : Bool) :
    (src).eval x (.inl ((i,b),side),.inl ()) = true ↔ x (occupied i) = true ∧
      (side = true ∨ value (x ∘ oldF.ptr (.inl (.inl i))) ≠ value (x ∘ oldF.ptr (.inl (.inr i)))) := by
  simp only [inputs,Frame.subst_eval,source_live,tableFields,table,Frame.withInput_eval_inl,Function.comp_def]

private theorem port_live (i : Fin np) : (src).eval x (.inr i,.inl ()) = portUsed i := by
  simp only [inputs,Frame.subst_eval,source_port_live,tableFields]

variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (data : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range oldID)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

omit [Fintype P] in
include data used ports in
/-- A physical source is enabled for a retained site exactly when it is one of that
site's canonical names. The criterion handles all inactive holes and both ends of loops. -/
theorem selectedAt_iff (v : p.layout.Site) (r : Row old D np) :
    selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val r = true ↔
      ∃ a, name p oldID portID v a = r := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq,owner]
  have eqSite (a b : p.layout.Site) :
      (oldF.sites (siteID a)).val = (oldF.sites (siteID b)).val ↔ a=b := by
    simp only [Fin.val_inj,oldF.sites.injective.eq_iff,siteID.injective.eq_iff]
  rcases r with ⟨⟨i,b⟩,side⟩ | i
  · rw [edge_live]
    constructor
    · rintro ⟨⟨alive,nonloop⟩,key⟩
      obtain ⟨z,rfl⟩ := (used _).mp alive
      rw [data.src,data.dst] at nonloop
      cases side
      · have hd := (eqSite _ _).mp ((data.dst z).symm.trans key)
        have hs : p.layout.src z ≠ v := by
          intro h; rcases nonloop with bad | diff
          · cases bad
          · exact diff ((eqSite _ _).mpr (h.trans hd.symm))
        refine ⟨.inl (⟨z,.inr hd⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_false hs]
      · have hs := (eqSite _ _).mp ((data.src z).symm.trans key)
        refine ⟨.inl (⟨z,.inl hs⟩,b),?_⟩
        change Sum.inl ((oldID z,b),decide (p.layout.src z = v)) = _
        rw [decide_eq_true hs]
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · change Sum.inl ((oldID z.val,b'),decide (p.layout.src z.val = v)) = Sum.inl ((i,b),side) at eqn
        obtain ⟨⟨rfl,rfl⟩,rfl⟩ := Prod.mk.inj (Sum.inl.inj eqn)
        have alive := (used _).mpr ⟨z.val,rfl⟩
        by_cases hs : p.layout.src z.val = v
        · exact ⟨⟨alive,.inl (decide_eq_true hs)⟩,by simpa [endpoint,edgeEnd,hs] using data.src z.val⟩
        · have hd := z.property.resolve_left hs
          have hn : value (x ∘ oldF.ptr (.inl (.inl (oldID z.val)))) ≠
              value (x ∘ oldF.ptr (.inl (.inr (oldID z.val)))) := by
            rw [data.src,data.dst]; exact fun h => hs (((eqSite _ _).mp h).trans hd)
          exact ⟨⟨alive,.inr hn⟩,by simpa [endpoint,edgeEnd,hs,hd] using data.dst z.val⟩
      · cases eqn
  · rw [port_live]
    constructor
    · rintro ⟨alive,key⟩
      obtain ⟨a,rfl⟩ := (ports _).mp alive
      have h := (eqSite _ _).mp ((data.attach a).symm.trans key)
      exact ⟨.inr ⟨a,h⟩,rfl⟩
    · rintro ⟨⟨z,b'⟩ | u,eqn⟩
      · cases eqn
      · change Sum.inr (portID u.val) = Sum.inr i at eqn
        obtain rfl := Sum.inr.inj eqn
        exact ⟨(ports _).mpr ⟨u.val,rfl⟩,by simpa [endpoint,u.property] using data.attach u.val⟩

include data used ports in
/-- Stable filtering of the actual circuit's flags and pointer keys returns the exact
local ordered rectangle names, with each eligible slot once. -/
theorem selectedAt_names (v : p.layout.Site) :
    let keep := selectedAt e oldF newF cut work extent occupied portUsed successor (x:=x) (oldF.sites (siteID v)).val
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p oldID portID v (index p oldID portID v i)) :=
  filtered_names p oldID portID v _ (selectedAt_iff e oldF newF cut work extent occupied portUsed successor
    p siteID oldID portID data used ports v)

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNamedEndpointTransport

/-! # Recovering the pre-save endpoints from the real node output

The stable sparse cable name travels with each cable through the second
dense sort. The saved pointer and width words therefore describe the
original combining step as well as its stored presentation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit

/-- Select the endpoint and metadata pins of a physical field table from a
common source that also exposes the old operands and histogram. -/
def Fields.mapPins {s e p c d k w : ℕ} {σ τ : Type*} (F : Fields s e p c d k w σ) (select : σ → τ) :
    Fields s e p c d k w τ where
  sites := F.sites
  cells := F.cells
  owner i := select ∘ F.owner i
  ptr i := select ∘ F.ptr i
  edgeWidth i := select ∘ F.edgeWidth i
  auxWidth i := select ∘ F.auxWidth i
  portWidth i := select ∘ F.portWidth i

/-- Change only the types of the scheduled site and cable rectangles. -/
def Fields.castRect {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') : Fields V' E' np C d k w σ := by
  subst V'; subst E'
  exact f

/-- Scheduled rectangle transport preserves the numeric site key at every
row, including the unused site rows. -/
theorem Fields.castRect_site {V E np C d k w V' E' : ℕ} {σ : Type*}
    (f : Fields V E np C d k w σ) (hv : V = V') (he : E = E') (i : Fin V') :
    ((f.castRect hv he).sites i).val = (f.sites (Fin.cast hv.symm i)).val := by
  subst V'; subst E'; rfl

end Packing.CellAddressCircuit

namespace Packing.Inherited.Views

open Crossing Shortening Shortening.PublicEndpoints Cover Epoch PackedHistoryCircuit.Normalized CellAddressCircuit ParseBatchSort
open scoped Classical BorderVNP.Epoch.Cube

variable {D V E np C d k w lev : ℕ} {P K σ : Type} {bits : P → ℕ}
variable (p saved : PlacedPack D P bits K (Cube D) lev) (dir : Directory p V E) (names : Directory saved V E)
variable (F : Fields V E np C d k w σ) (port : P ↪ Fin np)

/-- Reading the selected public operands in a combined frame gives the same
endpoint receipt on the combined input assignment. -/
theorem EndpointData.mapPins {N : Network D P bits} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {τ : Type*} {x : σ → Bool} (select : σ → τ) (y : τ → Bool) (same : y ∘ select = x)
    (h : EndpointData N F v a port x) : EndpointData N (F.mapPins select) v a port y := by
  subst x
  exact ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

/-- Undo the actual dense save, preserving every cable's sparse name,
endpoints and width, all attached ports, and every unoccupied row. -/
theorem EndpointData.of_named_save {x : σ → Bool} (stored : saved = p.dense dir.cables) (hs : HEq names dir.dense)
    (h : EndpointData saved.pack.layout F names.sites names.cables port x) :
    EndpointData p.pack.layout F dir.sites dir.cables port x := by
  subst saved
  cases eq_of_heq hs
  let N := p.pack.layout
  let old (z : N.Edge) := Names.denseSlot N dir.cables z
  have same (z : N.Edge) : dir.dense.cables (old z) = dir.cables z := dir.dense_cable z
  constructor
  · intro z
    have src : (p.dense dir.cables).pack.layout.src (old z) = N.src z := Names.src_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inl a)))) (same z).symm).trans
      ((h.src (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) src))
  · intro z
    have dst : (p.dense dir.cables).pack.layout.dst (old z) = N.dst z := Names.dst_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.ptr (.inl (.inr a)))) (same z).symm).trans
      ((h.dst (old z)).trans (congrArg (fun a => (F.sites (dir.sites a)).val) dst))
  · exact h.attach
  · intro z
    have width : (p.dense dir.cables).pack.layout.width (old z) = N.width z := Names.width_slot N _ _ z
    exact (congrArg (fun a => value (x ∘ F.edgeWidth a)) (same z).symm).trans ((h.edge (old z)).trans width)
  · exact h.port
  · intro i hi
    apply h.edgeHole i
    rintro ⟨a,rfl⟩
    obtain ⟨z,rfl⟩ := (Names.denseSlot N dir.cables).surjective a
    exact hi ⟨z,(same z).symm⟩
  · exact h.portHole

/-- Numeric agreement of the two row assignments transports every physical
endpoint to the original emitter's static rectangles. -/
theorem EndpointData.castRect {N : Network D P bits} {V' E' : ℕ} {v : N.Site ↪ Fin V} {a : N.Edge ↪ Fin E}
    {v' : N.Site ↪ Fin V'} {a' : N.Edge ↪ Fin E'} {x : σ → Bool} (hv : V = V') (he : E = E')
    (hnv : ∀ i, (v i).val = (v' i).val) (hne : ∀ i, (a i).val = (a' i).val)
    (h : EndpointData N F v a port x) : EndpointData N (F.castRect hv he) v' a' port x := by
  subst V'; subst E'
  have eqv : v = v' := DFunLike.ext _ _ fun i => Fin.ext (hnv i)
  have eqa : a = a' := DFunLike.ext _ _ fun i => Fin.ext (hne i)
  subst v'; subst a'; exact h

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryReserved

/-! # Physical source arrays before the supplemental record prepass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (boxPart plan chunks)
open RoutingISA.CellPacket

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {slot : Orig → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

private theorem selected_eq (D : SiteWords.Directory S Orig C) (pin : Orig → E) (c : Fin C) :
    ((List.finRange (D.referenceRows pin).length).filter
      (fun i => decide (((D.referenceRows pin).get i).1 = c))).map (fun i => ((D.referenceRows pin).get i).2) =
    D.cellReferences pin c ++ [.blank,.blank,.blank] := by
  have eqn := congrArg (fun ys : List (Fin C × Reference D.words.length E) =>
    (ys.filter (fun r => decide (r.1=c))).map Prod.snd) (List.map_get_finRange (D.referenceRows pin))
  refine Eq.trans ?_ (D.filter_referenceRows pin c)
  simpa only [List.filter_map,List.map_map,Function.comp_def] using eqn

private theorem links_length {N : ℕ} {owner : Fin N → Fin C} {c : Fin C} {pos : ℕ}
    {ps : List (Source.Part Orig)} {rs : List (Reference N E)} (h : Links owner c arg slot pos ps rs) :
    rs.length = ps.length := by
  induction h with
  | nil => rfl
  | words _ _ _ _ _ _ _ _ ih | site _ _ _ _ ih => simp only [List.length_cons,ih]

/-- The physical descriptor interval contains the native chunks of this cell and
three all-zero reservations at the addresses read from its two marker banks. -/
theorem Buffers.reserved
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let parts := plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)
    tab.2 = 3*(parts.length+3) ∧
      WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 parts) ++ List.replicate 9 0) := by
  intro pub tab parts
  obtain ⟨length,stored⟩ := h.chunks c
  rw [selected_eq] at length stored
  have link := D.links_cellReferences pin arg slot addr c
  have base : pub.1 = dest+(π.symm (Markers.start fit c)).val+1 := by simp [pub,sectionRange,h.positions]
  refine ⟨by simpa only [List.length_append,links_length link,List.length_cons,List.length_nil] using length,?_⟩
  have desc := link.descriptors fit dest H fs π h.sorted
  simp only [Nat.add_zero,← base] at desc
  have blanks : ([0,0,0] ++ ([0,0,0] ++ ([0,0,0] ++ [])) : List ℕ) = List.replicate 9 0 := by decide
  simpa only [List.flatMap_append,desc,List.flatMap_cons,Reference.values_blank,List.flatMap_nil,blanks] using stored

/-- Initial header and box parts, before the combined record and report section. -/
def prefixParts (D : SiteWords.Directory S Orig C) (c : Fin C) : List (Source.Part Orig) :=
  .publicWords [D.privateWires c,(D.cellBoxes c).length] :: (D.cellBoxes c).map boxPart

private theorem chunks_append (fs : Orig → List Factor) (pre post : List (Source.Part Orig)) (base : ℕ) :
    chunks slot H fs base (pre++post) = chunks slot H fs base pre ++
      chunks slot H fs (base+(pre.flatMap Source.Part.publicBuffer).length) post := by
  induction pre generalizing base with
  | nil => simp [chunks]
  | cons x pre ih =>
    cases x <;> simp [chunks,Source.Part.publicBuffer,ih,Nat.add_assoc]

/-- The last ordinary descriptor, the three unused triples, and the record and
report data are all at the addresses used by the subsequent native prepass. -/
theorem Buffers.reserved_split
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (addr : ∀ a, arg (pin a) = slot a) (fs : Orig → List Factor) (c : Fin C) :
    let pub := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    let tab := sectionRange mem (descriptorBank dest p) (Markers.start space c) (Markers.stop space c)
    let pre := prefixParts D c
    let tailBase := pub.1+(pre.flatMap Source.Part.publicBuffer).length
    let rows := (D.cellRecords c).flatMap record
    let reports := fieldList vector (D.reports c)
    WordsAt mem tab.1 (descriptors (Source.chunks slot H fs pub.1 pre) ++
      [0,tailBase,1+rows.length+reports.length] ++ List.replicate 9 0) ∧
      mem tailBase = (D.cellRecords c).length ∧ WordsAt mem (tailBase+1) rows ∧
      WordsAt mem (tailBase+1+rows.length) reports := by
  intro pub tab pre tailBase rows reports
  have plan_eq : plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c) =
      pre ++ [.publicWords (fieldList record (D.cellRecords c) ++ reports)] := rfl
  have stored := (h.reserved addr fs c).2
  rw [plan_eq,chunks_append] at stored
  have data := (h.publicWords c).2
  rw [plan_eq] at data
  simp only [List.flatMap_append,List.flatMap_singleton,Source.Part.publicBuffer] at data
  have head := data.right
  have bytes : WordsAt mem tailBase ([(D.cellRecords c).length] ++ (rows++reports)) := head
  refine ⟨?_,?_,bytes.right.left,bytes.right.right⟩
  · simpa only [tailBase,rows,descriptors,List.flatMap_append,Source.chunks,List.flatMap_singleton,Chunk.descriptor,
      fieldList,List.length_append,List.length_cons,Nat.add_comm 1] using stored
  · simpa only [Nat.add_zero,List.getElem_cons_zero] using bytes.left ⟨0,by simp⟩

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryLiveFrame

/-! # The record and scalar pin frame for the native sparse packet initializer

The public row tape is generated from its shared arithmetic record-code frame.
A second shared stage computes the two owner histograms. The circuit and its
output pin numbering are fixed before the owner and operand values are supplied.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open VPVNP.VerifierNetwork Packing.BankPacket Packing.Word ParseBatchSort
open CellSparse CellSparse.Packet

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C k w M : ℕ}

/-- Input frame containing the actual site labels, local scalar operands, validation
bit, and the geometry fields used by each typed site record emitter. -/
abbrev Base (s k w : ℕ) (E I : Type) := Input s k w E ⊕ (Fin s × I × Fin w)

private def rowSelect (T : Template E I Orig s C) :
    Input s k w T.Fields → Base s k w E I ⊕ (T.RowPin × Fin w)
  | .inl a => .inl (.inl (.inl a))
  | .inr (.inl (.inl e,j)) => .inl (.inl (.inr (.inl (e,j))))
  | .inr (.inl (.inr z,j)) => .inr (z,j)
  | .inr (.inr u) => .inl (.inl (.inr (.inr u)))

/-- Generate all tagged record words in parallel, including their physical base and
stride operands. All owner pins, scalar fields and the validity wire survive. -/
theorem Template.emitRows (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    ∃ f : Frame σ (Input s k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) ∧
      ∀ x, let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i j, f.eval x (.inl (i,j)) = g (.inl (.inl (i,j)))) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inl (e,j)))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr ())) = g (.inl (.inr (.inr ()))) := by
  classical
  let selector := Frame.initial (Sum.inr : Fin s × I × Fin w → Base s k w E I)
  obtain ⟨words,size,eval⟩ := exists_tapeFrame T.format w selector
  let f := (words.withInput.select (rowSelect T)).subst up
  refine ⟨f,?_,?_⟩
  · simpa [f,selector,Frame.subst_size,Nat.add_assoc] using Nat.add_le_add_left size up.size
  · intro x g args fields fit
    refine ⟨fun i j => ?_,fun e => ?_,?_⟩
    · simp [f,g,rowSelect]
    · cases e with
      | inl e => simp [f,g,args,rowSelect,Template.arguments]
      | inr z =>
        have hfields : (fun i => value (fun j => selector.eval g (z.1,i,j))) = fields z.1 := by
          funext i; simp [selector,fields]
        have he := eval g z (hfields.symm ▸ fit z)
        rw [hfields,←tape_eval] at he
        simpa [f,g,rowSelect,Template.arguments,List.getElem?_eq_getElem z.2.isLt] using he
    · simp [f,g,rowSelect]

/-- One fixed live geometry frame for every runtime site assignment and fitted set
of operands. It exposes the genuine public stream, chunk owner keys, all site slot
operands and the original profile validity result. -/
theorem Template.exists_liveFrame (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (chunk : Fin M → Owner s C) :
    ∃ f : Frame σ (Schema.Pins T.atoms.length M k w T.Fields),
      f.size ≤ up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
        2*histogramBudget s C k w + T.atoms.length*(k+w) + M*k + Fintype.card T.Fields*w + 1 ∧
      ∀ x (owner : Fin s → Fin C), let g := up.eval x
        let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
        let fields := fun i a => value fun j => g (.inr (i,a,j))
        let D := T.directory owner args fields
        (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
        (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
        (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
        (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
        (∀ i : Fin T.atoms.length, (D.words[i.val]?).map (fun t => (t.1.val,t.2)) =
          some (value (fun j => f.eval x (.inl (i,.inl j))),value (fun j => f.eval x (.inl (i,.inr j))))) ∧
        (∀ i, value (fun j => f.eval x (.inr (.inl (i,j)))) = ((chunk i).elim owner id).val) ∧
        (∀ e, value (fun j => f.eval x (.inr (.inr (.inl (e,j))))) = T.arguments args fields e) ∧
        f.eval x (.inr (.inr (.inr ()))) = g (.inl (.inr (.inr ()))) := by
  classical
  obtain ⟨pre,ps,rows⟩ := T.emitRows up
  let boxes := fun i => (T.boxes i).length
  let num := fun i => (T.format i).length
  let data := fun i : Fin T.atoms.length => T.atoms[i.val]
  let f := frame pre boxes num data chunk
  refine ⟨f,?_,?_⟩
  · have h := frame_size pre boxes num data chunk
    dsimp only [f]
    omega
  intro x owner g args fields D keys small bf rf fit lit
  obtain ⟨prKeys,prArgs,valid⟩ := rows x fit
  have key (i) : value (fun j => pre.eval x (.inl (i,j))) = (owner i).val :=
    (congrArg value (funext (prKeys i))).trans (keys i)
  have boxesFit (c) : total owner boxes c < 2^w := by
    rw [show total owner boxes c = (D.cellBoxes c).length from merged_length ..]; exact bf c
  have rowsFit (c) : total owner num c < 2^w := by
    have eqn := merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
    simp only [List.length_map] at eqn
    exact eqn.trans_lt (rf c)
  obtain ⟨hk,hw,hr,kept⟩ := frame_values pre boxes num data chunk x owner key small boxesFit rowsFit lit
  have stream := T.atoms_eval owner args fields
  have args' : (fun e => value (fun j => pre.eval x (.inr (.inl (e,j))))) = T.arguments args fields := funext prArgs
  refine ⟨fun i => ?_,hr,fun e => ?_,?_⟩
  · have eqn := congrArg (fun ls : List (Fin C × ℕ) => ls[i.val]?) stream
    rw [List.getElem?_map,List.getElem?_eq_getElem i.isLt, Option.map_some] at eqn
    change (D.words[i.val]?).map _ = _
    rw [← eqn, Option.map_some,hk,hw,args']
    rfl
  · exact (congrArg value (funext fun j => kept (.inl (e,j)))).trans (prArgs e)
  · exact (kept (.inr ())).trans valid

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryIncoming

/-! # Incoming data bits at each actual packed cell

A populated row of the seven-word directory uses a subinterval of a private description or
a live site word. Its source processor and offset can be recovered from that word and lane.
Consequently the incident widths can be charged once to retained private boxes and attached
external intervals. The reserved gap in the native address space carries no incoming bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Crossing Shortening Finset
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0084 (rawBit_injective)

private theorem embedded_sum_le {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (f : J → ℕ) :
    ∑ i, f (e i) ≤ ∑ j, f j := by
  rw [← Finset.sum_map univ e f]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

private theorem sum_lanes {I : Type*} [Fintype I] (width : I → ℕ) (test : I → Prop) [DecidablePred test] :
    (∑ b : (i : I) × Fin (width i), if test b.1 then 1 else 0) = testedWidth width test := by
  rw [Fintype.sum_sigma, testedWidth]
  apply sum_congr rfl
  intro i _
  by_cases hi : test i <;> simp [hi]

/-- Even when a destination description or live word straddles several processors, each
of its lanes can be counted at most once by the compact delivery directory. -/
theorem Layout.populated_incoming (d : Layout) (pp lp : ℕ → ℕ × ℕ) (bounds : d.DestinationBounds)
    (c : ℕ) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
        (fun i => (d.directory pp lp)[i.val].cell = c) ≤
      (∑ j : Fin d.entries, if (pp j.val).1 = c then d.description else 0) +
      ∑ a : Fin d.teams × Fin d.sites, if (lp (a.1.val*d.sites+a.2.val)).1 = c then d.block else 0 := by
  let toSlot : d.PopulatedBit pp lp ↪ d.DestinationSlot :=
    ⟨d.destinationKey pp lp bounds ∘ d.rawBit pp lp,
      (d.destinationKey_injective pp lp bounds).comp (rawBit_injective d pp lp)⟩
  have owner (b : d.PopulatedBit pp lp) :
      (d.directory pp lp)[b.1.val].cell = (d.keyPlacement pp lp (toSlot b).1).1 :=
    (congrArg Row.cell (d.populatedRow pp lp b.1)).trans
      (d.destinationKey_placement pp lp bounds (d.rawBit pp lp b)).1
  rw [←sum_lanes]
  simp_rw [owner]
  have bound := embedded_sum_le toSlot (fun b => if (d.keyPlacement pp lp b.1).1 = c then 1 else 0)
  rw [sum_lanes d.keyWidth (fun k => (d.keyPlacement pp lp k).1 = c),testedWidth,
    Fintype.sum_sum_type] at bound
  refine bound.trans_eq (congrArg₂ (· + ·) ?_ ?_)
  · apply sum_congr rfl
    intro j _
    by_cases h : (pp j.val).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]
  · apply sum_congr rfl
    intro a _
    by_cases h : (lp (a.1.val*d.sites+a.2.val)).1 = c <;> simp [Layout.keyPlacement,Layout.keyWidth,h]

/-- The native destination widths fit the receiving cell's retained payloads and physical
free port widths. Both injections are used, since distinct descriptions and distinct live
words may have the same cell owner. -/
theorem Layout.incoming_le_records {D C : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (d : Layout) (N : Network D P bits) (cell : N.Site → Fin C) (pp lp : ℕ → ℕ × ℕ)
    (bounds : d.DestinationBounds) (old : Fin d.entries ↪ N.Site)
    (live : (Fin d.teams × Fin d.sites) ↪ P) (prior payload : N.Site → ℕ)
    (desc : ∀ j, d.description ≤ payload (old j)) (block : ∀ a, bits (live a) = d.block)
    (privateCell : ∀ j : Fin d.entries, (pp j.val).1 = (cell (old j)).val)
    (liveCell : ∀ a : Fin d.teams × Fin d.sites,
      (lp (a.1.val*d.sites+a.2.val)).1 = (cell (N.attach (live a))).val)
    (c : Fin C) :
    testedWidth (fun i : Fin (d.directory pp lp).length => (d.directory pp lp)[i.val].width)
      (fun i => (d.directory pp lp)[i.val].cell = c.val) ≤
        localRecords N true prior payload (fun v => cell v = c) := by
  have b := d.populated_incoming pp lp bounds c.val
  simp_rw [privateCell,liveCell,← Fin.ext_iff] at b
  have privateBound := embedded_sum_le old
    (fun v => if cell v = c then boxCost true (prior v) (payload v) else 0)
  have liveBound := embedded_sum_le live
    (fun p => if cell (N.attach p) = c then recordCost true (bits p) else 0)
  have pr : (∑ j : Fin d.entries, if cell (old j) = c then d.description else 0) ≤
      testedWidth (fun v => boxCost true (prior v) (payload v)) (fun v => cell v = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (privateBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun j _ => by by_cases h : cell j = c <;> simp [h]
    intro j _
    by_cases hj : cell (old j) = c
    · simp only [hj, ite_true, boxCost, recordCost]
      have := desc j
      omega
    · simp [hj]
  have lv : (∑ a : Fin d.teams × Fin d.sites, if cell (N.attach (live a)) = c then d.block else 0) ≤
      testedWidth (fun p => recordCost true (bits p)) (fun p => cell (N.attach p) = c) := by
    refine le_trans (sum_le_sum (s := univ) ?_) (liveBound.trans_eq ?_)
    swap
    · unfold testedWidth
      exact sum_congr rfl fun p _ => by by_cases h : cell (N.attach p) = c <;> simp [h]
    intro a _
    by_cases ha : cell (N.attach (live a)) = c <;> simp [ha,recordCost,block]
  unfold localRecords
  dsimp only
  omega

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalReportFrame

/-! # Computing the scalar packet addresses of the actual gadget count bits

A shared cell-address frame already produces the two end markers of interest.
The added gates retain the private-region end and add each fixed bit ordinal
to the total-region end. The output order is gadget-major and then bit-major.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords DiagonalTallyCellReports
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped Classical

/-- Per-cell private count and every scalar used by a gadget report word. -/
abbrev Pin (C g digits : ℕ) := Fin C ⊕ (Fin C × Fin g × Fin digits)

/-- Fixed gadget and bit ordinals encoded into the report portion of the template. -/
def countPins {C g digits : ℕ} (c : Fin C) : List (List (Pin C g digits)) :=
  List.ofFn fun i : Fin g => List.ofFn fun j : Fin digits => .inr (c,i,j)

variable {s m n C g digits w : ℕ}

private def marker (c : Fin C) (i : Fin 3) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .input (.inr (.inr (i,c)),j)

private noncomputable def constant (v : ℕ) (j : Fin w) : Expr (View s m n C × Fin w) :=
  .const ((ParseBatchCounts.numberWords w).symm ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩ j)

private noncomputable def emit (ij : Pin C g digits × Fin w) : Expr (View s m n C × Fin w) :=
  match ij.1 with
  | .inl c => marker c 1 ij.2
  | .inr (c,i,j) => addWord (marker c 2) (constant (i.val*digits+j.val)) ij.2

/-- A single Boolean step on the already shared owner/address outputs. -/
noncomputable def frame {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    Frame σ (Pin C g digits × Fin w) := base.step emit

/-- The added gates are linear in the count-field list length and quadratic
in the arithmetic word width. The shared address program is charged once. -/
theorem frame_size {σ : Type*} [Fintype σ] (base : Frame σ (View s m n C × Fin w)) :
    (frame (g := g) (digits := digits) base).size ≤
      base.size + (C+C*g*digits)*w*(100*(w+1)) := by
  have h (ij : Pin C g digits × Fin w) : (emit (s := s) (m := m) (n := n) ij).size ≤ 100*(w+1) := by
    rcases ij with ⟨c|⟨c,i,j⟩,a⟩
    · change 1 ≤ _; omega
    · have t := sumWord_size_le false (marker (s := s) (m := m) (n := n) c 2) (constant (i.val*digits+j.val)) 1
        (fun _ => le_refl 1) (fun _ => le_refl 1) a
      exact t.trans (by omega)
  have bound := Frame.step_size_le base emit _ h
  simpa only [frame,Pin,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Nat.mul_assoc] using bound

private theorem constant_value (x : View s m n C × Fin w → Bool) (v : ℕ) (hv : v < 2^w) :
    wordValue x (constant v) = v := by
  exact (ParseBatchCounts.value_encode (w := w) ⟨v % 2^w,Nat.mod_lt _ (Nat.two_pow_pos _)⟩).trans (Nat.mod_eq_of_lt hv)

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
  (portID : P ↪ Fin n) {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
  {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The compiled private-count column is the actual number of guessed bits. -/
theorem private_value (c : Fin C) :
    value (fun j => (frame (g := g) (digits := digits) (CellAddressViews.frame F)).eval x (.inl c,j)) =
      guessedSize N cell c + siteSize N cell c aux := by
  simpa only [frame,Frame.step_eval,emit,marker,StatementCircuit.Expr.eval,ite_false,Nat.add_zero,
    show (1 : Fin 3) ≠ 0 by decide, show (1 : Fin 3) ≠ 2 by decide] using
    marker_value N cell aux siteID edgeID portID F h fit c 1

/-- The compiled bit-address column selects the exact supplied count bit of
this gadget at this cell. -/
theorem address_value (c : Fin C) (i : Fin g) (j : Fin digits)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val < 2^w) :
    value (fun a => (frame (CellAddressViews.frame F)).eval x (.inr (c,i,j),a)) =
      guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + i.val*digits+j.val := by
  let z := (CellAddressViews.frame F).eval x
  have base : wordValue z (marker c 2) = guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c := by
    simpa only [wordValue,marker,StatementCircuit.Expr.eval,ite_false,ite_true,
      show (2 : Fin 3) ≠ 0 by decide] using marker_value N cell aux siteID edgeID portID F h fit c 2
  have fixed := constant_value z (i.val*digits+j.val) (by omega)
  simp only [frame,Frame.step_eval,emit]
  change wordValue z (addWord (marker c 2) (constant (i.val*digits+j.val))) = _
  rw [addWord_value z _ _ (by rw [base,fixed]; omega),base,fixed]
  omega

/-- The nested lists of operands delivered by the actual shared word frame
are exactly the canonical report bank of the typed cell. -/
theorem countPins_value (c : Fin C)
    (room : guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c + g*digits ≤ 2^w) :
    (countPins (g := g) (digits := digits) c).map (List.map fun key =>
        value fun j => (frame (CellAddressViews.frame F)).eval x (key,j)) =
      countFields (guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c) g digits := by
  simp only [countPins,countFields,List.map_ofFn,Function.comp_def]
  congr 1
  funext i
  congr 1
  funext j
  apply address_value N cell aux siteID edgeID portID F h fit
  have hcap := Nat.mul_le_mul_right digits (show i.val+1 ≤ g from i.isLt)
  rw [Nat.add_mul,Nat.one_mul] at hcap
  have hj := j.isLt
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end
