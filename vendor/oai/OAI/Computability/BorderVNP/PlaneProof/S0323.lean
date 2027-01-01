module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0303
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0310

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateFields

/-! # Compiling subdivision commands from both genuine incidence address scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork

variable {s m np extra C C' d d' k k' w : ℕ} {σ : Type*} [Fintype σ]
variable (old : CellAddressCircuit.Fields s m np C d k w σ)
variable (new : CellAddressCircuit.Fields (s+extra*m) ((extra+1)*m) np C' d' k' w σ)
variable (work extent : Fin s → Fin w → σ) (present : Fin ((extra+1)*m) → σ)

/-- All inputs and shared scan/lookup outputs, retained once for the complete rectangle. -/
abbrev Table (σ : Type*) (s m np extra w : ℕ) :=
  σ ⊕ ((CellAddressViews.View s m np s × Fin w) ⊕
    ((CellAddressViews.View (s+extra*m) ((extra+1)*m) np (s+extra*m) × Fin w) ⊕
      ((End m np × Fin w) ⊕ (End m np × Fin w))))

/-- Share both virtual singleton-cell incidence scans and the two work prefix lookups. -/
noncomputable def table : Frame σ (Table σ s m np extra w) :=
  (parallelFrame (Views.frame old) (parallelFrame (Views.frame new)
    (parallelFrame (Layer.prefixFrame old work) (Layer.prefixFrame old extent)))).withInput

/-- Input pins, output lanes of the old and new address scans, and work fields read at old ends. -/
def tableFields : Fields m np extra d d' w (Table σ s m np extra w) where
  edgeWidth i j := .inl (old.edgeWidth i j)
  portWidth i j := .inl (old.portWidth i j)
  oldPtr e j := .inl (old.ptr e j)
  newPtr e j := .inl (new.ptr e j)
  oldView e j := .inr (.inl (.inl e,j))
  newView e j := .inr (.inr (.inl (.inl e,j)))
  present i := .inl (present i)
  work e j := .inr (.inr (.inr (.inl (e,j))))
  extent e j := .inr (.inr (.inr (.inr (e,j))))

/-- Actual shared operand circuit on the raw public geometry words. -/
noncomputable def inputs : Frame σ (Row m np extra × Layer.Column d' w) :=
  (source (tableFields old new present)).subst (table old new work extent)

/-- Explicit additive charge of the two scans, two batched lookups, and sparse row selectors. -/
theorem inputs_size : (inputs old new work extent present).size ≤
    (Views.frame old).size+((Views.frame new).size+
      ((Layer.prefixFrame old work).size+(Layer.prefixFrame old extent).size))+
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  simpa [inputs,table,Frame.subst_size] using
    Nat.add_le_add_left (source_size (tableFields old new present)) (table old new work extent).size

/-- The returned equality rows contain all nine serialized words with their relocation
tags, their active bits, and the live endpoint's owner in the successor site directory. -/
theorem emit_subdivision :
    ∃ f : Frame σ (Row m np extra × (Unit ⊕ (Fin d' ⊕ Fin 9 × Fin w))),
      f.size ≤ (inputs old new work extent present).size+1+Fintype.card (Row m np extra)*(4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = (inputs old new work extent present).eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = (inputs old new work extent present).eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : Row m np extra),
        let arg := values (tableFields old new present) ((table old new work extent).eval x) r
        1 < 2^w → arg .work+(arg .oldBase+arg .clip)<2^w → arg .extent+arg .newBase<2^w →
        List.ofFn (fun i => (Layer.kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (Layer.command arg) := by
  obtain ⟨f,hf,ha,ho,hw⟩ := Layer.emit d' w (inputs old new work extent present)
  refine ⟨f,hf,ha,ho,?_⟩
  intro x r arg h1 hl hr
  have he : (fun a => value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j))))) = arg := by
    funext a
    simpa only [inputs,Frame.subst_eval] using source_value (tableFields old new present) r a
      ((table old new work extent).eval x)
  have fields := hw x r
  dsimp only at fields
  rw [he] at fields
  have v (a : Layer.Arg) : value (fun j => (inputs old new work extent present).eval x (r,.inr (.inr (a,j)))) = arg a := congrFun he a
  apply fields h1
  · simpa only [v] using hl
  · simpa only [v] using hr

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRegroup

/-! # The true site-major directory after stable sorting the record section -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {s C : ℕ} {Orig : Type} {A : Type*}

/-- Gather each chronological row piece at its real final site. Anchors occur
in increasing final site order and all other public sections retain their slots. -/
def Directory.regroup (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) : Directory (Fin s) Orig C :=
  {D with rows := fun a => (owned a anchor D.sites).flatMap D.rows}

private theorem cell_group_counts (owner : Fin s → Fin C) (atSite : Fin s → Fin s)
    (vals : Fin s → List A) (xs : List (Fin s)) (c : Fin C) :
    (∑ a : Fin s, if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) =
      ((owned c (owner ∘ atSite) xs).flatMap vals).length := by
  induction xs with
  | nil => simp [owned]
  | cons z xs ih =>
    have eqn (a : Fin s) : (if owner a=c then ((owned a atSite (z::xs)).flatMap vals).length else 0) =
        (if a=atSite z then (if owner (atSite z)=c then (vals z).length else 0) else 0) +
        (if owner a=c then ((owned a atSite xs).flatMap vals).length else 0) := by
      by_cases same : a=atSite z
      · subst a; by_cases h : owner (atSite z)=c <;> simp [owned,h]
      · simp [owned,same,Ne.symm same]
    simp only [eqn,Finset.sum_add_distrib,ih]
    by_cases h : owner (atSite z)=c <;> simp [owned,h]

/-- The regrouped directory has exactly the actual original merged number of rows
per cell. The key lookup binds each piece to the cell of its true site anchor. -/
theorem Directory.regroup_counts (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) (c : Fin C) :
    ((D.regroup anchor).cellRecords c).length = (D.cellRecords c).length := by
  have ow : D.owner ∘ anchor = D.owner := funext owner
  change ((owned c D.owner D.sites).flatMap (fun a => (owned a anchor D.sites).flatMap D.rows)).length = _
  rw [sites,← LiveWords.merged_length]
  unfold LiveWords.total
  rw [cell_group_counts,ow,←sites]
  rfl

/-- The source suffix and all box/header/count sections are literally preserved. -/
theorem Directory.regroup_sections (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i) = D.owner i) :
    (D.regroup anchor).headers = D.headers ∧ (D.regroup anchor).boxRows = D.boxRows ∧
      (D.regroup anchor).counts = D.counts ∧ (D.regroup anchor).reportRows = D.reportRows := by
  refine ⟨rfl,rfl,?_,rfl⟩
  simp only [Directory.counts,D.regroup_counts anchor sites owner]

/-- Record fields of each individual source piece in source order, labeled
with the final site that owns it and its actual final cell. -/
def Directory.recordPieces (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    List (Fin s × (Fin C × ℕ)) :=
  D.sites.flatMap fun i => (tag (D.owner i) ((D.rows i).flatMap record)).map (Prod.mk (anchor i))

/-- Erasing the site key gives exactly the original chronological word stream. -/
theorem Directory.recordPieces_words (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) :
    (D.recordPieces anchor).map Prod.snd = D.recordRows := by
  simp [Directory.recordPieces,Directory.recordRows,siteRows,List.map_flatMap,List.map_map,Function.comp_def]

private theorem select_piece (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s) (a : Fin s)
    (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    ((D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      tag (D.owner a) (((D.regroup anchor).rows a).flatMap record) := by
  unfold Directory.recordPieces Directory.regroup
  generalize D.sites = xs
  induction xs with
  | nil => simp [owned,tag]
  | cons i xs ih =>
    by_cases h : anchor i=a
    · have ow : D.owner i = D.owner a := (owner i).symm.trans (congrArg D.owner h)
      simp [List.filterMap_map,Function.comp_def,h,owned,tag,ow,List.flatMap_append]
      simpa [tag,owned,Function.comp_def] using ih
    · simp [List.filterMap_map,h,owned,ih]

/-- The exact site-major target of the Batcher pass, with chronological scalar
order within every site and its actual merged cell key. -/
theorem Directory.recordPieces_sorted (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) (owner : ∀ i, D.owner (anchor i)=D.owner i) :
    (List.finRange s).flatMap (fun a => (D.recordPieces anchor).filterMap fun z => if z.1=a then some z.2 else none) =
      (D.regroup anchor).recordRows := by
  simp only [select_piece D anchor _ owner,Directory.recordRows,siteRows]
  change _ = D.sites.flatMap _
  rw [sites]
  rfl

/-- Both streams have the same number of scalar row words. -/
theorem Directory.regroup_record_length (D : Directory (Fin s) Orig C) (anchor : Fin s → Fin s)
    (sites : D.sites = List.finRange s) : (D.regroup anchor).recordRows.length = D.recordRows.length := by
  let vals := fun i => (D.rows i).flatMap record
  have groups := owned_sum D.sites anchor vals
  have all : ((List.finRange s).flatMap (fun a => (owned a anchor D.sites).flatMap vals)).length =
      ∑ a : Fin s, ((owned a anchor D.sites).flatMap vals).length := by
    simp [List.length_flatMap,List.sum_ofFn,←List.ofFn_eq_map]
  simp only [Directory.recordRows,siteRows_length,Directory.regroup,List.flatMap_assoc]
  change (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum = _
  rw [show (D.sites.map (fun a => ((owned a anchor D.sites).flatMap vals).length)).sum =
      ((List.finRange s).flatMap fun a => (owned a anchor D.sites).flatMap vals).length by simp only [List.length_flatMap]; rw [sites]]
  rw [all,groups,List.length_flatMap]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryLiveRun

/-! # One fixed native geometry table for all branches of the sparse initializer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open PackedHistogram ParseBatchSort Packing.Word Packing.BankPacket VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I] {s C p d k w u : ℕ}

/-- The source stage consists of the single site-word arithmetic frame and the
two histogram frames. Its output labeling depends only on the template. -/
noncomputable def Template.sourcePins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I)) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (T.exists_liveFrame up T.chunkLabels.get).choose

/-- Hardwired reference selected by the static global chunk ordinal. -/
def Template.reference (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → T.Fields) (i : Fin T.chunkLabels.length) : Reference T.atoms.length T.Fields :=
  (T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)

/-- One table for all choices of input, owner cells, and private one-copy bodies. -/
noncomputable def Template.geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :=
  compile (joint (Schema.source C p d (T.sourcePins up))
    (Schema.expression C d fit dest H (T.reference baseOwner pin))) pins

/-- A bound on the compiled literal gate table. The two sort budgets are shared
across all sections; each fixed record operand contributes its own expression size. -/
theorem Template.geometry_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (d : ℕ) (fit : C+T.atoms.length+C ≤ 2^p)
    (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) :
    (T.geometry up baseOwner pin d fit dest H pins).size ≤
      4*(up.size + 1 + (∑ z : T.RowPin, (tape (T.format z.1))[z.2].nodes)*(100*(w+1)^2) +
      2*histogramBudget s C k w + T.atoms.length*(k+w) + T.chunkLabels.length*k + Fintype.card T.Fields*w + 1 +
      2^p*(k+w) + 2^d*k + Fintype.card T.Fields*w + 1 +
      (sortedFrame p k w).size + (sortedFrame d k w).size + 1 + 5*2^d*(100*(w+1)^2)) := by
  have a := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.1
  change (T.sourcePins up).size ≤ _ at a
  have b := Schema.joint_budget (d := d) (T.sourcePins up) fit dest H (T.reference baseOwner pin)
  exact (GeometryFrameEncoding.size_le _ pins).trans (Nat.mul_le_mul_left 4 (b.trans (by omega)))

/-- Running the literal fixed table on an accepted input constructs the actual
compact public source buffer and native chunk directory in RAM for every cell.
The table's source is individual site labels and fixed record operands. Both
the private factors and their repetition counts remain outside the public table. -/
theorem Template.execute_geometry (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (baseOwner : Fin s → Fin C) (pin : Orig → T.Fields) (fit : C+T.atoms.length+C ≤ 2^p)
    (space : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d) (H : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (bank : RoutingISA.Bank w) (mem : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w) (owner : Fin s → Fin C) :
    let t := T.geometry up baseOwner pin d fit l.dest H pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let g := up.eval input
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub mem f a L P l base start src t x → g (.inl (.inr (.inr ()))) = true →
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)), Runs pub mac reconstruct bank mem es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Schema.Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1) (T.arguments args fields) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,bank⟩ mem bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro t input g args fields D nEq mEq layout physical valid keys boxFit rowFit fits literals
  obtain ⟨words,owners,arg,accept⟩ := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2
    input owner keys keysFit boxFit rowFit fits literals
  have own (i : Fin T.chunkLabels.length) : value (fun j => (T.sourcePins up).eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val := by
    have eqn := congrArg (fun a : List (Fin C) => a[i.val]?) (T.chunkLabels_eval owner args fields pin)
    have hi : i.val < (D.referenceRows pin).length := (i.cast mEq).isLt
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,Option.map_some] at eqn
    change some _ = Option.map Prod.fst (D.referenceRows pin)[i.val]? at eqn
    rw [List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at eqn
    exact (owners i).trans (congrArg Fin.val eqn)
  obtain ⟨es,z,mz,π,run,time,buf,unique⟩ := Schema.execute_fixed fit space H (T.reference baseOwner pin)
    (T.sourcePins up) pub mac bank mem f a L P l base start src pins x frameFits stripeFits keysFit sourceFit hd
    header one D pin nEq mEq (T.fixedReference_get baseOwner owner pin args fields) layout physical
    (accept.trans valid) words own
  have he : (fun e => value fun j => (T.sourcePins up).eval input (.inr (.inr (.inl (e,j))))) =
      T.arguments args fields := funext arg
  exact ⟨es,z,mz,π,run,time,he ▸ buf,unique⟩

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryRecordTags

/-! # Recovering the immutable public row format from its relocation tags -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankPacket.Stored

open Inherited CellSparse Word
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0250 (plain port route)

/-- Public constructor and fixed arities of the canonical compact record. -/
inductive Shape where
  | zero | equal | box
  | profile (hist routes : ℕ)
  deriving DecidableEq

/-- Shape of the actual mathematical row, with histogram and route arities. -/
def shape : Record → Shape
  | .zero .. => .zero
  | .equal .. => .equal
  | .box .. => .box
  | .profile _ _ _ h rs => .profile h.length rs.length

private def routeTags : List Kind := [.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

/-- There is one address at the selector and two per route in a profile.
All other public scalar roles, including histogram entries, are immutable. -/
def Shape.tags : Shape → List Kind
  | .zero => [.plain,.plain,.plain,.bitAddress,.plain,.plain]
  | .equal => [.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]
  | .box => [.plain,.boxID,.bitAddress,.plain,.plain]
  | .profile h r => [.plain,.plain,.bitAddress,.plain,.plain,.plain,.plain] ++
      List.replicate h .plain ++ [.plain] ++ (List.replicate r routeTags).flatten

private theorem route_tags (r : Route) : (route r).map Prod.fst = routeTags := rfl

/-- The previously verified frozen-site scalar annotation is exactly this fixed format. -/
theorem marked_tags (r : Record) : (marked r).map Prod.fst = (shape r).tags := by
  cases r with
  | zero | equal | box => rfl
  | profile n p w h rs =>
    have routes : (rs.flatMap route).map Prod.fst = (List.replicate rs.length routeTags).flatten := by
      simp only [List.map_flatMap,route_tags]
      rw [List.flatMap_def]
      simp
    simp [marked,shape,Shape.tags,List.map_append,plain,port,List.map_map,Function.comp_def,routes]

private theorem route_count (n : ℕ) :
    (List.replicate n routeTags).flatten.count Kind.bitAddress = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih]
    change 2+2*n = 2*(n+1)
    omega

private theorem plain_count (n : ℕ) : (List.replicate n Kind.plain).count Kind.bitAddress = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.count_cons]
    exact ih

/-- One public format decoder, evaluated only on the immutable relocation
tags. It does not inspect any numerical operands, including private strings. -/
def decodeShape (tags : List Kind) : Shape :=
  if tags[1]? = some .boxID then .box
  else if tags[2]? = some .bitAddress then
    let r := (tags.count .bitAddress-1)/2
    .profile (tags.length-8-8*r) r
  else if tags.length=6 then .zero else .equal

/-- Every legal canonical sparse format is decoded correctly, including empty
histograms and empty route lists. -/
theorem decode_tags (s : Shape) : decodeShape s.tags = s := by
  cases s with
  | zero | equal | box => rfl
  | profile h r =>
    let ts := (Shape.profile h r).tags
    have len : ts.length = 8+h+8*r := by simp [ts,Shape.tags,routeTags,Nat.mul_comm]; omega
    have count : ts.count .bitAddress = 1+2*r := by
      simp only [ts,Shape.tags,List.count_append,plain_count,route_count]
      rfl
    have first : ts[1]? = some .plain := rfl
    have third : ts[2]? = some .bitAddress := rfl
    change decodeShape ts = _
    rw [decodeShape]
    simp only [first,third,reduceCtorEq,Option.some.injEq,ite_false,ite_true,count,len]
    congr 1 <;> omega

end Packing.BankPacket.Stored

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompleteRouteSubdivision

/-! # Complete charge masks through physical site subdivision and level reindexing -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Crossing Shortening Shortening.Adaptive
open scoped Classical

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L h : ℝ}
    {p : Pack D P bits K} (s : SiteRoutes p I d L)

/-- Equal reduced site coordinates give the same quotient point in every factor. -/
private theorem site_eq_of_reduction (u v : p.layout.Site)
    (hv : reduceMove d (s.origin u) = reduceMove d (s.origin v)) : s.site u = s.site v := by
  apply PiLp.ext
  intro i
  exact congrArg (deckSite d) (congrFun hv i)

/-- A physically uncharged input cable has no equality vertices, and both original
endpoints have the same surface position. Every hop of an active cable is charged. -/
theorem initialPlaced_coversCrossings [CommSemiring K] (hh : 0 < h) (complete : s.CoversCrossings) :
    (s.initialPlacedPack hh).CoversCrossings := by
  rintro ⟨c,j⟩ hne
  change s.active c = true
  by_contra hn
  have hzero : (s.routes h).interior c = 0 := by simp [routes,hn]
  have j0 : j = 0 := Fin.ext (by have := j.isLt; omega)
  have jlast : j = Fin.last ((s.routes h).interior c) := Fin.ext (by simp [hzero,j0])
  apply hne
  change s.physical h ((p.layout.subdivide (s.routes h)).src ⟨c,j⟩) =
    s.physical h ((p.layout.subdivide (s.routes h)).dst ⟨c,j⟩)
  conv_lhs => rw [j0]
  conv_rhs => rw [jlast]
  simp only [Network.subdivide,Fin.cases_zero,Fin.lastCases_last,physical,Sum.elim_inl]
  exact s.site_eq_of_reduction _ _ (not_ne_iff.mp fun h => hn (complete c h))

/-- Relabeling a depth carries the completeness of the original route. -/
theorem CoversCrossings.reindex {d' : ℕ} (complete : s.CoversCrossings) (eqn : d = d') :
    (reindexRoutes eqn s).CoversCrossings := by subst d'; exact complete

/-- A complete input remains complete under identification of its stored dependent pack and route. -/
theorem CoversCrossings.of_heq {d' : ℕ} {p' : Pack D P bits K} (s' : SiteRoutes p' I d' L) (hd : d' = d)
    (hp : p' = p) (hs : HEq s' s) (complete : s.CoversCrossings) : s'.CoversCrossings := by
  subst d'
  subst p'
  cases eq_of_heq hs
  exact complete

end Cover.SiteRoutes

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSupplementResources

/-! # Transport of complete cell resources through the weighted-source append -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- The typed payload reconstructed by the supplemental writer. -/
def appendRows (D : Directory) (extra : List Record) : Directory :=
  {D with records := D.records ++ extra}

private theorem append_blocks (D : Directory) (extra : List Record) (h : ∀ r ∈ extra, Wiring r) :
    (appendRows D extra).blocks = D.blocks := by
  unfold Directory.blocks appendRows
  rw [List.filterMap_append]
  have he : extra.filterMap (fun r => match r with
    | Record.box id base copies stride => some (⟨base,copies,stride,D.boxes.getD id []⟩ : BoxBlock)
    | _ => none) = [] := List.filterMap_eq_nil_iff.mpr (fun r hr => by
      have hw := h r hr
      cases r <;> first | rfl | cases hw)
  exact (congrArg (_ ++ ·) he).trans (List.append_nil _)

/-- Appending genuine wiring costs only its static record mass and leaves
every table traversal, subtotal width and original private factor unchanged. -/
theorem append_static {D : Directory} {M : ℕ} (hD : D.StaticBounds 1026 M)
    (extra : List Record) (h : ∀ r ∈ extra, Wiring r) (hlen : extra.length ≤ 2*(M+1)) :
    (appendRows D extra).StaticBounds 3076 M := by
  have sq : M+1 ≤ (M+1)^2 := by simpa only [pow_two] using Nat.le_mul_of_pos_right (M+1) (Nat.succ_pos _)
  have grow : (appendRows D extra).recordMass = D.recordMass+Directory.recordNodes extra := by
    simp only [appendRows,Directory.recordMass,Directory.recordNodes,List.length_append,List.map_append,List.sum_append]
    omega
  refine ⟨?_,?_,hD.3.trans (Nat.mul_le_mul_right _ (by decide)),hD.4.trans (Nat.mul_le_mul_right _ (by decide))⟩
  · rw [grow,wiring_nodes extra h]
    have he := Nat.mul_le_mul_left 1025 (hlen.trans (Nat.mul_le_mul_left _ sq))
    have hd := hD.1
    omega
  · change sweepMass _ (appendRows D extra).blocks ≤ _
    rw [append_blocks D extra h]
    exact hD.2.trans (Nat.mul_le_mul_right _ (by decide))

/-- Local generator fields and original packet fields obey their respective
limits for the post-supplement payload. -/
theorem append_fields {D : Directory} {p V U : ℕ} (hc : D.CompactFields p V) (hr : Packet.RawFields D p U)
    (hVU : V ≤ U) (extra : List Record) (h : ∀ r ∈ extra, Wiring r)
    (he : ∀ r ∈ extra, Packet.RecordFields r V) (hrows : D.records.length+extra.length ≤ U) :
    (appendRows D extra).CompactFields p V ∧ Packet.RawFields (appendRows D extra) p U := by
  have b := append_blocks D extra h
  refine ⟨⟨hc.privateWires,?_,?_,?_,hc.reports⟩,
    ⟨hr.privateWires,⟨hr.lengths.1,by simpa only [appendRows,List.length_append] using hrows,hr.lengths.2.2⟩,
      hr.boxes,?_,hr.reports⟩⟩
  · change ((appendRows D extra).blocks.map _).sum ≤ _
    rw [b]
    exact hc.visits
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hc.records r hd
    · exact (he r hx).1
  · intro x hx
    rw [b] at hx
    exact hc.boxes x hx
  · intro r hm
    rcases List.mem_append.mp hm with hd|hx
    · exact hr.records r hd
    · exact (he r hx).mono hVU

theorem append_profile {D : Directory} (hd : D.ProfileWidths) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : (appendRows D extra).ProfileWidths := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact wiring_profile (he r hb)

theorem append_format {D : Directory} {H : ℕ} (hH : 9 ≤ H)
    (hd : ∀ r ∈ D.records, (Packet.record r).length ≤ H) (extra : List Record)
    (he : ∀ r ∈ extra, Wiring r) : ∀ r ∈ (appendRows D extra).records, (Packet.record r).length ≤ H := by
  intro r hr
  rcases List.mem_append.mp hr with ha | hb
  · exact hd r ha
  · exact (wiring_words (he r hb)).trans hH

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryRate

/-! # The copied profile, its physical row outputs and all five scratch regions

The charged gate list includes the true history circuit, the sparse emitter and the test
of the unused broadcast bits. The same uniform polylogarithmic bound that pays for the
native reader pays for the complete address reservation above the chosen startup arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork TeamContraction TeamScales GeometryAdvice GeometryAdviceRate Filter

/-- When native words and output fields are nonempty, four copies of the literal packet bit
length pay for every scratch word from the first gate valuation to the final end sentinel. -/
theorem geometry_stop_packet (fresh u k o b w : ℕ) (hb : 1 ≤ b) (hw : 1 ≤ w) :
    Allocation.stop fresh u k o b w ≤ fresh + 4*(packetWords k u o b*w) := by
  have outputs : o ≤ o*b := Nat.le_mul_of_pos_right _ hb
  have copies : packetWords k u o b ≤ packetWords k u o b*w := Nat.le_mul_of_pos_right _ hw
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp GeometryOutput.packetCount
  unfold packetWords at copies ⊢; omega

/-- A geometry charge below the rounded physical clock uses at most one further batch of
`r*n` memory addresses, uniformly in the public circuit and number of processors. -/
theorem eventually_geometry_addresses {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r fresh k u o b W : ℕ), 1 ≤ b → 1 ≤ W →
    ticks k u o b W+packetWords k u o b*W ≤ r*width n γ →
    Allocation.stop fresh u k o b W ≤ fresh+r*n := by
  filter_upwards [eventually_rpow_gap gap 4] with n bound
  intro r fresh k u o b W hb hw charged
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 4*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 4)).trans bound
  calc
    _ ≤ fresh+4*(packetWords k u o b*W) := geometry_stop_packet fresh u k o b W hb hw
    _ ≤ fresh+4*(r*width n γ) := by omega
    _ = fresh+r*(4*width n γ) := by ring
    _ ≤ _ := by gcongr


/-- Reserve the demand directory before the first geometry valuation. Its half of the
`r*n` allowance and the rounded geometry packet fit in the same native address interval. -/
theorem eventually_reserved_geometry {γ : ℝ} (gap : γ < 1) : ∀ᶠ n : ℕ in atTop,
    ∀ (r base reserve k u o b W : ℕ), 2*reserve ≤ r*n → 1 ≤ b → 1 ≤ W →
    packetWords k u o b*W ≤ r*width n γ → Allocation.stop (base+reserve) u k o b W ≤ base+r*n := by
  filter_upwards [eventually_rpow_gap gap 8] with n bound
  intro r base reserve k u o b W reserved hb hw charge
  have floor : (width n γ : ℝ) ≤ (n : ℝ)^γ := Nat.floor_le (by positivity)
  have scale : 8*width n γ ≤ n := by
    apply (Nat.cast_le (α := ℝ)).mp
    simp only [Nat.cast_mul,Nat.cast_ofNat,Real.rpow_one] at bound ⊢
    exact (mul_le_mul_of_nonneg_left floor (by norm_num : (0:ℝ) ≤ 8)).trans bound
  have half : 8*(packetWords k u o b*W) ≤ r*n := calc
    _ ≤ 8*(r*width n γ) := Nat.mul_le_mul_left _ charge
    _ = r*(8*width n γ) := by ring
    _ ≤ _ := Nat.mul_le_mul_left r scale
  have stop := geometry_stop_packet (base+reserve) u k o b W hb hw
  omega

/-- The actual compiled profile table fits its public stripe and the free memory above
startup, while all interpreted gate, bit and output passes are charged at the 0.95 exponent.
The charge counts the concrete Boolean gates and all physical input and output bits. -/
theorem eventually_profile_geometry (D E : ℕ) {α : ℝ} (hα : (95/100:ℝ) < 1-α/3) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      ∀ (p : UniversalMachine.Program) (args regs : ℕ), ∀ᶠ n : ℕ in atTop,
      ∀ {X Y V : Type*} [Fintype X] [Fintype Y] [Fintype V], ∀ {active reserve o b : ℕ} (r W fresh : ℕ)
      (history : Frame (X ⊕ Y) (V ⊕ Unit)) (order : Y ≃ Fin active) (fit : active ≤ reserve)
      (emit : Frame ((X ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : X → Bool),
      1 ≤ r → (r:ℝ) ≤ 2^((n:ℝ)^ω) → 1 ≤ b → 1 ≤ W →
      ((history.size+emit.size+3*(reserve-active)+3+reserve+o*b : ℕ):ℝ) ≤
        A*r*(n:ℝ)^(93/100:ℝ)*(logWidth r n:ℝ)^D → (W:ℝ) ≤ B*(logWidth r n:ℝ)^E →
      let t := geometryTable history order fit emit x
      let bits := packetWords t.size reserve o b*W
      ticks t.size reserve o b W+bits ≤ r*width n (95/100:ℝ) ∧
      Allocation.stop fresh reserve t.size o b W ≤ fresh+r*n ∧
      entryLiteral p (W+1) n (ProcessorSlots.prefixCapacity r args regs W n+1) < literal α n/4 ∧
      bits ≤ r*stripeWidth bits r ∧ stripeWidth bits r ≤ literal α n/8 ∧
      literal α n/4+stripeWidth bits r ≤ literal α n-literal α n/2 := by
  obtain ⟨ω,hω,budget⟩ := eventually_fits D E hα
  refine ⟨ω,hω,fun A B hA hB p args regs => ?_⟩
  filter_upwards [budget A B hA hB p args regs,eventually_geometry_addresses (by norm_num : (95/100:ℝ)<1)] with n pay room
  intro X Y V _ _ _ active reserve o b r W fresh history order fit emit x hr small hb hw size word t bits
  have charge := pay r (history.size+emit.size+3*(reserve-active)+3) t.size reserve o b W hr small hb
    (exportRows_size history order fit emit x) size word
  exact ⟨charge.1,room r fresh t.size reserve o b W hb hw charge.1,charge.2⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionRouteBank

/-! # The initialized transfer bank and relay checks supplied by a complete route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}

/-- A true scheduled processor bank, available before any transmission return exists. -/
def TransferBank.ofScheduled {tab : TableLayout} {row : ℕ → TableRow} {before mt : Memory w} (pub : Arg → Word w)
    (u : Fin (R+1)) (ib hb sb dst : ℕ) (teams : R+1 = tab.teams)
    (widths : wire.width = tableWidth tab row teams) (image : tab.Image row (readings before) (readings mt))
    (al : tab.Allocated w) (ordered : tab.Ordered) (base : (pub 0).val = tab.frame)
    (fields : tab.frameFields (readings before))
    (frame : (G.transferFrame u wire.header dst).At (readings pub) (readings before))
    (fit : (G.transferFrame u wire.header dst).Fits w (pub 0).val)
    (capacity : ∀ x y, wire.header + legLoad al.teamCount (tab.widthMatrix row) x y +
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header dst).capacity)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    : TransferBank G pin ext wire.width w wire.header u := by
  let physical : (G.processorFields u pin ext ib hb sb).ContainsInput mt := fun i hi =>
    (Fin.ext (image.before_records ordered (hi.trans_le inputBefore))).trans (input i hi)
  have schedule := Schedule.of_table image al pub base fields _ (image.broadcast_of_ordered ordered base frame)
    fit teams capacity
  exact ⟨pub,mt,ib,hb,sb,dst,physical,by rw [widths]; exact schedule⟩

/-- The scheduling pass and successful read-only checks supply the actual physical
entry bank of a native transfer. Its frame, table and original processor-tape words
survive below the cell banks. -/
def HistoryBank.ofScheduled {tab : TableLayout} {row : ℕ → TableRow} {before : Memory w} {H : TeamHistory w}
    (u : Fin (R+1)) (ib hb sb dst origin : ℕ) (teams : R+1 = tab.teams)
    (widths : wire.width = tableWidth tab row teams) (image : tab.Image row (readings before) (readings H.initial))
    (al : tab.Allocated w) (ordered : tab.Ordered) (base : (H.pub 0).val = tab.frame)
    (fields : tab.frameFields (readings before))
    (frame : (G.transferFrame u wire.header dst).At (readings H.pub) (readings before))
    (fit : (G.transferFrame u wire.header dst).Fits w (H.pub 0).val)
    (capacity : ∀ x y, wire.header + legLoad al.teamCount (tab.widthMatrix row) x y +
      legLoad al.teamCount (tab.widthMatrix row) y x ≤ (G.transferFrame u wire.header dst).capacity)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput before)
    (inputBefore : (G.processorFields u pin ext ib hb sb).header.length ≤ tab.records)
    (after : tab.ordinals+tab.count ≤ origin) : HistoryBank G pin ext wire.width wire.header u H origin := by
  let A := TransferBank.ofScheduled H.pub u ib hb sb dst teams widths image al ordered base fields frame fit
    capacity input inputBefore
  have protectedField (i : ℕ) (hi : i ≤ 25) :
      frameField (readings H.pub) (readings H.initial) i = readings before (tab.frame+i) := by
    unfold frameField readings; rw [base]; exact image.before_records ordered (by have := ordered.frame; omega)
  obtain ⟨fr,re,wd,ofst,use⟩ := ordered
  refine ⟨A,rfl,rfl,by change (G.processorFields u pin ext ib hb sb).header.length ≤ origin; omega,?_⟩
  change scheduleCeiling (readings H.pub) (readings H.initial) (R+1) ≤ origin
  rw [scheduleCeiling,protectedField 17 (by decide),protectedField 18 (by decide),fields.2.2.2.2.1,fields.2.2.2.2.2.1,teams]
  change max ((H.pub 0).val+26) (max (tab.offsets+tab.teams^3) (tab.used+tab.teams^2)) ≤ origin
  omega

/-- The complete route's sound relay predicate at its entry memory gives every
physical hop comparison used by the receipt theorem. -/
theorem HistoryBank.checked_of_route {tab : TableLayout} {row : ℕ → TableRow} {H : TeamHistory w} {origin dst : ℕ}
    {v : Fin (R+1)} (B : HistoryBank G pin ext wire.width wire.header v H origin)
    (teams : R+1 = tab.teams) (widths : wire.width = tableWidth tab row teams)
    (fit : (G.transferFrame v wire.header dst).Fits w (H.pub 0).val)
    (checked : routingChecks tab row (G.transferFrame v wire.header dst) H.pub fit teams H.initial)
    (u : Fin (R+1)) (p : Hop wire.three wire.width u v) :
    RelayWordAgrees (readings B.initial.pub) (readings B.initial.mem) u v p.1 (p.2.val/(R+1-2)) := by
  rw [B.args,B.memory]
  obtain ⟨f,count,k,records,ws,off,used,ord⟩ := tab
  change R+1 = count at teams
  subst count
  let l : TableLayout := ⟨f,R+1,k,records,ws,off,used,ord⟩
  have hw : wire.width = l.widthMatrix row := widths
  have check : RelayChecks (R+1) (fun x y => l.partnerLength row x v y) (readings H.pub) (readings H.initial) v := checked.2
  have all := (relayChecks_iff_hops l row wire.three v (readings H.pub) (readings H.initial)).mp check
  rw [← hw] at all
  exact all u p

end TeamContraction

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission
open Packing.Directory.ISA (putWords_outside)

/-- The actual native data compiler, shared pair appender, and public scheduler all
preserve the prepared substitution array between the count header and record region.
This covers both an index team's guesses and every clamped zero. -/
theorem SubstitutionAt.through_writers {w : ℕ} {P : Layout} {guess : ℕ → Bool} {m mt : Memory w}
    (initial : SubstitutionAt P guess m) (emit : DataWriter.Layout) (pub : Arg → Word w)
    {g : Cube.SharedRows.Layout} {before : ℕ → ℕ}
    (shared : g.Emitted (readings (DataWriter.publish emit pub m)) before)
    (frame : g.frame = (pub 0).val) (records : g.records = emit.output)
    {tab : TableLayout} {row : ℕ → TableRow} (image : tab.Image row before (readings mt))
    (ordered : tab.Ordered) (out : tab.records = emit.output)
    (header : (pub 0).val+13 < P.ibase) (endAt : P.ibase+P.count ≤ emit.output) : SubstitutionAt P guess mt := by
  intro x hx
  apply Fin.ext
  have lo : P.ibase+x < emit.output := by omega
  have keep := image.before_records ordered (out ▸ lo)
  have other := shared.outside (P.ibase+x) (by rw [frame]; omega)
    (Or.inl (by unfold Cube.SharedRows.Layout.address; rw [records]; omega))
  have wrote : DataWriter.publish emit pub m (P.ibase+x) = m (P.ibase+x) := by
    rw [DataWriter.publish,Function.update_of_ne (by omega : P.ibase+x ≠ (pub 0).val+13),
      putWords_outside _ _ _ _ (Or.inl lo)]
  exact keep.trans (other.trans (congrArg Fin.val (wrote.trans (initial x hx))))

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionReceivedPrivate

/-! # Readback of the original one-copy site descriptions from the true joint wiring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse.Packet.Source (siteString Delivered)

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool) (fit : Fits P lib r w a R link n e)
variable (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (pp lp : ℕ → ℕ × ℕ)
variable (owner : ℕ → Fin (R+1)) (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w)
variable (ib hb sb : Fin (R+1) → ℕ)

local notation "start" => freeStart P lib r w n
local notation "sites" => S.joint D start pack boot geom bootBits geomBits strings
local notation "wired" => wiring P lib sites d link n e fit
local notation "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)
local notation "Transfer" => ReturnedDelivery (wired) pin ext wire D pp lp owner origin stride H PL

/-- A native receipt at every original site's metadata reservation. This directly
retains the field-zero witness from the joint private-source construction, so
private readback only needs the genuine initialized processor literal. -/
theorem joint_private_received (delivery : Transfer) (room : JointRoom D start a boot geom)
    (teams : D.teams = R+1) (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (entry : Fin D.entries) (b : Fin D.description) :
    (H (owner (pp entry).1)).history.val.2.2 (origin+(pp entry).1*stride+(pp entry).2+b.val) =
      Fin.ofNat _ (strings entry b).toNat := by
  obtain ⟨row,mem,j,hj,field,team,proc,off,hc,hs,bit⟩ :=
    D.private_literal_row pp lp (wired).literalHead strings entry b delivery.positive tail short capacity
  let u : Fin (R+1) := ⟨row.team,teams ▸ team⟩
  have count : D.processors = r := (delivery.dimensions u).1
  let p : Fin r := ⟨row.processor,count ▸ proc⟩
  let o : Fin (PL u).literal := ⟨row.offset+j,(delivery.dimensions u).2 ▸ off⟩
  have read := (delivery.receipt row mem j hj u rfl).read
  have src := (delivery.loaded u).literal p o
  change (H u).initial (row.processor*(PL u).stride+(row.offset+j)) =
    TeamTapeInputEmit.headerWord w (((wired).processorFields u pin ext (ib u) (hb u) (sb u)).literal p) (row.offset+j) at src
  have lit := joint_literal_row P lib S D pack boot geom bootBits geomBits strings fit pin ext room u p
    (ib u) (hb u) (sb u)
  rw [lit] at src
  have source : row.sourceBase (PL u)+j = row.processor*(PL u).stride+(row.offset+j) := by
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
  rw [source] at read
  have exactBit : TeamTapeInputEmit.headerWord w
      (List.ofFn (fun x : Fin D.literal => D.literalBit (wired).literalHead strings u p x)) (row.offset+j) =
        Fin.ofNat _ (strings entry b).toNat := by
    simp [TeamTapeInputEmit.headerWord,off,u,p,bit]
  have result := read.trans (src.trans exactBit)
  rw [hc,Nat.add_assoc (origin+(pp entry).1*stride),hs,← Nat.add_assoc (origin+(pp entry).1*stride)] at result
  exact result

/-- The opaque native factor chunk can read its length header and every used factor
bit from the cell's returned physical reservation. -/
theorem joint_sites_delivered (width : ℕ) (fs : Fin D.entries → List CellSparse.Factor)
    (data : ∀ j b, strings j b = siteString width (fs j) b) (delivery : Transfer)
    (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (capacity : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2)) (entry : Fin D.entries) :
    Delivered (description := D.description) (readings (H (owner (pp entry).1)).history.val.2.2)
      (origin+(pp entry).1*stride+(pp entry).2) width (fs entry) := by
  intro b _
  have read := joint_private_received P lib S D pack boot geom bootBits geomBits strings fit pin ext wire pp lp
    owner origin stride H ib hb sb delivery room teams tail short capacity entry b
  change ((H _).history.val.2.2 _).val = _
  rw [read,Fin.val_ofNat,data]
  exact Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionAssignedPayload

/-! # Assigning genuine data and shared bits to their scheduled unordered-pair ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Interpret an assigned row/bit family on the actual public unordered-pair list.
Only positions outside the pair's true demand are padded. -/
noncomputable def TableLayout.recordPayload {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (j : ℕ) : Bool :=
  let key := l.pairKey u.val z.val
  if h : j < l.pairWidth row l.count key then
    let p := (l.recordBitsEquiv row key).symm ⟨j,h⟩
    value p.val.1 p.val.2
  else false

/-- At every transmitted offset this lookup recovers the indicated row and bit,
independently of the ordering of the two endpoints. -/
theorem TableLayout.recordPayload_eq {N : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (value : Fin l.count → ℕ → Bool) (u z : Fin N) (ne : u ≠ z) (i : Fin l.count)
    (first : (row i).first = u.val) (second : (row i).second = z.val) (j : ℕ) (hj : j < (row i).width) :
    l.recordPayload row value (min u z) (max u z) (l.ordinal row i+j) = value i j := by
  let key := l.pairKey (min u z).val (max u z).val
  have hkey : l.pairKey (row i).first (row i).second = key := by
    dsimp [key,TableLayout.pairKey]
    rw [first,second]
    rcases le_total u z with h | h <;> simp [h]
  let p : l.RecordBit row key :=
    ⟨(i,j),fun h => ne (Fin.ext (first.symm.trans (h.trans second))),hkey,hj⟩
  have atKey : l.ordinal row i+j = (l.recordBitsEquiv row key p).val := rfl
  change (if h : l.ordinal row i+j < l.pairWidth row l.count key then
    value ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.1
      ((l.recordBitsEquiv row key).symm ⟨l.ordinal row i+j,h⟩).val.2 else false) = value i j
  rw [atKey,dite_eq_left (l.recordBitsEquiv row key p).isLt,Equiv.symm_apply_apply]

end RoutingISA

namespace Routing

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0013 (source_swap source_endpoint)

/-- Either endpoint of a checked transmission reads the assigned payload, since the
designated source reads it and the physical relay compares its two legs. -/
theorem Checks.hop_payload {N : ℕ} {h : 2 < N} {width : Fin N → Fin N → ℕ} {Header Pad : Type}
    {fixed : Block N} {header : Header} {high payload : Fin N → Fin N → ℕ → Bool}
    {m : Messages h width Header Pad} (checks : Checks h width fixed header high payload m)
    (u v : Fin N) (p : Hop h width u v) :
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val := by
  obtain ⟨_,_,source,relay,_⟩ := checks
  rcases source_endpoint high u p.1 p.2.val with here | other
  · exact source u v p here
  · have src := other.trans (source_swap high u p.1 p.2.val)
    have eq := source p.1 v (otherHop h width p) src
    rw [relay u v p]
    change m.hop p.1 v (otherHop h width p) = payload (min p.1 u) (max p.1 u) p.2.val at eq
    simpa only [min_comm p.1 u,max_comm p.1 u] using eq

end Routing

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Boolean forced by one raw data row before any exterior assignment is chosen.
The ordinary field is the programmed input. The extra field uses the independently
chosen substitute, including the inactive zero padding. -/
def Wiring.dataBit (guess : Fin (R+1) → ℕ → Bool) (row : Packing.Directory.Row) (j : ℕ) : Bool :=
  let u := Fin.ofNat (R+1) row.team
  let off := row.offset+j
  if row.field = 0 then
    if h : row.processor < r then ((G.program ++ List.ofFn (G.literal u ⟨row.processor,h⟩))[off]?).getD false else false
  else
    let x := row.processor*(G.program.length+t)+off
    if u.val=0 ∧ x<d then guess u x else false

/-- Every actual raw data source word is the corresponding Boolean value, both for
ordinary processor literals and for a prepared secondary pin. -/
theorem Wiring.read_dataBit (guess : Fin (R+1) → ℕ → Bool) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ib hb sb : ℕ) (m : Memory w)
    (input : (G.processorFields u pin ext ib hb sb).ContainsInput m)
    (substituted : SubstitutionAt (G.pinLayout u ib hb sb) (guess u) m)
    (row : Packing.Directory.Row) (team : row.team = u.val) (proc : row.processor < r)
    (j : ℕ) (offset : row.offset+j < G.program.length+t) :
    m (row.sourceBase (G.pinLayout u ib hb sb)+j) = Fin.ofNat _ (G.dataBit guess row j).toNat := by
  have caller : Fin.ofNat (R+1) row.team = u := Fin.ext (by rw [team,Fin.val_ofNat,Nat.mod_eq_of_lt u.isLt])
  let L := G.pinLayout u ib hb sb
  by_cases field : row.field=0
  · have read := input.literal (⟨row.processor,proc⟩ : Fin L.processors) (⟨row.offset+j,offset⟩ : Fin L.literal)
    rw [Packing.Directory.Row.sourceBase,ite_eq_left field,Nat.add_assoc]
    apply read.trans
    change Fin.ofNat (2^w) (((G.program ++ List.ofFn (G.literal u ⟨row.processor,proc⟩))[row.offset+j]?).getD false).toNat = _
    unfold Wiring.dataBit
    rw [caller,ite_eq_left field,dite_eq_left proc]
  · let x := row.processor*L.literal+(row.offset+j)
    have lim : x < L.count := (Nat.add_lt_add_left offset _).trans_le
      ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right (G.program.length+t) proc)
    have read := substituted x lim
    rw [Packing.Directory.Row.sourceBase,ite_eq_right field,Nat.add_assoc _ row.offset,Nat.add_assoc]
    change m (L.ibase+x) = _
    rw [read]
    simp only [Wiring.dataBit,ite_eq_right field,caller]
    change (if L.active x then Fin.ofNat _ (guess u x).toNat else 0) = Fin.ofNat _ (if L.active x then guess u x else false).toNat
    split <;> rfl

/-- The assigned value of a table row bit, independently of the exterior. Data rows
use their forced Boolean sources and each shared row uses the expansion assignment. -/
def Wiring.assignedRows (guess : Fin (R+1) → ℕ → Bool) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {count : ℕ} (shared : Fin count → ℕ → Bool) (i : Fin count) (j : ℕ) : Bool :=
  if h : i.val < (D.directory pp lp).length then G.dataBit guess (D.directory pp lp)[i.val] j else shared i j

end TeamContraction

end BorderVNP
end Computability
end OAI

end
