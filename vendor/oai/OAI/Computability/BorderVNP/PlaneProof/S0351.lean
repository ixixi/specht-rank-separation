module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0219
public import OAI.Computability.BorderVNP.PlaneProof.S0341
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0259

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFieldBoundSites

/-! # Independent local address and global identifier bounds after placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

omit [NeZero D] in
/-- A paid table's actual key addresses are bounded by the fixed paid identity.
Only the binary global directory positions use the separate identifier bound. -/
theorem paid_splitFields (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site) {V U : ℕ}
    (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U) :
    (PaidBox.tableFactor e position a v).FieldBound V ∧ (PaidBox.tableFactor e position a v).IDBound U := by
  have tab := factor_mono (paid_tableBound e position a v) localCap
  simp only [Factor.TableBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,List.length_ofFn] at tab
  simp only [Factor.FieldBound,Factor.TableBound,Factor.IDBound,PaidBox.tableFactor,CellBox.factor,CellBox.rows,
    List.length_ofFn,List.forall_mem_ofFn_iff]
  exact ⟨⟨tab,fun i => i.isLt.le.trans tab.1⟩,fun _ => ids _⟩

variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- Transport the independent bounds through all actual constructors of a geometric
shortening stage. Record relocation and copy count affect neither stored field. -/
theorem roundSites_splitFields {V U : ℕ} (localCap : tableLimit e ≤ V) (ids : ∀ z, position z ≤ U)
    (prior : ∀ v, (old v).SplitFields V U) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).SplitFields V U := by
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact prior v
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ ([] : List (List Factor)), ∀ f ∈ fs, f.FieldBound _ ∧ f.IDBound _
    simp
  · change ∀ fs ∈ [[PaidBox.tableFactor e position i v]], ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U
    simpa only [List.forall_mem_singleton] using paid_splitFields e position i v localCap ids

/-- The final true compiler directory preserves both relative fields and the original
global paid-table identifiers through its stable table merge. -/
theorem sortedDirectory_splitFields {dim ns₁ ne₁ np₁ V U : ℕ} {P₁ : Type*} [Fintype P₁] {widths : P₁ → ℕ}
    (N : Network dim P₁ widths) (cell : N.Site → ℕ) (sites : N.Site ↪ Fin ns₁) (edges : N.Edge ↪ Fin ne₁)
    (ports : P₁ ↪ Fin np₁) (owner : Fin ns₁ → ℕ) (state : N.Site → Site) (c : ℕ) (reports : List (List ℕ))
    (bounds : ∀ v, (state v).SplitFields V U) :
    ∀ fs ∈ (FinalCell.directory owner N cell sites edges ports state c reports).boxes,
      ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound U := by
  intro fs h
  change fs ∈ (FinalCell.sites sites owner c).flatMap (fun v => (state v).boxes) at h
  obtain ⟨v,_,hv⟩ := List.mem_flatMap.mp h
  exact bounds v fs hv

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionRelayCounts

/-! # Exact input and fiber cardinalities of an interior relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing
open scoped Classical

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (routes : N.WireRoutes)
local notation "G" => N.subdivide routes
variable (edgeID : (N.subdivide routes).Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (j : (e : N.Edge) × Fin (routes.interior e))

omit [Fintype P] in
private theorem from_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).src ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (rightHop N routes j).val := by
  induction t using Fin.cases with
  | zero => intro h; cases h
  | succ u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.cases_succ] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem to_relay (e : N.Edge) (t : Fin (routes.interior e+1)) :
    (N.subdivide routes).dst ⟨e,t⟩ = .inr j → (⟨e,t⟩ : (N.subdivide routes).Edge) = (leftHop N routes j).val := by
  induction t using Fin.lastCases with
  | last => intro h; simp [Network.subdivide] at h
  | cast u =>
    intro h
    have eq : (⟨e,u⟩ : (e : N.Edge) × Fin (routes.interior e)) = j := Sum.inr.inj (by
      simpa only [Network.subdivide,Fin.lastCases_castSucc] using h)
    subst j
    rfl

omit [Fintype P] in
private theorem incident (h : Incident G (.inr j)) :
    h = leftHop N routes j ∨ h = rightHop N routes j := by
  rcases h.property with hs | hd
  · exact .inr (Subtype.ext (from_relay N routes j h.val.1 h.val.2 hs))
  · exact .inl (Subtype.ext (to_relay N routes j h.val.1 h.val.2 hd))

omit [Fintype P] in
private theorem apart : leftHop N routes j ≠ rightHop N routes j := by
  intro same
  have h := congrArg (fun c : Incident G (.inr j) => c.val.2.val) same
  change j.2.val = j.2.val+1 at h
  omega

private def inputLane (h : Fin (N.width j.1) ⊕ Fin (N.width j.1)) : InputLane G (.inr j) :=
  h.elim (fun k => .inl ⟨leftHop N routes j,k⟩) (fun k => .inl ⟨rightHop N routes j,k⟩)

/-- An interior relay has exactly two incident width-w words and no attached ports,
even if the original routed edge is a self-loop. -/
theorem relay_incoming : incoming G (.inr j) = 2*N.width j.1 := by
  classical
  have bij : Function.Bijective (inputLane N routes j) := by
    constructor
    · rintro (a|a) (b|b) h
      · apply congrArg Sum.inl
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1).elim
      · exact (apart N routes j (Sigma.mk.inj (Sum.inl.inj h)).1.symm).elim
      · apply congrArg Sum.inr
        exact eq_of_heq (Sigma.mk.inj (Sum.inl.inj h)).2
    · rintro (⟨h,k⟩ | ⟨p,k⟩)
      · rcases incident N routes j h with rfl | rfl
        · exact ⟨.inl k,rfl⟩
        · exact ⟨.inr k,rfl⟩
      · cases p.property
  have card := Fintype.card_congr ((Equiv.ofBijective _ bij).trans (sourceOrder G (Fintype.equivFin _).toEmbedding (Fintype.equivFin _).toEmbedding (.inr j)))
  simp only [Fintype.card_sum,Fintype.card_fin] at card
  omega

/-- Count the work assignments in every fiber: one exactly for equal words and the
empty observation list, zero otherwise. -/
theorem relay_fiber_card (z : ∀ h : Incident G (.inr j), Fin ((N.subdivide routes).width h.val) → Bool)
    (x : ∀ p : Attached G (.inr j), Fin (bits p.val) → Bool) (obs : List (Bool × Option ℕ)) :
    Nat.card ((relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs) =
      if z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = [] then 1 else 0 := by
  let S := (relaySite N routes edgeID portID j).Fiber (inputWords G edgeID portID (.inr j) z x) obs
  have sub : Subsingleton S := by
    change Subsingleton {g : Fin 0 → Bool // _}
    infer_instance
  by_cases h : z (leftHop N routes j) = z (rightHop N routes j) ∧ obs = []
  · rw [ite_eq_left h]
    let _ : Nonempty S := (relay_fiber_nonempty N routes edgeID portID j z x obs).mpr h
    change Nat.card S = 1
    exact Nat.card_of_subsingleton (Classical.choice (inferInstance : Nonempty S))
  · rw [ite_eq_right h]
    let _ : IsEmpty S := not_nonempty_iff.mp (fun e => h ((relay_fiber_nonempty N routes edgeID portID j z x obs).mp e))
    change Nat.card S = 0
    exact Nat.card_of_isEmpty

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOrderedPins

/-! # Complete site-major sparse source frame for the final geometry pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open ParseBatchSort Packing.BankPacket Packing.Word VPVNP.VerifierNetwork SiteWords
variable {s C k w q b : ℕ} {σ E I Orig : Type} [Fintype σ] [Fintype E] [Fintype I]

private noncomputable def withAnchors (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) :
    Frame σ (SiteSort.Input T.atoms.length T.chunkLabels.length T.recordSlots.length q k w T.Fields) :=
  (Crossing.parallelFrame (T.sourcePins up) anchors).select (Sum.map id (fun z => (T.recordSlots.get z.1,z.2)))

/-- The static source frame now includes the additional stable sort by real final
site ID. The source layout, capacity and selection pins are fixed once. -/
noncomputable def Template.orderedPins (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    Frame σ (Schema.Pins T.atoms.length T.chunkLabels.length k w T.Fields) :=
  (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).subst (withAnchors T up anchors)

/-- Incremental cost beyond the live source pins and the actual site-anchor frame. -/
theorem Template.orderedPins_size (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) :
    (T.orderedPins up anchors baseOwner fit pad).size ≤ (T.sourcePins up).size+anchors.size+
      2^b*(q+(w+k))+(sortedFrame b q (w+k)).size := by
  have h := SiteSort.frame_size (M := T.chunkLabels.length) (k := k) (w := w) (E := T.Fields)
    (T.recordRoom baseOwner) fit ⟨s,pad⟩
  simp only [Template.orderedPins,Frame.subst_size,withAnchors,Frame.select_size,Crossing.parallelFrame_size]
  omega

/-- Each physical word is now the word of the true final site-major directory.
Only the original public numerical fields, real site ID pins and live cell
labels are needed. The record block may contain repeated equal words. -/
theorem Template.orderedPins_values (T : Template E I Orig s C) (up : Frame σ (Base s k w E I))
    (anchors : Frame σ (Fin s × Fin q)) (baseOwner : Fin s → Fin C)
    (fit : T.recordSlots.length ≤ 2^b) (pad : s < 2^q) (wide : 2^b ≤ 2^(w+k))
    (x : σ → Bool) (owner : Fin s → Fin C) (anchor : Fin s → Fin s)
    (linked : ∀ i, owner (anchor i) = owner i)
    (real : ∀ i, value (fun j => anchors.eval x (i,j)) = (anchor i).val) :
    let g := up.eval x
    let args := fun e => value fun j => g (.inl (.inr (.inl (e,j))))
    let fields := fun i e => value fun j => g (.inr (i,e,j))
    let D := T.directory owner args fields
    let G := D.regroup anchor
    let f := (T.orderedPins up anchors baseOwner fit pad).eval x
    (∀ i, value (fun j => g (.inl (.inl (i,j)))) = (owner i).val) → C < 2^k →
    (∀ c, (D.cellBoxes c).length < 2^w) → (∀ c, (D.cellRecords c).length < 2^w) →
    (∀ z : T.RowPin, ((tape (T.format z.1))[z.2.val]).Fits w (fields z.1)) →
    (∀ i : Fin T.atoms.length, ∀ n, T.atoms[i.val].2 = .literal n → n < 2^w) →
    (∀ i : Fin T.atoms.length, (G.words[i.val]?).map (fun z => (z.1.val,z.2)) = some (SiteSort.pair f i)) ∧
      ∀ z, f (.inr z) = (T.sourcePins up).eval x (.inr z) := by
  intro g args fields D G f keys keysFit boxes rows fits literals
  let data := (withAnchors T up anchors).eval x
  let pre := D.headers++D.boxRows++D.counts
  let raw := D.recordPieces anchor
  have left (z) : data (.inl z) = (T.sourcePins up).eval x z := by simp [data,withAnchors]
  have right (i : Fin T.recordSlots.length) (j) :
      data (.inr (i,j)) = anchors.eval x (T.recordSlots.get i,j) := by simp [data,withAnchors]
  have trueWord := (T.exists_liveFrame up T.chunkLabels.get).choose_spec.2 x owner keys keysFit boxes rows fits literals
  have nums (i : Fin T.atoms.length) :
      (pre++raw.map Prod.snd++D.reportRows)[i.val]?.map (fun z => (z.1.val,z.2)) =
        some (SiteSort.pair (fun z => data (.inl z)) i) := by
    simp only [raw,D.recordPieces_words,pre,SiteSort.pair,left]
    exact trueWord.1 i
  have ids (i : Fin T.recordSlots.length) : (raw[i.val]?).map (fun z => z.1.val) =
      some (value fun j => data (.inr (i,j))) := by
    have key := congrArg (fun ys : List (Fin s) => ys[i.val]?) (T.recordSlots_keys (cells := owner) anchor args fields)
    have bound : i.val < raw.length := (T.recordSlots_length (owner := owner) anchor args fields).symm ▸ i.isLt
    change (raw[i.val]?).map _ = _
    change (T.recordSlots.map anchor)[i.val]? = (raw.map Prod.fst)[i.val]? at key
    simp only [List.getElem?_map,List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem bound,Option.map_some,
      Option.some.injEq] at key
    simp only [List.getElem?_eq_getElem bound,Option.map_some,right,real,List.get_eq_getElem,key]
  obtain ⟨ordered,rest⟩ := SiteSort.splice_values pre D.reportRows raw (T.recordStart_eq owner args fields)
    (T.recordSlots_length anchor args fields) (T.recordRoom baseOwner) fit pad data wide nums ids
  obtain ⟨headers,boxRows,counts,report⟩ := D.regroup_sections anchor rfl linked
  have words : pre++((List.finRange s).flatMap (fun a => raw.filterMap (fun z => if z.1=a then some z.2 else none)))++
      D.reportRows = G.words := by
    rw [D.recordPieces_sorted anchor rfl linked]
    simp only [G,Directory.words,headers,boxRows,counts,report,pre]
  have ef : f = (SiteSort.frame (T.recordRoom baseOwner) fit ⟨s,pad⟩).eval data := by
    funext z
    exact Frame.subst_eval _ _ _ _
  rw [ef]
  refine ⟨?_,fun z => (rest z).trans (left (.inr z))⟩
  intro i
  have read := ordered i
  rw [words] at read
  exact read

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRetainedFields

/-! # Original box data at its retained site in the selected sorted history

The two record fields on an old vertex are inherited exactly. This follows
the same successive site embeddings that identify an original processor box
at the terminal public tile. Newly created histogram vertices do not alter
the descriptor or payload of any of these retained boxes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing CellEntries
open PackedHistoryCircuit.Normalized
open scoped Classical
attribute [local instance] portFintype

section Abstract

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m}

/-- The old descriptor and private payload at a particular site. -/
def boxFields {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (data : RecordData N) (v : N.Site) : ℕ × ℕ := (data.prior v,data.payload v)

omit [NeZero D] [Fintype P] [Field K] in
private theorem afterSave {d rows : ℕ} (result dst : PlacedPack D P bits K I d)
    (number : result.pack.layout.Edge ↪ Fin rows) (eq : dst = result.dense number)
    (data : RecordData (result.dense number).pack.layout) (v : result.pack.layout.Site) :
    let saved : Storage result.pack.layout dst.pack.layout := by rw [eq]; exact Storage.dense _ number
    boxFields (transferData eq.symm data) (saved.site v) = boxFields data v := by
  subst dst
  rfl

variable {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
variable {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
variable (F : PackedHistoryCircuit.Normalized.Program (B := B) e view) (names : F.SaveNames)

omit [Fintype P] in
set_option maxHeartbeats 1200000 in
/-- A retained site of any child carries both of its original fields after
the incoming sort, histogram replacement, and outgoing sort. -/
theorem saveFields (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (fields : ∀ j, RecordData (view i.val (c j)).pack.layout) (j : Fin k) (v : (view i.val (c j)).pack.layout.Site) :
    boxFields (F.saveData names i c q fields)
      ((namesStorage F names i c q).site ((normalizedStage e (F.stage i c) q).site ⟨j,v⟩)) = boxFields (fields j) v := by
  let s := F.stage i c
  let y := s.result e q
  let r : RecordData (y.dense (names.number i c q)).pack.layout :=
    ⟨s.resultPrior e q (fun j => (fields j).prior),s.resultPayload e q (fun j => (fields j).payload)⟩
  exact afterSave y (view (i.val+1) (F.advance i c q)) _ (names.stored i c q) r
    ((normalizedStage e s q).site ⟨j,v⟩)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- The retained field pair at every nested original vertex, traced through
the same concrete sorted choices as the terminal tensor. -/
theorem nestedFields (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat)
    (v : (parallelLeaves (fun x => (view 0 x).pack) n (leavesEquiv k (A 0) n flat)).layout.Site) :
    let z := originalNames (fun x => (view 0 x).pack) n flat v
    boxFields (F.replayRecords names n hn flat fields q)
      ((normalizedAncestry F (namesStorage F names) n hn (leavesEquiv k (A 0) n flat) q).site v) =
      boxFields (fields z.1) z.2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases v with ⟨j,v⟩
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let data (j : Fin k) := fun x => fields (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords names n (by omega) (sub j) (data j) (q.1 j)
    let h := normalizedAncestry F (namesStorage F names) n (by omega) (leavesEquiv k _ n (sub j)) (q.1 j)
    exact (saveFields F names i c q.2 r j (h.site v)).trans (ih (by omega) (sub j) (data j) (q.1 j) v)

omit [Fintype P] in
set_option maxHeartbeats 1500000 in
/-- On the native terminal histogram the fields at the original row-major
leaf host agree exactly with the incoming original fields. -/
theorem flatFields (flat : Fin (k^b) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (q : F.Hist flat) (i : Fin (k^b)) (v : (view 0 (flat i)).pack.layout.Site) :
    boxFields (F.replayRecords names b le_rfl flat fields q)
      ((normalizedHosts F (namesStorage F names) flat q).site ⟨i,v⟩) = boxFields (fields i) v := by
  let order := originalNames (fun x => (view 0 x).pack) b flat
  let z : (parallelPacks fun i => (view 0 (flat i)).pack).layout.Site := ⟨i,v⟩
  have he := nestedFields F names b le_rfl flat fields q (order.symm z)
  change _ = boxFields (fields (order (order.symm z)).1) (order (order.symm z)).2 at he
  rw [order.apply_symm_apply] at he
  exact he

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPackEq {p y : Pack D P bits K} (eq : p = y) (data : RecordData p.layout)
    (v : p.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.layout) eq) data)
      ((Retains.ofEq (congrArg Pack.layout eq)).site v) = boxFields data v := by cases eq; rfl

omit [NeZero D] [Fintype P] [Field K] in
private theorem atPlacedEq {d : ℕ} {p y : PlacedPack D P bits K I d} (eq : p = y)
    (data : RecordData p.pack.layout) (v : p.pack.layout.Site) :
    boxFields (cast (congrArg (fun z => RecordData z.pack.layout) eq) data)
      ((Retains.ofEq (congrArg (fun z => z.pack.layout) eq)).site v) = boxFields data v := by cases eq; rfl

end Abstract

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] {bits : P → ℕ} {e : PaidIdentity K D m}
variable {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type*}
variable {view : S.GeometricView d P bits A} (F : S.EnrichedProgram d view) (names : F.SaveNames)
variable {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
variable (flat : Fin (S.fanIn^S.rounds) → A 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
variable (original : ∀ i, (initial i).pack = input i) (fields : ∀ i, RecordData (input i).layout)

/-- The original pair of fields at a retained vertex is preserved by the
particular geodesic subdivision installed at this public leaf. -/
theorem installedFields (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields ((initial i).installedData data) ((enrichedInstalledHosts flat initial original i).site v) =
      boxFields (fields i) v := by
  let f := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let orig := Retains.ofEq (congrArg Pack.layout (original i).symm)
  let r := (initial i).routes
  let stored : RecordData (r.initialPlacedPack S.radius_pos).pack.layout :=
    ⟨Sum.elim f.prior (fun _ => 0),Sum.elim f.payload (fun _ => 0)⟩
  exact (atPlacedEq (initial i).realizes.symm stored (Sum.inl (orig.site v))).trans
    (atPackEq (original i).symm (fields i) v)

set_option maxHeartbeats 1000000 in
/-- Every original bottom-site descriptor and payload reaches its real
retained host in the normalized histogram, even when the state carries
additional private-box metadata and public circuit words. -/
theorem originalFields (q : F.Hist flat) (i : Fin (S.fanIn^S.rounds)) (v : (input i).layout.Site) :
    let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
    boxFields (F.siteRecords names flat initial data q) ((enrichedHistoryHosts F flat initial original names q).site ⟨i,v⟩) =
      boxFields (fields i) v := by
  let data (i) := cast (congrArg (fun z : Pack D P bits K => RecordData z.layout) (original i).symm) (fields i)
  let root := (enrichedInstalledHosts flat initial original i).site v
  exact (flatFields F names flat (fun j => (initial j).installedData (data j)) q i root).trans
    (installedFields flat initial original fields i v)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellFields

/-! # Raw and local numeric bounds for the final sorted physical cell

The ordered private box directory keeps the original gadget identifiers. Only
the field bound on local wire addresses enters the expanded generator clock.
The public rows include each retained site program, its actual relocated box
prefix, and every physical cable/argument tie.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing Shortening CellSparse CellAddresses InheritedBank BankBoxOrdinal DiagonalTallyCellReports
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0332 (off)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

variable {D s n p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin n)
  (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site)

/-- All internally guessed cable bits and the allocated persistent site slabs. -/
noncomputable def privateBits (c : ℕ) := guessedSize N cell c + siteSize N cell c (fun v => (state v).size)

/-- The count block immediately follows all the physical external ports. -/
noncomputable def countBase (c : ℕ) := privateBits N cell state c + suppliedSize N cell c

private theorem count_addresses (b g w : ℕ) {bs : List ℕ} (h : bs ∈ countFields b g w) :
    bs.length = w ∧ ∀ x ∈ bs, x < b+g*w := by
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
  refine ⟨List.length_ofFn,?_⟩
  intro x hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  have h : (i.val+1)*w ≤ g*w := Nat.mul_le_mul_right _ i.isLt
  rw [Nat.add_mul,Nat.one_mul] at h
  have hj := j.isLt
  omega

private theorem firstBox_le {c : ℕ} {v : N.Site} (hv : v ∈ sites siteID owner c)
    (reports : List (List ℕ)) : firstBox siteID owner state v ≤
    (directory owner N cell siteID edgeID portID state c reports).boxes.length := by
  rw [directory_boxes,table_length,← site_owner siteID owner hv]
  unfold firstBox base
  apply Finset.sum_le_sum
  intro i _
  split_ifs with ha hb hb
  · rfl
  · exact False.elim (hb ha.1)
  all_goals exact Nat.zero_le _

private theorem mem_sum {i : ℕ} {xs : List ℕ} (h : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right _ _
    · exact (ih h).trans (Nat.le_add_left _ _)

private theorem factor_count (fs : List Factor) : fs.length ≤ (fs.map Factor.staticMass).sum := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    have h : 1 ≤ f.staticMass := by
      cases f with
      | truth ws rs | sign ws rs | gadget ws rs => exact Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
      | unary => exact le_refl 1
    simpa only [List.length_cons,List.map_cons,List.sum_cons,Nat.add_comm fs.length 1] using Nat.add_le_add h ih

private theorem box_sizes (D : Directory) :
    D.boxes.length ≤ Packet.storedMass D ∧ ∀ fs ∈ D.boxes, fs.length ≤ Packet.storedMass D := by
  refine ⟨Nat.le_add_right ..,fun fs hs => (factor_count fs).trans ?_⟩
  let m := fun xs : List Factor => (xs.map Factor.staticMass).sum
  have hm : m fs ∈ D.boxes.map m := List.mem_map.mpr ⟨fs,hs,rfl⟩
  exact (mem_sum hm).trans (Nat.le_add_left _ D.boxes.length)

/-- The canonical cell subtotal word needs exactly the bits of a binary
integer up to the supplied cap. This bound applies directly to the selected,
merged and physically tied cell directory. -/
theorem directory_report_width (c gadgets cap order r : ℕ) (hr : 1 ≤ r) (hc : cap ≤ order) :
    ∀ bs ∈ (directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets (Nat.clog 2 (cap+1)))).reportedCounts,
      bs.length ≤ TeamScales.logWidth r order := by
  intro bs h
  rw [countField_length _ _ _ h,Packet.Emit.Finish.countWidth_eq]
  exact (Nat.size_le_size hc).trans (CellMacro.Generator.size_le_logWidth order r hr)

/-- The actual final merged packet meets both numeric restrictions of the
native compiler. The arbitrary global gadget ID bound occurs only in the
raw packet bound, which the native routine measures by its binary width. -/
theorem compiler_fields (c gadgets digits M E Z high : ℕ)
    (ho : ∀ v, owner (siteID v) = cell v) (hin : ∀ v, (state v).incoming = incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M)
    (hexp : load N cell state c true ≤ M) (hg : gadgets ≤ M+1) (hd : digits ≤ M+1)
    (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hfactors : ∀ v ∈ sites siteID owner c, ∀ fs ∈ (state v).boxes, ∀ f ∈ fs,
      f.FieldBound (4*(M+E+1)^3) ∧ f.IDBound high) :
    let q := privateBits N cell state c
    let V := 4*(M+E+1)^3
    let dir := directory owner N cell siteID edgeID portID state c
      (countFields (countBase N cell state c) gadgets digits)
    dir.CompactFields q V ∧ Packet.RawFields dir q (max V high) := by
  let q := privateBits N cell state c
  let base := countBase N cell state c
  let rs := countFields base gadgets digits
  let dir := directory owner N cell siteID edgeID portID state c rs
  let V := 4*(M+E+1)^3
  change dir.CompactFields q V ∧ Packet.RawFields dir q (max V high)
  have hbank : base ≤ 3*M := (merged_bank_capacity N state cell c hin).trans (Nat.mul_le_mul_left _ hexp)
  have hq : q ≤ base := Nat.le_add_right ..
  have hW : 1 ≤ M+E+1 := by omega
  have hsquare : (M+1)^2 ≤ (M+E+1)^3 :=
    (Nat.pow_le_pow_left (by omega) 2).trans (Nat.pow_le_pow_right hW (by decide))
  have hM : M+1 ≤ (M+E+1)^3 :=
    (show M+1 ≤ M+E+1 by omega).trans (Nat.le_self_pow (by decide) _)
  have cap : base+gadgets*digits ≤ V := by
    rw [pow_two] at hsquare
    have hgd := (Nat.mul_le_mul hg hd).trans hsquare
    dsimp only [V]; omega
  have hsmall : 3*M+1 ≤ V := by dsimp only [V]; omega
  have hstore := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.1.trans hpub
  have hvisit := (directory_load owner N cell siteID edgeID portID state c rs ho hschema).2.2.2.trans hexp
  obtain ⟨_,_,hlen,hreports,_⟩ := compiler_static N cell siteID edgeID portID owner state c base gadgets digits M E
    ho hschema hpub hexp hg hd
  have length := box_sizes dir
  have box : ∀ fs ∈ dir.boxes, fs.length ≤ V ∧ ∀ f ∈ fs, f.FieldBound V ∧ f.IDBound high := by
    intro fs hm
    refine ⟨(length.2 fs hm).trans (hstore.trans (by dsimp only [V]; omega)),?_⟩
    change fs ∈ (sites siteID owner c).flatMap (fun v => (state v).boxes) at hm
    obtain ⟨v,hv,hfs⟩ := List.mem_flatMap.mp hm
    exact hfactors v hv fs hfs
  have row : ∀ r ∈ dir.records, Packet.RecordFields r V := by
    intro r hr
    change r ∈ (sites siteID owner c).flatMap (fun v =>
      (state v).placedRows (off N cell siteID state v) (firstBox siteID owner state v) ++
        binding N cell siteID edgeID portID state v) at hr
    obtain ⟨v,hv,hr⟩ := List.mem_flatMap.mp hr
    have he := (ho v).symm.trans (site_owner siteID owner hv)
    rcases List.mem_append.mp hr with hp | ht
    · have hf := siteBase_fits N cell (cell v) siteID (fun i => (state i).size) ⟨v,rfl⟩
      have h0 : off N cell siteID state v ≤ privateBits N cell state (cell v) :=
        (Nat.le_add_right _ _).trans hf
      rw [he] at h0
      have h1 := (firstBox_le N cell siteID edgeID portID owner state hv rs).trans (length.1.trans hstore)
      exact ((state v).placed_recordFields (hscalar v hv) _ _ r hp).mono
        ((Nat.add_le_add_right (max_le (h0.trans (hq.trans hbank)) (by omega : firstBox siteID owner state v ≤ 3*M)) Z).trans hz)
    · have h := Placement.ties_recordFields N cell (cell v) siteID edgeID portID state ⟨v,rfl⟩ (hin v) r ht
      change Packet.RecordFields r (countBase N cell state (cell v)+1) at h
      rw [he] at h
      exact h.mono ((Nat.add_le_add_right hbank 1).trans hsmall)
  have rep : ∀ bs ∈ dir.reportedCounts, bs.length ≤ V ∧ ∀ i ∈ bs, i ≤ V := by
    intro bs hb
    obtain ⟨hl,ha⟩ := count_addresses base gadgets digits hb
    exact ⟨hl.le.trans (hd.trans (by dsimp only [V]; omega)),fun i hi => (ha i hi).le.trans cap⟩
  have hqv := hq.trans (hbank.trans (by omega : 3*M ≤ V))
  refine ⟨dir.compact_of_local hqv (hvisit.trans (by omega)) row (fun fs hf =>
    ⟨(box fs hf).1,fun f h => ((box fs hf).2 f h).1⟩) rep,?_⟩
  have vl : V ≤ max V high := le_max_left ..
  refine ⟨hqv.trans vl,⟨length.1.trans (hstore.trans (by omega)),hlen.trans vl,hreports.trans vl⟩,?_,
    fun r hr => (row r hr).mono vl,fun bs hb => ⟨(rep bs hb).1.trans vl,fun i hi => ((rep bs hb).2 i hi).trans vl⟩⟩
  intro fs hm
  refine ⟨(box fs hm).1.trans vl,fun f hf => ?_⟩
  obtain ⟨hfield,hids⟩ := (box fs hm).2 f hf
  exact ⟨hfield.mono vl,hids.mono (le_max_right ..)⟩

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingControls

/-! # Publishing the secondary task controls from the geometry advice

Each bit of a length-dependent control word references one of the same two
constant wires already present in the public sewing stage. Thus the allocation
addresses in the controls do not influence the length of the compiled gate
program. The fixed RAM interpreter places the vector immediately after the
owned-cell and original-site views.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open VPVNP VPVNP.VerifierNetwork VPVNP.BurstRAM GeometryFrameEncoding ParseBatchSort
open ParseBatchCounts (numberWords value_encode)
open CellAddressCircuit Diagonal.ExternalSew.FieldExport RoutingISA DiagonalResidueRAM

variable {σ γ : Type*} [Fintype σ] [Fintype γ] {s m n C d k w J A v o W u : ℕ}

/-- Only constant output references depend on the control-word values. -/
noncomputable def controlWords (controls : Fin v → Fin (2^w)) : Frame (σ ⊕ Bool) (Fin v × Fin w) :=
  Frame.initial fun ij => .inr ((numberWords w).symm (controls ij.1) ij.2)

/-- Prefix the caller's remaining results with the control words without adding gates. -/
noncomputable def withControls (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    Frame (σ ⊕ Bool) (Outputs (v+o) w) :=
  rest.withInput.select (Sum.elim
    (fun p => Fin.addCases (fun i => Sum.inl (.inr ((numberWords w).symm (controls i) p.2)))
      (fun i => Sum.inr (.inl (i,p.2))) p.1) (fun j => Sum.inr (.inr j)))

@[simp] theorem withControls_first (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin v) (j : Fin w) :
    (withControls controls rest).eval y (.inl (i.castAdd o,j)) = (controlWords controls).eval y (i,j) := by
  simp [withControls,controlWords]

@[simp] theorem withControls_rest (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) (i : Fin o) (j : Fin w) :
    (withControls controls rest).eval y (.inl (Fin.natAdd v i,j)) = rest.eval y (.inl (i,j)) := by simp [withControls]

@[simp] theorem withControls_valid (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (y : σ ⊕ Bool → Bool) : (withControls controls rest).eval y (.inr ()) = rest.eval y (.inr ()) := by
  simp [withControls]

@[simp] theorem withControls_size (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w)) :
    (withControls controls rest).size = rest.size := rfl

/-- The wired reference is interpreted as the exact unsigned length-dependent word. -/
theorem control_value (source : Frame γ σ) (y : γ → Bool) (controls : Fin v → Fin (2^w)) (i : Fin v) :
    value (fun j => (controlWords controls).eval ((withSewnFields source).eval y) (i,j)) = (controls i).val := by
  simp only [controlWords,Frame.initial_eval,withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inr,id_eq]
  exact value_encode _

/-- Canonical address for frame 92, after the live placement and the three marker arrays. -/
def controlsBase (origin m C J A : ℕ) := (bases origin m C J).livePairs+2*A+C+J+C

/-- All addressed control words, including the tail capacity, sort directories,
arena starts and field widths, come from the actual geometry output. -/
theorem controls_at (F : Fields s m n C d k w (σ ⊕ Bool)) (source : Frame γ σ) (y : γ → Bool)
    (old : Fin J → Fin s) (controls : Fin v → Fin (2^w)) (rest : Frame (σ ⊕ Bool) (Outputs o w))
    (origin : ℕ) (mz : Memory W) (width : w ≤ W)
    (out : ∀ i : Fin ((C+(J+C))+(v+o)), mz (origin+m*3+count m C J A+i.val) =
      word W (value fun j => (withPrivateViews F old (withControls controls rest)).eval
        ((withSewnFields source).eval y) (.inl (i,j)))) (i : Fin v) :
    readings mz (controlsBase origin m C J A+i.val) = (controls i).val := by
  have raw := out (Fin.natAdd (C+(J+C)) (i.castAdd o))
  simp only [withPrivateViews,GeometryOutput.prepend_rest,withControls_first,
    Fin.val_natAdd,Fin.val_castAdd,control_value] at raw
  have addr : controlsBase origin m C J A+i.val =
      origin+m*3+count m C J A+(C+(J+C)+i.val) := by dsimp [controlsBase,bases,count]; omega
  rw [addr]
  exact (congrArg Fin.val raw).trans (word_val _ _ ((controls i).isLt.trans_le
    (Nat.pow_le_pow_right (by decide : 0<2) width)))

open BinPackingGames.Foundations.Complexity.CookLevin
openGroupedPrivate OAI.Computability.VPVNP.VerifierMachineSplice (spliceCore)

private theorem subst_gates {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
    (a b : Frame Y Z) (source : Frame X Y) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (a.subst source).core.fragment.gates = (b.subst source).core.fragment.gates := by
  simp only [Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem prepend_gates {X : Type*} [Fintype X] {p q w : ℕ} (first : Frame X (Fin p × Fin w))
    (a b : Frame X (Outputs q w)) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (GeometryOutput.prepend first a).core.fragment.gates = (GeometryOutput.prepend first b).core.fragment.gates := by
  simp only [GeometryOutput.prepend,Crossing.parallelFrame,JointScalar.parallel,Frame.select,Frame.withInput,
    Frame.subst,spliceCore,CircuitBatch.Fragment.append,h]

private theorem compile_gates {X T : Type*} [Fintype X] {o w : ℕ} (a b : Frame X (Outputs o w))
    (pins : X → T ⊕ Bool) (h : a.core.fragment.gates = b.core.fragment.gates) :
    (compile a pins).size = (compile b pins).size := by
  simp only [compile,Frame.circuitSize,CookCircuit.transcriptSize,CircuitBatch.Frame.toCircuit,
    CircuitBatch.Fragment.toCircuit,h]

/-- Allocators may calculate the program size on a dummy control vector, then
publish addresses derived from that size. The actual gate count is identical. -/
theorem compiled_size_controls (F : Fields s m n C d k w (σ ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s)
    (ports : Fin A → Fin n) (rest : Frame (σ ⊕ Bool) (Outputs o w)) (source : Frame γ σ)
    (pins : γ → (Fin u ⊕ Fin 0) ⊕ Bool) (a b : Fin v → Fin (2^w)) :
    (compile ((full F hk old ports (withPrivateViews F old (withControls a rest))).subst (withSewnFields source)) pins).size =
    (compile ((full F hk old ports (withPrivateViews F old (withControls b rest))).subst (withSewnFields source)) pins).size := by
  apply compile_gates
  apply subst_gates
  apply prepend_gates
  apply prepend_gates
  apply prepend_gates
  rfl

/-- The extended length-only packet points field 92 at the addressed control vector.
The other routing fields are supplied by the ordinary routing extension. -/
def controlsExtension (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81) : Word W :=
  if i.val+31 = 92 then word W (controlsBase origin m C J A) else extension other origin m C J i

/-- Every other field retains its previous routing or stage-specific value. -/
theorem controlsExtension_other (other : Fin 81 → Word W) (origin m C J A : ℕ) (i : Fin 81)
    (ne : i.val+31 ≠ 92) : controlsExtension other origin m C J A i = extension other origin m C J i :=
  ite_eq_right ne

/-- The fixed extended-frame installer places the true control pointer at frame 92. -/
theorem installed_control_pointer (other : Fin 81 → Word W) (origin m C J A head : ℕ) (m0 : Memory W)
    (room : controlsBase origin m C J A < 2^W) :
    readings (ExtendedFrame.installed m0 head (controlsExtension other origin m C J A)) (head+92) =
      controlsBase origin m C J A := by
  have h := ExtendedFrame.installed_at m0 head (controlsExtension other origin m C J A) (61 : Fin 81)
  have val := (congrArg Fin.val h).trans (word_val _ _ room)
  simpa only [readings,Nat.add_assoc,show 31+(61 : Fin 81).val = 92 by decide] using val

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAFragmentArena

/-! # Address reservations for sparse external-input transport

The emitted quad rows comprise both ends of each geometric cable plus the
genuine surviving free-data intervals. The native bucket groups them by
receiving cell and preserves their order. The length-only compact output
windows may be larger than the streams actually written.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentArena

/-- Scalar input sizes, all fixed before decoding a geometry history. -/
structure Layout where
  /-- First free address after the immutable cube tables. -/
  start : ℕ
  /-- Number of geometric cable slots. -/
  cables : ℕ
  /-- Upper bound on raw literal delivery rows. -/
  deliveries : ℕ
  /-- Number of possible receiving cells. -/
  cells : ℕ
  /-- Address stride between two compressed external streams. -/
  stride : ℕ

/-- Capacity for both cable ends, all literal delivery spans and a terminal word. -/
def Layout.capacity (l : Layout) := 2*l.cables+l.deliveries+1

/-- Absolute address of each physical region, in allocation order. -/
def Layout.quads (l : Layout) := l.start

/-- Two grouping prefix words per cell, after the four-word emitted descriptors. -/
def Layout.pairs (l : Layout) := l.quads+4*l.capacity

/-- Compacted logical-start, actual-source and width triples. -/
def Layout.triples (l : Layout) := l.pairs+2*l.cells

/-- Grouped insertion cursors for the stable bucket pass. -/
def Layout.cursors (l : Layout) := l.triples+3*l.capacity

/-- One variable-length compressed output at each fixed-stride start. -/
def Layout.external (l : Layout) := l.cursors+l.cells

/-- Actual compressed bit count for each owned cell. -/
def Layout.counts (l : Layout) := l.external+l.cells*l.stride

/-- First subsequent memory reservation. -/
def Layout.limit (l : Layout) := l.counts+l.cells+1

/-- Actual scalar words reconstructed at frame-92 controls 28 through 36.
The emitter replaces the initial capacity by the populated row count. -/
def Layout.controls (l : Layout) (old : ℕ → ℕ) : ℕ → ℕ
  | 28 => l.quads | 29 => l.capacity | 30 => l.cells | 31 => l.pairs | 32 => l.triples
  | 33 => l.cursors | 34 => l.external | 35 => l.stride | 36 => l.counts | i => old i

/-- The complete numerical memory span. -/
theorem Layout.footprint (l : Layout) : l.limit = l.start+7*l.capacity+4*l.cells+l.cells*l.stride+1 := by
  simp only [limit,counts,external,cursors,triples,pairs,quads]
  ring

/-- The address allocation, including all unfilled per-cell windows, is
polynomial in the length-only scalar maxima. -/
theorem Layout.polynomial_room (l : Layout) {q : ℕ} (m : l.cables ≤ q) (d : l.deliveries ≤ q)
    (c : l.cells ≤ q) (s : l.stride ≤ q) : l.limit ≤ l.start+32*(q+1)^2 := by
  rw [l.footprint,capacity]
  have prod := Nat.mul_le_mul c s
  nlinarith

end RoutingISA.FragmentArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalCellOperandOrder

/-! # The actual descriptor order of a processor's tally scanner

The writer emits each owned cell's reported counts before that cell's unary
positions, then emits its routed cube lookups. Moving the unary rows to the
front for the mathematical sum preserves the multiset of coordinate and value
pairs, even when many copies report the same parameter or a zero increment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.TapeWord DiagonalTallyMaterialize

/-- The actual source parameter, exponent and use bit of one marked copy. -/
def ReportBundle.usePair (b : ReportBundle) (i : Fin b.useCount) : ℕ × ℕ :=
  ((b.source i).parameter,if b.uses i then 2^(b.source i).place else 0)

/-- The true ordered sequence of binary increments for all marked copies in a cell. -/
def ReportCell.usePairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  c.bundles.flatMap fun b => List.ofFn b.usePair

/-- The checked little-endian gadget count fields of the same cell. -/
def ReportCell.countPairs {l : ReportLayout} (c : ReportCell l) : List (ℕ × ℕ) :=
  List.ofFn fun g : Fin l.gadgets => (l.parameters+g.val,value (List.ofFn (c.counts g)))

/-- Indirect RAM pointers, which advance separately at each bundle, give the designated
binary increment for each actual chronological report. -/
theorem bundleOperands_pairs (bs : List ReportBundle) (q : ReportCursor) (a : ℕ) :
    (bundleOperands bs q a).map Operand.pair = bs.flatMap (fun b => List.ofFn b.usePair) := by
  induction bs generalizing q a with
  | nil => rfl
  | cons b bs ih =>
    simp only [bundleOperands,List.map_append,List.map_ofFn,List.flatMap_cons,ih]
    exact congrArg (· ++ _) (congrArg List.ofFn (funext fun i =>
      unaryOperand_pair _ _ _ _ _ _ (b.uses i)))

/-- Every count operand uses its physical absolute source addresses and decodes the
same little-endian bits the private directory checked. -/
theorem ReportCell.operand_pairs {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.operands q).map Operand.pair = c.countPairs ++ c.usePairs := by
  rw [ReportCell.operands,List.map_append,List.map_ofFn,bundleOperands_pairs]
  exact congrArg (· ++ _) (congrArg List.ofFn (funext fun g => (c.countFrame q).count_pair g (c.counts g)))

/-- Reorder the emitted absolute-address descriptors of all owned cells, preserving
every repeated pair. The native writer itself still traverses the cells in order. -/
theorem cellOperands_pairs_perm {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    ((cellOperands cs q).map Operand.pair).Perm
      (cs.flatMap ReportCell.usePairs ++ cs.flatMap ReportCell.countPairs) := by
  induction cs generalizing q with
  | nil => rfl
  | cons c cs ih =>
    rw [cellOperands,List.map_append,ReportCell.operand_pairs]
    simp only [List.flatMap_cons,List.append_assoc]
    let swap : (c.countPairs ++ (c.usePairs ++ cs.flatMap ReportCell.usePairs)).Perm
        ((c.usePairs ++ cs.flatMap ReportCell.usePairs) ++ c.countPairs) := List.perm_append_comm
    have moved := swap.append_right (cs.flatMap ReportCell.countPairs)
    apply (List.Perm.append_left _ (List.Perm.append_left _ (ih (c.after q)))).trans
    simpa only [List.append_assoc] using moved

variable {l : ReportLayout} {Site : Type*} [Fintype Site]
    (c : ReportCell l) (cell : Cube.Physical.NativeLedger.CellRead Site l.gadgets)
    (fields : cell.directory.reportedCounts = countFields (c.privateWires+c.supplied) l.gadgets l.countWidth)
    (source : ∀ g j, c.counts g j = cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val))

include source fields in
/-- The physical scanner's absolute-address count row agrees with the relative private
directory's reported field, and therefore with the sum of this cell's original site IDs. -/
theorem countPair_siteSum (g : Fin l.gadgets) (q : ReportCursor) :
    ((c.countFrame q).countRow g (c.counts g)).pair =
      (l.parameters+g.val,∑ v : Site, ((cell.observed v).filterMap Prod.snd).count g.val) := by
  have valid : CellSparse.countsValid cell.bank cell.directory.reportedCounts
      ((List.ofFn cell.order).flatMap cell.observed) := by
    by_contra hn
    apply cell.pass
    simp [CellSparse.Directory.weight,cell.reads,hn]
  rw [show c.counts g = fun j => cell.bank (c.privateWires+c.supplied+g.val*l.countWidth+j.val)
    from funext (source g)]
  refine ((c.countFrame q).count_pair_checked g _ cell.bank cell.directory fields _ valid).trans ?_
  rw [CellSparse.count_site_ids,List.map_ofFn,List.sum_ofFn]
  exact congrArg (Prod.mk _) (cell.order.sum_comp (fun v => ((cell.observed v).filterMap Prod.snd).count g.val))

/-- Source ordinal of a physical unary report, distinguishing cells, bundle occurrences,
and every original position/copy pair even when the stored values agree. -/
abbrev UseOccurrence {l : ReportLayout} (cs : List (ReportCell l)) :=
  (i : Fin cs.length) × (j : Fin cs[i].bundles.length) × Fin cs[i].bundles[j].useCount

/-- The parameter and binary increment read at this genuine report position. -/
def occurrencePair {l : ReportLayout} (cs : List (ReportCell l)) (u : UseOccurrence cs) : ℕ × ℕ :=
  cs[u.1].bundles[u.2.1].usePair u.2.2

private theorem count_flatMap {α β : Type*} [BEq β] (xs : List α) (f : α → List β) (p : β) :
    (xs.flatMap f).count p = ∑ i : Fin xs.length, (f xs[i]).count p := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (List.flatMap f (x::xs)).count p = ∑ i : Fin (xs.length+1), (f (x::xs)[i]).count p
    rw [List.flatMap_cons,List.count_append,Fin.sum_univ_succ,ih]
    rfl

private theorem count_ofFn {α : Type*} [DecidableEq α] [BEq α] [LawfulBEq α] {n : ℕ} (f : Fin n → α) (x : α) :
    (List.ofFn f).count x = ∑ i, if f i = x then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ,Fin.sum_univ_succ,List.count_cons,ih]
    simp only [beq_iff_eq]
    by_cases h : f 0 = x
    · rw [h]; simp only [ite_true]; omega
    · simp only [h,ite_false,Nat.add_zero,Nat.zero_add]

/-- Exact resource charge of the physical sparse report stream. -/
theorem occurrence_card {l : ReportLayout} (cs : List (ReportCell l)) :
    Fintype.card (UseOccurrence cs) = ∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length,
      cs[i].bundles[j].useCount := by
  simp only [UseOccurrence,Fintype.card_sigma,Fintype.card_fin]

/-- Moving actual report rows to any enumeration of their original power slots preserves
the exact coordinate/value pairs, including repeated and rejected-bit contributions. -/
theorem usePairs_perm {l : ReportLayout} {Slots : Type*} [Fintype Slots] {n : ℕ}
    (cs : List (ReportCell l)) (source : UseOccurrence cs ≃ Slots)
    (order : Fin n ≃ Slots) (read : Slots → ℕ × ℕ)
    (aligned : ∀ u, occurrencePair cs u = read (source u)) :
    (cs.flatMap ReportCell.usePairs).Perm (List.ofFn fun j => read (order j)) := by
  apply List.perm_iff_count.mpr
  intro p
  let term (u : Slots) : ℕ := if read u = p then 1 else 0
  have natural : (cs.flatMap ReportCell.usePairs).count p =
      ∑ u : UseOccurrence cs, if occurrencePair cs u = p then 1 else 0 := by
    simp only [count_flatMap,ReportCell.usePairs,count_ofFn,UseOccurrence,Fintype.sum_sigma,occurrencePair]
    congr 1
  rw [natural,count_ofFn]
  simp_rw [aligned]
  exact (source.sum_comp term).trans (order.sum_comp term).symm

/-- The same incidence identification gives a uniform upper bound on the number of
actual unary descriptor writes, without scanning every parameter at every cell. -/
theorem useCount_le {l : ReportLayout} {Slots : Type*} [Fintype Slots]
    (cs : List (ReportCell l)) (source : UseOccurrence cs ↪ Slots) :
    (∑ i : Fin cs.length, ∑ j : Fin cs[i].bundles.length, cs[i].bundles[j].useCount) ≤ Fintype.card Slots :=
  (occurrence_card cs).symm.le.trans (Fintype.card_le_of_injective _ source.injective)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
