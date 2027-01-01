module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0342
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0268
public import OAI.Computability.BorderVNP.PlaneProof.S0119
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0260
public import OAI.Computability.BorderVNP.PlaneProof.S0300
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0196

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenLayerSaved

/-! # Immutable interval tape on the represented dense saved layout

The physical endpoint table comes from the old sparse names. The single shared cut pass
furnishes the clipped operands on those same names for charged and uncharged cables.
The actual successor tile load bounds all old and new local incidences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing Shortening DirectoryCircuit CellAddressCircuit ParseBatchSort
open scoped Classical

variable {D s n np C d k w : ℕ} {P : Type*} {bits : P → ℕ} {R σ : Type*} [Fintype σ]
variable (p : Pack D P bits R) (F : Fields s n np C d k w σ)
variable (sites : p.layout.Site ↪ Fin s) (slot : p.layout.Edge ↪ Fin n) (ports : P ↪ Fin np)

omit [Fintype σ] in
/-- Stable sorting of the real cables preserves the endpoint table, all external ports,
and the zero-width conditions for holes in both physical row rectangles. -/
theorem EndpointData.dense {x : σ → Bool} (h : EndpointData p.layout F sites slot ports x) :
    EndpointData (densePack p slot).layout F sites (CutCircuit.denseRows p.layout slot) ports x := by
  have name (z) : CutCircuit.denseRows p.layout slot (Names.denseSlot p.layout slot z) = slot z := by
    simp [CutCircuit.denseRows]
  constructor
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.src (Names.denseSlot p.layout slot z) = p.layout.src z :=
      Names.src_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inl r)))) (name z)).trans
      ((h.src z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hv : (densePack p slot).layout.dst (Names.denseSlot p.layout slot z) = p.layout.dst z :=
      Names.dst_slot p.layout _ _ z
    exact (congrArg (fun r => value (x ∘ F.ptr (.inl (.inr r)))) (name z)).trans
      ((h.dst z).trans (congrArg (fun v => (F.sites (sites v)).val) hv.symm))
  · exact h.attach
  · intro a
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    exact (congrArg (fun r => value (x ∘ F.edgeWidth r)) (name z)).trans
      ((h.edge z).trans (dense_width p.layout slot z).symm)
  · exact h.port
  · intro i absent
    apply h.edgeHole i
    rintro ⟨z,rfl⟩
    exact absent ⟨Names.denseSlot p.layout slot z,name z⟩
  · exact h.portHole

end Packing.Inherited.Views

namespace Packing.Inherited.FrozenTape.LayerRows

open Crossing Shortening DirectoryCircuit Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open InheritedBank CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w binBits : ℕ} [NeZero D] {K : Type*} [Field K]
variable (e : PaidIdentity K D m) {σ : Type*} [Fintype σ]
variable (oldF : Fields s old np C d k w σ)
variable (newF : Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} {A : Type} [Fintype A]
variable (p : Pack D P bits K) (slot : p.layout.Edge ↪ Fin old)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool)
local notation3 "dense" => densePack p slot
local notation3 "labels" => CutCircuit.denseBin p.layout slot bin
local notation3 "oldID" => CutCircuit.denseRows p.layout slot
local notation3 "orient" => positive ∘ (Names.denseSlot p.layout slot).symm
variable (q : Counts e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm)
variable (siteID : p.layout.Site ↪ Fin s) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q).layout
local notation3 "nextID" => outputRows e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q (CutCircuit.denseRows p.layout slot) seed
local notation3 "nextSite" => siteRows e (densePack p slot) siteID seed
variable (states : p.layout.Site → Site) (prior payload : p.layout.Site → ℕ)
local notation3 "hist" => nextPrior e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q prior
local notation3 "pay" => nextPayload e (densePack p slot) (CutCircuit.denseBin p.layout slot bin) perm (positive ∘ (Names.denseSlot p.layout slot).symm) first q payload

/-- The shared physical cut pass and the genuine successor tile cap supply all operands and
field-size bounds of the frozen layer on the dense save. No additional cut or address
values need to be provided at the time the nine-word emitter is chosen. -/
theorem saved_inputs (pop : PublicPopulation.Pins (Fin old) σ binBits w) (code : A ↪ Fin (2^binBits))
    (hc : InheritedHook.ComputesCuts (m := m) pop code perm cut) (name : A → ℕ) (x : σ → Bool)
    (hpop : PublicPopulation.Represents pop p.layout bin slot code x)
    (htotal : ∀ a, count p.layout bin a < 2^w) (hwidth : ∀ z,value (x ∘ pop.width (slot z)) = p.layout.width z)
    (previous : Views.EndpointData p.layout oldF siteID slot portID x)
    (current : Views.EndpointData G newF nextSite nextID portID x)
    (hw : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
    (he : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
    (mask : ∀ i, x (successor i) = true ↔ i ∈ Set.range nextID)
    (hin : ∀ v, (states v).incoming = incoming p.layout v)
    (hwcap : ∀ v, (states v).work ≤ payload v)
    {T : Type*} (tile : (G).Site → T)
    (cap : ∀ t, localRecords G true hist pay (fun v => tile v = t) < 2^w) :
    Layer.RealInputs e oldF newF cut work extent successor dense labels perm name orient first q
      siteID oldID portID seed states prior payload x := by
  have hd (v : p.layout.Site) : (states v).incoming = incoming (dense).layout v :=
    (hin v).trans (dense_incoming p.layout slot v).symm
  refine ⟨previous.dense _ _ _ _ _,current,?_,?_,hw,he,?_,mask,hd,hwcap,?_⟩
  · intro v
    have h := (retained_extent_le e dense labels perm orient first q v (states v) prior payload (hd v)
      (hwcap v) (fun u => tile u = tile (.inl v)) rfl).trans_lt (cap (tile (.inl v)))
    change max 1 ((states v).work + (states v).incoming + _) < _ at h
    exact (hd v).symm.le.trans_lt (by omega)
  · intro v
    exact (Nat.le_add_left _ _).trans_lt ((payload_incoming_le G hist pay v
      (fun u => tile u = tile v) rfl).trans_lt (cap (tile v)))
  · intro a b r
    obtain ⟨z,rfl⟩ := (Names.denseSlot p.layout slot).surjective a
    have hr := (hc p.layout bin slot x hpop htotal hwidth z b r).trans
      (Layer.live_prior (m := m) p slot bin perm (fun a => (code a).val) name z b r)
    have row : oldID (Names.denseSlot p.layout slot z) = slot z := by simp [CutCircuit.denseRows]
    exact (congrArg (fun i => value fun j => cut.eval x ((i,b),r,j)) row).trans hr
  · intro v
    exact ⟨fun u => tile u = tile (.inl v),rfl,cap (tile (.inl v))⟩

end Packing.Inherited.FrozenTape.LayerRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedHookBlock

/-! # All and only the hook rows of the immutable terminal block

The reserved rectangles can contain holes and both ends of every live selected
cable. Reading the enable and destination columns leaves exactly the rows of
the requested terminal. Sorting these by the original sparse cable row gives
the saved verifier's hook order, including its empty-span equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedHook

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Inherited InheritedProfile BankSite BankJoint BankPacket CellSparse DirectoryCircuit
open ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressPhysical
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {S : Type} [Fintype S] {n old sites np C d h w : ℕ} (seed : S ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields (siteCapacity e sites n) (edgeCapacity e old n) np C d h w σ)
variable (counts : Frame σ (S × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w)) (occupied : Fin (edgeCapacity e old n) → σ)
variable {P : Type} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K) (bin : p.layout.Edge → Option S)
variable (perm : Fin D → Equiv.Perm S) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable (oldSite : p.layout.Site ↪ Fin sites) (oldEdge : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np)
variable (cell : (G e p bin perm positive first q).Site → Fin C) (aux : (G e p bin perm positive first q).Site → ℕ)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "sID" => siteRows e p oldSite seed
local notation3 "eID" => outputRows e p bin perm positive first q oldEdge seed
local notation3 "prog" => native e seed F counts cut occupied
variable {x : σ → Bool} (rep : Represents (G e p bin perm positive first q) cell aux (siteRows e p oldSite seed)
    (outputRows e p bin perm positive first q oldEdge seed) portID F x)

private theorem source_of_side (src positive side : Bool)
    (h : (if src then positive else !positive) = side) : src = decide (positive = side) := by
  cases src <;> cases positive <;> cases side <;> simp_all

include rep in
omit [Fintype P] in
/-- The enable and destination columns are an exact membership test for the actual
hook rows of each terminal, even when both ends of an old self-loop are live. -/
theorem terminal_rows (mask : ∀ k, x (occupied k) = true ↔ k ∈ Set.range eID)
    (a : S) (t : Fin D × Bool) (r : Row old D) :
    ((prog).eval x (r,.inl ()) = true ∧ value (fun k => (prog).eval x (r,.inr (.inl k))) =
        (terminalIndex e seed F (a,t)).val) ↔
      ∃ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
        r = (oldEdge z.val,t.1,decide (positive z.val = t.2)) := by
  have ho := (exists_frame e seed F counts cut occupied).choose_spec.2 x r
  have hp : value (fun k => (prog).eval x (r,.inr (.inl k))) = value (x ∘ F.ptr (.inl (.inr (candidate e r)))) :=
    congrArg value (funext ho.2.1)
  rw [native_enabled,mask,hp]
  constructor
  · rintro ⟨hr,hd⟩
    have hm := (bandCandidate_mem_iff e p bin perm oldEdge seed (if r.2.2 then 0 else 1)
      r.1 (some (r.2.1,true))).mp hr
    obtain ⟨z,hz,hsel⟩ := hm
    have hk : (if r.2.2 then (0 : Fin 3) else 1).val < 2 := by cases r.2.2 <;> decide
    have charged := ((selected_iff (m := m) p bin perm z (some (r.2.1,true))).mp (hsel.mpr hk)).1
    obtain ⟨s,hs⟩ := Option.isSome_iff_exists.mp charged
    let a' := (perm r.2.1).symm s
    have hbin : bin z = some (perm r.2.1 a') := by rw [Equiv.apply_symm_apply]; exact hs
    let z' : {u : p.layout.Edge // bin u = some (perm r.2.1 a')} := ⟨z,hbin⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a' r.2.1 z' r.2.2).1
    have hrow : (oldEdge z'.val,r.2.1,r.2.2) = r := Prod.ext hz rfl
    rw [hrow] at hh
    have he := (terminalIndex e seed F).injective (Fin.ext (hh.symm.trans hd))
    obtain ha : a' = a := congrArg Prod.fst he
    have ht : (r.2.1,if r.2.2 then positive z else !(positive z)) = t := congrArg Prod.snd he
    have hdir := congrArg (fun y : Fin D × Bool => y.1) ht
    have hside := congrArg (fun y : Fin D × Bool => y.2) ht
    have hsrc : r.2.2 = decide (positive z = t.2) := source_of_side _ _ _ hside
    exact ⟨⟨z,by rw [← ha,← hdir]; exact hbin⟩,Prod.ext hz.symm (Prod.ext hdir hsrc)⟩
  · rintro ⟨z,rfl⟩
    let src := decide (positive z.val = t.2)
    refine ⟨⟨seedHook e p bin perm a t.1 z src,(candidate_hook e seed p bin perm positive first q oldEdge a t.1 z src).symm⟩,?_⟩
    have hh := (matched_hook e seed F counts p bin perm positive first q oldSite oldEdge portID cell aux rep a t.1 z src).1
    have hs : (if src then positive z.val else !(positive z.val)) = t.2 := by
      cases hz : positive z.val <;> cases ht : t.2 <;> simp [src,hz,ht]
    rw [hs] at hh
    exact hh

omit [NeZero D] [Fintype P] [Field K] [Fintype S] in
/-- In the actually saved pack, the terminal's enumeration is strictly increasing
in the original public row number, including sparse old layouts. -/
theorem eligible_sparse_order (a : S) (i : Fin D) :
    (eligible (densePack p oldEdge) (CutCircuit.denseBin p.layout oldEdge bin) perm a i).Pairwise
      (fun u v => CutCircuit.denseRows p.layout oldEdge u.val < CutCircuit.denseRows p.layout oldEdge v.val) := by
  let p' := densePack p oldEdge
  let T := {z : p'.layout.Edge // CutCircuit.denseBin p.layout oldEdge bin z = some (perm i a)}
  have hs := eligible_increasing p' (CutCircuit.denseBin p.layout oldEdge bin) perm a i
  refine hs.imp ?_
  intro u v huv
  have h := (Names.denseName_lt p.layout oldEdge ((Names.denseSlot p.layout oldEdge).symm u.val)
    ((Names.denseSlot p.layout oldEdge).symm v.val)).mp
  apply h
  rw [(Names.denseSlot p.layout oldEdge).apply_symm_apply u.val,(Names.denseSlot p.layout oldEdge).apply_symm_apply v.val]
  exact huv

/-- Extract all nine serialized words from the native hook row. -/
noncomputable def payload (f : Frame σ (Row old D × Column d w)) (x : σ → Bool) (r : Row old D) : List ℕ :=
  List.ofFn fun j : Fin 9 => value (fun k => f.eval x (r,.inr (.inr (j,k))))

include rep in
/-- In the terminal's old-cable order the native rectangle supplies the complete list of
nine-word records expected by its persistent block, with neither a width nor a length cutoff. -/
theorem terminal_payloads (room : ∀ v,incoming G₀ v < 2^w)
    (names : S → ℕ) (a : S) (t : Fin D × Bool) (hone : 1 < 2^w)
    (hcount : value (fun k => counts.eval x (a,none,k)) = blocks p.layout bin perm m a)
    (hcut : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)}, ∀ col,
      value (fun k => cut.eval x ((oldEdge z.val,some (t.1,true)),col,k)) =
        CutCircuit.Result.read (descriptor p.layout bin perm m names z (some (t.1,true))) col)
    (fit : ∀ z : {z : p.layout.Edge // bin z = some (perm t.1 a)},
      Fintype.card (Unit ⊕ Unit ⊕ Fin e.count)*(Nat.clog 2 e.count+2*m)*blocks p.layout bin perm m a +
        incoming G₀ ((G₀).dst (seedHook e p bin perm a t.1 z (decide (positive z.val = t.2)))) +
        count p.layout bin (perm t.1 a) < 2^w) :
    (eligible p bin perm a t.1).map (fun z => payload prog x (oldEdge z.val,t.1,decide (positive z.val = t.2))) =
      (InheritedProfile.hookRows e p bin perm positive first q a sID eID portID names t).map Packet.record := by
  unfold InheritedProfile.hookRows
  rw [List.map_map]
  apply List.map_congr_left
  intro z _
  let src := decide (positive z.val = t.2)
  let data := Packet.record (terminalHook e p bin perm positive first q a id (workAt e p bin perm positive first q)
    sID eID portID names t.1 z src)
  have hn : data.length = 9 := rfl
  have h := (native_live e seed F counts cut occupied p bin perm positive first q oldSite oldEdge portID
    cell aux rep room names a t.1 z src hcount (hcut z) hone (fit z)).2
  change payload prog x (oldEdge z.val,t.1,src) = data
  apply List.ext_getElem
  · rw [payload,List.length_ofFn,hn]
  · intro j hj hk
    have hj' : j < 9 := hk.trans_eq hn
    refine (List.getElem_ofFn (f := fun l : Fin 9 => value (fun k => (prog).eval x
      ((oldEdge z.val,t.1,src),.inr (.inr (l,k))))) hj).trans ?_
    exact (h ⟨j,hj'⟩).trans (by change data[j]?.getD 0 = _; rw [List.getElem?_eq_getElem hk]; rfl)

end Packing.InheritedHook

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPrivateScalarReplay

/-! # Local scalar words through the actual normalized private history

Every physical birth has a bound from its expanded tile and its old bin
population. A retained site's equality intervals use its current physical
extent. Both properties follow the original ordinal through the two dense
sorts, including zero-width intervals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Shortening.Adaptive Shortening.SeedIntervals Packing Packing.Inherited
  InheritedProfile InheritedBank Epoch Epoch.Round Diagonal.ExternalSew
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000

variable {D m k d d' : ℕ} [NeZero D] {I P K Bin : Type} [Fintype P] [Fintype I] [Fintype Bin] [Field K]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
    (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout) (data : ∀ j, RecordData (child j).pack.layout)
    {ns ne np : ℕ} (sites : (s.result e q).pack.layout.Site ↪ Fin ns) (edges : (s.result e q).pack.layout.Edge ↪ Fin ne)
    (ports : Fin k × P ↪ Fin np) (seeds : ((I → Deck (d'+1)) × Bin) → ℕ) (number : e.Entry → ℕ)

namespace Stage

/-- The ordinary normalized record-factor certificate bounds every physical birth tile
from the expanded budgets of the actual children selected by the history. -/
theorem birthTileCap_of_children {C T : ℕ} (cert : s.RecordFactor e C) (hT : 0<T)
    (cap : ∀ j, RecordsWithin (child j) (data j) true T) :
    BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) (C*k*T) := by
  have bound := cert q true (fun j => (data j).prior) (fun j => (data j).payload) (T-1) (fun j t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact cap j t)
  rw [show 1+(T-1)=T by omega] at bound
  exact fun t => (Nat.le_add_left _ 1).trans (bound t)

/-- An attained normalized crossing preserves the scalar bound given by the
birth budget and the current site's extent, on retained and fresh sites alike. -/
theorem privatePrograms_scalarBound {M B U : ℕ} (hm : 0 < m)
    (cap : BirthTileCap e s.input s.label s.perm s.orient (0,false) q
      (fun v => productTileName d' ((s.result e q).site v)) (fun u => (data u.1).prior u.2)
      (fun u => (data u.1).payload u.2) M)
    (pool : ∀ a, count s.input.layout s.label a ≤ B) (limit : birthScalarLimit e M B ≤ U)
    (base : ∀ j v, let pr := (old j v).program
      pr.ScalarBound (max U (max 1 pr.size))) (v : (s.result e q).pack.layout.Site) :
    let pr := (s.privatePrograms e q old sites edges ports seeds number v).program
    pr.ScalarBound (max U (max 1 pr.size)) := by
  let previous := fun u : s.input.layout.Site => (old u.1 u.2).program
  let oldID := CutCircuit.denseRows (raw child).layout s.slot
  let cuts := fun u => Layer.orderedCuts s.input oldID ports u e s.label s.perm seeds s.orient (0,false) q edges
  rcases v with v | ⟨a,v⟩
  · let s₀ := previous v
    let inc := incoming (s.result e q).pack.layout (.inl v)
    have hin : s₀.incoming = incoming s.input.layout v := (old v.1 v.2).size.trans (s.input_incoming v.1 v.2).symm
    have cover := Layer.ordered_covers s.input oldID ports v e s.label s.perm seeds s.orient (0,false) q edges
    have retained := s₀.scalarBound_retain (base v.1 v.2) (fun z hz => (cover.oldFit z hz).trans_eq hin.symm) cover.newFit
    change (s₀.retain inc (cuts v)).ScalarBound (max U (max 1 (s₀.size+inc)))
    intro x hx
    have h := retained x hx
    change x.2 ≤ max (max U (max 1 s₀.size)) (max 1 (s₀.size+inc)) at h
    omega
  · have h := roundSites_fresh_scalarBound e s.input s.label s.perm s.orient (0,false) q _ _ _ M cap hm a
      sites edges ports seeds number B pool previous cuts v
    intro pr x hx
    exact (h x hx).trans (limit.trans (le_max_left ..))

end Stage

namespace Program

variable {b : ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {e : PaidIdentity K D m} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
  (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

omit [NeZero D] in
/-- Each stage's ordinary expanded tile bound fits the complete epoch's cumulative
factor, even when that stage occurs on a selected inner branch of the history. -/
theorem stageCapacity_le (C : Fin b → ℕ) (T : ℕ) (i : Fin b) :
    C i*k*((1+∑ j, loadMultiplier e*C j*k)^i.val*T) ≤ (1+∑ j, loadMultiplier e*C j*k)^b*T := by
  let f := 1+∑ j, loadMultiplier e*C j*k
  have hf : 0<f := Nat.add_pos_left (by decide : 0<1) _
  have hm : 0<loadMultiplier e := by unfold loadMultiplier; omega
  have step := (Finset.single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ i)).trans (Nat.le_add_left _ 1)
  have h : C i*k ≤ f := (Nat.mul_le_mul_right k (Nat.le_mul_of_pos_left _ hm)).trans step
  have pow := Nat.pow_le_pow_right hf (Nat.succ_le_of_lt i.isLt)
  calc
    C i*k*(f^i.val*T) ≤ f*(f^i.val*T) := Nat.mul_le_mul_right _ h
    _ = f^(i.val+1)*T := by rw [pow_succ',Nat.mul_assoc]
    _ ≤ f^b*T := Nat.mul_le_mul_right _ pow

set_option maxHeartbeats 2400000 in
/-- Scalar bounds on the genuinely executed programs of every selected normalized
branch. The expanded tile budget is derived recursively from the original leaves;
the locality premise bounds the population of each selected bin on those tiles. -/
theorem replayPrivatePrograms_scalarBound (hm : 0 < m) (C : Fin b → ℕ) (cert : ∀ i c, (F.stage i c).RecordFactor e (C i))
    (T : ℕ) (hT : 0<T) (L V U : ℕ)
    (large : (1+∑ j, loadMultiplier e*C j*k)^b*T ≤ L)
    (pool : ∀ i c (q : (F.stage i c).Index e) (prior payload : (F.stage i c).input.layout.Site → ℕ),
      let s := F.stage i c
      BirthTileCap e s.input s.label s.perm s.orient (0,false) q
        (fun v => productTileName (depth (i.val+1)) ((s.result e q).site v)) prior payload L →
      ∀ a, count s.input.layout s.label a ≤ V*L)
    (limit : birthScalarLimit e L (V*L) ≤ U) (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
    (data : ∀ j, RecordData (view 0 (flat j)).pack.layout) (leafCap : ∀ j, RecordsWithin (view 0 (flat j)) (data j) true T)
    (initial : Site.Programs (parallelLeaves (fun a => (view 0 a).pack) n (leavesEquiv k _ n flat)).layout)
    (base : ∀ v, let s := (initial v).program
      s.ScalarBound (max U (max 1 s.size))) (q : F.FlatHist n hn flat) :
    ∀ v, let pr := (F.replayPrivatePrograms store rows number n hn (leavesEquiv k _ n flat) initial q v).program
         pr.ScalarBound (max U (max 1 pr.size)) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    let i : Fin b := ⟨n,Nat.lt_of_succ_le hn⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let a (j : Fin k) := leavesEquiv k _ n (sub j)
    let c (j : Fin k) := RowTrace.state F.system n (by omega) (a j) (q.1 j)
    let networks := fun j : Fin k => (parallelLeaves (fun a => (view 0 a).pack) n (a j)).layout
    let src (j : Fin k) (v : (networks j).Site) := (initial ⟨j,v⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq networks j v))
    let subData (j : Fin k) (x : Fin (k^n)) := data (copyIndex k n (j,x))
    let old (j : Fin k) := F.replayPrivatePrograms store rows number n (by omega) (a j) (src j) (q.1 j)
    let fields (j : Fin k) := F.replayBankRecords store n (by omega) (sub j) (subData j) (q.1 j)
    let factor := 1+∑ j, loadMultiplier e*C j*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (fields j) true (factor^n*T) :=
      F.replayBankRecords_bound store C cert true T hT n (by omega) (sub j) (subData j) (fun x => leafCap _) (q.1 j)
    have hp : 0<factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0<1) _) _) hT
    let s := F.stage i c
    have cap := s.birthTileCap_of_children e q.2 fields (cert i c) hp child
    have full : BirthTileCap e s.input s.label s.perm s.orient (0,false) q.2
        (fun v => productTileName (depth (i.val+1)) ((s.result e q.2).site v)) (fun u => (fields u.1).prior u.2)
        (fun u => (fields u.1).payload u.2) L :=
      fun t => (cap t).trans ((stageCapacity_le (e := e) C T i).trans large)
    have good (j : Fin k) := ih (by omega) (sub j) (subData j) (fun x => leafCap _) (src j) (fun u => base ⟨j,u⟩) (q.1 j)
    exact F.savePrivatePrograms_forall store rows number (fun pr => pr.ScalarBound (max U (max 1 pr.size))) i c q.2 old
      (s.privatePrograms_scalarBound e q.2 old fields (rows.sites i c q.2) (store.number i c q.2) (rows.ports (i.val+1))
        (rows.seeds i) number hm full (pool i c q.2 _ _ full) limit good)

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOperands

/-! # Clipped intervals and histogram counts of the selected physical operand frame

The old population and pointer pins are aliases of one measured source
table. A common input frame can carry that table, the actual histogram
guess, the saved directory and prior frozen rows. The two real arithmetic
passes require only the table's published pins and the guess coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Crossing Cover Epoch Shortening Shortening.PublicDenseReceipt Shortening.SeedIntervals
open DirectoryCircuit PackedHistoryCircuit.Normalized ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

variable {D m M w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ] (O : Operands I A D M w)
variable (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ)

/-- The two compiled outputs on the shared native register assignment. -/
structure OperandPass where
  /-- Span, start and ordinal of each physical clipped cable band. -/
  cut : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w)
  /-- The computed number of matched blocks and each guessed histogram count. -/
  counts : Frame σ (A × Option (Fin e.count) × Fin w)
  /-- This very clipping pass satisfies the shared terminal-hook contract. -/
  clips : InheritedHook.ComputesCuts (m := m) (mapPins selectPin O.pop) O.code O.perm cut
  /-- Count words read the measured bin and its assigned guessed input. -/
  histogram : ∀ {P : Type} {bits : P → ℕ} (N : Network D P bits) (bin : N.Edge → Option A)
    (slot : N.Edge ↪ Fin M) (x : σ → Bool), PublicPopulation.Represents (mapPins selectPin O.pop) N bin slot O.code x →
    (∀ a, count N bin a < 2^w) →
    (∀ a, value (fun j => counts.eval x (a,none,j)) = blocks N bin O.perm m a) ∧
      ∀ a u j, counts.eval x (a,some u,j) = x (guess a u j)

/-- Both true circuits have one common coefficient and degree fixed before the seed alphabet,
sparse row count, input pins and address width. The number of public sites does not enter
either of these source scans. -/
theorem exists_operandPass (hm : 0 < m) :
    ∃ G p : ℕ, ∀ {M w : ℕ} {I A σ : Type} [Fintype I] [Fintype A] [Fintype σ]
      (O : Operands I A D M w) (selectPin : O.Pin → σ) (guess : A → Fin e.count → Fin w → σ),
      ∃ run : OperandPass e O selectPin guess, ∀ L,
        1≤L → Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L → w+Nat.clog 2 (e.count+1)+1 ≤ L →
        run.cut.size+run.counts.size ≤ (M+Fintype.card A+1)*G*L^p := by
  obtain ⟨C,j,cuts⟩ := InheritedHook.exists_shared_cut D m hm
  obtain ⟨F,k,counts⟩ := histogram_frames e hm
  obtain ⟨G,p,budget⟩ := round_cost_polylog e C j F k 0 0
  refine ⟨G,p,?_⟩
  intro M w I A σ _ _ _ O selectPin guess
  let pop := mapPins selectPin O.pop
  obtain ⟨cut,cutSize,correct⟩ := cuts M O.keyBits w pop O.code O.perm
  obtain ⟨hc,countSize,read⟩ := counts M O.keyBits w pop O.code O.perm guess
  let result : OperandPass e O selectPin guess := ⟨cut,hc,correct,fun N bin slot x represented room => by
    obtain ⟨blocks',digits⟩ := read N bin slot x represented room
    exact ⟨fun a => by simpa only [blocks,CutCircuit.dense_count] using blocks' a,digits⟩⟩
  refine ⟨result,?_⟩
  intro L hL hkey hword
  have h := budget M 0 O.keyBits w 0 L pop O.code hL (by omega) hkey hword
  simp only [Nat.zero_add] at h
  apply le_trans _ h
  change cut.size + hc.size ≤ _
  unfold roundSourceCost
  omega

/-- The fixed coefficient of the two physical source scans. -/
noncomputable def passCoefficient (hm : 0 < m) := (exists_operandPass e hm).choose

/-- The fixed logarithmic degree of the two physical source scans. -/
noncomputable def passDegree (hm : 0 < m) := (exists_operandPass e hm).choose_spec.choose

/-- The actual clipping and histogram circuits selected once for these source and guess pins. -/
noncomputable def selectedPass (hm : 0 < m) : OperandPass e O selectPin guess :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose

/-- Uniform size bound of the same two circuits returned by `selectedPass`. -/
theorem selectedPass_size (hm : 0 < m) {L : ℕ} (positive : 1≤L)
    (keys : Nat.clog 2 (Fintype.card A+M)+O.keyBits+w+1 ≤ L)
    (terms : w+Nat.clog 2 (e.count+1)+1 ≤ L) :
    (selectedPass e O selectPin guess hm).cut.size+(selectedPass e O selectPin guess hm).counts.size ≤
      (M+Fintype.card A+1)*passCoefficient e hm*L^(passDegree e hm) :=
  ((exists_operandPass e hm).choose_spec.choose_spec O selectPin guess).choose_spec L positive keys terms

variable {D' lev prior copies sites rows seeds w' : ℕ} [NeZero D']
variable {e' : PaidIdentity K D' m} {B Input Shared : Type} [Fintype B] [Fintype Input] [Fintype Shared]
variable {P : Type} {bits : P → ℕ} {child : Fin copies → PlacedPack D' P bits K (Cube D') prior}
variable {op : Operands Input ((Cube D' → Deck (lev+1)) × B) D' rows w'}
variable {pins : op.Pin → Shared} {histogramPins : ((Cube D' → Deck (lev+1)) × B) → Fin e'.count → Fin w' → Shared}
variable (run : OperandPass e' op pins histogramPins) (s : Stage m B lev child)
variable (old : (raw child).layout.Site ↪ Fin sites) (slot : (raw child).layout.Edge ↪ Fin rows)
variable (seed : ((Cube D' → Deck (lev+1)) × B) ≃ Fin seeds) (y : Input → Bool) (x : Shared → Bool)
variable (selected : op.OnStage e' s old slot seed y) (assigned : x ∘ pins = op.frame.eval y)

omit [NeZero D] in
include selected assigned in
/-- On the concrete selected stage, every cut row is the same span and ordinal
used by its original stable cable table. This includes all frozen cable widths. -/
theorem OperandPass.selected_cut (z : (raw child).layout.Edge) (b : Band D') (field : CutCircuit.Result) :
    value (fun j => run.cut.eval x ((slot z,b),field,j)) =
      field.read (CutCircuit.liveDescriptor (raw child).layout slot s.bin s.perm m (fun a => (op.code a).val) z b) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  rw [perm]
  exact run.clips _ _ _ x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a)) lifted.widths z b field

omit [NeZero D] in
include selected assigned in
/-- The selected histogram reads the true matched block total on this same
stage, alongside the unchanged source guess digits. -/
theorem OperandPass.selected_counts :
    (∀ a, value (fun j => run.counts.eval x (a,none,j)) = s.matched a) ∧
      ∀ a u j, run.counts.eval x (a,some u,j) = x (histogramPins a u j) := by
  obtain ⟨perm,_,ready⟩ := selected
  have lifted := ready_map e' pins op.pop op.col op.code seed (raw child) s.bin s.positive old slot _ x
    (assigned ▸ ready)
  have μ : 1 ≤ widthMultiplier e' := by unfold widthMultiplier; omega
  obtain ⟨hc,hh⟩ := run.histogram (raw child).layout s.bin slot x lifted.population
    (fun a => (Nat.le_mul_of_pos_left _ μ).trans_lt (lifted.room a))
  exact ⟨fun a => by simpa only [Stage.matched_eq,perm] using hc a,hh⟩

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateOwners

/-! # Stable physical source names at every original and inserted subdivision site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open Crossing Shortening Shortening.PublicCapacity ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D np extra C C' d d' k k' w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {s : Shape} {σ : Type*} [Fintype σ]
variable (old : Rows s N) (route : N.WireRoutes) (fit : ∀ e, route.interior e ≤ extra)
variable (portID : P ↪ Fin np)
variable (oldF : CellAddressCircuit.Fields s.sites s.edges np C d k w σ)
variable (newF : CellAddressCircuit.Fields (s.sites+extra*s.edges) ((extra+1)*s.edges) np C' d' k' w σ)
variable (work extent : Fin s.sites → Fin w → σ) (present : Fin ((extra+1)*s.edges) → σ)
local notation3 "G" => N.subdivide route
local notation3 "rows" => old.subdivide route extra fit
variable {x : σ → Bool} (oldData : Views.EndpointData N oldF old.site old.edge portID x)
variable (newData : Views.EndpointData (N.subdivide route) newF (old.subdivide route extra fit).site (old.subdivide route extra fit).edge portID x)
variable (live : ∀ i, x (present i) = true ↔ i ∈ Set.range (old.subdivide route extra fit).edge)
variable (shape : ∀ e, route.interior e = 0 ∨ route.interior e = extra)
local notation3 "ins" => inputs oldF newF work extent present

/-- Fixed rectangle name of an actual interior hop equality. -/
def nameRelay (j : (e : N.Edge) × Fin (route.interior e)) : Row s.edges np extra :=
  .inr (old.edge j.1,j.2.castLE (fit j.1))

/-- The true rows installed at a given site after one physical subdivision. -/
def Candidate : (G).Site → Row s.edges np extra → Prop
  | .inl v,t => ∃ r : Placement.Row N v, 0 < Placement.width N v r ∧ .inl (nameOld old portID v r) = t
  | .inr j,t => t = nameRelay (np:=np) old route fit j

/-- Physical owner test applied to the same public enable and destination-pointer pins as the emitter. -/
noncomputable def selectedAt (siteKey : ℕ) (r : Row s.edges np extra) : Bool :=
  (ins).eval x (r,.inl ()) && decide (value (fun j => (ins).eval x (r,.inr (.inl j))) = siteKey)

include oldData live in
/-- Every enabled source names an actual command at an actual site of the chosen
subdivision, and every such command is enabled. -/
theorem active_iff (t : Row s.edges np extra) :
    (ins).eval x (t,.inl ()) = true ↔ ∃ v, Candidate old route fit portID v t := by
  rcases t with a | ⟨i,j⟩
  · rw [old_enabled_iff old portID oldF newF work extent present oldData]
    constructor
    · rintro ⟨v,r,hw,h⟩
      exact ⟨.inl v,r,hw,congrArg Sum.inl h⟩
    · rintro ⟨v | j,h⟩
      · obtain ⟨r,hw,he⟩ := h
        exact ⟨v,r,hw,Sum.inl.inj he⟩
      · cases h
  · rw [relay_enabled_iff old oldF newF work extent present route fit live]
    constructor
    · rintro ⟨e,rfl,hi⟩
      exact ⟨.inr ⟨e,⟨j.val,hi⟩⟩,rfl⟩
    · rintro ⟨v | u,h⟩
      · obtain ⟨_,_,he⟩ := h
        cases he
      · obtain ⟨e,ui⟩ := u
        change Sum.inr (i,j) = Sum.inr (old.edge e,ui.castLE (fit e)) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj h)
        exact ⟨e,rfl,ui.isLt⟩

omit [Fintype P] in
include newData live shape in
/-- Every eligible command carries its unique actual successor site's sparse code. -/
theorem candidate_owner (v : (G).Site) (t : Row s.edges np extra) (h : Candidate old route fit portID v t) :
    value (fun j => (ins).eval x (t,.inr (.inl j))) = (newF.sites ((rows).site v)).val := by
  simp only [inputs,Frame.subst_eval,source_owner]
  cases v with
  | inl a =>
    obtain ⟨r,_,rfl⟩ := h
    exact old_owner old route fit portID oldF newF work extent present newData live shape a r
  | inr j =>
    change t = nameRelay (np:=np) old route fit j at h
    rw [h]
    exact relay_owner old route fit portID oldF newF work extent present newData j

include oldData newData live shape in
/-- The enable bit and actual owner word select exactly the named commands at a site. -/
theorem selectedAt_iff (v : (G).Site) (t : Row s.edges np extra) :
    selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site v)).val t = true ↔
      Candidate old route fit portID v t := by
  simp only [selectedAt,Bool.and_eq_true,decide_eq_true_eq]
  have gate := active_iff old route fit portID oldF newF work extent present oldData live t
  have own := candidate_owner old route fit portID oldF newF work extent present newData live shape
  constructor
  · rintro ⟨alive,key⟩
    obtain ⟨v',hc⟩ := gate.mp alive
    obtain rfl := (rows).site.injective (newF.sites.injective (Fin.ext ((own v' t hc).symm.trans key)))
    exact hc
  · intro hc
    exact ⟨gate.mpr ⟨v,hc⟩,own v t hc⟩

include oldData newData live shape in
/-- Stable filtering for each retained original site gives exactly its positive-width
endpoint and port copy rows, in its own canonical original table order. -/
theorem selectedAt_oldRows (v : N.Site) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inl v))).val) =
      (oldRows old portID v).map (fun r => .inl (nameOld old portID v r)) :=
  selected_old old portID v _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inl v))

include oldData newData live shape in
/-- A relay receives exactly its own one physical command, even when the original
edge has zero width. -/
theorem selectedAt_relayRows (j : (e : N.Edge) × Fin (route.interior e)) :
    selected (selectedAt oldF newF work extent present (x:=x) (newF.sites ((rows).site (.inr j))).val) =
      [nameRelay old route fit j] :=
  selected_relay _ _ (selectedAt_iff old route fit portID oldF newF work extent present
    oldData newData live shape (.inr j))

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryGateCost

/-! # Charging the complete chronological source and the final bindings

Anchor boxes, frozen rows, final binding rows, and reports are charged at their
actual static counts. Private factor bytes do not enter the gate volume.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape Packing.BankPacket Packing.Word LiveWords SiteWords

variable {a C cap : ℕ} {R B U V E Orig : Type}

private theorem roster_sum (S : Schema R B) (L : Schema U V) (f : Slot a R U → ℕ) :
    (∑ i : Fin (roster a S L).length, f ((roster a S L).get i)) =
      (∑ j : Fin a, f (.inl j)) + f (.inr none) +
      (S.rows.map fun r => f (.inr (some (.inl r)))).sum +
      (L.rows.map fun u => f (.inr (some (.inr u)))).sum := by
  rw [←List.sum_ofFn]
  change (List.ofFn (fun i : Fin (roster a S L).length => f (roster a S L)[i.val])).sum = _
  rw [List.ofFn_getElem_eq_map]
  simp [roster,List.map_map,Function.comp_def,←List.ofFn_eq_map,List.sum_ofFn,Nat.add_assoc]

private theorem format_nodes (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (v : Slot a R U) :
    ∀ e ∈ tape (format S L sh lh v), e.nodes ≤ 3 := by
  rcases v with j | _ | r | u
  · simp [format,tape,WidthExpr.nodes]
  · simp [format,tape,WidthExpr.nodes]
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact Stored.placed_fromTags_nodes _ _ _ _ _ he
  · intro e he
    simp only [format,tape,List.mem_cons,List.flatMap_singleton] at he
    rcases he with rfl | he
    · exact (by decide : 1 ≤ 3)
    · exact (Stored.fromTags_nodes _ _ _ he).le.trans (by decide)

/-- Number of immutable tag words of all declared row pieces, in chronological
order. Inactive rows are included because they still occupy source columns. -/
def tagWords (S : Schema R B) := (S.rows.map fun r => (S.tags r).length).sum

private theorem sum_bound {A : Type} (rows : List A) (f g : A → ℕ) (bound : ∀ r, f r ≤ 9*(g r+1)) :
    (rows.map f).sum ≤ 9*((rows.map g).sum+rows.length) := by
  induction rows with
  | nil => simp
  | cons r rows ih => simp only [List.map_cons,List.sum_cons,List.length_cons]; have := bound r; omega

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))

local notation3 "T" => template S L boxes sh lh priv rep

/-- Number of body scalar columns in the complete history/final roster. A
malformed reserved slot uses at most nine words per input tag plus one tag. -/
theorem recordSlots_bound :
    (T).recordSlots.length ≤ 9*(tagWords S + S.rows.length + tagWords L + L.rows.length) := by
  let cost := fun v : Slot a R U => (tape (format S L sh lh v)).length-1
  have costS (r : R) : cost (.inr (some (.inl r))) ≤ 9*((S.tags r).length+1) := by
    simpa [cost,format,tape,Stored.placed_words_length] using Stored.fromTags_length_le (S.tags r) (pin _ (sh r))
  have costL (u : U) : cost (.inr (some (.inr u))) ≤ 9*((L.tags u).length+1) := by
    simpa [cost,format,tape] using Stored.fromTags_length_le (L.tags u) (pin _ (lh u))
  have hist := sum_bound S.rows (fun r => cost (.inr (some (.inl r)))) _ costS
  have final := sum_bound L.rows (fun u => cost (.inr (some (.inr u)))) _ costL
  have zero (j : Fin a) : cost (.inl j)=0 := rfl
  rw [Template.recordSlots_sum]
  change (∑ i, cost ((roster a S L).get i)) ≤ _
  rw [roster_sum S L cost]
  simp only [zero,Finset.sum_const_zero,show cost (.inr none)=0 from rfl,Nat.zero_add]
  unfold tagWords
  omega

/-- Public source volume in physical input units: original site anchors, both
chronological row tapes, cell report words, and the one-copy box directories. -/
def sourceVolume [Fintype E] :=
  1+a+C+S.rows.length+tagWords S+L.rows.length+tagWords L+Fintype.card E+
    (∑ i, (boxes i).length)+(∑ i, (boxWords (boxes i)).length)+
      ∑ c, (1+((rep c).map fun row => 1+row.length).sum)

private theorem box_sum (m : List (Source.Box Orig) → ℕ) (zero : m []=0) :
    (∑ i, m ((T).boxes i)) = ∑ j, m (boxes j) := by
  let f : Slot a R U → ℕ := fun v => m (v.elim boxes (fun _ => []))
  change (∑ i, f ((roster a S L).get i)) = _
  rw [roster_sum S L f]
  simp [f,zero]

/-- The actual sparse public volume of the template is linear in the source
records, independently of multiplicity values and original opaque factor tables. -/
theorem publicVolume_le_source [Fintype E] :
    (T).publicVolume ≤ 64 * sourceVolume S L boxes rep := by
  let base := fun _ : Fin (roster a S L).length => Fin.last C
  have nodes (z : (T).RowPin) : (tape ((T).format z.1))[z.2].nodes ≤ 3 :=
    format_nodes S L sh lh ((roster a S L).get z.1) _ (List.getElem_mem _)
  have bound := (T).publicVolume_le base 3 nodes
  have boxn := box_sum S L boxes sh lh priv rep List.length rfl
  have boxw := box_sum S L boxes sh lh priv rep (fun xs => (boxWords xs).length) rfl
  rw [boxn,boxw] at bound
  have r := recordSlots_bound S L boxes sh lh priv rep
  have slots : (roster a S L).length = a+1+S.rows.length+L.rows.length := by simp [roster]; omega
  have report (c : Fin (C+1)) : (T).reportWordCount c = 1+((rep c).map fun row => 1+row.length).sum := rfl
  simp only [report] at bound
  unfold sourceVolume
  omega

private theorem public_box_cap (xs : List (Source.Box Orig)) (cap : ℕ)
    (h : ∀ fs, Sum.inl fs ∈ xs → (fieldList factor fs).length ≤ cap) :
    (boxWords xs).length ≤ cap*(xs.filterMap Sum.getLeft?).length := by
  induction xs with
  | nil => simp [boxWords]
  | cons x xs ih =>
    have rest := ih (fun fs hm => h fs (List.mem_cons_of_mem _ hm))
    cases x with
    | inr a =>
      rw [show (Sum.inr a :: xs).filterMap Sum.getLeft? = xs.filterMap Sum.getLeft? from rfl]
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.nil_append] using rest
    | inl fs =>
      have width := h fs List.mem_cons_self
      simpa only [boxWords,List.map_cons,List.flatMap_cons,Source.boxPart,Source.Part.publicBuffer,
        List.length_append,List.filterMap_cons,Sum.getLeft?,List.length_cons,Nat.mul_succ,Nat.add_comm _ cap] using
        Nat.add_le_add width rest

/-- When public one-copy boxes have at most the indicated serialization width,
their volume is bounded by that width times the count of public boxes. Original
opaque sites are absent from this count regardless of their delivered body size. -/
theorem publicBoxes_le (boxes : Fin a → List (Source.Box Orig)) (width : ℕ)
    (h : ∀ j fs, Sum.inl fs ∈ boxes j → (fieldList factor fs).length ≤ width) :
    (∑ j, (boxWords (boxes j)).length) ≤ width*(∑ j, ((boxes j).filterMap Sum.getLeft?).length) := by
  simpa only [Finset.mul_sum] using
    Finset.sum_le_sum (s := Finset.univ) (fun j _ => public_box_cap (boxes j) width (h j))

variable {σ : Type} [Fintype σ] [Fintype E] {k w q : ℕ}

/-- Gate count of the actual ordered assembler with its canonical least padded
sort widths, charged against the physical chronological history volume. -/
theorem frame_size_le_source (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedFrame up anchors base pointer pad dest H).size ≤
      up.size+anchors.size+16000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedFrame_cubic up anchors base pointer pad dest H W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3) (Nat.mul_le_mul_left 250000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

/-- The physical compiled gate table has the same chronological charge, with
the factor of four of the Boolean frame serializer included. -/
theorem table_size_le_source {u : ℕ}
    (up : VPVNP.VerifierNetwork.Frame σ (Base (roster a S L).length k w E (Field cap)))
    (anchors : VPVNP.VerifierNetwork.Frame σ (Fin (roster a S L).length × Fin q))
    (base : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (T).Fields)
    (pad : (roster a S L).length < 2^q) (dest H : ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (W : ℕ)
    (wk : k≤W) (ww : w≤W) (wq : q≤W) (wp : (T).publicDepth≤W) (wd : (T).chunkDepth≤W)
    (wb : (T).recordDepth≤W) (wh : Nat.clog 2 ((roster a S L).length+(C+1)) ≤ W) :
    ((T).orderedGeometry up anchors base pointer (T).sort_rooms.2.2 pad (T).chunkDepth (T).sort_rooms.1
      dest H pins).size ≤ 4*(up.size+anchors.size)+64000000*sourceVolume S L boxes rep*(W+1)^3 := by
  have h := (T).orderedGeometry_cubic up anchors base pointer pad dest H pins W wk ww wq wp wd wb wh
  have cost := Nat.mul_le_mul_right ((W+1)^3)
    (Nat.mul_le_mul_left 1000000 (publicVolume_le_source S L boxes sh lh priv rep))
  rw [← Nat.mul_assoc] at cost
  exact h.trans (Nat.add_le_add_left cost _)

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSelectedWordRoom

/-! # Word room for the actual subdivided and stored banks at selected epochs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover Epoch Shortening Packing Packing.CoverScale Packing.DeckGrid Diagonal TeamScales Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The genuine full-program epoch multiplier is included in the common selected
scale by the published extra-factor budget. -/
theorem publicProgramFactor_rate {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ (s.α : ℝ)/10 := by
  have hpos : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  exact s.rate hpos (reserved.trans (epochGrowth_bounds S x).2.2.2.2.2)

private theorem room_of_exponent {a x : ℕ} (s : EpochScales S a x) (β : ℝ) (ha : (s.α : ℝ) ≤ β) (small : β < 1/1000)
    (growth : (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ β/10)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  let q := Fintype.card (Cube D)
  let _ : NeZero q := ⟨Fintype.card_pos.ne'⟩
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hc : 0 < S.publicProgramFactor := by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have fanRate := s.rate (epochCopies_pos S) (epochGrowth_bounds S x).2.1
  obtain ⟨ω,hω,actual⟩ := eventually_seed_actual_caps (hα.trans_le ha) small hτ (s.tau_small.trans_le (by linarith)) (epochCopies_pos S)
    hc (fanRate.trans (by linarith)) growth q headerFactor
  refine ⟨ω,hω,?_⟩
  filter_upwards [actual,eventually_ge_atTop 1] with n caps hn
  intro r hr maxR d hd q' deg H cap dB b T M
  obtain ⟨hp,he,_⟩ := caps r hr maxR d hd
  have copies : b ≤ width n β := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) ha)
  have mass : baseMass deg cap H b dB ≤ baseMass deg cap H (width n β) dB := Nat.add_le_add_left (Nat.mul_le_mul_right _ copies) _
  have smaller := (Nat.mul_le_mul_left 7 (Nat.mul_le_mul_left (S.publicProgramFactor^T) mass)).trans he
  refine ⟨(Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5 copies)).trans hp,smaller,smaller.trans_lt ?_⟩
  have rounded : TeamScales.width n (1/5) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1:ℝ) ≤ n) (by norm_num : (1/5:ℝ) ≤ 1)).trans_eq
      (Real.rpow_one _))
  have bits := Nat.size_le.mp (CellMacro.Generator.size_le_logWidth n r hr)
  exact rounded.trans_lt (bits.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)))

/-- The actual propagated expanded bank fits the native word, simultaneously
at every processor count and every selected cover level. The bound covers
twice any intermediate cap and three times the terminal directory cap. -/
theorem eventually_bank_word_room {a x : ℕ} (s : EpochScales S a x) (reserved : S.publicProgramFactor ≤ x)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) :=
  room_of_exponent S s _ le_rfl s.alpha_small (publicProgramFactor_rate S s reserved) headerFactor

/-- The complete per-epoch stored-program multiplier obeys the selected
growth bound, including the subdivision surcharge. -/
theorem calibrated_program_rate {a x : ℕ} (s : EpochScales S a x) :
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor ≤ 3*(s.α : ℝ)/10 := by
  have hτ : 0 < (s.τ : ℝ) := by exact_mod_cast s.tau_pos
  have hb : 0 < S.bankRecordFactor := by unfold SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor; positivity
  have bankLe := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (show (0 : ℝ) < S.bankRecordFactor by exact_mod_cast hb)
    (show (S.bankRecordFactor : ℝ) ≤ (S.bankRecordFactor+1 : ℕ) by exact_mod_cast Nat.le_succ S.bankRecordFactor)
  have bank := (mul_le_mul_of_nonneg_left bankLe hτ.le).trans s.bank_rate
  have c : Real.logb 2 1040 ≤ 11 := calc
    _ ≤ Real.logb 2 ((2 : ℝ)^11) := Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by norm_num)
    _ = 11 := by rw [Real.logb_pow]; norm_num
  calc
    (s.τ : ℝ)*Real.logb 2 S.publicProgramFactor =
        (s.τ : ℝ)*(Real.logb 2 1040+Real.logb 2 S.bankRecordFactor) := by
      rw [SiteSchedule.publicProgramFactor,Nat.cast_mul,Real.logb_mul (by norm_num) (by exact_mod_cast hb.ne')]
      norm_num
    _ ≤ (s.τ : ℝ)*11+(s.α : ℝ)/10 := by rw [mul_add]; exact add_le_add (mul_le_mul_of_nonneg_left c hτ.le) bank
    _ ≤ 3*(s.α : ℝ)/10 := by linarith [s.tau_small]


/-- For every positive cube dimension the fixed subdivision multiplier contributes
less than eleven binary digits per epoch. An enlarged auxiliary exponent absorbs this term while preserving the
original seed multiplicity and the prescribed public and private thresholds. -/
theorem eventually_calibrated_bank_word_room {a x : ℕ} (s : EpochScales S a x) (dim : 1 ≤ a)
    (headerFactor : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n:ℝ)^ω) →
      ∀ d, d+1 = initialDepth (Fin (Fintype.card (Cube D))) r n →
      let q := Fintype.card (Cube D)
      let deg := Fintype.card (Direction q)
      let H := seedChannelWidth n r q d
      let cap := seedBoxCapacity n r q d deg
      let dB := seedDescriptionWidth n r q d (headerFactor*logWidth r n) (BottomGridBank.bodyBudget cap)
      let b := width n (s.α : ℝ)
      let T := epochs (s.τ : ℝ) n
      let M := S.publicProgramFactor^T*baseMass deg cap H b dB
      5*b*(S.publicProgramFactor^T*seedPublicBase deg) ≤ TeamScales.width n (1/100) ∧
        7*M ≤ TeamScales.width n (1/5) ∧ 7*M < 2^(60*logWidth r n) := by
  have hα : 0 < (s.α : ℝ) := by exact_mod_cast s.alpha_pos
  have αcube := s.alpha_cube
  have adim := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ a by exact_mod_cast dim) hα.le
  exact room_of_exponent S s (3*(s.α : ℝ)) (by linarith) (by linarith) (calibrated_program_rate S s) headerFactor

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end
