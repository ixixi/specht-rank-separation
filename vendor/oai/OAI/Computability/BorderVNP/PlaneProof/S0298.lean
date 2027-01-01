module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0257

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFactory

/-! # Exterior sewing for a physical packing factory

The public factory fixes the exact history index and final layout. Two
properties of its geometry enter this construction: the actual site map
retaining each input attachment, and the sum of its tagged terms over those
same attained histories. Cable order within an epoch can therefore be
chosen by the factory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.PhysicalEpochs Packing.DeckGrid
open CellEntries TeamContraction ParseBatch
open scoped BigOperators Classical

variable {D : ℕ} {K E : Type} [Field K] [Field E] (F : Factory D K)
    {R r t pins link inner n : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ)
    (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {start T copies : ℕ} (deep : F.floor+1+F.drop*T ≤ start) (count : F.fan^T*copies = R+1)
    (bottom : F.State (fun _ : Fin (GridHosts.tileCount axes gridDepth) =>
      copies*GridHosts.inputBlockWidth r n axes gridDepth) start 0)
    (installed : bottom.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- The retained input vertices in each actual flattened output of the public factory. -/
abbrev FactoryHosts :=
  ∀ q : (F.histories deep bottom T).Index,
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout

variable (hosts : FactoryHosts F axes gridDepth deep bottom)
    {Team Owners Param Gadget Hidden : Type}
    [Fintype Team] [Fintype Owners] [Fintype Param] [Fintype Hidden] {exp : ℕ}
    (tags : ∀ (q : (F.histories deep bottom T).Index) (_ : Fin (F.fan^T) → Hidden),
      Tracked Owners Param Gadget exp ((F.histories deep bottom T).term q).pack.layout)

/-- The actual grouped network and its private tables for one public history
and one array of private bottom choices. All exterior wires connect the
stored hosts of the original ordered processor fields. -/
noncomputable def factorySewnTerm (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :=
  let L := (flattenPack T ((F.histories deep bottom T).term q).pack).layout
  let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
  let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
  h.grouped hg (GridHosts.gridRoom G Fintype.card_pos) (FineView.tracked L lane (tags q z).flat)

/-- The physical processor words of this particular grouped exterior assignment. -/
noncomputable def factoryInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth)
    Fintype.card_pos (F.fan^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- Each bottom copy reads the original team and processor at the actual
grid lane under either physical factory. -/
theorem factoryInputs_read (pin : Fin pins → Bool) (ext : Exterior R r link → Bool)
    (i : Fin (F.fan^T)) (c : Fin copies) (v : Fin r × Fin (Prewire.publicWidth G)) :
    let V := GridHosts.tileCount axes gridDepth
    let g := GridHosts.inputBlockWidth r n axes gridDepth
    let lane := Network.repeatLane (fun _ : Fin V => g) (GridHosts.wiredLane G V Fintype.card_pos) copies (c,v)
    factoryInputs F G axes gridDepth count pin ext (i,lane.1) lane.2 =
      Prewire.publicBits G ((GridHosts.teamBlocks (F.fan^T) copies count).symm (i,c)) pin ext v :=
  GridHosts.grouped_publicBits G Fintype.card_pos (F.fan^T) copies count pin ext i c v

set_option maxHeartbeats 2000000 in
/-- A factory's own tagged history expansion remains exact after connecting
the physical shared exterior bits and supplying the delivered literals and
pin. Both sides use the original layout and the same public histograms. -/
theorem sum_factory_sewn (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)
    (values : Gadget → E)
    (expansion : ∀ x : Ports (fun _ : Fin (F.fan^T) × Fin (GridHosts.tileCount axes gridDepth) =>
        copies*GridHosts.inputBlockWidth r n axes gridDepth),
      (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
        ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
          ((tags q z).flat.valued values).tensor x)
    (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Hidden,
      ((base z).valued values).tensor (fun p => factoryInputs F G axes gridDepth count pin ext (i,p))) =
    ∑ q : (F.histories deep bottom T).Index, ∑ z : Fin (F.fan^T) → Hidden,
      ((factorySewnTerm F G axes gridDepth order position deep count bottom installed hosts tags hg q z).valued values).tensor bank := by
  let H := F.histories deep bottom T
  let input := factoryInputs F G axes gridDepth count pin
  let term := fun (q : H.Index) (z : Fin (F.fan^T) → Hidden) (ext : Exterior R r link → Bool) =>
    ((tags q z).flat.valued values).tensor (input ext)
  calc
    _ = ∑ ext, ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, term q z ext :=
      Finset.sum_congr rfl fun ext _ => expansion (input ext)
    _ = ∑ q : H.Index, ∑ z : Fin (F.fan^T) → Hidden, ∑ ext, term q z ext := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro q _
      apply Finset.sum_congr rfl
      intro z _
      let L := (flattenPack T (H.term q).pack).layout
      let retained := (Retains.parallel (fun _ : Fin (F.fan^T) => Retains.ofEq installed.symm)).trans (hosts q)
      let h := GridHosts.blockHosts G axes gridDepth order position (F.fan^T) copies count L retained
      let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos (F.fan^T) copies count
      exact (physical_grouped G h hg (GridHosts.gridRoom G Fintype.card_pos)
        (FineView.tracked L lane (tags q z).flat) values pin bank delivered).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFactoryRetention

/-! # Iterating the site map of an actual packing factory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs

variable {D : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (F : Factory D K) {start T : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Each actual local epoch retains the child boxes at the vertices of its
own chosen profile. Both a direct and an input-sorted crossing can supply
this address map. -/
abbrev FactoryStepHosts := ∀ (n : ℕ) (_ : n < T) (c : Fin F.fan → F.State bits start n)
    (q : (F.epoch deep n c).Index), Retains (parallelPacks fun i => (c i).pack).layout
      ((F.epoch deep n c).term q).pack.layout

variable (step : FactoryStepHosts (bits := bits) F deep) (bottom : F.State bits start 0)

/-- Compose the true per-epoch site maps on the nested history, prefixing
each branch by its own child number. -/
noncomputable def factoryNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (F.histories deep bottom n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.pack) n (leavesEquiv F.fan Unit n fun _ => ())).layout
      ((F.histories deep bottom n).term q).pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := F.histories deep bottom n
    let c := fun i : Fin F.fan => H.term (q.1 i)
    exact (Retains.parallel fun i => factoryNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (step n (Nat.lt_of_succ_le hn) c q.2)

/-- Original vertex addresses for the true flattened outputs of the whole
factory, with the leaf number in the outer row-major order. -/
noncomputable def factoryOuterHosts (q : (F.histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin (F.fan^T) => bottom.pack)).layout
      (flattenPack T ((F.histories deep bottom T).term q).pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.pack) T (fun _ => ())).trans
    (factoryNestedHosts F deep step bottom T le_rfl q).flat

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundRecordEquiv

/-!
# Exact agreement of physical and record-carrying histograms

The original and decorated programs have one-to-one public histograms.
At each node the child correspondence merely transports the selector index
through equality of the actual child tuple. Consequently the original and
decorated physical layouts agree on the corresponding history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Packing BorderVNP.Epoch.Round
open scoped Classical

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view) (direct : F.Direct)

/-- Original and record-carrying histories with the exact same underlying state. -/
structure RecordMatch (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0) where
  /-- A bijection of the attained joint profile choices. -/
  index : (F.system.histories n hn (leavesEquiv k _ n flat)).Index ≃
    ((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).Index
  /-- Forgetting the carried records recovers the same physical state. -/
  stored : ∀ i, (((F.withRecords direct).system.layer n).state
    (((F.withRecords direct).system.histories n hn (leavesEquiv k _ n tracked)).term (index i))).1 =
    (F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term i)

private theorem advance_cast (i : Fin b) {c u : Fin k → states i.val} (h : c = u)
    (q : (F.step i c).Index e) :
    F.advance i u ((Equiv.cast (congrArg (fun a => (F.step i a).Index e) h)) q) = F.advance i c q := by
  cases h; rfl

set_option maxHeartbeats 2500000 in
/-- Bijection from the given flat input tuple's actual histogram tree to the same histogram
tree with record fields carried separately at each input occurrence. -/
noncomputable def matchRecords : ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → states 0)
    (tracked : Fin (k^n) → Tracked view 0), (∀ i, (tracked i).1 = flat i) → F.RecordMatch direct n hn flat tracked
  | 0, _, flat, tracked, h => ⟨Equiv.refl _,fun _ => h 0⟩
  | n+1, hn, flat, tracked, h => by
    let j : Fin b := ⟨n,by omega⟩
    let G := F.withRecords direct
    let old (i : Fin k) := F.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => flat (copyIndex k n (i,x))))
    let fresh (i : Fin k) := G.system.histories n (by omega)
      (leavesEquiv k _ n (fun x => tracked (copyIndex k n (i,x))))
    let sub (i : Fin k) := matchRecords n (by omega) (fun x => flat (copyIndex k n (i,x)))
      (fun x => tracked (copyIndex k n (i,x))) (fun x => h _)
    let tuple : (∀ i, (old i).Index) ≃ (∀ i, (fresh i).Index) := Equiv.piCongrRight (fun i => (sub i).index)
    let c (x : ∀ i, (old i).Index) (i : Fin k) := (F.system.layer n).state ((old i).term (x i))
    let u (y : ∀ i, (fresh i).Index) (i : Fin k) := ((G.system.layer n).state ((fresh i).term (y i))).1
    have ha (x : ∀ i, (old i).Index) : c x = u (tuple x) := funext (fun i => ((sub i).stored (x i)).symm)
    let fiber (x : ∀ i, (old i).Index) : (F.step j (c x)).Index e ≃ (F.step j (u (tuple x))).Index e :=
      Equiv.cast (congrArg (fun a => (F.step j a).Index e) (ha x))
    let whole : (Σ x : ∀ i, (old i).Index, (F.step j (c x)).Index e) ≃
        (Σ y : ∀ i, (fresh i).Index, (F.step j (u y)).Index e) := Equiv.sigmaCongr tuple fiber
    refine ⟨whole,?_⟩
    rintro ⟨x,q⟩
    exact F.advance_cast j (ha x) q

/-- The actual executed network is equal on corresponding histograms at every stage. -/
theorem executed_match {n : ℕ} {hn : n ≤ b} {flat : Fin (k^n) → states 0} {tracked : Fin (k^n) → Tracked view 0}
    (matchR : F.RecordMatch direct n hn flat tracked)
    (i : (F.system.histories n hn (leavesEquiv k _ n flat)).Index) :
    (F.withRecords direct).executed n (((F.withRecords direct).system.histories n hn
      (leavesEquiv k _ n tracked)).term (matchR.index i)) =
      F.executed n ((F.system.histories n hn (leavesEquiv k _ n flat)).term i) := by
  rw [(F.withRecords direct).executed_eq_state (F.withRecords_direct direct),F.executed_eq_state direct]
  exact congrArg (view n) (matchR.stored i)

/-- At the final depth, corresponding original and decorated histogram outputs are the
same physical pack, including all site and tensor data. -/
theorem terminal_match {flat : Fin (k^b) → states 0} {tracked : Fin (k^b) → Tracked view 0}
    (matchR : F.RecordMatch direct b le_rfl flat tracked) (i : F.Hist flat) :
    (F.withRecords direct).terminal tracked (matchR.index i) = F.terminal flat i := by
  exact F.executed_match direct matchR i

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundDenseSiteRecords

/-!
# Original and returned site records for the normalized dense program

The initial equality subdivision installs records on the actual flat
leaves. Each true dense histogram replays its own normalized steps and
destination saves. Final site rounding and flat port labelling preserve the
per-tile cap with the same fixed factor as in the geometric epoch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Actual sewn fields carried by a true dense terminal histogram above the original site leaves. -/
noncomputable def siteRecords (S : F.SaveNames) {L δ : ℝ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (q : F.Hist flat) :
    RecordData (F.terminal flat q).pack.layout :=
  F.replayRecords S b le_rfl flat (fun i => (sites i).installedData (fields i)) q

/-- The actual per-tile record certificate on the original terminal dense ordinal, for the
same final site motion as the length estimate and the same row-major flat port relabelling. -/
theorem siteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {d : ℕ} {L δ W X : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (q : F.Hist flat) (out : SiteOutput (F.terminal flat q) d L W X H) :
    let r := F.siteRecords S flat sites fields q
    ∀ t, 1+localRecords (flattenPack b (F.terminal flat q).pack).layout ex r.prior r.payload
        (fun v => reduceMove d (out.routes.flatten.origin v) = t) ≤ epochRecordFactor I L δ (fun i => C i*k) H*(1+M) := by
  intro r t
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have old := fun i => (sites i).installedData_within (fields i) ex M (hin i)
  have replay := F.replayRecords_bound S C cert ex init hinit b le_rfl flat (fun i => (sites i).installedData (fields i)) old q
  have hpos : 0 < factor^b*init := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide) _) _) hinit
  exact (flat_output_record_bound (F.terminal flat q) out r ex hpos replay t).trans_eq
    (by unfold epochRecordFactor; dsimp only [init,factor]; ring)

/-- Every intermediate normalized physical state has the same bound, for every choice of
a subarray of the original site leaves and every actual public profile of that subtree. -/
theorem intermediateSiteRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) {L δ : ℝ} (H : ℕ) {hδ : 0 < δ}
    (flat : Fin (k^b) → A 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (fields : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hin : ∀ i t, localRecords (sites i).pack.layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ b) (pick : Fin (k^n) → Fin (k^b)) (q : F.FlatHist n hn (flat ∘ pick)) :
    RecordsWithin (F.flatPack n hn (flat ∘ pick) q)
      (F.replayRecords S n hn (flat ∘ pick) (fun i => (sites (pick i)).installedData (fields (pick i))) q)
      ex (epochRecordFactor I L δ (fun i => C i*k) H*(1+M)) := by
  let factor := 1+∑ i, C i*k
  let init := (1+3*Fintype.card (Option (allowedMoves I L) × Fin (hopCount L δ)))*(1+M)
  have hinit : 0 < init := by dsimp only [init]; positivity
  have hf : 0 < factor := Nat.add_pos_left (by decide) _
  have old := fun i => (sites (pick i)).installedData_within (fields (pick i)) ex M (hin (pick i))
  have replay := F.replayRecords_bound S C cert ex init hinit n hn (flat ∘ pick)
    (fun i => (sites (pick i)).installedData (fields (pick i))) old q
  intro t
  apply (replay t).trans
  calc
    factor^n*init ≤ factor^b*init := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right hf hn)
    _ ≤ (1+H)*(factor^b*init) := Nat.le_mul_of_pos_left _ (by omega)
    _ = _ := by unfold epochRecordFactor; dsimp only [factor,init]; ring

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFactoryReplay

/-! # Tagged replay on an arbitrary physical factory's own output indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.FactoryReplay

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs
open scoped BigOperators Classical

variable {D exp : ℕ} {K E Team Param Gadget P Hidden : Type}
    [Field K] [Field E] [Fintype Team] [Fintype Param] [Fintype P]
    {bits : P → ℕ} (F : Factory D K) {T start : ℕ} (deep : F.floor+1+F.drop*T ≤ start)

/-- Row-major enumeration of the original batches after these packing stages. -/
noncomputable local instance {n : ℕ} : Fintype (Port F.fan Team n) := Replay.batchFinite F.fan Team n

/-- Tagged output on the very same index returned by the geometric factory. -/
abbrev Emit := ∀ (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
  (_tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
  (j : Fin (F.output deep ht child).terms), Tracked (Port F.fan Team (t+1)) Param Gadget exp
    ((F.output deep ht child).pack j).layout

variable (emit : Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) F deep)

private def move {A : Type*} {V : A → Type*} {p q : ProfileSum A} (h : p = q)
    (terms : ∀ j : p.Index, V (p.term j)) : ∀ j : q.Index, V (q.term j) := h ▸ terms

private theorem sum_move {A R : Type*} [AddCommMonoid R] {V : A → Type*} {p q : ProfileSum A}
    (h : p = q) (terms : ∀ j : p.Index, V (p.term j)) (eval : ∀ a, V a → R) :
    (∑ j, eval (q.term j) (move h terms j)) = ∑ j, eval (p.term j) (terms j) := by cases h; rfl

/-- Insert the tagged arithmetic terms at the corresponding factory node.
There are no public histories beyond the chosen terminal level. -/
noncomputable def advance : Outer.Advance (Team := Team) (Param := Param) (Gadget := Gadget) (b := exp)
    (fun _ (p : F.State bits start _) => p.pack.layout) (F.epoch deep) := by
  intro t child tagged
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  by_cases ht : t < T
  · exact move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged)
  · exact move (V := V) (dite_eq_right ht : F.epoch deep t child = _).symm (fun j : Empty => j.elim)

variable (values : Gadget → E)
    (correct : ∀ t ht child tagged x,
      (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit t ht child tagged j).valued values).tensor x)

include correct in
private theorem advance_sum (t : ℕ) (ht : t < T) (child : Fin F.fan → F.State bits start t)
    (tagged : ∀ i, Tracked (Port F.fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits F.fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((advance F deep emit t child tagged q).valued values).tensor x := by
  let V := fun p : F.State bits start (t+1) => Tracked (Port F.fan Team (t+1)) Param Gadget exp p.pack.layout
  let v := fun p (w : V p) => (w.valued values).tensor x
  refine (correct t ht child tagged x).trans ?_
  unfold advance
  rw [dite_eq_left ht]
  exact (sum_move (V := V) (dite_eq_left ht : F.epoch deep t child = _).symm (emit t ht child tagged) v).symm

variable [Fintype Hidden] (bottom : F.State bits start 0) (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- The terminal tagged term before flattening, with its own private bottom assignments. -/
noncomputable def terminal (q : (F.histories deep bottom T).Index) (z : Fin (F.fan^T) → Hidden) :
    Tracked (Port F.fan Team T) Param Gadget exp ((F.histories deep bottom T).term q).pack.layout :=
  Outer.term (fun _ (p : F.State bits start _) => p.pack.layout) bottom (F.epoch deep) base
    (advance F deep emit) T z q

include correct in
/-- On the very histories and public layouts of the factory, with any actual
proved local arithmetic replay, independent private input choices can be
summed after the public histogram. -/
theorem terminal_sum (x : Ports (fun q : Fin (F.fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal F deep emit bottom base q z).flat.valued values).tensor x :=
  Outer.sum_private_and_public (fun _ (p : F.State bits start _) => p.pack.layout)
    bottom (F.epoch deep) base (advance F deep emit) values T
    (advance_sum F deep emit values correct) T le_rfl x

end Diagonal.CellEntries.FactoryReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankRoundSites

/-! # The site programs installed by a complete selected crossing round

Each retained site's next cut list comes in the public pass's actual order.
All newly inserted origin, terminal and paid sites use their intrinsic physical
programs. The exact programs satisfy the cumulative physical load recurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.StaticRows Shortening.SeedIntervals Shortening.CombiningStep
  InheritedBank InheritedProfile CellSparse
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual persistent programs at all sites of the chosen physical output.
Retained interval lists may be supplied in the stable public sort order. -/
noncomputable def roundSites : (L e p bin perm positive first q).Site → Site
  | .inl v => (old v).retain (incoming (L e p bin perm positive first q) (.inl v)) (cuts v)
  | .inr ⟨a,.inl _⟩ => originSite e p bin perm positive first q a siteID edgeID portID
  | .inr ⟨a,.inr (.inl t)⟩ => terminalSite e p bin perm positive first q a siteID edgeID portID binName t
  | .inr ⟨a,.inr (.inr ⟨i,v⟩)⟩ => PaidSite.physical e p bin perm positive first q a i v edgeID portID position

private noncomputable abbrev installed := roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts

/-- Each stored program's current input area has the exact physical size of
its incident cable and external port words. -/
theorem roundSites_incoming (v : (L e p bin perm positive first q).Site) :
    (installed e p bin perm positive first q binName position siteID edgeID portID old cuts v).incoming =
      incoming (L e p bin perm positive first q) v := by
  rcases v with v | ⟨a,(_ | _ | ⟨i,v⟩)⟩ <;> rfl

set_option maxRecDepth 3000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full syntax and expanded work/visit count of every installed program
fit the cumulative fields on this physical layout. Only the length of the
stable cut list enters the size bound. -/
theorem roundSites_charged (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (v : (L e p bin perm positive first q).Site) :
    let s := installed e p bin perm positive first q binName position siteID edgeID portID old cuts v
    s.staticNodes ≤ nextPrior e p bin perm positive first q prior v ∧
      s.expandedLoad ≤ nextPayload e p bin perm positive first q payload v := by
  change SiteShape e p S at v
  rcases v with v | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · dsimp only [installed,roundSites,nextPrior,Sum.elim_inl,nextPayload]
    rw [(old v).staticNodes_retain,(old v).expandedLoad_retain,hlen v,hin v,incoming_eq_widths p.layout v]
    exact ⟨Nat.add_le_add (hold v).1 (Nat.mul_le_mul_right _ (by decide)),Nat.add_le_add_right (hold v).2 _⟩
  · obtain ⟨hs,hv⟩ := origin_charges e p bin perm positive first q a siteID edgeID portID
    exact ⟨hs.le.trans (Nat.le_add_right _ _),hv.le⟩
  · exact terminal_within e p bin perm positive first q a siteID edgeID portID binName t prior payload
  · have h := PaidSite.born_charges e position first i v (blocks p.layout bin perm m a) (q a).val
      (incoming (L e p bin perm positive first q) (.inr ⟨a,.inr (.inr ⟨i,v⟩)⟩))
      (PaidSite.starts e p bin perm positive first q a i v edgeID portID)
    exact ⟨h.1.le.trans (Nat.le_add_right _ _),h.2.le⟩

/-- Every ordering of the canonical emitted cut list has the required physical
length, without any gate assumption concerning the classical cable enumeration. -/
theorem cuts_length_of_perm {oldE : ℕ} (oldID : p.layout.Edge ↪ Fin oldE)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e p bin perm binName positive first q v oldID edgeID portID)) (v : p.layout.Site) :
    (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v) :=
  (sorted v).length_eq.trans (layerCuts_length portID e p bin perm binName positive first q v oldID edgeID)

/-- For an actual region, the retained and fresh sparse programs have the
fixed-factor resource bound of the selected crossing's physical records. -/
theorem roundSites_load_le (ex : Bool) (prior payload : p.layout.Site → ℕ)
    (hin : ∀ v, (old v).incoming = incoming p.layout v)
    (hold : ∀ v, (old v).staticNodes ≤ prior v ∧ (old v).expandedLoad ≤ payload v)
    (hlen : ∀ v, (cuts v).length = tieRows (L e p bin perm positive first q)
      (gathered e p bin perm positive first q (.inl v)) (.inl v))
    (test : (L e p bin perm positive first q).Site → Prop) :
    let N := L e p bin perm positive first q
    let site := installed e p bin perm positive first q binName position siteID edgeID portID old cuts
    localRecords N ex (fun v => (site v).staticNodes) (fun v => (site v).expandedLoad) test ≤
      loadMultiplier e * localRecords N ex (Sum.elim prior (fun _ => 0))
        (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)) test := by
  intro N site
  refine le_trans ?_ (output_load_le e p bin perm positive first q ex prior payload test)
  unfold localRecords
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  apply Finset.sum_le_sum
  intro v _
  have ⟨hs,hp⟩ := roundSites_charged e p bin perm positive first q binName position siteID edgeID portID
    old cuts prior payload hin hold hlen v
  by_cases ht : test v
  · simp only [ht,ite_true]
    cases ex
    · exact Nat.add_le_add_right hs _
    · exact Nat.add_le_add hs (Nat.add_le_add_left hp 1)
  · simp only [ht,ite_false,le_refl]

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewGroupedBudget

/-! # Per-cell sewing costs on the actual group of repeated bottom grids -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.GridHosts

open Cover Crossing Shortening Packing Packing.DeckGrid TeamContraction
open scoped Classical BigOperators

variable {R r t pins link inner n D : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (q depth : ℕ) (order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2)))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (groups copies : ℕ) (count : groups*copies = R+1)
    (L : Network D (Fin groups × Fin (tileCount q depth)) (fun _ => copies*inputBlockWidth r n q depth))
    (ret : Retains (groupedBottom G q depth order position groups copies) L)

/-- The repeated teams in one bottom bundle use the original grouped
port of that bundle and tile at the true compressed vertex. -/
theorem groupOwner_eq (a : FreeBlock R (tileCount q depth)) :
    (blockHosts G q depth order position groups copies count L ret).groupOwner a =
      L.attach ((teamBlocks groups copies count a.1).1,a.2) := by
  rw [ret.attach]
  change ret.site ⟨_,baseHost (S := Fin q → Deck (depth+2)) order a.2.val⟩ = ret.site ⟨_,order a.2⟩
  rw [baseHost_val]

variable (h : BlockHosts (R := R) (r := r) (w := G.program.length+t) (link := link)
    (FineView.layout L (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count))
    (Equiv.refl (PublicPort R r (G.program.length+t) link)) (inputBlockWidth r n q depth))
    (owner : ∀ a : FreeBlock R (tileCount q depth),
      h.groupOwner a = L.attach ((teamBlocks groups copies count a.1).1,a.2))

include owner in
private theorem sum_owners (k : ℕ) (test : L.Site → Prop) :
    testedWidth (fun _ : FreeBlock R (tileCount q depth) => k)
      (fun a => test (h.groupOwner a)) =
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => copies*k) (fun a => test (L.attach a)) := by
  let Y := Fin groups × Fin (tileCount q depth)
  let pair := (teamBlocks groups copies count).trans (Equiv.prodComm _ _)
  let eqv : FreeBlock R (tileCount q depth) ≃ Fin copies × Y :=
    (pair.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let f := fun a : Y => if test (L.attach a) then k else 0
  unfold testedWidth
  calc
    _ = ∑ z : Fin copies × Y, f z.2 := by
      apply Fintype.sum_equiv eqv
      intro a
      change (if test (h.groupOwner a) then k else 0) = f (eqv a).2
      rw [owner a]
      rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      change (∑ _ : Fin copies, ∑ a : Y, f a) = _
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      by_cases hp : test (L.attach a) <;> simp [f,hp]

include owner in
/-- On a chosen final cell, charge all exterior cable ends and all literal
and pin groups against the true grouped input ports retained in that cell.
No counted address represents a different original team. -/
theorem grouped_records_of_owner (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test := by
  let g := inputBlockWidth r n q depth
  let room := gridRoom G (V := tileCount q depth) Fintype.card_pos
  have hbound := h.grouped_cell hg small room expanded prior payload test
  refine hbound.trans ?_
  rw [sum_owners G q depth groups copies count L h owner]
  let factor := if expanded then 7 else 5*copies
  have hc : 0 < copies := by
    by_contra! hx
    have : copies = 0 := by omega
    simp [this] at count
  have hf : 1 ≤ factor := by
    cases expanded <;> simp [factor]
    omega
  have hbox : boxCableRecords L expanded prior payload test ≤ factor * boxCableRecords L expanded prior payload test :=
    Nat.le_mul_of_pos_left _ hf
  change boxCableRecords L expanded prior payload test + _ ≤ factor *
    (boxCableRecords L expanded prior payload test +
      testedWidth (fun _ : Fin groups × Fin (tileCount q depth) => recordCost expanded (copies*g))
        (fun a => test (L.attach a)))
  rw [Nat.mul_add factor (boxCableRecords L expanded prior payload test) _]
  apply Nat.add_le_add hbox
  unfold testedWidth
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (L.attach a)
  · simp only [ite_eq_left ha]
    cases expanded
    · simp [factor,recordCost]
      omega
    · change copies * (5+2*g) ≤ 7*(1+copies*g)
      have hn : copies ≤ copies*g := Nat.le_mul_of_pos_right _ hg
      nlinarith
  · simp [ha]

/-- Specialization to the block hosts retained from the original repeated bottom grids. -/
theorem grouped_records (hg : 0 < inputBlockWidth r n q depth) (small : inputBlockWidth r n q depth ≤ link)
    (expanded : Bool) (prior payload : L.Site → ℕ) (test : L.Site → Prop) :
    let h := blockHosts G q depth order position groups copies count L ret
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) expanded prior payload test ≤
      (if expanded then 7 else 5*copies) * localRecords L expanded prior payload test :=
  grouped_records_of_owner G q depth groups copies count L _ (groupOwner_eq G q depth order position groups copies count L ret)
    hg small expanded prior payload test

/-- Closing the physical exterior links adds at most the total per-team
incidence budget to the intercell width of the actual compressed pack. -/
theorem grouped_intercell_increment_of_hosts {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ := by
  let w := G.program.length+t
  let g := inputBlockWidth r n q depth
  have full : 2*(∑ c : Cables R r w link g, cableWidth c) = (R+1)*(r*R*link) :=
    twice_physical_width (R := R) (r := r) w (2*w+R*link) link g
  have cap := Nat.mul_le_mul_left (R+1) exterior
  have sumBound : (∑ c : Cables R r w link g, cableWidth c) ≤ (R+1)*X₀ := by omega
  exact (h.bundle.intercell_le cell).trans (Nat.add_le_add_left sumBound _)

/-- Width increment for the block hosts retained from the original repeated bottom grids. -/
theorem grouped_intercell_increment {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ intercellWidth L cell + (R+1)*X₀ :=
  grouped_intercell_increment_of_hosts G q depth groups copies count L _ cell X₀ exterior

/-- The final compact free words use the same original cables and actual
sewn interval edges as the cube input. Every added crossing between cells
is paid for by the physical exterior incidence budget. -/
theorem grouped_intercell {Cell : Type*} (cell : L.Site → Cell) (X₀ : ℕ)
    (inside : intercellWidth L cell ≤ (R+1)*X₀) (exterior : r*R*link ≤ X₀) :
    let h := blockHosts G q depth order position groups copies count L ret
    intercellWidth (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R (tileCount q depth))
      (fun _ => inputBlockWidth r n q depth)) cell ≤ 2*(R+1)*X₀ := by
  let h := blockHosts G q depth order position groups copies count L ret
  exact Bundle.physical_intercell_le (G.program.length+t) (2*(G.program.length+t)+R*link) link
    (inputBlockWidth r n q depth) h.bundle cell X₀ inside exterior

end Diagonal.ExternalSew.GridHosts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryLiveOwners

/-! # Fixed origin tags of the second sort's sparse chunk rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet

variable {E I Orig Q : Type} {s C : ℕ}

/-- Descriptor origin tags: all cell headers, one per original or paid site box,
then the four tail reservations per cell. These are pinned before the site
owners are evaluated. -/
def Template.chunkLabels (T : Template E I Orig s C) : List (Owner s C) :=
  (List.finRange C).map Sum.inr ++
    (List.finRange s).flatMap (fun i => List.replicate (T.boxes i).length (.inl i)) ++
    (List.finRange C).flatMap (fun c => List.replicate 4 (.inr c))

private theorem referenceOwners (D : SiteWords.Directory I Orig C) (pin : Orig → Q) :
    (D.referenceRows pin).map Prod.fst = List.finRange C ++
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) ++
      (List.finRange C).flatMap (fun c => List.replicate 4 c) := by
  have hs (i : Fin D.sites.length) : ((D.siteReferences pin i).map (Prod.mk (D.owner D.sites[i.val]))).map Prod.fst =
      List.replicate (D.boxes D.sites[i.val]).length (D.owner D.sites[i.val]) := by
    simp [SiteWords.Directory.siteReferences,Function.comp_def]
  have sites : (List.ofFn (fun i : Fin D.sites.length => List.replicate (D.boxes D.sites[i.val]).length
      (D.owner D.sites[i.val]))).flatten =
      D.sites.flatMap (fun i => List.replicate (D.boxes i).length (D.owner i)) := by
    rw [List.flatMap_def]
    exact congrArg List.flatten (List.ofFn_getElem_eq_map D.sites fun i => List.replicate (D.boxes i).length (D.owner i))
  simp only [SiteWords.Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    hs,sites]
  simp only [List.ofFn_eq_map,←List.flatMap_def]
  change (List.finRange C).map id ++ _ ++ _ = _
  rw [List.map_id]
  rfl

/-- The actual evaluated labels are exactly the cell-owner column of the concrete
canonical reference table, including the three initially blank descriptors. -/
theorem Template.chunkLabels_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (pin : Orig → Q) :
    T.chunkLabels.map (Sum.elim owner id) =
      ((T.directory owner args fields).referenceRows pin).map Prod.fst := by
  rw [referenceOwners]
  simp [Template.chunkLabels,Template.directory,List.map_flatMap,List.map_map,Function.comp_def]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySpanShape

/-! # Static geometry ordinal formulas

The actual absolute indices used as the public descriptor operands depend only on
the lengths of the local public encodings in their original order. A change of cell
labels or of scalar payloads at fixed lengths leaves these indices fixed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
open CellSparse.Packet.Source (Box boxPart)

variable {C : ℕ} {S Orig : Type}

/-- Length of a source block in raw order ignores all current cell labels. -/
theorem siteRows_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) :
    (siteRows owner emit sites).length = (sites.map fun s => (emit s).length).sum := by
  simp [siteRows,List.length_flatMap,tag]

private theorem constant_length (owner : S → Fin C) (emit : S → List ℕ) (sites : List S) (n : ℕ)
    (shape : ∀ s, (emit s).length = n) : (siteRows owner emit sites).length = sites.length*n := by
  rw [siteRows_length]
  simp only [shape]
  rw [show (fun _ : S => n) = Function.const S n from rfl,List.map_const,List.sum_replicate_nat]

private theorem pos_cast {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (ab : a=b)
    (x : Position raw c a) (t : Position raw c a = Position raw c b) :
    (t.mp x).ordinal = x.ordinal := by subst b; rfl

private theorem pos_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b : ℕ} (h : a=b)
    (x : Position raw c a) : (h ▸ x : Position raw c b).ordinal = x.ordinal := by subst b; rfl

private theorem span_rec {raw : List (Fin C × ℕ)} {c : Fin C} {a b n : ℕ} (h : a=b)
    (x : Span raw c a n) :
    (h ▸ x : Span raw c b n).first.ordinal = x.first.ordinal ∧
    (h ▸ x : Span raw c b n).last.ordinal = x.last.ordinal := by subst b; exact ⟨rfl,rfl⟩

private theorem position_val {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (i : Fin xs.length) :
    (position c pre xs post split i).ordinal.val = pre.length+i.val := by subst raw; rfl

private theorem span_first {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).first.ordinal.val = pre.length := by
  exact position_val c pre xs post split ⟨0,ne⟩

private theorem span_last {raw : List (Fin C × ℕ)} (c : Fin C) (pre : List (Fin C × ℕ))
    (xs : List ℕ) (post : List (Fin C × ℕ)) (split : raw = pre++tag c xs++post) (ne : 0<xs.length) :
    (span c pre xs post split ne).last.ordinal.val = pre.length+(xs.length-1) := by
  unfold span
  simp only
  rw [pos_cast (by dsimp only; omega)]
  exact position_val c pre xs post split ⟨xs.length-1,by omega⟩

/-- Each cell header occupies exactly two raw words at its hardwired cell offset. -/
theorem Directory.header_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.headerSpan c).first.ordinal.val = c.val*2 ∧ (D.headerSpan c).last.ordinal.val = c.val*2+1 := by
  unfold Directory.headerSpan
  simp only
  rw [(span_rec _ _).1,(span_rec _ _).2,span_first,span_last]
  rw [constant_length _ _ _ 2 (fun _ => rfl)]
  simp

/-- Sum of public word lengths of all preceding sites and the preceding boxes at
this site. It counts the global source columns after the two-word cell headers. -/
def Directory.boxOffset (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) :=
  C*2 + ((D.sites.take i.val).map fun s => (boxWords (D.boxes s)).length).sum +
    (boxWords ((D.boxes D.sites[i.val]).take j.val)).length

private theorem headers_length (D : Directory S Orig C) : D.headers.length = C*2 := by
  unfold Directory.headers cellRows
  rw [constant_length _ _ _ 2 (fun _ => rfl),List.length_finRange]

private theorem counts_length (D : Directory S Orig C) : D.counts.length = C := by
  unfold Directory.counts cellRows
  rw [constant_length _ _ _ 1 (fun _ => rfl),List.length_finRange,Nat.mul_one]

/-- A known box always occupies its static public range regardless of its cell. -/
theorem Directory.box_ordinals (D : Directory S Orig C) (i : Fin D.sites.length)
    (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (known : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    (D.boxSpan i j fs known).first.ordinal.val = D.boxOffset i j ∧
    (D.boxSpan i j fs known).last.ordinal.val = D.boxOffset i j + ((fieldList factor fs).length-1) := by
  unfold Directory.boxSpan
  simp only [span_first,span_last,List.length_append,siteRows_length,headers_length,tag,List.length_map,
    Directory.boxOffset,true_and]

/-- Index of the record-list count in the global unsorted public word stream. -/
def Directory.countOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + c.val

/-- First raw word of the report for the specified cell. -/
def Directory.reportOffset (D : Directory S Orig C) (c : Fin C) :=
  C*2 + (D.sites.map fun s => (boxWords (D.boxes s)).length).sum + C +
    (D.sites.map fun s => ((D.rows s).flatMap record).length).sum +
    (((List.finRange C).take c.val).map fun a => (fieldList vector (D.reports a)).length).sum

/-- The final reference joins raw ordinals in the static count and report sections. -/
theorem Directory.tail_ordinals (D : Directory S Orig C) (c : Fin C) :
    (D.tailSpan c).first.ordinal.val = D.countOffset c ∧
    (D.tailSpan c).last.ordinal.val = D.reportOffset c + ((fieldList vector (D.reports c)).length-1) := by
  unfold Directory.tailSpan
  simp only
  rw [pos_rec,pos_rec,span_first,span_last]
  simp only [List.length_append]
  rw [constant_length id (fun a => [(D.cellRecords a).length]) _ 1 (fun _ => rfl)]
  simp [Directory.countOffset,Directory.reportOffset,headers_length,counts_length,Directory.boxRows,
    Directory.recordRows,siteRows_length]

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedReportWriterDecoded

/-! # Report rows emitted from the physically decoded site sidecar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.Writer

open RoutingISA VPVNP.BurstRAM VPVNP.TapeWord TallySidecar DiagonalTallyBits

private theorem relative_field (ps : List Position) (i : ℕ) :
    (ps.flatMap Position.fields)[3*i+2]? = (ps[i]?).map Position.stagedReportRel := by
  induction ps generalizing i with
  | nil => simp
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simpa [Position.fields,Nat.mul_succ,Nat.add_assoc] using ih i

private theorem decoded_field {w : ℕ} (m : Memory w) (d H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (j : ℕ) (hj : j < (fields ps).length) :
    (outputMemory m d (words H ps) (d+j)).val = (fields ps)[j] := by
  have hi : j < (words H ps).length := by simpa [words] using hj
  have hs : (words H ps)[j].length ≤ w := by simpa [words] using hw
  rw [outputMemory_word_val _ _ _ j hi hs]
  have he := congrArg (fun (xs : List ℕ) => xs[j]?) (words_values H ps valid)
  simpa only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj,
    Option.map_some,Option.some.injEq] using he

/-- The memory image returned by the native sidecar decoder supplies the header and
the third word of every position, including when the list is empty. -/
theorem Frame.input_decoded {w : ℕ} (f : Frame) (m : Memory w) (H : ℕ) (ps : List Position)
    (hw : H ≤ w) (valid : TallySidecar.Fits H ps) (rel : ℕ → ℕ)
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    f.input ps.length rel (readings (outputMemory m f.side (words H ps))) := by
  constructor
  · have he := decoded_field m f.side H ps hw valid 0 (by simp [fields])
    simpa [readings,fields] using he
  · intro i hi
    have hj : 3*(i+1) < (fields ps).length := by rw [fields_length]; omega
    rw [readings,decoded_field m f.side H ps hw valid _ hj,rows i hi]
    have he := relative_field ps i
    have hfield : (fields ps)[3*(i+1)]? = some ps[i].stagedReportRel := by
      rw [show 3*(i+1) = (3*i+2)+1 by omega]
      simpa [fields,List.getElem?_eq_getElem hi] using he
    simpa [List.getElem?_eq_getElem hj] using hfield

/-- Decode the actual count and position triples, then append the corresponding
sparse equality and zero records. Only the two explicitly allocated output regions
change. Each step is a native probe, arithmetic instruction or loop guard. -/
theorem decode_write_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (f : Frame) (p H : ℕ) (ps : List Position) (rel : ℕ → ℕ)
    (loaded : f.loaded (.ofWords s m)) (fit : f.Fits w ps.length rel)
    (hp : (s 16).val = p) (hh : (s 17).val = H) (hw : H ≤ w)
    (rawRoom : p+(1+3*ps.length)*H < 2^w) (sideRoom : f.side+(1+3*ps.length) < 2^w)
    (separate : p+(1+3*ps.length)*H ≤ f.side ∨ f.side+(1+3*ps.length) ≤ p)
    (valid : TallySidecar.Fits H ps) (raw : WordsAt m p (words H ps))
    (rows : ∀ i (hi : i < ps.length), rel i = ps[i].stagedReportRel) :
    BoundedRun pub mac (.seq decode program) s m
      (TallySidecar.headerSetup.slots + ticks 1 H + rowsSetup.slots + ticks (3*ps.length) H + (28*ps.length+23))
      (f.Result ps.length rel (readings (outputMemory m f.side (words H ps)))) := by
  have room := fit.dst_end
  obtain ⟨a,t,ra,ca,keep,_⟩ := decode_runs pub mac s m p f.side H ps hp hh loaded.1.2.1 hw
    (by omega) rawRoom sideRoom separate valid raw
  have ht : f.loaded (.ofWords t (outputMemory m f.side (words H ps))) := by
    simpa only [Frame.loaded,Frame.static,NatState.ofWords,readings,keep 19 (by decide),keep 20 (by decide),
      keep 21 (by decide),keep 25 (by decide),keep 26 (by decide),keep 27 (by decide),keep 24 (by decide),
      keep 28 (by decide),keep 29 (by decide)] using loaded
  obtain ⟨b,u,mu,rb,cb,h⟩ := program_runs pub mac t (outputMemory m f.side (words H ps)) f ps.length
    rel ht fit (f.input_decoded m H ps hw valid rel rows)
  exact ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ca cb),h⟩

end Packing.BottomReports.Writer

end BorderVNP
end Computability
end OAI

end
