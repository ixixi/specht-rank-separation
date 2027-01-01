module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0226
public import OAI.Computability.BorderVNP.PlaneProof.S0256
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0205
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0163

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewEpoch

/-! # Actual site-to-site execution retains every external attachment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog CellEntries
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Identify two recorded presentations of the same physical layout. -/
def Retains.ofEq {N M : Network D P bits} (h : N = M) : Retains N M :=
  h ▸ Retains.id N

variable {m rounds k : ℕ} [NeZero D] {E : Type} [Field E] [Fintype P] {e : PaidIdentity E D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits E} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)

/-- At installation each original host remains as the old endpoint of
the actual geodesic subdivision used by this site execution. -/
noncomputable def installedHosts (i : Fin (k^rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes h)).trans stored)

/-- Every output of the actual site epoch retains the original input
attachment at the row-major leaf number of the site machine. -/
noncomputable def epochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (installedHosts run)).trans
    (terminalHosts machine.F (SiteReplay.storage machine) run.flat (run.enum j))

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSiteEpochs

/-!
# Repeated physical shortening at decreasing cover depths

Each outer node applies the same physical site-epoch construction to the
networks selected at its children. Its local choice is a valid histogram
of that particular run. The bottom pack may use the repeated-width public
grid and its exact private table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Finset
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- The tile count is independent of which finite enumeration of the product
deck was used by the physical epoch. -/
theorem card_eq_sites (I : Type*) [Fintype I] (d : ℕ) (f : Fintype (I → Deck (d+1))) :
    @Fintype.card _ f = CoverScale.sites I d := by
  unfold CoverScale.sites
  simp only [← Nat.card_eq_fintype_card]

/-- Fixed data of a physical shortening epoch, including the chosen joint
histogram expansion for every actual input on every sufficiently deep cover. -/
structure Factory (D : ℕ) (K : Type*) [Field K] where
  /-- Maximum length of an integral site move. -/
  L : ℝ
  /-- The site length bound is positive. -/
  hL : 0 < L
  /-- Single-coordinate public routing letters are allowed site moves. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 →
    (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) → s ∈ allowedMoves (Cube D) L
  /-- Inner stages in one epoch. -/
  stages : ℕ
  /-- The epoch contains a positive number of stages. -/
  stages_pos : 0 < stages
  /-- Number of packs entering each inner combining step. -/
  k : ℕ
  /-- Each inner step combines at least two packs. -/
  k_two : 2 ≤ k
  /-- Congruence levels consumed by an entire epoch. -/
  drop : ℕ
  /-- Lower threshold for the output depth less one. -/
  floor : ℕ
  /-- Coefficient of site incidence in the potential. -/
  weight : ℝ
  /-- The coefficient of incidence is positive. -/
  weight_pos : 0 < weight
  /-- Additive loss per tile in (6.1). -/
  E : ℝ
  /-- The additive coefficient is positive. -/
  E_pos : 0 < E
  /-- The concrete physical summands on the flattened ports of this input. -/
  choose : ∀ d ≥ floor, ∀ {P : Type} [Fintype P] {bits : P → ℕ}
    (input : Fin (k^stages) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (d+1+drop) L),
    SiteExpansion (outputDepth := d+1) (show 0 < k by omega) input route weight E

namespace Factory

/-- Use the specified machines, fixed independently of their child tuples,
and the actual executions of those machines. Every output and its enumeration
are definitionally the projection of this same execution. -/
noncomputable def ofSchedule [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
    (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
    (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
      (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
      (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget),
      S.Execution (machine d hd P bits) input route) : Factory D K where
  L := S.budget
  hL := S.positiveBudget
  generators := S.generators
  stages := S.rounds
  stages_pos := S.positiveRounds
  k := S.fanIn
  k_two := S.atLeastTwo
  drop := S.drop
  floor := S.floor
  weight := S.weight
  weight_pos := S.positiveWeight
  E := S.error
  E_pos := S.positiveError
  choose d hd _ _ _ input route := (run d hd _ _ input route).expansion

variable (F : Factory D K)

/-- Outer fan-in, fixed before the first pack. -/
abbrev fan := F.k ^ F.stages

/-- Physical depth after exactly this many completed epochs. -/
def depth (start t : ℕ) := start - F.drop*t

/-- An actual valued network and its integral site routes at this depth. -/
structure State {P : Type} (bits : P → ℕ) (start t : ℕ) where
  /-- A pack on all its original copy-indexed free slots. -/
  pack : Pack D (Port F.fan P t) (width bits F.fan t) K
  /-- Physical origin of every vertex and allowed move of every charged cable. -/
  route : SiteRoutes pack (Cube D) (F.depth start t) F.L

variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : F.floor + 1 + F.drop*T ≤ start)

include deep in
/-- Consecutive routed levels agree with the exact level loss in the epoch. -/
theorem levels {t : ℕ} (ht : t < T) :
    let low := F.depth start (t+1) - 1
    F.floor ≤ low ∧ low + 1 = F.depth start (t+1) ∧
      low + 1 + F.drop = F.depth start t := by
  have ht' := Nat.mul_le_mul_left F.drop (Nat.succ_le_of_lt ht)
  dsimp [depth]
  rw [Nat.mul_succ] at ht' ⊢
  omega

/-- The expansion of this tuple, on the level required by the one-epoch theorem. -/
noncomputable def output {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t) :=
  F.choose (F.depth start (t+1)-1) (F.levels deep ht).1 (fun i => (c i).pack)
    (fun i => reindexRoutes (F.levels deep ht).2.2.symm (c i).route)

/-- One node of the outer tree on its real histograms. Beyond the last level
there are no further choices. -/
noncomputable def epoch (t : ℕ) (c : Fin F.fan → F.State bits start t) :
    ProfileSum (F.State bits start (t+1)) :=
  if ht : t < T then
    let H := F.output deep ht c
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  else ⟨Empty,inferInstance,Empty.elim⟩

/-- The complete dependent history retains all physical routes of the final branch. -/
noncomputable def histories (bottom : F.State bits start 0) (t : ℕ) :=
  packHistory bottom (F.epoch deep) t

private theorem epoch_tensor {t : ℕ} (ht : t < T) (c : Fin F.fan → F.State bits start t)
    (x : Ports (width bits F.fan (t+1))) :
    (parallelPacks fun i => (c i).pack).tensor x = ∑ j, ((F.epoch deep t c).term j).pack.tensor x := by
  let H := F.output deep ht c
  let Z : ProfileSum (F.State bits start (t+1)) :=
    ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
  have he : F.epoch deep t c = Z := dite_eq_left ht
  exact (H.tensor x).trans (congrArg (fun (s : ProfileSum (F.State bits start (t+1))) =>
    ∑ j : s.Index, (s.term j).pack.tensor x) he.symm)

/-- Independent copies of the bottom tensor on the nested free slots. The
bottom slots may each encode a whole interval shared across its copies. -/
def copies (original : Pack D P bits K) : (t : ℕ) → Pack D (Port F.fan P t) (width bits F.fan t) K
  | 0 => original
  | t+1 => parallelPacks (fun _ : Fin F.fan => copies original t)

/-- Summing the physically selected outputs gives the original product tensor
on every exterior bit assignment. The bottom tensor may be represented by a
single grid of repeated-width channels. -/
theorem histories_tensor (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) (x : Ports (width bits F.fan t)) :
    (F.copies original t).tensor x =
      ∑ j, ((F.histories deep bottom t).term j).pack.tensor x := by
  classical
  induction t with
  | zero =>
    change original.tensor x = ∑ _ : PUnit, bottom.pack.tensor x
    rw [Fintype.sum_unique, base]
  | succ t ih =>
    let H := F.histories deep bottom t
    let source := F.copies original t
    change (parallelPacks fun _ : Fin F.fan => source).tensor x = _
    rw [show (parallelPacks fun _ : Fin F.fan => source).tensor x =
      ∏ i : Fin F.fan, source.tensor (fun p => x (i,p)) from
      Network.parallel_value (fun _ : Fin F.fan => source.layout) (fun _ => source.table) x]
    trans ∏ i : Fin F.fan, ∑ j : H.Index, (H.term j).pack.tensor (fun p => x (i,p))
    · exact prod_congr rfl fun i _ => ih (by omega) (fun p => x (i,p))
    rw [Fintype.prod_sum]
    change _ = ∑ j : Σ c : Fin F.fan → H.Index, (F.epoch deep t fun i => H.term (c i)).Index, _
    rw [Fintype.sum_sigma]
    apply sum_congr rfl
    intro c _
    exact (Network.parallel_value (fun i => (H.term (c i)).pack.layout)
      (fun i => (H.term (c i)).pack.table) x).symm.trans
        (F.epoch_tensor deep (Nat.lt_of_succ_le ht) (fun i => H.term (c i)) x)

/-- The same sum holds after reconnecting the physical links, external pins
or any other exterior tensor. -/
theorem histories_sewn (original : Pack D P bits K) (bottom : F.State bits start 0)
    (base : bottom.pack.tensor = original.tensor)
    (t : ℕ) (ht : t ≤ T) {Q : Type*} {free : Q → ℕ}
    (outside : Network D (Q ⊕ Port F.fan P t) (Sum.elim free (width bits F.fan t)))
    (outer : outside.Tables K) (x : Ports free) :
    let source := F.copies original t
    let H := F.histories deep bottom t
    (outside.sew source.layout).value (outside.sewTables source.layout outer source.table) x =
      ∑ j, (outside.sew (H.term j).pack.layout).value
        (outside.sewTables (H.term j).pack.layout outer (H.term j).pack.table) x :=
  Network.value_sew_sum outside outer _ _ _ _ (F.histories_tensor deep original bottom base t ht) x

end Factory

/-- The paid crossing identity supplies one schedule and genuine physical
executions for every level, slot list and field-valued input tuple. -/
theorem nonempty_factory [NeZero D] {m : ℕ} (e : PaidIdentity K D m) (hm : 0 < m) :
    Nonempty (Factory D K) := by
  obtain ⟨S,h⟩ := exists_site_executions e hm
  let M (d : ℕ) (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ) :=
    (h d hd P bits).1.some
  exact ⟨Factory.ofSchedule S M (fun d hd P _ bits input route =>
    ((h d hd P bits).2 (M d hd P bits) input route).some)⟩

end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundReplay

/-!
# Replaying the per-tile bound with arbitrary actual input records

Attach each original record field separately at its particular flat leaf.
The measured program operates on precisely these fields and installs each
histogram's sewn records. Its stage factors are those of the originally
selected steps, multiplied by the fixed fan-in.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
  {states : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
  {view : ∀ j, states j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
  {e : PaidIdentity K D m} (F : Program (B := B) e view)

/-- Install the indicated input priors and payloads individually at all original flat leaves. -/
def trackedLeaves {L δ : ℝ} {hδ : 0 < δ} (flat : Fin (k^b) → states 0)
    (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ) (input : ∀ i, RecordData (sites i).pack.layout) :
    Fin (k^b) → Tracked view 0 := fun i => ⟨flat i,(sites i).installedData (input i)⟩

set_option maxHeartbeats 2000000 in
/-- Both per-tile record assertions on the same physical histograms, with the per-stage
hypothesis exactly the record certificate supplied by the chosen program. -/
theorem replayed_record_bounds (direct : F.Direct) (hk : 0 < k) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.step i c).RecordFactor e (C i)) {d : ℕ} {L δ A Cout : ℝ} {H : ℕ} {hδ : 0 < δ}
    (flat : Fin (k^b) → states 0) (sites : ∀ i, InitialSites (view 0 (flat i)) L hδ)
    (input : ∀ i, RecordData (sites i).pack.layout) (ex : Bool) (M : ℕ)
    (hM : ∀ i t, localRecords (sites i).pack.layout ex (input i).prior (input i).payload
      (fun v => reduceMove (depth 0) ((sites i).routes.origin v) = t) ≤ M) :
    let G := F.withRecords direct
    let leaf := trackedLeaves flat sites input
    let factor := epochRecordFactor I L δ (fun j => C j*k) H
    ∀ (out : ∀ i : G.Hist leaf, SiteOutput (G.terminal leaf i) d L A Cout H),
      (∀ j ≤ b, ∀ z : (G.system.layer j).Name, G.system.fromInputs (fun x => x ∈ Set.range leaf) j z →
        RecordsWithin (G.executed j z) (F.historyRecords direct j z) ex (factor*(1+M))) ∧
      ∀ i : G.Hist leaf,
        let z := (G.system.histories b le_rfl (leavesEquiv k (Tracked view 0) b leaf)).term i
        let r := F.historyRecords direct b z
        ∀ t, 1+localRecords (flattenPack b (G.terminal leaf i).pack).layout ex r.prior r.payload
          (fun v => reduceMove d ((out i).routes.flatten.origin v) = t) ≤ factor*(1+M) := by
  intro G leaf factor out
  apply epoch_record_bounds G leaf sites input (F.historyRecords direct) _ ex M hM (fun j => C j*k) _ out
  · intro i
    rfl
  · exact F.historyRecords_step direct hk C cert ex

end Shortening.Adaptive.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundDenseReplay

/-!
# Replaying actual retained records through a publicly normalized program

Each chosen dense histogram produces its own sewn fields on the actual
first, sorted input. Its saved result has a second specified public row
injection. The latter preserves every per-tile record count. Recursion
down the attained profile index uses its very child selectors, so separate
occurrences of a leaf may carry distinct input fields.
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

/-- The actual public destination row numbers and dense stored result at every histogram. -/
structure SaveNames where
  /-- Length of the actual public destination cable directory. -/
  capacity : ∀ (i : Fin b) (c : Fin k → A i.val), (F.stage i c).Index e → ℕ
  /-- Distinct actual physical cables have distinct directory rows. -/
  number : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    ((F.stage i c).result e q).pack.layout.Edge ↪ Fin (capacity i c q)
  /-- The saved physical state is precisely the sewn output reordered by these rows. -/
  stored : ∀ (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e),
    view (i.val+1) (F.advance i c q) = ((F.stage i c).result e q).dense (number i c q)

/-- Transfer the sewn fields through the second public ordering at save time. -/
noncomputable def saveData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  transferData (S.stored i c q).symm
    ⟨(F.stage i c).resultPrior e q (fun j => (r j).prior),
      (F.stage i c).resultPayload e q (fun j => (r j).payload)⟩

set_option maxHeartbeats 2000000 in
/-- One selected dense step, including the actual second row sort on its saved result,
inherits the per-tile cap with its prepared record factor times the fan-in. -/
theorem savedRecordFactor (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (r : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (r j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveData S i c q r) ex (C*k*T) := by
  let result := (F.stage i c).result e q
  let prior := (F.stage i c).resultPrior e q (fun j => (r j).prior)
  let payload := (F.stage i c).resultPayload e q (fun j => (r j).payload)
  have cap := cert q ex (fun j => (r j).prior) (fun j => (r j).payload) (T-1) (fun j t => by
    have ht := old j t
    have he : localRecords (view i.val (c j)).pack.layout ex (r j).prior (r j).payload
        (fun v => productAddress (depth i.val) ((view i.val (c j)).site v) = t) ≤ T-1 := by omega
    convert! he using 1)
  rw [show 1+(T-1) = T by omega] at cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  let test (v : result.pack.layout.Site) := productAddress (depth (i.val+1)) (result.site v) = t
  let f := portFintype (P := P) (k := k) (b := i.val+1)
  let counts (inst : Fintype (Fin k × Port k P i.val)) := 1+@localRecords D _ inst _ result.pack.layout ex prior payload test
  have same := congrArg counts (Subsingleton.elim f (instFintypeProd (Fin k) (Port k P i.val)))
  have raw : counts f ≤ C*k*T := same.le.trans (cap t)
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) f ex prior payload test
  exact (congrArg (1+·) sorted).le.trans raw

/-- The actual ordinal in a normalized public profile tree above a flat input subarray. -/
abbrev FlatHist (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) :=
  (F.system.histories n hn (leavesEquiv k _ n flat)).Index

/-- Stored physical pack on the original history ordinal. -/
noncomputable def flatPack (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (q : F.FlatHist n hn flat) :=
  view n ((F.system.layer n).state ((F.system.histories n hn (leavesEquiv k _ n flat)).term q))

set_option maxHeartbeats 2000000 in
/-- Evaluate the sewn public and expanded record maps on the exact selected dense histogram,
then store them using that histogram's actual second row numbering. -/
noncomputable def replayRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveData S i c q.2 r

set_option maxHeartbeats 2000000 in
/-- The actual record fields on every normalized histogram, including its saved second
sort, satisfy the finite tree bound in either counting mode. -/
theorem replayRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayRecords S n hn flat fields q) ex
      ((1+∑ i, C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero,one_mul,replayRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n,by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let r (j : Fin k) := F.replayRecords S n (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let A := 1+∑ i, C i*k
    have hchild (j : Fin k) : RecordsWithin (view n (c j)) (r j) ex (A^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have next := F.savedRecordFactor S i c q.2 r ex (Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT)
      (cert i c) hchild
    have hci : C i*k ≤ A := (single_le_sum (f := fun j => C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
      (Nat.le_add_left _ _)
    intro t
    apply (next t).trans
    exact (Nat.mul_le_mul_right (A^n*T) hci).trans_eq (by dsimp only [A]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedPaidModel

/-! # Paid-site birth on the sewn combining-step layout

The private fragment uses actual cable ordinals in the site's intrinsic input bank.
Its unique accepting staging word produces the genuine paid entry at each copy,
including zero-valued entries. Consequently the site can be saved, rebinned and
sewn again using the persistent local-table invariant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Crossing.CellBox Shortening Shortening.CombiningStep PaidBox
open scoped Classical

namespace PaidSite

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0196 (cable_width orderedLane readLane)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0248 (bits_right)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires extendPorts)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0205 (observed_ids)

variable {D m ne np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (s : A) (a : Fin e.count) (v : (e.net a).Site)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)

local notation3 "G₀" => (output e p bin perm positive first q).layout
local notation3 "here₀" => PaidPhysical.site e p bin perm positive first q s a v
local notation3 "ws" => PaidBox.widths (e.net a) v
local notation3 "cp₀" => Subtype.val (q s) a
local notation3 "inc₀" => incoming G₀ here₀

/-- Intrinsic incoming base of each physical term cable or feeder, in stable public edge order. -/
noncomputable def starts (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  wireStart G₀ edgeID portID here₀
    (PaidPhysical.cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

local notation3 "start₀" => starts e p bin perm positive first q s a v edgeID portID
local notation3 "source₀" => source ws cp₀ start₀

/-- The true copied bundle occupies its full intrinsic interval, even when the width is zero. -/
theorem physical_room : Room ws cp₀ inc₀ start₀ := by
  intro r
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  have h := wireEnd_le G₀ edgeID portID here₀ (PaidPhysical.cable e p bin perm positive first q s a v b)
  rw [cable_width] at h
  exact h

variable (position : e.Entry → ℕ)

/-- The persistent intrinsic birth program of an actual newly inserted paid site. -/
noncomputable def physical : Site := born ws cp₀ inc₀ start₀ (tableFactor e position a v)

local notation3 "state₀" => physical e p bin perm positive first q s a v edgeID portID position

/-- The birth program reads only its declared work and physical incident words. -/
theorem physical_local : (state₀).Local :=
  local_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)

variable (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

local notation3 "input₀" => inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => x u.val)
local notation3 "bank₀" => Inherited.bits (fun _ : Fin (work ws cp₀) => false) input₀
local notation3 "profile₀" => PaidPhysical.profileWires e p bin perm positive first q s y

/-- Each intrinsic cable lane is the bit selected by the original bank's exact copy order. -/
theorem physical_data (i : Fin cp₀) (k : Fin (arity e a v)) :
    PaidBinding.data ws cp₀ source₀ bank₀ i k = PaidBox.data e a v (q s).val profile₀ i k := by
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := ws)).surjective k
  let b := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let z := PaidPhysical.cable e p bin perm positive first q s a v b
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v b).symm (finProdFinEquiv (i,k))
  let t := sourceOrder G₀ edgeID portID here₀ (.inl ⟨z,lane⟩)
  have pos : lane.val = i.val*ws r+k.val := by simp [lane,b,PaidBox.widths,Nat.mul_comm,Nat.add_comm]
  have hpos : t.val = start₀ r + (i.val*ws r+k.val) :=
    (wireOrdinal G₀ edgeID portID here₀ z lane).trans (congrArg (start₀ r + ·) pos)
  have h := (bits_right (fun _ : Fin (work ws cp₀) => false) input₀ t).trans
    (inputWords_wire G₀ edgeID portID here₀ _ _ z lane)
  change PaidBinding.data ws cp₀ source₀ bank₀ i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := ws)).symm_apply_apply ⟨r,k⟩,PaidBox.data,orderedLane]
  exact (by simpa only [hpos,source,Nat.add_assoc] using h :
    bank₀ (source₀ r + i.val*ws r+k.val) = y z.val lane).trans
    (readLane e p bin perm positive first q s a v y i b k)

/-- Intrinsic and physical observations address the same paid entry, before specialization. -/
theorem physical_entry (i : Fin cp₀) :
    PaidBinding.entryAt cp₀ e a v source₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let localBits := fun l => PaidBinding.data ws cp₀ source₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode localBits = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v edgeID portID y x i (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

/-- The exact list of original paid-entry identifiers appears for precisely one
complete work vector. All other choices fail, regardless of the specialized scalars. -/
theorem physical_observe (g : Fin (work ws cp₀) → Bool) :
    (state₀).observe (Inherited.bits g input₀) =
      if g = canonicalWork cp₀ inc₀ e a v start₀ input₀ then
        some (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) else none := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).observe (Inherited.bits g input₀) = _
  rw [observe_work cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

/-- Equality to any requested sequence identifies both the unique work and every
pre-specialization event. This form is convenient for composing observation fibers. -/
theorem physical_work_iff (g : Fin (work ws cp₀) → Bool) (obs : List (Bool × Option ℕ)) :
    (state₀).observe (Inherited.bits g input₀) = some obs ↔
      g = canonicalWork cp₀ inc₀ e a v start₀ input₀ ∧
        obs = List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i))) := by
  rw [physical_observe]
  by_cases h : g = canonicalWork cp₀ inc₀ e a v start₀ input₀
  · simp only [h,ite_true,Option.some.injEq,true_and,eq_comm]
  · simp [h]

/-- Summing the birth site's work gives exactly the physical list of selected paid-entry IDs,
for every additive interpretation of the sparse observation rows. -/
theorem physical_value {R : Type*} [AddCommMonoid R] (weight : List (Bool × Option ℕ) → R) :
    (state₀).value weight input₀ =
      weight (List.ofFn fun i => (false,some (position (selectedEntry e a v (q s).val profile₀ i)))) := by
  change (born ws cp₀ inc₀ start₀ (tableFactor e position a v)).value weight input₀ = _
  rw [value_born cp₀ inc₀ e position a v start₀ (physical_room e p bin perm positive first q s a v edgeID portID)]
  simp_rw [physical_entry e p bin perm positive first q s a v edgeID portID y x]

variable (values : ℕ → K) (hvals : ∀ i, values (position i) = e.entry i)

include hvals in
/-- The actual field-valued table at the inserted term site equals the full sparse-site contraction. -/
theorem physical_read : (state₀).value (fieldWeight values) input₀ =
    (G₀).read (output e p bin perm positive first q).table y x here₀ := by
  rw [physical_value,PaidPhysical.site_read]
  unfold fieldWeight
  rw [PaidPhysical.observed_sign,observed_ids,List.map_ofFn,List.prod_ofFn]
  simpa only [Bool.false_eq_true,ite_false,one_mul,Function.comp_apply] using
    Finset.prod_congr rfl fun i _ => hvals (selectedEntry e a v (q s).val profile₀ i)

include hvals in
/-- Universal persistent-table invariant at birth, suitable for the next dense save and combining round. -/
theorem models_birth : (state₀).Models G₀ edgeID portID here₀ rfl (fieldWeight values)
    (output e p bin perm positive first q).table := by
  intro z x
  let y := extendWires G₀ here₀ z
  let ports := extendPorts G₀ here₀ x
  have hz : (fun u : Incident G₀ here₀ => y u.val) = z := by
    funext u k
    simp only [y,extendWires,dite_eq_left u.property]
  have hx : (fun u : Attached G₀ here₀ => ports u.val) = x := by
    funext u k
    simp only [ports,extendPorts,dite_eq_left u.property]
  have h := physical_read e p bin perm positive first q s a v edgeID portID position y ports values hvals
  change (state₀).value (fieldWeight values)
    (inputWords G₀ edgeID portID here₀ (fun u => y u.val) (fun u => ports u.val)) =
    (output e p bin perm positive first q).table here₀ (fun u => y u.val) (fun u => ports u.val) at h
  rw [hz,hx] at h
  exact h

/-- With any injective address numbering the canonical scalar lookup realizes the
paid table directly. Addresses outside the paid table may be supplied by other gadget families. -/
theorem models_numbered (number : e.Entry ↪ ℕ) (other : ℕ → K) :
    (physical e p bin perm positive first q s a v edgeID portID number).Models G₀ edgeID portID here₀ rfl
      (fieldWeight (Function.extend number e.entry other)) (output e p bin perm positive first q).table :=
  models_birth e p bin perm positive first q s a v edgeID portID number _ (number.injective.extend_apply _ _)

end PaidSite
end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewCellBudget

/-! # Records charged at the true final cells after exterior sewing

Different teams in one bottom bundle retain the same physical site. The
bounds below sum by the original team and block, allowing all their
images to coincide in the final cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Finset
open scoped BigOperators Classical

variable {D R r w link g V : ℕ} {P : Type} {N : Network D P (fun _ => 1)}
    {physical : PublicPort R r w link ≃ P} (h : BlockHosts N physical g)
    (hg : 0 < g) (small : g ≤ link) (room : r*(2*w+R*link) ≤ V*g)

private def originKey (c : Bool × Cables R r w link g) : FreeBlock R V :=
  let a := fieldBlock w (2*w+R*link) link g c.2 c.1
  (a.1,⟨a.2,fieldBlock_lt _ _ _ _ V hg (by omega) room c.2 c.1⟩)

private theorem originKey_iff (c : Bool × Cables R r w link g) (a : FreeBlock R V) :
    originKey hg room c = a ↔ fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val) := by
  constructor
  · rintro rfl
    rfl
  · intro he
    have ht : (fieldBlock w (2*w+R*link) link g c.2 c.1).1 = a.1 := congrArg Prod.fst he
    have hs : (fieldBlock w (2*w+R*link) link g c.2 c.1).2 = a.2.val := congrArg Prod.snd he
    exact Prod.ext ht (Fin.ext hs)

include small in
private theorem perBlock (a : FreeBlock R V) (expanded : Bool) :
    (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
      recordCost expanded (cableWidth c.val.2)) ≤ 4 + if expanded then g else 0 := by
  let pred := fun c : Bool × Cables R r w link g =>
    fieldBlock w (2*w+R*link) link g c.2 c.1 = (a.1,a.2.val)
  let eqv := Equiv.subtypeEquivRight (fun c => originKey_iff hg room c a)
  have reorder :
      (∑ c : {x : Bool × Cables R r w link g // originKey hg room x = a},
        recordCost expanded (cableWidth c.val.2)) =
      ∑ c : {x // pred x}, recordCost expanded (cableWidth c.val.2) :=
    Fintype.sum_equiv eqv _ _ (fun _ => rfl)
  have hc : Fintype.card {x // pred x} ≤ 4 := by
    simpa only [Fintype.card_subtype] using
      physical_ends_per_block (r := r) w (2*w+R*link) link g (by omega) hg small a.1 a.2.val
  have hw := physical_width_per_block (r := r) w (2*w+R*link) link g (by omega) hg a.1 a.2.val
  rw [reorder]
  cases expanded
  · change (∑ _ : {x // pred x}, (1 : ℕ)) ≤ 4+0
    simpa using hc
  · change (∑ c : {x // pred x}, (1+cableWidth c.val.2)) ≤ 4+g
    rw [sum_add_distrib,sum_const,card_univ,nsmul_one,Nat.cast_id]
    exact Nat.add_le_add hc hw

include hg small room in
/-- At an arbitrary set of final host vertices, charge the exterior
incidences to the original team and block of each end. -/
theorem BlockHosts.endRecords_cell (expanded : Bool) (test : N.Site → Prop) :
    h.bundle.endRecords expanded test ≤
      testedWidth (fun _ : FreeBlock R V => 4 + if expanded then g else 0)
        (fun a => test (h.groupOwner a)) := by
  let A := Bool × Cables R r w link g
  let key := originKey (R := R) (r := r) (w := w) (link := link) hg room
  let val := fun c : A => if test (h.bundle.endpoint c.2 c.1) then recordCost expanded (cableWidth c.2) else 0
  have atKey (c : A) : h.bundle.endpoint c.2 c.1 = h.groupOwner (key c) := rfl
  change (∑ c : A, val c) ≤ ∑ a : FreeBlock R V, if test (h.groupOwner a) then _ else 0
  rw [← Fintype.sum_fiberwise key val]
  apply Finset.sum_le_sum
  intro a _
  have same (x : {x : A // key x = a}) : h.bundle.endpoint x.val.2 x.val.1 = h.groupOwner a :=
    (atKey x.val).trans (congrArg h.groupOwner x.property)
  by_cases ha : test (h.groupOwner a)
  · simp only [val,same,ite_eq_left ha]
    exact perBlock hg small room a expanded
  · simp only [val,same,ite_eq_right ha,sum_const_zero,le_refl]

include hg small room in
/-- The true compact network costs the unchanged boxes and internal cables,
plus at most five public records and two blocks of bits for each retained
team and original site in the cell. -/
theorem BlockHosts.grouped_cell (expanded : Bool) (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (h.bundle.freeGroups h.groupOwner : Network D (FreeBlock R V) (fun _ => g))
        expanded prior payload test ≤
      boxCableRecords N expanded prior payload test +
        testedWidth (fun _ : FreeBlock R V => 5 + if expanded then 2*g else 0)
          (fun a => test (h.groupOwner a)) := by
  have before := h.bundle.localRecords_layout expanded prior payload test
  let free := testedWidth (fun _ : FreePort R r w => recordCost expanded 1)
    (fun f => test (N.attach (h.bundle.ports (.inl f))))
  change boxCableRecords h.bundle.layout expanded prior payload test + free =
    boxCableRecords N expanded prior payload test + free + h.bundle.endRecords expanded test at before
  have boxes : boxCableRecords h.bundle.layout expanded prior payload test =
      boxCableRecords N expanded prior payload test + h.bundle.endRecords expanded test := by omega
  change boxCableRecords h.bundle.layout expanded prior payload test +
    testedWidth (fun _ : FreeBlock R V => recordCost expanded g) (fun a => test (h.groupOwner a)) ≤ _
  rw [boxes, Nat.add_assoc]
  apply Nat.add_le_add_left
  refine (Nat.add_le_add_right (h.endRecords_cell hg small room expanded test) _).trans ?_
  unfold testedWidth
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : test (h.groupOwner a) <;> cases expanded <;> simp [ha,recordCost]
  omega

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryLiveTemplate

/-! # Fixed source pins for all actual public site-word records

One slot per row-code word is selected from the shared record emitter. Its local
count prefix is omitted. Cell headers use the genuine dynamic box and row counts,
and the report vectors retain their fixed list lengths and actual numeric addresses.
Private box bodies contribute no source word and no geometry gate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.LiveWords

open CellSparse Packet Packing.BankPacket Packing.Word

variable {E I Orig : Type} {s C : ℕ}
variable {α β γ δ η : Type*}

/-- The static types of the cell's public operand fields. -/
structure Template (E I Orig : Type) (s C : ℕ) where
  /-- Box tags and fixed one-copy crossing metadata, in per-site order. -/
  boxes : Fin s → List (Source.Box Orig)
  /-- Each typed per-site record has a fixed number of scalar arithmetic operands. -/
  format : Fin s → List (RecordCode I)
  /-- Source operand containing this cell's number of private assignment bits. -/
  privateWires : Fin C → E
  /-- Fixed list shapes of the reported gadget subtotals and their address operands. -/
  reports : Fin C → List (List E)

/-- Output word of the shared sparse site-record emitter. -/
abbrev Template.RowPin (T : Template E I Orig s C) := Σ i : Fin s, Fin (tape (T.format i)).length

/-- Numeric fields in the public word table after adjoining the shared row outputs. -/
abbrev Template.Fields (T : Template E I Orig s C) := E ⊕ T.RowPin

/-- The typed sparse directory on the branch determined by the input operand values. -/
def Template.directory (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) : SiteWords.Directory (Fin s) Orig C where
  sites := List.finRange s
  owner := owner
  boxes := T.boxes
  rows i := (T.format i).map (RecordCode.read (fields i))
  privateWires c := args (T.privateWires c)
  reports c := (T.reports c).map (List.map args)

/-- Interpretation of both kinds of upstream word pin. -/
def Template.arguments (T : Template E I Orig s C) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.Fields → ℕ :=
  Sum.elim args fun z => ((tape (T.format z.1))[z.2.val]).eval (fields z.1)

private def reportAtoms (T : Template E I Orig s C) (c : Fin C) : List (Atom T.Fields C) :=
  .literal (T.reports c).length :: (T.reports c).flatMap (fun v =>
    .literal v.length :: v.map (fun e => .field (.inl e)))

private def rowAtoms (T : Template E I Orig s C) (i : Fin s) : List (Atom T.Fields C) :=
  ((List.finRange (tape (T.format i)).length).drop 1).map (fun j => .field (.inr ⟨i,j⟩))

private def group (xs : List α) (owner : α → β) (values : α → List γ) : List (β × γ) :=
  xs.flatMap fun i => (values i).map (Prod.mk (owner i))

/-- Fixed array of geometry pins before adding the cell markers. Input-dependent
labels and operands change values but never change the array length or order. -/
def Template.atoms (T : Template E I Orig s C) : List (Owner s C × Atom T.Fields C) :=
  group (List.finRange C) Sum.inr (fun c => [.field (.inl (T.privateWires c)),.boxes c]) ++
  group (List.finRange s) Sum.inl (fun i => (SiteWords.boxWords (T.boxes i)).map Atom.literal) ++
  group (List.finRange C) Sum.inr (fun c => [.rows c]) ++
  group (List.finRange s) Sum.inl (rowAtoms T) ++ group (List.finRange C) Sum.inr (reportAtoms T)

private theorem group_values (xs : List α) (owner : α → β) (values : α → List γ)
    (f : β → δ) (g : γ → η) : (group xs owner values).map (Prod.map f g) =
      group xs (f ∘ owner) (fun i => (values i).map g) := by
  simp [group,List.map_flatMap,List.map_map,Function.comp_def]

/-- The batched site histogram is the length of the actual stable cell list. -/
theorem merged_length {A : Type*} (owner : Fin s → Fin C) (boxes : Fin s → List A) (c : Fin C) :
    total owner (fun i => (boxes i).length) c = ((SiteWords.owned c owner (List.finRange s)).flatMap boxes).length := by
  have h := Packing.BankBoxOrdinal.table_length (fun i => (owner i).val) boxes c.val
  rw [Packing.BankBoxOrdinal.table_eq_filtered] at h
  simpa only [total,SiteWords.owned,Fin.val_inj] using h.symm

/-- Evaluating every fixed public source word gives the exact typed global sparse
stream, including the dynamic merged list counts. -/
theorem Template.atoms_eval (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) :
    let eval := Atom.eval owner (fun i => (T.boxes i).length) (fun i => (T.format i).length)
      (T.arguments args fields)
    T.atoms.map (Prod.map (Sum.elim owner id) eval) = (T.directory owner args fields).words := by
  intro eval
  let D := T.directory owner args fields
  have hboxes (c) : total owner (fun i => (T.boxes i).length) c = (D.cellBoxes c).length :=
    merged_length owner T.boxes c
  have hrows (c) : total owner (fun i => (T.format i).length) c = (D.cellRecords c).length := by
    simpa [D,Template.directory,SiteWords.Directory.cellRecords] using
      merged_length owner (fun i => (T.format i).map (RecordCode.read (fields i))) c
  have hr (i : Fin s) : (rowAtoms T i).map eval = (D.rows i).flatMap Packet.record := by
    let xs := tape (T.format i)
    have idx : (List.finRange xs.length).map (fun j => xs[j.val].eval (fields i)) = xs.map (WidthExpr.eval (fields i)) := by
      simpa only [List.map_map,List.get_eq_getElem,Function.comp_def] using
        congrArg (List.map (WidthExpr.eval (fields i))) (List.map_get_finRange xs)
    have tail := congrArg (List.drop 1) ((idx.trans (tape_eval (fields i) (T.format i))))
    simpa only [rowAtoms,List.map_map,List.map_drop,Function.comp_def,eval,Atom.eval,arguments,Sum.elim_inr,
      Packet.fieldList,List.drop_succ_cons,List.drop_zero,D,Template.directory,xs] using tail
  have ht (c : Fin C) : (reportAtoms T c).map eval = Packet.fieldList Packet.vector (D.reports c) := by
    simp [reportAtoms,eval,Atom.eval,arguments,D,Template.directory,Packet.fieldList,Packet.vector,
      List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
  have head (c : Fin C) : ([.field (.inl (T.privateWires c)),.boxes c] : List (Atom T.Fields C)).map eval =
      [D.privateWires c,(D.cellBoxes c).length] := by simp [eval,Atom.eval,arguments,D,directory,hboxes c]
  have count (c : Fin C) : ([.rows c] : List (Atom T.Fields C)).map eval = [(D.cellRecords c).length] := by
    simp only [List.map_cons,List.map_nil,eval,Atom.eval,hrows]
  have box (i : Fin s) : ((SiteWords.boxWords (T.boxes i)).map Atom.literal).map eval =
      SiteWords.boxWords (T.boxes i) := by simp [eval,List.map_map,Function.comp_def,Atom.eval]
  change _ = D.words
  simp only [atoms,List.map_append,group_values,head,box,count,hr,ht]
  rfl

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end
