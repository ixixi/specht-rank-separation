module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0267
public import OAI.Computability.BorderVNP.PlaneProof.S0268
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0030

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTapeBottom

/-! # Grouped bottom substitution on the actual programmed tape and team wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal Diagonal.CellEntries Cover TeamContraction ParseBatch ParseBatchVerifier
open Prewire Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts PhysicalEpochs VPVNP VPVNP.ParseGrammar MvPolynomial
open scoped BigOperators Classical

variable {R r pins link k D q depth a regs w e width s copies groups : ℕ}
    (count : groups*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    {order : Fin (tileCount q depth) ≃ (Fin q → Deck (depth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

private theorem product_teams {teams packs copies : ℕ} {E : Type*} [CommMonoid E]
    (e : Fin packs × Fin copies ≃ Fin teams) (v : Fin teams → E) :
    (∏ i, v i) = ∏ j, ∏ c, v (e (j,c)) := by
  have h := e.prod_comp v
  rw [Fintype.prod_prod_type] at h
  exact h.symm

/-- On all later literal tails, the true initial bundles' polynomial tensor
sum equals the substituted row of the physical input layout. The exterior
wire choices are shared across teams and the interior wires have already
been summed separately inside each routed verifier. -/
theorem tape_groups {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (groups), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)) := by
  intro G
  let state : ParseTable.State (Fin (k+1) × Bool) s := 0
  let d := Fin.last k
  rw [substituted_wired_queries]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  let team := (teamBlocks (groups) copies count).symm
  let value := fun u => MvPolynomial.map (Int.castRingHom E)
    (∑ int : Wires.Edge r regs w e width → Bool, ∏ j : Fin r, labelQuery d state (G.word pin ext int u j))
  refine Eq.trans ?_ ((product_teams team value).trans ?_)
  · apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro u _
    apply congrArg (MvPolynomial.map (Int.castRingHom E))
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  apply Finset.prod_congr rfl
  intro i _
  let y := fun b => FineView.extend (groupedLane G (tileCount q depth) Fintype.card_pos groups copies count)
            (fun p _ => publicBits G p.1 pin ext p.2) (i,b)
  let fields := fun c => publicBits G (team (i,c)) pin ext
  refine Eq.trans ?_ (W.bundle_read position values copies y fields
    (fun c v => grouped_publicBits G Fintype.card_pos (groups) copies count pin ext i c v)).symm
  apply Finset.prod_congr rfl
  intro c _
  apply congrArg (MvPolynomial.map (Int.castRingHom E))
  refine Eq.trans ?_ ((wired_queries_actual G d state (team (i,c)) pin ext).symm.trans ?_)
  · exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl

/-- Apply the grouped-input identity to the row-major leaves of an actual
public site factory, with the same program and literal field on both sides. -/
theorem tape_bottom {K : Type} [Field K] (F : Factory D K) {T : ℕ} (count : F.fan^T*copies = R+1)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w e width ≤ k+1)
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D q depth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget E : Type} [Field E] (values : Gadget → E)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (pin : Fin pins → Bool) :
    let G := tapeWiring p free (Wires.ownerSlots (r := r) (k := regs) (w := w) (e := e) (W := width))
      pins link (k+1) fit
    substituted E k s G.slot pin =
      ∑ ext : Exterior R r link → Bool, ∏ i : Fin (F.fan^T), ∑ z : Fin copies → W.Hidden position,
        ((W.bundle position copies z).valued values).tensor (fun b =>
          factoryInputs F G q depth count pin ext (i,b)) :=
  W.tape_groups count p fit position values free pin

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundExecutionRecords

/-!
# Record fields on the original enumeration of a site execution

Run the actual inherited record maps through the same selected physical
program and transport them back along the bijection of attained histograms.
Each ordinal of the ordinary flat tensor expansion receives its own retained
prior and payload maps, with one factor uniform over the cover level and all
input fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SiteExecution

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} [Fintype P] {bits : P → ℕ}
  {e : PaidIdentity K D m} {h H ν : ℝ} {path : StagePath b e (Cube D) h H ν} {C : Fin b → ℕ}
  {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
  {low : ℕ} {L weight E A Cout : ℝ} {hh : 0 < h} {cap : ℕ}
  {input : Fin (k^b) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
  (run : SiteExecution (low := low) machine hh input route weight E A Cout cap)

/-- Input records on the actual site pack supplied to subdivision. -/
def originalData (fields : ∀ i, RecordData (input i).layout) (i : Fin (k^b)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- Record-carrying leaves corresponding to the actual original input occurrences. -/
noncomputable def recordLeaves (fields : ∀ i, RecordData (input i).layout) :=
  Program.trackedLeaves (view := fun j (p : path.State P bits k last high j) => p.val) run.flat run.initialSites (run.originalData fields)

/-- The exact original-to-decorated ordinal correspondence for this input execution. -/
noncomputable def recordMatch (fields : ∀ i, RecordData (input i).layout) :=
  machine.F.matchRecords machine.stored b le_rfl run.flat (run.recordLeaves fields) (fun _ => rfl)

/-- Retained fields on the original, unflattened network at a specified true terminal profile. -/
noncomputable def terminalRecords (fields : ∀ i, RecordData (input i).layout) (i : machine.F.Hist run.flat) :
    RecordData (machine.F.terminal run.flat i).pack.layout :=
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let r := run.recordMatch fields
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (r.index i)
  transferData (machine.F.terminal_match machine.stored r i) (machine.F.historyRecords machine.stored b z)

/-- Concrete inherited histories and payloads on the original flat summand indexed by `j`. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout :=
  ⟨(run.terminalRecords fields (run.enum j)).prior,(run.terminalRecords fields (run.enum j)).payload⟩

/-- The exact input metadata meet the same cap on the realized leaf sites. -/
theorem originalData_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port k P 0) (portFintype (P := P)) (width bits k 0) (run.initialSites i).pack.layout
      ex (run.originalData fields i).prior (run.originalData fields i).payload
      (fun v => reduceMove (path.depths last high 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap hdepth (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := k) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := k) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove high ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

set_option maxHeartbeats 2500000 in
/-- The actual retained records of every original expansion summand obey the single
schedule-dependent cap, for each counting mode and for arbitrary input metadata. -/
theorem expansionRecords_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t,
      1+localRecords (run.expansion.pack j).layout ex (run.expansionRecords fields j).prior
        (run.expansionRecords fields j).payload (fun v => reduceMove low ((run.expansion.routes j).origin v) = t) ≤
        epochRecordFactor (Cube D) L h (fun u => C u*k) cap*(1+M) := by
  let G := machine.F.withRecords machine.stored
  let leaf := run.recordLeaves fields
  let data := machine.F.historyRecords machine.stored
  let R := run.recordMatch fields
  have start (i : Fin (k^b)) : data 0 (leaf i) = (run.initialSites i).installedData (run.originalData fields i) := rfl
  have initial := run.originalData_bound hdepth fields ex M hm
  have step := machine.F.historyRecords_step machine.stored hk C machine.records ex
  have all := record_tree G leaf run.initialSites (run.originalData fields) data start ex M initial (fun u => C u*k) step
  let B := 1+∑ u, C u*k
  let init := (1+3*Fintype.card (Option (allowedMoves (Cube D) L) × Fin (hopCount L h)))*(1+M)
  have hT : 0 < B^b*init := by dsimp only [B,init]; positivity
  intro j t
  let i := run.enum j
  let z := (G.system.histories b le_rfl (leavesEquiv k _ b leaf)).term (R.index i)
  have hz := G.system.fromInputs_histories (fun a => a ∈ Set.range leaf) b le_rfl
    (leavesEquiv k _ b leaf) (allLeaves_of_flat _ b leaf (fun u => ⟨u,rfl⟩)) (R.index i)
  have hc : RecordsWithin (machine.F.terminal run.flat i) (run.terminalRecords fields i) ex (B^b*init) :=
    (recordsWithin_transfer (machine.F.terminal_match machine.stored R i) (data b z) ex (B^b*init)).mpr
      (all b le_rfl z hz)
  have bound := flat_output_record_bound (machine.F.terminal run.flat i) (run.out i)
    (run.terminalRecords fields i) ex hT hc t
  apply bound.trans_eq
  unfold epochRecordFactor
  dsimp only [B,init]
  ring

end Shortening.SiteExecution

namespace Shortening.SiteSchedule

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round Adaptive
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)

/-- The per-tile multiplier of the fixed site schedule, independent of the execution,
the cover depth, the external slots and the original pack fields. -/
noncomputable def recordFactor : ℕ := epochRecordFactor (Cube D) S.budget S.radius
  (fun i => S.factors i*S.fanIn) S.finalCap

/-- The level of the first physical stage is the prescribed input level of this schedule. -/
theorem depths_inputLevel (d : ℕ) : S.path.depths S.last (S.inputLevel d) 0 = S.inputLevel d := by
  unfold Adaptive.StagePath.depths
  rw [Levels.start]
  unfold inputLevel drop
  omega

/-- The actual schedule's record certificate on its original enumeration of all the flat
site summands. Both descriptor and expanded bounds use the identical input field maps,
record factor and histogram-to-layout assignment. -/
theorem recordCertificate {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : S.Machine d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget} (run : S.Execution Mch input route)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.inputLevel d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) := by
  exact run.expansionRecords_bound (S.depths_inputLevel d) fields ex M hm

end Shortening.SiteSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenDenseExecution

/-!
# Public choices and stored histories of a site-to-site epoch

The prepared path retains each real bin system and its compiled selector.
An execution records the supplied input row order, the actual selected
motion, the stable output numbering, and the final site motion. Thus the
ports, charges, site routes and record counts all refer to one concrete
adaptive history, including its dense storage layout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed constants and finite public tables before any absolute level or input pack is chosen. -/
structure SiteSchedule where
  /-- Site move budget at both epoch boundaries. -/
  budget : ℝ
  budget_pos : 0 < budget
  /-- All of the fixed routing generators fit the public move budget. -/
  generators : ∀ s : Cube D → gamma 1, s ≠ 1 → (∀ i, s i = 1 ∨ (s i).val ∈ routingGenerators) →
    s ∈ allowedMoves (Cube D) budget
  /-- Common short scale of geodesic subdivision. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_small : radius ≤ 1/8
  /-- Radius used to prove the crossing saving. -/
  saving : ℝ
  /-- Relative endpoint tolerance used to prove the crossing saving. -/
  tolerance : ℝ
  /-- Number of physical combining rounds in the epoch. -/
  rounds : ℕ
  rounds_pos : 0 < rounds
  /-- Number of input packs at each combining node. -/
  fanIn : ℕ
  fanIn_two : 2 ≤ fanIn
  /-- Each finite bin system with the actual native selector and its calibrated deviation. -/
  source : SourcePath rounds e radius saving tolerance
  initial_catalog : source.catalog 0 = SiteRoutes.startingSites (Cube D) budget radius
  /-- Fixed word length reserved for the last site motion. -/
  last : ℕ
  /-- Number of candidate one-factor final motions. -/
  motions : ℕ
  /-- The final one-factor motion table. -/
  matrix : Fin motions → SL
  clears : ∀ i, Clears (matrix i) last
  hasMotion : Nonempty (Cube D → Fin motions)
  /-- Final local record multiplier. -/
  finalCap : ℕ
  /-- Coefficient converting geodesic length to final site width. -/
  finalWidth : ℝ
  /-- Coefficient converting geodesic midpoint concentration to site incidence. -/
  finalConcentration : ℝ
  /-- Minimal output offset for all preparations. -/
  floor : ℕ
  /-- Site incidence weight. -/
  weight : ℝ
  weight_pos : 0 < weight
  /-- Additive coefficient per tile in the input cover. -/
  error : ℝ
  error_pos : 0 < error

namespace SiteSchedule

variable {e} (S : SiteSchedule e)

/-- Positive number of packs at each combining node. -/
theorem positiveFanIn : 0 < S.fanIn := Nat.lt_of_lt_of_le (by decide) S.fanIn_two

/-- Complete congruence level drop, including the final motion. -/
def drop := Levels.totalDrop (fun i => (S.source.pattern i).word) S.last

/-- Starting level when the final stored site routes use offset d+1. -/
def high (d : ℕ) := d+1+S.drop

/-- Scheduled level of stage j in this actual epoch. -/
noncomputable def level (d j : ℕ) := S.source.asPath.depth S.last (S.high d) j

/-- The last site rounding operates at the exact required congruence level. -/
theorem finish_level (d : ℕ) : S.level d S.rounds+1 = d+2+2*S.last := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last S.rounds+1 = _
  rw [Levels.finish]
  unfold high; omega

/-- Publicly tracked admissible states on the chosen sequence of levels. -/
abbrev State (d : ℕ) (P : Type) (bits : P → ℕ) (j : ℕ) :=
  S.source.asPath.State P bits S.fanIn S.last (S.high d) j

/-- The input row request at each actual child tuple. -/
abbrev InputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), CableSlots (raw fun j => (c j).val)

/-- The requested public storage rows at each particular attained profile. -/
abbrev OutputRows (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val)
    (s : Stage m (S.source.pattern i).bins.Bin (S.level d (i.val+1)) (fun j => (c j).val))
    (q : s.Index e), CableSlots (s.result e q).pack

/-- The actual decoded integral labels and the selected compiled whole-pack samples. -/
abbrev Selections (d : ℕ) (P : Type) (bits : P → ℕ) :=
  ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val),
    (S.source.pattern i).SelectionAt (S.source.stepDepth S.last (S.high d) i) (fun j => (c j).val) S.positiveFanIn

/-- Apply one particular product motion to each site of a terminal pack. -/
noncomputable def terminalMove {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) (v : p.pack.layout.Site) :=
  productMotion (d+2) (Equiv.refl _) (fun i => S.clears (σ i)) (levelCast (S.finish_level d) (p.site v))

/-- The final publicly scored choice has no larger rounded width than any candidate. -/
def Minimizes {d : ℕ} {P : Type} {bits : P → ℕ}
    (p : PlacedPack D P bits K (Cube D) (S.level d S.rounds)) (σ : Cube D → Fin S.motions) : Prop :=
  ∀ τ, terminalScore p.pack (S.terminalMove p σ) p.active ≤ terminalScore p.pack (S.terminalMove p τ) p.active

end SiteSchedule

variable {e} (S : SiteSchedule e) {d : ℕ} {P : Type} {bits : P → ℕ}

/-- The installed normalized program on prescribed physical input rows, storage
rows and compiled sample selections. All measurements use this one program. -/
structure SiteMachine (d : ℕ) (P : Type) (bits : P → ℕ) where
  /-- Sparse input rows actually used by the sorted allocator. -/
  before : S.InputRows d P bits
  /-- Sparse rows used when each output is stored. -/
  after : S.OutputRows d P bits
  /-- Labels and samples actually requested by the public computation. -/
  select : S.Selections d P bits
  /-- Actual adaptive program on those specific inputs and output profiles. -/
  F : S.source.asPath.ProgramAt P bits S.fanIn S.last (S.high d)
  names : ∀ i c, (F.stage i c).rowCount = (before i c).rows ∧
    ∀ x, ((F.stage i c).slot x).val = ((before i c).number x).val
  measured : ∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
    (S.source.pattern i).mean (S.source.pattern i).motion)
  receipt : ∀ (i : Fin S.rounds) (c : Fin S.fanIn → S.State d P bits i.val), (S.source.pattern i).ReceiptAt (S.source.stepDepth S.last (S.high d) i)
    (fun j => (c j).val) S.positiveFanIn (select i c) (before i c) (F.stage i c)
  records : ∀ i c, (F.stage i c).RecordFactor e (S.source.pattern i).record
  stored : ∀ i c q, (F.advance i c q).val = ((F.stage i c).result e q).dense ((after i c (F.stage i c) q).number)

namespace SiteMachine

variable {S} (M : SiteMachine S d P bits)

/-- The actual destination directory consumed by record replay. -/
noncomputable def saveNames : M.F.SaveNames where
  capacity := fun i c q => (M.after i c (M.F.stage i c) q).rows
  number := fun i c q => (M.after i c (M.F.stage i c) q).number
  stored := M.stored

end SiteMachine

/-- One full normalized execution, including the particular minimizing terminal
motion, the true origin addresses, and the retained charged slots. -/
structure SiteExecution [Fintype P] (M : SiteMachine S d P bits)
    (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget) where
  /-- Actual subdivided leaf states, in row-major order. -/
  flat : Fin (S.fanIn^S.rounds) → S.State d P bits 0
  /-- Original site pack and equality subdivision at every leaf. -/
  initialSites : ∀ i, InitialSites (flat i).val S.budget S.radius_pos
  originalPack : ∀ i, (initialSites i).pack = input i
  originalRoutes : ∀ i, HEq (initialSites i).routes (route i)
  /-- The public terminal selector in each true histogram. -/
  selected : M.F.Hist flat → Cube D → Fin S.motions
  minimum : ∀ i, S.Minimizes (M.F.terminal flat i) (selected i)
  /-- Actual site routes and bounds on every attained terminal network. -/
  out : ∀ i : M.F.Hist flat, SiteOutput (M.F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (M.F.terminal flat i) (selected i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := M.F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (selected i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn:ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (route j).potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks input).tensor x =
    ∑ i : M.F.Hist flat, (flattenPack S.rounds (M.F.terminal flat i).pack).tensor x

namespace SiteExecution

variable {S} [Fintype P] {M : SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : SiteExecution S M input route)

/-- Enumerate the true stored dense histograms at their finite output ordinals. -/
noncomputable def enum := (Fintype.equivFin (M.F.Hist run.flat)).symm

/-- Ordinary flat site packs with the calibrated potential and tensor sum, from these same histograms. -/
noncomputable def expansion : Shortening.SiteExpansion (outputDepth := d+1) S.positiveFanIn input route S.weight S.error where
  terms := Fintype.card (M.F.Hist run.flat)
  pack j := flattenPack S.rounds (M.F.terminal run.flat (run.enum j)).pack
  routes j := (run.out (run.enum j)).routes.flatten
  tensor x := (run.tensor x).trans
    (run.enum.sum_comp (fun i => (flattenPack S.rounds (M.F.terminal run.flat i).pack).tensor x)).symm
  bound j := run.bound (run.enum j)

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedDenseCharges

/-! # Cumulative bank charges on the stable public cable order

The normalized stage sorts the disjoint input cables before allocating bands.
Its record test is the sum of the constituent tests, and each input site retains
its own child's incident widths. The chosen histogram pays for the cumulative
bank fields and the actual installed programs with the dense geometric factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedBank

open Crossing Inherited
open scoped Classical

variable {D E : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits) (slot : N.Edge ↪ Fin E) (v : N.Site)

/-- Stable compaction preserves the sum of the distinct incident cable widths at a site. -/
theorem dense_incidentWidth : incidentWidth (Names.denseLayout N slot) v = incidentWidth N v :=
  (Fintype.sum_equiv (denseIncident N slot v) _ _ fun c => (dense_width N slot c.val).symm).symm

/-- External port widths and their attachment sites survive stable compaction. -/
theorem dense_portWidth [Fintype P] : portWidth (Names.denseLayout N slot) v = portWidth N v := rfl

end Packing.InheritedBank

namespace PackedHistoryCircuit.Normalized.Stage

open Crossing Cover Epoch Epoch.Round Packing Packing.Inherited Packing.InheritedBank Shortening
open scoped Classical

variable {D m k d d' : ℕ} [NeZero D] {K : Type*} [Field K] {I B P : Type}
    [Fintype I] [Fintype B] {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (j : Fin k) (v : (child j).pack.layout.Site)

omit [Field K] in
/-- The sorted input site's incident cables have exactly the widths of its child's cables. -/
theorem input_incidentWidth : incidentWidth s.input.layout ⟨j,v⟩ = incidentWidth (child j).pack.layout v := by
  refine (dense_incidentWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.incident (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

variable [Fintype P]

omit [Field K] in
/-- The sorted input site's external ports belong to its child with all original widths. -/
theorem input_portWidth : portWidth s.input.layout ⟨j,v⟩ = portWidth (child j).pack.layout v := by
  refine (dense_portWidth (raw child).layout s.slot ⟨j,v⟩).trans ?_
  exact (Fintype.sum_equiv (Inherited.Parallel.attached (fun i => (child i).pack.layout) j v) _ _ fun _ => rfl).symm

omit [Field K] in
/-- A stored child's program has the same incoming capacity on the normalized input. -/
theorem input_incoming : incoming s.input.layout ⟨j,v⟩ = incoming (child j).pack.layout v :=
  (dense_incoming (raw child).layout s.slot ⟨j,v⟩).trans
    (Inherited.Parallel.incoming_eq (fun i => (child i).pack.layout) j v)

variable (data : ∀ i, RecordData (child i).pack.layout)

omit [Field K] in
/-- Any tested region on the normalized input has exactly the sum of the constituent child loads. -/
theorem input_localRecords (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test =
      ∑ i, localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩) :=
  (Names.localRecords_denseLayout (raw child).layout s.slot ex _ _ test).trans
    (parallel_localRecords (fun i => (child i).pack) ex (fun i => (data i).prior) (fun i => (data i).payload)
      (fun i v => test ⟨i,v⟩))

omit [Field K] in
/-- The largest constituent load bounds the complete input test with the actual fan-in. -/
theorem input_localRecords_le_max (ex : Bool) (test : s.input.layout.Site → Prop) :
    localRecords s.input.layout ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) test ≤
      k * Finset.univ.sup (fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload
        (fun v => test ⟨i,v⟩)) := by
  rw [s.input_localRecords data ex test]
  let count := fun i => localRecords (child i).pack.layout ex (data i).prior (data i).payload (fun v => test ⟨i,v⟩)
  exact (Finset.sum_le_sum (fun i _ => Finset.le_sup (s := Finset.univ) (f := count) (Finset.mem_univ i))).trans_eq
    (by simp [count])

variable (e : PaidIdentity K D m) (q : s.Index e)

/-- The cumulative site fields on the actual stable-order output of this selected histogram. -/
noncomputable def bankRecordData (data : ∀ i, RecordData (child i).pack.layout) : RecordData (s.result e q).pack.layout :=
  ⟨nextPrior e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).prior v.2),
   nextPayload e s.input s.label s.perm s.orient (0,false) q (fun v => (data v.1).payload v.2)⟩

private theorem within_of_result_load (result : RecordData (s.result e q).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (load : ∀ t, localRecords (s.result e q).pack.layout ex result.prior result.payload
      (fun v => productTileName d' ((s.result e q).site v) = t) ≤
      loadMultiplier e * s.resultLocalRecords e q ex (fun i => (data i).prior) (fun i => (data i).payload) t) :
    RecordsWithin (s.result e q) result ex (loadMultiplier e*C*k*T) := by
  let prior := fun i => (data i).prior
  let payload := fun i => (data i).payload
  have cap := cert q ex prior payload (T-1) (fun i t => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact old i t)
  rw [show 1+(T-1) = T by omega] at cap
  have unit : 1 ≤ loadMultiplier e := by unfold loadMultiplier; omega
  intro t
  calc
    _ ≤ loadMultiplier e + loadMultiplier e * s.resultLocalRecords e q ex prior payload t := Nat.add_le_add unit (load t)
    _ = loadMultiplier e * (1+s.resultLocalRecords e q ex prior payload t) := by rw [Nat.mul_add,Nat.mul_one]
    _ ≤ loadMultiplier e * (C*k*T) := Nat.mul_le_mul_left _ (cap t)
    _ = _ := by simp only [Nat.mul_assoc]

/-- The prepared dense geometric certificate bounds every tile of the cumulative result. -/
theorem bankRecordData_within (data : ∀ i, RecordData (child i).pack.layout) {C : ℕ}
    (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T) (old : ∀ i, RecordsWithin (child i) (data i) ex T) :
    RecordsWithin (s.result e q) (s.bankRecordData e q data) ex (loadMultiplier e*C*k*T) := by
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact output_load_le e s.input s.label s.perm s.orient (0,false) q ex
    (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2) _

variable {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : Fin k × P ↪ Fin np)
    (binName : ((I → Deck (d'+1)) × B) → ℕ) (position : e.Entry → ℕ)
    (programs : ∀ i, (child i).pack.layout.Site → Site) (cuts : s.input.layout.Site → List Slice)

/-- The concrete programs installed in public cut order fit the geometric step's per-tile
cap when their child programs fit their own incoming sizes and resource fields. -/
theorem roundSites_within {C : ℕ} (cert : s.RecordFactor e C) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (old : ∀ i, RecordsWithin (child i) (data i) ex T)
    (incomingChild : ∀ i v, (programs i v).incoming = incoming (child i).pack.layout v)
    (fields : ∀ i v, (programs i v).staticNodes ≤ (data i).prior v ∧ (programs i v).expandedLoad ≤ (data i).payload v)
    (sorted : ∀ v, (cuts v).Perm (layerCuts e s.input s.label s.perm binName s.orient (0,false) q v
      (CutCircuit.denseRows (raw child).layout s.slot) edgeID portID)) :
    let installed := roundSites e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
      (fun v => programs v.1 v.2) cuts
    RecordsWithin (s.result e q) ⟨fun v => (installed v).staticNodes,fun v => (installed v).expandedLoad⟩ ex
      (loadMultiplier e*C*k*T) := by
  intro installed
  apply within_of_result_load s data e q _ cert ex T hT old
  intro t
  exact roundSites_load_le e s.input s.label s.perm s.orient (0,false) q binName position siteID edgeID portID
    (fun v => programs v.1 v.2) cuts ex (fun v => (data v.1).prior v.2) (fun v => (data v.1).payload v.2)
    (fun v => (incomingChild v.1 v.2).trans (s.input_incoming v.1 v.2).symm) (fun v => fields v.1 v.2)
    (cuts_length_of_perm e s.input s.label s.perm s.orient (0,false) q binName edgeID portID cuts _ sorted) _

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewResourceScale

/-! # Absorbing the post-sew local records in the physical §7.3 budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open TeamScales Packing Filter

/-- Even charging all previous public records once for each copy in the
bottom group fits the required public-record exponent. -/
theorem eventually_public_sewn {α τ C : ℝ} (hα : α < 1/1000) (hτ : 0 ≤ τ) (hC : 1 ≤ C)
    (growth : τ*Real.logb 2 C ≤ α/10) (A : ℝ) (hA : 0 ≤ A) :
    ∀ᶠ n : ℕ in atTop, 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) ≤ width n (1/100) := by
  have goal := eventually_le_rounded_width (show α/10+α+α < 1/100 by linarith)
    (by norm_num) (by norm_num : (0:ℝ) < 1) (5*A)
  filter_upwards [goal,eventually_ge_atTop 1] with n hn hn1
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hn1)
  have he := epoch_growth_le hC hn1 hτ growth
  have hw : (width n α : ℝ) ≤ (n : ℝ)^α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  calc
    _ = (5*A)*(C^(epochs τ n)*(width n α : ℝ)*(width n α : ℝ)) := by ring
    _ ≤ (5*A)*((n : ℝ)^(α/10)*(n : ℝ)^α*(n : ℝ)^α) := by gcongr
    _ = (5*A)*(n : ℝ)^(α/10+α+α) := by rw [Real.rpow_add hn0,Real.rpow_add hn0]
    _ ≤ _ := by simpa only [one_mul] using hn

/-- On the same processor-length regime, the final cost factors for public
and expanded records preserve both rounded thresholds of Proposition 7.2. -/
theorem eventually_sewn_resources {α τ C : ℝ} {K : ℕ} (hα : α < 1/1000) (hτ : 0 < τ)
    (ht : τ < α/100) (hk : 1 ≤ K) (hteam : τ*Real.logb 2 K ≤ α)
    (hC : 1 ≤ C) (growth : τ*Real.logb 2 C ≤ α/10) (d : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ (oldPublic oldExpanded : ℕ),
      (oldPublic : ℝ) ≤ A*C^(epochs τ n)*width n α →
      (oldExpanded : ℝ) ≤ A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d →
      5*width n α*oldPublic ≤ width n (1/100) ∧ 7*oldExpanded ≤ width n (1/5) := by
  obtain ⟨ω,hω,resource⟩ := eventually_sparse_resources hα hτ ht hk hteam hC growth d
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [resource (7*A) (by positivity),eventually_public_sewn hα hτ.le hC growth A hA] with n hmass hpub
  intro r hr room pub mass hp hm
  constructor
  · exact_mod_cast (calc
      5*(width n α : ℝ)*(pub : ℝ) ≤ 5*(width n α : ℝ)*(A*C^(epochs τ n)*width n α) := by gcongr
      _ ≤ _ := hpub)
  · exact_mod_cast (calc
      7*(mass : ℝ) ≤ 7*(A*C^(epochs τ n)*width n α*(n : ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^d) := by gcongr
      _ = _ := by ring
      _ ≤ (width n (1/5) : ℝ) := (hmass r hr room).1)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryFixedReferences

/-! # Branch-independent descriptor operands of the live geometry frame

The row labels depend on the current site placement. The first/last word indices,
private operand pins, and blank reservations are the same for every placement and
every scalar input to a fixed record-code template.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

variable {N M : ℕ} {Q : Type}

/-- Transport the fixed public ordinals of a reference across an equality of
word-bank capacities; the private slot operands are retained verbatim. -/
def Reference.reindex (h : N=M) : Reference N Q → Reference M Q
  | .words a b => .words (a.cast h) (b.cast h)
  | .site q => .site q
  | .blank => .blank

/-- The public-index transport is the ordinary type cast along the size equality. -/
theorem Reference.reindex_eq_cast (h : N=M) (r : Reference N Q) :
    r.reindex h = cast (congrArg (fun n => Reference n Q) h) r := by
  subst M
  cases r <;> rfl

namespace LiveWords

open CellSparse CellSparse.Packet Packing.BankPacket SiteWords

variable {E I Orig : Type} {s C : ℕ}

/-- The public bank capacity equals the same number of source pins on every branch. -/
theorem Template.wordCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) : (T.directory owner args fields).words.length = T.atoms.length := by
  simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm

private theorem reindex_span {raw raw' : List (Fin C × ℕ)} {pos pos' n n' K : ℕ} {a b : Fin C}
    (sp : Span raw a pos n) (sp' : Span raw' b pos' n')
    (h : raw.length=K) (h' : raw'.length=K) (first : sp.first.ordinal.val=sp'.first.ordinal.val)
    (last : sp.last.ordinal.val=sp'.last.ordinal.val) :
    (sp.reference (E := Q)).reindex h = sp'.reference.reindex h' :=
  congrArg₂ Reference.words (Fin.ext first) (Fin.ext last)

private theorem original_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (q : Orig)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inr q) : D.boxReference pin i j = .site (pin q) := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem known_ref (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) (fs : List Factor)
    (eqn : (D.boxes D.sites[i.val])[j.val] = Sum.inl fs) :
    D.boxReference pin i j = (D.boxSpan i j fs eqn).reference := by
  unfold Directory.boxReference
  split <;> rename_i e <;> rw [eqn] at e <;> cases e
  rfl

private theorem report_length (T : Template E I Orig s C) (args : E → ℕ) (c : Fin C) :
    (fieldList vector ((T.reports c).map (List.map args))).length =
      1+((T.reports c).map (fun v => v.length+1)).sum := by
  simp [fieldList,vector,List.length_flatMap,List.map_map,Function.comp_def,Nat.add_comm]

private theorem row_length (T : Template E I Orig s C) (fields : Fin s → I → ℕ) (i : Fin s) :
    (((T.format i).map (RecordCode.read (fields i))).flatMap record).length = (tape (T.format i)).length-1 := by
  have h := congrArg List.length (tape_eval (fields i) (T.format i))
  simp only [fieldList,List.length_map,List.length_cons] at h
  omega

private theorem reference_payloads (D : Directory (Fin s) Orig C) (pin : Orig → Q)
    {K : ℕ} (h : D.words.length=K) :
    (D.referenceRows pin).map (fun x => x.2.reindex h) =
      List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
      (List.ofFn (fun i : Fin D.sites.length => List.ofFn (fun j =>
        (D.boxReference pin i j).reindex h))).flatten ++
      (List.ofFn fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank]).flatten := by
  simp only [Directory.referenceRows,List.map_append,List.map_flatten,List.map_ofFn,Function.comp_def,
    Directory.siteReferences,List.map_cons,List.map_nil,Reference.reindex,Span.reference]

/-- All public chunk intervals and private operand pins agree across every two
evaluations of the same template. The proof computes their raw source offsets. -/
theorem Template.reference_payloads_eq (T : Template E I Orig s C) (pin : Orig → Q)
    (o o' : Fin s → Fin C) (a a' : E → ℕ) (f f' : Fin s → I → ℕ) :
    ((T.directory o a f).referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o a f)) =
    ((T.directory o' a' f').referenceRows pin).map
      (fun x => x.2.reindex (T.wordCapacity o' a' f')) := by
  let D := T.directory o a f
  let G := T.directory o' a' f'
  let h := T.wordCapacity o a f
  let h' := T.wordCapacity o' a' f'
  have heads (c : Fin C) : (D.headerSpan c).reference.reindex h =
      ((G.headerSpan c).reference (E := Q)).reindex h' :=
    reindex_span _ _ _ _ ((D.header_ordinals c).1.trans (G.header_ordinals c).1.symm)
      ((D.header_ordinals c).2.trans (G.header_ordinals c).2.symm)
  have boxes (i : Fin D.sites.length) (j : Fin (D.boxes D.sites[i.val]).length) :
      (D.boxReference pin i j).reindex h = (G.boxReference pin i j).reindex h' := by
    cases eqn : (D.boxes D.sites[i.val])[j.val] with
    | inr q => rw [original_ref D pin i j q eqn,original_ref G pin i j q eqn]; rfl
    | inl fs =>
      rw [known_ref D pin i j fs eqn,known_ref G pin i j fs eqn]
      apply reindex_span
      · exact (D.box_ordinals i j fs eqn).1.trans (G.box_ordinals i j fs eqn).1.symm
      · exact (D.box_ordinals i j fs eqn).2.trans (G.box_ordinals i j fs eqn).2.symm
  have tails (c : Fin C) : (D.tailSpan c).reference.reindex h =
      ((G.tailSpan c).reference (E := Q)).reindex h' := by
    apply reindex_span
    · exact (D.tail_ordinals c).1.trans (G.tail_ordinals c).1.symm
    · rw [(D.tail_ordinals c).2,(G.tail_ordinals c).2]
      simp only [D,G,Directory.reportOffset,Template.directory,row_length,report_length]
  rw [reference_payloads,reference_payloads]
  change (List.ofFn (fun c => (D.headerSpan c).reference.reindex h) ++
    (List.ofFn (fun i => List.ofFn (fun j => (D.boxReference pin i j).reindex h))).flatten ++
    (List.ofFn (fun c => [(D.tailSpan c).reference.reindex h,.blank,.blank,.blank])).flatten) = _
  simp only [heads,boxes,tails]
  rfl

/-- Descriptor operand table chosen once, before site labels or word values are
known. Any fixed initial placement gives the same list. -/
def Template.fixedReferences (T : Template E I Orig s C) (baseOwner : Fin s → Fin C) (pin : Orig → Q) :
    List (Reference T.atoms.length Q) :=
  ((T.directory baseOwner (fun _ => 0) (fun _ _ => 0)).referenceRows pin).map fun x =>
    x.2.reindex (T.wordCapacity baseOwner (fun _ => 0) (fun _ _ => 0))

/-- The fixed operands denote the true linked public intervals of every input. -/
theorem Template.fixedReferences_eq (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.fixedReferences baseOwner pin = ((T.directory owner args fields).referenceRows pin).map fun x =>
      x.2.reindex (T.wordCapacity owner args fields) :=
  T.reference_payloads_eq pin baseOwner owner _ _ _ _

/-- The two static descriptor columns have the same length. -/
theorem Template.fixedReferences_length (T : Template E I Orig s C) (baseOwner : Fin s → Fin C)
    (pin : Orig → Q) : (T.fixedReferences baseOwner pin).length = T.chunkLabels.length := by
  have eqn := congrArg List.length (T.chunkLabels_eval baseOwner (fun _ => 0) (fun _ _ => 0) pin)
  simpa only [Template.fixedReferences,List.length_map] using eqn.symm

/-- Raw row count on any branch equals the static descriptor-label count. -/
theorem Template.referenceCapacity (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) :
    T.chunkLabels.length = ((T.directory owner args fields).referenceRows pin).length := by
  simpa only [List.length_map] using congrArg List.length (T.chunkLabels_eval owner args fields pin)

/-- Pointwise identification of the hardwired descriptor operand used in the physical
gate table with the reference proved linked on the actual runtime branch. -/
theorem Template.fixedReference_get (T : Template E I Orig s C) (baseOwner owner : Fin s → Fin C)
    (pin : Orig → Q) (args : E → ℕ) (fields : Fin s → I → ℕ) (i : Fin T.chunkLabels.length) :
    let D := T.directory owner args fields
    let nEq := (T.wordCapacity owner args fields).symm
    let mEq := T.referenceCapacity owner pin args fields
    cast (congrArg (fun n => Reference n Q) nEq)
      ((T.fixedReferences baseOwner pin).get (i.cast (T.fixedReferences_length baseOwner pin).symm)) =
      ((D.referenceRows pin).get (i.cast mEq)).2 := by
  intro D nEq mEq
  have e := List.getElem_of_eq (T.fixedReferences_eq baseOwner owner pin args fields)
    (i.cast (T.fixedReferences_length baseOwner pin).symm).isLt
  simp only [List.getElem_map,Reference.reindex_eq_cast,Fin.val_cast] at e
  simp only [List.get_eq_getElem,Fin.val_cast,e,cast_cast]
  rfl

end LiveWords
end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryTotals

/-! # Charging disjoint real cell packet sections to their global source arrays -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse CellSparse.Packet
variable {C : ℕ} {S Orig : Type} {A : Type*}

/-- Every word of the true geometry source has a unique cell label. -/
theorem select_sum (rows : List (Fin C × ℕ)) : ∑ c : Fin C, (select c rows).length = rows.length := by
  induction rows with
  | nil => simp [select]
  | cons a rows ih =>
    have step (c : Fin C) : (select c (a::rows)).length = (if c=a.1 then 1 else 0) + (select c rows).length := by
      by_cases h : c=a.1 <;> simp [select,h,Eq.comm (a:=a.1),Nat.add_comm]
    simp only [step,Finset.sum_add_distrib,ih,List.length_cons]
    simp [Nat.add_comm]

/-- Sum of the genuine packet public buffers equals the length of the actual
global sparse word array, even when some cells have no owned sites. -/
theorem Directory.public_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) = D.words.length := by
  simpa only [← D.select_words] using select_sum D.words

/-- Each owned site table contributes its real entries once across all cells.
One may filter for private entries before taking this sum. -/
theorem owned_sum (sites : List S) (owner : S → Fin C) (values : S → List A) :
    (∑ c : Fin C, ((owned c owner sites).flatMap values).length) = (sites.flatMap values).length := by
  induction sites with
  | nil => simp [owned]
  | cons a sites ih =>
    have step (c : Fin C) : ((owned c owner (a::sites)).flatMap values).length =
        (if c=owner a then (values a).length else 0) + ((owned c owner sites).flatMap values).length := by
      by_cases h : c=owner a <;> simp [owned,h,Eq.comm (a:=owner a)]
    simp only [step,Finset.sum_add_distrib,ih,List.flatMap_cons,List.length_append]
    simp

/-- All merged one-copy box counts sum to the number of actual static boxes. -/
theorem Directory.box_sum (D : Directory S Orig C) :
    (∑ c : Fin C, (D.cellBoxes c).length) = (D.sites.flatMap D.boxes).length :=
  owned_sum ..

/-- Sum of just the opaque source boxes, for the one-copy original transmission charge. -/
theorem Directory.private_sum (D : Directory S Orig C) :
    (∑ c : Fin C, ((D.cellBoxes c).filterMap Sum.getRight?).length) =
      (D.sites.flatMap fun s => (D.boxes s).filterMap Sum.getRight?).length := by
  simpa only [Directory.cellBoxes,List.filterMap_flatMap] using
    owned_sum D.sites D.owner (fun s => (D.boxes s).filterMap Sum.getRight?)

end CellPacketGeometry.SiteWords

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet
variable {s C p d : ℕ} {E I Orig : Type}

/-- The sum of the true per-cell public word counts is bounded by the actual first
sort capacity; restricting to any one team's cells only reduces the sum. -/
theorem Template.public_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+T.atoms.length+C ≤ 2^p) (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, ((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap
      Source.Part.publicBuffer).length) ≤ 2^p := by
  intro D
  have all := D.public_sum
  have shape : D.words.length = T.atoms.length := by
    simpa only [List.length_map] using (congrArg List.length (T.atoms_eval owner args fields)).symm
  exact (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans (all.le.trans (shape.le.trans (by omega)))

/-- The number of emitted header, box, and reserved tail descriptors, before grouping. -/
theorem Template.chunkLabels_length (T : Template E I Orig s C) :
    T.chunkLabels.length = 5*C+((List.finRange s).flatMap T.boxes).length := by
  simp [Template.chunkLabels,List.length_flatMap,Nat.mul_comm]
  omega

/-- The subset of cells owned by one team pays at most the true global directory
size, including the three spare triples for its supplemental record prepass. -/
theorem Template.descriptors_sum_le (T : Template E I Orig s C) (owner : Fin s → Fin C) (args : E → ℕ)
    (fields : Fin s → I → ℕ) (fit : C+(Schema.coords T.chunkLabels.length).length+C ≤ 2^d)
    (cells : Finset (Fin C)) :
    let D := T.directory owner args fields
    (∑ c ∈ cells, 3*((Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3)) ≤ 2^d := by
  intro D
  have n (c : Fin C) : (Source.plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).length+3 =
      5+(D.cellBoxes c).length := by simp [Source.plan]; omega
  have sum : (∑ c : Fin C, 3*(5+(D.cellBoxes c).length)) = 3*T.chunkLabels.length := by
    rw [← Finset.mul_sum,Finset.sum_add_distrib,D.box_sum,T.chunkLabels_length]
    simp [D,Template.directory,Nat.mul_comm]
  simp only [n]
  apply (Finset.sum_le_sum_of_subset (Finset.subset_univ cells)).trans
  rw [sum]
  have len : (Schema.coords T.chunkLabels.length).length = 3*T.chunkLabels.length := by
    simp [Schema.coords,List.length_flatMap,Nat.mul_comm]
  omega

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end
