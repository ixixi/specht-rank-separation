module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0255
public import OAI.Computability.BorderVNP.PlaneProof.S0309
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0234

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSpecializedSiteEpoch

/-! # Cross-field replay at the site epoch boundary

The reference execution supplies the geodesic equality subdivisions, the
chosen histories, and their final integral site routes. The specialized
crossing entries and independent leaf tags determine the tensors on those
very layouts. In particular the field of interpretation may be selected
after the geometric constants and program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.SiteRoutes

open Shortening Crossing

/-- Install arbitrary tables of another scalar type on a site pack. All integral
site labels, active cables, allowed moves and endpoint alignments are preserved. -/
def withTables {D d : ℕ} {I P R S : Type*} [Fintype I] {bits : P → ℕ}
    {p : Pack D P bits R} {L : ℝ} (r : SiteRoutes p I d L) (t : p.layout.Tables S) :
    SiteRoutes (⟨p.layout,t⟩ : Pack D P bits S) I d L where
  origin := r.origin
  active := r.active
  step := r.step
  aligned := r.aligned

end Cover.SiteRoutes

namespace Diagonal.CellEntries.CrossSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing Catalog
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m rounds k : ℕ} [NeZero D] {K E Team Param Gadget P : Type} [Field K] [Field E]
    [Fintype Team] [Fintype Param] [Fintype P] {exp : ℕ} {bits : P → ℕ} {e : PaidIdentity K D m}
    {h H ν : ℝ} {path : StagePath rounds e (Cube D) h H ν} {C : Fin rounds → ℕ}
    {last high : ℕ} {hk : 0 < k} {machine : SiteMachine path C last high hk P bits}
    {low : ℕ} {L weight error A Cout : ℝ} {cap : ℕ} {hh : 0 < h}
    {input : Fin (k^rounds) → Pack D P bits K} {route : ∀ i, SiteRoutes (input i) (Cube D) high L}
    (run : SiteExecution (low := low) machine hh input route weight error A Cout cap)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The complete specialized tagged summand on the exact chosen site histogram,
including the given input subdivision and row-major flattening of external bits. -/
noncomputable def term (j : Fin run.expansion.terms) :
    Tracked (Fin (k^rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  Replay.specializedTerminal machine.F (SiteReplay.storage machine) y hy pos run.flat
    (fun i => SiteReplay.installed run i (t i)) (run.enum j)

/-- Each supplied tuple of external bits gives the same formal parameter polynomial
after summing all reference histograms, in the field of the chosen specialization. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun p : Fin (k^rounds) × P => bits p.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((term run y hy pos t j).valued values).tensor x := by
  let leaf := fun i => SiteReplay.installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (SiteReplay.installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  refine (Replay.specializedTerminal_sum machine.F (SiteReplay.storage machine) y hy pos values
    lookup run.flat leaf x).trans ?_
  exact (run.enum.sum_comp (fun q => ((Replay.specializedTerminal machine.F (SiteReplay.storage machine)
    y hy pos run.flat leaf q).valued values).tensor x)).symm

variable (values : Gadget → E)

/-- The true original site routing on the interpreted independent leaf entries. -/
noncomputable def inputRoutes (i : Fin (k ^ rounds)) :
    SiteRoutes ((t i).valued values) (Cube D) high L :=
  (route i).withTables ((t i).valued values).table

/-- The same final flattening and site rounding on the specialized summand. -/
noncomputable def outputRoutes (j : Fin run.expansion.terms) :
    SiteRoutes ((term run y hy pos t j).valued values) (Cube D) low L :=
  (run.expansion.routes j).withTables ((term run y hy pos t j).valued values).table

/-- Both final geometric measurements apply on the exact same public histories.
The transported routes give the reference rounding's charged width and incidence
concentration, with its original individual upper bounds. -/
theorem output_measurements (j : Fin run.expansion.terms) :
    let r := outputRoutes run y hy pos t values j
    let shadow := machine.F.terminal run.flat (run.enum j)
    r.nonlocalWidth = (run.expansion.routes j).nonlocalWidth ∧
      r.incidenceConcentration = (run.expansion.routes j).incidenceConcentration ∧
      r.nonlocalWidth ≤ A * shadow.length ∧ r.incidenceConcentration ≤ Cout * shadow.concentration :=
  ⟨rfl,rfl,(run.out (run.enum j)).width_le,(run.out (run.enum j)).concentration_le⟩

/-- Equation (6.1) on the actual reference routing and the actual tagged output,
without changing the selected depth, threshold, histograms or constants. -/
theorem potential_bound (j : Fin run.expansion.terms) :
    (outputRoutes run y hy pos t values j).potential weight / (k : ℝ)^rounds ≤
      maximumLeaf hk id (fun i => (inputRoutes (route := route) t values i).potential weight) / 2 +
        error * Fintype.card (Cube D → Deck (high+1)) := run.expansion.bound j

/-- Every specified input record follows the original true histogram into the
specialized flat output. Both descriptor and expanded counting modes retain
the same uniform per-tile bound, for arbitrary input metadata. -/
theorem records_bound (hdepth : path.depths last high 0 = high)
    (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i u, localRecords ((t i).valued values).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove high ((inputRoutes (route := route) t values i).origin v) = u) ≤ M) :
    ∀ (j : Fin run.expansion.terms) u,
      1 + localRecords ((term run y hy pos t j).valued values).layout ex
        (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
        (fun v => reduceMove low ((outputRoutes run y hy pos t values j).origin v) = u) ≤
        epochRecordFactor (Cube D) L h (fun i => C i*k) cap * (1+M) :=
  run.expansionRecords_bound hdepth fields ex M hm

end Diagonal.CellEntries.CrossSiteReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedSiteExecution

/-!
# Site executions on states retaining every public pin

The placement of a state is a projection of the stored public data. The
stage may examine all those data when choosing rows and motions. This
execution therefore uses the histogram of the actual program with its
complete state, even when two different pin arrays have identical geometry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Epoch Epoch.Round Cover Cover.Frame Shortening Packing Catalog Adaptive
open scoped Classical Topology BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}
    (S : SiteSchedule e) (d : ℕ)

namespace SiteSchedule

/-- The absolute starting level and every source cutoff permit the actual
compiled preparation. -/
def FitsLevels : Prop :=
  S.level d 0 = S.high d ∧ ∀ i : Fin S.rounds, (S.source.pattern i).floor ≤ S.level d (i.val+1)

/-- The input subdivision, with its original routes, values and potentials,
is available for any choice of incoming public site networks. -/
def HasLeaves : Prop :=
  ∀ {P : Type} {bits : P → ℕ} (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
    (route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget),
    ∃ f : Fin (S.fanIn^S.rounds) → S.State d P bits 0,
    ∃ init : ∀ i, InitialSites (f i).val S.budget S.radius_pos,
      (∀ i, (init i).pack = input i) ∧ (∀ i, (init i).routes.potential S.weight = (route i).potential S.weight) ∧
      ∀ i, HEq (init i).routes (route i)

/-- The complete data of any public state are accessible to the program,
whose geometry is read through this projection. -/
abbrev GeometricView (P : Type) (bits : P → ℕ) (states : ℕ → Type u) :=
  ∀ j, states j → PlacedPack D (Port S.fanIn P j) (width bits S.fanIn j) K (Cube D) (S.level d j)

/-- The normalized program whose branching depends on the actual enriched
child data and saves its corresponding state on each individual branch. -/
abbrev EnrichedProgram {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    (view : S.GeometricView d P bits states) := Program (B := fun i => (S.source.pattern i).bins.Bin) e view

variable {S d} {P : Type} {bits : P → ℕ} {states : ℕ → Type u}
    {view : S.GeometricView d P bits states} (F : S.EnrichedProgram d view)
    (flat : Fin (S.fanIn^S.rounds) → states 0)
    (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
    (σ : F.Hist flat → Cube D → Fin S.motions)

/-- The final sites at the prescribed motion, with exact retained addresses,
charged slots, integral moves, potential and free-label tensor. -/
structure EnrichedOutput [Fintype P] where
  /-- Routes assigned to each actual enriched terminal state. -/
  out : ∀ i, SiteOutput (F.terminal flat i) (d+1) S.budget S.finalWidth S.finalConcentration S.finalCap
  origins : ∀ i v, reduceMove (d+1) ((out i).routes.origin v) =
    productAddress (d+1) (S.terminalMove (F.terminal flat i) (σ i) v)
  charges : ∀ i c, (out i).routes.active c ↔
    let p := F.terminal flat i
    p.active c ∧ productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.src c)) ≠
      productAddress (d+1) (S.terminalMove p (σ i) (p.pack.layout.dst c))
  first : ∀ i, (out i).routes.FirstAligned
  bound : ∀ i, (out i).routes.potential S.weight / (S.fanIn : ℝ)^S.rounds ≤
    maximumLeaf S.positiveFanIn id (fun j => (initial j).routes.potential S.weight)/2 +
      S.error*Fintype.card (Cube D → Deck (S.high d+1))
  tensor : ∀ x, (parallelPacks (fun j => (initial j).pack)).tensor x =
    ∑ i : F.Hist flat, (flattenPack S.rounds (F.terminal flat i).pack).tensor x

/-- The same fixed calibration works for every richer representation whose
actual stages satisfy the physical measurements and whose public saves
use their actual cable directories. -/
def RunsEnriched (S : SiteSchedule e) (d : ℕ) : Prop :=
  ∀ {P : Type} [Fintype P] {bits : P → ℕ} {states : ℕ → Type u} (view : S.GeometricView d P bits states)
    (F : S.EnrichedProgram d view),
    (∀ a, PlacedAt (S.source.catalog S.rounds) S.radius (view S.rounds a)) →
    (∀ i c, Nonempty (Stage.Measurements (F.stage i c) S.positiveFanIn S.saving S.tolerance
      (S.source.pattern i).mean (S.source.pattern i).motion)) →
    F.SaveNames →
    ∀ (flat : Fin (S.fanIn^S.rounds) → states 0) (initial : ∀ i, InitialSites (view 0 (flat i)) S.budget S.radius_pos)
      (σ : F.Hist flat → Cube D → Fin S.motions), (∀ i, S.Minimizes (F.terminal flat i) (σ i)) →
      Nonempty (EnrichedOutput F flat initial σ)

end SiteSchedule
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRoundDenseExecutionRecords

/-!
# Record certificates on the actual publicly normalized site execution

The fixed source path contributes the record factor of each selected dense
physical stage. The machine contributes the concrete destination numbering
of each true histogram. Both per-tile assertions are evaluated on those
same physical states, with the original leaf records supplied independently
at each occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open BorderVNP.Cover BorderVNP.Crossing BorderVNP.Shortening BorderVNP.Epoch BorderVNP.Epoch.Round
open BorderVNP.Shortening.Adaptive
open scoped Classical BorderVNP.Epoch.Cube

attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m}

namespace SiteSchedule

/-- Uniform per-tile record multiplier fixed before the layout, level, field entries or ordinal. -/
noncomputable def recordFactor (S : SiteSchedule e) :=
  epochRecordFactor (Cube D) S.budget S.radius (fun i => (S.source.pattern i).record*S.fanIn) S.finalCap

/-- The input stage occupies exactly the prescribed higher congruence level. -/
theorem start_level (S : SiteSchedule e) (d : ℕ) : S.level d 0 = S.high d := by
  let w := fun i => (S.source.pattern i).word
  change Levels.level w (S.high d-S.drop) S.last 0 = _
  rw [Levels.start]
  change S.high d-S.drop+S.drop = S.high d
  unfold high
  omega

end SiteSchedule

namespace SiteExecution

variable {S : SiteSchedule e} {d : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {Mch : SiteMachine S d P bits}
  {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : SiteExecution S Mch input route)

/-- The original input record maps on the actual site network passed to the subdivision. -/
def inputFields (fields : ∀ i, RecordData (input i).layout) (i : Fin (S.fanIn^S.rounds)) :
    RecordData (run.initialSites i).pack.layout :=
  cast (congrArg (fun p : Pack D P bits K => RecordData p.layout) (run.originalPack i).symm) (fields i)

/-- The real record maps installed on the ordinary flat network of this original histogram ordinal. -/
noncomputable def recordFields (fields : ∀ i, RecordData (input i).layout) (q : Mch.F.Hist run.flat) :
    RecordData (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout :=
  let r := Mch.F.siteRecords Mch.saveNames run.flat run.initialSites (run.inputFields fields) q
  ⟨r.prior,r.payload⟩

/-- Transfer the stated original per-tile cap through the actual starting route equality. -/
theorem inputFields_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ i t, @localRecords D (Port S.fanIn P 0) (portFintype (P := P)) (width bits S.fanIn 0)
      (run.initialSites i).pack.layout ex (run.inputFields fields i).prior (run.inputFields fields i).payload
      (fun v => reduceMove (S.level d 0) ((run.initialSites i).routes.origin v) = t) ≤ M := by
  intro i
  exact RecordData.transfer_site_cap (S.start_level d) (run.originalPack i) (run.originalRoutes i) (fields i) ex M
    (fun t => by
      have heq : (portFintype (P := P) (k := S.fanIn) (b := 0) : Fintype P) = ‹Fintype P› := Subsingleton.elim _ _
      change @localRecords D P (portFintype (P := P) (k := S.fanIn) (b := 0)) bits (input i).layout ex
        (fields i).prior (fields i).payload (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M
      rw [heq]; exact hm i t)

/-- Uniform terminal bound on the installed public and expanded fields of the same flat
summands as the exact normalized tensor expansion. -/
theorem recordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (q : Mch.F.Hist run.flat) t, 1+localRecords (flattenPack S.rounds (Mch.F.terminal run.flat q).pack).layout ex
      (run.recordFields fields q).prior (run.recordFields fields q).payload
      (fun v => reduceMove (d+1) ((run.out q).routes.flatten.origin v) = t) ≤ S.recordFactor*(1+M) := by
  intro q t
  exact Mch.F.siteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) q (run.out q) t

/-- The retained fields on the ordinary external-slot layout at the execution's own
enumerated public summand number. -/
noncomputable def expansionRecords (fields : ∀ i, RecordData (input i).layout) (j : Fin run.expansion.terms) :
    RecordData (run.expansion.pack j).layout := run.recordFields fields (run.enum j)

/-- Both record modes obey the fixed multiplier on the same finite enumeration of the
ordinary site packs that appears in the execution's tensor identity. -/
theorem expansionRecords_bound (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M) :
    ∀ (j : Fin run.expansion.terms) t, 1+localRecords (run.expansion.pack j).layout ex
      (run.expansionRecords fields j).prior (run.expansionRecords fields j).payload
      (fun v => reduceMove (d+1) ((run.expansion.routes j).origin v) = t) ≤ S.recordFactor*(1+M) :=
  fun j => run.recordCertificate fields ex M hm (run.enum j)

/-- The same cap throughout every original normalized physical subtree, counting the
actual records installed by its selected cuts and second row numberings. -/
theorem intermediateRecordCertificate (fields : ∀ i, RecordData (input i).layout) (ex : Bool) (M : ℕ)
    (hm : ∀ i t, localRecords (input i).layout ex (fields i).prior (fields i).payload
      (fun v => reduceMove (S.high d) ((route i).origin v) = t) ≤ M)
    (n : ℕ) (hn : n ≤ S.rounds) (pick : Fin (S.fanIn^n) → Fin (S.fanIn^S.rounds))
    (q : Mch.F.FlatHist n hn (run.flat ∘ pick)) :
    RecordsWithin (Mch.F.flatPack n hn (run.flat ∘ pick) q)
      (Mch.F.replayRecords Mch.saveNames n hn (run.flat ∘ pick)
        (fun i => (run.initialSites (pick i)).installedData (run.inputFields fields (pick i))) q) ex
      (S.recordFactor*(1+M)) :=
  Mch.F.intermediateSiteRecords_bound Mch.saveNames (fun i => (S.source.pattern i).record) Mch.records S.finalCap
    run.flat run.initialSites (run.inputFields fields) ex M (run.inputFields_bound fields ex M hm) n hn pick q

end SiteExecution
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankInheritedDenseReplay

/-! # Cumulative bank records on normalized physical histories

Each saved histogram carries the bank fields from its selected dense sewing step.
The destination cable ordering preserves their tile counts. Replaying the child
ordinals of a flat history thus gives bounds for the public and expanded records
on its actual stored pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Program

open BorderVNP.Crossing BorderVNP.Cover BorderVNP.Epoch BorderVNP.Epoch.Round BorderVNP.Packing
open BorderVNP.Shortening BorderVNP.Shortening.Adaptive InheritedBank Finset
open scoped Classical

attribute [local instance] portFintype

variable {D m k b : ℕ} [NeZero D] {K : Type*} [Field K] {I P : Type} [Fintype I] [Fintype P] {bits : P → ℕ}
    {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {e : PaidIdentity K D m} {view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K I (depth j)}
    (F : Program (B := B) e view)

/-- Store the selected histogram's cumulative bank fields under its second dense row ordering. -/
noncomputable def saveBankData (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) :
    RecordData (view (i.val+1) (F.advance i c q)).pack.layout :=
  let sewn := (F.stage i c).bankRecordData e q data
  transferData (S.stored i c q).symm ⟨sewn.prior, sewn.payload⟩

set_option maxHeartbeats 2000000 in
/-- The destination cable ordering preserves the cumulative bound on every tile. -/
theorem savedBankData_within (S : F.SaveNames) (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (data : ∀ j, RecordData (view i.val (c j)).pack.layout) (ex : Bool) {T C : ℕ}
    (hT : 0 < T) (cert : (F.stage i c).RecordFactor e C)
    (old : ∀ j, RecordsWithin (view i.val (c j)) (data j) ex T) :
    RecordsWithin (view (i.val+1) (F.advance i c q)) (F.saveBankData S i c q data) ex (loadMultiplier e*C*k*T) := by
  let result := (F.stage i c).result e q
  let sewn := (F.stage i c).bankRecordData e q data
  have cap := (F.stage i c).bankRecordData_within e q data cert ex T hT old
  let tested (f : Fintype (Fin k × Port k P i.val)) :=
    @RecordsWithin D _ _ _ f _ _ _ result sewn ex (loadMultiplier e*C*k*T)
  have raw := (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := k) (b := i.val+1))
    (instFintypeProd (Fin k) (Port k P i.val)))).mpr cap
  apply (recordsWithin_transfer _ _ _ _).mpr
  intro t
  have sorted := @Names.localRecords_denseLayout D (S.capacity i c q) (Port k P (i.val+1)) (width bits k (i.val+1))
    result.pack.layout (S.number i c q) portFintype ex sewn.prior sewn.payload
    (fun v => productAddress (depth (i.val+1)) (result.site v) = t)
  exact (congrArg (1+·) sorted).le.trans (raw t)

set_option maxHeartbeats 2000000 in
/-- Follow the original child ordinals, sew their bank fields, and save at the selected destination rows. -/
noncomputable def replayBankRecords (S : F.SaveNames) :
    ∀ (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0)
      (_fields : ∀ i, RecordData (view 0 (flat i)).pack.layout) (q : F.FlatHist n hn flat),
      RecordData (F.flatPack n hn flat q).pack.layout
  | 0, _, _, fields, _ => fields 0
  | n+1, hn, flat, fields, q => by
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    exact F.saveBankData S i c q.2 data

set_option maxHeartbeats 2000000 in
/-- Per-tile cap for the cumulative bank fields of every attained dense histogram. -/
theorem replayBankRecords_bound (S : F.SaveNames) (C : Fin b → ℕ)
    (cert : ∀ i c, (F.stage i c).RecordFactor e (C i)) (ex : Bool) (T : ℕ) (hT : 0 < T)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (fields : ∀ i, RecordData (view 0 (flat i)).pack.layout)
    (old : ∀ i, RecordsWithin (view 0 (flat i)) (fields i) ex T) (q : F.FlatHist n hn flat) :
    RecordsWithin (F.flatPack n hn flat q) (F.replayBankRecords S n hn flat fields q) ex
      ((1+∑ i, loadMultiplier e*C i*k)^n*T) := by
  induction n with
  | zero =>
    rw [pow_zero, one_mul, replayBankRecords]
    exact old 0
  | succ n ih =>
    let i : Fin b := ⟨n, by omega⟩
    let sub (j : Fin k) (x : Fin (k^n)) := flat (copyIndex k n (j,x))
    let c (j : Fin k) := (F.system.layer n).state
      ((F.system.histories n (by omega) (leavesEquiv k _ n (sub j))).term (q.1 j))
    let data (j : Fin k) := F.replayBankRecords S n (by omega) (sub j)
      (fun x => fields (copyIndex k n (j,x))) (q.1 j)
    let factor := 1+∑ i, loadMultiplier e*C i*k
    have child (j : Fin k) : RecordsWithin (view n (c j)) (data j) ex (factor^n*T) :=
      ih (by omega) (sub j) (fun x => fields (copyIndex k n (j,x))) (fun x => old _) (q.1 j)
    have pos : 0 < factor^n*T := Nat.mul_pos (pow_pos (Nat.add_pos_left (by decide : 0 < 1) _) _) hT
    have saved := F.savedBankData_within S i c q.2 data ex pos (cert i c) child
    have stage_le : loadMultiplier e*C i*k ≤ factor :=
      (single_le_sum (f := fun j => loadMultiplier e*C j*k) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans
        (Nat.le_add_left _ _)
    intro t
    apply (saved t).trans
    exact (Nat.mul_le_mul_right (factor^n*T) stage_le).trans_eq (by dsimp only [factor]; ring)

end PackedHistoryCircuit.Normalized.Program

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSiteRecords

/-! # Retained records of each selected outer profile history

The metadata on every original site survives input subdivision. Each actual
inner replacement and final site rounding transports those records and
introduces its own new public descriptors and private payload. The same
physical output and metadata work for both counting modes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
attribute [local instance] portFintype

variable {D : ℕ} {K : Type*} [Field K]

/-- A bound on one plus the exact local record count at every site of a
physically routed pack. -/
def SiteCap {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I d L) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) := ∀ tile, 1 + localRecords p.layout ex fields.prior fields.payload
      (fun v => reduceMove d (r.origin v) = tile) ≤ B

omit [Field K] in
private theorem cap_reindex {P I : Type} [Fintype P] [Fintype I] {bits : P → ℕ} {a d : ℕ} {L : ℝ}
    {p : Pack D P bits K} (r : SiteRoutes p I a L) (eq : a = d) (fields : RecordData p.layout)
    (ex : Bool) (B : ℕ) :
    SiteCap (reindexRoutes eq r) fields ex B ↔ SiteCap r fields ex B := by cases eq; rfl

namespace Factory

variable (F : Factory D K) {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}

/-- The actual additional metadata on the physical outputs of this particular
tuple, carrying both local bounds for exactly those chosen fields. -/
structure RecordStep {t : ℕ} (child : Fin F.fan → F.State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout)
    (outputs : ProfileSum (F.State bits start (t+1))) (C : ℕ) where
  /-- Retained fields on every physical output box. -/
  fields : ∀ j, RecordData (outputs.term j).pack.layout
  /-- The single physical record multiplier applies at all tiles in both modes. -/
  bound : ∀ (ex : Bool) (B : ℕ), (∀ i, SiteCap (child i).route (data i) ex B) →
    ∀ j, SiteCap (outputs.term j).route (fields j) ex (C*B)

variable (deep : F.floor + 1 + F.drop*T ≤ start) {C : ℕ}
variable (extend : ∀ t (child : Fin F.fan → F.State bits start t) (data : ∀ i, RecordData (child i).pack.layout),
  F.RecordStep child data (F.epoch deep t child) C)
variable (bottom : F.State bits start 0) (base : RecordData bottom.pack.layout)

/-- Traverse the selected child tuple and use its own parent's physical
record transfer. The resulting fields refer to precisely that final pack. -/
noncomputable def historyRecords : (t : ℕ) → (j : (F.histories deep bottom t).Index) →
    RecordData ((F.histories deep bottom t).term j).pack.layout
  | 0, _ => base
  | t+1, j => (extend t (fun i => (F.histories deep bottom t).term (j.1 i))
      (fun i => historyRecords t (j.1 i))).fields j.2

/-- A true selected history transports the initial tile cap through all
physical epochs with the same fixed per-epoch factor. -/
theorem historyRecords_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : (F.histories deep bottom t).Index) :
    SiteCap ((F.histories deep bottom t).term j).route (F.historyRecords deep extend bottom base t j) ex (C^t*B) := by
  induction t with
  | zero => simpa [historyRecords,histories,packHistory] using hbase
  | succ t ih =>
    let child := fun i => (F.histories deep bottom t).term (j.1 i)
    let data := fun i => F.historyRecords deep extend bottom base t (j.1 i)
    have h := (extend t child data).bound ex (C^t*B) (fun i => ih (j.1 i)) j.2
    rw [pow_succ',Nat.mul_assoc]
    unfold historyRecords
    exact h

end Factory

namespace ExecutedRecords

variable [NeZero D] {m : ℕ} {e : PaidIdentity K D m} (S : SiteSchedule e)
variable (machine : ∀ d ≥ S.floor, ∀ (P : Type) [Fintype P] (bits : P → ℕ), S.Machine d P bits)
variable (run : ∀ d (hd : d ≥ S.floor) (P : Type) [Fintype P] (bits : P → ℕ)
  (input : Fin (S.fanIn^S.rounds) → Pack D P bits K)
  (route : ∀ i, SiteRoutes (input i) (Cube D) (S.inputLevel d) S.budget), S.Execution (machine d hd P bits) input route)
variable {P : Type} [Fintype P] {bits : P → ℕ} {start T : ℕ}
variable (deep : S.floor + 1 + S.drop*T ≤ start)

set_option maxHeartbeats 1200000 in
/-- Instantiate every outer-node metadata transfer with the subdivision,
retained sewing fields, final rounding and port flattening of its genuine
site execution. -/
noncomputable def recordStep (t : ℕ) (child : Fin (S.fanIn^S.rounds) → (Factory.ofSchedule S machine run).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofSchedule S machine run).RecordStep child data
      ((Factory.ofSchedule S machine run).epoch deep t child) S.recordFactor := by
  let F := Factory.ofSchedule S machine run
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let low := F.depth start (t+1) - 1
    let hd := (F.levels deep ht).1
    let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := run low hd _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hc' (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hc' ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := S.recordCertificate actual data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hc' i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

end ExecutedRecords
end Packing.PhysicalEpochs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportDriver

/-! # Traversing the actual compact owned cells and their retained bottom bundles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyOperandArray

/-- Read one word of the public control structure reached through frame slot 92. -/
def readControl (dst : Reg) (n : Fin 256) : Code := .block [.constant 60 n,
  .binary .add 60 2 60,.load dst 60]

/-- Physical layout and initial output cursors, before visiting the first owned cell. -/
def prepareSetup : Code := .block [readFrame 2 60 61 92,readControl 0 17,
  readFrame 1 60 61 90,.constant 60 6,.binary .mul 1 1 60,.binary .add 1 0 1,
  readControl 3 19,readFrame 9 60 61 95,readControl 10 27,readControl 11 22,readFrame 12 60 61 81,
  readControl 17 23,readControl 23 24,.binary .add 23 17 23,
  readControl 20 25,readFrame 30 60 61 44,readControl 31 26,.constant 32 0]

/-- Load a scalar from the current row and advance its public cursor by one word. -/
def consume (cursor dst : Reg) : Code := .block [.load dst cursor,.binary .add cursor cursor 63]

/-- Read the independently prepared six-word owned-cell header. The canonical count
region precedes all weighted use flags, and the private and external cursors differ
by the private assignment prefix. -/
def enterCell : Code := .block [.constant 63 1,.constant 60 6,consume 0 7,
  consume 0 22,consume 0 4,consume 0 15,consume 0 5,consume 0 6,
  .binary .add 24 15 4,.binary .mul 61 10 11,.binary .add 24 24 61,
  .binary .add 22 22 4,.copy 4 22,.binary .mul 5 5 60,.binary .add 5 3 5,
  .binary .mul 6 6 60,.binary .add 6 3 6,readControl 28 12,readControl 61 13,
  .binary .mul 61 7 61,.binary .add 28 28 61,.copy 8 28,.constant 29 0,.constant 21 0]

/-- The six public fields contain an actual delivered source address, clone count,
bottom lane base/stride/capacity, and beginning of the staged lanes. -/
def enterBundle : Code := .block [.constant 63 1,consume 5 16,consume 5 21,consume 5 25,
  consume 5 26,consume 5 27,consume 5 19,.binary .add 16 16 23]

/-- Preserve the packed metadata of every processed bundle until the tally materializer
has performed all its indirect reads. -/
def advancePacked : Code := .block [.load 60 20,.constant 61 3,.binary .mul 60 60 61,
  .constant 61 1,.binary .add 60 60 61,.binary .add 20 20 60]

/-- Decode the delivered positions, write the private checker bindings and the actual
use operands, then reserve the packed fields for their later indirect reads. -/
def bundleKernel : Code := .block [.seq TallySidecar.decode Packing.BottomReports.Writer.program,
  writer .unary,advancePacked]

/-- Read one retained bottom bundle and compile its supplemental records. -/
def bundleReports : Code := .seq enterBundle bundleKernel

/-- Install the true supplement row/word counts and compact tail width for this cell.
Restore the bit cursor to the start of the count-and-use region for the one guess pass. -/
def publishCell : Code := .block [.constant 63 1,readControl 60 14,.constant 61 2,
  .binary .mul 61 61 7,.binary .add 60 60 61,.store 60 29,.binary .add 60 60 63,
  .binary .sub 61 28 8,.store 60 61,.binary .sub 18 22 4,readControl 60 7,
  .binary .add 60 60 7,.store 60 18,.copy 22 4]

/-- Emit the count descriptors and all original-bundle bindings, before sampling the report tail. -/
def cellPrefix : Code := .block [enterCell,writer .count,.whileLt 5 6 bundleReports]

/-- Zero-bundle cells still contain all their genuine gadget count fields. -/
def cellReports : Code := .seq cellPrefix (.seq publishCell guessReports)

/-- The entire native preparation runs before typed task construction and all private calls. -/
def prepareCellReports : Code := .block [prepareSetup,.whileLt 0 1 cellReports,writeFrame 32 60 61 35]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlGather

/-! # Exact row fields for the pre-sidecar native scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM TypedTaskBuilder

/-- Physical register values produced at the current global cell. -/
structure Layout.Gathered (l : Layout) (mem : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The low immutable registers and cursors. -/
  ready : l.Ready i j z
  /-- Team owning the actual cell. -/
  owner : z.reg 21=l.owner mem i
  /-- Live original-bundle scan row. -/
  six : [22,23,24,25,26,27].map z.reg=l.rowSix mem i
  /-- Supplemental packet writer row. -/
  four : [28,29,30,31].map z.reg=l.rowFour i

set_option maxHeartbeats 1200000 in
/-- Each physical field comes from the declared memory or its fixed scalar offset. -/
theorem gather_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (mem : ℕ → ℕ) (fit : l.Room w) (i j : ℕ) (hi : i < l.cells)
    (ready : l.Ready i j (.ofWords s m)) (read : ∀ a, l.inputs i a → readings m a=mem a) :
    BoundedRun pub mac gather s m gather.slots (fun z => l.Gathered mem i j z ∧ z.mem=readings m) := by
  let z := NatState.ofWords s m
  have hr := ready
  unfold Layout.Ready at hr
  have safe : gather.fixedSafe w (readings pub) z := by
    change gather.fixedSafe w (readings pub) (.ofWords s m)
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue]
    have := fit.fields; have := fit.input
    have := Nat.mul_le_mul_left l.stride hi.le
    omega
  apply (gather.runFixed pub mac s m safe).mono le_rfl
  rintro t rfl
  have regs (r : Reg) (h : r.val < 20) : readings s r=l.regValue i j r := ready r h
  have h1 := read _ (.inl rfl)
  have h2 := read _ (.inr (.inl rfl))
  have h3 := read _ (.inr (.inr (.inl rfl)))
  have h4 := read _ (.inr (.inr (.inr (.inl rfl))))
  have h5 := read _ (.inr (.inr (.inr (.inr (.inl rfl)))))
  have h6 := read _ (.inr (.inr (.inr (.inr (.inr rfl)))))
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather (readings pub) z (by decide) r h).trans (ready r h),?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    regs,Layout.regValue,Layout.rowSix,Layout.rowFour,TypedTaskBuilder.Layout.owner,NatState.ofWords,h1,h2,h3,h4,h5,h6]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlMemory

/-! # Physical contents of the compact six- and four-word tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open TypedTaskBuilder VPVNP.BurstRAM CellPacket

variable (l : Layout) (mem : ℕ → ℕ)

private theorem lenSix (i : ℕ) : (l.rowSix mem i).length=6 := rfl
private theorem lenFour (i : ℕ) : (l.rowFour i).length=4 := rfl

/-- Physical input data survive all the compact header stores. -/
theorem image_outside {i a : ℕ} (hi : i ≤ l.cells) (ha : ¬l.outputs a) : l.image mem i a=mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have idx := l.before_le mem c
    have hc : c < l.cells := by omega
    have f : a < l.four ∨ l.four+4*l.cells ≤ a := by by_contra! hn; exact ha (.inl hn)
    have s : a < l.six ∨ l.six+6*l.cells ≤ a := by by_contra! hn; exact ha (.inr (.inl hn))
    rw [Layout.image]; split
    · rw [putNat_outside _ _ _ _ (by rw [lenFour]; omega),putNat_outside _ _ _ _ (by rw [lenSix]; omega)]
      exact ih (by omega)
    · exact ih (by omega)

variable {w : ℕ} (fit : l.Room w)
include fit

/-- Both compact records of a processed cell remain at their true owned ordinal. -/
theorem image_rows {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (own : l.owner mem c=l.team) :
    WordsAt (l.image mem i) (l.six+6*l.before mem c) (l.rowSix mem c) ∧
    WordsAt (l.image mem i) (l.four+4*l.before mem c) (l.rowFour c) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have ci := l.before_le mem c
    have ii := l.before_le mem i
    have sep6 (k : Fin (l.rowSix mem c).length) :
        l.six+6*l.before mem c+k.val < l.four+4*l.before mem i ∨
        l.four+4*l.before mem i+(l.rowFour i).length ≤ l.six+6*l.before mem c+k.val := by
      have lim : k.val < 6 := k.isLt
      rw [lenFour]
      rcases fit.outputApart.1 with hh|hh <;> omega
    have sep4 (k : Fin (l.rowFour c).length) :
        l.four+4*l.before mem c+k.val < l.six+6*l.before mem i ∨
        l.six+6*l.before mem i+(l.rowSix mem i).length ≤ l.four+4*l.before mem c+k.val := by
      have lim : k.val < 4 := k.isLt
      rw [lenSix]
      rcases fit.outputApart.1 with hh|hh <;> omega
    by_cases same : c=i
    · subst i
      rw [Layout.image,ite_eq_left own]
      constructor
      · intro k
        rw [putNat_outside _ _ _ _ (sep6 k)]
        exact putNat_read _ _ _ k
      · exact fun k => putNat_read _ _ _ k
    · have lower := l.before_strict mem (show c < i by omega) own
      have ⟨sx,fx⟩ := ih (by omega) (by omega)
      rw [Layout.image]
      split
      · constructor
        · intro k
          have lim : k.val < 6 := k.isLt
          rw [putNat_outside _ _ _ _ (sep6 k),putNat_outside _ _ _ _ (Or.inl (by omega))]
          exact sx k
        · intro k
          have lim : k.val < 4 := k.isLt
          rw [putNat_outside _ _ _ _ (Or.inl (by omega)),putNat_outside _ _ _ _ (sep4 k)]
          exact fx k
      · exact ⟨sx,fx⟩

/-- The published local count addresses exactly both streams, with genuine global ownership.
This includes owned cells whose original-bundle interval is empty. -/
theorem published_rows {j : ℕ} (hj : j < l.before mem l.cells) :
    let c := globalCell l.toLayout mem j
    WordsAt (l.published mem) (l.six+6*j) (l.rowSix mem c) ∧
    WordsAt (l.published mem) (l.four+4*j) (l.rowFour c) := by
  intro c
  obtain ⟨hc,own,rk⟩ := global_spec l.toLayout mem hj
  have ⟨sx,fx⟩ := image_rows l mem fit hc le_rfl own
  change l.before mem c=j at rk
  constructor
  · intro k
    have hh : l.six+6*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.2; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact sx k
  · intro k
    have hh : l.four+4*j+k.val ≠ l.frame+90 := by have := fit.outputApart.2.1; omega
    rw [Layout.published,Function.update_of_ne hh,← rk]
    exact fx k

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellControlSetup

/-! # Load the length-only cell control allocation header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellControlRows

open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0310 (indirect)

private theorem indirectEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
      (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2200000 in
/-- The fixed setup recovers all registers directly from the extended shared frame. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val=l.frame) (f : l.Fields (readings m)) (fit : l.Room w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hf : readings pub 0=l.frame := hp
  obtain ⟨⟨t,c,b,o,eb,lp,mul,ctl⟩,⟨o4,ss,sd,cnt,mg,rp,o6,rg⟩⟩ := f
  have fs (d : Reg) (a : Word 8) (z : NatState) (ha : a.val ≤ 92) :
      (readFrame d 62 63 a).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hf]; have := fit.frame.1; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      readFrame_fixedEval,indirect,addressOpFits,addressOp,NatState.ofWords,hf,o,eb,lp,mul,ctl,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),fs _ _ _ (by decide : (65 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (1 : Word 8).val ≤ 92),fs _ _ _ (by decide : (67 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92)]
    have := fit.frame; have := fit.input
    have hw : 0 < w := by by_contra! h; have := Nat.eq_zero_of_le_zero h; subst w; norm_num at *
    have := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r h
    rcases r with ⟨r,hr⟩; change r < 20 at h
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirectEval,NatState.ofWords,addressOp,Layout.regValue,hf,t,c,b,o,eb,lp,mul,ctl,o4,ss,sd,cnt,mg,rp,o6,rg]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirectEval,NatState.ofWords]

end RoutingISA.CellControlRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskProgram

/-! # End-to-end native execution of the typed cell-task producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The fixed word-RAM table publishes the true compact local task count and every
global owner. Its work is bounded by a fixed number of ordinary ticks per public cell. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac program s m (setup.slots+l.cells*(body.slots+1)+2)
      (fun z => z.mem=l.published (readings m)) := by
  let original := readings m
  let P := fun i (z : NatState) => l.Ready i (l.before original i) z ∧ z.mem=l.image original i
  have runSetup := (setup_run pub mac s m l hp fields room).mono le_rfl (Q := P 0) (fun _ h => h)
  have loop (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.whileLt 18 5 body) u mu (l.cells*(body.slots+1)+1) (P l.cells) := by
    apply run_counted_loop pub mac 18 5 body l.cells body.slots P _ _ 0 (Nat.zero_le _) u mu start
    · intro i z h
      exact ⟨h.1 18 (by decide),h.1 5 (by decide)⟩
    · intro i hi z mz h
      exact body_step l original room pub mac i hi z mz h.1 h.2
  have tail (u : Bank w) (mu : Memory w) (start : P 0 (.ofWords u mu)) :
      BoundedRun pub mac (.seq (.whileLt 18 5 body) (.store 17 19)) u mu (l.cells*(body.slots+1)+1+1)
        (fun z => z.mem=l.published original) := by
    apply (loop u mu start).seq
    rintro v mv ⟨ready,eqmem⟩
    have addr : (.ofWords v mv : NatState).reg 17=l.frame+90 := ready 17 (by decide)
    have len : (.ofWords v mv : NatState).reg 19=l.before original l.cells := ready 19 (by decide)
    apply ((Code.store 17 19).runFixed pub mac v mv trivial).mono le_rfl
    rintro out rfl
    simp only [Code.fixedEval,addr,len,eqmem,Layout.published]
  exact (runSetup.seq tail).mono (by omega) (fun _ h => h)

/-- The machine produces a unique positive, deterministic trace with no private choices
while building the task table. -/
theorem native_program {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (hp : (pub 0).val=l.frame)
    (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    ∃ es t mt, Runs pub mac program s m es t mt ∧ readings mt=l.published (readings m) ∧
      traceCost es ≤ setup.slots+l.cells*(body.slots+1)+2 ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      (∀ bits fs, TeamRAM.execute (program.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs=es ∧ bits=es.map TeamRAM.Event.choices) := by
  obtain ⟨es,t,mt,run,cost,output⟩ := program_run pub mac s m l hp fields room
  refine ⟨es,t,mt,run,output,cost,run.unsigned_events (by decide),?_⟩
  intro bits fs
  rw [Code.execute_iff_runs (by decide : program.withoutAccept=true)]
  constructor
  · rintro ⟨⟨u,mu,r⟩,hbits⟩
    obtain ⟨rfl,_,_⟩ := r.unique_of_deterministic (by decide) run
    exact ⟨rfl,hbits.symm⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,run⟩,rfl⟩

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedNativeValue

/-! # The native cell procedure on the sparse typed source packet

Routine zero now contains the actual finite decoder and compiler, followed by the
bounded-depth generator and signed evaluator. Its clock is measured on the original
sparse directory. The argument table, native choice histories, and signed value
refer to the same shared-memory computation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellMacro CellMacro.Generator CellSparse CellDispatch CompactMachine

/-- The fixed private driver on every raw typed cell input. -/
noncomputable def cellDriver : Fragment IO := CompactPacket.driver CellPrivate.translate 8 3

/-- The cost of the actual typed translator, physical packet read, generator and bytecode. -/
noncomputable def cellClock (w : ℕ) (c : CellInput) : ℕ :=
  2*CompactPacket.allowance w 8 c (CellPrivate.translateClock c.directory c.privateWires)

private theorem translation {w n : ℕ} (c : CellInput) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∃ t, CellPrivate.translate.Runs t (io (Packet.bits c.directory c.privateWires) c.external [])
        (io [] c.external (serialized 8 (c.directory.program c.privateWires))) ∧
      2*CompactPacket.allowance w 8 c t ≤ n^25 := by
  obtain ⟨t,ht,run⟩ := CellPrivate.translate_run c.directory c.privateWires c.external widths
  refine ⟨t,run,?_⟩
  unfold cellClock at clock
  simp only [CompactPacket.allowance_eq] at clock ⊢
  omega

/-- The real sparse packet machine contracts all internal signed choices, including
zero-weight halts, for the actual supplied external wire assignment. -/
theorem cell_value {w n : ℕ} (c : CellInput) (hw : 0 < w) (widths : c.directory.ProfileWidths)
    (clock : cellClock w c ≤ n^25) :
    ∑ o ∈ choices cellDriver n (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)),
      o.2.value = c.weight := by
  obtain ⟨t,run,ht⟩ := translation c widths clock
  exact CompactPacket.typed_cell_sum CellPrivate.translate c.directory c.privateWires c.external hw
    (c.directory.program_fitsDepth _) run ht

/-- Concrete packed-row witness for use by the subsequent weighted continuation
on the live, prepared memory. No abstract translator is supplied to this result. -/
theorem concretePackedRows {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (hw : 0 < w)
    (placed : PlacedRows pub m tasks count n cells) (layout : Allocated w table count tasks)
    (room : ∀ j < count, (tasks j).cell.Room w) (control : ControlLayout pub m tasks count)
    (privateData : ∀ i < (Frame.ofMemory pub m).count, (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    CompactMachine.PackedRows (Frame.ofMemory pub m) (written m tasks count) cellDriver n
      (fun i => Packet.input (cells i).directory (cells i).privateWires (cells i).external)
      (fun i => (cells i).stmt.expand []) :=
  packedRows CellPrivate.translate hw placed layout room control
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)

/-- Native path sum and resource bounds for the team's batch of physically prepared
cell packets, with the real fixed private translator installed in the table. -/
theorem native_team_value {w table count n : ℕ} (pub : Arg → Word w) (s : Bank w) (m : Memory w)
    (tasks : ℕ → Task) (cells : ℕ → CellInput) (routines : TeamOpcode.Macros w 8)
    (frame : (pub 0).val+90 < 2^w) (width : (m ((pub 0).val+30)).val=w)
    (base : (m ((pub 0).val+89)).val=table) (len : (m ((pub 0).val+90)).val=count)
    (space : table+7*count ≤ 2^w) (layout : Allocated w table count tasks)
    (source : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m)
    (room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) (placed : PlacedRows pub m tasks count n cells)
    (directory : (Frame.ofMemory pub m).base+3*(Frame.ofMemory pub m).count ≤ 2^w)
    (privateData : ∀ i < (Frame.ofMemory pub m).count,
      (m ((Frame.ofMemory pub m).address i)).val=(Frame.ofMemory pub m).team →
      (cells i).directory.ProfileWidths ∧ cellClock w (cells i) ≤ n^25) :
    let mac := install cellDriver n routines
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∃ pre t, Runs pub mac entry s m pre t mt ∧
      traceCost pre ≤ loadDirectory.slots+setup.slots+(∑ j ∈ Finset.range count, rowCharge (fun k => (tasks k).cell.cost w) j)+1 ∧
      let paths := CompactBatch.preparedHistories pre f pub mt (choices cellDriver n)
      (∀ bits es, TeamRAM.execute (runCells.program.fetch pub mac) ⟨0,s⟩ m bits = some es ↔
        es ∈ paths ∧ es.map TeamRAM.Event.choices = bits) ∧
      (∀ es ∈ paths, TeamContraction.Within (traceCost pre + (17+7*f.count+4*(f.ownedRows mt 0 f.count).length +
        ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length)) (TeamScales.width n (1/2)) (n^25) es) ∧
      ∑ es ∈ paths, (es.map (TeamRAM.Sign.value ∘ TeamRAM.Event.sign)).prod =
        ((f.ownedRows m 0 f.count).map (fun i => (cells i).weight)).prod := by
  obtain ⟨pre,t,prep,cost,accept,val⟩ := team_sum (d:=8) (h:=3) pub s m tasks cells CellPrivate.translate routines
    frame width base len space layout source room control placed directory
    (fun i _ _ => (cells i).directory.program_fitsDepth _)
    (fun i hi own => translation (cells i) (privateData i hi own).1 (privateData i hi own).2)
  exact ⟨pre,t,prep,cost,accept,prepared_within cellDriver routines placed layout (fun i hi => (room i hi).2) control prep,val⟩

open Filter TeamScales

/-- At one uniform small exponent in the batch scale, the cap and clock hypotheses
for the concrete native routine follow from the stated cell sizes and the measured
running time of its deterministic typed translator. -/
theorem eventually_cell_resources (A B j : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r M E w : ℕ, 1 ≤ r →
      (r:ℝ) ≤ 2^((n:ℝ)^ω) → M ≤ width n (1/5) → E ≤ width n (1/4) → 0 < w → w ≤ n →
      ∀ c : CellInput, c.external.length ≤ E →
      c.directory.StaticBounds A M → c.directory.CompactFields c.privateWires (4*(M+E+1)^3) →
      c.directory.records.length ≤ 4*(M+E+1)^3 → c.directory.reportedCounts.length ≤ 4*(M+E+1)^3 →
      Packet.storedMass c.directory ≤ A*(M+1)^2 →
      (∀ v ∈ Packet.words c.directory c.privateWires, v.size ≤ B*(logWidth r n+1)^j) →
      CellPrivate.translateClock c.directory c.privateWires ≤ B*(M+E+1)^96*(logWidth r n+1)^j →
      (CompactFrame.pack w (Packet.input c.directory c.privateWires c.external)).length ≤ width n (1/2) ∧
      cellClock w c ≤ n^25 := by
  obtain ⟨ω,hω,h⟩ := CompactPacket.eventually_global_clock A B j
  refine ⟨ω,hω,?_⟩
  filter_upwards [h] with n hn
  intro r M E w hr hrω hM hE hw hwn c hExt hStatic hFields hRows hReports hMass hRaw hCost
  exact hn r M E w c.privateWires (CellPrivate.translateClock c.directory c.privateWires) hr hrω hM hE hw hwn
    c.directory c.external hExt hStatic hFields hRows hReports hMass hRaw hCost

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end
