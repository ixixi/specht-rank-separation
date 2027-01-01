module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0240
public import OAI.Computability.BorderVNP.PlaneProof.S0263
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0349
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0330
public import OAI.Computability.BorderVNP.PlaneProof.S0300

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorScale

/-! # Finite-field team simulation uniformly over all admissible team sizes

The admissible team exponent precedes the program and field. Each fixed
field processor has a common length threshold for all team counts, exterior
wiring, advice, private input pins and physical interior assignments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP BurstRAM UniversalMachine TeamContraction TeamContraction.ProcessorSlots TeamSite
open TeamSiteConsistency TeamSiteEvents TeamTapeHandoff TeamScales Filter
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0238 (log_dominates)

/-- Number of freely supplied literal bits after the actual field program and its
physical register and handoff metadata. -/
noncomputable def freeWidth (physical : Program) (α : ℝ) (args regs teams w n : ℕ) :=
  literal α n - freeStartWith physical teams args regs w n

private theorem start_le (physical : Program) (args regs teams w n : ℕ) (hr : 0 < teams)
    (hn : 0 < n) (wide : logWidth teams n ≤ w) :
    freeStartWith physical teams args regs w n ≤ ((programPrefix physical).length+args+regs+48)*w := by
  obtain ⟨hL,hnlog,htlog⟩ := log_dominates hr hn
  have h₁ : Nat.clog 2 (n+1) ≤ w := hnlog.trans wide
  have h₂ : Nat.clog 2 teams ≤ w := htlog.trans wide
  have hw : 1 ≤ w := hL.trans wide
  let len := (programPrefix physical).length
  have hp : len ≤ len*w := Nat.le_mul_of_pos_right _ hw
  unfold freeStartWith FiniteBoot.offset entryLiteral cutWidth setupWidth prefixCapacity
  change len + (4*Nat.clog 2 (n+1)+2 + ((2*(w+1)+1+(2*Nat.clog 2 (n+1)+1))+
    ((args+8)*w+2+(1+(regs+2)*w)+(2*Nat.clog 2 (n+1)+1)+2*(2*Nat.clog 2 teams+1)+1+1))) ≤ (len+args+regs+48)*w
  nlinarith

/-- The charged word geometry, exact length and free suffix of the true field literal. -/
structure Scale (physical : Program) (pc regs args : ℕ) (α ξ : ℝ) (teams n other w e : ℕ) : Prop where
  /-- Real RAM, sorter and chronological cutoff. -/
  baseline : Geometry teams n pc w (block ξ n) (width n (1/2)) (ticks ξ teams n) e
  /-- Decodability of virtual owners and layers. -/
  dimensions : 2+e+Nat.clog 2 teams ≤ n
  /-- Space for the widened memory records. -/
  widened : w+1 ≤ n
  /-- Size of the actual sorter-message slice. -/
  comparators : TeamTapeInputRoute.comparisonSize (Nat.clog 2 teams) e (w+1) ≤ n
  /-- At least half the literal remains available after the true field prefix. -/
  reserved : 2*freeStartWith physical teams args regs w n ≤ literal α n
  /-- Length of the true field literal. -/
  literalSize : entryLiteral physical (w+1) n (prefixCapacity teams args regs w n+1+freeWidth physical α args regs teams w n) = literal α n
  /-- Per-site input capacity. -/
  localInput : 2*literal α n+other*link ξ (other+1) n ≤ 3*block ξ n
  /-- The true word strides and the prescribed shared interior edges fit. -/
  fits : fitsWith physical regs args teams w (freeWidth physical α args regs teams w n) other (link ξ (other+1) n) n e

variable {pc reg k a m g teams n other w e : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F] {α ξ : ℝ}
variable (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)

/-- Replace the fixed finite processor description while retaining the same RAM and
sorter geometry. The new description and its complete startup header fit the literal. -/
theorem Scale.of_reserved (physical : Program) (geo : SiteGeometry P lib α ξ teams n other w e)
    (reserved : 2*freeStartWith physical teams k reg w n ≤ literal α n) :
    Scale physical pc reg k α ξ teams n other w e := by
  let free := freeWidth physical α k reg teams w n
  have litEq : entryLiteral physical (w+1) n (prefixCapacity teams k reg w n+1+free) = literal α n := by
    unfold freeWidth freeStartWith FiniteBoot.offset entryLiteral at *
    dsimp only [free,freeWidth,freeStartWith,FiniteBoot.offset,entryLiteral]
    omega
  have fit := geo.fits
  unfold Fits at fit
  rw [geo.stride] at fit
  refine ⟨geo.baseline,geo.dimensions,geo.widened,geo.comparators,reserved,litEq,geo.localInput,?_⟩
  unfold fitsWith entryStride
  rw [litEq]
  exact fit

variable (geo : Scale (machine P lib weights) pc reg k α ξ teams n other w e)

/-- Install arbitrary data after the true field processor's fixed prefix. -/
noncomputable def Scale.data (publicWords : Fin (other+1) → Fin k → Word w)
    (registers : Fin (other+1) → Fin reg → Word w) (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool) :
    SiteData other teams reg k w (freeWidth (machine P lib weights) α k reg teams w n) :=
  ⟨publicWords,⟨block ξ n,geo.baseline.blockWord⟩,⟨ticks ξ teams n,geo.baseline.tickWord⟩,
    ⟨width n (1/2),geo.baseline.capWord⟩,registers,advice,free⟩

/-- All legal fields of the exact fixed-width site geometry admit the field-valued
native execution and its physical path correspondence, with arbitrary constants. -/
def AtScale (hr : 0 < teams) : Prop :=
  ∀ (pub : Fin (other+1) → Fin k → Word w) (regs : Fin (other+1) → Fin reg → Word w)
    (advice : Fin (other+1) → Fin teams → Bool)
    (free : Fin (other+1) → Fin teams → Fin (freeWidth (machine P lib weights) α k reg teams w n) → Bool),
    (∀ j vs, vs.length ≤ width n (1/2) → (lib j).bounded (n^25+1) (vs : List (Word w))) →
    ∀ {d : ℕ} (u : Fin (other+1)) (pin : Fin d → Bool) (ext : Exterior other teams (link ξ (other+1) n) → Bool)
      (ib hb sb : ℕ),
      let S := Scale.data P lib weights geo pub regs advice free
      let G := wiringWith (machine P lib weights) P S d (link ξ (other+1) n) n e geo.fits
      let rows := (G.processorFields u pin ext ib hb sb).row
      ∃ own : ∀ j, (rows j).length ≤ 3*S.block.val,
        let M := geo.baseline.setup hr P (S.publicWords u) (macros lib (n^25+1)) ⟨P.base.entry,S.registers u⟩ (n^25) rows own
        FieldTeam.fieldValue G F pin ext u = nativeSum M lib weights (n^25+1) ∧
          SpellingBijection M G lib pin ext u ∧ CheckedDictionary M G lib pin u ext ∧ RowValues M lib weights G pin ext u (n^25+1)

set_option maxHeartbeats 1000000 in
/-- Finite-field form of the team simulation of Lemma 7.1. The team-size exponent
is chosen before the finite field, RAM, private routines and all field return values.
The interior-bit budget is sublinear uniformly over these positive team sizes. -/
theorem lemma7_1 (D logDegree : ℕ) {α ξ γ : ℝ} (hα : α < 3) (hξ : 0 < ξ)
    (hsmall : ξ < 3/2) (horder : ξ ≤ α) (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧
      (∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        (logWidth teams n:ℝ)^logDegree ≤ (n:ℝ)^γ) ∧
      (∀ reg c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, 0 < teams → (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        let w := logWidth teams n^(D+1)
        c*Wires.innerWidth teams reg w (Wires.sortExponent (block ξ n)) (w+1) ≤ n) ∧
      (∀ {pc reg k a m g : ℕ} {Q Γ : Type} [Fintype Q] {F : Type*} [Field F] [Fintype F]
        (P : TeamOpcode.Program pc reg k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a),
        ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, (teams:ℝ) ≤ (2:ℝ)^((n:ℝ)^ω) →
        ∀ other : ℕ, ∃ geo : Scale (machine P lib weights) pc reg k α ξ teams n other (logWidth teams n^(D+1))
          (Wires.sortExponent (block ξ n)), AtScale P lib weights geo hr) := by
  obtain ⟨v,hv,logs,ports,sites⟩ := uniform_installation D logDegree hα hξ hsmall horder hγ
  obtain ⟨u,hu,cap⟩ := exists_common_exponent (D+1) hα hξ
  refine ⟨min u v,lt_min hu hv,?_,?_,?_⟩
  · filter_upwards [logs,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro reg c
    filter_upwards [ports reg c,eventually_ge_atTop 1] with n h hn
    exact fun r hr hh => h r hr (admissible_smaller hn (min_le_right ..) hh)
  · intro pc reg k a m g Q Γ _ F _ _ P lib weights
    let physical := machine P lib weights
    let C := 2*((programPrefix physical).length+k+reg+48)
    filter_upwards [sites P lib,cap C,eventually_installed P lib weights,eventually_ge_atTop 1] with n atSite room installed hn
    intro teams hr batch other
    let W := logWidth teams n^(D+1)
    let E := Wires.sortExponent (block ξ n)
    obtain ⟨orig,_⟩ := atSite teams hr (admissible_smaller hn (min_le_right ..) batch) other
    have budget := (room teams hr (admissible_smaller hn (min_le_left ..) batch)).1
    have hL := (log_dominates hr hn).1
    have hwide : logWidth teams n ≤ W := by simpa only [pow_one] using Nat.pow_le_pow_right hL (show 1 ≤ D+1 by omega)
    have hpre := Nat.mul_le_mul_left 2 (start_le physical k reg teams W n hr hn hwide)
    have hreserved : 2*freeStartWith physical teams k reg W n ≤ literal α n := hpre.trans (by rwa [← Nat.mul_assoc])
    let geo := Scale.of_reserved P lib physical orig hreserved
    refine ⟨geo,?_⟩
    intro pub regs advice free bounded d team pin ext ib hb sb S G rows
    have own (j : Fin teams) : (rows j).length ≤ 3*S.block.val := by
      have size := (G.processorFields team pin ext ib hb sb).row_length j
      let lit := entryLiteral physical (W+1) n (prefixCapacity teams k reg W n+1+freeWidth physical α k reg teams W n)
      change (rows j).length = lit+((other+1)-1)*link ξ (other+1) n+lit at size
      have he : lit = literal α n := geo.literalSize
      rw [size,he,Nat.add_sub_cancel]
      exact (show literal α n+other*link ξ (other+1) n+literal α n = 2*literal α n+other*link ξ (other+1) n by ring) ▸ geo.localInput
    refine ⟨own,?_⟩
    have hH : block ξ n ≤ n := by have h1 := geo.baseline.rowCapacity; have h2 := geo.baseline.localSort; omega
    exact installed other teams W _ d _ E S geo.fits hr geo.baseline geo.widened geo.dimensions geo.comparators hH
      bounded team pin ext ib hb sb own

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewDenseFactory

/-! # Site ancestry on the actual dense site schedule and every outer branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Cover Epoch Epoch.Round CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m d : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
    {M : PackedHistoryCircuit.Normalized.SiteMachine S d P bits}
    {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
    {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
    (run : PackedHistoryCircuit.Normalized.SiteExecution S M input route)

/-- Installation in the dense site machine keeps each original vertex
through the measured equality subdivision of that particular input pack. -/
noncomputable def denseInstalledHosts (i : Fin (S.fanIn^S.rounds)) :
    Retains (input i).layout (run.flat i).val.pack.layout := by
  let data := run.initialSites i
  let original := Retains.ofEq (congrArg Pack.layout (run.originalPack i).symm)
  let stored := Retains.ofEq (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact original.trans ((Retains.subdivide data.pack.layout (data.routes.routes S.radius)).trans stored)

/-- The complete dense site epoch keeps the original flat tuple's host
addresses on each of its actual sorted and stored output networks. -/
noncomputable def denseEpochHosts (j : Fin run.expansion.terms) :
    Retains (parallelPacks input).layout (run.expansion.pack j).layout :=
  (Retains.parallel (denseInstalledHosts run)).trans
    (normalizedHosts M.F (DenseSiteReplay.storage M) run.flat (run.enum j))

variable (program : Factory.Dense.Programs S) {start T : ℕ}
    (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The chosen active outer profile is the finite output of the physical
dense machine on that tuple. -/
noncomputable def denseFactoryStepHosts : FactoryStepHosts (bits := bits) (Factory.ofDenseSchedule program) deep := by
  intro n hn child
  unfold Factory.epoch
  rw [dite_eq_left hn]
  let F := Factory.ofDenseSchedule program
  let actual := program.run _ (F.levels deep hn).1 _ _ (fun i => (child i).pack)
    (fun i => reindexRoutes (F.levels deep hn).2.2.symm (child i).route)
  exact denseEpochHosts actual

/-- The retained vertex map for every attained profile history of the
actual dense factory, on its true flattened terminal network. -/
noncomputable def denseOuterHosts (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) :
    Retains (parallelPacks (fun _ : Fin ((Factory.ofDenseSchedule program).fan^T) => bottom.pack)).layout
      (flattenPack T (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack).layout :=
  factoryOuterHosts (Factory.ofDenseSchedule program) deep (denseFactoryStepHosts program deep) bottom q

variable (bottom : (Factory.ofDenseSchedule program).State bits start 0)
variable (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index)

/-- The actual final cover tile at which this original bottom box is located. -/
noncomputable def denseOriginTile (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (v : bottom.pack.layout.Site) :=
  let F := Factory.ofDenseSchedule program
  let state := (F.histories deep bottom T).term q
  reduceMove (F.depth start T) (state.route.origin ((denseOuterHosts program deep bottom q).site ⟨i,v⟩))

/-- Delivery to the final host of an original grouped port uses the same
tile as delivery to its original private box. -/
theorem denseOriginTile_attach (i : Fin ((Factory.ofDenseSchedule program).fan^T)) (p : P) :
    let F := Factory.ofDenseSchedule program
    let state := (F.histories deep bottom T).term q
    denseOriginTile program deep bottom q i (bottom.pack.layout.attach p) =
      reduceMove (F.depth start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := denseOuterHosts program deep bottom q
  let state := ((Factory.ofDenseSchedule program).histories deep bottom T).term q
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDenseTerminal

/-! # Replay over all outer epochs of the sorted physical factory

The dense programs and their reference-field geometry are fixed before the scalar
specialization. Local expansions use the stored sorted cable order. The outer replay
then sums precisely the factory's public histories and the independent hidden
choices of all its bottom bundles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.DenseTerminal

open Crossing Shortening Adaptive Packing Packing.PhysicalEpochs Epoch Epoch.Round Cover
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {D m exp : ℕ} [NeZero D] {K E P Team Param Gadget Hidden : Type}
  [Field K] [Field E] [Fintype P] [Fintype Team] [Fintype Param]
  {bits : P → ℕ} {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
  (program : Factory.Dense.Programs S)


variable {start T : ℕ} (deep : (Factory.ofDenseSchedule program).floor+1+(Factory.ofDenseSchedule program).drop*T ≤ start)

/-- The particular dense site execution underlying this active factory node. -/
noncomputable abbrev execution {t : ℕ} (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t) :=
  program.run ((Factory.ofDenseSchedule program).depth start (t+1)-1) ((Factory.ofDenseSchedule program).levels deep ht).1
    (Port (Factory.ofDenseSchedule program).fan P t) (width bits (Factory.ofDenseSchedule program).fan t) (fun i => (child i).pack)
    (fun i => reindexRoutes ((Factory.ofDenseSchedule program).levels deep ht).2.2.symm (child i).route)

/-- Enumerate the team ports at epoch `n` by child indices and then by the original team. -/
noncomputable local instance {n : ℕ} : Fintype (Port (Factory.ofDenseSchedule program).fan Team n) := Replay.batchFinite (Factory.ofDenseSchedule program).fan Team n

variable (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget)

/-- The tagged summands are taken from the original factory node's finite output
ordinal, using the chosen dense saved rows for every internal shortening step. -/
noncomputable def emit (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) :
    FactoryReplay.Emit (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (bits := bits) (Factory.ofDenseSchedule program) deep :=
  by
    intro t ht child tagged j
    letI : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
    exact DenseSiteReplay.term (execution program deep ht child) y hy pos tagged j

/-- Local arithmetic replay on the same finite output indices as the factory's
width and site concentration estimates. -/
theorem correct (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (t : ℕ) (ht : t < T) (child : Fin (Factory.ofDenseSchedule program).fan → (Factory.ofDenseSchedule program).State bits start t)
    (tagged : ∀ i, Tracked (Port (Factory.ofDenseSchedule program).fan Team t) Param Gadget exp (child i).pack.layout)
    (x : Ports (width bits (Factory.ofDenseSchedule program).fan (t+1))) :
    (∏ i, ((tagged i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((emit program deep y hy pos t ht child tagged j).valued values).tensor x := by
  let : Fintype (Port (Factory.ofDenseSchedule program).fan P t) := portFintype
  exact DenseSiteReplay.sum_terms (execution program deep ht child) y hy pos tagged values lookup x

variable [Fintype Hidden] (bottom : (Factory.ofDenseSchedule program).State bits start 0)
    (base : Hidden → Tracked Team Param Gadget exp bottom.pack.layout)

/-- Conditioned parameter polynomial and unary positions on the complete actual
outer history, with its specified independent bottom assignments. -/
noncomputable def terminal (q : ((Factory.ofDenseSchedule program).histories deep bottom T).Index) (z : Fin ((Factory.ofDenseSchedule program).fan^T) → Hidden) :
    Tracked (Port (Factory.ofDenseSchedule program).fan Team T) Param Gadget exp (((Factory.ofDenseSchedule program).histories deep bottom T).term q).pack.layout :=
  FactoryReplay.terminal (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) bottom base q z

/-- The product of the bottom polynomial sums is the full sum over the reference
factory's actual terminal histories and all independent bottom choices, interpreted
in the scalar field of this branch. -/
theorem terminal_sum (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun q : Fin ((Factory.ofDenseSchedule program).fan^T) × P => bits q.2)) :
    (∏ i, ∑ z : Hidden, ((base z).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ∑ z, ((terminal program deep y hy pos bottom base q z).flat.valued values).tensor x :=
  FactoryReplay.terminal_sum (Factory.ofDenseSchedule program) deep (emit program deep y hy pos) values
    (correct program deep y hy pos values lookup) bottom base x

end Diagonal.CellEntries.DenseTerminal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDenseEpochRecords

/-! # Retained metadata of the public sorted outer history

Every selected physical tuple uses the specific normalized machine, before
and after cable orders, and terminal motion saved by the factory. Its actual
record fields satisfy the local resource bound across all outer epochs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PhysicalEpochs.ExecutedRecords

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0319 (cap_reindex)
attribute [local instance] portFintype

variable {D m : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
variable {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e}
variable (U : Factory.Dense.Programs S) {start T : ℕ}
variable (deep : S.floor+1+S.drop*T ≤ start)

set_option maxHeartbeats 1000000 in
/-- Retained input metadata, new histogram boxes, and final motion are those
of this exact site execution with its two public row orderings. -/
noncomputable def denseRecordStep (t : ℕ)
    (child : Fin (S.fanIn^S.rounds) → (Factory.ofDenseSchedule U).State bits start t)
    (data : ∀ i, RecordData (child i).pack.layout) :
    (Factory.ofDenseSchedule U).RecordStep child data ((Factory.ofDenseSchedule U).epoch deep t child) S.recordFactor := by
  let F := Factory.ofDenseSchedule U
  change F.RecordStep child data (F.epoch deep t child) S.recordFactor
  by_cases ht : t < T
  · let input := fun i => (child i).pack
    let route := fun i => reindexRoutes (F.levels deep ht).2.2.symm (child i).route
    let actual := U.run _ (F.levels deep ht).1 _ _ input route
    let H := actual.expansion
    let Z : ProfileSum (F.State bits start (t+1)) :=
      ⟨Fin H.terms,inferInstance,fun j => ⟨H.pack j,reindexRoutes (F.levels deep ht).2.1 (H.routes j)⟩⟩
    rw [show F.epoch deep t child = Z from dite_eq_left ht]
    refine ⟨actual.expansionRecords data,?_⟩
    intro ex B hc j
    have hchild (i) := (cap_reindex (child i).route (F.levels deep ht).2.2.symm (data i) ex B).mpr (hc i)
    have hfan : 0 < F.fan := pow_pos S.positiveFanIn _
    have hpos := hchild ⟨0,hfan⟩ 1
    have hB : 1+(B-1) = B := by omega
    let tested (f : Fintype (Port F.fan P (t+1))) := @SiteCap D K _ _ f _ _ _ _
      (Z.term j).pack (Z.term j).route (actual.expansionRecords data j) ex (S.recordFactor*B)
    apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := F.fan) (b := t+1))
      (instFintypeProd (Fin F.fan) (Port F.fan P t)))).mpr
    apply (cap_reindex (H.routes j) (F.levels deep ht).2.1 _ ex _).mpr
    intro tile
    have bound := actual.expansionRecords_bound data ex (B-1) (fun i x => by
      apply Nat.le_sub_of_add_le
      rw [Nat.add_comm]
      exact hchild i x) j tile
    rwa [hB] at bound
  · let Z : ProfileSum (F.State bits start (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show F.epoch deep t child = Z from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

/-- Both modes on the actual original metadata retained by each final
sorted history are bounded by the fixed normalized record factor per epoch. -/
theorem denseHistoryRecords_bound (bottom : (Factory.ofDenseSchedule U).State bits start 0)
    (base : RecordData bottom.pack.layout) (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.route base ex B)
    (t : ℕ) (j : ((Factory.ofDenseSchedule U).histories deep bottom t).Index) :
    SiteCap (((Factory.ofDenseSchedule U).histories deep bottom t).term j).route
      ((Factory.ofDenseSchedule U).historyRecords deep (denseRecordStep U deep) bottom base t j) ex (S.recordFactor^t*B) :=
  (Factory.ofDenseSchedule U).historyRecords_bound deep (denseRecordStep U deep) bottom base ex B hbase t j

end Packing.PhysicalEpochs.ExecutedRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportMemory

/-! # Chronological memory images of the compact cell report traversal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM DiagonalTallyBits TallySidecar Packing.BottomReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0298 (decoded_field)

/-- The decoded sidecar's chronological word writes have exactly the literal natural values. -/
theorem packed_readings {w : ℕ} (m : Memory w) (a H : ℕ) (ps : List Position) (hw : H ≤ w)
    (valid : Fits H ps) :
    readings (outputMemory m a (words H ps))=Writer.write (readings m) a (fields ps) := by
  funext k
  have len : (words H ps).length=(fields ps).length := by simp [words]
  by_cases here : a ≤ k ∧ k<a+(fields ps).length
  · let i : Fin (fields ps).length := ⟨k-a,by omega⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,Writer.write_read]
    exact decoded_field m a H ps hw valid _ i.isLt
  · have ho : k<a ∨ a+(fields ps).length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ ho]
    exact congrArg Fin.val (outputMemory_outside _ _ _ _ (len ▸ ho))

/-- Physical guesses write the specified bit values, once at each consecutive address. -/
theorem guessed_readings {w : ℕ} (m : Memory w) (a : ℕ) (bs : List Bool) (hw : 1<2^w) :
    readings (putBits m a bs)=Writer.write (readings m) a (bs.map Bool.toNat) := by
  funext k
  by_cases here : a ≤ k ∧ k<a+bs.length
  · let i : Fin bs.length := ⟨k-a,by omega⟩
    let j : Fin (bs.map Bool.toNat).length := ⟨i.val,by simp⟩
    have eq : k=a+i.val := by dsimp [i]; omega
    rw [eq,show a+i.val=a+j.val by rfl,Writer.write_read]
    change (putBits m a bs (a+i.val)).val=(bs.map Bool.toNat)[i.val]
    rw [putBits_get,wordBit_val hw,List.getElem_map]
  · have ho : k<a ∨ a+bs.length ≤ k := by omega
    rw [Writer.write_outside _ _ _ _ (by simpa using ho)]
    exact congrArg Fin.val (putBits_outside _ _ _ _ ho)

/-- Cursors for one cell's compact tail, its binding packet and the persistent operand arrays. -/
structure LocalReportCursor extends ReportCursor where
  /-- Absolute next use-bit address in the team's supplied array. -/
  external : ℕ
  /-- Corresponding use address in the complete private assignment. -/
  privateUse : ℕ
  /-- Current output position within this cell's supplemental packet. -/
  supplement : ℕ
  /-- Number of supplemental checker records already emitted. -/
  previousRows : ℕ

/-- Exact local state advance from one genuine original bundle. -/
def LocalReportCursor.advance (a : LocalReportCursor) (b : ReportBundle) : LocalReportCursor :=
  ⟨a.toReportCursor.afterBundle b,a.external+b.useCount,a.privateUse+b.useCount,
    a.supplement+9*b.positions.length+6,a.previousRows+b.positions.length+1⟩

/-- One private box's staged lane in the immutable scalar field order. -/
def ReportBundle.relative (b : ReportBundle) (i : ℕ) := ((b.positions[i]?).map Position.stagedReportRel).getD 0

/-- Public strided checker rows emitted for this original bundle. -/
def ReportBundle.rows (b : ReportBundle) (q : LocalReportCursor) : List CellSparse.Record :=
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  f.rows b.relative b.positions.length ++ [f.zeroRow b.positions.length]

/-- Exact numerical memory image of the native bundle's three distinct outputs. -/
def ReportBundle.image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) : ℕ → ℕ :=
  let packed := Writer.write m q.packed (fields b.positions)
  let checked := Writer.write packed q.supplement ((b.rows q).flatMap CellSparse.Packet.record)
  (b.frame l q.toReportCursor q.external).image .unary checked

/-- The local register contents at the start of a genuine bundle iteration. -/
def LocalReportCursor.ready (q : LocalReportCursor) (l : ReportLayout) (p stop : ℕ) (r : Reg → ℕ) : Prop :=
  l.stable r ∧ q.toReportCursor.loaded r ∧ r 5=p ∧ r 6=stop ∧ r 22=q.external ∧
    r 24=q.privateUse ∧ r 28=q.supplement ∧ r 29=q.previousRows

/-- The scalar address and capacity bounds for the true sidecar and its compact outputs. -/
structure ReportBundle.Input {w : ℕ} (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor)
    (p description : ℕ) (m : ℕ → ℕ) : Prop where
  /-- The six-word row produced by the genuine public placement and stable grouping. -/
  header : CellPacket.WordsAt m p b.header.words
  /-- The complete private string, including its actual opaque box and marked site rows. -/
  received : ∀ j : Fin description, m (b.header.siteSlot+j.val)=
    (CellSparse.Packet.Source.siteWithTally l.fieldWidth l.bodyCap b.factors (bits l.fieldWidth b.positions) j).toNat
  /-- The opaque prefix fits in its common reservation. -/
  bodyRoom : (CellSparse.Packet.Source.boxBody b.factors).length ≤ l.bodyCap
  /-- Actual marked metadata fits in the delivered site slice. -/
  descriptionRoom : l.fieldWidth+l.bodyCap+(bits l.fieldWidth b.positions).length ≤ description
  /-- The site metadata width fits a machine word. -/
  width : l.fieldWidth ≤ w
  /-- All immutable numeric metadata fields fit in their declared bit width. -/
  values : TallySidecar.Fits l.fieldWidth b.positions
  /-- The physical public header fits. -/
  headerEnd : p+6<2^w
  /-- The supplied literal description interval fits. -/
  rawEnd : b.header.siteSlot+description<2^w
  /-- The packed metadata and raw literal intervals are disjoint. -/
  rawPacked : b.header.siteSlot+description ≤ q.packed ∨
    q.packed+1+3*b.positions.length ≤ b.header.siteSlot
  /-- Strided row writer bounds from the actual geometry and immutable marked positions. -/
  rowFit : (b.header.writer q.packed q.privateUse q.supplement q.previousRows).Fits w
    b.positions.length b.relative
  /-- Every indirect address and operand-count update fits. -/
  operandFit : (b.frame l q.toReportCursor q.external).Fits .unary w
  /-- The first packed scalar survives both later output arrays. -/
  outputAfter : q.packed<q.refs ∧ q.packed<q.descriptors

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewEnrichedOuter

/-! # Host ancestry on the complete assigned outer state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Epoch Epoch.Round Cover Shortening Adaptive Packing PackedHistoryCircuit
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)

/-- The site injection on the actual outer node uses the branch index
of its inner program on the supplied complete child states. -/
noncomputable def enrichedStepHosts {n : ℕ} (hn : n<T) (child : Fin (fan S) → Admissible good n) :
    ∀ q : (M.epoch n child).Index, Retains (parallelPacks fun i => (child i).val.pack).layout
      ((M.epoch n child).term q).val.pack.layout := by
  unfold Machine.epoch
  rw [dite_eq_left hn]
  exact enrichedEpochHosts ((M n hn).run child) (M n hn).saveNames

variable (bottom : Admissible good 0)

/-- Prefix the original host's address by its child number at each
active outer node and follow the particular inner histogram there. -/
noncomputable def enrichedNestedHosts :
    (n : ℕ) → (hn : n ≤ T) → (q : (packHistory bottom M.epoch n).Index) →
    Retains (parallelLeaves (fun _ : Unit => bottom.val.pack) n (leavesEquiv (fan S) Unit n fun _ => ())).layout
      ((packHistory bottom M.epoch n).term q).val.pack.layout
  | 0, _, _ => Retains.id _
  | n+1, hn, q => by
    let H := packHistory bottom M.epoch n
    let child := fun i : Fin (fan S) => H.term (q.1 i)
    exact (Retains.parallel fun i => enrichedNestedHosts n (Nat.le_of_succ_le hn) (q.1 i)).trans
      (enrichedStepHosts M (Nat.lt_of_succ_le hn) child q.2)

/-- Original host addresses in the flattened physical terminal of the exact
assigned geometry history, in the public row-major order of the copies. -/
noncomputable def enrichedOuterHosts (q : (packHistory bottom M.epoch T).Index) :
    Retains (parallelPacks fun _ : Fin ((fan S)^T) => bottom.val.pack).layout
      (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout :=
  (flatOriginal (fun _ : Unit => bottom.val.pack) T (fun _ => ())).trans
    (enrichedNestedHosts M bottom T le_rfl q).flat

variable (q : (packHistory bottom M.epoch T).Index)

/-- Actual final cover tile reached by the host of an original bottom box. -/
noncomputable def enrichedOriginTile (i : Fin ((fan S)^T)) (v : bottom.val.pack.layout.Site) :=
  let state := ((packHistory bottom M.epoch T).term q).val
  reduceMove (depth S start T) (state.route.origin ((enrichedOuterHosts M bottom q).site ⟨i,v⟩))

/-- The original private host and the flattened external port of its copy
address the same tile of the returned route. -/
theorem enrichedOriginTile_attach (i : Fin ((fan S)^T)) (p : P) :
    let state := ((packHistory bottom M.epoch T).term q).val
    enrichedOriginTile M bottom q i (bottom.val.pack.layout.attach p) =
      reduceMove (depth S start T) (state.route.origin ((flattenPack T state.pack).layout.attach (i,p))) := by
  let hosts := enrichedOuterHosts M bottom q
  let state := ((packHistory bottom M.epoch T).term q).val
  exact congrArg (fun v => reduceMove _ (state.route.origin v)) (hosts.attach (i,p)).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedEnrichedHistoryRecords

/-! # Records in the selected history of the named processor machine

The metadata of the children follows their actual routed state, allocated
rows and public words. The parent transports it through exactly the chosen
normalized program on that tuple, using one schedule-dependent multiplier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0319 (cap_reindex)
attribute [local instance] portFintype

universe u

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
variable {start T : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {shape : ℕ → Shape} {W : ℕ → Type}
variable [∀ t, Fintype (W t)] {deep : S.floor+1+S.drop*T ≤ start}
variable {good : ∀ t, State S start P bits shape W t → Prop}

/-- Metadata returned at each true histogram and its two physical tile cap
estimates. The record factor and the selected geometry refer to the same run. -/
structure ReturnedFields {t : ℕ} (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) (Z : ProfileSum (Admissible good (t+1))) where
  /-- Inherited data and newly installed profile records. -/
  field : ∀ j, RecordData (Z.term j).val.pack.layout
  /-- Both record modes use the same field maps on these branches. -/
  bound : ∀ ex B, (∀ i, SiteCap (c i).val.route (fields i) ex B) →
    ∀ j, SiteCap (Z.term j).val.route (field j) ex (S.recordFactor*B)

namespace Epoch

variable {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (c : Fin (fan S) → Admissible good t)

set_option maxHeartbeats 1200000 in
/-- Actual fields of every output of this one named epoch. The source may
distinguish copies with the same unlabelled tensor and different sidecars. -/
noncomputable def returnedFields (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (E.choice c) := by
  let run := E.run c
  refine ⟨fun q => run.recordFields fields E.saveNames q,?_⟩
  intro ex B hc j
  have hchild (i) := (cap_reindex (c i).val.route (levels S deep ht).2.2.symm (fields i) ex B).mpr (hc i)
  have hfan : 0 < fan S := pow_pos S.positiveFanIn _
  have hpos := hchild ⟨0,hfan⟩ 1
  have hB : 1+(B-1) = B := by omega
  let state := (E.term c j).val
  let tested (f : Fintype (Port (fan S) P (t+1))) := @SiteCap D K _ _ f _ _ _ _
    state.pack state.route (run.recordFields fields E.saveNames j) ex (S.recordFactor*B)
  apply (congrArg tested (Subsingleton.elim (portFintype (P := P) (k := fan S) (b := t+1))
    (instFintypeProd (Fin (fan S)) (Port (fan S) P t)))).mpr
  apply (cap_reindex (run.output.out j).routes.flatten (levels S deep ht).2.1 _ ex _).mpr
  intro tile
  have bound := run.recordCertificate fields E.saveNames E.records ex (B-1) (fun i x => by
    apply Nat.le_sub_of_add_le
    rw [Nat.add_comm]
    exact hchild i x) j tile
  rwa [hB] at bound

end Epoch

namespace Machine

variable {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)] {w : ℕ → ℕ → ℕ}
variable (M : Machine.{_,u} deep good V w)

/-- Fields and cap for the actual branch index used by the outer profile tree. -/
noncomputable def nodeRecords (t : ℕ) (c : Fin (fan S) → Admissible good t)
    (fields : ∀ i, RecordData (c i).val.pack.layout) :
    ReturnedFields c fields (M.epoch t c) := by
  by_cases ht : t<T
  · rw [show M.epoch t c = (M t ht).choice c from dite_eq_left ht]
    exact (M t ht).returnedFields c fields
  · let empty : ProfileSum (Admissible good (t+1)) := ⟨Empty,inferInstance,Empty.elim⟩
    rw [show M.epoch t c = empty from dite_eq_right ht]
    exact ⟨fun j => Empty.elim j,fun _ _ _ j => Empty.elim j⟩

variable (bottom : Admissible good 0) (base : RecordData bottom.val.pack.layout)

/-- Recover the true accumulated box records from one selected complete
outer history, preserving the geometry and words of each chosen child. -/
noncomputable def historyFields : (t : ℕ) → (j : (packHistory bottom M.epoch t).Index) →
    RecordData ((packHistory bottom M.epoch t).term j).val.pack.layout
  | 0, _ => base
  | t+1, j => (M.nodeRecords t (fun i => (packHistory bottom M.epoch t).term (j.1 i))
      (fun i => historyFields t (j.1 i))).field j.2

/-- Both record modes at all selected terminal sites obey the iterated
factor times the initial tile cap. -/
theorem historyFields_bound (ex : Bool) (B : ℕ) (hbase : SiteCap bottom.val.route base ex B)
    (t : ℕ) (q : (packHistory bottom M.epoch t).Index) :
    SiteCap ((packHistory bottom M.epoch t).term q).val.route (M.historyFields bottom base t q) ex (S.recordFactor^t*B) := by
  induction t with
  | zero =>
    change SiteCap bottom.val.route base ex (S.recordFactor^0*B)
    simpa only [pow_zero,one_mul] using hbase
  | succ t ih =>
    rw [pow_succ',Nat.mul_assoc]
    unfold historyFields
    exact (M.nodeRecords t _ _).bound ex (S.recordFactor^t*B) (fun i => ih (q.1 i)) q.2

end Machine
end PackedHistoryCircuit.Normalized.EnrichedOuter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedDenseSiteReplay

/-! # Field-specialized replay on the enriched public site machine

The branch states can contain an entire assigned public pin vector, its sparse
directory and auxiliary metadata. The replay follows the very program that reads
these states. Its indices are the actual stored histograms of that program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedSiteReplay

open Crossing Shortening Cover Epoch Epoch.Round Adaptive Packing PackedHistoryCircuit.Normalized
open scoped Classical BigOperators BorderVNP.Epoch.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (sameStorage)
attribute [local instance] portFintype

universe u

variable {D m d exp : ℕ} [NeZero D] {K E P Team Param Gadget : Type} [Field K] [Field E]
  [Fintype P] [Fintype Team] [Fintype Param] {bits : P → ℕ} {e : PaidIdentity K D m}
  {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {A : ℕ → Type u} {view : S.GeometricView d P bits A}
  {F : S.EnrichedProgram d view} {input : Fin (S.fanIn^S.rounds) → Pack D P bits K}
  {route : ∀ i, SiteRoutes (input i) (Cube D) (S.high d) S.budget}
  (run : PackedHistoryCircuit.Normalized.SiteSchedule.EnrichedExecution F input route)

/-- Transport leaf factors and unary positions from the original network through
the equality subdivision stored in this enriched public machine state. -/
noncomputable def installed (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout) :
    Tracked Team Param Gadget exp (view 0 (run.flat i)).pack.layout := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact out.tracked ((original.tracked t).subdivide (data.routes.routes S.radius))

/-- Reading the tagged values through the true subdivision gives the original
specialized tensor for each supplied free-port tuple. -/
theorem installed_tensor (i : Fin (S.fanIn^S.rounds)) (t : Tracked Team Param Gadget exp (input i).layout)
    (values : Gadget → E) (x : Ports bits) :
    ((installed run i t).valued values).tensor x = (t.valued values).tensor x := by
  let data := run.initialSites i
  let original := sameStorage (congrArg Pack.layout (run.originalPack i).symm)
  let out := sameStorage (congrArg (fun p => p.pack.layout) data.realizes.symm)
  exact (out.tracked_tensor _ values x).trans
    (((original.tracked t).subdivide_tensor (data.routes.routes S.radius) values x).trans
      (original.tracked_tensor t values x))

/-- The actual sparse output cable IDs determine the physical dense save on every
enriched transition. The extra data in a branch are retained by the true `F.advance`. -/
noncomputable def storage (save : F.SaveNames) : DenseReplay.Saved F :=
  fun i c q => by
    rw [save.stored i c q]
    exact Storage.dense _ (save.number i c q)

variable (save : F.SaveNames) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (t : ∀ i, Tracked Team Param Gadget exp (input i).layout)

/-- The specialized terminal on an actual enriched-history index, before any
ordinal conversion. The same index addresses the terminal motion and pin transcript. -/
noncomputable def term (q : F.Hist run.flat) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (flattenPack S.rounds (F.terminal run.flat q).pack).layout :=
  Replay.publicFlat F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) S.rounds le_rfl run.flat
    (fun i => installed run i (t i)) q

/-- The complete product of the supplied leaf values is obtained by summing over
the actual full enriched histories, with all public pin and directory data attached. -/
theorem sum_terms (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ q, ((term run save y hy pos t q).valued values).tensor x := by
  let leaf := fun i => installed run i (t i)
  refine Eq.trans (Finset.prod_congr rfl fun i _ =>
    (installed_tensor run i (t i) values (fun p => x (i,p))).symm) ?_
  exact Replay.publicFlat_sum F.system (fun n a => (view n a).pack.layout)
    (DenseReplay.move F y hy pos (storage save)) values (DenseReplay.move_exact F y hy pos (storage save) values lookup)
    S.rounds le_rfl run.flat leaf x

/-- Access the same terminal at the enumerated output ordinal, for clients
which operate on the public flat expansion. -/
noncomputable def ordinal (j : Fin run.expansion.terms) :
    Tracked (Fin (S.fanIn^S.rounds) × Team) Param Gadget exp (run.expansion.pack j).layout :=
  term run save y hy pos t (run.enum j)

/-- The finite output numbering preserves the entire enriched replay sum. -/
theorem sum_ordinals (values : Gadget → E) (lookup : ∀ i, values (pos i) = y i)
    (x : Ports (fun z : Fin (S.fanIn^S.rounds) × P => bits z.2)) :
    (∏ i, ((t i).valued values).tensor (fun p => x (i,p))) =
      ∑ j, ((ordinal run save y hy pos t j).valued values).tensor x :=
  (sum_terms run save y hy pos t values lookup x).trans
    (run.enum.sum_comp (fun q => ((term run save y hy pos t q).valued values).tensor x)).symm

end Diagonal.CellEntries.EnrichedSiteReplay

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedKernelPins

/-! # Reindexing a physical stage's occupied rows and histogram wires for the named history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedKernel

open Crossing Cover Cover.Frame Cover.AddressCircuit Epoch Packing Shortening Shortening.Adaptive
open Shortening.PublicRelative Shortening.PublicSegments Shortening.PreparedBins Shortening.StaticRows Physical
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

/-- The occupied cable directory and the raw table stored at one layer. -/
noncomputable abbrev Pins {D : ℕ} (S : Finset (HyperbolicHost (Cube D))) (l V E w : ℕ) :=
  Fin E ⊕ Raw (ProductSlots (Fintype.card (Cube D)) l ⊕ ↥S) V E w w

/-- Express the same native row pin using its schedule's level, catalog and rectangle sizes. -/
def outputPin {D V E V' E' l l' w : ℕ} {S S' : Finset (HyperbolicHost (Cube D))}
    (hl : l'=l) (hs : S'=S) (hv : V'=V) (he : E'=E) : Pins S' l' V' E' w → Pins S l V E w := by
  cases hl; cases hs; cases hv; cases he
  exact id

/-- Store the literal site and cable numbers in the equal schedule rectangle. -/
def directoryAt {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E) :
    Directory pack V' E' := by cases hv; cases he; exact dir

/-- The numeric public site address is preserved by a rectangle cast. -/
theorem directoryAt_site {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (v : pack.pack.layout.Site) : ((directoryAt hv he dir).sites v).val = (dir.sites v).val := by
  cases hv; cases he; rfl

/-- Reindexing to the scheduled dimensions retains every numerical cable row. -/
theorem directoryAt_cable {D V E V' E' lev : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {pack : PlacedPack D P bits K (Cube D) lev} (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (z : pack.pack.layout.Edge) : ((directoryAt hv he dir).cables z).val = (dir.cables z).val := by
  cases hv; cases he; rfl

/-- Dense save reads the same physical row data after the source path's
depth, catalog and rectangle equalities. -/
theorem directoryAt_reads {D V E V' E' lev l w : ℕ} {K : Type*} {P : Type} {bits : P → ℕ}
    {S S' : Finset (HyperbolicHost (Cube D))} {pack : PlacedPack D P bits K (Cube D) lev}
    (hl : lev+1=l) (hs : S'=S) (hv : V'=V) (he : E'=E) (dir : Directory pack V E)
    (y : Pins S l V E w → Bool) (h : dir.dense.Reads S (segmentField (factorEnum D) S hl) y) :
    (directoryAt hv he dir).dense.Reads S' (segmentField (factorEnum D) S' rfl)
      (y ∘ outputPin hl hs hv he) := by
  cases hl; cases hs; cases hv; cases he
  exact h

variable {X Y G T T' : Type} [Fintype X] [Fintype Y] [Fintype G] [Fintype T] [Fintype T']

/-- Relabel the physical guesses and stored rows by their scheduled public
pins. The selected physical computation and guard share their original gates. -/
noncomputable def scheduled (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    Frame (X ⊕ G) (T' ⊕ Unit) :=
  (f.subst (Frame.initial (Sum.map id guess))).select (Sum.map out id)

/-- The complete literal native gate count is preserved. -/
theorem scheduled_size (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T) :
    (scheduled f guess out).size = f.size := by simp [scheduled]

/-- A scheduled assignment is read at the native histogram word coordinates. -/
theorem scheduled_eval (f : Frame (X ⊕ Y) (T ⊕ Unit)) (guess : Y → G) (out : T' → T)
    (x : X → Bool) (g : G → Bool) :
    (scheduled f guess out).eval (Sum.elim x g) = (f.eval (Sum.elim x (g ∘ guess))) ∘ Sum.map out id := by
  have hread : (Frame.initial (Sum.map (id : X → X) guess)).eval (Sum.elim x g) = Sum.elim x (g ∘ guess) := by
    funext j
    cases j <;> simp
  funext j
  simp only [scheduled,Frame.select_eval,Frame.subst_eval,hread,Function.comp_apply]

variable {D m b k : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {B : Fin b → Type} [∀ i, Fintype (B i)] {lev w : ℕ → ℕ}

omit [NeZero D] [∀ i, Fintype (B i)] in
/-- Native count bits use the same index and physical seed as the history codec. -/
theorem fields_at_pin (i : Fin b) (g : Pin (Cube D) B lev e.count w i.val → Bool)
    (a : Seed (Cube D) B lev i) (t : Fin e.count) (j : Fin (w i.val)) :
    (g ∘ pinEquiv (e := e) w i) (a,t,j) = fields (e := e) w i g a t j := rfl

/-- The actual histogram encoded through scheduled pins pulls back to the
very word emitted by the physical branch encoder. -/
theorem word_at_pin (i : Fin b) {child : Fin k → PlacedPack D P bits K (Cube D) (lev i.val)}
    (s : Stage m (B i) (lev (i.val+1)) child) (room : ∀ a, s.matched a < 2^(w i.val)) (hist : s.Index e) :
    let g := (fields (B := B) (I := Cube D) (depth := lev) (e := e) w i).symm
      ((BankCircuit.branches e s.matched room).symm hist).val
    g ∘ pinEquiv (e := e) w i = NamedReceipt.word s room hist := by
  intro g
  funext ⟨a,t,j⟩
  rw [fields_at_pin]
  exact congrFun (congrFun (congrFun ((fields (e := e) w i).apply_symm_apply _) a) t) j

end PackedHistoryCircuit.Normalized.NamedKernel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicNamedOperands

/-! # Installing the selected numerical population and geometry on the same named child states -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.NamedReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Packing Shortening StaticRows CombiningStep
open Epoch Catalog PreparedBins PublicDenseReceipt PublicSegments PublicParallel PublicDirectory
open PublicRelative ParseBatchSort BankCircuit VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D m : ℕ} [NeZero D] {K : Type u} [Field K] {e : PaidIdentity K D m}
    {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ} (src : SourceTemplate e h H ν S)
    {lev d k V E seeds w : ℕ} {Data P : Type} [Fintype Data] {bits : P → ℕ} {Extra : Type*}

set_option maxHeartbeats 1500000 in
/-- Choose the certified stage at one fixed array of named inputs. The returned
flag and next directory work for all guesses at those very inputs, and each saved
state uses the actual output words. The closure and stage receipts refer to this
same chosen crossing, with the sparse row IDs of the actual child states. -/
theorem install_operands_at_named (hm : 0 < m) (level : lev+1=d+2*src.word) (hk : 0<k)
    (seed : ((Cube D → Deck (d+2*src.word)) × src.bins.Bin) ≃ Fin seeds)
    (child : Fin k → Child (src := src) (P := P) (bits := bits) (Data := Data)
      (lev := lev) (V := V) (E := E) (w := w) (Extra := Extra))
    (O : Operands (Fin k × (Fin E ⊕ Raw Data V E w w)) (Seed src.bins lev) D (k*E) w)
    (f : Frame ((Fin k × (Fin E ⊕ Raw Data V E w w)) ⊕ Words (PublicDenseReceipt.Seed src.bins lev) e.count w)
      (PublicDenseReceipt.Result src.bins e d src.word k V E seeds w))
    (read : OperandNodeReads src O level hk seed (fun i => (child i).placed) (fun i => (child i).names.sites)
      (fun i => (child i).names.cables) (fun i => (child i).names.dummy) (fun z => (child z.1).words z.2) f)
    (W : ℕ) (widths : ∀ i, (∑ z, (child i).placed.pack.layout.width z) ≤ W) (fits : k*W < 2^w) :
    let input := fun i => (child i).placed
    let oldWords := fun z : Fin k × (Fin E ⊕ Raw Data V E w w) => (child z.1).words z.2
    let slot := parallelName (fun i => (child i).names.cables)
    ∃ (sel : src.SelectionAt (d := lev) rfl input hk) (stage : Stage m src.bins.Bin lev input)
      (names : ∀ hist : stage.Index e, Directory (stage.result e hist)
        (siteCapacity e (k*V) seeds) (edgeCapacity e (k*E) seeds)),
      src.ReceiptAt rfl input hk sel ⟨k*E,slot⟩ stage ∧
      (∀ hist, (names hist).sites = siteRows e stage.input (parallelName fun i => (child i).names.sites)
        ((seedLevel level).trans seed).toEmbedding) ∧
      (∀ hist z, ((names hist).cables z).val = stage.cableNumber e ((seedLevel level).trans seed).toEmbedding hist z) ∧
      O.OnStage e stage (parallelName fun i => (child i).names.sites) slot ((seedLevel level).trans seed) oldWords ∧
      ∃ room : ∀ a, stage.matched a < 2^w,
        (∀ z, f.eval (Sum.elim oldWords z) (.inr ()) = true ↔ Accepted e stage.matched (fun a t j => z (a,t,j))) ∧
        ∀ hist : stage.Index e,
          let dir := names hist
          let bits' := f.eval (Sum.elim oldWords (word stage room hist)) ∘ Sum.inl
          dir.dense.Reads (src.bins.successorSites src.word e)
            (segmentField (factorEnum D) (src.bins.successorSites src.word e) level) bits' ∧
          PlacedAt (src.bins.successorSites src.word e) h ((stage.result e hist).dense dir.cables) := by
  intro input oldWords slot
  obtain ⟨L,ω,g,dev,⟨R⟩,operands,run⟩ := read
  let stage := src.bins.densePlacedStep input L ω slot g
  let id := (seedLevel level).trans seed
  let dummy := nextDummy e (Normalized.raw input) slot (parallelDummy fun i => (child i).names.dummy) id
  let dir := stage.directory e (parallelName fun i => (child i).names.sites) id.toEmbedding dummy
  let sel : src.Selection input hk := ⟨L,ω,dev⟩
  let room := room_of_total stage hm W widths fits
  refine ⟨sel,stage,dir,⟨R⟩,fun _ => rfl,fun _ _ => rfl,operands,room,fun z => (run z).1,?_⟩
  intro hist
  exact ⟨(run (word stage room hist)).2 hist (word_value stage room hist),
    (R.closure hist).dense (dir hist).cables⟩

end PackedHistoryCircuit.Normalized.NamedReceipt

end BorderVNP
end Computability
end OAI

end
