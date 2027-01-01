module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0558
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0542B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarDeployment

/-! # The physical signed deployment on the selected calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

/-- The charged table uses the calendar's original query network, actual
epoch plan and signed cube. Every valid public history is assigned after
this table and its ordinary or marker addresses are fixed. -/
noncomputable def SignedCalendarAt.locatedGateTable (initial : StartupArena) :
    SeedPlan.LocatedFrozenTable cap₁ w₁ ceiling₁ (l+1) r₁ (R₁+1) tiles J₁ (fun gates o =>
      SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b (prog₁) adv c charge factor (l+1)
        gates ceiling₁ ceiling₁ o w₁ description) := by
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) literal grid.link_eq.symm
    (order₁) position description
  exact plan.locatedFrozenTable (tape₁) (order₁) position cal.frozenWitness cube b initial l (size₁) coeff
    wr hm fit.2.1 grid.count qpos grid.log_pos grid.word_eq grid.block_pos (grid.block_le.trans_eq grid.link_eq)
    grid.sites_pos inputs cal.output.1 φ q adv c charge factor rfl cal.output.2.1

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

/-- The selected task starts above the actual measured packet and both
original-bundle arrays. Its descriptor and inverse permutations are exactly
the directories assigned before the selected wire table is serialized. -/
noncomputable def SignedCalendarAt.frozenTask : SignedTaskArena.Layout := task₁

/-- The genuine site literal, reference packet and public gate program on all
teams of the selected batch. The sorted bundle directories and the original
verifier literal precede every assignment of the column, pin or shared history. -/
noncomputable def SignedCalendarAt.frozenSites : SiteData (R₁) (r₁) 64 32 (w₁) (a₁) := by
  classical
  let W := cal.frozenWitness
  let named := W.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
  let P := (withStartup (signedBody (cube.cubeID paid))).program
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  exact reader.deployedFrozenSites (prog₁) P blank (geo₁).fits W position sites edges ports (copies₁)
    ((fan S)^T₁) header (layout₁) ((located₁).raw.reserve ceiling₁) (task₁) (TeamScales.exterior (ξ₁) (r₁) (l+1))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedWriterOwnership

/-! # The signed owned scanner chosen by the checked public declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (declaredTeam_eq)
open FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
    (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    {Cell Data : Type*} [Fintype Data] (label : Cell → Label (task.cube.n+1) task.cube.header.d)
    (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin task.cube.header.d → Fin (R+1)) (template : Frame) (frame dataCount : ℕ)
    {src : Fin (R+1) → ℕ → ℕ} (writer : SharedWriters f (task.cube.sharedRows frame decl.1.val dataCount) src)

local notation "ar" => task.cube
local notation3 (prettyPrint := false) "g" => task.cube.sharedRows frame decl.1.val dataCount
local notation3 (prettyPrint := false) "raw" => f.receivedRows g group
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv dataWidth
local notation "total" => dataCount+task.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pub" => fun u : Fin (R+1) => (H u).pub
local notation3 (prettyPrint := false) "mac" => fun u : Fin (R+1) => (H u).macros

set_option maxHeartbeats 1250000 in
include writer in
/-- Every physical return determines a distributed routed assignment and
every matching assignment runs on the same installed hardware. The receive
buffers, owned endpoints and selector observations refer to this scanner's
actual execution, before any report digits are sampled. -/
theorem SharedWriters.signedOwnedAtMinimum
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j))
    (copies : 1≤(ar).K) (labels : (ar).header.d^((ar).n+1)≤2^w)
    (packets : Physical.Owned.packetTrials (ar).n (ar).header.d (ar).header.blocks*((ar).h*(ar).s)<2^w) :
    ∃ installed : (u : Fin (R+1)) → Returns (CubeConstants.install task.id) (H u).pub (H u).macros
        (H u).history.val.2.1 (H u).history.val.2.2,
    let regs := fun u => (installed u).val.2.1
    let mem := fun u => (installed u).val.2.2
    ∃ E : OwnedRuns ar pub mac regs mem ≃ Matching ar own decl raw,
      ∀ z, let observed := ownedHistory ar pub mac regs mem z
        OwnedHandoff f g src ar decl group template task.id total observed ∧
          ObservedOwned ar decl group observed own raw (E z).val := by
  obtain ⟨installed,loaded⟩ := writer.signedInstallFromWriterWords task decl group template frame dataCount
    common tab space values room words
  refine ⟨installed,?_⟩
  intro regs mem
  have physical u : f.table=(ar).table (readings (H u).pub 0) total := (common u).symm ▸ tab
  have handoff (z : OwnedRuns ar pub mac regs mem) : OwnedHandoff f g src ar decl group template task.id total
      (ownedHistory ar pub mac regs mem z) :=
    ⟨fun _ => rfl,fun _ => rfl,rfl,rfl,room,physical,fun u => (common u).symm,fun u => (words u).scanner,
      fun u => (loaded u).1,fun u => (loaded u).2.1,fun u => ⟨_,(installed u).property⟩⟩
  have symbols : SymbolFrame g (src 0) (ar).header.blocks (ar).K (ar).h decl group := common 0 ▸ (words 0).symbols
  let E := writer.minimumOwnedEquiv ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least
  refine ⟨E,fun z => ⟨handoff z,?_⟩⟩
  exact writer.minimumOwnedReceipt ar decl label recv dataWidth group template task.id total scheduled symbols
    rfl rfl room physical (fun u => (common u).symm) (fun u => (words u).scanner)
    (fun u => (loaded u).1) (fun u => (loaded u).2.1) installed copies labels packets least z

include writer in
/-- Join the physically reconstructed public rows and owned histories to
the actual four controls and their certified local report/argument
producers. The resulting builder has both the source's padding predicate
and its exact immutable per-team report files. -/
theorem SharedWriters.signedReportBuilder (reports : SourceReports ar own)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : f.table=(ar).table frame total) (space : task.after.packed ≤ 2^w)
    (values : CubeConstants.valueBound task.id < 2^w)
    (room : ∀ u, (ar).ReplayRoom w (readings (H u).pub 0))
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount)
    (scheduled : group=declaredTeam ar decl label recv dataWidth R)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) (copies : 1≤(ar).K)
    (afterOwned : ∀ (q : Matching ar own decl raw) (F : TeamRows.Returns (Fin (R+1)) ar w),
      OwnedHandoff f g src ar decl group template task.id total F →
      ObservedOwned ar decl group F own raw q.val →
      ∃ program : Fin (R+1) → OpenSuffix.Inputs,
        OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output (reports.pins q.val) ∧
          (reports.pins q.val → ∀ u, ∃ v : LocalReportData (F.pub u) (F.macros u) (F.finalRegs u) (F.output u),
            SameReportCells v.cells (reports.cells q.val u))) :
    ∃ B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2), B.matchesSource reports ∧
      ∀ q : Matching ar own decl raw,
        let endRows := ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2)
          (B.owned.symm q)
        OwnedHandoff f g src ar decl group template task.id total endRows ∧
          ObservedOwned ar decl group endRows own raw q.val := by
  classical
  have scan := task.signed_owned_scan_words (room 0)
  obtain ⟨installed,E,attained⟩ := writer.signedOwnedAtMinimum task decl label recv dataWidth group template frame dataCount
    common tab space values room words scheduled least copies scan.1 scan.2
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  let F := ownedHistory ar pub mac regs mem
  have reached (q : Matching ar own decl raw) :
      ObservedOwned ar decl group (F (E.symm q)) own raw q.val := by
    exact Eq.mp (congrArg (fun v => ObservedOwned ar decl group (F (E.symm q)) own raw v)
      (congrArg Subtype.val (E.apply_symm_apply q))) (attained (E.symm q)).2
  choose program control cells using fun q => afterOwned q (F (E.symm q)) (attained (E.symm q)).1 (reached q)
  let passes (q : Matching ar own decl raw) := reports.pins q.val
  choose row correct using fun (q : Subtype passes) u => cells q.val q.property u
  let B : DeliveredBuilder ar own decl raw task.id pub mac (fun u => (H u).history.val.2.1)
      (fun u => (H u).history.val.2.2) :=
    { constants := installed
      owned := E
      observes z := (Routed.realizes_iff own Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
        (fun _ => (ar).header.packetBase) (fun _ => (ar).singleBank) (fun _ => rfl) (fun _ => rfl)
        (E z).val ((F z).observed ar decl raw)).mp (attained z).2.observed
      pins := passes
      controlsAt := program
      paths := control
      localRows := row }
  exact ⟨B,⟨fun _ => Iff.rfl,correct⟩,fun q => ⟨(attained (E.symm q)).1,reached q⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
