module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0637B
public import OAI.Computability.BorderVNP.PlaneProof.S0627B
public import OAI.Computability.BorderVNP.PlaneProof.S0638

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalObservedDispatchReportRows

/-! # The source chart and issued reports at the observed frame address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs Packing.BottomReports

variable {R sites ports w : ℕ} (t : SignedTaskArena.Layout) (u : Fin (R+1))
    (address head : ℕ) (home : Fin sites → Fin t.cube.cells)
local notation3 (prettyPrint := false) "tbl" => bases address t.cube.cables t.cube.cells sites
local notation3 (prettyPrint := false) "ctrl" => controlsBase address t.cube.cables t.cube.cells sites ports
local notation3 (prettyPrint := false) "chart" => reportLayout t.before t.after head ctrl
  t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "rows" => t.controlRows u.val head (tbl).ends ctrl (tbl).livePairs ports

/-- The issued row scan prepares its genuine assignment and its canonical
source in the original control memory. Its supplement agrees with the
submitted report traversal at the same physical emitter. -/
abbrev DispatchReportRows (pub : Arg → Word w) (control : Memory w) (payload : Fin sites → ReportBundle)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ) (prior after : ℕ → ℕ) (canonical : List (ReportCell chart)) : Prop :=
  let base := fun c => t.cube.cellBank+c*t.cube.cellStride
  let sup := fun c => prior ((tbl).ends+2*t.cube.cables+c)
  let size := fun c => prior ((tbl).livePairs+2*ports+c)
  let selected := sourceCells chart home payload u.val ((rows).owner after) base sup size digits
  let submitted := visitedReportRows rows after (sourceCell chart home payload base sup size digits)
  PreparedReportInput pub control selected t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart selected t.after.reportCursor ∧
    PreparedReportInput pub control canonical t.after.reportCursor description ∧
    ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart canonical t.after.reportCursor ∧
    t.before.tailWidths=(chart).tailWidths ∧ seedExtras canonical t.after.reportCursor=seedExtras submitted t.after.reportCursor

variable {bound : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : Visits t.id pub mac regs memory) (hdr : Fin sites → BundleHeader)
    (body original : Fin sites → List CellSparse.Factor) (bank : Fin sites → ℕ → Bool)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
    (axis : Fin (t.cube.n+1)) (description : ℕ)

local notation3 (prettyPrint := false) "payload" => fun j => physicalBundle (hdr j) (body j) (original j) (bank j)
local notation3 (prettyPrint := false) "empty" => fun j => physicalBundle (hdr j) (body j) (original j) (fun _ => false)
local notation3 (prettyPrint := false) "prog" =>
  t.openInputs u.val head (tbl).ends ctrl (tbl).livePairs ports sites bound home hdr
local notation3 (prettyPrint := false) "group" => t.bundleLayout head ctrl sites
local notation3 (prettyPrint := false) "owned" => readings V.owned.val.2.2
local notation3 (prettyPrint := false) "originals" => directoryCells group rows chart home empty
  (grouped group home empty (OpenSuffix.hostImage head owned)) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "memory₀" => V.reports.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings memory₀)

set_option maxHeartbeats 1800000 in
/-- The true control entry identifies its original frame address with the
local program frame. This reindexes the entire six-part dispatch readback
together with the original source directory. -/
theorem Visits.reportsAtObservedFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 originals t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart originals t.after.reportCursor) ∧
      SameReportCells originals canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtReturnedBank t u address home hdr body original bank digits axis description entry opened room
    prepared.1 canonical prepared.2 emitted pointer

local notation3 (prettyPrint := false) "resolvedRows" => directoryCells group rows chart home payload
  (grouped group home payload (OpenSuffix.hostImage head owned)) digits

set_option maxHeartbeats 1800000 in
/-- The pointwise report tests on a selected lookup already prepare its own
bundle bank. The observed frame transports that very list to the emitter. -/
theorem Visits.reportsAtMatchingFrame {prof initial written : ℕ → ℕ} {supplied : Fin t.cube.cells → ℕ}
    (entry : NativeEntry t.cube head ctrl axis R prof initial written)
    (opened : FrozenControlEntry t prog head (pub 0).val ctrl (tbl).ends w supplied written owned)
    (room : t.OpenRoom head (tbl).ends ctrl (tbl).livePairs ports sites (2^bound) w)
    (canonical : List (ReportCell chart))
    (prepared : (PreparedReportInput pub V.controls.val.2.2 resolvedRows t.after.reportCursor description ∧
      ReportAllocation t.before t.after (t.cube.cellWriter head ctrl axis) chart resolvedRows t.after.reportCursor) ∧
      SameReportCells resolvedRows canonical)
    {fit : (f).Fits w (readings memory₀)} {cells : t.fragments.cells=(f).cells}
    (emitted : SparseEmission t f memory₀ fit cells) (pointer : readings memory₀ ((pub 0).val+92)=ctrl) :
    DispatchReportRows t u (ports:=ports) address head home pub V.controls.val.2.2 payload digits axis description
      initial (readings emitted.output) canonical := by
  have atFrame := opened.frame
  subst head
  exact V.reportsAtDispatch t u address home payload digits axis description entry opened room
    prepared.1.1 prepared.1.2 canonical prepared.2 emitted pointer

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlannerSourceSlots

/-! # Original source slots on the installed planner report -/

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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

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

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁

local notation3 (prettyPrint := false) "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))

open Packing.RoutingOutputs BottomReports CellPacketGeometry TerminalCells

local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))

open CellPacketGeometry.History.Native GridHosts CellEntries
open Packing.CellAddressCircuit Packing.CellAddresses Packing.CellAddressPhysical

local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl (order₁)
local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "reported" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "origin" => Allocation.dest ((initial₁).next+7*(reported).candidates)
  cap₁ ((located₁).raw.reserve ceiling₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "ctl" => controlsBase origin (planner).cube.cables (planner).cube.cells
  (dir₁).entries ((dir₁).teams*(dir₁).sites)

/-- At the control address used by the planner's report lookup, each published
original pointer selects its sewn destination in the planner's cell bank. -/
theorem SignedCalendarAt.frozenPlannerPublishedSourceSlots
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    {ram : ℕ → ℕ}
    (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values history ram) :
    let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values history
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let ptr := fun i : Fin J₁ => (Sum.inl (Sum.inr i) : (tpl₁).Fields)
    ∃ args : (tpl₁).Fields → ℕ,
      Published dir (tpl₁).publicDepth (tpl₁).chunkDepth (ctl+37) (header*logWidth r₁ (l+1)) ptr args ram ∧
      ∀ i, args (ptr i)=(planner).cube.cellBank+(cell (host i)).val*(planner).cube.cellStride+
        (NativeDemands.destination N cell eid pid dir₁ host live (planner).p.privateGap (.inl i)).2 := by
  have same : task₁=planner := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  rw [cal.frozenPlannerReportControl grid qpos position chart reader chargeFit, ←same]
  exact cal.frozenIssuedPublishedSourceSlots grid qpos position chart reader chargeFit values history marked

end Diagonal

end BorderVNP
end Computability
end OAI

end
