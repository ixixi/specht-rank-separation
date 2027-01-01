module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0587
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0596
public import OAI.Computability.BorderVNP.PlaneProof.S0584
public import OAI.Computability.BorderVNP.PlaneProof.S0326
public import OAI.Computability.BorderVNP.PlaneProof.S0485B
public import OAI.Computability.BorderVNP.PlaneProof.S0570
public import OAI.Computability.BorderVNP.PlaneProof.S0614
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0614B
public import OAI.Computability.BorderVNP.PlaneProof.S0615
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0576
public import OAI.Computability.BorderVNP.PlaneProof.S0463B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedWriterInputs

/-! # The named writer inputs of the funded signed seed plan -/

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
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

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

local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "bounds" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local notation3 (prettyPrint := false) "words" => (geoSeed).eval x₁
local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "netAt(" vs "," h ")" =>
  EnrichedTape.network (pins := pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(vs)) rfl h
open Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- The terminal cable names index precisely the planner's padded array. -/
theorem SignedCalendarAt.frozenFundedCableCount (values : matrices) (hist : histAt(values)) :
    (coreAt(values,hist)).edgeRows=(cal.frozenPlannerTask grid qpos position chart reader chargeFit).cube.cables :=
  congrArg (fun task : SignedTaskArena.Layout => task.cube.cables)
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
/-- The topology, numerical field bound and routing image at the funded seed
use its actual core cell and site rows, including the original host and live-port maps. -/
noncomputable def SignedCalendarAt.frozenFundedWriterInputs (values : matrices) (hist : histAt(values))
    (ram : ℕ → ℕ) (packet : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist ram) :=
  let N := netAt(values,hist)
  let core := coreAt(values,hist)
  let original := originalDescriptionRows (plan₁).compiled.machine (leafAt(values)) hist dir₁ rfl order₁
  let live := (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
  let topology := (cal.frozenWriterTopology grid qpos position chart reader chargeFit values hist).down
  let same := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  let restored := (plan₁).frozen_routing_image tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ values
    x₁ hist dir₁ grid.sites_pos _ _ _ _ packet.1
  PLift.up (fundedWriterCableIndex (N:=N) (cell:=core.cell) (sites:=core.siteID) (edges:=core.edgeID)
    (ports:=core.portID) (old:=core.siteID ∘ original) (live:=core.portID ∘ live ∘ finProdFinEquiv.symm)
    same topology.1 (fun _ => rfl) topology.2 restored)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalDispatchReportReadback

/-! # The actual original and submitted rosters at one reached dispatch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyCellReports.ReportDirectory FiniteEvaluator FragmentRows TeamContraction
open BorderVNP.Cube Packing.RoutingOutputs

variable {R bundles ports bits w : ℕ} (a : SignedTaskArena.Layout) (u : Fin (R+1)) (address : ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {memory : Memory w}
    (V : SignedPrep.Visits a.id pub mac regs memory)
    (host : Fin bundles → Fin a.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin a.p.report.gadgets → Fin a.p.report.countWidth → Bool)
    (coord : Fin (a.cube.n+1)) (description : ℕ)

set_option quotPrecheck false
local notation "frame" => (pub 0).val
local notation "tbl" => bases address a.cube.cables a.cube.cells bundles
local notation "ctl" => controlsBase address a.cube.cables a.cube.cells bundles ports
local notation "directory" => a.bundleLayout frame ctl bundles
local notation "rows" => a.controlRows u.val frame (tbl).ends ctl (tbl).livePairs ports
local notation "layout₀" => reportLayout a.before a.after frame ctl a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop
local notation "prog" => a.openInputs u.val frame (tbl).ends ctl (tbl).livePairs ports bundles bits host (ReportBundle.header ∘ payload)
local notation "owned" => readings V.owned.val.2.2
local notation "control" => V.controls.val.2.2
local notation "middle" => grouped directory host payload (OpenSuffix.hostImage frame owned)
local notation "original" => directoryCells directory rows layout₀ host payload middle digits
local notation "f" => FragmentRows.Layout.fromFrame frame (readings V.reports.val.2.2)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 6000 in
/-- An independently prepared original directory fixes the actual emitted owners.
Reading the chronological submitted rows at that emitter gives the exact
prepared inputs, allocations and supplemental streams needed by both the
native packet constructor and the prefix clock. -/
theorem Visits.reportsAtDispatch {prof initial written : ℕ → ℕ} {supplied : Fin a.cube.cells → ℕ}
    (entry : NativeEntry a.cube frame ctl coord R prof initial written)
    (frames : FrozenControlEntry a prog frame frame ctl (tbl).ends w supplied written owned)
    (room : a.OpenRoom frame (tbl).ends ctl (tbl).livePairs ports bundles (2^bits) w)
    (seed : PreparedReportInput pub control original a.after.reportCursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ original a.after.reportCursor)
    (canonical : List (ReportCell layout₀)) (same : SameReportCells original canonical)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (emitted : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (frame+92)=ctl) :
    let after := readings emitted.output
    let base := fun c => a.cube.cellBank+c*a.cube.cellStride
    let sup := fun c => initial ((tbl).ends+2*a.cube.cables+c)
    let size := fun c => initial ((tbl).livePairs+2*ports+c)
    let selected := sourceCells layout₀ host payload u.val ((rows).owner after) base sup size digits
    let byCell := sourceCell layout₀ host payload base sup size digits
    let submitted := visitedReportRows rows after byCell
    PreparedReportInput pub control selected a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor ∧
      PreparedReportInput pub control canonical a.after.reportCursor description ∧
      ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ canonical a.after.reportCursor ∧
      a.before.tailWidths=(layout₀).tailWidths ∧
      seedExtras canonical a.after.reportCursor=seedExtras submitted a.after.reportCursor := by
  intro after base sup size selected byCell submitted
  have keep : CubeAllocation.HostRetention a.cube frame initial written owned :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have who := V.receivingOwners_at_native_emission a host (ReportBundle.header ∘ payload) coord room frames.placement
    frames.ready seed alloc emitted ptr entry keep
  have spell : original=selected := a.localDirectory_sourceCells u coord host payload prof initial written owned entry
    keep frames.placement room after who digits
  have chosenSeed : PreparedReportInput pub control selected a.after.reportCursor description := spell ▸ seed
  have chosenAlloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl coord) layout₀ selected a.after.reportCursor :=
    spell ▸ alloc
  have sourceSame : SameReportCells selected canonical := spell ▸ same
  have chrono : submitted=selected := visitedReportRows_scan rows after byCell
  exact ⟨chosenSeed,chosenAlloc,same.source_seed seed,same.source_allocation alloc,rfl,
    chrono.symm ▸ (sourceSame.seedExtras_eq chosenAlloc).symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSlottedWriterRoom

/-! # Cable and publication bounds before the frozen candidate runs -/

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
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


/-- The original seven-word publication lies before the geometry destination,
and all five cable words per edge lie before the cube header. These ranges
hold at the fixed calendar before a candidate exterior is selected. -/
theorem SignedCalendarAt.frozenSlottedWriterRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    fresh ≤ dest ∧ dest < 2^w₁ ∧ dest + 5*ar.cables ≤ ar.header.header := by
  intro ar dir tab fresh dest
  have dimensions := cal.frozenArgumentPublicationRoom grid qpos position chart reader chargeFit routing
  have controls := (cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing).2.2.1
  exact ⟨dimensions.1, dimensions.2.1, RoutingOutputs.cableEnd_of_controls controls⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupOriginalArgumentRanges

/-! # The original report slots and bodies throughout a frozen layout -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local notation "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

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
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local notation3 (prettyPrint := false) "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local notation3 (prettyPrint := false) "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "t₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local notation3 (prettyPrint := false) "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local notation3 (prettyPrint := false) "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local notation3 (prettyPrint := false) "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
open CellSparse.Packet.Source

local notation3 (prettyPrint := false) "originalBody" j =>
  cal.frozenWitness.seedStored position tag nameSite nameEdge namePort channels groups (orderJ j).2
local notation3 (prettyPrint := false) "privateOffset[" v "," h "," t "," j "]" =>
  (NativeDemands.destination (netAt[v,h]) (cellsAt[v,h])
    (FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[v,h]).rows.edge)
    (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    dir₁ (hostsAt[v,h]) (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding (t).p.privateGap (.inl j)).2
local notation3 (prettyPrint := false) "slotAt[" v "," h "," t "," j "]" =>
  (t).cube.cellBank+((cellsAt[v,h]) ((hostsAt[v,h]) j)).val*(t).cube.cellStride+privateOffset[v,h,t,j]
local notation "hdr" => header*logWidth r₁ (l+1)

/-- A site slot can contain a complete original box whenever its relative
end fits the receiving stride. -/
private theorem withinCellStop {bank cell stride cells offset span : ℕ}
    (inside : offset+span ≤ stride) (valid : cell+1 ≤ cells) :
    bank ≤ bank+cell*stride+offset ∧
    bank+cell*stride+offset+span ≤ bank+cells*stride := by
  have room := Nat.mul_le_mul_right stride valid
  rw [Nat.succ_mul] at room
  omega

/-- Before any routes or reports are chosen, every actual original input
box lies in its receiving cell and its body fits the transmitted short header. -/
theorem SignedCalendarAt.frozenFundedBoxBounds [Fact (8≤header)]
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ j : Fin J₁, ((task₁).cube.cellBank ≤ slotAt[values,history,task₁,j] ∧
      slotAt[values,history,task₁,j]+(dir₁).description ≤ (task₁).cube.stop) ∧
      hdr+(boxBody (originalBody j)).length ≤ (dir₁).description ∧
      (boxBody (originalBody j)).length < 2^hdr := by
  intro j
  let N := netAt[values,history]
  let cell := cellsAt[values,history]
  let host := hostsAt[values,history]
  let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
  let pid := (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
  let live := (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding
  have cells : Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))=(task₁).cube.cells := by
    change _ = CoverScale.sites (Cube D) (EnrichedOuter.depth schedule₀ (CoverScale.initialDepth (Cube D) r₁ (l+1)) T₁)
    rw [grid.depth_eq]
    rfl
  have span := cal.frozenSites_placement_extents grid qpos position chart reader chargeFit values history
  have ends := (NativeDemands.private_description_interval N cell eid pid dir₁ host live (task₁).p.privateGap j).2
  have paid := (span.2 (cell (host j))).2.trans_eq span.1.symm
  have room := cal.frozenSites_placed_siteRoom grid qpos position chart reader chargeFit (Fact.out (p:=8≤header))
    values history (fun _ _ => false) j
  have cap : (boxBody (originalBody j)).length ≤ (report₁).bodyCap := room.body
  have data := room.descriptionRoom
  have width := (cal.frozenSites_report_shape grid qpos position chart reader chargeFit).1
  have tail : (report₁).fieldWidth+(report₁).bodyCap ≤ (dir₁).description :=
    (Nat.le_add_right _ _).trans data
  have payload := (Nat.add_le_add_left cap (report₁).fieldWidth).trans tail
  have bodyFits : hdr+(boxBody (originalBody j)).length ≤ (dir₁).description := width ▸ payload
  exact ⟨withinCellStop (ends.trans paid) ((cell (host j)).isLt.trans_eq cells),bodyFits,
    (Nat.le_add_left _ _).trans_lt (bodyFits.trans_lt (cal.frozenDescription_headerRoom grid))⟩

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The same bounds at the exact planner addresses published in its original
slot table. The task transport preserves the complete source payload. -/
theorem SignedCalendarAt.frozenLookupOriginalArgumentRanges [Fact (8≤header)]
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ j : Fin J₁, ((planner).cube.cellBank ≤ slotAt[values,history,planner,j] ∧
      slotAt[values,history,planner,j]+(dir₁).description ≤ (planner).cube.stop) ∧
      hdr+(boxBody (originalBody j)).length ≤ (dir₁).description ∧
      (boxBody (originalBody j)).length < 2^hdr := by
  have same : task₁=planner := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit)
  rw [←same]
  exact cal.frozenFundedBoxBounds grid qpos position chart reader chargeFit values history

end Diagonal

end BorderVNP
end Computability
end OAI

end
