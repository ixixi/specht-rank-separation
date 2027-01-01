module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0624
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0623
public import OAI.Computability.BorderVNP.PlaneProof.S0621B
public import OAI.Computability.BorderVNP.PlaneProof.S0624B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlannerReportGeometryInputs

/-! # The registered geometry header and range on the signed planner -/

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

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000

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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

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

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


open RoutingISA.Evaluator.SignedPrep BorderVNP.Cube Physical

/-- The original candidate's geometry return supplies the destination,
output capacity and header for the planner's own cable and cell rectangle. -/
theorem SignedCalendarAt.frozenPlannerReportGeometryInputs
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {machine : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) machine headerBits before reg g after)
    {ar : CubeArena.Layout} {D₀ : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {budget dim : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R₁+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R₁+1)}
    {pins : Pins.Layout} {cellFields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8}
    {bank : Bank w₁} {mem : Memory w₁} {I : Type*} [Fintype I]
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {Port Operand : Type*} {widths : Port → ℕ} {net : Network dim Port widths}
    {cell : net.Site → Fin ar.cells} {recv : Operand → Fin ar.cells} {span : Operand → ℕ}
    (site : CandidateSite (X:=budget) ar D₀ pp lp word owner decl group (initial₁).frame (initial₁).next pins
      cellFields f guess pub mac bank mem host key sizes net cell recv span)
    {old : Fin 81 → Word w₁} {offset stride ctrl pad used cost : ℕ} {claims : List (List Bool)}
    {profile : Fin cap₁ → Bool} {out : Bank w₁}
    (attained : site.OnReturn old fresh₁ (table₁).size (located₁).outputs w₁ offset stride ctrl
      (List.ofFn profile) claims pad out after used cost) :
    let t := cal.frozenPlannerTask grid qpos position chart reader chargeFit
    let d := dir₁
    let origin := origin₁
    origin=Allocation.dest site.fresh site.profile.length site.gates site.outputs site.width ∧
      TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ site.outputs ∧
      Header (pub 0).val origin t.cube.cables t.cube.cells d.entries (readings site.geometry) := by
  have inputs := cal.frozenCandidateEmissionInputs grid qpos position chart reader chargeFit routing u held site attained
  let geometric := cal.frozenEarlyTask grid qpos position chart reader chargeFit
  let planned := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let equal := geometric.symm.trans planned
  exact ⟨inputs.2.1.trans (congrArg (fun start => Allocation.dest start site.profile.length
    site.gates site.outputs site.width) inputs.1.symm),
    (congrArg (fun t : SignedTaskArena.Layout => TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells
      (dir₁).entries ((dir₁).teams*(dir₁).sites) 37 0 ≤ site.outputs) equal).mp inputs.2.2.1,
    (congrArg (fun t : SignedTaskArena.Layout => Header (pub 0).val origin₁ t.cube.cables t.cube.cells
      (dir₁).entries (readings site.geometry)) equal).mp inputs.2.2.2⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlannerReportCoordinates

/-! # The planner's registered owner acts on the actual funded packet's coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Cube.Physical Packing.RoutingOutputs

private def fieldOf (e : Expr) (head field : Name) : MetaM Expr := do
  let some term ← whnfUntil e head | throwError "expected {head} when reading {field}"
  let mut binders := (← getConstInfo head).type
  for x in term.getAppArgs do
    if binders.bindingName! == field then return x
    binders := binders.bindingBody!
  throwError "missing coordinate {field} in {head}"

private def right (p : Expr) : MetaM Expr := do
  let some e ← whnfUntil (← inferType p) ``Eq | throwError "expected equality at the packet coordinates"
  return e.getAppArgs[2]!

private def fundedCoordinates (statement : Bool) : MetaM Expr := do
  let native ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_meanOwner
  let planner ← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_plannerMeanOwner
  let packet ← mkConstWithLevelParams ``SignedCalendarAt.frozenWriter_packetLabel
  forallTelescope (← inferType native) fun xs _ => do
    let nativeOwner ← right (mkAppN native xs)
    let plannedOwner ← right (mkAppN planner xs)
    let receiver ← fieldOf nativeOwner ``greedyOwner `recv
    let bounds ← fieldOf receiver ``NativeDemands.receiver `bounds
    let atPacket := mkAppN packet (xs.push bounds)
    let some labels ← whnfUntil (← inferType atPacket) ``Eq | throwError "expected the actual funded packet label"
    let label := labels.getAppArgs[1]!
    let plannedLabel ← fieldOf plannedOwner ``greedyOwner `label
    let plannedReceiver ← fieldOf plannedOwner ``greedyOwner `recv
    let widths ← fieldOf nativeOwner ``greedyOwner `dataWidth
    let plannedWidths ← fieldOf plannedOwner ``greedyOwner `dataWidth
    let p ← mkEq label plannedLabel
    let q ← mkEq receiver plannedReceiver
    let r ← mkEq widths plannedWidths
    if statement then mkForallFVars xs (mkAnd p (mkAnd q r))
    else
      let raw := mkApp4 (mkConst ``And.intro) p (mkAnd q r) atPacket
        (mkApp4 (mkConst ``And.intro) q r (← mkEqRefl receiver) (← mkEqRefl widths))
      mkLambdaFVars xs raw

set_option maxRecDepth 15000
set_option maxHeartbeats 5200000
local elab "fundedCoordinateStatement%" : term => fundedCoordinates true

/-- The packet label and the original receiver and row widths agree with the
coordinate functions of the planner's registered greedy owner. -/
abbrev SignedCalendarAt.PlannerReportCoordinates : Prop := fundedCoordinateStatement%

/-- The calibration reindexes the genuine ordered packet with the same
labels, receiving cells and incoming widths used by the native argument window. -/
theorem SignedCalendarAt.frozenPlannerReportCoordinates : SignedCalendarAt.PlannerReportCoordinates := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fundedCoordinates false)
    Lean.Elab.Tactic.replaceMainGoal []


end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRecordedEmissionInputs

/-! # The emission operands stored in an original candidate return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

/-- Locate a parameter of the usual emission theorem in the corresponding
native record. The profile is stored in the inner `List.ofFn` argument. -/
private def recordedArgument (v : Expr) (patterns actual : Array Expr) : MetaM Expr := do
  for (p,j) in patterns.zipIdx do
    if let some atArg := p.getAppArgs.idxOf? v then
      return actual[j]!.getAppArgs[atArg]!
  for (p,j) in patterns.zipIdx do
    for (nested,i) in p.getAppArgs.zipIdx do
      if let some k := nested.getAppArgs.idxOf? v then
        let .const head _ := nested.getAppFn | throwError "expected a recorded field application"
        let field := actual[j]!.getAppArgs[i]!
        let some original ← whnfUntil field head | throwError "expected the recorded field {head}"
        return original.getAppArgs[k]!
  throwError "parameter {v} is absent from the three recorded inputs"

private def recordedEmission (head u held site attained : Expr) : MetaM Expr := do
  let prec ← getConstInfo ``SignedCalendarAt.frozenCandidateEmissionInputs
  let tail ← forallTelescope prec.type fun binders _ => do
    let labels ← binders.mapM fun v => do pure (← getFVarLocalDecl v).userName
    let index (n : Name) : MetaM Nat := do
      let some i := labels.idxOf? n | throwError "expected emission parameter {n}"
      return i
    let start ← index `u
    let positions ← #[`held,`site,`attained].mapM index
    let supplied := #[held,site,attained]
    let patterns ← positions.mapM fun i => inferType binders[i]!
    let actual ← (patterns.zip supplied).mapM fun (pattern,term) => do
      let .const name _ := pattern.getAppFn | throwError "expected a native record type"
      let some native ← whnfUntil (← inferType term) name | throwError "expected the native record {name}"
      return native
    -- The host, port and operand universes are fixed by the stored site.
    let .const callee levels := head.consumeMData.getAppFn | throwError "expected the usual partially applied emission proof"
    unless callee == prec.name do throwError "expected the native emission theorem"
    for (pattern,native) in patterns.zip actual do
      for (symbol,level) in pattern.getAppFn.constLevels!.zip native.getAppFn.constLevels! do
        let expected := symbol.instantiateParams prec.levelParams levels
        unless ← isDefEq (mkSort expected) (mkSort level) do throwError "incompatible native input universe"
    let mut args := #[]
    for i in [start+1:binders.size] do
      if let some j := positions.idxOf? i then
        args := args.push supplied[j]!
      else
        args := args.push (← recordedArgument binders[i]! patterns actual)
    return args
  return mkAppN (mkApp head u) tail

/-- Apply the usual emission proof at a selected held state, site, and return. -/
elab (name := emissionOnOriginal) "emissionOnOriginal% " head:term "," u:term "," held:term "," site:term "," attained:term : term => do
  recordedEmission (← elabTerm head none) (← elabTerm u none) (← elabTerm held none)
    (← elabTerm site none) (← elabTerm attained none)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedSourceChart

/-! # The original funded report chart at the issued argument address -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports
open Packing.RoutingOutputs

private theorem controlOfNetwork (installed planner : Layout) (cells cables origin entries ports : ℕ)
    (same : installed.withNetwork cells cables=planner) :
    controlsBase origin planner.cube.cables planner.cube.cells entries ports =
      controlsBase origin cables cells entries ports := by
  subst planner
  rfl

private theorem changeChartControl (pre : BeforeTasks) (post : AfterTasks)
    (frame control issued h H body zeroAddr : ℕ) (original : ReportLayout)
    (same : control=issued) (chart : original=reportLayout pre post frame control h H body zeroAddr) :
    original=reportLayout pre post frame issued h H body zeroAddr := by
  subst issued
  exact chart

private def applied (x : Expr) (head : Name) : MetaM Expr := do
  let some app ← whnfUntil x head | throwError "expected {head} in the funded chart"
  return app

/-- The existing boot theorem records the original chart and native control word.
Read its actual operands and transport only the cable and cell counts of that word. -/
private def chartAtIssuedControl : MetaM Expr := do
  let boot ← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalPlannerLayout_on_boot
  forallTelescopeReducing (← inferType boot) fun xs result => do
    let some cut ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `chargeFit)
      | throwError "expected the calibrated reader before the chosen team"
    let shape := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask_eq) (xs.extract 0 (cut+1))
    let geometry := (← applied (← inferType shape) ``Eq).getAppArgs
    let network := (← applied geometry[1]! ``Layout.withNetwork).getAppArgs
    let sides := (← applied result ``Eq).getAppArgs
    let chart := (← applied sides[2]! ``reportLayout).getAppArgs
    let pointer := (← applied chart[3]! ``controlsBase).getAppArgs
    let move := mkAppN (← mkConstWithLevelParams ``controlOfNetwork)
      #[network[0]!,geometry[2]!,network[1]!,network[2]!,pointer[0]!,pointer[3]!,pointer[4]!,shape]
    let target := mkAppN (mkConst ``controlsBase)
      #[pointer[0]!,network[2]!,network[1]!,pointer[3]!,pointer[4]!]
    let proof := mkAppN (← mkConstWithLevelParams ``changeChartControl)
      (chart.extract 0 4 ++ #[target] ++ chart.extract 4 chart.size ++ #[sides[1]!,move,mkAppN boot xs])
    mkLambdaFVars xs proof

set_option maxRecDepth 12000
set_option maxHeartbeats 2300000

local elab "fundedSourceChart%" : term => do inferType (← chartAtIssuedControl)

/-- The emitted report chart at all original calibration parameters and startup states. -/
abbrev SignedCalendarAt.FundedChartAtIssuedControl : Prop := fundedSourceChart%

/-- At each actual team boot, the recorded report layout uses the issued control
pointer for the published cable and cell counts of that same planner. -/
theorem SignedCalendarAt.frozenFundedLayoutAtIssuedControl : SignedCalendarAt.FundedChartAtIssuedControl := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← chartAtIssuedControl)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end
