module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0701
public import OAI.Computability.BorderVNP.PlaneProof.S0705
public import OAI.Computability.BorderVNP.PlaneProof.S0688B
public import OAI.Computability.BorderVNP.PlaneProof.S0687B
public import OAI.Computability.BorderVNP.PlaneProof.S0490B
public import OAI.Computability.BorderVNP.PlaneProof.S0696
public import OAI.Computability.BorderVNP.PlaneProof.S0702B
public import OAI.Computability.BorderVNP.PlaneProof.S0697
public import OAI.Computability.BorderVNP.PlaneProof.S0705B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMixedOnOriginalReports

/-! # The returned report memory on the original registered fields and teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.OriginalRegisteredMixed
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator TeamContraction FiniteEvaluator SignedPrep
set_option maxRecDepth 26000
set_option maxHeartbeats 24000000
set_option synthInstance.maxSize 4000
set_option cleanup.letToHave false

private def headed (term : Expr) (n : Name) : MetaM Expr := do
  let some e ← whnfUntil term n | throwError "expected {n} in the original report"
  return e

private def number (type : Expr) (n : Name) : MetaM Nat := do
  forallTelescope type fun xs _ => do
    let some i ← xs.findIdxM? (fun x => return (← x.fvarId!.getUserName) == n) | throwError "missing {n}"
    return i

private def argument (term : Expr) (n : Name) : MetaM Expr := do
  let info ← getConstInfo term.getAppFn.constName!
  let i ← number info.type n
  return term.getAppArgs[i]!

private def project (term : Expr) (i : Nat) : MetaM Expr := do
  let type ← whnf (← inferType term)
  let some name := type.getAppFn.constName? | throwError "missing original record at {i}"
  return mkProj name i term

private def field (op : Name) (val : Expr) : MetaM Expr := do
  let some spec ← getProjectionFnInfo? op | throwError "not an original field: {op}"
  let type ← whnf (← inferType val)
  return mkProj type.getAppFn.constName! spec.i val

private def chosenReport (found : Expr) : MetaM Expr := do
  let mut w := mkProj ``And 0 found
  for _ in [0:2] do
    let e ← headed (← inferType w) ``Exists
    w := mkAppN (Lean.mkConst ``Classical.choose_spec e.getAppFn.constLevels!) (e.getAppArgs.push w)
  let p ← headed (← inferType w) ``Nonempty
  return mkAppN (Lean.mkConst ``Classical.choice p.getAppFn.constLevels!) (p.getAppArgs.push w)

private def abstractAt (xs : Array Expr) (result : Expr × Expr) : MetaM (Expr × Expr) := do
  return (← mkLambdaFVars xs result.1, ← mkForallFVars xs result.2)

private def letAt (n : Name) (v : Expr) (act : Expr → TermElabM (Expr × Expr)) : TermElabM (Expr × Expr) := do
  withLetDecl n (← inferType v) v fun x => do
    let (proof, goal) ← act x
    return (← mkLetFVars #[x] proof (generalizeNondepLet := false),
      ← mkLetFVars #[x] goal (generalizeNondepLet := false))

private def atTeam (locate f route input endRows starts active id cube u C visit host : Expr) :
    TermElabM (Expr × Expr) := do
  let us ← exprToSyntax u
  let atV ← exprToSyntax visit
  let c ← exprToSyntax C
  let receipt ← elabTerm (← `(preparedOnAttainedOwner% $c $atV $us)) none
  letAt `prepared receipt fun prepared => do
    let earlier := mkProj ``And 0 prepared
    let same := mkProj ``And 1 prepared
    let sa ← headed (← inferType same) ``SignedPrep.SameReportCells
    let chart ← argument sa `l
    let cells ← argument sa `cs
    let Ctype ← headed (← inferType C) ``SignedPrep.ReturnedCandidateReports
    let raw ← argument Ctype `raw
    let declaration := mkApp2 (← mkConstWithLevelParams ``SignedPrep.decodedBroadcast) cube raw
    let axis := mkProj ``Prod 0 declaration
    let U ← exprToSyntax starts
    let op ← exprToSyntax id
    let run ← exprToSyntax (mkApp active u)
    let V ← elabTerm (← `(PinStart.visits $op $U $run)) none
    let advance ← field ``SignedPrep.Visits.controls V
    let reported ← field ``SignedPrep.Visits.reports V
    let opened := mkProj ``And 1 (← field ``SignedPrep.ReturnedCandidateReports.opened C)
    let (sections,ready) ← withLocalDeclD `v (← inferType u) fun v => do
      let entry ← exprToSyntax (mkApp opened v)
      let ok ← elabTerm (← `(($entry).ready)) none
      let rt ← headed (← inferType ok) ``OpenSuffix.Ready
      return (← mkLambdaFVars #[v] rt.getAppArgs[0]!, ← mkLambdaFVars #[v] ok)
    let entry ← exprToSyntax (mkApp opened u)
    let pos ← elabTerm (← `(originalPaidPlacement% $entry)) none
    let read := mkAppN locate #[route,input,endRows,u,advance,reported,sections,ready,pos,axis,chart,cells,same,
      mkProj ``And 0 earlier,mkProj ``And 1 earlier,mkApp host f]
    let goal ← headed (← inferType read) ``Exists
    return (read,goal)

private def atField (f host candidate : Expr) (calibrated : Array Expr) : TermElabM (Expr × Expr) := do
  letAt `originalReport (mkApp candidate f) fun found => do
    letAt `C (← chosenReport found) fun C => do
      let visit := mkProj ``And 1 found
      let eq ← headed (← inferType visit) ``Eq
      let endRows := eq.getAppArgs[1]!
      let actual ← headed endRows ``PinStart.ownedVisits
      let starts ← argument actual `S
      let active ← argument actual `p
      let id ← argument actual `id
      let cube ← argument actual `ar
      let tail ← project f 1
      let history ← project tail 0
      let route ← project (← project (← project tail 1) 0) 0
      let input ← project f 0
      let locate ← project (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostReportAtCells)
        (calibrated.push history)) 1
      let teams ← whnf (← inferType starts)
      withLocalDeclD `u teams.bindingDomain! fun u => do
        let observed ← atTeam locate f route input endRows starts active id cube u C visit host
        abstractAt #[u] observed

private def compileReport : TermElabM Expr := do
  let source ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let n := (← number source.type `reports)+1
  forallBoundedTelescope source.type (some n) fun cal _ => do
    let checks := mkAppN (← mkConstWithLevelParams source.name) cal
    let candidate := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) cal
    let host := mkProj ``PLift 0 (mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedHostSourceOnOriginalReports) cal)
    let fixed ← forallBoundedTelescope (← inferType checks) (some 3) fun _ checked => do
      let eligible ← headed checked ``SignedCalendarAt.FrozenRouteChecks
      let valuesAt ← number (← getConstInfo ``SignedCalendarAt.FrozenRouteChecks).type `values
      return eligible.getAppArgs.extract 0 (valuesAt+1)
    let fieldType ← whnf (← inferType candidate)
    let (proof,goal) ← withLocalDeclD `f fieldType.bindingDomain! fun f => do
      let value ← atField f host candidate fixed
      abstractAt (cal.push f) value
    synthesizeSyntheticMVarsNoPostponing
    let proof := ShareCommon.shareCommon (← instantiateMVars proof)
    let goal := ShareCommon.shareCommon (← instantiateMVars goal)
    unless !proof.hasMVar && !goal.hasMVar && !proof.hasFVar && !goal.hasFVar && !proof.hasSorry do
      throwError "unresolved original report arguments"
    let binder := mkLambda `p .default (mkSort .zero) (mkBVar 0)
    return mkAppN (Lean.mkConst ``PSigma.mk [.succ .zero,.zero]) #[mkSort .zero,binder,goal,proof]

local elab "registeredMixedReport%" : term => compileReport
private noncomputable def registeredMixedReport : PSigma (fun statement : Prop => statement) := registeredMixedReport%
end Diagonal.OriginalRegisteredMixed

namespace Diagonal
open OriginalRegisteredMixed

/-- For each original field and team, the reached report supplies its actual mixed scan, read
locations and received cells from the same registered host. -/
theorem SignedCalendarAt.mixedReportOnOriginalReports : registeredMixedReport.1 := registeredMixedReport.2
end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupReports

/-! # Returned reports for the actual physical lookup selected by the calendar -/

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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

open Lean Meta Elab Term in
/-- Retain the frame's fully observed type parameters in the five component proofs. -/
local elab "reportsFromObservations%" pubEvidence:term:max capEvidence:term:max openEvidence:term:max
    deliveryEvidence:term:max launchEvidence:term:max : term <= goal => do
  let targetName := ``PreparationFrame.CandidateReportsOnReplay
  let theoremName := ``PreparationFrame.candidateReportsOnReplay_ofTests
  let some reached ← whnfUntil goal targetName | throwError "expected a returned frame"
  let known ← #[pubEvidence,capEvidence,openEvidence,deliveryEvidence,launchEvidence].mapM (fun source => elabTerm source none)
  let c ← getConstInfo theoremName
  forallTelescope c.type fun ps result => do
    let some formal ← whnfUntil result targetName | throwError "expected the five reports' joint frame"
    let levels := c.levelParams.map fun n =>
      (formal.getAppFn.constLevels!.zip reached.getAppFn.constLevels!).lookup (.param n)
    if levels.any Option.isNone then throwError "missing a frame universe"
    let mut data : Std.HashMap FVarId Expr := {}
    for p in formal.getAppArgs, e in reached.getAppArgs do
      if p.isFVar then data := data.insert p.fvarId! e
    let mut assembled := Lean.mkConst theoremName (levels.filterMap id)
    for p in ps.extract 0 (ps.size - known.size) do
      let some op := data[p.fvarId!]? | throwError "missing real frame operand {←p.fvarId!.getUserName}"
      assembled := mkApp assembled op
    return mkAppN assembled known

set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
/-- The independent observations at the selected calendar lookup combine on
the same returned frame, routed assignment and report memory. -/
theorem SignedCalendarAt.lookupReports_of_tests
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (publication : cal.LookupReportPublicationAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (capacity : cal.LookupReportCapacityAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (openingProof : cal.LookupReportOpeningAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (originals : cal.LookupBundleDeliveryAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    (privateArgs : cal.LookupReportArgumentsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
    : cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed := by
  exact reportsFromObservations% publication capacity openingProof originals privateArgs

set_option cleanup.letToHave false in
set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
/-- The actual selected lookup opens the installed columns, reads all owned
originals and launches its private arguments on every returning assigned row. -/
theorem SignedCalendarAt.frozenLookupReports [Fact (8≤header)]
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed := by
  have publication := cal.frozenLookupReportPublication oper qpos position chart reader chargeFit values h i hist claim raw allowed
  have capacity := cal.frozenLookupReportCapacity oper qpos position chart reader chargeFit values h i hist claim raw allowed
  have opened := cal.frozenLookupReportOpening oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity
  have delivered := cal.frozenLookupBundleDelivery oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity opened
  have launched := cal.frozenLookupReportArguments oper qpos position chart reader chargeFit values h i hist claim raw allowed publication capacity opened delivered
  exact cal.lookupReports_of_tests oper qpos position chart reader chargeFit values h i hist claim raw allowed
    publication capacity opened delivered launched

end Diagonal

end BorderVNP
end Computability
end OAI

end
