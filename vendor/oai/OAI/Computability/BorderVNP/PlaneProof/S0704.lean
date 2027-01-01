module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0695
public import OAI.Computability.BorderVNP.PlaneProof.S0701
public meta import OAI.Computability.BorderVNP.PlaneProof.S0701
public import OAI.Computability.BorderVNP.PlaneProof.S0699
public import OAI.Computability.BorderVNP.PlaneProof.S0699B
public import OAI.Computability.BorderVNP.PlaneProof.S0687B
public import OAI.Computability.BorderVNP.PlaneProof.S0635B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarReportProgramTerm

/-! # Assembling the native pin at its authenticated original report inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta

/-- The original packet, cost and registration operators have the same calendar indices. Some
of them additionally need the numerical header bound immediately before the table values. -/
private def reportArity (op : Expr) (stored : Bool) : MetaM Nat := do
  let simple := if stored then 53 else 52
  forallBoundedTelescope (← inferType op) (some simple) (whnfType:=true) fun xs _ => do
    unless xs.size == simple do throwError "the operator omits an original calendar coordinate"
    let last := (← xs.back!.fvarId!.getDecl).userName.eraseMacroScopes
    if stored then
      if last == `stored then return simple
      if last == `reports || last == `replay then return simple+1
    else
      if last == `reports || last == `replay then return simple
      if last == `h then return simple+1
    throwError "unexpected original report coordinate {last}"

/-- Construct the kernel term for one native execution. Its measured time comes from these
writer requests, its sparse calls from these sites, and its registered returns from the same
measured original source. With a stored argument, all three operators see the very same family.
Sharing the resulting telescope keeps the complete dependent result practical to export. -/
def SignedCalendarAt.checkedOriginalReportProgram (siteName requestName runName : Name)
    (stored : Bool) : MetaM Expr := do
  let site ← mkConstWithLevelParams siteName
  let request ← mkConstWithLevelParams requestName
  let run ← mkConstWithLevelParams runName
  let siteSize ← reportArity site stored
  let requestSize ← reportArity request stored
  let runSize ← reportArity run stored
  let size := max siteSize (max requestSize runSize)
  let donor := if siteSize == size then site else if requestSize == size then request else run
  forallBoundedTelescope (← inferType donor) (some size) (whnfType:=true) fun xs _ => do
    let simple := if stored then 53 else 52
    let ordinary ← if size == simple then pure xs else do
      let index := size - (if stored then 5 else 4)
      unless (← inferType xs[index]!).isAppOfArity ``Fact 1 do
        throwError "the calendar header bound is missing"
      pure (xs.extract 0 index ++ xs.extract (index+1) size)
    let common := if stored then ordinary.pop else ordinary
    let select (arity : Nat) := if arity == size then xs else ordinary
    let valid := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports) common
    let calls := mkAppN site (select siteSize)
    let requests := mkAppN request (select requestSize)
    let clock := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.clockFromOriginalRequests)
      (common.push requests)
    let registered := mkAppN run ((select runSize).push clock)
    let wired := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedExecutionAtReportedPost)
      (common.pop ++ #[valid,clock,calls,registered,requests])
    let ctx ← instantiateLCtxMVars (← getLCtx)
    let .ok result := Kernel.check (← getEnv) ctx wired
      | throwError "the original site, paid writer and source runs do not fit the selected pin"
    unless (← whnfUntil result ``ChosenReader.WiredPinExecution).isSome do
      throwError "expected a complete native wired execution"
    let (claim,program) := ShareCommon.shareCommon' (← mkForallFVars xs result, ← mkLambdaFVars xs wired)
    let level ← getLevel claim
    let sort := mkSort level
    return mkAppN (mkConst ``PSigma.mk [level.succ,level])
      #[sort,mkLambda `Result .default sort (mkBVar 0),claim,program]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportPayment

/-! # The native paid report operation at an original lookup site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000

private def selectObservedCharge := SignedCalendarAt.onEarlierReportedSite
  ``SignedCalendarAt.chargeReportAtOriginalSelection

local elab "observedChargeStatement%" : term => do inferType (← selectObservedCharge)
/-- The report operator on the physical field selected from this returned family. -/
abbrev SignedCalendarAt.ChargeAtEarlierReportedSite : Prop := observedChargeStatement%
/-- Feed the true selected frame and exterior of each returned field to its clock proof. -/
theorem SignedCalendarAt.chargeAtEarlierReportedSite : SignedCalendarAt.ChargeAtEarlierReportedSite := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← selectObservedCharge)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarBeforeDispatchOnOriginalReports

/-! # Allocated report rows on the original registered candidate before sparse emission -/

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
attribute [local irreducible] stretch Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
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

local notation "R₁" => b.physical.teamsPred (l+1)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


open RoutingISA.Evaluator.SignedPrep

private def retainOriginalRows {P : Prop} (prepared : P) : PSigma (fun goal : Prop => goal) :=
  ⟨P,prepared⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
set_option cleanup.letToHave false in
private noncomputable def SignedCalendarAt.originalRowsOnReports : PSigma (fun goal : Prop => goal) :=
  let reports := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit
  retainOriginalRows <| fun values h reportsAt f (u : Fin (R₁+1)) =>
    let report := reports values h reportsAt f
    let actual := report.1.choose_spec.choose_spec.some
    preparedOnAttainedOwner% actual (report.2) u

/-- Given all original report observations for the field, each receiving team has
its allocated native report input and agreement with the routed source cells. -/
theorem SignedCalendarAt.receivedBeforeDispatchOnOriginalReports :
    (cal.originalRowsOnReports oper qpos position chart reader chargeFit).1 :=
  (cal.originalRowsOnReports oper qpos position chart reader chargeFit).2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
set_option cleanup.letToHave false in
private noncomputable def SignedCalendarAt.allocatedRowsOnReports : PSigma (fun goal : Prop => goal) :=
  let prepared := cal.receivedBeforeDispatchOnOriginalReports oper qpos position chart reader chargeFit
  retainOriginalRows <| fun values h reportsAt f u => (prepared values h reportsAt f u).1

/-- On the same family of report observations, the native control return prepares and
allocates its original rows before sparse emission on every issued prefix. -/
theorem SignedCalendarAt.beforeDispatchOnOriginalReports :
    (cal.allocatedRowsOnReports oper qpos position chart reader chargeFit).1 :=
  (cal.allocatedRowsOnReports oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalStoredCoordinateInputs

/-! # The four coordinates of a stored report on the original inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.Evaluator

private theorem savedCoordinates {A B C W : Type*}
    (a : A) (b : B) (c : C) (w : W) (originalDecl : A)
    {packetLabel plannedLabel : B} {receiver plannedReceiver : C} {width plannedWidth : W}
    (registered : packetLabel = plannedLabel ∧ receiver = plannedReceiver ∧ width = plannedWidth)
    (declaration : a = originalDecl) (label : b = packetLabel) (recv : c = receiver)
    (incoming : w = width) :
    (a, b, c, w) = (originalDecl, plannedLabel, plannedReceiver, plannedWidth) :=
  Prod.ext declaration <| Prod.ext (label.trans registered.1) <|
    Prod.ext (recv.trans registered.2.1) (incoming.trans registered.2.2)

/-- Decode the actual route of this field, with the grid's own owner function. -/
private def recordedDeclaration (point : SignedCalendarAt.StoredReportPoint) : MetaM Expr := do
  let planner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerTask) point.chart
  let cube ← mkProjection planner `cube
  let routing := mkProj ``Subtype 0 (mkProj ``Sigma 0 (mkProj ``Sigma 1 (mkProj ``Sigma 1 point.field)))
  let some routed ← whnfUntil (← inferType routing) ``Cube.Physical.NativeAssignments.Routed
    | throwError "expected the original field's routed assignment"
  let owners := routed.getAppArgs.back!
  let published ← mkAppM ``SignedPrep.routeBroadcast #[cube, owners, routing]
  return mkApp2 (← mkConstWithLevelParams ``SignedPrep.decodedBroadcast) cube (mkProj ``Subtype 0 published)

private def coordinateInputs (point : SignedCalendarAt.StoredReportPoint) : MetaM Expr := do
  let .forallE name target _ _ ← whnf point.payerType | throwError "expected the report coordinates"
  unless name.eraseMacroScopes == `coordinates do throwError "expected the coordinate input of the payer"
  let registered := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerReportCoordinates) point.history
  let fields ← #[`declaration, `label, `recv, `incoming].mapM (mkProjection point.report)
  let proof ← mkAppM ``savedCoordinates (fields ++ #[← recordedDeclaration point, registered])
  forallBoundedTelescope (← inferType proof) (some 4) fun saved _ => do
    mkLambdaFVars saved (mkExpectedPropHint (mkAppN proof saved) target)

set_option maxRecDepth 20000
set_option maxHeartbeats 7400000
set_option cleanup.letToHave false

open Lean.Elab.Term in
local elab "originalStoredCoordinates%" : term => SignedCalendarAt.withStoredReportOnOriginalInputs coordinateInputs

private def coordinateStatement {P : Prop} (h : P) : PSigma fun p : Prop => p := ⟨P, h⟩

private noncomputable def originalStoredCoordinates : PSigma fun p : Prop => p :=
  coordinateStatement originalStoredCoordinates%

/-- For every field and team on the original report inputs, the four saved equalities
give the payer its declaration, packet label, receiving cell and incoming row width. -/
theorem SignedCalendarAt.paidCoordinatesAtOriginalInputs : originalStoredCoordinates.1 :=
  originalStoredCoordinates.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalStoredMarkInputs

/-! # Mark bounds on the actual rows of a stored original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta

private partial def markedOperand (type : Expr) : MetaM Expr := do
  let .forallE name domain rest info ← whnf type |
    throwError "the original report payer has no mark bound"
  if name.eraseMacroScopes == `marked then return domain
  withLocalDecl name info domain fun x => markedOperand (rest.instantiate1 x)

private def sourceRowsIn (target : Expr) : MetaM (Array Expr) :=
  forallBoundedTelescope target (some 2) fun row _ => do
    unless row.size == 2 do throwError "expected an original row and its membership"
    let membership ← inferType row[1]!
    let some source := membership.getAppArgs.find? (fun x =>
        x.getAppFn.constName? == some ``DiagonalTallyCellReports.ReportDirectory.sourceCells) |
      throwError "the payer does not refer to the original report's source cells"
    return source.getAppArgs

private def originalReportMarkBounds : MetaM Expr :=
  withStoredReportOnOriginalInputs fun point => do
    let target ← markedOperand point.payerType
    let rows ← sourceRowsIn target
    -- The owner's memory, like the layout, comes from the payer. Its read bank
    -- is the output of the sparse emission saved in this same report.
    let #[_, cells, layout, home, payload, team, owner, external, supply, widths, digits] := rows |
      throwError "incomplete original report directory"
    withLocalDeclD `bank point.bankType fun bank => do
      let useMarks := mkAppN point.markBounds
        #[bank,cells,layout,home,team,owner,external,supply,widths,digits,payload]
      let .forallE name domain _ info ← whnf (← inferType useMarks) |
        throwError "expected the saved equality of the original payload"
      withLocalDecl name info domain fun saved => do
        mkLambdaFVars #[bank,saved] (mkExpectedPropHint (mkApp useMarks saved) target)

open Lean.Elab.Term in
local elab "originalReportMarkBounds%" : term => originalReportMarkBounds

private def savedMarkBound {P : Prop} (h : P) : PSigma (fun p : Prop => p) := ⟨P,h⟩

private noncomputable def markBoundAtOriginalReport : PSigma (fun p : Prop => p) :=
  savedMarkBound originalReportMarkBounds%

/-- For every original field and team, the saved equality of its report payload
bounds each retained mark's parameter by the word capacity and its position
by the word width, on the exact rows used by the payer. -/
theorem paidMarkBoundsAtOriginalInputs : markBoundAtOriginalReport.1 := markBoundAtOriginalReport.2

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end
