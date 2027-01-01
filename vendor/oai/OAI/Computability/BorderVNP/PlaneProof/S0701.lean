module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0699
public import OAI.Computability.BorderVNP.PlaneProof.S0695B
public import OAI.Computability.BorderVNP.PlaneProof.S0655B
public import OAI.Computability.BorderVNP.PlaneProof.S0676B
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0663B
public import OAI.Computability.BorderVNP.PlaneProof.S0622
public import OAI.Computability.BorderVNP.PlaneProof.S0636
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarClockFromOriginalRequests

/-! # The chosen signed clock from native writer requests on the original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option maxRecDepth 26000
set_option maxHeartbeats 25600000
set_option cleanup.letToHave false

/-- Instantiate the leading binders in the stored native family in a single substitution.
This preserves its actual request domain, including the physical route and clock. -/
private def onOriginalOperands (family : Expr) (operands : Array Expr) : MetaM Expr := do
  let mut tail := family
  for _ in operands do
    let .forallE _ _ body _ := tail.consumeMData | return ← instantiateForall family operands
    tail := body
  return tail.instantiateRev operands

/-- Retain the name of the original report family in the public replay operation. -/
private def nameOriginalReplay : Expr → Expr
  | .forallE n t body bi =>
    .forallE (if n.eraseMacroScopes == `reports then `replay else n) t (nameOriginalReplay body) bi
  | e => e

/-- Read the same grid, source tables, pin and entries as the actual report checker.
The final proposition and its proof use the same bound request. -/
private def clockOnOriginalRequests : MetaM (List Name × Expr × Expr) := do
  let route ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let issuance ← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests
  let clock ← mkConstWithLevelParams ``SignedCalendarAt.frozenChosenClockOfWriterPost
  let .defnInfo native ← getConstInfo ``SignedCalendarAt.NominalIssuedPostMap
    | throwError "expected the native writer's original request family"
  let .defnInfo chosen ← getConstInfo ``SignedCalendarAt.WriterPostChosenClockRequest
    | throwError "expected the chosen clock request at the frozen pin"
  let routeType := nameOriginalReplay route.type
  forallBoundedTelescope routeType (some routeType.getForallArity) fun allInputs result => do
    unless result.isAppOf ``SignedCalendarAt.FrozenRouteChecks do
      throwError "expected the selected calendar's actual route checks"
    let actual := result.getAppArgs
    unless allInputs.size ≥ 3 && actual.size ≥ 6 do throwError "missing the original pin, history or proposal"
    let setup := actual.extract 0 (actual.size - 6)
    let values := actual[actual.size - 6]!
    let h := actual[actual.size - 5]!
    let originalEntries := actual[actual.size - 4]!
    let entries := originalEntries.etaExpandedStrict?.getD originalEntries
    let inputs := allInputs.extract 0 (allInputs.size - 3)
    let some oper ← inputs.findM? (fun x => do
      return (← x.fvarId!.getUserName).eraseMacroScopes == `oper)
      | throwError "missing the frozen execution"
    let checked := mkAppN (← mkConstWithLevelParams route.name) inputs
    let rate ← mkAppM ``FrozenExecutionAt.post #[oper]
    let nativeArgs := setup ++ #[values, h, entries, rate, checked]
    let implication ← onOriginalOperands native.value nativeArgs
    let .forallE _ request _ _ := implication.consumeMData
      | throwError "missing the charge on the native requests"
    let originalClock := (mkAppN chosen.value setup).headBeta
    unless originalClock.isAppOf ``PostInputTarget do throwError "expected the calibrated clock map"
    let target := (mkApp originalClock.getAppArgs.back! h).headBeta
    unless target.isAppOf ``SignedCalendarAt.FrozenClockAtPin do throwError "expected the original clock at the encoded pin"
    withLocalDeclD `requests request fun requests => do
      let post := mkApp (mkAppN issuance nativeArgs) requests
      let atPin := mkAppN clock (setup ++ #[oper, values, h, entries, checked, post])
      let params := inputs.push requests
      return (route.levelParams, ← mkForallFVars params target, ← mkLambdaFVars params atPin)

open Elab.Command in
set_option Elab.async false in
run_cmd liftTermElabM do
  let (levels, statement, proof) ← clockOnOriginalRequests
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.clockFromOriginalRequests
  addDecl (.thmDecl { name, levelParams := levels, type := statement, value := proof })
  addDocStringCore name "Every native writer request on the original replay supplies the chosen signed clock at its encoded pin."

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportSelection

/-! # The published writer selected by the earlier lookup reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

/-- Attach a native operation on a returned site to the actual site recovered
by the earlier lookup for that issued field. -/
def SignedCalendarAt.onEarlierReportedSite (operation : Name) : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs original => do
    let billed ← SignedCalendarAt.certifyOnCheckedCalendar operation inputs original
    let actual := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    withLocalDeclD `f (← SignedCalendarAt.nextIssuedInput billed) fun f => do
      let chosen ← SignedCalendarAt.selectIssuedSite actual billed f
      mkLambdaFVars #[f] (mkApp2 billed f chosen)

private def earlierWriter := SignedCalendarAt.onEarlierReportedSite
  ``SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates

local elab "writerOnEarlierReportedSite%" : term => do inferType (← earlierWriter)

/-- The original field and team have a published writer on the replayed site
selected by the given lookup reports. -/
abbrev SignedCalendarAt.PublishedWriterOnEarlierReports : Prop := writerOnEarlierReportedSite%

/-- Read this writer from the received lookup and the actual replay of the
field's assignment. -/
theorem SignedCalendarAt.publishedWriterAtEarlierReports : SignedCalendarAt.PublishedWriterOnEarlierReports := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← earlierWriter)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarCandidateOnOriginalReports

/-! # The original native candidate from the returned reports on the same frozen calendar -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- Collect the native writer and the returned report for every original calendar field. -/
noncomputable def SignedCalendarAt.candidateOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h replay
  originalCandidateFamily% (nativeWritersForChecked% checks)
    (cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit values h replay)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values)
    (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- Recover the actual bundle bank, original count digits and attained
candidate geometry for the selected route, and identify its owner-family
return with the native prefix of this very calendar field. -/
theorem SignedCalendarAt.reportedCandidateOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (replay : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (cal.candidateOnOriginalReports oper qpos position chart reader chargeFit values h replay).1 :=
  (cal.candidateOnOriginalReports oper qpos position chart reader chargeFit values h replay).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalStoredReportContext

/-! # The original funded report at the field and team of its payer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta

/-- Operands shared by the coordinate and mark proofs for an original report.
`payerType` is the type of the actual paying operation after its report argument. -/
structure StoredReportPoint where
  /-- Calendar operands with the original field decoder and its route checks. -/
  route : Array Expr
  /-- The calibration arguments through the charged chart. -/
  chart : Array Expr
  /-- The table arguments followed by the actual field's history. -/
  history : Array Expr
  /-- The issued field on the original route. -/
  field : Expr
  /-- The team returning this report. -/
  team : Expr
  /-- The emitted report with the payer's native schema and directory size. -/
  report : Expr
  /-- The remaining obligations of the selected payer after it receives the report. -/
  payerType : Expr
  /-- The retained-payload mark theorem specialized to this history. -/
  markBounds : Expr
  /-- The type of the bank recording the payload's marks. -/
  bankType : Expr

private def throughInput (inputs values : Array Expr) (key : Name) : MetaM (Array Expr) := do
  let some i ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == key) |
    throwError "the original calendar is missing its {key} operand"
  return values.extract 0 (i+1)

/-- Bind the actual field and team of the payer constructed from the original
route checks. Its report uses the directory cardinality of this history's
retained payload, and the port instance from the payer's own telescope. -/
def withStoredReportOnOriginalInputs (build : StoredReportPoint → MetaM Expr) : MetaM Expr :=
  withCheckedRouteOperands ``routeInputsOnOriginalReports fun inputs route => do
    let some oper ← inputs.findM? (fun x => return (← x.fvarId!.getDecl).userName == `oper) |
      throwError "the original calendar has no operative execution"
    let chargeInputs := route.pop ++ #[← mkProjection oper `post, route.back!]
    let payer := mkAppN (← mkConstWithLevelParams ``chargeReportOnOriginal) chargeInputs
    let (chart, tables) ← forallTelescope (← getConstInfo ``FrozenRouteChecks).type fun fields _ => do
      return (← throughInput fields route `chargeFit, ← throughInput fields route `values)
    withLocalDeclD `f (← nextIssuedInput payer) fun field => do
      withLocalDeclD `u (← nextIssuedInput (mkApp payer field)) fun team => do
        let history := tables.push (mkProj ``Sigma 0 (mkProj ``Sigma 1 field))
        let marks := mkAppN (← mkConstWithLevelParams ``frozenFundedReportMarksOfPayload) history
        let .forallE bank bankType _ _ ← whnf (← inferType marks) |
          throwError "the original payload is missing its bank"
        unless bank.eraseMacroScopes == `bank do throwError "expected the retained report bank"
        let .forallE _ directoryIndex _ _ ← whnf bankType |
          throwError "the original bank has no directory index"
        let some fin ← whnfUntil directoryIndex ``Fin |
          throwError "the original directory does not have a finite index"
        let issued := mkApp2 payer field team
        forallBoundedTelescope (← inferType issued) (some 4) fun schema remaining => do
          let .forallE size _ atSize _ ← whnf remaining | throwError "expected the report cardinality"
          unless size.eraseMacroScopes == `J do throwError "expected the original report's directory size"
          let .forallE name reportType body info ← whnf (atSize.instantiate1 fin.getAppArgs.back!) |
            throwError "the payer has no original report"
          withLocalDecl name info reportType fun report => do
            let point : StoredReportPoint := {
              route := route
              chart := chart
              history := history
              field := field
              team := team
              report := report
              payerType := body.instantiate1 report
              markBounds := marks
              bankType := bankType }
            mkLambdaFVars (#[field,team] ++ schema.push report) (← build point)

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end
