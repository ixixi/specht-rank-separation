module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0683
public import OAI.Computability.BorderVNP.PlaneProof.S0641B
public import OAI.Computability.BorderVNP.PlaneProof.S0598
public import OAI.Computability.BorderVNP.PlaneProof.S0641
public import OAI.Computability.BorderVNP.PlaneProof.S0683B
public import OAI.Computability.BorderVNP.PlaneProof.S0632B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarGuardedRegisteredPacket

/-! # Signed native packets from the registered original source

The cell and row data in a registered completion determine the arguments of the
guarded packet rule. The original charged reader and the completion use the
same native continuation. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000

open Lean Meta Elab Term in
private partial def receiptHead (e : Expr) : Expr :=
  match e.consumeMData with
  | .letE _ _ value body _ => receiptHead (body.instantiate1 value)
  | term =>
    let reduced := term.headBeta
    if reduced == term then term else receiptHead reduced

open Lean Meta Elab Term in
private def candidateParameters (count : Nat) (type : Expr) : MetaM (Array Name) := do
  let mut rest := type
  let mut names := #[]
  for _ in [:count] do
    let .forallE name _ body _ := receiptHead rest | throwError "unexpected prepared row parameters"
    names := names.push name
    rest := body
  return names


private def originalInputs (witness : Expr) : MetaM (Array Expr) := do
  let completion := receiptHead witness.getAppArgs[0]!
  unless completion.isAppOf ``BorderVNP.RoutingISA.Evaluator.UncheckedCandidate.Completion do
    throwError "expected a native row completion"
  let receipt := completion.getAppArgs
  let recorded := receiptHead receipt[receipt.size-2]!
  let some candidate ← withTransparency .all <|
      whnfUntil recorded ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate
    | throwError "unexpected original candidate {recorded.getAppFn.constName?}"
  let args := candidate.getAppArgs
  let names ← candidateParameters args.size (← getConstInfo ``BorderVNP.RoutingISA.Evaluator.PreparedCellRows.candidate).type
  let argument := fun (key : Name) => do
    let some index := names.idxOf? key | throwError "actual candidate has no {key} field"
    pure args[index]!
  let .lam _ _ body _ := receiptHead witness.getAppArgs[1]! | throwError "missing protected source items"
  let rowsAndProtection := receiptHead body
  unless rowsAndProtection.isAppOfArity ``And 2 do throwError "missing original row matrix"
  let rowEq := receiptHead rowsAndProtection.getAppArgs[0]!
  unless rowEq.isAppOfArity ``Eq 3 do throwError "missing recovered counts"
  let counts := rowEq.getAppArgs.back!
  unless !counts.hasLooseBVar 0 do throwError "recovered counts depend on the completion"
  let protectedAndTotal := receiptHead rowsAndProtection.getAppArgs[1]!
  unless protectedAndTotal.isAppOfArity ``And 2 do throwError "missing protection and true totals"
  let .forallE coord domain coordinate info := receiptHead protectedAndTotal.getAppArgs.back!
    | throwError "missing column coordinate"
  let totalEq := receiptHead coordinate
  unless totalEq.isAppOfArity ``Eq 3 do throwError "missing signed term total"
  let column := Expr.lam coord domain totalEq.getAppArgs.back! info
  unless !column.hasLooseBVar 0 do throwError "true column depends on the completion"
  return #[← argument `J, ← argument `banks, ← argument `i, ← argument `q, ← argument `v,
    args.back!, receipt.back!, counts.lowerLooseBVars 1 1, column.lowerLooseBVars 1 1]

/-- Build the actual original guarded packet from the real registered operation of this native continuation. -/
private def registeredPacket : MetaM (Expr × Expr) := do
  let hName := ``SignedCalendarAt.frozenSubstantiatedAtRegisteredSources
  let info ← getConstInfo hName
  forallBoundedTelescope info.type (some 60) (whnfType:=true) fun inputs remaining => do
    unless inputs.size == 60 do throwError "expected the registered 60-field original receipt"
    let registration := (← inferType inputs[59]!).consumeMData
    let rule ← match registration with
      | .proj _ 1 concrete => pure concrete
      | other =>
        unless other.getAppFn.constName?.any (·.toString.endsWith ".OriginalReportRule.runs") do
          throwError "the actual receipt has no registration"
        pure other.getAppArgs.back!
    unless rule.isAppOfArity ``SignedCalendarAt.frozenRegistrationAtNativeNext 57 do
      throwError "the source has lost the registered native continuation"
    let source := rule.getAppArgs
    for i in [:3] do
      unless ← isDefEq source[54+i]! inputs[55+i]! do throwError "mismatched registered original coordinate"
    let original := mkAppN (← mkConstWithLevelParams hName) inputs
    let some witness ← whnfUntil remaining ``Exists | throwError "missing registered completion"
    let actual ← originalInputs witness
    unless actual.size==9 do throwError "missing original guarded data"
    for i in [:3] do
      unless ← isDefEq actual[2+i]! inputs[55+i]! do throwError "mismatched original candidate coordinates"
    let some pair ← whnfUntil (← inferType inputs[57]!) ``Prod | throwError "the original private assignment is not a pair"
    let privateFamily ← mkLambdaFVars #[inputs[56]!] pair.getAppArgs[1]!
    let feasibility := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenDeployedFeasiblePost) (source.extract 0 49)
    forallBoundedTelescope (← inferType feasibility) (some 1) (whnfType:=true) fun rates _ => do
      let feasible := mkAppN feasibility rates
      let gStart := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenGuardedPacketsAtCandidateNext) (source.extract 0 50)
      let (sizes, _, remainingG) ← forallMetaBoundedTelescope (← inferType gStart) 13
      let .forallE _ expected _ _ ← whnf remainingG | throwError "missing deployed post feasibility"
      unless ← isDefEq expected (← inferType feasible) do throwError "original post and guarded dimensions disagree"
      let shape ← sizes.mapM instantiateMVars
      unless shape.size==13 && shape.all (!·.hasMVar) do throwError "unresolved native guarded geometry"
      let g := mkAppN gStart ((shape.push feasible) ++ source.extract 50 54 ++ #[privateFamily])
      let k := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenKeptOfCandidatePost) (source.extract 0 54)
      forallBoundedTelescope (← inferType k) (some 8) (whnfType:=true) fun costs _ => do
        unless costs.size==8 do throwError "expected the selected seven charge coordinates and post receipt"
        let kept := mkAppN k costs
        let combined := mkAppN g (actual ++ #[original,kept])
        let result ← inferType combined
        let some conclusion ← whnfUntil result ``Exists | throwError "the recorded packet is incomplete"
        unless conclusion.getAppArgs[0]!.getAppFn.constName? ==
            witness.getAppArgs[0]!.getAppFn.constName? do throwError "the native completion head changed"
        let args := inputs ++ rates ++ costs
        let claim ← mkForallFVars args result
        let proof ← mkLambdaFVars args combined
        return ShareCommon.shareCommon' (claim, proof)

local elab "registeredNativeReturn%" : term => do
  let (claim, proof) ← registeredPacket
  let p := mkSort .zero
  let id := mkLambda `P BinderInfo.default p (.bvar 0)
  return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[p,id,claim,proof]

set_option Elab.async false in
private noncomputable def recordedNativeGuard : (P : Prop) ×' P := registeredNativeReturn%

/-- The protected registered runs yield a completed packet with the original signed
column on the same raw pin, history, private assignment and native continuation. -/
theorem SignedCalendarAt.guardedRegisteredPacket : recordedNativeGuard.1 := recordedNativeGuard.2
end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRoutedPostClock

/-! # Clock readback on the issued calendar fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

set_option maxRecDepth 9000
set_option maxHeartbeats 1400000

private def rosterField (application : Expr) (field : Name) : MetaM Expr := do
  let some family := application.getAppFn.constName? | throwError "expected the route's named type"
  let mut type := (← getConstInfo family).type
  for value in application.getAppArgs do
    if type.bindingName! == field then return value
    type := type.bindingBody!.instantiate1 value
  throwError "missing route field {field}"

/-- Apply the physical native writer to its own roster in the installed calendar.
The three arguments of its payload are the real positive exterior, joint prefix,
and team number. The writer takes their actual observed header. -/
private def clockAtOriginalRoute : MetaM Expr := do
  let .defnInfo issuing ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar's issuing routes"
  forallTelescope issuing.value fun parameters result => do
    let some roster ← whnfUntil result ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the original native roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the source tables"
    let static := parameters.extract 0 i
    let original := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let writer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPostWriterClockAt) static
    let rateType ← whnf (← inferType writer)
    unless rateType.isForall && rateType.bindingName! == `rate do
      throwError "expected the physical post rate after the fixed site arguments"
    withLocalDeclD `rate rateType.bindingDomain! fun rate => do
      let pin ← rosterField roster `pin
      let supplied := mkApp2 writer rate pin
      let selected := parameters.pop ++ #[rate,parameters.back!]
      let issued := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedWriterRequest) selected
      let some originalWriter ← withTransparency .all <|
          whnfUntil issued ``BootedPinStart.PreparedHistoryDecoder.collectOnRoutes
        | throwError "expected the writer supplied on the exact original field"
      let physicalSource := originalWriter.getAppArgs.back!
      forallBoundedTelescope (← inferType supplied) (some 5) (whnfType:=true) fun domain request => do
        unless domain.size=5 do throwError "expected exterior, prefix, team, header and its physical reading"
        let .forallE _ received measured _ ← whnf request
          | throwError "expected the deployed charge to imply the native scalar bound"
        unless !measured.hasLooseBVar 0 do throwError "the native clock must be independent of the charge proof"
        let some charge ← whnfUntil received ``RoutingISA.FragmentRows.WriterPostRequest.Charge
          | throwError "expected the physical writer charge"
        let actual := mkAppN physicalSource domain
        let source ← mkLambdaFVars domain
          (mkAppN charge.getAppFn (charge.getAppArgs.pop.push actual))
        let target ← mkLambdaFVars domain (measured.instantiate1 (mkConst ``True.intro))
        let transport ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.headerAssertionsMap
        let term := mkAppN transport (roster.getAppArgs ++ #[original,source,target,supplied])
        -- The public entry point takes the post rate just before the registered candidate family.
        mkLambdaFVars selected term

local elab "originalPostClock%" : term => do inferType (← clockAtOriginalRoute)

/-- The implication between the calibrated writer charge and the literal native
clock at each original issued exterior and team. -/
abbrev SignedCalendarAt.RoutedPostClock : Prop := originalPostClock%

/-- Reading the charged request at every original supported field gives the
explicit native post clock on the same calibrated tuple. -/
theorem SignedCalendarAt.issuedClockOfPostRequests : SignedCalendarAt.RoutedPostClock := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← clockAtOriginalRoute)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end
