module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0691B
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public import OAI.Computability.BorderVNP.PlaneProof.S0655B
public import OAI.Computability.BorderVNP.PlaneProof.S0605
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0601B
public import OAI.Computability.BorderVNP.PlaneProof.S0623
public import OAI.Computability.BorderVNP.PlaneProof.S0680B
public import OAI.Computability.BorderVNP.PlaneProof.S0692B
public import OAI.Computability.BorderVNP.PlaneProof.S0615B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionWriter

/-! # The physical writer on an original field of the enrolled calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 6200000

private def sourceInputs (type : Expr) (head : Name) : MetaM (NameMap Expr) := do
  let some app ← whnfUntil type head | throwError "expected {head} at the original field"
  let mut signature := (← getConstInfo head).type
  let mut result : NameMap Expr := {}
  for v in app.getAppArgs do
    result := result.insert signature.bindingName! v
    signature := signature.bindingBody!
  return result

private def sourceInput (fields : NameMap Expr) (name : Name) : MetaM Expr := do
  let some v := fields.find? name | throwError "missing original writer input {name}"
  return v

private def nextInput (term : Expr) : MetaM Expr := do
  let .forallE _ ty _ _ ← whnf (← inferType term) | throwError "expected an enrolled field or returned site"
  return ty

/-- Restore exactly the field, source, frame and native prefix of the recorded
writer. Apart from the per-field physical site and the team, all inputs below
are taken from the actual original field, ownership and reader at that field. -/
private def writerOnOriginalSites (restored original owners requests guesses observed agreement
    allowed valid cut : Expr) : MetaM Expr := do
  withLocalDeclD `f (← nextInput original) fun f => do
    let exterior := mkApp original f
    let i := mkProj ``Sigma 0 f
    let records := mkProj ``Sigma 1 f
    let history := mkProj ``Sigma 0 records
    let clauses := mkProj ``Sigma 1 records
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 clauses)
    let originData ← sourceInputs (← inferType (mkApp owners f)) ``PreparationFrame.ReturnedOwnershipAt
    let task ← sourceInput originData `sa
    let arena := mkApp (mkConst ``SignedTaskArena.Layout.cube) task
    let q ← sourceInput originData `v
    let raw := mkAppN (← mkConstWithLevelParams ``SignedPrep.routeBroadcast)
      #[← sourceInput originData `R, arena,← sourceInput originData `owners,q]
    let ok := mkApp2 allowed history q
    let frames := mkProj ``CheckedRouteInputs 0 (mkAppN valid #[i,history,claim])
    let align := mkApp (mkProj ``AdmittedPinnedFrames 1 frames) (mkProj ``Subtype 0 raw)
    let frame ← sourceInput originData `F
    let atFrame := mkAppN restored #[i,history,claim,raw,ok,← sourceInput originData `L,align,frame]
    withLocalDeclD `selected (← nextInput atFrame) fun selected => do
      let reached := mkApp2 atFrame selected (← sourceInput originData `origin)
      withLocalDeclD `u (← nextInput reached) fun u => do
        let seen := mkApp2 observed f cut
        let some eqn ← whnfUntil (← inferType seen) ``Eq | throwError "expected original observed header"
        let some bits ← whnfUntil eqn.getAppArgs[2]! ``JointHeader.PositiveFields.bits | throwError "expected positive fields"
        let proof := mkAppN reached #[u,mkProj ``Sigma 0 exterior,mkApp agreement f,mkProj ``Sigma 1 exterior,
          mkApp guesses f,bits.getAppArgs.back!,← mkEqSymm seen]
        let some inhabited ← whnfUntil (← inferType proof) ``Nonempty | throwError "expected the physical writer"
        let some did ← whnfUntil inhabited.getAppArgs[0]! ``FragmentRows.WriterPostRequest.PublishedWriter
          | throwError "expected the retained frame's own writer"
        let native := mkProj ``Subtype 0 (mkApp2 requests f u)
        let issued := mkAppN did.getAppFn (did.getAppArgs.pop.push native)
        let sameReport := mkApp2 (mkConst ``id [.zero]) (mkApp inhabited.getAppFn issued) proof
        mkLambdaFVars #[f,selected,u] sameReport

/-- Read the native calendar and its operative frame from the two real
public interfaces. Before the field and team the parameters differ only by
the operative execution carrying the grid; the actual pin and claims stay fixed. -/
private def writerForAdmittedInput : MetaM Expr := do
  let .defnInfo route ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the enrolled issuing route"
  let returned ← mkConstWithLevelParams ``SignedCalendarAt.publishedWriterAtRestoredExterior
  forallBoundedTelescope (← inferType returned) (some (route.value.getForallArity-2)) fun xs next => do
    unless next.bindingName! == `i do throwError "expected the original candidate's first native pin"
    let some pos ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "missing operative native execution"
    let some vals ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "missing source table"
    let exec := xs[pos]!
    let grid ← mkProjection exec `grid
    let rate ← mkProjection exec `post
    let native := xs.set! pos grid
    let afterPin ← instantiateForall route.value native
    forallBoundedTelescope afterPin (some 2) fun data roster => do
      let parameters := native ++ data
      let service (name : Name) := do return mkAppN (← mkConstWithLevelParams name) parameters
      let physical ← sourceInputs roster ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      let requests := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedPlannerPostOperands)
        (parameters.pop++#[rate,parameters.back!])
      let admit := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteAllowedForOwner)
        (native.extract 0 (vals+1))
      let proof ← writerOnOriginalSites (mkAppN returned xs) (← service ``SignedCalendarAt.issuedBareTupleAtOfCandidates)
        (← service ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) requests
        (← service ``SignedCalendarAt.issuedOriginalGuessOfCandidates) (← service ``SignedCalendarAt.issuedObservedAtOfCandidates)
        (← service ``SignedCalendarAt.issuedSourceExteriorOfCandidates) admit data[1]! (← sourceInput physical `fixed)
      mkLambdaFVars (xs++data) proof

local elab "originalWriterSelection%" : term => do inferType (← writerForAdmittedInput)

/-- The selected physical source of every field in the calendar's original issuing family. -/
abbrev SignedCalendarAt.OriginalWriterSelection : Prop := originalWriterSelection%

/-- At each restored field of the original accepted declarations, reading the
physical publication of the same enrolled frame gives that field's actual
native writer and final request on every team. -/
theorem SignedCalendarAt.publishedWriterOnOriginalSelectionOfCandidates : SignedCalendarAt.OriginalWriterSelection := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← writerForAdmittedInput)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportOperation

/-! # The registered native report operation at each original issued point -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta RoutingISA.FragmentRows Cube.Physical TeamContraction

private def recordedNames (applied : Expr) : MetaM (NameMap Expr) := do
  let some head := applied.getAppFn.constName? | throwError "expected a named native report operand"
  let mut signature := (← getConstInfo head).type
  let mut args : NameMap Expr := {}
  let mut inst : Nat := 0
  for x in applied.getAppArgs do
    let .forallE name _ rest info := signature | throwError "unexpected extra operand of {head}"
    let key := if info.isInstImplicit then Name.num `inventory inst else name
    if info.isInstImplicit then inst := inst+1
    args := args.insert key x
    signature := rest
  return args

private def readNative (e : Expr) (head : Name) : MetaM (NameMap Expr) := do
  let some applied ← whnfUntil e head | throwError "expected {head} on the issued return"
  recordedNames applied

private def named (r : NameMap Expr) (field : Name) : MetaM Expr := do
  let some x := r.find? field | throwError "missing native return operand {field}"
  return x


/-- Retain the input’s report and proof operands in their genuine dependent order.
The original issuer has already determined every routing and geometry parameter. -/
private partial def payReport (op : Expr) (type : Expr) (fields : NameMap Expr)
    (transfer : Expr) (args : Array Expr := #[]) (inst : Nat := 0) : MetaM Expr := do
  let .forallE name domain body info := type | return mkApp transfer (mkAppN op args)
  let key := if info.isInstImplicit then Name.num `inventory inst else name
  let next := if info.isInstImplicit then inst+1 else inst
  if let some x := fields.find? key then
    return ← payReport op body fields transfer (args.push x) next
  unless [`E,`I,`P,Name.num `inventory 0,`J,`d,`coordinates,`window,`layout,
      `directory,`marked,`geometry,`controls,`source].contains key do
    throwError "missing installed operand for the original field: {key}"
  withLocalDecl name info (domain.instantiateRev args) fun x => do
    let paid ← payReport op body fields transfer (args.push x) next
    mkLambdaFVars #[x] paid

/-- Fill the native ownership, source frame, semantic transaction and greedy owner
from the same restored field. Leave only the genuine emission and its data to be read. -/
private def onIssuedPoint (record ownership assignment : Expr) : MetaM Expr := do
  let request := mkProj ``Subtype 0 record
  let h := mkProj ``Subtype 1 record
  let transfer := mkProj ``And 0 (mkProj ``And 1 h)
  let mut values ← readNative (← inferType request) ``WriterPostRequest
  let owner ← readNative (← inferType ownership) ``PreparationFrame.ReturnedOwnershipAt
  let some rhs ← whnfUntil (← inferType assignment) ``Eq | throwError "expected the actual owner equality"
  let greedy ← readNative rhs.getAppArgs[2]! ``greedyOwner
  for (target, actual) in [(`wire,`L),(`common,`header),(`publicAt,`pub),(`macroAt,`mac),
        (`regsAt,`reg),(`memAt,`mem),(`origin,`origin),(`proto,`template₀),(`amount,`count),
        (`decl₀,`decl),(`F₀,`F),(`actualOwner,`owners),(`route₀,`v)] do
    values := values.insert target (← named owner actual)
  for (target, actual) in [(`labels,`label),(`receiver,`recv),(`widths,`dataWidth),
        (`A,`A),(Name.num `inventory 1,Name.num `inventory 0)] do
    values := values.insert target (← named greedy actual)
  values := values.insert `request request |>.insert `owned ownership |>.insert `ownerEq assignment
  let op ← mkConstWithLevelParams ``WriterPostRequest.finishRegisteredEmission
  payReport op (← inferType op) values transfer

/-- Reuse the literal eligible-source telescope. The pin, history, old selected
frame, and public terms in the resulting proof are those of this very issuer. -/
private def fundedReportOnField : MetaM Expr := do
  let .defnInfo source ← getConstInfo ``SignedCalendarAt.FrozenOriginalOwnerStatement
    | throwError "expected the original calendar’s registered ownership statement"
  forallTelescope source.value fun xs _ => do
    let some v ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the original source tables"
    let f := xs.back!
    let original := xs.pop
    let beforeRate := original.pop
    let producer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedPlannerPostOperands) beforeRate
    let .forallE r rateDomain _ _ ← whnf (← inferType producer) | throwError "expected the physical post rate"
    unless r == `rate do throwError "expected rate, found {r}"
    withLocalDeclD r rateDomain fun rate => do
      let issue := mkAppN producer #[rate,original.back!,f]
      let .forallE _ team _ _ ← whnf (← inferType issue) | throwError "expected a receiving team"
      withLocalDeclD `u team fun u => do
        let record := mkApp issue u
        let owned := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) xs
        let hist := mkProj ``Sigma 0 (mkProj ``Sigma 1 f)
        let mean := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_plannerMeanOwner)
          ((xs.extract 0 (v+1)).push hist)
        let paid ← onIssuedPoint record owned mean
        mkLambdaFVars (beforeRate ++ #[rate,original.back!,f,u]) paid

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

local elab "originalReportChargeFamily%" : term => do inferType (← fundedReportOnField)

/-- The exact native charged report operator over every original field in the restored roster. -/
abbrev SignedCalendarAt.FundedOperationOnOriginal : Prop := originalReportChargeFamily%

/-- At every such field and team the real returned owner and installed planner
charge the saved report with its source-carrying publications and matching paid window. -/
theorem SignedCalendarAt.chargeReportOnOriginal : SignedCalendarAt.FundedOperationOnOriginal := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fundedReportOnField)
    Lean.Elab.Tactic.replaceMainGoal []


end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldReportWords

/-! # The signed report following an issued field's original native writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator TeamContraction

set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 12000000

private def argumentOf (app : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo app.getAppFn.constName!
  let mut type := info.type
  for value in app.getAppArgs do
    let .forallE binder _ body _ := type | throwError "unexpected argument to {info.name}"
    if binder == key then return value
    type := body
  throwError "missing {key} in {info.name}"

/-- Follow the projections reading the memory of the original owned return. -/
private partial def originalVisit (read : Expr) : MetaM Expr := do
  if read.isAppOf ``PinStart.visits then return read
  match read with
  | .app _ arg | .proj _ _ arg | .mdata _ arg => originalVisit arg
  | _ => throwError "expected the native visit whose owned RAM the writer retained"

private def wordsFollowingWriter (kept : Expr) : MetaM Expr := do
  let some state ← whnfUntil (← inferType kept) ``FiniteEvaluator.CubeAllocation.HostRetention
    | throwError "expected the slotted writer's actual retained publication"
  let arena ← argumentOf state `a
  unless arena.isAppOf ``SignedTaskArena.Layout.cube do throwError "expected the selected native task's cube"
  let visit ← originalVisit (← argumentOf state `returned)
  let some initial ← whnfUntil (← argumentOf state `initial) ``RoutingISA.readings
    | throwError "expected readings from the initial physical RAM"
  let some published ← whnfUntil (← argumentOf initial `s) ``Packing.Directory.ISA.publish
    | throwError "expected the directory published in the writer's initial RAM"
  let frame ← argumentOf published `frame
  let args := #[← argumentOf visit `R, ← argumentOf visit `n, ← argumentOf visit `w, arena.appArg!,
    ← argumentOf visit `U, ← argumentOf visit `u, ← argumentOf visit `localRun,
    ← argumentOf published `m, frame, ← argumentOf published `base, ← argumentOf published `rows,
    ← argumentOf state `written, ← mkEqRefl frame, kept]
  return mkAppN (← mkConstWithLevelParams ``PinStart.retainedReportWords) args

private def reportOnSelectedWriter : MetaM Expr := do
  let writer ← mkConstWithLevelParams ``SignedCalendarAt.writerOnOriginalSelection
  forallTelescopeReducing (← inferType writer) fun inputs _ => do
    let stored := mkAppN writer inputs
    let emitted := mkProj ``And 0 (mkProj ``And 0 stored)
    let slotted := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 emitted))
    let words ← wordsFollowingWriter (mkProj ``And 1 stored)
    let result := mkAppN (mkConst ``And.intro) #[← inferType slotted, ← inferType words, slotted, words]
    mkLambdaFVars inputs result

local elab "originalFieldReportWords%" : term => reportOnSelectedWriter

private noncomputable def originalFieldReports : PSigma fun claim : Prop => claim :=
  ⟨_,originalFieldReportWords%⟩

/-- Each issued field's selected native writer supplies a slotted directory. Its
signed report reads the publication retained through that team's original owned return. -/
theorem SignedCalendarAt.reportWordsOnOriginalSelection : originalFieldReports.1 :=
  originalFieldReports.2

end Diagonal

end BorderVNP
end Computability
end OAI

end
