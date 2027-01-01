module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0670B
public import OAI.Computability.BorderVNP.PlaneProof.S0431B
public import OAI.Computability.BorderVNP.PlaneProof.S0685
public import OAI.Computability.BorderVNP.PlaneProof.S0570B
public import OAI.Computability.BorderVNP.PlaneProof.S0681B
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalHostCoordinate

/-! # The original host reading after recovery of the complete registered route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta BorderVNP.Cube.Physical.NativeAssignments
set_option maxHeartbeats 2500000
set_option maxRecDepth 16000

private def originalReturnedHostIdentity : MetaM Expr := do
  let .defnInfo schema ← getConstInfo ``SignedCalendarAt.NativeOriginalWriterStatement |
    throwError "expected the original quantified writer return"
  forallTelescope schema.value fun inputs _ => do
    let some valueIndex ← inputs.findIdxM? (fun p => return (← p.fvarId!.getUserName) == `values) |
      throwError "missing the actual input matrices"
    let fieldValue := inputs.back!
    let history := mkProj ``Sigma 0 (mkProj ``Sigma 1 fieldValue)
    let calibrated := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegisteredResidentCoordinates)
      ((inputs.extract 0 (valueIndex+1)).push history)
    let names := mkProj ``And 0 calibrated
    let produced := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeWriterOnOriginal) inputs
    let complete := mkProj ``And 1 (mkProj ``And 0 (mkProj ``And 1 produced))
    let some spelling ← whnfUntil (← inferType complete) ``HEq | throwError "expected the entire observed route"
    let physical := spelling.getAppArgs[1]!
    let recover ← mkConstWithLevelParams ``Routed.atRegisteredOwner_eq
    let result ← forallTelescope (← inferType recover) fun args _ => do
      let mut nativeParams : Std.HashMap FVarId Expr := {}
      for (label,actual) in [(`physical,physical),(`names,names),(`same,complete)] do
        let some schemaParam ← args.findM? (fun x => return (← x.fvarId!.getUserName) == label) |
          throwError "missing native transport argument {label}"
        let schemaType ← inferType schemaParam
        let some typeName := schemaType.getAppFn.constName? | throwError "expected a routed type or equality"
        let some actualType ← whnfUntil (← inferType actual) typeName | throwError "expected actual {typeName}"
        nativeParams := nativeParams.insert schemaParam.fvarId! actual
        for abstractParam in schemaType.getAppArgs, actualParam in actualType.getAppArgs do
          if abstractParam.isFVar then nativeParams := nativeParams.insert abstractParam.fvarId! actualParam
      let arguments ← args.mapM fun x => do
        let some originalValue := nativeParams[x.fvarId!]? |
          throwError "actual route data missing {(←x.fvarId!.getUserName)}"
        return originalValue
      return mkAppN recover arguments
    let some routeEquality ← whnfUntil (← inferType result) ``Eq | throwError "expected the original routing identity"
    let visit := mkProj ``And 1 (mkProj ``And 0 produced)
    let some visitEquality ← whnfUntil (← inferType visit) ``Eq | throwError "expected the actual physical owner visit"
    let returned := visitEquality.getAppArgs[1]!
    let pin := mkProj ``Sigma 0 fieldValue
    let words ← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords
    let predicate ← withLocalDeclD `submittedRoute routeEquality.getAppArgs[0]! fun route => do
      let reading := mkAppN words ((inputs.extract 0 (valueIndex+1)) ++ #[history,route,pin,returned])
      mkLambdaFVars #[route] reading
    mkLambdaFVars inputs (← mkCongrArg predicate result)

local elab "originalReturnedHostIdentityType%" : term => do inferType (← originalReturnedHostIdentity)

/-- Equality of the two host readings, for the original pin and the same physical
end of the owner exchange. All words of the routed payload are retained. -/
abbrev SignedCalendarAt.OriginalRegisteredHostIdentity : Prop := originalReturnedHostIdentityType%

/-- Transfer the host reading at the returned native route to the exact route submitted
with this original calendar field. -/
theorem SignedCalendarAt.frozenOriginalHostReadAtSubmitted : SignedCalendarAt.OriginalRegisteredHostIdentity := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (←originalReturnedHostIdentity)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRosterHostWords

/-! # The compact roster and the registered source read the same W owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

private def registeredRosterReading (proof : Bool) : TermElabM Expr := do
  let host ← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords
  forallTelescopeReducing (← inferType host) fun inputs _ => do
    let d := inputs.size - 3
    let tail := inputs.extract d inputs.size
    let names ← tail.mapM fun v => return (← v.fvarId!.getUserName).eraseMacroScopes
    unless names == #[`v,`input,`owned] do throwError "expected the registered route, input and native return"
    let registered := mkAppN host inputs
    let some words ← whnfUntil registered ``ExternalSew.Fragments.SourceWords |
      throwError "expected the registered W reading"
    let reader := Lean.mkConst ``SignedCalendarAt.frozenHostTeam host.constLevels!
    let identifies := mkApp (mkAppN reader (inputs.extract 0 d)) tail[0]!
    let original ← exprToSyntax tail[2]!
    let view ← elabTerm (← `(fun t => FiniteEvaluator.OpenSuffix.hostImage
      (($original).pub t 0).val (RoutingISA.readings (($original).output t)))) none
    let roster ← forallBoundedTelescope (← inferType identifies) (some 1) fun cell result => do
      let some equality ← whnfUntil result ``Eq | throwError "expected the true owner of each W cell"
      mkLambdaFVars cell (mkApp view equality.getAppArgs[1]!)
    let args := words.getAppArgs
    let onRoster := mkAppN words.getAppFn ((args.extract 0 (args.size-1)).push roster)
    withLocalDeclD `words onRoster fun actual => do
      if proof then
        let moved ← mkAppM ``ExternalSew.Fragments.SourceWords.reindexOwners #[view,actual,identifies]
        mkLambdaFVars (inputs.push actual) (← mkExpectedTypeHint moved registered)
      else
        mkForallFVars (inputs.push actual) registered

local elab "rosterReadingType%" : term => registeredRosterReading false

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- Native source words on each compact roster cell imply the registered reading
on the same original route, public pin, and joint hardware return. -/
abbrev SignedCalendarAt.RegisteredWordsFromRoster : Prop := rosterReadingType%

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- The inverse compact order recovers exactly the selected host of every cell. -/
theorem SignedCalendarAt.frozenHostWordsOnRoster : SignedCalendarAt.RegisteredWordsFromRoster := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← registeredRosterReading true)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalOwnedHostWords

/-! # The joint host reading on every original calendar field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots RoutingISA.Evaluator

private def operandMap (e : Expr) : MetaM (Std.HashMap Name Expr) := do
  let some name := e.getAppFn.constName? | throwError "expected a native routing declaration"
  let args := e.getAppArgs
  forallBoundedTelescope (← getConstInfo name).type (some args.size) fun formals _ => do
    let mut map : Std.HashMap Name Expr := {}
    for formal in formals, arg in args do
      map := map.insert (← formal.fvarId!.getDecl).userName.eraseMacroScopes arg
    return map

private def originalProjection (e : Expr) (field : Nat) : MetaM Expr := do
  let ty ← whnf (← inferType e)
  let some name := ty.getAppFn.constName? | throwError "expected a native field tuple"
  return mkProj name field e

/-- Read the physical start and the entire prefix tuple from the already checked calendar
report family. Its report at one team determines the starting program at that team. -/
private def originalJointSource : MetaM Expr := do
  let .defnInfo registered ← getConstInfo ``SignedCalendarAt.OriginalBareReturnType
    | throwError "expected the original calendar report type"
  forallTelescope registered.value fun xs result => do
    let some bare ← whnfUntil result ``BootedPinStart.BareAssignmentReturns
      | throwError "expected the original field's report rows"
    let inputs ← operandMap bare
    let some lifted ← whnfUntil bare ``PLift | throwError "expected the chronological report family"
    let some valueAt ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "the original report family must specify its source matrices"
    forallBoundedTelescope lifted.appArg! (some 2) fun fu report => do
      let f := fu[0]!
      let u := fu[1]!
      let source := match report.consumeMData with
        | .letE _ _ val body _ => body.instantiate1 val
        | other => other
      let some tuple := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.routedBareTuple && e.containsFVar f.fvarId!)
        | throwError "the acquired report must visit the original routed tuple"
      let some start := source.find? (fun e =>
          e.isAppOf ``BootedPinStart.start && e.containsFVar u.fvarId! && e.containsFVar f.fvarId!)
        | throwError "the acquired report must have the original team's native start"
      let starts ← mkLambdaFVars #[u] start
      let active ← originalProjection tuple 1
      let ctor := ``PinStart.ownedVisits
      let owned ← forallTelescope (← getConstInfo ctor).type fun binders _ => do
        let args ← binders.mapM fun x => do
          let k := (← x.fvarId!.getDecl).userName.eraseMacroScopes
          if k == `S then return starts
          if k == `p then return active
          let some a := inputs.get? k | throwError "missing native owner argument {k}"
          return a
        return mkAppN (← mkConstWithLevelParams ctor) args
      let pin ← originalProjection f 0
      let rest ← originalProjection f 1
      let history ← originalProjection rest 0
      let route ← originalProjection (← originalProjection (← originalProjection rest 1) 0) 0
      let fixedArgs := xs.extract 0 (valueAt+1)
      let words := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords)
        (fixedArgs ++ #[history,route,pin,owned])
      let family ← mkLambdaFVars xs (← mkForallFVars #[f] words)
      if family.hasFVar then throwError "the original joint source must be independent of the chosen report team"
      return family

local elab "originalJointSource%" : term => originalJointSource

/-- The original joint host state on each full field contains its W-selected source bits. -/
noncomputable abbrev SignedCalendarAt.OriginalOwnedHostWords := originalJointSource%

end Diagonal

end BorderVNP
end Computability
end OAI

end
