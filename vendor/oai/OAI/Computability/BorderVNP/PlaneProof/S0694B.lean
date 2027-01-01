module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0690B
public import OAI.Computability.BorderVNP.PlaneProof.S0621B
public import OAI.Computability.BorderVNP.PlaneProof.S0639
public import OAI.Computability.BorderVNP.PlaneProof.S0585B
public import OAI.Computability.BorderVNP.PlaneProof.S0655
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupSourceOwners

/-! # The owner allocation of the selected writer and the published report source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction

/-- Recover the source published at the actual issuing teams' addresses. This uses the
same calendar as the lookup, projecting its execution grid and retaining its history. -/
private def publishedLookupSource (inputs : Array Expr) : MetaM Expr := do
  let mut byName : NameMap Expr := {}
  for arg in inputs do
    byName := byName.insert (← arg.fvarId!.getUserName) arg
  let some oper := byName.find? `oper | throwError "missing the calendar execution"
  let some execution ← whnfUntil (← inferType oper) ``FrozenExecutionAt
    | throwError "expected the attained calendar's execution"
  let grid := mkAppN (mkConst ``FrozenExecutionAt.grid execution.getAppFn.constLevels!) (execution.getAppArgs.push oper)
  byName := byName.insert `grid grid
  let some history := byName.find? `hist | throwError "missing the selected history"
  let source ← getConstInfo ``SignedCalendarAt.issuedReportSource_atCommonFrame
  let mut claim := mkConst source.name (source.levelParams.map Level.param)
  let mut ty := source.type
  while ty.isForall do
    let .forallE name expected body kind := ty | unreachable!
    let arg ← if kind.isInstImplicit then synthInstance expected
      else if name == `h then pure history
      else match byName.find? name with
        | some recorded => pure recorded
        | none => throwError "missing calendar source parameter {name}"
    claim := mkApp claim arg
    ty := body.instantiate1 arg
  let some (_, published, _) := (← whnf (← inferType claim)).eq? | throwError "expected the equality at the common frame"
  return published

/-- Compare the allocation accepted by the literal native routing program with the
one indexing the source of the original W reports on the same calendar. -/
private def originalLookupSourceOwners : MetaM (Expr × Expr) := do
  let lookup ← getConstInfo ``SignedCalendarAt.frozenLookupAt
  let read ← getConstInfo ``SignedCalendarAt.frozenLookupOwnerReadback
  forallTelescopeReducing lookup.type fun inputs _ => do
    let observation := mkAppN (mkConst read.name (read.levelParams.map Level.param)) inputs
    let actualRoute := (← whnf (← inferType observation)).bindingDomain!
    let some routed ← whnfUntil actualRoute ``Cube.Physical.NativeAssignments.Routed
      | throwError "expected the selected native routing allocation"
    let published ← publishedLookupSource inputs
    let some source ← whnfUntil (← inferType published) ``RoutingISA.Evaluator.SignedPrep.SourceReports
      | throwError "expected the original published report source"
    let physical := routed.getAppArgs.back!
    let mathematical := source.getAppArgs.back!
    return (← mkForallFVars inputs (← mkEq physical mathematical),
      ← mkLambdaFVars inputs (← mkEqRefl physical))

/-- The equality at the original cal, pin, history, and broadcast, including every
selector and group accepted in the native word universe. -/
elab "calendarLookupSourceOwnersType%" : term => do return (← originalLookupSourceOwners).1

/-- Equality of the numerical owner functions used by native routing and the W source. -/
abbrev SignedCalendarAt.LookupSourceOwnerEquality : Prop := calendarLookupSourceOwnersType%

/-- The attained calendar writer allocates every selector and group to the team used
by its original published source. -/
theorem SignedCalendarAt.frozenLookupSourceOwners : SignedCalendarAt.LookupSourceOwnerEquality := by
  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.assign (← originalLookupSourceOwners).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupHostKeys

/-! # Reading the occupied private and live placements on a selected report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term TeamContraction
private def inputPosition (fields : Array Expr) (key : Name) : MetaM Nat := do
  let some pos ← fields.findIdxM? (fun x => do return (← x.fvarId!.getUserName).eraseMacroScopes == key) |
    throwError "missing original calendar input {key}"
  return pos


private def fieldOn (application : Expr) (key : Name) : MetaM Expr := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun parameters _ => do
    return application.getAppArgs[← inputPosition parameters key]!

private def allRegisteredKeys : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let publication ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostPublication
  forallTelescope (← inferType lookup) fun original _ => do
    let prototype := mkAppN lookup original
    let some model ← whnfUntil (← inferType prototype) ``PreparationFrame.SelectedLookupSites |
      throwError "expected the original lookup"
    let some planner ← whnfUntil (← fieldOn model `task) ``SignedCalendarAt.frozenPlannerTask |
      throwError "missing the original planner occupation"
    let oper := original[← inputPosition original `oper]!
    let routing ← mkProjection oper `routing
    let values := original[← inputPosition original `values]!
    let history := original[← inputPosition original `hist]!
    let entry := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenHostProgramEntry)
      (planner.getAppArgs ++ #[routing,values,history])
    let layout := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) planner.getAppArgs
    let bank ← mkProjection layout `publicWords
    let cal := mkAppN publication original
    forallBoundedTelescope (← inferType cal) (some 6) fun indices _ => do
      unless indices.size == 6 do throwError "expected all original host coordinates"
      let reached :=  mkAppN cal indices
      let site ← exprToSyntax indices[3]!
      let x ← exprToSyntax indices[4]!
      let u ← exprToSyntax indices[5]!
      let regs ← exprToSyntax (mkApp bank indices[5]!)
      let reader ← exprToSyntax entry
      withLetDecl `physicalOnOriginal (← inferType reached) reached fun physical => do
        let p ← exprToSyntax physical
        let epoch := mkIdent `epoch
        let written := mkIdent `published
        let middle := mkIdent `epochMemory
        let result ← elabTerm (← `(
          let recorded := (originalLookupSites% $site) $x $u
          issuedHostProgramOn% $reader $regs $p.2.2 (issuedField% $epoch:ident recorded)
            (issuedField% $written:ident recorded) (issuedField% $middle:ident recorded) $p.2.1)) none
        synthesizeSyntheticMVarsNoPostponing
        let result ← instantiateMVars result
        if result.hasMVar || result.hasSorry then throwError "incomplete native address proof"
        let point ← mkLetFVars #[physical] result (generalizeNondepLet := false)
        mkLambdaFVars (original ++ indices) point

private def publish {P : Prop} (actual : P) : PSigma (fun p : Prop => p) := ⟨P,actual⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
private noncomputable def completeKeys : PSigma (fun p : Prop => p) := by
  run_tac
    let native ← allRegisteredKeys
    let packaged := mkAppN (← mkConstWithLevelParams ``publish) #[← inferType native,native]
    (← Lean.Elab.Tactic.getMainGoal).assign packaged
    Lean.Elab.Tactic.replaceMainGoal []

/-- At every registered selection of this actual numerical calendar, read the two occupied
placement tables, the original writer, and the machine's published memory. -/
theorem SignedCalendarAt.frozenSelectedHostKeys : completeKeys.1 := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (mkProj ``PSigma 1 (← mkConstWithLevelParams ``completeKeys))
    Lean.Elab.Tactic.replaceMainGoal []

private def keysAtInitialSelection : TermElabM Expr := do
  let lookup ← mkConstWithLevelParams ``SignedCalendarAt.frozenLookupAt
  let keys ← mkConstWithLevelParams ``SignedCalendarAt.frozenSelectedHostKeys
  forallTelescope (← inferType lookup) fun original _ => do
    let candidate := mkAppN lookup original
    let some model ← whnfUntil (← inferType candidate) ``PreparationFrame.SelectedLookupSites |
      throwError "missing the acquired initial lookup"
    let actual := mkAppN keys (original ++ #[← fieldOn model `wire,← fieldOn model `same,← fieldOn model `F,candidate])
    mkLambdaFVars original actual
set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 18000000 in
private noncomputable def bareKeys : PSigma (fun p : Prop => p) := by
  run_tac
    let native ← keysAtInitialSelection
    let packaged := mkAppN (← mkConstWithLevelParams ``publish) #[← inferType native,native]
    (← Lean.Elab.Tactic.getMainGoal).assign packaged
    Lean.Elab.Tactic.replaceMainGoal []

/-- Read these same tables directly on the frame acquired by the bare lookup. -/
theorem SignedCalendarAt.frozenLookupHostKeys : bareKeys.1 := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign
      (mkProj ``PSigma 1 (← mkConstWithLevelParams ``bareKeys))
    Lean.Elab.Tactic.replaceMainGoal []


end Diagonal

end BorderVNP
end Computability
end OAI

end
