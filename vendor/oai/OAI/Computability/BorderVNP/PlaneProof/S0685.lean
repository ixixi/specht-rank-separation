module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0681B
public import OAI.Computability.BorderVNP.PlaneProof.S0672B
public import OAI.Computability.BorderVNP.PlaneProof.S0682
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedReturnedFields

/-! # Funded sparse fields of the original calendar report -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal
open Lean Meta
open VPVNP.BurstRAM TeamContraction.ProcessorSlots RoutingISA Evaluator SignedPrep DiagonalTallyCellReports

private def atHead (e : Expr) (n : Name) : MetaM Expr := do
  if e.isAppOf n then return e
  let some result ← whnfUntil e n | throwError "expected {n} while reading the returned native chart"
  return result

private def namedOperands (e : Expr) : MetaM (Array (Name × Expr)) := do
  let some n := e.getAppFn.constName? | throwError "expected a declared operand type"
  let mut t := (← getConstInfo n).type
  let mut fields := #[]
  for a in e.getAppArgs do
    fields := fields.push (t.bindingName!, a)
    t := t.bindingBody!.instantiate1 a
  return fields

private def fetch (fields : Array (Name × Expr)) (n : Name) : MetaM Expr := do
  let some x := fields.toList.lookup n | throwError "missing operand {n}; have {fields.map Prod.fst}"
  return x

private def pairAt (p : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType p)
  let some n := t.getAppFn.constName? | throwError "expected a field pair"
  return mkProj n i p

/-- Use the original returned report, its true initial native state and its exact
report cursor from the chosen cut to fill the tested numerical compiler. -/
private def makeReturnedFields : MetaM Expr := do
  let .defnInfo raw ← getConstInfo ``SignedCalendarAt.frozenBareReportAssignments
    | throwError "expected the registered original report"
  lambdaTelescope raw.value fun xs _ => do
    let registry := mkAppN (← mkConstWithLevelParams raw.name) xs
    let some valueAt ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "missing original source matrices"
    let values := xs[valueAt]!
    let static := xs.extract 0 valueAt
    let start := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenMarkedAssignedReportFields) static
    let first ← whnf (← inferType start)
    unless first.isForall && first.bindingName! == `funding do
      throwError "registered and funded calendar telescope disagree at {first.bindingName!}"
    let shape ← atHead (← inferType registry) ``BootedPinStart.BareAssignmentReturns
    let G ← fetch (← namedOperands shape) `G
    withLocalDeclD `funding first.bindingDomain! fun funding => do
      let family := mkProj ``PLift 0 registry
      forallBoundedTelescope (← inferType family) (some 2) fun fu _ => do
        let f := fu[0]!
        let u := fu[1]!
        let idx ← pairAt f 0
        let histField ← pairAt f 1
        let hist ← pairAt histField 0
        let routeField ← pairAt histField 1
        let rt ← pairAt routeField 0
        let proposed ← pairAt routeField 1
        let assignments ← pairAt proposed 1
        let present := mkAppN family fu
        let withDescription ← mkAppM ``Exists.choose_spec #[present]
        let receipt ← mkAppM ``Exists.choose_spec #[withDescription]
        let chosen ← mkAppM ``Classical.choice #[receipt]
        let exactArgs ← namedOperands (← atHead (← inferType chosen) ``ReportArgumentCut)
        let native := mkAppN start #[funding, values, hist, rt, u, assignments,
          ← fetch exactArgs `pub, ← fetch exactArgs `mac, ← fetch exactArgs `t,
          ← fetch exactArgs `v, ← fetch exactArgs `actual]
        let next ← whnf (← inferType native)
        unless next.isForall && next.bindingName! == `banks do
          throwError "expected the physical bank layout after the actual returned report"
        withLocalDeclD `banks next.bindingDomain! fun banks => do
          let pins ← mkAppM ``ExternalSew.freeBits #[G,idx]
          let paid := mkAppN native #[banks, ← fetch exactArgs `q,
            ← fetch exactArgs `description, chosen, pins]
          forallBoundedTelescope (← inferType paid) (some 2) fun binds _ => do
            unless binds.size == 2 do throwError "expected the marker memory and its evidence"
            let fields := mkProj ``PLift 0 (mkAppN paid binds)
            let cells ← mkLambdaFVars (fu ++ #[banks] ++ binds) fields
            let held ← mkAppM ``PLift.up #[cells]
            mkLambdaFVars (static ++ #[funding] ++ xs.extract valueAt xs.size) held

set_option maxRecDepth 14000
set_option maxHeartbeats 6000000
local elab "originalFundedFieldsType%" : term => do inferType (← makeReturnedFields)

/-- The sparse field readout on every original report, at its actual report cursor. -/
noncomputable abbrev SignedCalendarAt.OriginalFundedFieldsType : Type _ := originalFundedFieldsType%

/-- Use the actual original route and sampled report of each field and team to instantiate
the marked sparse compiler with its exact count and use data. -/
noncomputable def SignedCalendarAt.fundedReturnedFieldsAt : SignedCalendarAt.OriginalFundedFieldsType := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← makeReturnedFields)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOwnedHostWordsType

/-! # Source words on the original calendar's joint host memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

/-- Read the source operand of the installed mixed-memory theorem on its original route
and joint owner return. That operand is independent of the subsequently chosen report. -/
private def ownedHostWordView {α : Type} (k : Array Expr → Expr → MetaM α) : MetaM α := do
  let lift ← mkConstWithLevelParams ``SignedCalendarAt.frozenLiftHostReport
  forallTelescopeReducing (← inferType lift) fun xs _ => do
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes
    let some owner := names.idxOf? `owned | throwError "the host lift must receive an original joint return"
    let some host := xs.back? | throwError "the host lift must receive original source words"
    let raw ← inferType host
    let some words ← whnfUntil raw ``ExternalSew.Fragments.SourceWords
      | throwError "expected the native fragment's source words"
    for x in xs.extract (owner+1) xs.size do
      if words.containsFVar x.fvarId! then
        throwError "the joint host reading cannot depend on a later report input"
    k (xs.extract 0 (owner+1)) words

local elab "ownedHostWords%" : term => do
  ownedHostWordView fun inputs words => mkLambdaFVars inputs words

/-- All fragment source bits are present on their original W-selected owners after the
joint host exchange, at the calendar's input, selector and actual owned return. -/
noncomputable abbrev SignedCalendarAt.OwnedHostWords := ownedHostWords%

private def ownedHostWordEquation : MetaM (Expr × Expr) := do
  ownedHostWordView fun inputs words => do
    let lhs := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OwnedHostWords) inputs
    return (← mkForallFVars inputs (← mkEq lhs words), ← mkLambdaFVars inputs (← mkEqRefl words))

local elab "ownedHostEquation%" : term => do return (← ownedHostWordEquation).1

/-- The named joint reading uses the original physical state and the native slot coordinates. -/
abbrev SignedCalendarAt.OwnedHostWordIdentity : Prop := ownedHostEquation%

/-- Expand the joint reading to the exact native source operand of the installed report lift. -/
theorem SignedCalendarAt.ownedHostWords_eq : SignedCalendarAt.OwnedHostWordIdentity := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← ownedHostWordEquation).2
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarReportCapacityTerm

/-! # Applying the calendar’s physical capacity bounds to an issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term in
/-- Apply the word and allocation bounds to the site and frame already carried
by the selected report test, including its original inventory instance. -/
elab "calendarSiteReportCapacity%" provider:term:max raw:term:max : term <= goal => do
  let provider ← elabTerm provider none
  let raw ← elabTerm raw none
  let some target ← whnfUntil goal ``SignedCalendarAt.frozenReportTest
    | throwError "expected the selected report test"
  let all := target.getAppArgs
  forallTelescope (← whnf (← inferType provider)) fun binders _ => do
    let names ← binders.mapM (fun b => b.fvarId!.getUserName)
    unless names[0]? == some `values && names.back? == some `frame do
      throwError "expected the complete site-capacity quantifiers: {names}"
    unless all.size > binders.size do throwError "expected all arguments to the report test"
    let tail := all.extract (all.size - (binders.size + 1)) (all.size - 1)
    let some rawPos := names.idxOf? `raw | throwError "missing the checked broadcast"
    let some index := names.idxOf? `I | throwError "missing the site inventory"
    let known := mkAppN (Lean.mkConst ``SignedCalendarAt.frozenSiteReportCapacity [← getDecLevel tail[index]!])
      provider.getAppArgs
    return mkAppN known (tail.set! rawPos raw)

end Diagonal

end BorderVNP
end Computability
end OAI

end
