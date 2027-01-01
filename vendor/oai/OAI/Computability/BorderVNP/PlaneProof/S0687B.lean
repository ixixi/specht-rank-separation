module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public import OAI.Computability.BorderVNP.PlaneProof.S0684
public import OAI.Computability.BorderVNP.PlaneProof.S0684B
public import OAI.Computability.BorderVNP.PlaneProof.S0685
public import Lean.Util.CollectFVars
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAttainedReportOperands

/-! # Issued report operands on the attained physical owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep
open Lean Meta Elab Term CompactMachine

/-- Read the exact starts, active prefix and native input length carried in the
left hand side of the attained physical owner equality. -/
private def originalOwner (attained : Expr) : MetaM (Expr × Expr × Expr) := do
  let some equality ← whnfUntil (← inferType attained) ``Eq |
    throwError "expected the attained equality of owner histories"
  let some owned ← whnfUntil equality.getAppArgs[1]! ``PinStart.ownedVisits |
    throwError "expected the original physical visits on the left hand side"
  let arguments := owned.getAppArgs
  let signature ← getConstInfo ``PinStart.ownedVisits
  forallTelescope signature.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let some n := names.idxOf? `n | throwError "missing the original input length"
    unless names.back! == `p && names[names.size-2]! == `S do
      throwError "expected the original starts and their active prefix"
    return (arguments[arguments.size-2]!,arguments.back!,arguments[n]!)

/-- The family of native pin starts recorded on the left of the attained
owner equality. -/
elab (name := attainedStarts) "attainedStarts% " atVisit:term:max : term => do
  let (starts,_,_) ← originalOwner (← elabTerm atVisit none)
  return starts

/-- The joint prefix of those same native starts, before the team's
control and report returns. -/
elab (name := attainedPrefix) "attainedPrefix% " atVisit:term:max : term => do
  let (_,reached,_) ← originalOwner (← elabTerm atVisit none)
  return reached

/-- Fill the native report theorem using identical retained report fields and
the attained execution that supplies the program's owning visit. -/
private def atAttainedOwner (method : Name) (candidate atVisit team : Syntax)
    (additional : List (Name × Syntax)) : TermElabM Expr := do
  let actual ← elabTerm candidate none
  let (U,active,n) ← originalOwner (← elabTerm atVisit none)
  let u ← elabTerm team none
  let some received ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
    throwError "expected the original returned candidate reports"
  let observed := received.getAppArgs
  let supplied ← additional.mapM fun (name,term) => do return (name, ← elabTerm term none)
  let signature ← getConstInfo method
  forallTelescope signature.type fun params _ => do
    let names ← params.mapM fun x => x.fvarId!.getUserName
    let some c := names.idxOf? `actual | throwError "missing the original returned reports"
    let some pattern ← whnfUntil (← inferType params[c]!) ``ReturnedCandidateReports |
      throwError "expected the original returned report in this theorem"
    let formal := pattern.getAppArgs
    let explicit : List (Name × Expr) := [(`actual,actual),(`U,U),(`active,active),(`n,n),(`u,u)] ++ supplied
    let arguments ← params.mapM fun x => do
      let name ← x.fvarId!.getUserName
      if let some value := explicit.lookup name then return value
      let some pos := formal.findIdx? (· == x) | throwError "missing original proof parameter {name}"
      return observed[pos]!
    return mkAppN (mkConst method received.getAppFn.constLevels!) arguments

/-- Use the supplied geometry packet on the same retained candidate. -/
elab (name := issuedOnAttainedOwner) "issuedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max packet:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.issuedGeometryAtOwnPacket C atVisit u [(`packet,packet)]

/-- The open operands recorded on the owning team's physical dispatch. -/
elab (name := openedOnAttainedOwner) "openedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.openOperandsAtOwnDispatch C atVisit u []

/-- Recover the prepared scanner, allocation and routed row agreement for the
same team at the control return of its attained owner prefix. -/
elab (name := preparedOnAttainedOwner) "preparedOnAttainedOwner% " C:term:max atVisit:term:max u:term:max : term =>
  atAttainedOwner ``ReturnedCandidateReports.preparedOriginalRows C atVisit u []

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalActualNativeSourceIssuanceTerm

/-! # Issuance from a returned native source

The selected lookup, replay, source equality and private return carry the
coordinates of the issuer. Read the coordinates from those records together
so that the returned bank, memory and two costs belong to the same trace.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction PackedHistoryCircuit
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

private abbrev SourceArguments := Std.HashMap FVarId Expr

private def headed (term : Expr) (name : Name) : MetaM Expr := do
  let some result ← whnfUntil term name | throwError "expected {name} in the native issuance"
  return result

/-- Match the parameters of two applications of the same declaration. Some
parameters, such as the report label, are computed expressions and are read
from their own record instead. -/
private def readArguments (known : SourceArguments) (pattern actual : Expr)
    (head : Name) : MetaM SourceArguments := do
  let formals := (← headed pattern head).getAppArgs
  let values := (← headed actual head).getAppArgs
  unless formals.size == values.size do throwError "incompatible {head} applications"
  let mut result := known
  for (formal,value) in formals.zip values do
    if formal.isFVar && !result.contains formal.fvarId! then
      result := result.insert formal.fvarId! value
  return result

private def findArgument (args : Array Expr) (name : Name) : MetaM Expr := do
  let some field ← args.findM? fun x => return (← x.fvarId!.getUserName) == name
    | throwError "unknown native issuance parameter {name}"
  return field

private def atParameter (application : Expr) (field : Name) : MetaM Expr := do
  let args := application.getAppArgs
  forallTelescope (← inferType application.getAppFn) fun formals _ => do
    let some i ← formals.findIdxM? fun x => return (← x.fvarId!.getUserName) == field
      | throwError "unknown {field} in {application.getAppFn.constName?}"
    unless i < args.size do throwError "unsaturated native source record"
    return args[i]!

/-- The nine words shared across the lookups occur in the site's attained
snapshot. The original extension contains the previous word bank and the
geometry destination. -/
private def setupWords (lookup : Expr) : MetaM (Array (Name × Expr)) := do
  let evidence := lookup.getAppArgs.back!
  forallBoundedTelescope (← inferType evidence) (some 3) fun site _ => do
    let reached ← headed (mkAppN evidence site) ``Exists
    withLocalDeclD `trace reached.getAppArgs[0]! fun trace => do
      let seen ← headed (mkApp reached.getAppArgs[1]! trace) ``And
      let snapshot ← headed seen.getAppArgs[0]! ``CandidateSite.OnReturn
      let old ← headed (← atParameter snapshot `old) ``routingExtension
      let extension ← headed (← atParameter old `old) ``RoutingISA.SignedTaskArena.Layout.extension
      let mut words := #[(`previous, extension.getAppArgs.back!), (`origin, ← atParameter old `origin)]
      for (parameter,source) in #[(`fresh,`fresh), (`geomGates,`gates), (`outputs,`outputs),
          (`field,`width), (`off,`off), (`ell,`ell), (`literalCtl,`controls)] do
        words := words.push (parameter, ← atParameter snapshot source)
      let bound := (site.push trace).map (·.fvarId!)
      for (_,word) in words do
        let free := (collectFVars {} word).fvarSet
        if bound.any (fun x => free.contains x) then throwError "a setup word varies across the selected sites"
      return words

private def checkedWord (lookup : Expr) : MetaM Expr := do
  let word ← atParameter lookup `word
  let value ← withReducible <| whnfHeadPred word fun e =>
    pure (match e with | .proj ``Subtype 0 _ => false | _ => !e.isAppOf ``Subtype.val)
  match value with
  | .proj ``Subtype 0 checked => return mkProj ``Subtype 1 checked
  | e =>
    unless e.isAppOfArity ``Subtype.val 3 do throwError "expected the value of the checked declaration"
    return mkProj ``Subtype 1 e.getAppArgs.back!

/-- Supply the native original-prefix issuer at its actual registered target.
The arguments are the selected site, its checked replay, the original source
identity, its report observation, the funded roster, the seven numerical
issuance facts, the finite axis, the returned frame equality and the planner
layout equality. The claim and proposed reports come from the goal. -/
elab "exactNativeSourceIssuance% " site:term:max ", " replay:term:max ", " source:term:max ", "
    observed:term:max ", " funded:term:max ", " numbers:term:max ", " coordinate:term:max ", "
    atFrame:term:max ", " layout:term:max : term <= wanted => do
  let chosen ← elabTerm site none
  let reached ← elabTerm replay none
  let identity ← elabTerm source none
  let observation ← elabTerm observed none
  let roster ← elabTerm funded none
  let facts ← elabTerm numbers none
  let axis ← elabTerm coordinate none
  let frame ← elabTerm atFrame none
  let selected ← headed (← inferType chosen) ``PreparationFrame.SelectedLookupSites
  let registered ← headed wanted ``RegisteredOriginalPrefix
  let returnType ← headed registered.getAppArgs.back! ``Cube.Physical.NativeLedger.OriginalPrefixRun
  let numerical := fun (i : Nat) =>
    let tail := (List.range i).foldl (fun term _ => mkProj ``And 1 term) facts
    if i < 6 then mkProj ``And 0 tail else tail
  let addresses := numerical 2
  let allocated := numerical 0
  let marks := numerical 1
  let marked := mkApp4 (mkConst ``And.intro) (← inferType allocated) (← inferType marks) allocated marks
  let issuerName := ``PreparationFrame.SelectedLookupSites.issueSourcePrefixAtFrameOfReads
  let info ← getConstInfo issuerName
  let level :: _ := selected.getAppFn.constLevels! | throwError "missing the selected-site universe"
  let issuerType := info.type.instantiateLevelParams info.levelParams [level]
  let ordered ← forallTelescope issuerType fun parameters target => do
    let formal := findArgument parameters
    let mut known : SourceArguments := {}
    for (parameter,actual,head) in #[
        (`chosen,chosen,``PreparationFrame.SelectedLookupSites),
        (`reached,reached,``PreparationFrame.CandidateReportsOnReplay),
        (`addresses,addresses,``RoutingISA.SignedTaskArena.Layout.FinishAddresses)] do
      known ← readArguments known (← inferType (← formal parameter)) (← inferType actual) head
    let left ← headed (← inferType (← formal `identified)) ``Eq
    let right ← headed (← inferType identity) ``Eq
    known ← readArguments known left right ``Eq
    known ← readArguments known left.getAppArgs.back! right.getAppArgs.back! ``PreparationFrame.sourceOwnedAt
    let goal ← headed target ``RegisteredOriginalPrefix
    let original ← headed goal.getAppArgs.back! ``Cube.Physical.NativeLedger.OriginalPrefixRun
    known ← readArguments known original returnType ``Cube.Physical.NativeLedger.OriginalPrefixRun
    known ← readArguments known (← atParameter original `a) (← atParameter returnType `a)
      ``Cube.Physical.NativeAssignments.rawPath
    let explicit := (← setupWords selected) ++ #[
      (`chosen,chosen), (`reached,reached), (`identified,identity), (`returned,observation),
      (`roster,roster), (`axis,axis), (`atFrame,frame), (`valid,← checkedWord selected),
      (`addresses,addresses), (`allocated,marked), (`values,numerical 3), (`cubeRoom,numerical 4),
      (`cap,numerical 5), (`ids,numerical 6)]
    for (key,val) in explicit do known := known.insert (← formal key).fvarId! val
    parameters.mapM fun param => do
      return (← param.fvarId!.getUserName, known[param.fvarId!]?)
  -- Elaborate the caller's snapshot in the original local context.
  let mut args := #[]
  let mut remaining := issuerType
  for (name,value) in ordered do
    let arg ← match value with
    | some term => pure term
    | none =>
      let domain := remaining.bindingDomain!.instantiateRev args
      if name == `snapshots then
        elabTermEnsuringType (← `(actualSnapshotWithPlannerEq% $site, $layout)) domain
      else if #[`cube,`baseRoom,`teamCount,`dest].contains name then
        let eqn ← headed domain ``Eq
        mkEqRefl eqn.getAppArgs[1]!
      else throwError "missing native issuance parameter {name}"
    args := args.push arg
    remaining := remaining.bindingBody!
  return mkAppN (mkConst issuerName [level]) args

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedOpenParameters

/-! # The header and dictionary width of the returned signed opener -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

private def issuedOpenParameter (operand : Syntax) (parameter : Name) : TermElabM Expr := do
  let opened ← elabTerm operand none
  let some ty ← whnfUntil (← inferType opened) ``IssuedOpenOperands
    | throwErrorAt operand "expected the operands of the returned signed opener"
  let declaration ← getConstInfo ``IssuedOpenOperands
  forallTelescope declaration.type fun fields _ => do
    for field in fields, value in ty.getAppArgs do
      if (← field.fvarId!.getUserName) == parameter then
        return value
    throwError "missing parameter {parameter} of the returned signed opener"

/-- Read the actual original bundle-header function used by the opener's placement and readiness proofs. -/
elab "issuedOpenHeader%" opened:term : term => issuedOpenParameter opened `hdr

/-- Read the actual dictionary width whose power of two bounds the opener's room. -/
elab "issuedOpenBits%" opened:term : term => issuedOpenParameter opened `bits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalEmissionOrdinals

/-! # Original sparse field values and their global ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Diagonal
open Lean Meta RoutingISA RoutingISA.FragmentRows

private inductive Component where
  | family
  | readType (result : Name)
  | readProof

/-- Read the conclusion from the original marked sparse emission at its actual
cell and clock. Check that no report-allocation or funding operand escapes
into the indexed mathematical result. -/
private def fromAssigned (part : Component) : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.OriginalFundedFieldsType
    | throwError "expected the signed original funded fields"
  forallTelescope shape.value fun outer pl => do
    let some packed ← whnfUntil pl ``PLift | throwError "expected the actual pointwise report compiler"
    forallTelescopeReducing packed.getAppArgs[0]! fun inner target => do
      let some assigned ← whnfUntil target ``SparseEmission.AssignedFields
        | throwError "expected checked assigned sparse fields"
      let source := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReturnedFieldsAt) outer
      let fields := mkAppN (mkProj ``PLift 0 source) inner
      let inspect ← mkConstWithLevelParams ``SparseEmission.AssignedFields.withOrdinals
      let read := mkAppN inspect (assigned.getAppArgs.push fields)
      let result ← inferType read
      let fixed ← outer.filterM (fun x => return (← x.fvarId!.getDecl).userName != `funding)
      let keys := #[`f,`u,`fit,`cc,`emission]
      let called ← inner.filterM (fun x => return keys.contains (← x.fvarId!.getDecl).userName)
      let names ← called.mapM (fun x => return (← x.fvarId!.getDecl).userName)
      unless names == keys do throwError "expected the real field, team and physical emission; obtained {names}"
      let binders := fixed ++ called
      let family ← mkLambdaFVars binders result
      if family.hasFVar then
        let free := (Lean.collectFVars {} family).fvarIds
        let escaped ← free.mapM fun x => return (← x.getDecl).userName
        throwError "assigned result still mentions discarded operands {escaped}"
      match part with
      | .family => return family
      | .readType n => mkForallFVars (outer ++ inner) (mkAppN (← mkConstWithLevelParams n) binders)
      | .readProof => mkLambdaFVars (outer ++ inner) read

set_option maxHeartbeats 5400000
set_option maxRecDepth 13000
local elab "originalEmissionOrdinalIndex%" : term => do inferType (← fromAssigned .family)

/-- Indices of an original calendar emission, including its actual field,
team, emitter fit and physical cell alignment. -/
noncomputable abbrev SignedCalendarAt.OriginalEmissionOrdinalIndex : Type _ := originalEmissionOrdinalIndex%

/-- The returned original cell sizes, sparse bytes, scheduled ordinals,
report tails, widths and physical field values, indexed by the true emission. -/
noncomputable def SignedCalendarAt.originalEmissionOrdinalResult : SignedCalendarAt.OriginalEmissionOrdinalIndex := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fromAssigned .family)
    Lean.Elab.Tactic.replaceMainGoal []

local elab "fundedEmissionReadbackType%" : term => do
  fromAssigned (.readType ``SignedCalendarAt.originalEmissionOrdinalResult)

/-- Every completed marked compiler provides the numerical and ordinal result
on precisely its own original field, team and native emission. -/
abbrev SignedCalendarAt.FundedEmissionReadback : Prop := fundedEmissionReadbackType%

/-- Reading an actual returned field exposes the original roster order and
the complete sparse values without another source or execution. -/
theorem SignedCalendarAt.fundedReturnedOrdinalReadout : SignedCalendarAt.FundedEmissionReadback := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← fromAssigned .readProof)
    Lean.Elab.Tactic.replaceMainGoal []

/-- Use the native fragment emitter's own orientation of the cell equality.
The public fit and cell proofs are implicit and fixed by the last argument. -/
private def allOriginalEmissions : MetaM Expr := do
  let family ← getConstInfo ``SignedCalendarAt.originalEmissionOrdinalResult
  lambdaTelescope family.value! fun xs _ => do
    unless xs.size ≥ 5 do throwError "missing physical emission operands"
    let original := xs.extract 0 (xs.size-5)
    let fields := xs[xs.size-5]!
    let team := xs[xs.size-4]!
    let oldFit := xs[xs.size-3]!
    let some schema ← whnfUntil (← inferType xs.back!) ``SparseEmission
      | throwError "expected the actual sparse emission"
    let operands := schema.getAppArgs
    let align ← inferType operands.back!
    withLocalDecl `fit .implicit (← inferType oldFit) fun fit => do
      withLocalDecl `cc .implicit align fun cc => do
        let shape := mkAppN schema.getAppFn ((operands.extract 0 (operands.size-2)) ++ #[fit,cc])
        withLocalDeclD `e shape fun e => do
          let aligned ← mkEqSymm cc
          let result := mkAppN (← mkConstWithLevelParams family.name)
            (original ++ #[fields,team,fit,aligned,e])
          let statement ← mkForallFVars #[fields,team,fit,cc,e] result
          let index ← mkLambdaFVars original statement
          if index.hasFVar then throwError "an original fit or cell proof escaped"
          return index

local elab "allOriginalEmissionIndex%" : term => do inferType (← allOriginalEmissions)

/-- The calendar operands fixing the entire original emission roster. -/
noncomputable abbrev SignedCalendarAt.OriginalEmissionRosterIndex : Type _ := allOriginalEmissionIndex%

/-- The numerical values and order of all original sparse emissions. Applying
a proof to the issued field, team and emission recovers its native result. -/
noncomputable def SignedCalendarAt.AllOriginalEmissionOrdinals : SignedCalendarAt.OriginalEmissionRosterIndex := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← allOriginalEmissions)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end
