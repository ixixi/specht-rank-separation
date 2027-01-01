module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0681
public import OAI.Computability.BorderVNP.PlaneProof.S0680
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0657B
public import OAI.Computability.BorderVNP.PlaneProof.S0664B
public import OAI.Computability.BorderVNP.PlaneProof.S0672
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalSnapshotPlannerTerm

/-! # Reading a selected return at the planner layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA.Evaluator.SignedPrep

/-- Transport the old extension word (field 35) through the installed layout
equality. Every other field, including the final four witnesses, comes from the
same return. -/
private def snapshotAtPlanner (wanted observed returned plannerEq : Expr) : MetaM Expr := do
  let fields := observed.getAppArgs
  unless observed.isAppOfArity ``CandidateSite.OnReturn 50 do
    throwError "expected the original physical return"

  let mut goal := wanted
  let mut constructors := #[]
  for witness in fields.extract 46 50 do
    let some ex ← whnfUntil goal ``Exists | throwError "expected four physical snapshot witnesses"
    let #[type,predicate] := ex.getAppArgs | throwError "unexpected snapshot existential"
    constructors := constructors.push (mkApp3 (mkConst ``Exists.intro ex.getAppFn.constLevels!) type predicate witness)
    goal := predicate.beta #[witness]

  let some target ← whnfUntil goal ``CandidateSite.OnReturn | throwError "expected the planner return"
  let anchor ← mkFreshExprMVar (mkConst ``True)
  let old := fields[35]!
  let change ← anchor.mvarId!.rewrite old plannerEq
  unless change.mvarIds.isEmpty do throwError "expected a fully applied layout equality"
  let family ← withLocalDeclD `old (← inferType old) fun word =>
    mkLambdaFVars #[word] (mkAppN observed.getAppFn (fields.set! 35 word))
  let same ← mkCongrArg family change.eqProof
  if target.hasMVar then
    unless ← isDefEq (mkAppN observed.getAppFn (fields.set! 35 change.eNew)) target do
      throwError "the rewritten return does not identify the planner snapshot"
  let transported := mkApp4 (mkConst ``Eq.mp [.zero]) observed target same returned
  return constructors.foldr (fun ctor proof => mkApp ctor proof) transported

/-- Given selected lookup sites and the calendar's layout equality, supply the
actual register bank, memory, and two costs required by their planner snapshot. -/
elab "actualSnapshotWithPlannerEq% " chosen:term:max ", " alignment:term:max : term <= wanted => do
  let chosen ← elabTerm chosen none
  let plannerEq ← elabTerm alignment none
  let some sites ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the selected lookup sites"
  let evidence := sites.getAppArgs.back!
  forallBoundedTelescope wanted (some 2) fun point goal => do
    unless point.size == 2 do throwError "expected an exterior and a team"
    let site := mkAppN (mkProj ``PreparationFrame.SelectedLookupSites 0 chosen) point
    let attained := mkAppN (mkProj ``PreparationFrame.SelectedLookupSites 1 chosen) point
    let some ex ← whnfUntil (mkAppN evidence (point.push site)) ``Exists
      | throwError "expected the trace attained at the selected site"
    let #[traceType,predicate] := ex.getAppArgs | throwError "unexpected attained trace"
    let levels := ex.getAppFn.constLevels!
    withLetDecl `attained ex attained fun found => do
      let witness := mkApp3 (mkConst ``Classical.choose levels) traceType predicate found
      withLetDecl `trace traceType witness fun trace => do
        let some both ← whnfUntil (predicate.beta #[trace]) ``And
          | throwError "expected the selected return and its accompanying observations"
        let #[first,rest] := both.getAppArgs | throwError "unexpected trace observations"
        let some observed ← whnfUntil first ``CandidateSite.OnReturn | throwError "expected the attained physical return"
        let facts := mkApp3 (mkConst ``Classical.choose_spec levels) traceType predicate found
        let returned := mkApp3 (mkConst ``And.left) first rest facts
        let result ← snapshotAtPlanner goal observed returned plannerEq
        mkLambdaFVars point (← mkLetFVars #[found,trace] result (generalizeNondepLet := false))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalRegisteredRosterRequest

/-! # The roster requested by an original calendar registration

The argument visitor returns its private-call input after traversing the
original team's report prefix. The roster uses that input, the published
argument readings, and the control rows of the same team. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator
open Cube.Physical.NativeLedger CellMacro.Generator CompactMachine
open Packing.RoutingOutputs

/-- A produced roster for the actual visit preceding the private calls. -/
def OriginalPrefixRoster {n w : ℕ} (arena : SignedTaskArena.Layout) (t : Fin arena.cube.teams)
    (team : PositiveTeam arena.id SparseExterior.driver n w) (prefixRun : team.Prefix)
    (origin cables cells entries ports : ℕ) : Prop :=
  let visited := prefixVisits team prefixRun
  let stages := (ScheduleClock.argumentVisitsEquiv team.pub (install SparseExterior.driver n team.routines)
    visited.reports.val.2.1 visited.reports.val.2.2).symm visited.arguments
  let table := bases origin cables cells entries
  let control := controlsBase origin cables cells entries ports
  ∃ (Orig : Type) (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ)
    (extras : ℕ → List CellSparse.Record)
    (source : ScheduleClock.SparseCallInput team.pub stages.2.1.val.2.2),
    ScheduleClock.ProducedRoster arena
      (arena.controlRows t.val (team.pub 0).val table.ends control table.livePairs ports)
      (readings stages.1.val.2.2) patch locations extras source

private def nativeRoster (result : Expr) : MetaM Expr := do
  let some native ← whnfUntil result ``OriginalPrefixRun | throwError "expected an original prefix run"
  let mut type := (← getConstInfo ``OriginalPrefixRun).type
  let mut args : NameMap Expr := {}
  for arg in native.getAppArgs do
    args := args.insert type.bindingName! arg
    type := type.bindingBody!
  let arg := fun name => args.find? name |>.getDM (throwError "missing original prefix parameter {name}")
  let some control ← whnfUntil (← arg `control) ``controlsBase
    | throwError "expected the original published control layout"
  let prefixArgs ← #[`n, `w, `sa, `t, `u, `pr].mapM arg
  return mkAppN (mkConst ``OriginalPrefixRoster) (prefixArgs ++ control.getAppArgs)

local elab "originalRegisteredRoster%" : term => do
  let op ← mkConstWithLevelParams ``SignedCalendarAt.frozenRegistrationAtNativeNext
  forallTelescopeReducing (← inferType op) fun parameters _ => do
    let registrar := mkAppN op parameters
    let registrations := mkProj ``TeamContraction.ProcessorSlots.BootedPinStart.OriginalReportRule 0 registrar
    forallBoundedTelescope registrations (some 3) (whnfType := true) fun coordinates goal => do
      let some registered ← whnfUntil goal ``TeamContraction.RegisteredOriginalPrefix
        | throwError "expected the registration of an original report, subtotal, and team"
      let request ← nativeRoster registered.getAppArgs.back!
      mkLambdaFVars parameters (← mkForallFVars coordinates request)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
/-- At the given original route, every report proposal, subtotal and team
requires a roster from the private argument stage at its reached prefix. -/
noncomputable def SignedCalendarAt.rostersAtRegisteredSource := originalRegisteredRoster%

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalFundedReportTerm

/-! # Returning the original funded report

The issued packet contains the native launch, returned rows and placement witnesses.
Read those fields once to construct the emitted report. Reindex that same value first at
the report addresses and then at the incoming rows of the original selected network.
The resulting term is an application of the three report constructors. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.OriginalFundedReport

open Lean Meta Elab Term RoutingISA FragmentRows CellPacketGeometry

private def atHead (e : Expr) (n : Name) : MetaM Expr := do
  let some a ← whnfUntil e n | throwError "wanted native head {n} (found {e.getAppFn})"
  return a

private def projection (e : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType e)
  let some n := t.getAppFn.constName? | throwError "missing native pair at field {i}"
  return mkProj n i e

private def byName (xs : Array Expr) (n : Name) : MetaM Expr := do
  let some v ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == n) | throwError "missing {n}"
  return v

private def chooseSpec (existsProof : Expr) : MetaM Expr := do
  let t ← atHead (← inferType existsProof) ``Exists
  return mkAppN (mkConst ``Classical.choose_spec t.getAppFn.constLevels!) (t.getAppArgs.push existsProof)

private def matchActual (actual formal : Expr) (head : Name) (xs : Array Expr)
    (input : Array (Option Expr)) : MetaM (Array (Option Expr)) := do
  let x ← atHead (← inferType actual) head
  let y ← atHead (← inferType formal) head
  let mut known := input
  for (n,v) in y.getAppArgs.zip x.getAppArgs do
    if let some j := xs.idxOf? n then known := known.set! j (some v)
  return known

/-- Apply the actual data constructor to all its operands. The original
seed, cursor and rows are taken from the checked issued return itself. -/
private def fundedSite (packet planner starts team prefixRun emission rows seed banked count directory : Expr) :
    MetaM Expr := do
  let made ← getConstInfo ``EmittedReport.fromFundedSite
  let patch ← projection packet 0
  let pair ← projection packet 1
  let launch ← projection pair 0
  let typed ← projection pair 1
  let issued := mkProj ``Subtype 0 typed
  let cert := mkProj ``Subtype 1 typed
  let right (x : Expr) := mkProj ``And 1 x
  let left (x : Expr) := mkProj ``And 0 x
  -- The saved shape is existential in the original ranges, followed by the
  -- physical placement and its source-shape proof. Both come from this return.
  let oldShape := left (right (right cert))
  let witnesses ← chooseSpec (← chooseSpec oldShape)
  let placed := left witnesses
  let geometry := right (right witnesses)
  let sourceShape ← atHead (← inferType geometry) ``TypedBatch.SourceShape
  let shapeRow := sourceShape.getAppArgs[sourceShape.getAppNumArgs-2]!
  let actualD ← atHead (← inferType directory) ``SiteWords.Directory
  let tags ← atHead actualD.getAppArgs[0]! ``Fin
  let rows₀ ← mkAppM ``Nat.pred #[actualD.getAppArgs.back!]
  let lastFields := right (right (right cert))
  let owned := left lastFields
  let reads := right lastFields
  let ownType ← atHead (← inferType owned) ``CellDispatch.OwnerTable
  -- The receipt states the logical read for every original row. The domain,
  -- index and expected call are the three operands of the final report.
  let callRead ← forallBoundedTelescope (← inferType reads) (some 1) fun i body => do
    let equality ← atHead body ``Eq
    let index := equality.getAppArgs[1]!.appArg!
    return (← inferType i[0]!, ← mkLambdaFVars i index, ← mkLambdaFVars i equality.getAppArgs.back!)
  forallTelescope made.type fun xs _ => do
    let empty : Array (Option Expr) := Array.replicate xs.size none
    let issuedData ← matchActual issued (← byName xs `issued) ``SparseEmission.IssuedReportData xs empty
    let found ← matchActual launch (← byName xs `launch) ``SparseEmission.NativeInputAt xs issuedData
    let named := [
      (`a, planner), (`U, starts), (`u, team), (`p, prefixRun), (`patch, patch),
      (`launch, launch), (`issued, issued), (`seed, seed), (`row, rows), (`emission, emission),
      (`same, left cert), (`banked, banked), (`emitted, left (right cert)), (`parameterCount, count),
      (`tags, tags.getAppArgs.back!), (`rows₀, rows₀), (`originalDirectory, directory),
      (`owner, ownType.getAppArgs.back!), (`owned, owned), (`Index, callRead.1),
      (`index, callRead.2.1), (`want, callRead.2.2), (`atCell, reads)]
    let indexLevel ← getDecLevel callRead.1
    let mut f := Lean.mkConst made.name [indexLevel]
    for x in xs, item in found do
      let n ← x.fvarId!.getUserName
      let value ← if n == `shape then do
        let expected ← whnf (← inferType f)
        let existential ← atHead expected.bindingDomain! ``Exists
        let combined ← mkAppM ``And.intro #[geometry,placed]
        let witness := Lean.mkConst ``Exists.intro existential.getAppFn.constLevels!
        pure (mkAppN witness (existential.getAppArgs ++ #[shapeRow, combined]))
      else if n == `copyCount then do
        let expected ← whnf (← inferType f)
        let equality ← atHead expected.bindingDomain! ``Eq
        mkEqRefl equality.getAppArgs[1]!
      else if let some (_,supplied) := named.find? (fun p => p.1 == n) then pure supplied
      else if let some value := item then pure value
      else throwError "the checked native issued packet does not supply {n}"
      f := mkApp f value
    return f

private def argumentName (formal : Expr) : MetaM Name := do
  let key ← formal.fvarId!.getUserName
  let type ← inferType formal
  if type.isAppOf ``Fintype && type.appArg!.isFVar then
    return (← type.appArg!.fvarId!.getUserName).appendAfter "_enum"
  return key

private def valuesOf (term : Expr) : MetaM (NameMap Expr) := do
  let some name := term.getAppFn.constName? | throwError "expected an application of a native report constructor"
  let info ← getConstInfo name
  forallBoundedTelescope info.type (some term.getAppNumArgs) fun xs _ => do
    let mut out : NameMap Expr := {}
    for x in xs, value in term.getAppArgs do out := out.insert (← argumentName x) value
    return out

private def requireValue (xs : NameMap Expr) (n : Name) : MetaM Expr := do
  let some value := xs.find? n | throwError "native declaration did not capture {n}"
  return value

private def supplyReport (op core input : Expr) : MetaM Expr := do
  -- Prefer the new report coordinates after the first reindexing. The original
  -- seed, native participant and destination still come from the issued packet.
  let raw ← valuesOf core
  let result ← atHead (← inferType input) ``Subtype
  let report ← atHead result.getAppArgs[0]! ``EmittedReport
  let view ← valuesOf report
  let same ← atHead (← inferType (← requireValue raw `same)) ``Eq
  let destFn ← atHead (← requireValue raw `recv) ``Packing.RoutingOutputs.NativeDemands.receiver
  let seed ← requireValue raw `seed
  let mut actual : NameMap Expr := raw
  for (n,v) in view.toList do actual := actual.insert n v
  actual := actual.insert `reportDirectory (← requireValue view `dir)
  actual := actual.insert `decl (← requireValue raw `declaration)
  actual := actual.insert `rows (← requireValue raw `rows₀)
  actual := actual.insert `directory (← requireValue raw `originalDirectory)
  actual := actual.insert `start (← requireValue view `live)
  actual := actual.insert `Seed (← inferType seed)
  actual := actual.insert `native same.getAppArgs.back!
  actual := actual.insert `destination (← requireValue (← valuesOf destFn) `bounds)
  forallTelescopeReducing (← inferType op) fun xs _ => do
    let vals ← xs.pop.mapM fun x => do requireValue actual (← argumentName x)
    return mkAppN op (vals.push input)

/-- Both transports have the same calibration prefix as the original source.
The address operation ends before the seed table. The demand operation also takes
that table and the history of the original field tuple. -/
private def originalOperations (origin history : Expr) (level : Level) : MetaM (Expr × Expr) := do
  let source ← atHead origin ``SignedCalendarAt.frozenFundedPrefixAt
  let declaration ← getConstInfo ``SignedCalendarAt.frozenFundedPrefixAt
  let parameters := source.getAppArgs
  let tableIndex ← forallBoundedTelescope declaration.type (some parameters.size) fun xs _ => do
    let some table ← xs.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `values)
      | throwError "the original funded source is missing its seed table"
    return table
  let address := Lean.mkConst ``SignedCalendarAt.atFundedReportAddresses [level]
  let demand := Lean.mkConst ``SignedCalendarAt.fundedReportOnOriginalRows [level]
  return (mkAppN address (parameters.extract 0 tableIndex),
    mkAppN demand ((parameters.extract 0 (tableIndex+1)).push history))

/-- Construct the emitted report of the given source and history and apply its
two original reindexings. All returned data come from the same issued packet. -/
elab "originalFundedReport%" origin:term:max history:term:max planner:term:max
    starts:term:max team:term:max prefixRun:term:max emission:term:max packet:term:max
    rows:term:max seed:term:max banked:term:max count:term:max directory:term:max : term => do
  let term := fun (stx : TSyntax `term) => elabTerm stx none
  let core ← fundedSite (← term packet) (← term planner) (← term starts) (← term team)
    (← term prefixRun) (← term emission) (← term rows) (← term seed)
    (← term banked) (← term count) (← term directory)
  let level ← getDecLevel (← requireValue (← valuesOf core) `Index)
  let (addressOp, demandOp) ← originalOperations (← term origin) (← term history) level
  let addressed ← supplyReport addressOp core core
  supplyReport demandOp core addressed

end Diagonal.OriginalFundedReport

end BorderVNP
end Computability
end OAI

end
