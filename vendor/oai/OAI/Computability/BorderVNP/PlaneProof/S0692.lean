module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0687B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0687B
public import OAI.Computability.BorderVNP.PlaneProof.S0635
public import OAI.Computability.BorderVNP.PlaneProof.S0681B
public import OAI.Computability.BorderVNP.PlaneProof.S0658
public import OAI.Computability.BorderVNP.PlaneProof.S0678
public import OAI.Computability.BorderVNP.PlaneProof.S0678B
public import OAI.Computability.BorderVNP.PlaneProof.S0628B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAttainedFragmentEmission

/-! # The sparse fragment emitter on the recorded native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term DiagonalTallyCellReports PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0687B (originalOwner)

/-- Recover each implicit argument of the fragment emission from the recorded
candidate, the prepared native input and its allocation, and the address calibration. -/
elab (name := issuedFragmentOnRecordedVisit) "issuedFragmentOnRecordedVisit% " candidate:term:max atVisit:term:max worker:term:max
    fresh:term:max destination:term:max complete:term:max caps:term:max
    seed:term:max alloc:term:max bounds:term:max head:term:max : term => do
  let (starts,reached,n) ← originalOwner (← elabTerm atVisit none)
  let explicit ← #[candidate,worker,fresh,destination,complete,caps,seed,alloc,bounds,head].mapM fun t => elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let explicit ← explicit.mapM instantiateMVars
  let explicitNames := #[`actual,`u,`fresh,`destination,`complete,`caps,`seed,`alloc,`bounds,`head]
  let method := ``ReturnedCandidateReports.issuedEmissionOnPrefix
  let source ← getConstInfo method
  forallTelescope source.type fun fields _ => do
    let mut evidence := explicitNames.zip explicit
    evidence := evidence ++ #[ (`n,n), (`U,starts), (`active,reached) ]
    let names ← fields.mapM fun field => field.fvarId!.getUserName
    let mut operands : Array (Expr × Expr) := #[]
    for (sourceParam,patternHead) in #[(`actual,``ReturnedCandidateReports),(`seed,``PreparedReportInput),
        (`alloc,``ReportAllocation),(`bounds,``SignedTaskArena.Layout.FinishAddresses)] do
      let some index := names.idxOf? sourceParam | throwError "missing native parameter {sourceParam}"
      let some observed := evidence.toList.lookup sourceParam | throwError "missing native report operand {sourceParam}"
      let some formal ← whnfUntil (← inferType fields[index]!) patternHead |
        throwError "unexpected signature for {sourceParam}"
      let some real ← whnfUntil (← inferType observed) patternHead |
        throwError "expected the recorded {patternHead}"
      operands := operands ++ formal.getAppArgs.zip real.getAppArgs
    let some countProof := evidence.toList.lookup `complete | throwError "missing output count"
    let countType ← inferType countProof
    let some inequality ← whnfUntil countType ``LE.le | throwError "expected native gate count inequality"
    let sides := inequality.getAppArgs
    let some gates ← whnfUntil sides[sides.size-2]! ``TerminalCells.signedGridOutputCount |
      throwError "missing the recorded output suffix"
    evidence := evidence.push (`suffix,gates.getAppArgs.back!)
    let mut args := #[]
    for i in [:fields.size] do
      let x := fields[i]!
      let name := names[i]!
      if let some value := evidence.toList.lookup name then
        args := args.push value
      else if [`pubAt,`owned,`assigned,`bankAt].contains name then
        let eqn := (← inferType x).replaceFVars (fields.extract 0 i) args
        let some eq ← whnfUntil eqn ``Eq | throwError "expected native equality {name}"
        let xs := eq.getAppArgs
        args := args.push (mkApp2 (mkConst ``Eq.refl eq.getAppFn.constLevels!) xs[0]! xs[1]!)
      else
        let some (_,recorded) := operands.find? (fun p => p.1 == x) |
          throwError "the returned native data did not provide {name}"
        args := args.push recorded
    let some c ← whnfUntil (← inferType explicit[0]!) ``ReturnedCandidateReports |
      throwError "expected authentic candidate reports"
    return ShareCommon.shareCommon (mkAppN (mkConst method c.getAppFn.constLevels!) args)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalDispatchReportTerm

/-! # Dispatch rows of the original reported owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0687B (originalOwner)

/-- The four remaining native arguments are the physical fit, fragment count,
emitter and control address read. -/
private def reportsFromAttainedTeam (candidate atVisit team : Expr) : MetaM Expr := do
  let (starts,active,length) ← originalOwner atVisit
  let some received ← whnfUntil (← inferType candidate) ``ReturnedCandidateReports |
    throwError "expected the report retained by the original owner"
  let method := ``ReturnedCandidateReports.reportsAtOwnDispatch
  let rule ← getConstInfo method
  forallTelescope rule.type fun params _ => do
    let names ← params.mapM fun p => p.fvarId!.getUserName
    let some source := names.idxOf? `actual | throwError "missing the original returned source"
    let some cut := names.idxOf? `fit | throwError "missing the issued report fit"
    unless names.extract cut names.size == #[`fit,`cells,`emitted,`pointer] do
      throwError "expected the original fit, fragment count, emitter and pointer"
    let some pattern ← whnfUntil (← inferType params[source]!) ``ReturnedCandidateReports |
      throwError "expected the formal returned candidate in the native rule"
    let recorded := received.getAppArgs
    let scheme := pattern.getAppArgs
    let native := [(`actual,candidate),(`U,starts),(`active,active),(`n,length),(`u,team)]
    let originalInputs ← (params.extract 0 cut).mapM fun param => do
      let name ← param.fvarId!.getUserName
      if let some value := native.lookup name then return value
      let some i := scheme.findIdx? (· == param) |
        throwError "missing retained candidate coordinate {name}"
      return recorded[i]!
    return mkAppN (mkConst method received.getAppFn.constLevels!) originalInputs

private def matchingSpines (head : Name) (a b : Expr) : MetaM (Array (Expr × Expr)) := do
  let some formal ← whnfUntil a head | throwError "missing method signature head {head}"
  let some actual ← whnfUntil b head | throwError "recorded proof has no {head} spine"
  unless formal.getAppNumArgs == actual.getAppNumArgs do throwError "different arity for {head}"
  return formal.getAppArgs.zip actual.getAppArgs

/-- Reuse the recorded row arguments and the actual sides of the equality.
The only nested operands come from sourceCells or the readings of publish. -/
private def dispatchMethod (method : Name) (rows eq : Expr) : MetaM Expr := do
  let f ← getConstInfo method
  unless f.levelParams.isEmpty do throwError "expected monomorphic report method"
  forallTelescope f.type fun args _ => do
    let cut := args.size-2
    let outer ← matchingSpines ``DispatchReportRows (← inferType args[cut]!) (← inferType rows)
    let equality ← matchingSpines ``Eq (← inferType args.back!) (← inferType eq)
    let mut inputs := outer ++ equality
    for head in [``DiagonalTallyCellReports.ReportDirectory.sourceCells, ``readings, ``Packing.Directory.ISA.publish] do
      if let some (formal,actual) := inputs.find? fun p => p.1.isAppOf head then
        inputs := inputs ++ (← matchingSpines head formal actual)
    let fixed ← (args.extract 0 cut).mapM fun v => do
      let some (_,e) := inputs.find? fun p => p.1==v
        | throwError "unaccounted report parameter {← v.fvarId!.getUserName}"
      pure e
    return mkAppN (mkConst method) (fixed ++ #[rows,eq])

/-- Both transformations of one complete physical row scan. -/
private def dispatchMethods (rows names frame : Expr) : MetaM (Expr × Expr) := do
  let first ← dispatchMethod ``DispatchReportRows.atOwnerWords rows names
  return (first, ← dispatchMethod ``DispatchReportRows.atPhysicalFrame first frame)

/-- Obtain the true returned report at each field and apply the native row
operations after its physical team, emitter and pointer have been fixed. -/
elab (name := originalDispatchReports) "originalDispatchReports% " writers:term:max retained:term:max : term => do
  let native ← elabTerm writers none
  let reports ← elabTerm retained none
  let .forallE _ fields _ _ ← whnf (← inferType native) |
    throwError "expected the original submitted field"
  withLocalDeclD `f fields fun field => do
    let found := mkApp reports field
    let received ← exprToSyntax found
    let actual ← elabTerm (← `(($received).1.choose_spec.choose_spec.some)) none
    let same := mkProj ``And 1 found
    let names := mkProj ``And 1 (mkProj ``And 1 (mkApp native field))
    let (starts,_,_) ← originalOwner same
    let .forallE _ teams _ _ ← whnf (← inferType starts) |
      throwError "expected native starts on the original teams"
    withLocalDeclD `u teams fun team => do
      let service ← reportsFromAttainedTeam actual same team
      let opened ← mkProjection actual `opened
      let frame ← mkProjection (mkApp (mkProj ``And 1 opened) team) `frame
      forallBoundedTelescope (← inferType service) (some 4) (whnfType:=true) fun inputs _ => do
        unless inputs.size==4 do throwError "expected the issuing fit, cells, emitter and pointer"
        let original := mkAppN service inputs
        let (_,physical) ← dispatchMethods original names frame
        let coordinates := #[field,team] ++ inputs
        let statement ← mkForallFVars coordinates (← inferType physical)
        let proof ← mkLambdaFVars coordinates physical
        let prop := mkSort .zero
        let identity := mkLambda `p .default prop (.bvar 0)
        return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[prop,identity,statement,proof]

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalReportPhysicalRead

/-! # Funding a cell report with its returned allocation and owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports

private theorem reportedOwnerRows {a : CubeArena.Layout} {R : ℕ}
    {packetOwner residentOwner : (Packet a.n a.header.d a.header.blocks → Cube.Selector a.n a.K a.h) →
      Fin a.header.d → Fin (R+1)}
    {packetLabel residentLabel : Fin a.cells → Label (a.n+1) a.header.d}
    {packet : Routed (b:=a.b) (s:=a.s) packetOwner}
    {resident : Routed (b:=a.b) (s:=a.s) residentOwner} {read : Fin a.cells → ℕ}
    (words : routedOwnerWord a packetOwner packetLabel packet = routedOwnerWord a residentOwner residentLabel resident)
    (returned : ∀ c, read c = (residentOwner resident.1 (residentLabel c (chosen a.b a.s resident.1))).val) :
    ∀ c, read c = (packetOwner packet.1 (packetLabel c (chosen a.b a.s packet.1))).val := by
  intro c
  apply (returned c).trans
  simpa only [routedOwnerWord, dite_eq_left c.isLt] using (congrFun words c.val).symm

/-- The physical seed and allocation of precisely the cells reported by this return. -/
def attainedOriginalReportOperands (prepared : Expr) : TermElabM (Expr × Expr) := withoutErrToSorry do
  let checked := mkProj ``And 0 prepared
  let agreement ← exprToSyntax (mkProj ``And 1 prepared)
  let source ← exprToSyntax (mkProj ``And 0 checked)
  let bank ← exprToSyntax (mkProj ``And 1 checked)
  let seed ← elabTerm (← `(SameReportCells.source_seed $agreement $source)) none
  let allocation ← elabTerm (← `(SameReportCells.source_allocation $agreement $bank)) none
  synthesizeSyntheticMVarsNoPostponing
  return (← instantiateMVars seed, ← instantiateMVars allocation)

private def recordedArgument (app : Expr) (key : Name) : MetaM Expr := do
  let ci ← getConstInfo app.getAppFn.constName!
  forallBoundedTelescope ci.type (some app.getAppNumArgs) fun formals _ => do
    let some i ← formals.findIdxM? (fun x => return (← x.fvarId!.getUserName) == key)
      | throwError "missing original return field {key}"
    return app.getAppArgs[i]!

private def bankEquality (op : Expr) (key : Name) : MetaM Expr := do
  let next ← whnf (← inferType op)
  unless next.isForall && next.bindingName! == key do throwError "missing original bank field {key}"
  let some eq ← whnfUntil next.bindingDomain! ``Eq | throwError "expected original bank address equality"
  return mkApp op (← mkEqRefl eq.getAppArgs[1]!)

/-- Apply the previously funded reader through its original seed, cell allocation,
signed owner word, first address and stride. The remaining arguments start at
the physical cable rows for this particular sparse emission. -/
def physicalReadOnOriginalReport (funded field team actual attended selected ownerWord seed allocation
    marker fit cells emission : Expr) : TermElabM Expr := withoutErrToSorry do
  let f ← exprToSyntax field
  let u ← exprToSyntax team
  let src ← exprToSyntax seed
  let alloc ← exprToSyntax allocation
  let marked ← exprToSyntax marker
  let paid ← exprToSyntax funded
  let earned ← elabTerm (← `(registeredFundedRead% $paid $f $u $alloc $marked)) none
  let some stamp ← whnfUntil (← inferType attended) ``Eq | throwError "expected the actual original routed owner visit"
  let some visits ← whnfUntil stamp.getAppArgs[1]! ``PinStart.ownedVisits | throwError "missing original owned visit"
  let id ← exprToSyntax (← recordedArgument visits `id)
  let starts ← exprToSyntax (← recordedArgument visits `S)
  let active ← exprToSyntax (← recordedArgument visits `p)
  let run ← elabTerm (← `(PinStart.visits $id $starts (u:=$u) ($active $u))) none
  synthesizeSyntheticMVarsNoPostponing
  let run ← instantiateMVars run
  let controls ← exprToSyntax (← mkProjection run `controls)
  let reports ← exprToSyntax (← mkProjection run `reports)
  let some same ← whnfUntil (← inferType ownerWord) ``Eq | throwError "expected the two original owner words"
  let some written ← whnfUntil same.getAppArgs.back! ``routedOwnerWord | throwError "missing the returned owner"
  let native ← exprToSyntax written.getAppArgs.back!
  let C ← exprToSyntax actual
  let chosen ← exprToSyntax selected
  let declared ← exprToSyntax (← mkProjection actual `declared)
  let numbers ← elabTerm (← `(registeredOwnerWords% $chosen on $native matching $declared)) none
  synthesizeSyntheticMVarsNoPostponing
  let numbers ← exprToSyntax (← instantiateMVars numbers)
  let e ← exprToSyntax emission
  let returned ← elabTerm (← `(originalOwnersAtEmission% $C $numbers $u $controls $reports $src $alloc $e)) none
  synthesizeSyntheticMVarsNoPostponing
  let read ← mkAppM ``reportedOwnerRows #[ownerWord, ← instantiateMVars returned]
  let original := mkAppN (← instantiateMVars earned) #[seed, allocation, fit, ← mkEqSymm cells, emission, read]
  bankEquality (← bankEquality original `bankStart) `stride

end Diagonal

end BorderVNP
end Computability
end OAI

end
