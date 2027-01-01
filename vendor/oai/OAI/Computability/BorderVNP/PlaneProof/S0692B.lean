module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0687
public meta import OAI.Computability.BorderVNP.PlaneProof.S0687
public import OAI.Computability.BorderVNP.PlaneProof.S0639
public import OAI.Computability.BorderVNP.PlaneProof.S0585B
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0588B
public import OAI.Computability.BorderVNP.PlaneProof.S0637B
public import OAI.Computability.BorderVNP.PlaneProof.S0688
public import OAI.Computability.BorderVNP.PlaneProof.S0593
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldCanonicalEntry

/-! # The registered host directory on an original issued field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA RoutingISA.Evaluator SignedPrep
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0687 (serviceAt)

private def parameter (xs : Array Expr) (name : Name) : MetaM Expr := do
  let some x ← xs.findM? (fun x => return (← x.fvarId!.getUserName) == name)
    | throwError "missing original calendar argument {name}"
  return x

private def argument (application : Expr) (name : Name) : MetaM Expr := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for value in application.getAppArgs do
    let .forallE binder _ body _ := signature | throwError "unexpected calendar argument"
    if binder == name then return value
    signature := body
  throwError "missing {name} on the original returned field"

private def readerOnHistory (inputs : Array Expr) (history : Expr) : MetaM Expr := do
  let operation := ``SignedCalendarAt.frozenHostProgramEntry
  let info ← getConstInfo operation
  let oper ← parameter inputs `oper
  let mut signature := info.type
  let mut args := #[]
  while signature.isForall do
    let key := signature.bindingName!
    let value ← if key == `grid || key == `routing then mkProjection oper key
      else if key == `hist then pure history
      else if signature.bindingInfo!.isInstImplicit then synthInstance (signature.bindingDomain!.instantiateRev args)
      else parameter inputs key
    args := args.push value
    if key == `hist then return mkAppN (mkConst operation (info.levelParams.map fun _ => Level.zero)) args
    signature := signature.bindingBody!
  throwError "expected the issuing reader at the original history"

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
private def entryOnSelectedGeometry : TermElabM Expr := do
  let geometry ← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection
  forallTelescopeReducing (← inferType geometry) fun inputs _ => do
    let field := inputs[inputs.size-3]!
    let selection := inputs[inputs.size-2]!
    let team := inputs.back!
    let valid ← parameter inputs `valid
    let owner := mkApp (← serviceAt valid ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates) field
    let some received ← whnfUntil (← inferType owner) ``PreparationFrame.ReturnedOwnershipAt |
      throwError "expected the field's original returned ownership"
    let exterior ← argument received `origin
    let some visits ← whnfUntil (← argument received `run) ``PinStart.ownedVisits |
      throwError "expected the original team's preparations"
    let starts ← argument visits `S
    let bank ← exprToSyntax (← mkProjection (mkApp starts team) `pub)
    let chosen ← exprToSyntax selection
    let sites ← elabTerm (← `((originalLookupSites% $chosen))) none
    let site := mkAppN sites #[exterior,team]
    let epoch ← exprToSyntax (← mkProjection site `epoch)
    let published ← exprToSyntax (← mkProjection site `published)
    let memory ← exprToSyntax (← mkProjection site `epochMemory)
    let physical := mkProj ``And 0 (mkAppN geometry inputs)
    let stored := mkProj ``And 1 physical
    let packet ← exprToSyntax (mkProj ``And 0 stored)
    let pin ← exprToSyntax (mkProj ``And 1 stored)
    let hist := mkProj ``Sigma 0 (mkProj ``Sigma 1 field)
    let reader ← exprToSyntax (← readerOnHistory inputs hist)
    let entry ← elabTerm (← `(issuedHostProgramOn% $reader $bank $pin $epoch $published $memory $packet)) none
    mkLambdaFVars inputs entry

local elab "originalFieldCanonicalEntry%" : term => entryOnSelectedGeometry

set_option maxRecDepth 22000 in
set_option maxHeartbeats 22000000 in
set_option cleanup.letToHave false in
private noncomputable def originalHostDirectory : PSigma fun statement : Prop => statement :=
  ⟨_, originalFieldCanonicalEntry%⟩

/-- On every original field, the selected team's native epochs publish the canonical
directory. Its slotted writer and its report-word conversion use that same middle
memory and the public operand of the originally prepared team. -/
theorem SignedCalendarAt.canonicalEntryOnOriginalSelection : originalHostDirectory.1 :=
  originalHostDirectory.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalFieldWriter

/-! # Native publication and host retention on original issued fields -/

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
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

local notation "grid" => oper.grid

open Lean Meta Elab Term in
/-- Apply the native readback using the circuits, sites and fields carried by
this returned pin. This keeps elaboration from recomputing their indices from
the full network and the candidate's independently measured layout. -/
local elab "registeredOperandWriter%" proof:term:max candidate:term:max operand:term:max
    same:term:max frame:term:max : term => do
  let publication ← elabTerm proof none
  let site ← elabTerm candidate none
  let publicOperand ← elabTerm operand none
  let operandEq ← elabTerm same none
  let frameEq ← elabTerm frame none
  let some pinType ← whnfUntil (← inferType publication) ``PublishedPin
    | throwError "expected the registered native publication"
  let epoch ← mkProjection site `epoch
  let published ← mkProjection site `published
  let middle ← mkProjection site `middle
  let middleEq ← mkProjection site `epochMemory
  return mkAppN (Lean.mkConst ``PublishedPin.writer_at_frame_of_returns pinType.getAppFn.constLevels!)
    (pinType.getAppArgs ++ #[publication, epoch, published, publicOperand, middle, operandEq, frameEq, middleEq])

open Lean Meta Elab Term in
local elab "registeredDomain%" service:term:max : term => do
  let actual ← elabTerm service none
  let .forallE _ domain _ _ ← whnf (← inferType actual)
    | throwError "expected the original registered fields or selected frames"
  return domain

open Lean Meta Elab Term in
private def checkedOperands (application : Expr) : MetaM (NameMap Expr) := do
  let info ← getConstInfo application.getAppFn.constName!
  forallTelescope info.type fun binders _ => do
    let mut table : NameMap Expr := {}
    for binder in binders, originalArg in application.getAppArgs do
      let name ← binder.fvarId!.getUserName
      table := table.insert name originalArg
    return table

open Lean Meta Elab Term in
local elab "returnedHostAt%" starts:term:max active:term:max team:term:max receipt:term:max
    writers:term:max source:term:max : term => do
  let U ← elabTerm starts none
  let activeTrace ← elabTerm active none
  let u ← elabTerm team none
  let owned ← elabTerm receipt none
  let done ← elabTerm writers none
  let readers ← elabTerm source none
  let some observed ← whnfUntil (← inferType owned) ``PreparationFrame.ReturnedOwnershipAt
    | throwError "expected the original returned ownership proof"
  let some written ← whnfUntil (← inferType done) ``RoutingISA.Evaluator.ReturnedWriters
    | throwError "expected the completed writer of this frame"
  let fromOwnership ← checkedOperands observed
  let fromWriter ← checkedOperands written
  let mut table := fromOwnership
  for (formal, original) in [(`a,`sa),(`sites,`t),(`pins,`d),(`livePin,`pin),(`wire,`L),
      (`common,`header),(`publicAt,`pub),(`macroAt,`mac),(`regsAt,`reg),(`memoryAt,`mem),
      (`seen,`origin),(`ext,`exterior),(`template,`template₀),(`rows,`count),(`route,`v)] do
    let some value := fromOwnership.find? original | throwError "missing returned ownership index {original}"
    table := table.insert formal value
  for (formal, original) in [(`writerReg,`r),(`writerEnd,`t),(`entered,`m),(`after,`mt),(`events,`es),(`W,`H)] do
    let some value := fromWriter.find? original | throwError "missing actual native writer index {original}"
    table := table.insert formal value
  for (key, value) in [(`U,U),(`active,activeTrace),(`teamSlot,u),(`atOwned,owned),(`done,done),(`source,readers)] do
    table := table.insert key value
  let lemmaName := ``RoutingISA.Evaluator.PinStart.issued_writer_host
  let info ← getConstInfo lemmaName
  forallTelescope info.type fun binders _ => do
    let mut arguments := #[]
    for binder in binders do
      let key ← binder.fvarId!.getUserName
      let some value := table.find? key | throwError "missing original writer operand {key}"
      arguments := arguments.push value
    return mkAppN (← mkConstWithLevelParams lemmaName) arguments

set_option cleanup.letToHave false in
set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
private noncomputable def writerOnOriginal
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) : PSigma (fun q : Prop => q) :=
  let originalTuple := cal.issuedBareTupleAtOfCandidates grid qpos position chart reader chargeFit values h entries valid
  let ownerAt := cal.frozenIssuedOwnershipAtOriginalOfCandidates grid qpos position chart reader chargeFit values h entries valid
  let physicalAt := cal.registeredPhysicalOnOriginalSelection oper qpos position chart reader chargeFit values h entries valid
  let boots := cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
  let pin := (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h
  let nodes := boots.2.choose pin
  let room := cal.frozenFundedDirectoryRoom grid qpos position chart reader chargeFit oper.routing
  ⟨_, fun (f : registeredDomain% physicalAt) =>
    let cut := ownerAt f
    let nativeAt := physicalAt f
    let z := originalTuple f
    let U := fun v => (nodes z.1 v).start
    fun (selected : registeredDomain% nativeAt) (u : Fin (R₁+1)) =>
      let physical := nativeAt selected u
      let banked := physical.1
      let site := (originalLookupSites% selected) cut.sourceExterior u
      let boot := nodes z.1 u
      let frameAt := boot.start_frame_of_public (cal.frozenSites_frame grid qpos position chart reader chargeFit u)
      let emitted := registeredOperandWriter% (banked.2.2) site ((U u).pub)
        (boot.start_public_words) frameAt
      let hdr := boot.start_routing_header banked.1
      let done := (recordedWriters% selected) cut.sourceExterior u
      let readers := ((originalLookupStages% selected) cut.sourceExterior u).2.2.2.2
      let bundle := And.intro emitted (And.intro hdr (And.intro banked.2.1 (And.intro physical.2
        (And.intro banked.2.2 (And.intro done (And.intro readers (And.intro room.reserved
          (And.intro room.originFit room.low))))))))
      let actual := returnedHostAt% U (z.2) u cut done readers
      let kept := FiniteEvaluator.CubeAllocation.HostRetention.at_written_memory emitted.1 actual
      And.intro bundle kept⟩

set_option maxRecDepth 22000 in
set_option maxHeartbeats 25000000 in
/-- For every original positive field, the selected site on its admitted frame
provides the physical header, published packet, network, and native slotted
writer at the original team's public operand. The field's actual owned return
retains the RAM published by that same writer. -/
theorem SignedCalendarAt.writerOnOriginalSelection
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim) :
    (writerOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).1 :=
  (writerOnOriginal cal oper qpos position chart reader chargeFit values h entries valid).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalHostVisit

/-! # The source reading at an original calendar owner's returned scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction BorderVNP.Cube.Physical.NativeAssignments
set_option maxHeartbeats 3600000
set_option maxRecDepth 18000

private def originalHostVisit : MetaM Expr := do
  let .defnInfo schema ← getConstInfo ``SignedCalendarAt.NativeOriginalWriterStatement |
    throwError "expected the original calendar inputs"
  forallTelescope schema.value fun inputs _ => do
    let physical := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeWriterOnOriginal) inputs
    let returned := mkProj ``And 0 physical
    let seen := mkProj ``And 0 returned
    let atVisit := mkProj ``And 1 returned
    let recovered := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalHostReadAtSubmitted) inputs
    let some (_,left,_) := (← inferType recovered).eq? | throwError "expected the original host-reading equality"
    let some reading ← whnfUntil left ``SignedCalendarAt.OwnedHostWords | throwError "expected the source reading"
    let operands := reading.getAppArgs
    let routeIndex := operands.size-3
    let some route ← whnfUntil operands[routeIndex]! ``Routed.atRegisteredOwner |
      throwError "expected the returned route at its submitted owner"
    let routeArgs := route.getAppArgs
    let originalIndex := routeArgs.size-2
    let predicate ← withLocalDeclD `v (← inferType routeArgs[originalIndex]!) fun v => do
      withLocalDeclD `rows (← inferType operands.back!) fun rows => do
        let named := mkAppN route.getAppFn (routeArgs.set! originalIndex v)
        let property := mkAppN reading.getAppFn ((operands.set! routeIndex named).set! (operands.size-1) rows)
        mkLambdaFVars #[v,rows] property
    let visit ← mkConstWithLevelParams ``PreparationFrame.OwnedRouteOn.applyAtVisit
    let fromWriter ← forallTelescope (← inferType visit) fun binders _ => do
      let mut arguments : Std.HashMap FVarId Expr := {}
      for (name,data) in [(`seen,seen),(`atVisit,atVisit)] do
        let some parameter ← binders.findM? (fun b => return (← b.fvarId!.getUserName) == name) |
          throwError "missing owner visit operand {name}"
        let pattern ← inferType parameter
        let some head := pattern.getAppFn.constName? | throwError "expected a return or an equality"
        let some actual ← whnfUntil (← inferType data) head | throwError "expected the actual {head}"
        arguments := arguments.insert parameter.fvarId! data
        for formal in pattern.getAppArgs, original in actual.getAppArgs do
          if formal.isFVar then arguments := arguments.insert formal.fvarId! original
      let mut supplied := #[]
      for b in binders do
        let label ← b.fvarId!.getUserName
        if label == `fromWriter then return mkAppN visit supplied
        if label == `P then supplied := supplied.push predicate
        else
          let some value := arguments[b.fvarId!]? | throwError "missing the native writer operand {label}"
          supplied := supplied.push value
      throwError "missing the original return continuation"
    let workerType ← whnf (← inferType fromWriter)
    unless workerType.isForall do throwError "expected the original writer continuation"
    withLocalDeclD `readOriginalWriter workerType.bindingDomain! fun source => do
      mkLambdaFVars (inputs.push source) (← mkEqMP recovered (mkApp fromWriter source))

local elab "originalHostVisitType%" : term => do inferType (← originalHostVisit)

/-- A reading on the original writer, its pin substitutions, and its observed delivered
rows gives the reading at the actual submitted field's owner visit. -/
abbrev SignedCalendarAt.OriginalHostVisitStatement : Prop := originalHostVisitType%

/-- Restore the complete submitted route and the original owner memory after reading
the source on its own physical handoff. -/
theorem SignedCalendarAt.frozenHostSourceFromOriginalWriter : SignedCalendarAt.OriginalHostVisitStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalHostVisit)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end
