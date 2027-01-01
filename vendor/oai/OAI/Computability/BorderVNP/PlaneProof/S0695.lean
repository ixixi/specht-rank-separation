module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0691
public import OAI.Computability.BorderVNP.PlaneProof.S0683
public import OAI.Computability.BorderVNP.PlaneProof.S0686
public import OAI.Computability.BorderVNP.PlaneProof.S0643
public import OAI.Computability.BorderVNP.PlaneProof.S0632B
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0643B
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0686B
public import OAI.Computability.BorderVNP.PlaneProof.S0669B
public import OAI.Computability.BorderVNP.PlaneProof.S0676
public import OAI.Computability.BorderVNP.PlaneProof.S0621B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarAdmittedRegisteredExecution

/-! # The original measured registrations and writer charges realize the funded execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

set_option maxHeartbeats 8500000
set_option maxRecDepth 16000

/-- Read the source observations at the selected measured continuation and map its issued writer
requests to the actual retained register of team zero. -/
private def executionOnObservedReports : MetaM (Expr × Expr) := do
  let executionName := ``SignedCalendarAt.fundedRegisteredExecution
  let info ← getConstInfo executionName
  forallBoundedTelescope info.type (some 56) (whnfType:=true) fun args _ => do
    let n := args.size
    let last := args.extract (n-5) n
    let names ← last.mapM fun v => do pure (← v.fvarId!.getDecl).userName.eraseMacroScopes
    unless names==#[`valid,`measured,`funded,`registered,`charged] do throwError "unexpected native receipt arguments {names}"
    let valid := last[0]!
    let measured := last[1]!
    let funded := last[2]!
    let nativeRegistered := last[3]!
    let nativeCharges := last[4]!
    let prefixArgs := args.extract 0 (n-2)
    let calInputs ← forallTelescope (← inferType valid) fun _ clause => do
      let some checked ← withTransparency .all <| whnfUntil clause ``SignedCalendarAt.FrozenRouteChecks
        | throwError "missing original checked field inputs"
      let pars := checked.getAppArgs
      return (pars.extract 0 (pars.size-3)).push valid
    let supplied := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) (calInputs.push funded)
    let sparse := mkProj ``Prod 1 supplied
    let agreement := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRegisteredRunsAtMeasuredSelection)
      (calInputs ++ #[measured,sparse])
    let originalRegs ← inferType nativeRegistered
    let (reported, castReport) ← forallBoundedTelescope originalRegs (some 3) (whnfType:=true) fun xyz target => do
      let same := mkAppN agreement xyz
      let some proposition ← withTransparency .all <| whnfUntil (← inferType same) ``Eq
        | throwError "the measured registration was not restored"
      let endpoints := proposition.getAppArgs
      let ctx ← instantiateLCtxMVars (← getLCtx)
      let .ok true := Kernel.isDefEq (← getEnv) ctx (← instantiateMVars endpoints[2]!)
          (← instantiateMVars target) | throwError "the measured registration refers to another physical return"
      let input ← mkForallFVars xyz endpoints[1]!
      let cast ← withLocalDeclD `witness endpoints[1]! fun witness => do
        let result := mkAppN (mkConst ``Eq.mp [.zero]) #[endpoints[1]!,endpoints[2]!,same,witness]
        mkLambdaFVars (xyz.push witness) result
      return (input, cast)
    let some oi ← prefixArgs.findIdxM? (fun x => do pure ((← x.fvarId!.getDecl).userName.eraseMacroScopes == `oper))
      | throwError "the funded program has no operative calendar"
    let rate ← mkAppM ``FrozenExecutionAt.post #[prefixArgs[oi]!]
    let post := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.issuedClockOfPostRequests)
      (calInputs.pop ++ #[rate,valid])
    let .forallE _ requestsType _ _ ← whnf (← inferType post) | throwError "the original writer has no registered request"
    let column := mkAppN (← mkConstWithLevelParams executionName) prefixArgs
    withLocalDeclD `reports reported fun reports =>
      withLocalDeclD `requests requestsType fun requests => do
        let registered ← forallBoundedTelescope originalRegs (some 3) (whnfType:=true) fun xyz _ => do
          let receipt := (mkAppN castReport (xyz.push (mkAppN reports xyz))).headBeta
          mkLambdaFVars xyz receipt
        let originalPost := mkApp post requests
        let kept ← forallBoundedTelescope (← inferType nativeCharges) (some 1) (whnfType:=true) fun field _ => do
          let after := mkAppN originalPost field
          let .forallE _ team _ _ ← whnf (← inferType after) | throwError "missing original team coordinate"
          let zero ← mkAppOptM ``OfNat.ofNat #[some team,some (mkNatLit 0),none]
          mkLambdaFVars field (mkApp after zero)
        let native := mkAppN column #[registered,kept]
        let ty ← inferType native
        let xs := prefixArgs ++ #[reports,requests]
        let conclusion ← mkForallFVars xs ty
        let proof ← mkLambdaFVars xs native
        unless !proof.hasFVar && !conclusion.hasFVar do throwError "an independent registered source remained"
        return ShareCommon.shareCommon' (conclusion,proof)

local elab "observedRegisteredExecution%" : term => do
  let (claim,execution) ← executionOnObservedReports
  let level ← getLevel claim
  let resultSort := mkSort level
  let id := mkLambda `Result .default resultSort (mkBVar 0)
  return mkAppN (mkConst ``PSigma.mk [level.succ,level]) #[resultSort,id,claim,execution]

set_option Elab.async false in
private noncomputable def observedProgram : (Result : Type 1) ×' Result := observedRegisteredExecution%

/-- The registered source reports at the measured continuation and the actual writer requests
on the selected fields furnish the original wired pin execution. -/
noncomputable def SignedCalendarAt.fundedExecutionAtReportedPost : observedProgram.1 := observedProgram.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarWriterPostBareClock

/-! # The original bare visits on a measured writer's post family -/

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

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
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

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local notation "params₁" => pairedTableParameters (l+1) (size₁)
local notation "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local notation "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local notation3 (prettyPrint := false) "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local notation "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local notation "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local notation "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)
local notation "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁

attribute [local irreducible] BootedPinStart.AllBootChargedVisits BootedPinStart.AllIssuedPost
  BootedPinStart.routedBareTuple PinStart.ChargedPost PinStart.ChargedVisit SignedCalendarAt.frozenRoutedInputs
  SignedCalendarAt.FrozenBareVisitCharges

private def onWriterPost {V I : Type} {Entries : V → Type}
    {Checks : (v : V) → I → Entries v → Type}
    {Request Nominal : (v : V) → (i : I) → (e : Entries v) → Checks v i e → Prop}
    (_ : ∀ v i e c, Request v i e c → Nominal v i e c) (atPin : I → Prop) : Prop :=
  ∀ v i e c, Nominal v i e c → atPin i

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
/-- Bare charges from the very nominal post family returned by the physical
writer's request, with its exact routed fields, task, and calibrated clock. -/
noncomputable def SignedCalendarAt.WriterPostToBareRequest
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) : Prop :=
  onWriterPost
    (fun values h entries valid =>
      cal.allIssuedPostsOfRequests grid qpos position chart reader chargeFit values h entries oper.post valid)
    (fun h => cal.FrozenBareVisitCharges grid qpos position chart reader chargeFit (fullPin h))

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
/-- Transfer the actual writer's post and the original public charge together
to every positive bare tuple of the frozen reader. -/
theorem SignedCalendarAt.frozenBareVisitsOfWriterPost
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) :
    cal.WriterPostToBareRequest grid qpos position chart reader chargeFit oper := by
  unfold SignedCalendarAt.WriterPostToBareRequest onWriterPost
  intro values h entries valid post
  let decoder := cal.frozenIssuedHistoryDecoder grid qpos position chart reader chargeFit values (fullPin h)
  unfold SignedCalendarAt.FrozenBareVisitCharges
  have charged := BootedPinStart.PreparedHistoryDecoder.bareChargesFromMeasuredProfile
    (decoder:=decoder) (routed:=_) (task:=_) (A:=_) (cost:=_)
    (entryWords:=_) (indexBits:=_) (tallyDim:=_) (subt:=_) (P:=_) (L₀:=_) (F:=_) (H:=_)
    (post:=post)
    (profile:=fun historyIndex fields ex seen encoded =>
      cal.frozenSites_profile_prefix_early grid qpos position chart reader chargeFit
        oper.front oper.routing oper.startup.1 (oper.startup.2 rfl cal chart reader chargeFit)
        values historyIndex fields (fullPin h) ex seen encoded)
  exact charged

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarBuilderAtReplay

/-! # The checked calendar builder and its reached reports -/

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

local notation "n₁" => l+1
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
local notation3 (prettyPrint := false) "packet(" vs "," hist ")" =>
  (plan₁).signedPackets oper.grid.count tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 (bounds₁).2.1 number₁ (selectedTask).p.privateGap hist
local notation3 (prettyPrint := false) "source(" vs "," hist ")" =>
  (plan₁).signedReportSources (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
    (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
    (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
    prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs ((geoSeed).eval x₁) (leaf(vs)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ oper.grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1 (geo₁).literalSize
    (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ (fun u => ((selectedSites).publicWords u 0).val)
    (fun _ => origin₁)

-- Both operations act on the same selected native frame. Reuse the complete
-- index, inventory and layout information recorded in the chosen sites.
open Lean Meta Elab Term in
private def operationAtReturnedLookup (name : Name) (chosen : Expr) : MetaM Expr := do
  let some native ← whnfUntil (← inferType chosen) ``PreparationFrame.SelectedLookupSites
    | throwError "expected an original returned lookup"
  let operation ← getConstInfo name
  forallTelescope operation.type fun args _ => do
    let some cut ← args.findIdxM? fun x => return (← x.fvarId!.getUserName) == `chosen
      | throwError "the lookup operation has no selected site"
    let some domain ← whnfUntil (← inferType args[cut]!) ``PreparationFrame.SelectedLookupSites
      | throwError "the operation does not act on returned sites"
    let formal := domain.getAppArgs
    let actual := native.getAppArgs
    let actualArgs ← (args.extract 0 cut).mapM fun binder => do
      let some j := formal.findIdx? (· == binder)
        | throwError "unrecorded parameter in the lookup operation"
      return actual[j]!
    let universeMap := (domain.getAppFn.constLevels!.zip native.getAppFn.constLevels!).filterMap fun (l,r) =>
      if let .param n := l then some (n,r) else none
    let levels ← operation.levelParams.mapM fun level => do
      let some (_,u) := universeMap.find? (·.1 == level) | throwError "unrecorded universe in the lookup"
      return u
    return mkAppN (Lean.mkConst name levels) (actualArgs.push chosen)

-- Retain the comparison already read from the original mathematical packet.
open Lean Meta Elab Term in
local elab "reverseReturnedLabel%" proof:term:max : term => do
  let same ← elabTerm proof none
  let some eq ← whnfUntil (← inferType same) ``Eq | throwError "expected the recorded label equality"
  return mkAppN (Lean.mkConst ``Eq.symm eq.getAppFn.constLevels!) (eq.getAppArgs.push same)

-- Every operand is already determined by the particular observed call. Elaborate
-- the one higher-order argument at the constructor's own retained site family.
open Lean Meta Elab Term in
local elab "registeredReturnedBuilder%" chosen:term:max "[" ops:term,* "]"
    callback:term:max reached:term:max payment:term:max : term => do
  let selected ← elabTerm chosen none
  let operation ← operationAtReturnedLookup
    ``PreparationFrame.SelectedLookupSites.admittedWithReportsOnLabel selected
  let args ← ops.getElems.mapM fun op => elabTerm op none
  let replayType ← forallTelescope (← inferType operation) fun ps _ => do
    let some k ← ps.findIdxM? fun p => return (← p.fvarId!.getUserName) == `K
      | throwError "the registered constructor has no replay predicate"
    unless k == args.size do throwError "the registered constructor has a different argument list"
    return ← inferType ps[k]!
  let predicate ← elabTerm callback (some replayType)
  let hit ← elabTerm reached none
  let paid ← elabTerm payment none
  let witness := mkAppN operation (args ++ #[predicate,hit,paid])
  let assertion ← inferType witness
  return mkApp2 (Lean.mkConst ``PLift.up [.zero]) assertion witness

open Lean Meta Elab Term in
local elab "paidOnReturnedFrame%" chosen:term:max semantic:term:max fixed:term:max
    frames:term:max sources:term:max paid:term:max : term => do
  let selected ← elabTerm chosen none
  let label ← elabTerm semantic none
  let block ← elabTerm fixed none
  let frameEq ← elabTerm frames none
  let sourceEq ← elabTerm sources none
  let after ← elabTerm paid none
  let some f ← whnfUntil (← inferType frameEq) ``Eq
    | throwError "expected the equality of the original call templates"
  let some s ← whnfUntil (← inferType sourceEq) ``Eq
    | throwError "expected the equality of the original report sources"
  let transfer ← operationAtReturnedLookup ``PreparationFrame.SelectedLookupSites.paidAtCoordinates selected
  return mkAppN transfer #[label,block,f.getAppArgs[1]!,f.getAppArgs[2]!,
    s.getAppArgs[1]!,s.getAppArgs[2]!,frameEq,sourceEq,after]

-- The report certificate already contains the actual frame and site arguments.
-- Apply the paid continuation to those same arguments.
open Lean Meta Elab Term in
local elab "originalPayment%" proof:term:max : term => do
  let reached ← elabTerm proof none
  let some reports ← whnfUntil (← inferType reached) ``SignedCalendarAt.frozenReportK
    | throwError "expected reached calendar reports"
  let after := Lean.mkConst ``SignedCalendarAt.frozenReportKAfterOwned reports.getAppFn.constLevels!
  return mkApp (mkAppN after reports.getAppArgs) reached

set_option cleanup.letToHave false in
set_option maxHeartbeats 13000000 in
/-- Retain the calendar's attained publication and report states when the
checked owner scanner installs a builder for this declaration. -/
noncomputable def SignedCalendarAt.frozenBuilderAtFromReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val)
    (reached : cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :=
  let lookup := cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let physical := cal.frozenBuilderRoom oper.grid qpos position chart reader chargeFit oper.routing
  let early := cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit
  let planner := cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit
  let eqTask := early.symm.trans planner
  let fits (t : SignedTaskArena.Layout) := t.cube.header.a=t.cube.n+1 ∧ t.after.packed≤2^w₁ ∧
    t.cube.ReplayRoom w₁ (initial₁).frame ∧ 1≤t.cube.K
  let room : fits planner₁ := (congrArg fits eqTask).mp physical
  let names := cal.frozenLookup_packetLabel oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let after := originalPayment% reached
  let paidAtSource := paidOnReturnedFrame% lookup ((packet(values,hist)).label) hold₁
    (congrArg (fun t : SignedTaskArena.Layout => t.lookupFrame 0) eqTask)
    (cal.issuedReportSource_atCommonFrame oper.grid qpos position chart reader chargeFit values hist) after
  let signed := cal.frozenLookupSignedWords oper qpos position chart reader chargeFit values h i hist claim raw allowed
  registeredReturnedBuilder% lookup
    [(packet(values,hist)).label, reverseReturnedLabel% names, hold₁, (selectedTask).lookupFrame 0,
     source(values,hist), signed, raw.property, allowed, room.1, room.2.1, oper.dictionary,
     room.2.2.1, room.2.2.2]
    (fun _ _ _ s => frozenReportKAtLookup%
      (cal.frozenReportK oper.grid qpos position chart reader chargeFit values hist) hold₁ raw.val s)
    reached paidAtSource

end Diagonal

end BorderVNP
end Computability
end OAI

end
