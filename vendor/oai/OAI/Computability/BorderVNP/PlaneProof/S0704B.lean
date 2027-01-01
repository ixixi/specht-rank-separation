module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0687B
public import OAI.Computability.BorderVNP.PlaneProof.S0676B
public import OAI.Computability.BorderVNP.PlaneProof.S0701B
public import OAI.Computability.BorderVNP.PlaneProof.S0701
public import OAI.Computability.BorderVNP.PlaneProof.S0692
public meta import OAI.Computability.BorderVNP.PlaneProof.S0692
public import OAI.Computability.BorderVNP.PlaneProof.S0699
public import OAI.Computability.BorderVNP.PlaneProof.S0655B
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0702
public import OAI.Computability.BorderVNP.PlaneProof.S0692B
public import OAI.Computability.BorderVNP.PlaneProof.S0490B
public import OAI.Computability.BorderVNP.PlaneProof.S0622
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedGeometryOnOriginalReports

/-! # Sparse report geometry on the original submitted family -/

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
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows RoutingISA.SignedTaskArena
open BorderVNP.Cube.Physical.NativeAssignments

private def originalReportProof {claim : Prop} (proof : claim) : PSigma (fun p : Prop => p) :=
  ⟨claim, proof⟩

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
private noncomputable def geometryOnReportVisits
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let task := cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let candidates := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let images := cal.registeredReportTaskImageOnOriginalReports oper qpos position chart reader chargeFit values h reports
  originalReportProof <| fun (f : nativeCheckedFieldType% checks) (u : Fin (R₁+1)) =>
    let route := f.2.2.1.val
    let raw := SignedPrep.routeBroadcast task.cube _ route
    let allowed := cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values f.2.1
    let operands := declaredWords task.cube _ (decodedBroadcast task.cube raw.val)
      ⟨route,(decoded_routeBroadcast task.cube _ route).symm⟩
    let result := candidates f
    issuedOnAttainedOwner% (result.1.choose_spec.choose_spec.some) (result.2) u
      (images f.1 f.2.1 f.2.2.2.1 raw (allowed route) operands u)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- The submitted family fixes the grouped rows, geometry, task addresses and control
words read by every receiving team at its original report return. -/
theorem SignedCalendarAt.fundedGeometryOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (geometryOnReportVisits cal oper qpos position chart reader chargeFit values h reports).1 :=
  (geometryOnReportVisits cal oper qpos position chart reader chargeFit values h reports).2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
private noncomputable def openingOnReportVisits
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let candidates := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  originalReportProof <| fun (f : nativeCheckedFieldType% checks) (u : Fin (R₁+1)) =>
    let result := candidates f
    openedOnAttainedOwner% (result.1.choose_spec.choose_spec.some) (result.2) u

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
set_option cleanup.letToHave false in
/-- Each receiving team's original lookup supplies the track bounds, frame, header
and memory placement used by its subsequent signed report opener. -/
theorem SignedCalendarAt.fundedOpensOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (openingOnReportVisits cal oper qpos position chart reader chargeFit values h reports).1 :=
  (openingOnReportVisits cal oper qpos position chart reader chargeFit values h reports).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedDispatchOnOriginalReports

/-! # Recovering both scans from the original lookup reports -/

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
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

open RoutingISA.Evaluator.SignedPrep _root_.OAI.Computability.BorderVNP.Cube

open RoutingISA.FragmentRows RoutingISA.SignedTaskArena
set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
set_option cleanup.letToHave false in
private noncomputable def dispatchOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : PSigma (fun p : Prop => p) :=
  let checks := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let found := cal.reportedCandidateOnOriginalReports oper qpos position chart reader chargeFit values h reports
  originalDispatchReports% (nativeWritersForChecked% checks) found

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
set_option cleanup.letToHave false in
/-- For the particular original sparse emitter, read both scanners and allocations
from the actual returned candidate's bank and its own count digits, and recover
the supplemental stream on that same dispatch. -/
theorem SignedCalendarAt.fundedDispatchOnOriginalReports
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) :
    (dispatchOnOriginalReports cal oper qpos position chart reader chargeFit values h reports).1 :=
  (dispatchOnOriginalReports cal oper qpos position chart reader chargeFit values h reports).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMarkersOnOriginalReports

/-! # The issued marker packet on every original reported field and receiving team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ReportedFieldMarkers
open Lean Meta Elab Term Command RoutingISA RoutingISA.Evaluator TeamContraction

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000
set_option synthInstance.maxSize 4000

private def projection (x : Expr) (i : Nat) : MetaM Expr := do
  let t ← whnf (← inferType x)
  let some n := t.getAppFn.constName? | throwError "missing native product"
  return mkProj n i x

private def indexed (args : Array Expr) (key : Name) : MetaM Nat := do
  let some ix ← args.findIdxM? fun x => return (← x.fvarId!.getUserName) == key |
    throwError "missing original input {key}"
  return ix

/-- The registered native owner carries its actual source exterior as an index. -/
private def ownerIndex (owner : Expr) : TermElabM (Expr × Expr) := do
  let scope ← instantiateLCtxMVars (← getLCtx)
  let ty ← match Kernel.check (← getEnv) scope (ShareCommon.shareCommon owner) with
    | .ok t => pure t
    | .error err => throwError "invalid original ownership: {err.toMessageData (← getOptions)}"
  let some receipt ← whnfUntil ty ``PreparationFrame.ReturnedOwnershipAt |
    throwError "the original cell owner has no attained exterior"
  let sig ← getConstInfo ``PreparationFrame.ReturnedOwnershipAt
  forallBoundedTelescope sig.type (some receipt.getAppNumArgs) fun args _ =>
    return (receipt.getAppArgs[← indexed args `origin]!,receipt.getAppArgs[← indexed args `R]!)

private def markerOnField (inputs : Array Expr) (checks f : Expr) : TermElabM (Expr × Expr) := do
  let take := fun (key : Name) => do return inputs[← indexed inputs key]!
  let syntaxOf := fun (key : Name) => do exprToSyntax (← take key)
  let pin ← projection f 0
  let tail ← projection f 1
  let hist ← projection tail 0
  let parts ← projection tail 1
  let route ← projection (← projection parts 0) 0
  let claim ← projection (← projection parts 1) 0
  let cal ← syntaxOf `cal
  let oper ← syntaxOf `oper
  let position ← syntaxOf `position
  let chart ← syntaxOf `chart
  let reader ← syntaxOf `reader
  let charge ← syntaxOf `chargeFit
  let values ← syntaxOf `values
  let qpos ← syntaxOf `qpos
  let hi ← exprToSyntax hist
  let rt ← exprToSyntax route
  let honest ← elabTerm (← `(SignedCalendarAt.frozenRouteAllowedForOwner $cal ($oper).grid $qpos $position $chart $reader $charge $values $hi)) none
  let declared ← elabTerm (← `(SignedPrep.routeBroadcast (SignedCalendarAt.frozenPlannerTask $cal ($oper).grid $qpos $position $chart $reader $charge).cube _ $rt)) none
  let entries ← elabTerm (← `(SignedCalendarAt.frozenFrameEntries $cal ($oper).grid $qpos $position $chart $reader $charge $values)) none
  synthesizeSyntheticMVarsNoPostponing
  let allowed := mkApp (← instantiateMVars honest) route
  let raw ← instantiateMVars declared
  let issued ← nativeWriterOnCheckedRoutes checks
  let w := issued.getAppArgs
  let owner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates)
    (w.extract 0 (w.size-1) ++ #[← instantiateMVars entries,checks,f])
  let (anchor, teamPred) ← ownerIndex owner
  let family := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.markersAtOriginalReportedExterior) inputs
  let observed := mkAppN family #[pin,hist,claim,raw,allowed,anchor]
  let team := mkApp (Lean.mkConst ``Fin) (mkApp (Lean.mkConst ``Nat.succ) teamPred)
  withLocalDeclD `u team fun u => do
    let marked := mkApp observed u
    let ctx ← instantiateLCtxMVars (← getLCtx)
    let type ← match Kernel.check (← getEnv) ctx (ShareCommon.shareCommon marked) with
      | .ok t => pure t
      | .error err => throwError "invalid marker on the original field: {err.toMessageData (← getOptions)}"
    let some predicate ← whnfUntil type ``SignedCalendarAt.frozenIssuedMarkerPacket |
      throwError "expected the complete packet on this returned geometry"
    let vars := inputs ++ #[f,u]
    return (← mkForallFVars vars predicate,← mkLambdaFVars vars marked)

run_cmd liftTermElabM do
  let prior ← getConstInfo ``SignedCalendarAt.routeReadbackOnOriginalReports
  let (type,proof) ← forallTelescope prior.type fun params _ => do
    let inputs := params.extract 0 ((← indexed params `reports)+1)
    let checks := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeInputsOnOriginalReports) inputs
    let writer ← nativeWriterOnCheckedRoutes checks
    let .forallE _ field _ _ ← whnf (← inferType writer) | throwError "missing true native field"
    withLocalDeclD `f field fun f => markerOnField inputs checks f
  let proof := ShareCommon.shareCommon (← instantiateMVars proof)
  if proof.hasFVar || proof.hasMVar || proof.hasSorry then throwError "unclosed marker proof"
  let name := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedMarkersOnOriginalReports
  let signature := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportedMarkerStatement
  let fullType := ShareCommon.shareCommon type
  addDecl (forceExpose := true) (.defnDecl {name := signature, levelParams := prior.levelParams, type := .sort .zero, value := fullType, hints := .abbrev, safety := .safe})
  let some _ := (← getEnv).toKernelEnv.find? signature | throwError "unregistered marker proposition"
  addDocStringCore signature "The issued marker packet on the returned geometry of each original field and receiving team."
  let target := Lean.mkConst signature (prior.levelParams.map Level.param)
  addDecl (.thmDecl {name, levelParams := prior.levelParams, type := target, value := proof})
  let some _ := (← getEnv).toKernelEnv.find? name | throwError "unregistered marker theorem"
  addDocStringCore name "The registered field’s own returned geometry contains the issued marker words, inverse ranks and marker bounds at the exterior of its actual owner."

end Diagonal.ReportedFieldMarkers

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportFundingAtMarker

/-! # The physically funded reader on the reported field's original geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports

set_option maxHeartbeats 12000000
set_option maxRecDepth 26000
set_option cleanup.letToHave false

/-- Select the certificate in the actual calibrated fuel argument, retaining
the checked route supplied by the original raw report family. -/
private def fundedAtOriginalChecks (inputs calibrated : Array Expr) : MetaM Expr := do
  let some oper ← inputs.findM? (fun x => return (← x.fvarId!.getUserName) == `oper)
    | throwError "missing the calibrated original execution"
  let .defnInfo body ← getConstInfo ``SignedCalendarAt.FundedEmissionReadback |
    throwError "expected the original funded readback type"
  let atFuel ← forallBoundedTelescope body.value (some (calibrated.size+1)) fun params _ => do
    let some i ← params.findIdxM? (fun x => return (← x.fvarId!.getUserName) == `funding)
      | throwError "missing the calendar's original funding field"
    return i
  let fuel ← mkProjection oper `funding
  return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.fundedReturnedOrdinalReadout)
    (calibrated.extract 0 atFuel ++ #[fuel] ++ calibrated.extract atFuel calibrated.size)

private def originalReportRecord (reached : Expr) : MetaM Expr := do
  let mut witness := mkProj ``And 0 reached
  for _ in [0:2] do
    let some ex ← whnfUntil (← inferType witness) ``Exists | throwError "missing the issued bank and data word"
    witness := mkAppN (mkConst ``Classical.choose_spec ex.getAppFn.constLevels!) (ex.getAppArgs.push witness)
  let some ne ← whnfUntil (← inferType witness) ``Nonempty | throwError "missing the actual returned candidate"
  return mkAppN (mkConst ``Classical.choice ne.getAppFn.constLevels!) (ne.getAppArgs.push witness)

private def fundingAtSourceMarker : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs calibrated => do
    let checks := calibrated.back!
    let found := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) inputs
    let readback := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.routeReadbackOnOriginalReports) inputs
    let selection ← SignedCalendarAt.certifyOnCheckedCalendar ``SignedCalendarAt.canonicalEntryOnOriginalSelection inputs calibrated
    let writer ← nativeWriterOnCheckedRoutes checks
    let paid ← fundedAtOriginalChecks inputs calibrated
    let outcome := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.OriginalReportEmissionRows) inputs
    forallBoundedTelescope outcome (some 5) fun issued _ => do
      let #[f, u, fit, cells, e] := issued | throwError "expected the original funded field, team, and emission"
      let attained := mkApp found f
      let record ← originalReportRecord attained
      let visit := mkProj ``And 1 attained
      let selected ← SignedCalendarAt.selectIssuedSite readback selection f
      let words := mkProj ``And 1 (mkProj ``And 1 (mkApp writer f))
      withLetDecl `actualOriginalReturn (← inferType record) record fun actual => do
        let value ← withLetDecl `originalFunding (← inferType paid) paid fun funded => do
          let result ← TermElabM.run' do
            let C ← exprToSyntax actual
            let atVisit ← exprToSyntax visit
            let team ← exprToSyntax u
            let receipt ← withoutErrToSorry <| elabTerm (← `(preparedOnAttainedOwner% $C $atVisit $team)) none
            synthesizeSyntheticMVarsNoPostponing
            let (seed, allocation) ← attainedOriginalReportOperands (← instantiateMVars receipt)
            let some allocated ← whnfUntil (← inferType allocation) ``ReportAllocation |
              throwError "expected the actual report bank"
            let some recType ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
              throwError "expected the registered returned candidate"
            let recInfo ← getConstInfo recType.getAppFn.constName!
            let sites ← forallBoundedTelescope recInfo.type (some recType.getAppNumArgs) fun bs _ => do
              let some i ← bs.findIdxM? (fun b => return (← b.fvarId!.getUserName) == `site)
                | throwError "missing its original site family"
              return recType.getAppArgs[i]!
            let ram ← mkAppM ``readings #[← mkProjection (mkApp sites u) `geometry]
            let atMarker := mkAppN funded #[f, u, allocated.getAppArgs[2]!, ram]
            let next ← whnf (← inferType atMarker)
            unless next.isForall && next.bindingName! == `marked do throwError "lost the original marker operand"
            withLocalDeclD `reportedMarker next.bindingDomain! fun marked => do
              let observed ← physicalReadOnOriginalReport funded f u actual visit selected words seed allocation marked fit cells e
              mkLambdaFVars #[marked] observed
          mkLambdaFVars #[funded] result (generalizeNondepLet := false)
        let original ← mkLambdaFVars #[actual] value (generalizeNondepLet := false)
        mkLambdaFVars issued original (generalizeNondepLet := false)

open Lean Elab Command in
run_cmd liftTermElabM do
  let source ← getConstInfo ``SignedCalendarAt.routeInputsOnOriginalReports
  let value := ShareCommon.shareCommon (← instantiateMVars (← fundingAtSourceMarker))
  if value.hasMVar || value.hasFVar || value.hasSorry then
    throwError "the funded read has an unresolved original field or emission"
  let target := ShareCommon.shareCommon (← instantiateMVars (← inferType value))
  unless ← isProp target do throwError "expected the funded read at the original geometry marker"
  let statement := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalMarkerFundingStatement
  let result := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.fundedReadAtOriginalReportMarker
  let levels := source.levelParams
  addDecl (forceExpose := true) (.defnDecl {
    name := statement
    levelParams := levels
    type := .sort .zero
    value := target
    hints := .abbrev
    safety := .safe
  })
  addDocStringCore statement "The native funded read of every emitted field, indexed by its returned geometry marker."
  addDecl (.thmDecl {
    name := result
    levelParams := levels
    type := Lean.mkConst statement (levels.map mkLevelParam)
    value := value
  })
  addDocStringCore result "The funded read at the original returned marker, with its native cell bank and observed cell owners."
  let some (.thmInfo _) := (← getEnv).toKernelEnv.find? result |
    throwError "missing the original funded read in the checked environment"

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalCanonicalReportReceipt

/-! # The signed report of each original team at the original canonical directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyCellReports FiniteEvaluator
set_option maxHeartbeats 10000000
set_option maxRecDepth 22000
set_option cleanup.letToHave false

open Lean Meta Elab Term in
/-- Read the original site, layout, cursor and bank from the same attained
control and allocation before transporting the signed words to the canonical directory. -/
local elab "attainedCanonicalReport% " raw:term:max carry:term:max ready:term:max
    place:term:max prepared:term:max allocated:term:max : term => withoutErrToSorry do
  let source ← elabTerm raw none
  let transport ← elabTerm carry none
  let control ← elabTerm ready none
  let placement ← elabTerm place none
  let seed ← elabTerm prepared none
  let allocation ← elabTerm allocated none
  let some opened ← whnfUntil (← inferType control) ``OpenSuffix.Ready |
    throwError "expected the original opened control"
  let some scan ← whnfUntil opened.getAppArgs[0]! ``RoutingISA.SignedTaskArena.Layout.openInputs |
    throwError "expected the physical bundle headers and owners"
  let #[_, _, _, offsets, ctl, live, ports, bundles, bits, homes, headers] := scan.getAppArgs |
    throwError "unexpected original report opening"
  let some input ← whnfUntil (← inferType seed) ``PreparedReportInput |
    throwError "expected the prepared original cells"
  let #[_, layout, _, _, rows, cursor, width] := input.getAppArgs |
    throwError "unexpected prepared report row"
  let some bank ← whnfUntil (← inferType allocation) ``ReportAllocation |
    throwError "expected the allocated original cell bank"
  let native := mkAppN source #[bundles, bits, offsets, ctl, live, ports, homes, headers, control,
    placement, layout, rows, cursor, width, seed, bank.getAppArgs[2]!, allocation]
  let address ← whnf (← inferType native)
  let some eq ← whnfUntil address.bindingDomain! ``Eq | throwError "expected the original bank address"
  let received := mkApp native (← mkEqRefl eq.getAppArgs[1]!)
  let some recorded ← whnfUntil (← inferType received) ``RoutingISA.SignedTaskArena.ReportWords |
    throwError "expected the returned report words"
  let #[_, frame, _, written, output, signed] := recorded.getAppArgs |
    throwError "unexpected original returned word coordinates"
  return mkAppN transport #[frame, written, output, signed, received]

private def reportedWordsAtOriginalCells : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs _ => do
    let found := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportedCandidateOnOriginalReports) inputs
    let words := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.reportWordsOnOriginalReports) inputs
    let slots := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.canonicalEntryOnOriginalReports) inputs
    forallBoundedTelescope (← inferType words) (some 2) fun pair _ => do
      let #[f, u] := pair | throwError "expected the original field and its team"
      let observedField := mkApp found f
      let reached := mkProj ``And 0 observedField
      let bank ← mkAppM ``Classical.choose_spec #[reached]
      let digits ← mkAppM ``Classical.choose_spec #[bank]
      let C ← mkAppM ``Classical.choice #[digits]
      let opened ← mkProjection C `opened
      let control := mkApp (mkProj ``And 1 opened) u
      let raw := mkProj ``And 1 (mkAppN words pair)
      let slot := mkAppN slots pair
      let canon := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 slot))
      let result ← TermElabM.run' do
        let entry ← exprToSyntax control
        let ready ← exprToSyntax (← mkProjection control `ready)
        let placed ← withoutErrToSorry <| elabTerm (← `(originalPaidPlacement% $entry)) none
        let candidate ← exprToSyntax C
        let reachedVisit ← exprToSyntax (mkProj ``And 1 observedField)
        let team ← exprToSyntax u
        let receipt ← withoutErrToSorry <| elabTerm (← `(preparedOnAttainedOwner% $candidate $reachedVisit $team)) none
        synthesizeSyntheticMVarsNoPostponing
        let (source, allocation) ← attainedOriginalReportOperands (← instantiateMVars receipt)
        let home ← exprToSyntax source
        let banks ← exprToSyntax allocation
        let observed ← exprToSyntax raw
        let canonical ← exprToSyntax canon
        let position ← exprToSyntax placed
        let returned ← withoutErrToSorry <| elabTerm (← `(attainedCanonicalReport% $observed $canonical $ready $position $home $banks)) none
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars returned
      mkLambdaFVars pair result

local elab "reportedWordsAtOriginalCells%" : term => reportedWordsAtOriginalCells

private noncomputable def issuedCanonicalReturn : PSigma fun claim : Prop => claim :=
  ⟨_, reportedWordsAtOriginalCells%⟩

/-- The signed original sparse report at each field and team, with its
actual original cells and bank written into the canonical directory. -/
theorem SignedCalendarAt.encodedWordsOnOriginalReports : issuedCanonicalReturn.1 :=
  issuedCanonicalReturn.2

end Diagonal

end BorderVNP
end Computability
end OAI

end
