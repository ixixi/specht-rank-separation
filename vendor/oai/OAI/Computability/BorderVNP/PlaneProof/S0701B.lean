module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0622
public import OAI.Computability.BorderVNP.PlaneProof.S0699
public import OAI.Computability.BorderVNP.PlaneProof.S0691
public import OAI.Computability.BorderVNP.PlaneProof.S0010
public import OAI.Computability.BorderVNP.PlaneProof.S0655
public import OAI.Computability.BorderVNP.PlaneProof.S0670B
public import OAI.Computability.BorderVNP.PlaneProof.S0676B
public import OAI.Computability.BorderVNP.PlaneProof.S0656B
public import OAI.Computability.BorderVNP.PlaneProof.S0652
public import OAI.Computability.BorderVNP.PlaneProof.S0680
public import OAI.Computability.BorderVNP.PlaneProof.S0625B
public import OAI.Computability.BorderVNP.PlaneProof.S0663B
import all OAI.Computability.BorderVNP.PlaneProof.S0663B
public import OAI.Computability.BorderVNP.PlaneProof.S0664
public import OAI.Computability.BorderVNP.PlaneProof.S0595
public import OAI.Computability.BorderVNP.PlaneProof.S0687B
public import OAI.Computability.BorderVNP.PlaneProof.S0533B
public import OAI.Computability.BorderVNP.PlaneProof.S0684B
public import OAI.Computability.BorderVNP.PlaneProof.S0649
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalRequestFamily

/-! # The paid requests of the original reported route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

/-- Use the route returned by this lookup and the price of this execution to
read the precise family of field and team requests from the clock theorem. -/
private def requestsFromReportedRoute : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun inputs native => do
    let some slot ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
      | throwError "expected the operative signed execution"
    let rate ← mkProjection inputs[slot]! `post
    let original := native.pop ++ #[rate, native.back!]
    let clock := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.allIssuedPostsOfRequests) original
    let .forallE _ paid _ _ ← whnf (← inferType clock)
      | throwError "expected the paid requests for the returned route"
    return paid

local elab "paidOriginalReportRequests%" : term => requestsFromReportedRoute

/-- Every actual issued field and team pays its source request on the calendar
obtained from these earlier lookup reports. -/
noncomputable abbrev SignedCalendarAt.PaidRequestsOnOriginalReports := paidOriginalReportRequests%

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRegisteredReportTaskImageOnOriginalReports

/-! # Report operands on the actual returned site of the registered frame -/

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
attribute [local irreducible] stretch Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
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
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "geom₁" =>
  (selectedTask).withNetwork (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
    ((boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles)
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "elig(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    ((geoSeed).eval x₁) (leaf(vs)).property free₁ oper.grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

private def retainRegisteredTaskImages {P : Prop} (read : P) : PSigma (fun goal : Prop => goal) :=
  ⟨P,read⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private noncomputable def SignedCalendarAt.registeredImagesOnOriginalReports : PSigma (fun goal : Prop => goal) :=
  let registered := cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit
  retainRegisteredTaskImages <| fun values h reports i hist claim raw allowed operands (u : Fin (R₁+1)) =>
    let checked := registered values h reports i hist claim
    let chosen := checked.sites raw allowed
    let frame := checked.inputs.sites.frame raw allowed
    let anchor := (frame.replay hold₁ operands).1
    let seen := ((originalLookupStages% chosen) anchor u).1
    let ret := seen.choose
    let recorded := seen.choose_spec.1
    let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d
        (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) :=
      ⟨(codec(values)) hist, raw.val, claim⟩
    let wire : HeaderExterior layout₁ p.bits :=
      (HeaderExterior.changeLayout layout₁ _ (originalLookupHeader% chosen).symm p.bits).symm anchor
    recordedReturnMemory% (cal.frozenPlannerReportImageOnInstalledReturn oper.grid qpos position chart reader chargeFit
      oper.routing values hist p rfl wire u (fullPin h)) ret recorded

/-- Given all original report observations, the admitted declaration's own returned
site supplies its bounded descriptor and three frame operands at every replay and team. -/
theorem SignedCalendarAt.registeredReportTaskImageOnOriginalReports :
    (cal.registeredImagesOnOriginalReports oper qpos position chart reader chargeFit).1 :=
  (cal.registeredImagesOnOriginalReports oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSuppliedOnOriginalReports

/-! # Native sources for the original report family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

private def issuerOnOriginalReports (build : Expr → MetaM Expr) : MetaM Expr :=
  SignedCalendarAt.withCheckedRouteOperands ``SignedCalendarAt.routeInputsOnOriginalReports fun _ calibrated => do
    let issuer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) calibrated
    build issuer

local elab "originalReportIssuerType%" : term => do inferType (← issuerOnOriginalReports pure)

/-- The calibrated packet assembler and both source maps for the given original reports. -/
noncomputable abbrev SignedCalendarAt.OriginalReportPacketIssuer : Type _ := originalReportIssuerType%

/-- Assemble both the observed native source and its retained owner/placement
evidence using the same pre-call fields of the route certified by the original reports. -/
noncomputable def SignedCalendarAt.suppliedOnOriginalReports : SignedCalendarAt.OriginalReportPacketIssuer := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← issuerOnOriginalReports pure)
    Lean.Elab.Tactic.replaceMainGoal []

private def sourceOfPacket : MetaM Expr :=
  issuerOnOriginalReports fun issuer => do
    forallBoundedTelescope (← inferType issuer) (some 1) fun packets _ => do
      let acquired := mkProj ``Prod 0 (mkAppN issuer packets)
      forallBoundedTelescope (← inferType acquired) (some 1) fun fields _ => do
        let original := mkAppN packets[0]! fields
        let sources := mkProj ``Sigma 0 (mkAppN acquired fields)
        forallBoundedTelescope (← inferType sources) (some 1) fun teams _ => do
          let fromHistory := mkAppN sources teams
          let fromSite := mkProj ``Sigma 0 (mkAppN original teams)
          let equality ← mkEq fromHistory fromSite
          let kernelProof := mkApp2 (mkConst ``id [.zero]) equality (← mkEqRefl fromHistory)
          mkLambdaFVars (packets ++ fields ++ teams) kernelProof

local elab "originalReportSourceEq%" : term => do inferType (← sourceOfPacket)

/-- The identity between the acquired source and the per-team native packet on the same original field. -/
abbrev SignedCalendarAt.OriginalReportNativeIdentity : Prop := originalReportSourceEq%

/-- On each original field and team, the source used by the calibrated acquisition
is definitionally the native source in the very same physical packet. -/
theorem SignedCalendarAt.suppliedOnOriginalReports_native : SignedCalendarAt.OriginalReportNativeIdentity := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← sourceOfPacket)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRegistrationsFromReportedRosters

/-! # Registering the original report with the roster returned by its sparse argument call -/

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


variable [headerMinimum : Fact (8 ≤ header)]

local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁)
  reader.rankFits reader.boxFits).encode h

open Lean Meta Elab Tactic Term in
/-- Compare the completed issuer with the full measured source in the kernel.
This keeps the shared calibrated expressions intact during the equality check. -/
local elab "registerOriginalSource " proposedProof:term : tactic => withMainContext do
  let goal ← getMainGoal
  let wanted ← getMainTarget
  let proof ← Term.elabTerm proposedProof (some wanted)
  Term.synthesizeSyntheticMVarsNoPostponing
  let proof ← instantiateMVars proof
  let wanted ← instantiateMVars wanted
  if proof.hasMVar || proof.hasSorry then throwError "incomplete original source issuance"
  let env ← getEnv
  let ctx ← instantiateLCtxMVars (← getLCtx)
  let actual ← match Kernel.check env ctx (ShareCommon.shareCommon proof) with
    | .ok result => pure result
    | .error reason => throwError "the kernel rejected the original source proof. {reason.toMessageData (← getOptions)}"
  match Kernel.isDefEq env ctx (ShareCommon.shareCommon actual) (ShareCommon.shareCommon wanted) with
  | .ok true => pure ()
  | .ok false => throwError "the issuer returned a different original prefix"
  | .error reason => throwError "the kernel could not compare the original prefixes. {reason.toMessageData (← getOptions)}"
  goal.assign proof
  replaceMainGoal []

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
set_option cleanup.letToHave false in
private noncomputable def registrationsFromReportedRosters
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (reports : ∀ i hist claim raw allowed,
      cal.LookupReportsAt oper qpos position chart reader chargeFit values h i hist claim raw allowed) : Prop :=
  let entries := cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit values
  let valid := cal.routeInputsOnOriginalReports oper qpos position chart reader chargeFit values h reports
  let run := originalCalibratedOperation% entries through values using SignedCalendarAt.frozenRegistrationAtNativeNext
    at [h,entries,valid]
  ∀ sparse measured,
    let next := cal.frozenNativeNext oper.grid qpos position chart reader chargeFit (fullPin h) measured sparse
    ∀ raw hist v,
      (originalCalibratedOperation% run through valid using SignedCalendarAt.rostersAtRegisteredSource
        at [next,raw,hist,v]) → (run next raw hist v).registrations

open Lean Meta Elab Command Tactic in
/-- Bind the measured calendar parameters once and store the shared proof term.
The named predicate contains the quantified source and roster statement. -/
local elab "originalRegistrationTheorem " target:ident " from " claim:ident " by " body:tacticSeq : command => do
  let name := (← getCurrNamespace) ++ target.getId.eraseMacroScopes
  let source ← getRef
  liftTermElabM do
    let predicate ← realizeGlobalConstNoOverloadWithInfo claim
    let info ← getConstInfo predicate
    forallTelescope info.type fun inputs _ => do
      let required := mkAppN (mkConst predicate (info.levelParams.map mkLevelParam)) inputs
      let goal ← mkFreshExprSyntheticOpaqueMVar required
      let remaining ← Tactic.run goal.mvarId! (Tactic.evalTactic body)
      unless remaining.isEmpty do throwError "the original source proof left a registration obligation"
      let value ← instantiateMVars goal
      let proof := ShareCommon.shareCommon (← mkLambdaFVars inputs value (generalizeNondepLet := false))
      let type := ShareCommon.shareCommon (← mkForallFVars inputs required (generalizeNondepLet := false))
      addDecl (.thmDecl { name, levelParams := info.levelParams, type, value := proof })
  addDeclarationRangesFromSyntax name source target
  addDocStringCore name "Each source in the original accepting rule receives a registered prefix when its actual sparse argument call supplies the roster read on that source."

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 16000 in
set_option cleanup.letToHave false in
originalRegistrationTheorem SignedCalendarAt.originalRegistrationsFromReportedRosters
    from registrationsFromReportedRosters by
  unfold registrationsFromReportedRosters
  intro entries valid run sparse measured next raw hist v funded proposed subtotal team
  let checked := originalCheckedReadback% valid using SignedCalendarAt.routeReadbackOnOriginalReports
    at [raw,hist,subtotal]
  let declared := originalCheckedDeclaration% checked.sites at v.1
  let allowed := originalCalibratedOperation% run through values using SignedCalendarAt.frozenRouteAllowedForOwner
    at [hist,v.1.val]
  let site := checked.sites declared allowed
  have reached := (checked.returned declared allowed).1
  let sourceAt := originalCalibratedOperation% valid through h using SignedCalendarAt.frozenSourceViewOnInputs
    at [raw,hist,subtotal,checked.inputs,v.1,proposed,team]
  have identified := sourceAt.restored
  have observation := originalCalibratedOperation% run through valid using SignedCalendarAt.frozenOriginalReportObservation
    at [next,raw,hist,v.1,subtotal,proposed,team]
  have roster := funded proposed subtotal team
  let axis : Fin (cube.pred+1) := 0
  have facts := originalCalibratedOperation% run through chargeFit using SignedCalendarAt.frozenIssuedApplication
    at [oper,values,hist,v.1,team,axis]
  have frame := originalCalibratedOperation% run through chargeFit using SignedCalendarAt.frozenSites_frame at [team]
  have planner := originalCalibratedOperation% run through chargeFit using SignedCalendarAt.frozenPlannerTask_eq at []
  registerOriginalSource (exactNativeSourceIssuance% site, reached, identified, observation, roster, facts, axis, frame.symm, planner)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMarkersAtReportedExterior

/-! # Issued geometry markers on the checked site at its original exterior -/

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
attribute [local irreducible] stretch Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries

private def keepPacket {P : Prop} (packet : P) : PSigma (fun claim : Prop => claim) := ⟨P,packet⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 9000000 in
private noncomputable def SignedCalendarAt.returnedMarkers :
    PSigma (fun claim : Prop => claim) :=
  let registered := cal.routeReadbackOnOriginalReports oper qpos position chart reader chargeFit
  keepPacket <| fun values h reports pin hist claim raw allowed origin (u : Fin (R₁+1)) =>
    let chosen := (registered values h reports pin hist claim).sites raw allowed
    let attained := ((originalLookupStages% chosen) origin u).1
    let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d
        (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) :=
      ⟨(codec(values)) hist, raw.val, claim⟩
    let wire : HeaderExterior layout₁ p.bits :=
      (HeaderExterior.changeLayout layout₁ _ (originalLookupHeader% chosen).symm p.bits).symm origin
    recordedReturnMemory% (cal.frozenMarkerPacketOnInstalledReturn oper.grid qpos position chart reader chargeFit
      values hist p rfl wire u (fullPin h)) attained.choose attained.choose_spec.1

/-- The registered original site's own completed startup return supplies its packet of marker
words, inverse ranks and marker bounds on the receiving team. -/
theorem SignedCalendarAt.markersAtOriginalReportedExterior :
    (cal.returnedMarkers oper qpos position chart reader chargeFit).1 :=
  (cal.returnedMarkers oper qpos position chart reader chargeFit).2

end Diagonal

end BorderVNP
end Computability
end OAI

end
