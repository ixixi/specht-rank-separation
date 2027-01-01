module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0668
import all OAI.Computability.BorderVNP.PlaneProof.S0668
public import OAI.Computability.BorderVNP.PlaneProof.S0661
public import OAI.Computability.BorderVNP.PlaneProof.S0605
public import OAI.Computability.BorderVNP.PlaneProof.S0597
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0587
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0642
public import OAI.Computability.BorderVNP.PlaneProof.S0652B
public import OAI.Computability.BorderVNP.PlaneProof.S0668B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMeasuredFundedIssue

/-! # Issued private rows on the calendar's measured funded packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

/-- Recover the value used by an installed projection, including a lifted closed proof. -/
private partial def receiverOf (structureName : Name) (index : Nat) (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  if let .proj n i value := e then
    if n == structureName && i == index then return value
  let .const n levels := e.getAppFn | throwError "expected the installed {structureName} projection"
  let info ← withoutExporting (getConstInfo n)
  let some value := info.value? (allowOpaque := true) | throwError "cannot read the installed projection {n}"
  receiverOf structureName index ((value.instantiateLevelParams info.levelParams levels).beta e.getAppArgs)

/-- Use the acquisition and the continuation carried by the calendar's installed owner table. -/
private def measuredIssuedColumn : MetaM Expr := do
  let ownedName := ``SignedCalendarAt.measuredOwnedColumn
  let .defnInfo owned ← getConstInfo ownedName
    | throwError "expected the measured calendar owner column"
  lambdaTelescope owned.value fun xs body => do
    let owner ← receiverOf ``Subtype 1 body.getAppArgs.back!
    unless owner.getAppFn.isConstOf ``SignedCalendarAt.frozenBaseOwnerOfFundedCandidates do
      throwError "expected the owner returned by the funded calendar"
    let ownerArgs := owner.getAppArgs
    let calls := ownerArgs.back!
    let .proj ``Prod 1 packet := calls.getAppArgs.back!
      | throwError "expected the native calls on the installed sparse source"
    let fields := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedReadbackOfCandidates)
      (ownerArgs.extract 0 (ownerArgs.size-2))
    let measured := mkAppN (← mkConstWithLevelParams ownedName) xs
    let outstanding ← whnf (← inferType measured)
    let issued ← whnf outstanding.bindingDomain!
    withLocalDecl `f issued.binderInfo issued.bindingDomain! fun f => do
      let retained := mkAppN fields #[mkProj ``Prod 0 packet,calls,f]
      let rows ← mkLambdaFVars #[f] (mkProj ``Prod 0 retained)
      mkLambdaFVars xs (mkApp measured rows)

local elab "measuredIssuedColumnType%" : term => do inferType (← measuredIssuedColumn)

/-- The guarded return required after the measured calendar has acquired and issued each private row. -/
noncomputable abbrev SignedCalendarAt.MeasuredFundedIssuedResult : Type _ := measuredIssuedColumnType%

/-- Continue the calendar column with the private rows issued on the same packet and continuation
whose owner table was installed. The remaining input is the original guarded execution. -/
noncomputable def SignedCalendarAt.measuredFundedIssuedColumn :
    SignedCalendarAt.MeasuredFundedIssuedResult := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← measuredIssuedColumn)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRegisteredSourceRunner

/-! # Universal signed-prefix completion from the retained calendar registrations -/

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
set_option maxRecDepth 14000
set_option maxHeartbeats 13000000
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

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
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
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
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
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "sourceWords" => (geoSeed).eval x₁
local notation3 (prettyPrint := false) "seedNumbers" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local notation3 (prettyPrint := false) "allowed(" vs "," hist ")" =>
  (plan₁).signedBroadcastAllowed prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ vs
    sourceWords (leaf(vs)).property free₁ grid.count (bounds₁).2.1 hist cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁

/-- On this actual decoder the reported states are the ones reached by the
selected positive-team inverse. The returned rule consumes one local
registration for every original report, subtotal and team. -/
noncomputable def SignedCalendarAt.frozenSourceRegistrationRunner
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (entries : history(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (cc : Fin ((R₁+1)*qdim*w₁) → Bool),
      CheckedRouteInputs (cal.frozenRoutedAt grid qpos position chart reader chargeFit values j i hist cc
        ((selectedTask).lookupFrame 0) (entries hist))) :=
  let decoder := cal.frozenIssuedHistoryDecoder grid qpos position chart reader chargeFit values (fullPin j)
  let admitted : (plan₁).AdmitsSignedPackets cube scales.α ξ₁ grid.count (bounds₁).1 := by
    intro dim pinCount inner Edge finite G
    exact cal.frozenRouteAdmission grid G
  let honest := fun (hist : history(values)) =>
    (plan₁).signedBroadcastAllowed_honest prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values
      sourceWords (leaf(values)).property seedNumbers free₁ grid.count (Sum.inl : paid.Entry → identifiers) numberIDs
      (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1
      (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ admitted
  let infos := cal.frozenDecoderHeaderWidth grid qpos position chart reader chargeFit
  fun next i hist v =>
    (plan₁).signedRegisteredOriginalPrefixRunsAtFrames (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁)
      (r:=r₁) (pins:=pins₁) (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁)
      (width:=w₁+1) (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
      (clockWidth:=w₁) (tallyWidth:=w₁)
      prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values sourceWords (leaf(values)).property
      seedNumbers free₁ grid.count (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 cube scales.α ξ₁
      (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
      (initial₁).frame origin₁ (fun u => ((selectedSites).publicWords u 0).val) (selectedSites).publicWords
      (selectedSites).registers addresses (fullPin j) layout₁ hold₁
      (grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) (fun _ => rfl) (fun u => ((selectedSites).publicWords u 0).val)
      infos (fun u => ((boots₁).1 u).1.physical) (codec(values)) ((boots₁).2.choose (fullPin j))
      (fun _ h _ => allowed(values,h)) (fun _ _ _ => (selectedTask).lookupFrame 0) (fun _ h _ => entries h)
      (fun raw h cc => (valid raw h cc).sites) (fun raw h cc => (valid raw h cc).survives)
      (fun _ h _ => honest h) decoder (selectedSites).limit.val (selectedSites).burst.val le_rfl next
      (fun e => Fintype.equivFin identifiers (Sum.inr e)) (cal.frozenOriginalHeader grid qpos position chart reader chargeFit values hist v) (fun _ => initial₁) (cal.frozenSites_frames grid qpos position chart reader chargeFit)
      i hist v

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSourceRunsAtCandidates

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option Elab.async false
set_option cleanup.letToHave false

/-- Give each original argument the type of its position in the prepared
runner before supplying the next argument. The kernel verifies all four
assignments on the selected call. -/
private def supplyNativeInputs (operation : Expr) (original chosen : Array Expr) :
    List (Name × Expr) → MetaM Expr
  | [] => pure (mkAppN operation chosen)
  | (name, value) :: rest => do
    let earlier := original.extract 0 chosen.size
    let type := (← inferType original[chosen.size]!).replaceFVars earlier chosen
    withLetDecl name type value fun selected => do
      let body ← supplyNativeInputs operation original (chosen.push selected) rest
      mkLetFVars #[selected] body (generalizeNondepLet := false)

/-- Apply the actual prepared runner on the continuation, owner and original
issued cells of its selected native call. The four inputs are read from the
runner itself, so its result retains the original history, candidate and source. -/
private def runOnMeasuredCall : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar routes"
  forallTelescope shape.value fun parameters routes => do
    let some roster ← whnfUntil routes ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the selected source roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `entries)
      | throwError "expected the selected calendar entries"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let ownerInfo ← getConstInfo ``SignedCalendarAt.frozenBaseOwnerOfCandidates
    let owner := mkAppN (mkConst ownerInfo.name (ownerInfo.levelParams.map (fun _ => .zero))) parameters
    let held := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedReadbackOfCandidates) parameters
    let saved := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSparseSaved) (parameters.extract 0 i)
    let run := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext) parameters
    let parts := mkConst ``BootedPinStart.PreparedHistoryDecoder.partsOfOwnerAndHeld [.zero]
    let originalParts := mkAppN parts (roster.getAppArgs ++ #[routed, saved, owner, held])
    forallBoundedTelescope (← inferType originalParts) (some 2) fun inputs _ => do
      if inputs.size != 2 then throwError "expected an original acquisition and its native calls"
      let calls := inputs[1]!
      let some native ← whnfUntil (← inferType calls) ``BootedPinStart.NativeCalls
        | throwError "expected the calls from this sparse acquisition"
      let selected := mkAppN (← mkConstWithLevelParams ``BootedPinStart.nativeNext)
        (native.getAppArgs.push calls)
      let values := mkAppN originalParts inputs
      withLetDecl `acquiredFields (← inferType values) values fun fields => do
        let base := mkProj ``Sigma 0 fields
        let tail := mkProj ``Sigma 1 fields
        let owners := mkProj ``PLift 0 (mkProj ``Prod 0 tail)
        let issued := mkProj ``Prod 1 tail
        let result ← forallBoundedTelescope (← inferType run) (some 4) fun formals _ => do
          if formals.size != 4 then throwError "expected the original continuation, base, owners and issued cells"
          supplyNativeInputs run formals #[] [(`nativeNext,selected),(`base,base),
            (`ownerTable,owners),(`issued,issued)]
        let shared ← mkLetFVars #[fields] result (generalizeNondepLet := false)
        mkLambdaFVars (parameters ++ inputs) shared

/-- Package the run at the actual acquired calls with its result type. -/
local elab "nativeSelectionPair%" : term => do
  let nativeRun ← runOnMeasuredCall
  let type ← inferType nativeRun
  let universeOfTypes := mkSort (.ofNat 2)
  let id := mkLambda `A BinderInfo.default universeOfTypes (.bvar 0)
  return mkAppN (mkConst ``Sigma.mk [.ofNat 2, .ofNat 1]) #[universeOfTypes, id, type, nativeRun]

private noncomputable def selectedSourceOperation : (A : Type 1) × A := nativeSelectionPair%

/-- Every acquired calendar input gives the actual prepared runs on all returning original sources. -/
noncomputable def SignedCalendarAt.frozenOriginalRunsOfCandidates : selectedSourceOperation.1 :=
  selectedSourceOperation.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedSources

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
set_option Elab.async false

/-- Apply the actual prepared runner on the continuation, owner and original
issued cells of its selected native call. The four inputs are read from the
runner itself, so its result retains the original history, candidate and source. -/
private def protectedMeasuredCall : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar routes"
  forallTelescope shape.value fun parameters routes => do
    let some roster ← whnfUntil routes ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the selected source roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `entries)
      | throwError "expected the selected calendar entries"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let ownerInfo ← getConstInfo ``SignedCalendarAt.frozenBaseOwnerOfCandidates
    let owner := mkAppN (mkConst ownerInfo.name (ownerInfo.levelParams.map (fun _ => .zero))) parameters
    let held := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedReadbackOfCandidates) parameters
    let saved := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSparseSaved) (parameters.extract 0 i)
    let run := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenOriginalRunsAtPreparedNext) parameters
    forallBoundedTelescope (← inferType run) (some 4) fun selection _ => do
      if selection.size != 4 then throwError "expected the continuation, base, owner and issued cells"
      let before := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPreparationOnNativeNext)
        (parameters.push selection[0]!)
      let prep := mkProj ``Subtype 0 before
      let checked := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.chosenOriginalSourceComplete)
        (parameters.extract 0 i ++ #[selection[0]!, prep] ++ selection.extract 1 4)
      let family ← mkLambdaFVars selection (← inferType checked)
      let handler ← mkLambdaFVars selection checked
      let applySelection := mkConst ``BootedPinStart.PreparedHistoryDecoder.applyNativeSelection [.zero, .zero]
      let input := roster.getAppArgs ++ #[routed, saved, owner, held, family, handler]
      mkLambdaFVars parameters (mkAppN applySelection input)

local elab "measuredGuardProof%" : term => do
  let proof ← protectedMeasuredCall
  let prop ← inferType proof
  let ps := mkSort .zero
  let family := mkLambda `P .default ps (.bvar 0)
  return mkAppN (mkConst ``PSigma.mk [.ofNat 1, .zero]) #[ps, family, prop, proof]

private noncomputable def originalMeasuredCompletion : (P : Prop) ×' P := measuredGuardProof%

/-- The measured native call substantiates each guarded original source on its true prefix. -/
theorem SignedCalendarAt.frozenSubstantiatedAtSources : originalMeasuredCompletion.1 :=
  originalMeasuredCompletion.2

end Diagonal

end BorderVNP
end Computability
end OAI

end
