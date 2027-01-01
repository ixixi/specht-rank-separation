module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0595
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0515B
public import OAI.Computability.BorderVNP.PlaneProof.S0599B
public import OAI.Computability.BorderVNP.PlaneProof.S0600B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOwnerAdmission

/-! # Admission of the candidate read by the original native owner scan -/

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
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
private noncomputable def ownerAdmissionEvidence
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : history(values)) :=
  PLift.up <|
    (plan₁).signedBroadcastAllowed_honest (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
      (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
      (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
      prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values ((geoSeed).eval x₁) (leaf(values)).property
      (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
      (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1 (geo₁).literalSize
      (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁ (by
        intro dim pinCount inner Edge finite G
        exact cal.frozenRouteAdmission grid G)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 10000000 in
/-- Every routed assignment of this actual signed frozen profile passes the same
declaration check that selects its physical writer and lookup frame. -/
theorem SignedCalendarAt.frozenRouteAllowedForOwner
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : history(values)) :
    type_of% ((ownerAdmissionEvidence cal grid qpos position chart reader chargeFit values hist).down) :=
  (ownerAdmissionEvidence cal grid qpos position chart reader chargeFit values hist).down

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRestoredPinStates

/-! # The native state shared by a published pin and its returning site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA RoutingISA.Evaluator SignedPrep
open TeamContraction.ProcessorSlots

/-- Equalities from the physical publication to the state on which its registered site starts. -/
structure RestoredPinEvidence where
  /-- The installed instruction libraries coincide. -/
  macros : Expr
  /-- The register bank is the register projection of the same pin return. -/
  registers : Expr
  /-- The memory is the memory projection of the same pin return. -/
  memory : Expr

private def pinParameters (proof : Expr) (record : Name) : MetaM (NameMap Expr) := do
  let some instanceType ← whnfUntil (← inferType proof) record |
    throwError "expected an original {record}"
  let mut signature := (← getConstInfo record).type
  let mut fields := {}
  for value in instanceType.getAppArgs do
    fields := fields.insert signature.bindingName! value
    signature := signature.bindingBody!
  return fields

private def parameter (fields : NameMap Expr) (name : Name) : MetaM Expr := do
  let some value := fields.find? name | throwError "missing original pin coordinate {name}"
  return value

private def projectedData (record accessor : Name) (index : Nat) (field : Expr) : MetaM Expr := do
  if field.isAppOf accessor then
    return field.getAppArgs.back!
  if let .proj parent position value := field then
    if parent == record && position == index then return value
  throwError "expected the native projection {accessor}"

/-- Read the pointed equivalence from the register bank of the pin return:
the trace and state are paired, and the state consists of registers and memory. -/
private def pointedPins (registers : Expr) : MetaM (Expr × Expr) := do
  let pair ← projectedData ``Prod ``Prod.fst 0 registers
  let path ← projectedData ``Prod ``Prod.snd 1 pair
  let app ← projectedData ``Subtype ``Subtype.val 0 path
  unless app.isAppOfArity ``DFunLike.coe 6 do
    throwError "expected the actual application of the native pin equivalence"
  return (app.getAppArgs[4]!, app.getAppArgs[5]!)

private def stateProjection (pins guess : Expr) (index : Nat) : Expr :=
  let path := mkApp (mkProj ``Equiv 0 pins) guess
  mkProj ``Prod index (mkProj ``Prod 1 (mkProj ``Subtype 0 path))

private def sameProjection (published registered : Expr) : MetaM Expr := do
  unless (← isDefEq published registered) do throwError "different native pin endpoints"
  mkExpectedTypeHint (← mkEqRefl published) (← mkEq published registered)

private def stateEquality (oldPins newPins samePins guess : Expr) (index : Nat)
    (physical registered : Expr) : MetaM Expr := do
  let read ← withLocalDeclD `pins (← inferType oldPins) fun e =>
    mkLambdaFVars #[e] (stateProjection e guess index)
  let original ← sameProjection physical (stateProjection oldPins guess index)
  let actual ← sameProjection (stateProjection newPins guess index) registered
  mkEqTrans original (← mkEqTrans (← mkCongrArg read samePins) actual)

/-- Recover the actual installed-library equality and both state coordinates at a
published native return. The two pin equivalences are compared before applying
them to the common guess, keeping the large dependent return type abstract. -/
def restoredPinEvidence (site published : Expr) : MetaM RestoredPinEvidence := do
  let atSite ← pinParameters site ``CandidateSite
  let atPin ← pinParameters published ``PublishedPin
  let siteRegisters ← parameter atSite `reg
  let pinRegisters ← parameter atPin `postPin
  let (oldPins, guess) ← pointedPins pinRegisters
  let (newPins, given) ← pointedPins siteRegisters
  unless (← isDefEq guess given) do throwError "the registered site has a different pin guess"
  let samePins ← sameProjection oldPins newPins
  let registers ← stateEquality oldPins newPins samePins guess 0 pinRegisters siteRegisters
  let memory ← stateEquality oldPins newPins samePins guess 1
    (← parameter atPin `pinMem) (← parameter atSite `mem)
  unless newPins.isAppOf ``BootedPinStart.pins do throwError "expected the booted site's own pin equivalence"
  let node := newPins.getAppArgs.back!
  let some boot ← whnfUntil (← inferType node) ``BootedPinStart |
    throwError "missing the boot of the returned site"
  let macros := mkAppN (← mkConstWithLevelParams ``BootedPinStart.installed_routines_at) (boot.getAppArgs.push node)
  let some eqn ← whnfUntil (← inferType macros) ``Eq | throwError "expected the installed library equality"
  unless (← isDefEq eqn.getAppArgs[1]! (← parameter atPin `mac)) &&
         (← isDefEq eqn.getAppArgs[2]! (← parameter atSite `mac)) do
    throwError "the native library does not match its registered boot"
  return ⟨macros, registers, memory⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarArgumentRoom

/-! # Word and address bounds of the issued argument directory -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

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
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


/-- The native argument-window constructor's shape and word comparisons all
hold on the original chosen calendar. The bound uses the whole raw area,
so it applies uniformly to every permitted placement and received row. -/
theorem SignedCalendarAt.frozenArgumentPublicationRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    fresh≤dest ∧ dest<2^w₁ ∧ dir.teams≤2^w₁ ∧ dir.processors≤2^w₁ ∧ dir.fields≤2^w₁ ∧
      dir.literal<2^w₁ ∧ ar.cells≤2^w₁ ∧ ar.cellStride≤2^w₁ ∧ dest+3*ar.cables≤ar.header.header ∧
      LocalRow.templateLimit ar.n ar.b ar.h ar.K ar.s<2^w₁ := by
  intro ar dir tab fresh dest
  obtain ⟨_,stop,cellFit,start,_,ctlFit,_,procPos,half,_,_,_⟩ :=
    cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  obtain ⟨guard,table,control,_,_⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  let ctl := controlsBase dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
  have below : dest+3*ar.cables≤ctl := by dsimp only [ctl,controlsBase,bases]; omega
  have destFits : dest<2^w₁ := ((Nat.le_add_right dest _).trans (below.trans (Nat.le_add_right ctl 8))).trans_lt ctlFit
  have raw : 1000000*(ar.stop+3*(dir.teams*(dir.processors*dir.literal)))+2*ar.stop<2^w₁ := by
    simpa only [Nat.mul_assoc] using guard.rawSpace
  have tot : dir.teams*(dir.processors*dir.literal)<2^w₁ := by omega
  have aPos : 0<dir.teams := Nat.succ_pos _
  have bPos : 0<dir.processors := procPos
  have cPos : 0<dir.literal := half.trans_le (Nat.div_le_self dir.literal 2)
  have prod := Nat.le_mul_of_pos_left (dir.processors*dir.literal) aPos
  have teamFits := (Nat.le_mul_of_pos_right dir.teams (Nat.mul_pos bPos cPos)).trans_lt tot
  have procFits := (Nat.le_mul_of_pos_right dir.processors cPos).trans_lt (prod.trans_lt tot)
  have litFits := (Nat.le_mul_of_pos_left dir.literal bPos).trans_lt (prod.trans_lt tot)
  have two : 2 ≤ 2^w₁ := by have m := guard.million; omega
  have cpos : 0<ar.cells := by change 0<Fintype.card (_ → Deck _); exact Fintype.card_pos
  have cellsEnd : ar.cells*ar.cellStride ≤ ar.stop := Nat.le_add_left _ _
  have stride := (Nat.le_mul_of_pos_left _ cpos).trans (cellsEnd.trans stop.le)
  have frameSpace : (initial₁).frame+112≤ar.header.header := table.frameBefore
  exact ⟨start,destFits,teamFits.le,procFits.le,two,litFits,cellFit,stride,
    below.trans ((Nat.le_add_right ctl 37).trans control),(guard.replay _ frameSpace).fixedFit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
