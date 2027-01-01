module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0687
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0641
public import OAI.Computability.BorderVNP.PlaneProof.S0684
public import OAI.Computability.BorderVNP.PlaneProof.S0634B
public import OAI.Computability.BorderVNP.PlaneProof.S0655
public import OAI.Computability.BorderVNP.PlaneProof.S0622
public import OAI.Computability.BorderVNP.PlaneProof.S0622B
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0602
public import OAI.Computability.BorderVNP.PlaneProof.S0588B
public import OAI.Computability.BorderVNP.PlaneProof.S0645B
public import OAI.Computability.BorderVNP.PlaneProof.S0584
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarReturnedWriterAtExterior

/-! # The retained writer on the restored exterior and its observed header -/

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
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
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
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds oper.grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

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

open VPVNP.BurstRAM RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "wired₁" => CellEntries.SewnTape.wiring prog₁ (geo₁).fits free₁ pins₁
local notation3 (prettyPrint := false) "digits(" bits ")" => ((wired₁).jointGuess (fun u => (addresses u).ibase)
  (fun u => (addresses u).hbase) (fun u => (addresses u).starbase)).symm bits

set_option cleanup.letToHave false in
set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
private noncomputable def exteriorWriterEvidence
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) : PSigma (fun claim : Prop => claim) :=
  let p : PositiveFields cap₁ (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
      (R₁+1) (selectedTask).dim (b.physical.tally (l+1)) := ⟨(codec(values)) hist,raw.val,claim⟩
  let shape := frameSelectionLike% (cal.frozenLookupAt oper qpos position chart reader chargeFit values h i hist claim raw allowed)
  let writers := cal.publishedWriterForReturnedSites oper qpos position chart reader chargeFit values h i hist claim raw allowed
  let live := fullPin h
  let B := (cal.frozenSites_boots oper.grid qpos position chart reader chargeFit hold₁).2.choose live
  let post := cal.frozenPlannerPostAt oper.grid qpos position chart reader chargeFit oper.post live
  ⟨_,fun wire same frameAt (selected : shape wire same frameAt) =>
    letI := retainedInventory% 0 selected
    letI := retainedInventory% 1 selected
    fun (origin : HeaderExterior wire p.bits) (u : Fin (R₁+1)) =>
      let fromSite := (atOriginalFrame% writers selected) origin u
      let old : HeaderExterior layout₁ p.bits := (HeaderExterior.changeLayout layout₁ wire same p.bits).symm origin
      let localX := Subtype.mk old.val (cal.frozenSites_header_boot oper.grid qpos position chart reader chargeFit hold₁ live p old).choose
      fun (target : type_of% localX) (sameExterior : old.val = target.val)
        (active : PinStart.JointPrefix (planner₁).id (fun v => (B target v).start))
        (digitsAt : ∀ v, (active v).1 = digits(i) v)
        (fields : type_of% p) (seen : fields.bits = JointHeader.observed layout₁ target.val hold₁) =>
          show Nonempty (FragmentRows.WriterPostRequest.PublishedWriter frameAt origin
            (post target active u fields seen).1) from by
            have targetAt : localX = target := Subtype.ext sameExterior
            subst target
            have fieldsAt : fields = p := PositiveFields.bits_injective (seen.trans (old.property hold₁))
            subst fields
            exact fromSite active digitsAt⟩


/-- A returned site supplies the physical writer for the actual exterior, signed prefix
and positive fields observed by the restored request. -/
theorem SignedCalendarAt.publishedWriterAtRestoredExterior
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool)
    (raw : CheckedBroadcast (planner₁).cube) (allowed : (elig(values,hist)) raw.val) :
    (exteriorWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).1 :=
  (exteriorWriterEvidence cal oper qpos position chart reader chargeFit values h i hist claim raw allowed).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlannerPostOperands

/-! # Physical post requests on the original issued calendar fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

set_option maxRecDepth 9000
set_option maxHeartbeats 1600000

private def rosterField (application : Expr) (field : Name) : MetaM Expr := do
  let some family := application.getAppFn.constName? | throwError "expected the route's named type"
  let mut type := (← getConstInfo family).type
  for value in application.getAppArgs do
    if type.bindingName! == field then return value
    type := type.bindingBody!.instantiate1 value
  throwError "missing route field {field}"

/-- Apply the planner layout reindexing to its own roster in the installed calendar.
Its five source arguments include the real positive exterior, joint prefix, team
number, native fields and their actual header reading. -/
private def plannerOnOriginalRoute : MetaM Expr := do
  let .defnInfo issuing ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar's issuing routes"
  forallTelescope issuing.value fun parameters result => do
    let some roster ← whnfUntil result ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the original native roster"
    let some i ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the source tables"
    let static := parameters.extract 0 i
    let original := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let writer := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenPlannerPostAt) static
    let rateType ← whnf (← inferType writer)
    unless rateType.isForall && rateType.bindingName! == `rate do
      throwError "expected the physical post rate after the fixed site arguments"
    withLocalDeclD `rate rateType.bindingDomain! fun rate => do
      let pin ← rosterField roster `pin
      let supplied := mkApp2 writer rate pin
      let dataFamily ← mkConstWithLevelParams ``SignedCalendarAt.PlannerSourceData
      let payload := mkAppN dataFamily (static ++ #[rate,pin])
      let transport ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.collectOnRouteHeaders
      let term := mkAppN transport (roster.getAppArgs ++ #[original,payload,supplied])
      let args := parameters.pop ++ #[rate,parameters.back!]
      mkLambdaFVars args term

local elab "plannerPostFamily%" : term => do inferType (← plannerOnOriginalRoute)

/-- The native post requests at the selected exterior, all-team prefix and team
of every issued calendar field. -/
noncomputable abbrev SignedCalendarAt.PlannerPostRequests : Type _ := plannerPostFamily%

/-- On the original field and team, the planner request records the true public
header bits, the transfer of its charge to the deployed request, and its budget. -/
noncomputable def SignedCalendarAt.issuedPlannerPostOperands : SignedCalendarAt.PlannerPostRequests := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← plannerOnOriginalRoute)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalSelectionArgument

/-! # The actual argument and private-call charge on an original selected frame -/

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

attribute [local irreducible] stretch Nat.clog logWidth prefixCapacity Fintype.equivFin
  UniversalMachine.programPrefix FieldProcessor.freeWidth
set_option cleanup.letToHave false
set_option maxRecDepth 22000
set_option maxHeartbeats 17000000

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter CellMacro.Generator RoutingISA.CompactMachine
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
open ResidueIndex ResidueBox

attribute [local instance] portFintype

private theorem headerAboveCables {a b : SignedTaskArena.Layout} {origin : ℕ}
    (same : a=b) (above : origin+3*b.cube.cables ≤ b.cube.header.header) :
    origin+3*a.cube.cables ≤ a.cube.header.header := by
  cases same
  exact above

open Lean Meta Elab Term

/-- Read the parameters of a native receipt from its proved statement. -/
private def originalInputSpine (value : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  let some app ← whnfUntil value head | throwError "expected {head} on the original packet"
  let mut signature := (← getConstInfo head).type
  let mut result : NameMap Expr := {}
  for arg in app.getAppArgs do
    result := result.insert signature.bindingName! arg
    signature := signature.bindingBody!
  return result

private def issuedInputs (proof : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  originalInputSpine (← inferType proof) head

private def assignInputs (result source : NameMap Expr) (fields : Array (Name × Name)) :
    TermElabM (NameMap Expr) := do
  let mut result := result
  for (target, name) in fields do
    let some indexedValue :=  source.find? name | throwError "missing original operand {name} for {target}"
    result := result.insert target indexedValue
  return result

private def originalInstanceNames (head : Name) : TermElabM (Array Name) := do
  let mut signature := (← getConstInfo head).type
  let mut names := #[]
  while signature.isForall do
    if signature.bindingInfo!.isInstImplicit then names := names.push signature.bindingName!
    signature := signature.bindingBody!
  return names

private def originalEnumeration (source : NameMap Expr) (head : Name) : TermElabM Expr := do
  let #[name] ← originalInstanceNames head | throwError "expected one native enumeration in {head}"
  let some enumeration := source.find? name | throwError "missing native enumeration in {head}"
  return enumeration

/-- Compare the library on the registered publication with the same installed
library at the current field's actual boot. -/
local elab "returnedLibrary% " source:term:max raw:term:max current:term:max : term => do
  let site ← elabTerm source none
  let published ← elabTerm raw none
  let node ← elabTerm current none
  let restored ← restoredPinEvidence site published
  let some boot ← whnfUntil (← inferType node) ``BootedPinStart
    | throwError "expected the original field's native boot"
  let installed := mkAppN (← mkConstWithLevelParams ``BootedPinStart.installed_routines_at) (boot.getAppArgs.push node)
  mkEqTrans (← mkEqSymm restored.macros) installed

private def requiredType (name : Name) : Bool :=
  #[`ids, `wordFit, `positive, `liveWidth, `pubAt, `decoded, `team].contains name

private def dynamicInput (name : Name) : Bool :=
  #[`packetBits, `box, `body, `ready, `reported, `fragmentFit, `fragmentCells, `emission, `bank].contains name

-- Construct the nine trailing report binders from the lower theorem's own
-- types. Its physical arguments have already been fixed by the original
-- network, publication, site and returned owner.
private partial def nativeArgumentFunction (app signature : Expr) (prefixArgs bound : Array Expr)
    (known : NameMap Expr) (written : NameMap Syntax) : TermElabM Expr := do
  unless signature.isForall do return ← mkLambdaFVars bound app
  let name := signature.bindingName!
  let domain := signature.bindingDomain!.instantiateRev prefixArgs
  let info := signature.bindingInfo!
  if dynamicInput name then
    withLocalDecl name info domain fun x =>
      nativeArgumentFunction (mkApp app x) signature.bindingBody! (prefixArgs.push x) (bound.push x) known written
  else
    let x ← match known.find? name, written.find? name with
      | some v, none => pure v
      | none, some stx =>
        if name == `header then
          routingHeaderOnOperands (← elabTerm stx none) domain
        else
          elabTerm stx (if requiredType name then some domain else none)
      | none, none =>
        if info.isInstImplicit then synthInstance domain else throwError "no original operand for {name}"
      | _, _ => throwError "duplicate original operand {name}"
    nativeArgumentFunction (mkApp app x) signature.bindingBody! (prefixArgs.push x) bound known written

/-- A named input of the recorded native argument-window theorem. -/
declare_syntax_cat frozenWindowInput

/-- Bind a native operand name to the term read from the original calendar. -/
syntax "(" ident ":=" term ")" : frozenWindowInput

/-- Apply the native argument-window proof using the original four dependent
receipts, in particular the retained header, layout, bank and cardinalities. -/
local elab "nativeArgumentWindow% " reached:term:max chosen:term:max represents:term:max pub:term:max
    controlEq:term:max "[" args:frozenWindowInput* "]" : term => do
  let own ← elabTerm reached none
  let site ← elabTerm chosen none
  let native ← elabTerm represents none
  let published ← elabTerm pub none
  let controlProof ← elabTerm controlEq none
  let ownerFields ← issuedInputs own ``PreparationFrame.ReturnedOwnershipAt
  let siteFields ← issuedInputs site ``SignedPrep.CandidateSite
  let netFields ← issuedInputs native ``Packing.CellAddressPhysical.Represents
  let pubFields ← issuedInputs published ``PublishedPin
  let some privatePairs := siteFields.find? `pp | throwError "missing the returned site's original placements"
  let privateFields ← originalInputSpine privatePairs ``Packing.RoutingOutputs.NativeDemands.privatePair
  let some ctrl ← whnfUntil (← inferType controlProof) ``Eq | throwError "expected the returned site's control address"
  let mut known : NameMap Expr := {}
  known ← assignInputs known ownerFields #[(`R,`R),(`r,`r),(`t,`t),(`pins₀,`d),(`link,`link),(`inner,`inner),
    (`e₀,`n),(`w,`w),(`Edge,`Edge),(`G,`G),(`pin,`pin),(`ext,`exterior),(`L,`L),(`decl,`decl),
    (`template,`template₀),(`count,`count),(`common,`header),(`publicAt,`pub),(`macroAt,`mac),
    (`regAt,`reg),(`memAt,`mem),(`frame,`F),(`seen,`origin),(`routeOwner,`owners),(`q,`v)]
  known ← assignInputs known netFields #[(`D,`D),(`s,`s),(`n,`n),(`d,`d),(`k,`k),(`b,`w),(`P,`P),(`σ,`σ),
    (`bits,`bits),(`N,`N),(`cell,`cell),(`aux,`aux),(`siteID,`siteID),(`edgeID,`edgeID),
    (`portID,`portID),(`F,`F),(`x,`x)]
  known ← assignInputs known siteFields #[(`X,`X),(`word,`word),(`owner,`owner),(`group,`group),(`guess,`guess),
    (`I,`I),(`A,`A),(`host,`host),(`keys,`key),(`sizes,`sizes),(`dest,`recv),(`amount,`amount)]
  -- The publication reads the original-site embedding as a function. Recover
  -- the embedding itself from the original private placement.
  known ← assignInputs known privateFields #[(`original,`old)]
  known ← assignInputs known pubFields #[(`task,`task),(`dir,`dir),(`packetDim,`d),(`bankDim,`g),
    (`live,`live),(`a,`a),(`slotTeam,`u),(`slot,`slot),(`packet,`packet),
    (`origin,`origin),(`gap,`gap),(`bf,`f),(`hdr,`hdr),(`fields,`fields),(`bitsAt,`v),
    (`postPin,`postPin),(`pinMem,`pinMem),(`sourcePub,`pub),(`sourceMac,`mac)]
  known := known.insert `net native |>.insert `site site |>.insert `publication published |>.insert `returned own
    |>.insert `control ctrl.getAppArgs.back! |>.insert `controlAt controlProof
  let mut values : NameMap Syntax := {}
  for arg in args do
    match arg with
    | `(frozenWindowInput| ($n:ident := $e:term)) => values := values.insert n.getId e
    | _ => throwUnsupportedSyntax
  let some imageProof := values.find? `image | throwError "expected the original packet image"
  let imageValue ← elabTerm imageProof none
  let imageFields ← issuedInputs imageValue ``Packing.RoutingOutputs.Image
  values := values.erase `image
  known := known.insert `image imageValue
  let #[portInst, dataInst, siteInst] ← originalInstanceNames ``PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
    | throwError "expected the port, alphabet and site enumerations of the native window"
  known := known.insert portInst (← originalEnumeration pubFields ``PublishedPin)
    |>.insert dataInst (← originalEnumeration imageFields ``Packing.RoutingOutputs.Image)
    |>.insert siteInst (← originalEnumeration siteFields ``SignedPrep.CandidateSite)
  let lower ← mkConstWithLevelParams ``PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
  nativeArgumentFunction lower (← inferType lower) #[] #[] known values

open Lean Meta Elab Term

/-- Recover the calibrated argument list from the type of the real route
checker, retaining its actual parameters and their instances. -/
private def selectionArguments (checks : Expr) : TermElabM (Array Expr) := do
  forallBoundedTelescope (← inferType checks) (some 3) fun _ result => do
    let some enrolled ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
      | throwError "expected a checker on the original native pin, history and report"
    let args := enrolled.getAppArgs
    return (args.extract 0 (args.size-3)).push checks

local elab "selectionService% " op:ident checks:term:max : term => do
  let params ← selectionArguments (← elabTerm checks none)
  return mkAppN (← mkConstWithLevelParams (← resolveGlobalConstNoOverload op)) params

local elab "selectionPhysical% " exec:term:max checks:term:max : term => do
  let params ← selectionArguments (← elabTerm checks none)
  let mut decl := (← getConstInfo ``SignedCalendarAt.FrozenRouteChecks).type
  for idx in [:params.size] do
    if decl.bindingName! == `grid then
      let calibrated := params.set! idx (← elabTerm exec none)
      return mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection) calibrated
    decl := decl.bindingBody!
  throwError "expected the grid parameter of the operative calendar"

open Lean Meta Elab Term in
local elab "argumentDomain% " service:term:max : term => do
  let applied ← elabTerm service none
  let .forallE _ domain _ _ ← whnf (← inferType applied)
    | throwError "expected a function on original fields or selected frames"
  return domain

/-- Use the candidate site whose actual registers occur in the returned pin
publication. This is the same site's memory read by its routing header. -/
local elab "originalPublishedSite% " receipt:term:max : term => do
  let parameters ← issuedInputs (← elabTerm receipt none) ``PublishedPin
  let some before := parameters.find? `preRegs | throwError "missing native pin registers"
  let site := match before with
    | .proj _ _ candidate => candidate
    | e => e.getAppArgs.back!
  let _ ← issuedInputs site ``SignedPrep.CandidateSite
  return site

/-- The stage certificate and site share the selected lookup, source exterior
and team stored in the pin publication. -/
local elab "originalPublishedStages% " site:term:max : term => do
  let some returned ← whnfUntil (← elabTerm site none) ``PreparationFrame.SelectedLookupSites.returnedSite
    | throwError "expected the native pin's returned candidate site"
  let stages := Lean.mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages returned.getAppFn.constLevels!
  return mkAppN stages returned.getAppArgs

/-- The start at each team is already an index of the issued tuple's actual
return. Recover it before comparing the physical header and command words. -/
local elab "originalTeamStarts% " active:term:max : term => do
  let returned ← elabTerm active none
  forallBoundedTelescope (← inferType returned) (some 1) fun teams result => do
    let fields ← originalInputSpine result ``PinStart.Prefix
    let some start := fields.find? `T | throwError "missing original native starting state"
    mkLambdaFVars teams start

local elab "originalNetworkLayout% " same:term:max : term => do
  let some equality ← whnfUntil (← inferType (← elabTerm same none)) ``Eq
    | throwError "expected the planner network equality"
  return equality.getAppArgs[1]!

/-- Abstract the original field, frame and report evidence over the actual
parameters of the enrolled physical service. Both declarations below use this
same native application. -/
private def originalWindowFamily (body : Syntax) : TermElabM Expr := do
  let physical ← mkConstWithLevelParams ``SignedCalendarAt.registeredPhysicalOnOriginalSelection
  let signature ← inferType physical
  withLCtx {} {} <| forallBoundedTelescope signature (some signature.getForallArity) fun xs _ => do
    unless (← xs.back!.fvarId!.getDecl).userName == `valid do
      throwError "expected the original field checker after {xs.size} operands, found {(← xs.back!.fvarId!.getDecl).userName}"
    let proof ← elabTerm body none
    synthesizeSyntheticMVarsNoPostponing
    mkLambdaFVars xs (← instantiateMVars proof)

local elab "originalWindowType% " body:term : term => do
  inferType (← originalWindowFamily body)

open Lean.Elab.Tactic in
local elab "original_window_proof " body:term : tactic => do
  withMainContext do
    (← getMainGoal).assign (← originalWindowFamily body)
    replaceMainGoal []

local macro "declare_original_window " body:term : command => do
  let statement := mkIdent `SignedCalendarAt.OriginalArgumentSelection
  let result := mkIdent `SignedCalendarAt.argumentOnOriginalSelection
  `(section
    /-- The native argument and private-call window on each enrolled original
    field, returned frame, team and sparse report. -/
    def $statement : Prop := originalWindowType% ($body)
    /-- The original returned reports and their measured calls fit the chosen
    signed calendar's argument allowance. -/
    theorem $result : $statement := by original_window_proof ($body)
    end)

declare_original_window
  let originalTuple := selectionService% SignedCalendarAt.issuedBareTupleAtOfCandidates valid
  let deployed := cal.frozenSites_boots oper.grid qpos position chart reader chargeFit
    (cal.frozenRouteBlock chart reader chargeFit)
  let nodes := deployed.2.choose
    ((boxPinCodec (pairedTableParameters (l+1) (stretch b.σ (l+1))) reader.rankFits reader.boxFits).encode h)
  let ownerAt := selectionService% SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates valid
  let fieldsAt := selectionPhysical% oper valid
  let numeric := cal.frozenPlannerArgumentRate oper.grid qpos position chart reader chargeFit oper.arguments oper.post
  let room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  let scalar := cal.frozenArgumentScalars oper.grid qpos position chart reader chargeFit oper.routing
  let sort := cal.frozenPacketSortShape oper.grid position
  let geomToPlanner := cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit
  let taskEq := geomToPlanner.symm.trans (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit)
  fun (f : argumentDomain% fieldsAt) =>
    let nativeAt := fieldsAt f
    let own := ownerAt f
    let hist := f.2.1
    fun (selected : argumentDomain% nativeAt) (u : Fin (b.physical.teamsPred (l+1)+1)) =>
      let banked := (nativeAt selected u).1
      let site := originalPublishedSite% (banked.2.2)
      let evidence := originalPublishedStages% site
      let retained := evidence.1.choose_spec.1
      letI := site.issuedEnumeration
      let published := restoredPublicationOnReturn% (banked.2.2) site
      let z := originalTuple f
      let U := originalTeamStarts% (z.2)
      let native := (cal.frozenWriterTopology oper.grid qpos position chart reader chargeFit values hist).down
      let cross := cal.originalArgumentPairBound oper qpos position chart reader chargeFit values hist
      let ownerCoordinates := cal.frozenSites_meanOwner oper.grid qpos position chart reader chargeFit values hist
      let keyWidth := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
      nativeArgumentWindow% own site (native.1) published (issuedField% controlBase retained) [
        (physical:=originalNetworkLayout% geomToPlanner) (same:=geomToPlanner) (u:=u)
        (ids:=fun _ => rfl) (wireFit:=native.2) (hk:=keyWidth) (wordFit:=le_rfl) (positive:=Fintype.card_pos)
        (liveWidth:=fun _ => rfl) (bounds:=scalar.1) (U:=U) (active:=z.2) (alphabet:=scalar.2.1)
        (pubAt:=rfl) (macAt:=returnedLibrary% site (banked.2.2) (nodes z.1 u)) (header:=banked.1) (image:=issuedArgumentImage% (banked.2.1))
        (scratch:=room.1) (originFit:=room.2.1) (teams:=room.2.2.1) (processors:=room.2.2.2.1)
        (fieldCount:=room.2.2.2.2.1) (literal:=room.2.2.2.2.2.1)
        (cells:=(congrArg (fun a : SignedTaskArena.Layout => a.cube.cells≤2^(b.physical.word (l+1))) taskEq).mpr room.2.2.2.2.2.2.1)
        (stride:=(congrArg (fun a : SignedTaskArena.Layout => a.cube.cellStride≤2^(b.physical.word (l+1))) taskEq).mpr room.2.2.2.2.2.2.2.1)
        (below:=headerAboveCables taskEq room.2.2.2.2.2.2.2.2.1)
        (source:=evidence.2.2.2.2) (decoded:=rfl) (templateFit:=room.2.2.2.2.2.2.2.2.2)
        (team:=rfl) (cap:=cross) (ownerCoordinates:=heq_of_eq ownerCoordinates)
        (p:=sort.1) («d₁»:=sort.2.1) (J:=(cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube.teams) (parameters:=(cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).p.parameters)
        (expBits:=Nat.clog 2 ((stretch b.ρ (l+1))*(2*l+1)+1)) (budget:=(scales.chosenSignedWindows cube E (l+1) (stretch b.ρ (l+1))).argumentsCalls)
        (Kpos:=scalar.2.2.1) (wpos:=scalar.2.2.2.1) (desc:=scalar.2.2.2.2) (rate:=numeric)]

end Diagonal

end BorderVNP
end Computability
end OAI

end
