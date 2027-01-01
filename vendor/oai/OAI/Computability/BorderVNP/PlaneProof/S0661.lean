module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0652
public meta import OAI.Computability.BorderVNP.PlaneProof.S0652
public import OAI.Computability.BorderVNP.PlaneProof.S0641
public import OAI.Computability.BorderVNP.PlaneProof.S0652B
public import OAI.Computability.BorderVNP.PlaneProof.S0642B
public import OAI.Computability.BorderVNP.PlaneProof.S0607
public import OAI.Computability.BorderVNP.PlaneProof.S0631
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedOwnerPair

/-! # The native owner table on the funded input of the calibrated reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

private def ownerAtRecordedPackets : MetaM Expr := do
  let .defnInfo recorded ← getConstInfo ``SignedCalendarAt.frozenSuppliedAtRoutes
    | throwError "expected the registered funded packet map"
  lambdaTelescope recorded.value fun parameters provided => do
    let some native ← whnfUntil provided ``BootedPinStart.PreparedHistoryDecoder.suppliedPacketsAtRoute
      | throwError "expected the selected packet map on the native source roster"
    let owner ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.ownerBaseOnFundedPackets
    mkLambdaFVars parameters (mkAppN owner native.getAppArgs)

local elab "fundedOwnerRequest%" : term => do inferType (← ownerAtRecordedPackets)

/-- The native calls use the very sparse sources produced by the selected
reader on this funding, and the resulting owner tables use their continuation. -/
noncomputable abbrev SignedCalendarAt.FundedOwnerRequest : Type _ := fundedOwnerRequest%

/-- The public pre-call address and the owner agreement for the calls that ran
from the jointly funded packet on each genuine checked candidate. -/
noncomputable def SignedCalendarAt.frozenBaseOwnerOfFundedCandidates : SignedCalendarAt.FundedOwnerRequest := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← ownerAtRecordedPackets)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedPlacementData

/-! # Native issuing evidence with the calendar's actual saved placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta

local elab "calendarHeldIssuanceType%" : term => do inferType (← originalIssuanceTerm true)

/-- The native operation with the attained rectangle and its returned sparse-field array retained. -/
noncomputable abbrev SignedCalendarAt.FrozenHeldIssuance : Type _ := calendarHeldIssuanceType%

/-- Every reported field is checked on the same original candidate and the
real acquired source whose physical placement the calendar retained. -/
noncomputable def SignedCalendarAt.frozenIssuedReadbackOfCandidates : SignedCalendarAt.FrozenHeldIssuance := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalIssuanceTerm true)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRunsAtStart

/-! # Original report registrations at the actual restored start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

local notation3 (prettyPrint := false) "T" => supportedTeam sa.id B limit burst room next


local notation3 (prettyPrint := false) "restore" => (decoder.supported limit burst room next routes proposals registered).val

local notation3 (prettyPrint := false) "atReturn(" i "," h "," v "," cc "," src "," u ")" =>
  (frames i h cc).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) cc (allowed i h cc) (template i h cc) (entries i h cc)
    (honest i h cc) v src u

set_option maxHeartbeats 800000 in
/-- The remaining report and roster checks run on exactly the start restored
by the decoder. Supplying this start to the local finish also retains its
complete positive continuation when the report layout is reindexed. -/
theorem PreparedHistoryDecoder.admittedRunsOnStart (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → JointBeforeCells T → Fin (R+1) → Prop)
    (issued : ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      let start := (restore).symm ⟨i,h,v,cc,src⟩
      let team := T start.1 u
      RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
        atReturn(i,h,v,cc,src,u) (result src cc start u)) :
    ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      result src cc ((restore).symm ⟨i,h,v,cc,src⟩) u := by
  intro src cc u
  exact (issued src cc u).atSource (decoder.admitted_ownedSourceState gen G pub reg pin L args fixed positive
    size base fit sa hdr code B owners source allowed template entries frames checked honest limit burst room
    next i h v cc src u)

/-- The original owned run yields the true continuation on every selected
report word and subtotal once its local registrations are supplied. -/
structure OriginalReportRule where
  /-- All physical reports and their issued continuations on this source. -/
  registrations : Prop
  /-- The native positive-prefix runs on the restored source tuples. -/
  runs : Prop
  /-- Decode each registration at its actual positive start. -/
  apply : registrations → runs

/-- Recover the original run for each report family, subtotal and team at its own prepared source. -/
noncomputable def PreparedHistoryDecoder.originalReportRule (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → JointBeforeCells T → Fin (R+1) → Prop) : OriginalReportRule where
  registrations := ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
    let start := (restore).symm ⟨i,h,v,cc,src⟩
    let team := T start.1 u
    RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
      atReturn(i,h,v,cc,src,u) (result src cc start u)
  runs := ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
    result src cc ((restore).symm ⟨i,h,v,cc,src⟩) u
  apply := decoder.admittedRunsOnStart gen G pub reg pin L args fixed positive size base fit sa hdr code B owners
    source allowed template entries frames checked honest limit burst room next i h v result

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPreparedRunAtCapacity

/-! # The signed run request on the actual prepared calendar inverse -/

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


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index


local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card scalarIDs


local notation3 (prettyPrint := false) "originalLayout" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "originalStartup" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (originalLayout).header

local notation3 (prettyPrint := false) "chosenBoot" =>
  cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
local notation3 (prettyPrint := false) "sourcePin" h =>
  (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

set_option Elab.async false
set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private noncomputable def atOriginalPreparedInverse
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) (capacity : ℕ) : (A : Type 1) × A :=
  let before := cal.frozenPreparationOnNativeNext grid qpos position chart reader chargeFit values h entries valid next
  let teams := cal.frozenPrefixTeams grid qpos position chart reader chargeFit h (fun z u => next z u)
  let stable := cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit h (fun z u => next z u)
  let code := cal.issuedNativeRawConstructor grid qpos position chart reader chargeFit values teams
  let facts := cal.frozenOriginalFactsOnTeams grid qpos position chart reader chargeFit values teams
  ⟨_, SeedPlan.SourceBackedRuns.atPreparation
    (SeedPlan.PhysicalRunRequest.withSourceFacts (code capacity) facts stable) before.val⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
/-- The native report and the true admitted preparation are fixed before any
owner table, proposal or arithmetic coefficient is supplied. The header
capacity remains the actual history's input to this request. -/
noncomputable def SignedCalendarAt.frozenPreparedRunAtCapacity
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) (capacity : ℕ) :=
  (atOriginalPreparedInverse cal grid qpos position chart reader chargeFit values h entries valid next capacity).2

end Diagonal

end BorderVNP
end Computability
end OAI

end
