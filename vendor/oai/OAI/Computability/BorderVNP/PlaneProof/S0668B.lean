module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0661B
public import OAI.Computability.BorderVNP.PlaneProof.S0632
public import OAI.Computability.BorderVNP.PlaneProof.S0609B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalSourceCompletion

/-! # Verified source runs on their original frozen prefix -/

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


/-- Both operands have already been elaborated. The kernel verifies the native
run at the protected consumer's original signed term. -/
local elab "applyOriginalRun% " f:ident " to " x:ident : term => do
  return Lean.mkApp (← Lean.Meta.getFVarFromUserName f.getId) (← Lean.Meta.getFVarFromUserName x.getId)

set_option cleanup.letToHave false in
set_option maxHeartbeats 48000000 in
set_option maxRecDepth 16000 in
private noncomputable def chosenSourceCompletion
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) : (P : Prop) ×' P :=
  let run := cal.issuedOriginalPrefixRuns grid qpos position chart reader chargeFit values h
  let finish := cal.frozenSubstantiatedOfOriginalRuns grid qpos position chart reader chargeFit values h
  let joined := fun next prep base ownerTable issued raw hist v guard source =>
    let _validator := finish next prep base ownerTable issued raw hist v guard
    let _returned := run next prep base ownerTable issued raw hist v source
    applyOriginalRun% _validator to _returned
  ⟨_, joined⟩

set_option maxHeartbeats 10000000 in
/-- The original source on a single inverse has its protected terms on that very inverse. -/
theorem SignedCalendarAt.chosenOriginalSourceComplete
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    (chosenSourceCompletion cal grid qpos position chart reader chargeFit values h).1 :=
  (chosenSourceCompletion cal grid qpos position chart reader chargeFit values h).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalPostWriterFamily

/-! # Physical post requests on the original positive starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Build a post request at every actual positive exterior and native prefix
for the header observed on its physical wires. -/
def OriginalWriterFamily {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (L : WireLayout (R+1) r link) (fixed : Block (R+1)) : Type :=
  (x : {ext // PositiveExterior G args pin w ext}) →
    (active : PinStart.JointPrefix task.id (fun i => (boot x i).start)) → (u : Fin (R+1)) →
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap task.cube.teams task.dim w) →
    p.bits=observed L x.val fixed → FragmentRows.WriterPostRequest task (boot x) active u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalWriterPostLayout

/-! # Recover the native post-call charge across the installed layout equality -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500


variable {a nodes active agent} (request : WriterPostRequest a nodes active agent)

/-- The recorded argument, private-call and final clocks of the original team. -/
def WriterPostRequest.Charge : Prop :=
  PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
    (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
    ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
    (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
    (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent

variable {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (other : PinStart.JointPrefix b.id (fun i => (nodes i).start)) (visits : HEq active other)
    (directory : Packing.Directory.Layout) (directoryEq : request.directory=directory)
    (offsets ctl live ports : ℕ) (controlEq : request.control=ctl)

set_option maxHeartbeats 1500000 in
/-- Use the same startup, physical packet and numeric budget at an equal native
layout. The local routing arrays are those used by the receiving writer. -/
def WriterPostRequest.atLayout : WriterPostRequest b nodes other agent :=
  { directory := directory
    offsets := offsets
    control := ctl
    liveStart := live
    portCount := ports
    limit := request.limit
    budget := request.budget
    startup := request.startup
    reserve := request.reserve
    axes := request.axes
    groups := request.groups
    cap := request.cap
    query := request.query
    guesses := request.guesses
    gates := request.gates
    indexWidth := request.indexWidth
    parameters := request.parameters
    scalars := request.scalars
    batch := request.batch
    length := request.length
    logPower := request.logPower
    readerTicks := request.readerTicks
    alpha := request.alpha
    exponent := request.exponent
    wp := request.wp
    wd := request.wd
    privateSize := request.privateSize
    fields := by subst b; exact request.fields
    head := request.head
    feasible := by subst b; rw [← directoryEq,← controlEq]; exact request.feasible
    destination := request.destination
    readback := by subst b; obtain rfl := eq_of_heq visits; exact request.readback
    team := request.team
    slot := request.slot
    packet := request.packet
    copy := request.copy
    advice := request.advice
    layout := request.layout
    gap := request.gap
    base := request.base
    packetOrigin := request.packetOrigin
    cables := request.cables
    cells := request.cells
    rawBase := request.rawBase
    who := request.who
    subtotal := request.subtotal
    fresh := request.fresh
    areaSlots := request.areaSlots
    gateCount := request.gateCount
    outputs := request.outputs
    width := request.width
    off := request.off
    stripe := request.stripe
    literal := by subst b; rw [← directoryEq]; exact request.literal }

/-- Changing the native layout's name preserves the bits of the recorded header. -/
theorem WriterPostRequest.atLayout_header :
    (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).fields.bits=request.fields.bits := by
  subst b
  obtain rfl := eq_of_heq visits
  rfl

set_option maxHeartbeats 1500000 in
/-- Transport the completed native charge back to the original issued prefix. -/
theorem WriterPostRequest.chargedOfLayout
    (done : (request.atLayout layoutEq other visits directory directoryEq offsets ctl live ports controlEq).Charge) : request.Charge := by
  subst b
  obtain rfl := eq_of_heq visits
  exact done

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedRouteReadback

/-! # A checked route with the exact chosen native publication at every admitted broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {L : WireLayout (R+1) r link} {fixed : Block (R+1)}
    {hw : 0<w} {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    {ar : CubeArena.Layout}
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable {width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally}
    {gen : Fragment IO}
    {U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w}
    {ib hb sb : Fin (R+1) → ℕ}
    {pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {S : SourceReports ar owners} {rawPin : Fin d → Bool}
    {profile : Fin reserve → Bool} {claim : Fin ((R+1)*dim*tally) → Bool}

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable {allowed : RawBroadcast ar → Prop} {template : DiagonalTallyPacketEmit.Frame} {entries : ℕ}


set_option maxRecDepth 8000
set_option maxHeartbeats 1600000

/-- A decoder supplied with its own per-broadcast native builders and its
successful public tests. Each returned publication and report cut belongs to
the frame selected once for that very broadcast. -/
noncomputable def checkedReadbackOfPinnedBuilders {Passed : Prop} {Result : Sort*}
    (route : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries → Passed → Result)
    {Publication : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header), PF(c.val,wire,same) → Type*}
    {K : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners →
        Publication c ok wire same F → Prop}
    (real : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
          ∃ sites : Publication c ok wire same F, K c ok wire same F B sites) (checks : Passed) :
    Diagonal.CheckedRouteReadback route
      (fun chosen => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        Publication c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok))
      (fun chosen sites => ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        K c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok) (chosen.builder c ok) (sites c ok) ∧
        (chosen.frame c ok).ReportCutsOn fixed S (chosen.builder c ok) (chosen.source c ok)) := by
  exact Diagonal.CheckedRouteReadback.ofReturns route
    (admittedPinnedFrames_with_publications G args live L fixed hw size base fit ar width U ib hb sb pinWidth
      id owners S rawPin profile claim allowed template entries Publication K real) checks

end TeamContraction

end BorderVNP
end Computability
end OAI

end
