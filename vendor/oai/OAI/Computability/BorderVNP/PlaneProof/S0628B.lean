module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0605B
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0614B
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0583B
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0609B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredFundedRead

/-! # Selecting the funded reader on the bank that received the report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term DiagonalTallyCellReports

/-- Apply the registered funded reader to one field and team using the physical
bank named in the allocation and the memory named in the marker observation. -/
elab (name := registeredFundedRead)
    "registeredFundedRead% " reader:term:max field:term:max team:term:max
    allocation:term:max marker:term:max : term => do
  let read ← elabTerm reader none
  let f ← elabTerm field none
  let u ← elabTerm team none
  let allocated ← elabTerm allocation none
  let marked ← elabTerm marker none
  let some layout ← whnfUntil (← inferType allocated) ``ReportAllocation |
    throwErrorAt allocation "expected a returned report allocation"
  let #[_, _, banks, _, _, _] := layout.getAppArgs |
    throwErrorAt allocation "expected the bank of the allocated report"
  let some observation ← whnfUntil (← inferType marked) ``SignedCalendarAt.frozenIssuedMarkers |
    throwErrorAt marker "expected the marker observation on the returned memory"
  return mkAppN read #[f, u, banks, observation.getAppArgs.back!, marked]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateSlottedFrame

/-! # The actual public frame of a registered placement and writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w)

variable {R X baseFrame : ℕ} {pp lp : ℕ → ℕ × ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (R+1)} {guesses : ℕ → Bool}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {ids : I ↪ ℕ} {size : I → ℕ}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : SignedPrep.CandidateSite (X:=X) task.cube dir pp lp word owner decl group baseFrame a.next
      (a.operands u slot packet).layout fields f guesses pub mac postPin pinMem host ids size N cell recv amount)


variable {task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem}

/-- At the registered public operand the original middle memory carries both
placement tables and the published writer. The startup frame read is retained
as an equality, so the physical layout is indexed by the exact public word. -/
theorem PublishedPin.candidate_writer_at_operand
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (frameAt : (pub 0).val = a.frame) :
    let layout := privateLayout (pub 0).val origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let pp := Directory.ISA.placement (readings site.middle) layout.raw
    let lp := Directory.ISA.placement (readings site.middle) (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    site.published.val.2.2 = Directory.ISA.publish site.middle (pub 0).val a.next (dir.directory pp lp) ∧
    layout.Fits w (readings site.geometry) ∧ layout.Image (readings site.geometry) dir.entries (readings site.middle) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub site.middle a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original)) (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  simpa only [frameAt] using (PublishedPin.candidate_writer_entry site sources)

end PackedHistoryCircuit

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA CellMacro.Generator Packing.RoutingOutputs
open BorderVNP.TeamContraction

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {u : Fin (R+1)}
    (boot : BootedPinStart gen G pub reg args pin ext u)

/-- The original returned prefix reads the physical team's public operand function. -/
theorem start_public_words : boot.start.pub = pub u := rfl

/-- Transfer the actual startup address to word zero of this returned prefix. -/
theorem start_frame_of_public {frame : ℕ} (h : (pub u 0).val = frame) :
    (boot.start.pub 0).val = frame := h

/-- Read the routing header at word zero of this very returned prefix. -/
theorem start_routing_header {origin edges cells entries : ℕ} {mem : ℕ → ℕ}
    (h : Header (pub u 0).val origin edges cells entries mem) :
    Header (boot.start.pub 0).val origin edges cells entries mem := h

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupHostWords

/-! # Word widths of the host on the selected frozen calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressCircuit.Fields

variable {s e p cells depth k w : ℕ} {σ : Type*}

/-- The bit width of an owner in this physical field. -/
abbrev ownerWidth (_ : Fields s e p cells depth k w σ) : ℕ := k

/-- The bit width of a cable, auxiliary, or port width in this physical field. -/
abbrev fieldWord (_ : Fields s e p cells depth k w σ) : ℕ := w

end Packing.CellAddressCircuit.Fields

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule TeamScales TeamContraction ProcessorSlots
open VPVNP FieldProcessor RoutingISA GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 8200
set_option maxHeartbeats 4000000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

/-- The issued geometry's owner and field words fit the native machine. The
original directory and planner arena use the same word for every host index. -/
theorem SignedCalendarAt.frozenLookupHostWordBounds (values : _) (hist : _) :
    let field := (cal.frozenReportGeometry oper.grid qpos position chart reader chargeFit values hist).1
    let w := b.physical.word (l+1)
    let dir := cal.frozenDirectory
    let arena := (cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit).cube
    field.ownerWidth ≤ field.fieldWord ∧ field.fieldWord ≤ w ∧ b.physical.teamsPred (l+1)+1 ≤ 2^w ∧
      stretch b.ρ (l+1) ≤ 2^w ∧ dir.fields ≤ 2^w ∧ dir.literal < 2^w ∧
      arena.cells ≤ 2^w ∧ arena.cellStride ≤ 2^w := by
  intro field w dir arena
  have short := (cal.frozenPacketInputs oper.grid position oper.grid.sites_pos).2.1.2.2.2.1
  have room := cal.frozenArgumentPublicationRoom oper.grid qpos position chart reader chargeFit oper.routing
  have layout := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  obtain ⟨_, _, teams, processors, fields, literal, cells, stride, _, _⟩ := room
  exact ⟨short, le_rfl, teams, processors, fields, literal,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cells) layout) ▸ cells,
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride) layout) ▸ stride⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLookupHostCapacity

/-! # Cell capacity on the installed planner's selected history -/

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
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

local notation3 (prettyPrint := false) "planner" => cal.frozenPlannerTask grid qpos position chart reader chargeFit

/-- The supplied words, private gap, and all original descriptions assigned to
one cell of the selected history fit its allocated stride in the lookup planner. -/
theorem SignedCalendarAt.frozenLookupHostCapacity
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    ∀ c, Packing.CellAddresses.suppliedSize (netAt[values,history]) (cellsAt[values,history]) c+
      (task₁).p.privateGap+(∑ j : Fin (dir₁).entries,
        if (cellsAt[values,history]) ((hostsAt[values,history]) j)=c then (dir₁).description else 0)
        ≤ (planner).cube.cellStride := by
  intro c
  exact ((cal.frozenSites_publish_cells grid qpos position chart reader chargeFit values history c).1).trans_eq
    (congrArg (fun t : SignedTaskArena.Layout => t.cube.cellStride)
      (cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit))

end Diagonal

end BorderVNP
end Computability
end OAI

end
