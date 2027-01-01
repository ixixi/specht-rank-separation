module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0526B
public import OAI.Computability.BorderVNP.PlaneProof.S0527
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0439

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenHeaderTransport

/-! # Transporting a published profile to its emitted header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots GeometryAdvice
open Packing RoutingOutputs Crossing CellMacro.Generator RoutingISA.CompactMachine

/-- The profile paths and their pin publication survive the identification of the parsed
header with its emitted spelling, on the same hardware, memories and clocks. -/
theorem published_return_at_header {D p w d g o : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edgeID : N.Edge ↪ Fin task.cube.cables} {portID : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {adv : AdviceLayout} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {bank postPin preRegs : Bank w} {initial pinMem prePlace : Memory w} {time dest usedPin profCost : ℕ}
    {words : Fin o → ℕ} {old new : List Bool} (same : old = new)
    (paths : ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac old initial bank))
    (published : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f old fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost) :
    ProfilePaths (withStartup pinGeometry) g pub mac bank initial True time dest words
      (BootResidence (F := fields) a u slot packet f adv pub mac new initial bank) ∧
    PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f new fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost := by
  cases same
  exact ⟨paths, published⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOpenBoxDelivery

/-! # Retained opaque finite boxes across all four genuine opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- An opaque word above its cell's supplied prefix is outside the true host
scatter destination on either endpoint and on every other cell. Empty cable
rows require no address assumption. -/
theorem host_avoids_private (supply : Fin a.cells → ℕ) (room : ∀ c, supply c≤a.cellStride)
    (pointer : mem (frame+72)=a.hostDirectory)
    (banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (ends : ∀ i<(H).count, ∀ side, (H).width mem i ≠ 0 → ∃ c : Fin a.cells,
      (H).cell mem i side=c.val ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ supply c)
    (c : Fin a.cells) (k : ℕ) (after : supply c ≤ k) (inside : k < a.cellStride) :
    ∀ i<(H).count, ∀ side, (H).Owned mem i side →
      a.cellBank+c.val*a.cellStride+k < (H).dest mem i side ∨
        (H).dest mem i side+(H).width mem i ≤ a.cellBank+c.val*a.cellStride+k := by
  intro i hi side _
  by_cases zero : (H).width mem i=0
  · rw [zero,Nat.add_zero]
    omega
  obtain ⟨other,codes,bound⟩ := ends i hi side zero
  have dest : (H).dest mem i side = a.cellBank+other.val*a.cellStride+mem ((H).relative+2*i+side.toNat) := by
    change mem (mem (frame+72)+2*(H).cell mem i side+1)+_ = _
    rw [pointer,codes,banks _ other.isLt]
  rw [dest]
  rcases lt_trichotomy other.val c.val with before|same|later
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt before))
    rw [Nat.succ_mul] at edge
    have fits := bound.trans (room other)
    omega
  · obtain rfl := Fin.ext same
    omega
  · have edge := (Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt later))
    rw [Nat.succ_mul] at edge
    omega

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs BorderVNP.Cube
open CellSparse.Packet.Source (Delivered)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

variable (a : Layout) {team frame offsets control live portCount bundles b bits : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
    {D s m n d k J A origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {width : P → ℕ}
    (N : Network D P width) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (F : Fields s m n a.cube.cells d k bits σ) {x : σ → Bool} {original : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^bits)
    (space : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
local notation "H" => a.openInputs team frame offsets control live portCount bundles b owner header

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {entry : Memory w}
    {geo : ℕ → ℕ} (atFrame : (pub 0).val=frame)
    (old : Header frame origin m a.cube.cells J (readings entry)) (image : Image F original ports x origin geo)
    (retained : ∀ z, origin ≤ z → z<origin+5*m → readings entry z=geo z)
    (first : frame+112 ≤ a.cube.header.header)
    (ready : OpenSuffix.Ready (a.openInputs team frame offsets control live portCount bundles b owner header)
      frame (readings entry) w)
    (placed : OpenSuffix.Placement (a.openInputs team frame offsets control live portCount bundles b owner header)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac reg entry)

include rep codes fit space old image retained atFrame first ready placed in
/-- Every meaningful bit of an actually delivered opaque original remains at
its emitted absolute address on the successful open return, even within a bank
whose other slots receive both endpoints of nonempty crossing cables. -/
theorem Layout.opened_delivered {description : ℕ} (c : Fin a.cube.cells) (start length : ℕ)
    (fs : List CellSparse.Factor) (beyond : suppliedSize N cell c ≤ start)
    (small : start+description ≤ a.cube.cellStride)
    (received : Delivered (description:=description) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs) :
    Delivered (description:=description) (readings opened.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) length fs := by
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation (H) a.before past
    placed.ranges placed.bundles placed.four placed.six
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have output : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atBase).sound opened.property).2
  rw [atFrame] at output
  have ends := CubeAllocation.host_ends_supplied a.cube frame (readings entry) N cell aux siteID edgeID portID F
    rep codes fit old image retained
  intro j used
  let addr := a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)
  have smaller : start+j.val<a.cube.cellStride := by have := j.isLt; omega
  have below : addr<a.cube.stop := by
    have bound := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at bound
    change a.cube.cellBank+c.val*a.cube.cellStride+(start+j.val)<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    omega
  have bankLow : frame+112 ≤ a.cube.cellBank := first.trans (host_order a.cube).1
  have clear := OpenSuffix.image_outside (H) frame (readings entry) addr
    (CubeAllocation.host_avoids_private a.cube frame (readings entry) (fun c => suppliedSize N cell c) space
      placed.pointer placed.bank ends c (start+j.val) (beyond.trans (Nat.le_add_right ..)) smaller)
    (.inl (below.trans_le deck.ranges)) (.inl (below.trans_le deck.bundles)) (by
      have four := deck.four
      have six := deck.six
      have base : (H).control.frame=frame := rfl
      simp only [CellControlRows.Layout.outputs,base]
      dsimp only [addr] at *
      omega)
  have preserved := (congrFun output addr).trans clear
  change readings opened.val.2.2 (a.cube.cellBank+c.val*a.cube.cellStride+start+j.val)=_
  rw [Nat.add_assoc _ start j.val]
  exact preserved.trans (by simpa only [addr,Nat.add_assoc] using received j used)


include atFrame ready placed in
/-- All unchanged public packet words between the primary frame and the cube
header survive the owned traversal and all four opening passes. This single
range includes public box descriptors, serialized records and the original
pointer directory wherever their native output extent lies in it. -/
theorem Layout.opened_public_word {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (addr : ℕ) (lo : frame+112 ≤ addr) (hi : addr<a.cube.header.header) :
    readings opened.val.2.2 addr = initial addr := by
  have atBase : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [atFrame] using ready
  have got := congrFun ((OpenSuffix.run (H) atBase).sound opened.property).2 addr
  change readings opened.val.2.2 addr=(H).image (pub 0).val (readings entry) addr at got
  rw [atFrame] at got
  exact got.trans ((a.open_image_low owner header placed addr (hi.trans_le (host_order a.cube).1) (by omega)).trans
    (keep.lower addr hi (by omega) (by omega)))

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPhysicalControlReturns

/-! # Simultaneous control returns on the genuine received evaluator state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : ∀ u, il.Image (previous u) il.count (dir u))
variable (cap : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) v ≤ ar.header.blocks*(ar.h*ar.b))

set_option maxRecDepth 8000 in
set_option maxHeartbeats 1200000 in
include rows interval cap in
/-- The four deterministic stages return simultaneously from the recovered
selector and endpoint assignment exactly when both padding pins vanish at
every unused physical slot. The witness consists of the real team traces,
register banks and complete memories passed to the private report program.
Its control inputs are derived here from the earlier routing and profile
producer words on the same native execution. -/
theorem SharedWriters.controls_iff_pins (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    {controls broadcast width : ℕ} {rr rt : Fin (R+1) → Bank w} {initial last : Fin (R+1) → Memory w}
    {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory ar.n width (H u).pub (H u).macros (rr u) (initial u) (es u) (rt u) (last u))
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=ar.records)
    (source : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (fields : ∀ u, il.Fields (previous u)) (atFrame : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns ar il.frame il (previous u)) (widths : il.widths=ar.widthBase)
    (low : ∀ u z, z<ar.publicBase → dir u z=readings (initial u) z)
    (entry : ∀ u, NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (dir u))
      (readings (initial u)) (readings (W u).dataInput))
    (fixed : ∀ u, CubeAllocation.HostPointers ar il.frame (readings (initial u)))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : Fin (R+1) → ℕ → ℕ}
    (header : ∀ u, Header il.frame geoOrigin ar.cables ar.cells J (readings (initial u)))
    (image : ∀ u, Image geoFields old live x geoOrigin (geometry u))
    (previousGeo : ∀ u z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings (initial u) z=geometry u z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (task : SignedTaskArena.Layout) (arena : task.cube=ar)
    {offsets control liveBase portsCount bundles bankBits : ℕ}
    (bundleOwner : Fin bundles → Fin task.cube.cells) (bundleHeader : Fin (R+1) → Fin bundles → Packing.BottomReports.BundleHeader)
    (openFields : ∀ u, task.OpenFields u.val il.frame offsets control liveBase portsCount bundles (readings (W u).dataInput))
    (controlWords : ∀ u (j : Fin 37), readings (W u).dataInput (control+j.val)=task.controls j.val)
    (openRoom : task.OpenRoom il.frame offsets control liveBase portsCount bundles (2^bankBits) w)
    (bank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (sort : ∀ u, BottomReports.BundleSort.SectionSpec openRoom.markers bundleOwner (bundleHeader u) (readings (W u).dataInput) task.p.bundlePayload)
    (first : il.frame+112 ≤ control) (payload : control ≤ task.p.bundlePayload) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame offsets control liveBase portsCount bundles bankBits bundleOwner (bundleHeader u)
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (∀ slot ∉ Set.range (packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap),
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) false slot=false ∧
        readEnd (fun z => lookup q.2 (.inl z)) (demands q.2) true slot=false) := by
  intro program
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID geoFields il (previous u) (dir u)
    (rows u) (interval u) cap symbols handoff receipt u (W u) (ready u) (records u) (source u) (fit u) (fields u) (atFrame u)
    (space u) widths (low u) (entry u) (fixed u) rep codes fieldRoom supplyRoom (header u) (image u) (previousGeo u) start before
    task arena bundleOwner (bundleHeader u) (openFields u) (controlWords u) openRoom bank (sort u) first payload
  obtain ⟨banks,headers⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
  exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) cap program F.pub F.macros F.finalRegs F.output
    (fun u => (localData u).2.1) banks headers

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReportSetup

/-! # The real signed report setup on each returning owned control path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
    (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
    (g : ∀ c, Fin (guessedSize N cell c) → Bool)
    (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
    (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local notation "host" => OpenSuffix.hostImage frame (readings mem)
local notation "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- Any authentic return of the four control stages supplies the signed report
input for precisely its owned cells. The original site strings and private
sizes are checked only where the native traversal reads them. -/
theorem Layout.signedReportSetup (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ret : Returns SignedPrep.controls pub mac s mem)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w) :
    ReportSetup pub ret.val.2.2 t.after.reportCursor description
      (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs) := by
  have returned := (OpenSuffix.control_return_facts H ready ret).2
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have actual := setup_after_controls (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after) (l:=r) (q:=t.after.reportCursor) N cell siteID edgeID portID siteOwner state g a x bottom observed d rows owner source
    (2^b) description counts ret
  dsimp only at actual
  rw [base] at actual
  exact actual returned (t.signedReportBindings room) rfl seed (room.controls_fit team) controls
    (by change control+28 ≤ t.cube.cellBank; omega) (.inr (by change frame+96 ≤ control; omega))
    delivered widthFit space.2 sourceFit space.1 alloc intervals privateFit

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
