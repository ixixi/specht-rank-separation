module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0403B
public import OAI.Computability.BorderVNP.PlaneProof.S0490
public import OAI.Computability.BorderVNP.PlaneProof.S0504B
public import OAI.Computability.BorderVNP.PlaneProof.S0532B
public import OAI.Computability.BorderVNP.PlaneProof.S0511
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0441

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenStartupOperands

/-! # Measured operands at the chosen signed startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r link)
    {reserve o field : ℕ} (t : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "ext" u => Allocation.fields (old u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (ext u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
local notation3 (prettyPrint := false) "data" => reader.startupSitesWith physical P S place fit dir boot st bootBits
  geometryBits strings L.header

/-- The fixed gate stripe, arena decoder and original signed descriptions
that the booted geometry semantics reads are precisely the data installed at
this site. The identification holds for all initial extended-frame words. -/
theorem ChosenReader.frozenSignedData_startup :
    reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor valuation entry totals
      old L t boot bootBits gap =
      reader.startupSitesWith physical P S place fit dir boot st bootBits geometryBits strings L.header := rfl

/-- The front timing formula reads the exact packet width, tape length and
pin count of this deployed source. In particular the packet contains a full
physical word even at a zero-width private input. -/
theorem ChosenReader.frozenSignedData_frontOperands (u : Fin (R+1)) :
    let deployed := reader.frozenSignedData physical P S fit W pos sites edges ports copies bundles headerFactor
      valuation entry totals old L t boot bootBits gap
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let packet := reader.packetAt (place u)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := (arena).unitAddresses slot packet
    let op := reader.siteOperandsWith physical P S place fit L.header u
    let f := G.transferFrame u args.header args.dst
    packet.bits.length=reader.packetBitCount ∧ rw≤packet.bits.length ∧ args.header=L.header ∧
      args.dst=(arena).broadcastBase ∧ f.literal=(arena).literal ∧
      op.layout.count=f.processors*f.literal := by
  intro deployed G packet slot args op f
  have size : rw≤packet.bits.length := by
    rw [ReferencePacket.bits_length,ReferencePacket.offset]
    exact (Nat.le_mul_of_pos_right rw (by omega)).trans (Nat.le_add_right _ _)
  exact ⟨reader.packetAt_length _,size,rfl,rfl,rfl,rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedEndpointWidths

/-! # Actual source and receiver incidence of the admitted signed declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open RoutingISA RoutingISA.Evaluator.ScheduleClock RouteRecords TeamScales Finset
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0238 (loads_owned)

/-- The shared and received portions of every symbol fit the true native
load of its first-minimum team on any admitted declaration. -/
theorem declarationCapacity.incident_cap {n d R X blocks b K h : ℕ} {A Cell : Type*} [Fintype A]
    {decl : LengthDeclaration n d} {label : Cell → Label (n+1) d} {recv : A → Cell} {size : A → ℕ}
    (admitted : declarationCapacity R X blocks b K h decl label recv size) (u : Fin (R+1)) :
    let weight := declarationWeight blocks b K h decl label recv size
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    (∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤ X/256 := by
  intro weight group
  have loaded := admitted.1 u
  change TeamNative.loads R weight d u ≤ 1000000*X/256 at loaded
  rw [loads_owned,←Fin.sum_univ_eq_sum_range] at loaded
  have share : 1000000*(∑ x : Fin d, if group x=u then SharedRows.incident blocks K h decl x+
      incomingWidth label recv size decl.1 x else 0) ≤
      (∑ x : Fin d, if group x=u then weight x.val else 0) := by
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    by_cases hit : group x=u
    · simp only [hit,ite_true,weight,declarationWeight,dite_eq_left x.isLt,GroupWeights.incidentWidth_eq_strict,
        TeamNative.scaledWeight]
      exact Nat.le_add_right _ _
    · simp [hit]
  have bound := share.trans loaded
  omega

/-- The published seven-word directory supplies the actual width and host of
each receiver. Its data and shared rows obey the incidence bound on every team,
including when both endpoints of a row are local. -/
theorem declarationCapacity.row_endpoints {n d R X blocks b K h cells : ℕ} {decl : LengthDeclaration n d}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (label : Fin cells → Label (n+1) d)
    (recv : Fin (dir.directory pp lp).length → Fin cells)
    (hosts : ∀ i, (recv i).val=(dir.directory pp lp)[i.val].cell)
    (admitted : declarationCapacity R X blocks b K h decl label recv (fun i => (dir.directory pp lp)[i.val].width))
    (processors : 0<dir.processors) (fields : 0<dir.fields) (two : dir.fields≤2) (block : 0<dir.block)
    (u : Fin (R+1)) :
    let data := dir.directory pp lp
    let weight := declarationWeight blocks b K h decl label recv (fun i => data[i.val].width)
    let group := fun x : Fin d => TeamNative.owner R weight x.val
    let owner := fun c : ℕ => if e : c<cells then group (label ⟨c,e⟩ decl.1) else 0
    let row := combinedRow data owner blocks K h decl group
    (∑ i ∈ range (data.length+d.choose 2), endpointWidth (row i) u.val) ≤
      3*dir.processors*dir.literal+X/256 := by
  intro data weight group owner row
  have same (i : Fin data.length) : owner data[i.val].cell=group (label (recv i) decl.1) := by
    rw [←hosts i]
    exact dite_eq_left (recv i).isLt
  have full := endpointWidths_le data owner blocks K h decl group (fun i => label (recv i) decl.1) same u
  have sent := dir.populated_outgoing pp lp u.val processors fields block
  have factor : (dir.fields+1)*(dir.processors*dir.literal) ≤ 3*dir.processors*dir.literal := by
    rw [Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by omega)
  exact full.trans (Nat.add_le_add (sent.trans factor) (admitted.incident_cap u))

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedOwnedOpaque

/-! # The received original body on the complete signed owned and report suffix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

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

open CellSparse.Packet.Source
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

/-- The actual returned transmission's opaque word range remains available
after the cube constants and local or remote owned-group computation. -/
theorem SharedWriters.owned_delivered (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (c : Fin ar.cells) (start head description : ℕ) (fs : List CellSparse.Factor)
    (room : start+description≤ar.cellStride)
    (arrived : Delivered (description:=description) (readings (H u).history.val.2.2)
      (ar.cellBank+c.val*ar.cellStride+start) head fs) :
    Delivered (description:=description) (readings (F.output u)) (ar.cellBank+c.val*ar.cellStride+start) head fs := by
  intro bit use
  let addr := ar.cellBank+c.val*ar.cellStride+start+bit.val
  have higher : ar.publicBase≤ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  have cap := Nat.mul_le_mul_right ar.cellStride c.isLt
  rw [Nat.succ_mul] at cap
  have upper : addr<ar.stop := by
    change ar.cellBank+c.val*ar.cellStride+start+bit.val<ar.cellBank+ar.cells*ar.cellStride
    have h := bit.isLt
    omega
  have eqn := writer.owned_delivery_word symbols handoff receipt u addr (by dsimp only [addr]; omega) (Or.inl upper)
  exact (congrArg Fin.val eqn).trans (arrived bit use)

end TeamContraction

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

open DiagonalTallyCellReports

include rep codes fit space old image retained atFrame first ready placed in
/-- On any returning opening and report trace the delivered verifier
description is readable on the owning team's actual post-report memory,
whether or not the later private check accepts. Each reported tail fits
before the offset at which the original literal was delivered. -/
theorem Layout.reported_delivered {axis : Fin (a.cube.n+1)} {reportDescription packet : ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame control axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q reportDescription)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (c : Fin a.cube.cells) (start head : ℕ) (fs : List CellSparse.Factor)
    (low : suppliedSize N cell c ≤ start) (room : start+packet ≤ a.cube.cellStride)
    (tail : ∀ row∈cs, row.number=c.val → row.supplied+row.tailWidth ≤ start)
    (received : Delivered (description:=packet) (readings entry) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs) :
    Delivered (description:=packet) (readings report.val.2.2) (a.cube.cellBank+c.val*a.cube.cellStride+start) head fs := by
  have atOpen := a.opened_delivered owner header N cell aux siteID edgeID portID F rep codes fit space
    atFrame old image retained first ready placed opened c start head fs low room received
  exact returned_opaque allocation seed report c start head fs room tail atOpen

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPaddingControls

/-! # Checking physical endpoint padding after the frozen signed packet is read -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

/-- The state supplied to a team's first control scan after its real
owned return. Its immutable low words still come from the entered directory. -/
structure FrozenControlEntry (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (base actual control offsets w : ℕ) (supplied : Fin task.cube.cells → ℕ) (entry output : ℕ → ℕ) : Prop where
  frame : actual=base
  frameEnd : base+112≤control
  ready : OpenSuffix.Ready prog actual output w
  placement : OpenSuffix.Placement prog task.cube task.before base output
  retained : CubeAllocation.HostRetention task.cube base entry entry output
  controlWord : output (base+92)=control
  controls : ∀ j : Fin 37, output (control+j.val)=task.controls j.val
  receive : ∀ c, output (offsets+2*task.cube.cables+c.val)=supplied c

/-- The same physical writer before and after its owned return. The low
report counts and original opener operands are read from the writer input. -/
structure FrozenControlReadback (task : SignedTaskArena.Layout) (prog : OpenSuffix.Inputs)
    (team base actual control offsets live ports bundles count w : ℕ) (supplied : Fin task.cube.cells → ℕ)
    (entry output : ℕ → ℕ) : Prop where
  owned : FrozenControlEntry task prog base actual control offsets w supplied entry output
  fields : task.OpenFields team base offsets control live ports bundles entry
  controlWords : ∀ j : Fin 37,entry (control+j.val)=task.controls j.val
  rows : entry (base+9) ≤ count
  cells : entry (base+11)=task.cube.cells

/-- Read the report descriptors, zero address and parameter count at the owned
output after their actual predecessor supplied the three signed frame words. -/
theorem FrozenControlEntry.report_inputs {task : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {base actual control offsets w : ℕ} {supplied entry output}
    (h : FrozenControlEntry task prog base actual control offsets w supplied entry output)
    (data : entry (base+44)=task.after.descriptors ∧ entry (base+81)=task.cube.stop ∧
      entry (base+95)=task.p.parameters) :
    output (base+44)=task.after.descriptors ∧ output (base+81)=task.cube.stop ∧ output (base+95)=task.p.parameters := by
  have copy (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : output (base+j)=entry (base+j) :=
    h.retained.lower _ (by have := h.retained.primary; omega) (by omega) (by omega)
  exact ⟨(copy 44 (by decide) (by decide) (by decide)).trans data.1,
    (copy 81 (by decide) (by decide) (by decide)).trans data.2.1,
    (copy 95 (by decide) (by decide) (by decide)).trans data.2.2⟩

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {decl : LengthDeclaration task.cube.n task.cube.header.d} {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits geoOrigin m next gap bankBits reportWidth broadcast : ℕ}
    {P : Type} {σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites task.cube.cables ports task.cube.cells cellBits lenBits geometryBits σ) (x : σ → Bool)
    (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (shape : Fin D.entries → BottomReports.BundleSort.Shape) (valid : VPVNP.VerifierNetwork.Frame σ Unit)
    (il : NativeIntervals.Layout) (previous dir : Fin (R+1) → ℕ → ℕ)
    {ord : N.CrossingEdge cell ≃ Fin m} {row : Fin (R+1) → Fin m ↪o Fin il.count}
    {label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d}
    {hz : task.cube.header.d^(task.cube.n+1)=il.alphabet}
    (rows : ∀ u, PhysicalRows N cell il (previous u) ord (row u) Fin.valEmbedding label
      (productCode task.cube.n task.cube.header.d il.alphabet hz))
    (interval : ∀ u, il.Image (previous u) il.count (dir u))
    (packing : ∀ v, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) v ≤ task.cube.header.blocks*(task.cube.h*task.cube.b))

local notation "tables" => bases geoOrigin task.cube.cables task.cube.cells D.entries
local notation "ctrl" => controlsBase geoOrigin task.cube.cables task.cube.cells D.entries (D.teams*D.sites)
local notation "plan" => privateLayout il.frame geoOrigin task.cube.cables task.cube.cells D.entries D.description gap
local notation3 (prettyPrint := false) "banks" => task.cube.cellWriter il.frame ctrl decl.1
local notation "old" => siteID ∘ original
local notation3 (prettyPrint := false) "headers" => geometryHeaders fields old D.description (bankConfig banks gap valid) shape

variable (profile placed : Fin (R+1) → Memory w)
local notation3 (prettyPrint := false) "published(" u ")" => Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)
variable {rr rt : Fin (R+1) → Bank w} {last : Fin (R+1) → Memory w} {es : Fin (R+1) → List (TeamRAM.Event w)}
    (W : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp)) (es u) (rt u) (last u))
local notation3 (prettyPrint := false) "bundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=x) plan (readings (W u).dataInput) task.cube.hostDirectory original i
    (shape i).copies (shape i).fine (shape i).incoming (shape i).cap


variable (valuation : Fin (R+1) → σ → Bool) (entryMem : Fin (R+1) → Memory w)
    (actualWriters : ∀ u, WriterHistory task.cube.n reportWidth (H u).pub (H u).macros (rr u)
      (entryMem u) (es u) (rt u) (last u))

local notation3 (prettyPrint := false) "actualBundle(" u ")" => fun i : Fin D.entries =>
  geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
    task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (entered : ∀ u, entryMem u=published(u))
    (ready : ∀ u, DataReady (H u).pub (actualWriters u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (actualWriters u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (actualWriters u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (actualWriters u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : ∀ u, Represents N cell aux siteID edgeID portID fields (valuation u)) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) (valuation u) geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval (valuation u) (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (actualBundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlReadback task (program u) u.val il.frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (actualWriters u).dataInput) (readings (F.output u)) := by
  replace entered := funext entered
  subst entryMem
  intro program
  have openAt (u : Fin (R+1)) := (entry u).open_sources_of_frozen_words task D decl.1 pp lp (Retains.id N) cell aux
    siteID edgeID portID original live fields (valuation u) shape valid (profile u) (placed u) (readings (actualWriters u).dataInput) room
    nextFit reserve payload rank ctrlFit (boot u) (placement u) positive keysFit descFit scanFit copies strideFit
    codes fieldRoom capacity (rep u) (image u) (controls u) (sorted u)
  have before : geoOrigin+5*task.cube.cables ≤ task.cube.header.header := by
    have h := room.controlEnd
    dsimp only [controlsBase,bases] at h
    omega
  have prior (u : Fin (R+1)) (z : ℕ) (lo : geoOrigin ≤ z) (hi : z<geoOrigin+5*task.cube.cables) :
      readings (published(u)) z=readings (profile u) z :=
    published_geometry pp lp (placement u) nextFit reserve z lo (by dsimp only [bases]; omega)
  have first : il.frame+112≤ctrl := by dsimp only [controlsBase,bases]; omega
  let currentBundle (u : Fin (R+1)) (i : Fin D.entries) :=
    geometryHeader (Retains.id N) siteID fields (x:=valuation u) plan (readings (actualWriters u).dataInput)
      task.cube.hostDirectory original i (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
  have localData (u : Fin (R+1)) := writer.returned_control_entry N cell aux siteID edgeID portID fields il
    (previous u) (dir u) (rows u) (interval u) packing symbols handoff receipt u (actualWriters u) (ready u) (records u)
    (shared u) (fit u) (physical u) (primary u) (space u) widths (low u) (entry u) (pointers u) (rep u) codes fieldRoom
    (fun c => by have bound := capacity c; omega) (cableHeader u) (image u) (prior u) (by omega) before task rfl
    (cell ∘ original) (currentBundle u) (openAt u).1 (openAt u).2.1 room rank (openAt u).2.2 first payload
  obtain ⟨endBanks,head⟩ := receipt.padding_family rows interval (fun u => (localData u).1) anchor
  constructor
  · apply OpenSuffix.ControlFamily.of_ready (fun u => (localData u).2.1)
    exact OpenSuffix.team_returns_iff_pins (rows anchor) (interval anchor) packing program F.pub F.macros F.finalRegs
      F.output (fun u => (localData u).2.1) endBanks head
  · intro u
    have base : (F.pub u 0).val=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans (primary u).symm
    have native : NativeEntry task.cube (readings (H u).pub 0) ctrl decl.1 R
        (LocalRow.powerHeaderImage task.cube broadcast (dir u)) (readings (published(u))) (readings (actualWriters u).dataInput) := by
      rw [←primary u]
      exact entry u
    have countLo := (entry u).low (il.frame+9) (by have := room.controlEnd; omega)
    have cellsLo := (entry u).low (il.frame+11) (by have := room.controlEnd; omega)
    have countBound : readings (actualWriters u).dataInput (il.frame+9) ≤ (D.directory pp lp).length := by
      refine countLo.trans_le ?_
      change (Directory.ISA.publish (placed u) il.frame next (D.directory pp lp) (il.frame+9)).val ≤ _
      rw [Directory.ISA.publish,Function.update_self]
      exact Nat.mod_le ..
    refine ⟨?_,(openAt u).1,(openAt u).2.1,countBound,cellsLo.trans (cableHeader u).cells⟩
    have keep := writer.owned_host_retention symbols handoff receipt u (actualWriters u) (ready u) (records u) (shared u)
      _ native
    change CubeAllocation.HostRetention task.cube (F.pub u 0).val
      (readings (published(u))) (readings (actualWriters u).dataInput) (readings (F.output u)) at keep
    rw [base] at keep
    have preserved := keep.from_written (entry u).low
    refine ⟨base,first,(localData u).2.1,?_,preserved,?_,?_,?_⟩
    · rw [←base]
      exact (localData u).2.2
    · exact (preserved.lower _ (by have := preserved.primary; omega) (by omega) (by omega)).trans (openAt u).1.controlWord
    · intro j
      exact (preserved.lower _ (by have := room.controlEnd; omega) (by omega) (by omega)).trans ((openAt u).2.1 j)

    · intro c
      let addr := (tables).ends+2*task.cube.cables+c.val
      have upper : addr < ctrl := by
        dsimp only [addr,bases,controlsBase]
        have hc := c.isLt
        omega
      have lowAddr : il.frame+112 ≤ addr := by
        dsimp only [addr,bases]
        omega
      have earlier := (image u).published_supplied N cell aux siteID edgeID portID fields D original live pp lp
        (rep u) codes fieldRoom (placement u) nextFit reserve c
      have secondary : addr<task.cube.header.header := by have := room.controlEnd; omega
      exact ((preserved.lower addr secondary (by omega) (by omega)).trans ((entry u).low addr secondary)).trans earlier

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
include rows interval in
/-- On an actual returned cube assignment the published placement and the
two physical sort arrays supply all preconditions of the host, bundle and
control writers after the endpoint test. The resulting family returns exactly
for packed assignments whose unused bits are zero on both sides. -/
theorem SharedWriters.frozen_control_tests (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners}
    (receipt : ObservedOwned task.cube decl group F owners (f.receivedRows g group) q)
    (ready : ∀ u, DataReady (H u).pub (W u).dataInput)
    (records : ∀ u, (DataWriter.layout (readings (H u).pub) (readings (W u).dataInput)).output=task.cube.records)
    (shared : ∀ u, src u=readings (W u).sharedInput)
    (fit : ∀ u, il.Fits w (previous u)) (physical : ∀ u, il.Fields (previous u)) (primary : ∀ u, il.frame=readings (H u).pub 0)
    (space : ∀ u, HostScatter.CableColumns task.cube il.frame il (previous u)) (widths : il.widths=task.cube.widthBase)
    (low : ∀ u z, z<task.cube.publicBase → dir u z=readings (published(u)) z)
    (entry : ∀ u, NativeEntry task.cube il.frame ctrl decl.1 R (LocalRow.powerHeaderImage task.cube broadcast (dir u))
      (readings (published(u))) (readings (W u).dataInput))
    (pointers : ∀ u, CubeAllocation.HostPointers task.cube il.frame (readings (published(u))))
    (rep : Represents N cell aux siteID edgeID portID fields x) (codes : ∀ c, (fields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (cableHeader : ∀ u, Header il.frame geoOrigin task.cube.cables task.cube.cells D.entries (readings (published(u))))
    (image : ∀ u, Image fields old (portID ∘ live) x geoOrigin (readings (profile u)))
    (room : task.OpenRoom il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (nextFit : il.frame+112 ≤ next) (reserve : next+7*D.candidates ≤ geoOrigin)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse = task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ j : Fin 37, task.controls j.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings (profile u)))
    (placement : ∀ u, (plan).Image (readings (profile u)) D.entries (readings (placed u)))
    (positive : 0<task.cube.header.d) (keysFit : task.cube.cells < 2^lenBits)
    (descFit : D.description < 2^geometryBits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i, (shape i).copies < 2^geometryBits)
    (strideFit : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c, suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ task.cube.cellStride)
    (controls : ∀ u (j : Fin 37), readings (profile u) (ctrl+j.val)=task.controls j.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)), readings (profile u) (task.p.bundlePayload+j.val) =
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source task.cube.cells bankBits headers)).eval x (.inl (j,v)))) :
    let program := fun u : Fin (R+1) => task.openInputs u.val il.frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) (bundle(u))
    OpenSuffix.ControlFamily program F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord label task.cube.header.blocks (task.cube.h*task.cube.b) packing) q) ∧
    ∀ u, FrozenControlEntry task (program u) il.frame (F.pub u 0).val ctrl (tables).ends w (fun c => suppliedSize N cell c)
      (readings (W u).dataInput) (readings (F.output u)) := by
  have physicalReadback := writer.frozen_control_tests_at task N cell aux siteID edgeID portID fields original live shape valid il previous
    dir rows interval packing profile placed (fun _ => x) _ W symbols handoff receipt (fun _ => rfl) ready records
    shared fit physical primary space widths low entry pointers (fun _ => rep) codes fieldRoom cableHeader image room
    nextFit reserve payload rank ctrlFit boot placement positive keysFit descFit scanFit copies strideFit capacity controls sorted
  exact ⟨physicalReadback.1,fun u => (physicalReadback.2 u).owned⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
