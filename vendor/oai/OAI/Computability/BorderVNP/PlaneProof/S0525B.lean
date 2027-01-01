module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0520
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0517B
public import OAI.Computability.BorderVNP.PlaneProof.S0510

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPrefixFinishCalibration

/-! # The selected signed finish fits the original reader and real geometry directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open DiagonalTallyAllocation BorderVNP.Cube

/-- Length-only data for the positive finish, common to all teams, histories
and private outcomes. The two directory bounds reach the packet base because
the installed problem may read that bank after the sparse instruction. -/
structure Layout.FinishAddresses (task : Layout) (initial : StartupArena)
    (ctl reserve axes groups cap width w query guesses gates : ℕ) : Prop where
  endFit : task.endAddress w query guesses gates < 2^w
  position : initial.next ≤ task.cube.header.header
  headerSize : initial.header = PositiveFields.width reserve axes groups cap task.cube.teams task.dim width
  widthFit : width ≤ w
  wordPos : 0<w
  reportDim : task.dim<2^w
  teamsFit : task.cube.teams<2^w
  place : task.SparsePlacement initial.frame ctl
  sortedHi : task.p.sorted+task.p.padded ≤ task.cube.header.packetBase
  ctlHi : ctl+37 ≤ task.cube.header.packetBase
  reportWidth : task.p.report.countWidth = w
  digitsFit : Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s = task.p.report.cubeWidth
  vertices : task.cube.vertexCap = task.p.report.vertices
  idFit : ∀ e, task.id e < task.p.report.gadgets
  controlAbove : initial.next ≤ ctl
  geometryAbove : initial.next ≤ task.p.sorted

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

open PackedHistoryCircuit PackedHistoryCircuit.TerminalCells CellPacketGeometry Packing.RoutingOutputs VPVNP.VerifierNetwork

/-- One length threshold certifies the true signed call and finish addresses
of every admitted reader on the frozen installation. The public header and
the gate ceiling are fixed before an individual report return is chosen. -/
theorem JointSchedule.eventually_frozen_finish_addresses (φ : K →+* F) (q : ℕ)
    (f : ℕ → ℕ) (hf : PolynomiallyBounded f) (c k headerFactor : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ l, n=l+1 →
      let r := stretch b.ρ n
      let R := b.physical.teamsPred n
      let W := b.physical.word n
      let link := b.physical.link n
      let lit := literal s.α n
      let start := CoverScale.initialDepth (Epoch.Cube D) r n
      let V := CoverScale.sites (Epoch.Cube D) start
      let T := epochs s.τ n
      let entries := (epochCopies S)^T*V
      let reserve := SeedPlan.profileReserve r n
      let symbols := alphabet s.α n
      let X := (R+1)*exterior ((s.τ:ℝ)/5) r n
      let cap := declarationCap cube.pred symbols (blocksFor X (cube.h*cube.b) (symbols^(cube.pred+1)))
        cube.b cube.h cube.width
      let lim := f (adviceScale b.σ b.ρ n)
      Nonempty (SeedPlan S n r (start-1) T (width n s.α) headerFactor Q) →
      ∀ {size : ℕ} {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
        {common : CommonField G (φ ∘ cube.table) q l size ord} (chart : AdvisedBranch common)
        [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
        (reader : ChosenReader chart (R+1) r W W W (lim+6)), reader.charge≤c*(lim+1)^k →
        let par := pairedTableParameters (l+1) size
        let scalars := Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width)
        let len := PositiveFields.width reserve cube.pred symbols cap (R+1) (par+scalars) W
        let initial : StartupArena := ⟨R+1,r,lit,link,len,reader.packetBitCount⟩
        let query := Fintype.card (Board.Physical par (lim+6) W (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
        let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
        ∀ (desc U degree field live p d depth chunks : ℕ),
          let ceiling := geometryGateCeiling U degree r n
          let dir := freeDirectory R r lit link V (blockWidth (r*n) V) entries desc
          let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start T)
          let cables := (boundary S start T).edges+4*((R+1)*V)
          let ordinary := signedGridOutputCount cables cells entries live 37 (Total p d)
          let outputs := ordinary+(2^depth+2^depth)
          let dest := Allocation.dest (initial.next+7*dir.candidates) reserve ceiling outputs field
          let ctl := controlsBase dest cables cells entries live
          let startWords := Retained.packetBase dest cables cells entries live 37
          let dirs := GeometryDirectories.published startWords p d (cells+1) chunks ctl (Total p d) depth
          let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling outputs field dirs
          ∀ {Input History Port : Type} [Fintype Input] [Fintype History] [Fintype Port] {active : ℕ}
            (hist : Frame (Input ⊕ History) (Port ⊕ Unit)) (order : History ≃ Fin active) (fit : active ≤ reserve)
            (emit : Frame ((Input ⊕ Fin reserve) ⊕ Port) (Fin outputs × Fin field)) (x : Input → Bool),
            1 ≤ field → NativeGeometryReceipt U degree n r W (R+1) V entries hist order fit emit x →
            task.FinishAddresses initial ctl reserve cube.pred symbols cap W W query guesses reader.gates := by
  obtain ⟨_,_,calibrated⟩ := b.eventually_frozen_signed_task cube φ q f hf c k headerFactor
  filter_upwards [calibrated] with n selected
  intro l index r R W link lit start V T entries reserve symbols X cap lim seed size ord common chart _ _
    reader charged par scalars len initial query guesses desc U degree field live p d depth chunks
    ceiling dir cells cables ordinary outputs dest ctl startWords dirs task Input History Port _ _ _ active
    hist order fit emit x fieldPos receipt
  have outputRoom : GeometryAdviceRate.packetWords ceiling reserve outputs field*W ≤ r*width n (95/100:ℝ) :=
    (Nat.le_add_left ..).trans receipt.2.2.2
  have measured := selected l index seed chart reader charged desc ceiling outputs field dirs fieldPos outputRoom
  have endFit : task.endAddress W query guesses reader.gates < 2^W := measured.2.1
  have bounds := task.finish_word_room endFit
  obtain ⟨place,sortBound,ctlBound⟩ := Retained.signed_finish_directories task initial dir.candidates
    reserve ceiling entries live p d depth field W chunks rfl rfl rfl le_rfl
  have fromFresh : initial.next+7*dir.candidates ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have controlAbove : initial.next ≤ ctl := ((Nat.le_add_right ..).trans fromFresh).trans
    (by dsimp only [ctl,controlsBase,bases]; omega)
  have geometryAbove : ctl ≤ task.p.sorted := by
    change ctl ≤ (ctl+37)+(2^p+2^p)
    exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  exact ⟨endFit,measured.2.2.1,rfl,le_rfl,bounds.1,bounds.2.1,bounds.2.2.1,
    place,sortBound,ctlBound,rfl,rfl,rfl,
    fun e => (Fintype.equivFin (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width) (.inr e)).isLt,
    controlAbove,controlAbove.trans geometryAbove⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedVisitTail

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three actual terminal visits of a fully reconstructed report execution -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyCellReports

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {World Team : Type*} (pub : World → Team → Arg → Word w)
    (mac : World → Team → TeamOpcode.Macros w 8) (reg : World → Team → Bank w) (mem : World → Team → Memory w)

set_option maxHeartbeats 500000 in
/-- A joint preparation matching the actual scheduled replay has the three
same terminal cuts as its owned scanner on each receiving team. Equality of
the entire report proposal includes all proposed digits, before any test of
the private cells. The three returned values live in homogeneous types even
when the start states of their dependent paths differ. -/
theorem returned_report_visits (world : World)
    (scheduleAt : ∀ u, Returns (schedule dim K h) (pub world u) (mac world u) (reg world u) (mem world u))
    (empty : ∀ u, (scheduleAt u).val.1.flatMap TeamRAM.Event.choices=[])
    (routed : ∀ u, Returns route (pub world u) (mac world u) (scheduleAt u).val.2.1 (scheduleAt u).val.2.2)
    (inputs : ∀ u, Returns (signedInputs id (TeamRows.ownedGroups dim b h K s)) (pub world u) (mac world u)
      (routed u).val.2.1 (routed u).val.2.2)
    (full : Σ x : World, ∀ u : Team, Returns
      (prepareExpansion epochPlacement (scheduleGroups dim (selectorWidth dim K h))
        (signedInputs id (TeamRows.ownedGroups dim b h K s)))
      (pub x u) (mac x u) (reg x u) (mem x u))
    (whole : full=⟨world,fun u => (fixedScheduleEquiv id (scheduleAt u) (empty u)) ⟨routed u,inputs u⟩⟩) (u : Team)
    (constant : Returns (CubeConstants.install id) (pub world u) (mac world u) (routed u).val.2.1 (routed u).val.2.2)
    (owned : Returns (TeamRows.ownedGroups dim b h K s) (pub world u) (mac world u) constant.val.2.1 constant.val.2.2)
    (ctl : Returns controls (pub world u) (mac world u) owned.val.2.1 owned.val.2.2)
    (data : LocalReportData (pub world u) (mac world u) owned.val.2.1 owned.val.2.2)
    (bits : ReportAssignments data.cells)
    (localInput : inputs u=(inputCut id (pub world u) (mac world u) constant).symm
      ⟨owned,(fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits⟩) :
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let r := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let a := (arguments_returns (data.argumentsFit ctl bits)).some
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,r.val,a.val) := by
  subst full
  dsimp only
  rw [localInput]
  exact visits_rebuilt_tail id (scheduleAt u) (empty u) (routed u) constant owned ctl data bits

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReportReconstruction

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The physical per-team suffix returned by the joint native report bijection -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- On any simultaneous proposal, the suffix for each team consists of its
selected four control calls, sampled chronological report, and actual fitted
argument return after those same report words. -/
theorem nativeOwnedReportEquiv_rebuilt (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2)
    (a : Subtype pins) (rows : (u : Fin (R+1)) → ReportAssignments (data a u).cells) (u : Fin (R+1)) :
    let physical := owned.symm a.val u
    let ctl := ((controlPaths a.val).returns.mpr a.property).some u
    let d := data a u
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm (rows u)
    let input := (nativeOwnedReportEquiv ar owners decl raw id pub mac reg mem constants owned pins
      controlsAt controlPaths data).symm ⟨a,rows⟩
    input u=(inputCut id (pub u) (mac u) (constants u)).symm ⟨physical,tail⟩ := by
  rfl

/-- Unsorting the declared report rows restores the unique compatible
physical word table and leaves every proposed report on its original team. -/
theorem jointRowReportsEquiv_rebuilt
    (pins : ∀ raw : SharedWords ar decl, Matching ar owners decl raw.val → Prop)
    (layout : ∀ (raw : SharedWords ar decl), Subtype (pins raw) → Fin (R+1) → ReportLayout)
    (cells : ∀ (raw : SharedWords ar decl) (a : Subtype (pins raw)) (u : Fin (R+1)), List (ReportCell (layout raw a u)))
    (pn : PinnedDeclared ar owners decl pins)
    (rows : let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
      (u : Fin (R+1)) → ReportAssignments (cells x.1 x.2 u)) :
    let x := (pinnedMatchingEquiv ar owners decl pins).symm pn
    (jointRowReportsEquiv ar owners decl pins layout cells).symm ⟨pn,rows⟩=⟨x.1,x.2,rows⟩ := by
  rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedProfilePublication

/-! # Signed placement and directory outputs of a particular booted physical pin -/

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
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "B" => a.operands u slot packet
local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation "controlBase" => controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "sc" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation "sw" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation "si" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)

set_option maxRecDepth 5500
set_option maxHeartbeats 2200000

/-- A returned placement followed by the directory writer, at the same pin
and geometry memory. The receipts carry the real routing and label tables. -/
def PublishedPin : Prop :=
    ∃ (epoch : Returns epochPlacement pub mac postPin pinMem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
      (mid lastMem : Memory w),
      let pp := Directory.ISA.placement (readings mid) (loc).raw
      let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
      let rows := dir.directory pp lp
      let lab := LabelIndex.layout a.frame (readings lastMem)
      epoch.val.2.2=mid ∧ published.val.2.2=lastMem ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧ published.val.1.flatMap TeamRAM.Event.choices=[] ∧
      usedPin+traceCost epoch.val.1+traceCost published.val.1 ≤
        profCost+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      lastMem=Directory.ISA.publish mid a.frame a.next rows ∧ (loc).Fits w (readings prePlace) ∧
      (loc).Image (readings prePlace) dir.entries (readings mid) ∧
      ProfileRouteInputs fields f pub (Pins.extendGuess v) lastMem ∧ BootPins pub f packet.extension hdr lastMem ∧
      fields.header.length=(pub 0).val ∧ (∀ count,TablePointers (task.cube.table a.frame count) (readings lastMem)) ∧
      (∃ writer : SlottedWriter task.cube dir pp lp (B).layout pub mid a.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
        writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j))))) ∧
      (∃ (count : lab.cells=task.cube.cells) (ep : Endpoints lab (readings lastMem))
        (edges : N.CrossingEdge cell ↪ Fin lab.cableCount) (del : Fin rows.length ≃ Fin lab.deliveryCount)
        (recv : Fin rows.length → Fin task.cube.cells), (∀ i,(recv i).val=rows[i.val].cell) ∧
        RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables lab (readings lastMem) ep)
          (finCongr count.symm) (edges.sumMap del.toEmbedding)) ∧
      ∃ scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs prePlace,
        scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites

section Physical

variable {R r t link inner n : ℕ} {Edge : Type} {gen : Fragment CellMacro.Generator.IO}
    {G : Wiring R r t d link inner n Edge} {pubs : Fin (R+1) → Arg → Word w}
    {registers : Fin (R+1) → RoutingISA.Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {wire : Exterior R r link → Bool} {teamID : Fin (R+1)}
    (run : BootedPinStart gen G pubs registers args pin wire teamID)
local notation3 (prettyPrint := false) "mac₀" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "lib" => install gen n mac₀
local notation3 (prettyPrint := false) "L₀" => G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "f₀" => G.transferFrame teamID (args teamID).header (args teamID).dst
local notation3 (prettyPrint := false) "F₀" => G.processorFields teamID pin wire (args teamID).ibase (args teamID).hbase (args teamID).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F₀ w
local notation3 (prettyPrint := false) "pubs₀" => pubs teamID
local notation3 (prettyPrint := false) "bank₀" => registers teamID
variable {s k b depth : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (other : Arg → Word w) (old : Fin 81 → Word w) (extent raw team subtotalWidth fresh reserve gates outputs width off ell : ℕ)
    (A : AdviceLayout) (guess : Fin (G.pinLayout teamID (args teamID).ibase (args teamID).hbase (args teamID).starbase).guessWidth → Bool)
include net ids wireFit liveWidth in
/-- The concrete boot dictionary authenticates the pin of the geometry
run. All 28 emitted signed controls are available on that same memory. -/
theorem booted_profile_publication {o time : ℕ} {words : Fin o → ℕ}
    (paths : ProfilePaths (withStartup pinGeometry) (L₀).guessWidth pubs₀ lib bank₀ initial True time origin words
      (BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀))
    (images : ∀ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2) ∧
        ∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val)
    (pubEq : pubs₀=(B).bank (core (withDemandBase (task.routeBank a.frame other) a.next) origin task.cube.cables task.cube.cells))
    (installed : packet.extension=signedProfileExtension task old dir origin task.cube.cables task.cube.cells
      raw team subtotalWidth fresh reserve gates outputs width off ell)
    (fits : (B).Fits w) (room : task.cube.stop<2^w) (widthOne : 1<2^w) (hk : k≤b) (hw : b≤w)
    (cells : 0<task.cube.cells) (cellsFit : task.cube.cells≤2^w)
    (span : a.next+7*dir.candidates≤origin) (rawRoom : a.next+7*dir.candidates≤task.cube.header.header)
    (dt : dir.teams=a.teams) (dp : dir.processors=a.processors) (dl : dir.literal=a.literal) (ll : dir.link=a.link)
    (fieldsPos : 0<dir.fields) (two : dir.fields≤2) (teamsPos : 0<dir.teams)
    (procs : dir.processors≤dir.sites) (entries : dir.entries≤dir.teams*dir.sites)
    (payload : dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2))
    (bounded : dir.DestinationBounds)
    (localRoom : ∀ c, suppliedSize N cell c+gap+(∑ j,if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride)
    (globalRoom : ∀ c, suppliedSize N cell c+gap+dir.entries*dir.description≤extent)
    (ctrl : controlBase+8<2^w) (wordRoom : Directory.ISA.wordBound (Directory.ISA.placementBound dir (loc).raw (tabs).livePairs extent)<2^w)
    (dst : (f₀).dst=a.broadcastBase) (length : hdr.length=a.header) (gap₀ : task.controls 8=gap) :
    ∃ ret : Returns (withStartup pinGeometry) pubs₀ lib bank₀ initial,
      ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn guess ∧ traceCost ret.val.1≤time ∧
      BootResidence (F:=fields) a u slot packet f₀ A pubs₀ lib hdr initial bank₀ guess ret.val.2.2 ∧
      (∀ i : Fin 28, readings ret.val.2.2 (controlBase+i.val)=task.controls i.val) ∧
      PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ hdr fields pubs₀ lib
        guess (run.pins guess).val.2.1 (run.pins guess).val.2.2 ret.val.2.1 ret.val.2.2
        (run.used+traceCost (run.pins guess).val.1) (traceCost ret.val.1) := by
  obtain ⟨profile,eff⟩ := paths.outputs trivial
  let ret := profile guess
  have read := paths.memory ret guess (eff guess).1
  obtain ⟨img,controls⟩ := images ret
  have gapRead := (controls ⟨8,by decide⟩).trans gap₀
  have boot := run.boot
  rw [siteLibrary_installed gen n] at boot
  refine ⟨ret,(eff guess).1,(eff guess).2.1,read,controls,?_⟩
  exact signed_profile_publication task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    a u slot packet other old origin gap extent raw team subtotalWidth fresh reserve gates outputs width off ell
    boot run.stable run.positive run.pins (fun v => (run.outputs v).1) profile (fun v => (eff v).1) guess
    pubEq installed fits room widthOne hk hw cells cellsFit span rawRoom dt dp dl ll fieldsPos two teamsPos procs
    entries payload bounded localRoom globalRoom ctrl wordRoom dst length fields read img gapRead

end Physical
end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
