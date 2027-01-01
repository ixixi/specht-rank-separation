module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0514B
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0560
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0539B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedVisitFinish

/-! # Actual finish receipts and clocks after the full supported pre-call program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.Evaluator.ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team : Fin a.cube.teams) (offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team.val demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team.val head offsets ctl live ports

/-- From the original owned packet and actually returned pin/route/report/task
instructions, construct the receipt and uniform finish charge at each subsequent
private-call return. Guesses from the report tape may be arbitrary. -/
theorem finish_on_supported_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placedSide : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placedSide geom extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : l.parameters=a.p.parameters ∧ l.gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<l.gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2) :
    let reports := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    ∃ rows : Fin a.cube.teams → Fin a.dim → ℕ,
    ∃ receipt : FinishInput team rows subt pub mac call.val.2.1 call.val.2.2 fields.tallyWords,
      receipt.post=a.after ∧
      (∀ i<a.after.start, i≠head+35 → receipt.selected i=call.val.2.2 i) ∧
      ∀ pubWords powers units, reports.length*(l.gadgets+l.gadgets*l.countWidth) ≤ pubWords →
        teamWeighted reports ≤ powers → 1 ≤ units →
        (X).frame.count ≤ TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s * units →
        traceCost z.val.1 ≤ cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width*units +
          64*(pubWords+powers+TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s*units)+
          512*(a.cube.teams+1)*(a.dim+1)*(w+1) ∧
        ∀ P L, pubWords≤P → powers≤L → units≤2*L →
          Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P L
            (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s (X).frame.width)
            (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
            pub mac call.val.2.1 call.val.2.2 z) := by
  intro reports
  have generated := prepared_operands_on_visits a team.val offsets ctl live ports owner demand A V seed alloc deck H
    openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi place fit
    pointer controls nc nr cc space placedSide geom extra production
  obtain ⟨ready,words,written⟩ := generated
  have unchanged := CellDispatch.memory_after_owned_calls call.property
  have actual : ReportAllocation a.before a.after banks l reports q := alloc.tape _ _
  have result := localPacketFinish a startup fields pub owner team demand A reports q actual mac call.val.2.1 call.val.2.2
    start count stride zero seed.framePointer.symm layout.1 headEq layout.2 (unchanged.symm ▸ initial)
    (unchanged.symm ▸ ready) (unchanged.symm ▸ words) (by rw [unchanged,←seed.framePointer]; exact written)
    vertices digits ids header position space teamFit subtWidth wpos z
  obtain ⟨receipt,post,_,_,keep,_,cost⟩ := result
  refine ⟨_,receipt,post,keep,?_⟩
  intro pubWords powers units fieldsFit useFit liveUnits verticesFit
  have bound := cost pubWords powers units fieldsFit useFit liveUnits verticesFit
  exact ⟨bound,fun _ _ words slots paid =>
    ⟨⟨_,_,receipt,post,keep,pubWords,powers,units,words,slots,paid,bound⟩⟩⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReportReconstruction

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Chronological rows of the physical source inverse -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


private theorem orderedInverse {I X Y : Type*} {V W : I → Type*} (all : X ≃ Y) (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (sort : Sigma W ≃ Y)
    (decomposed : all=start.trans ((Equiv.sigmaCongrRight localEquiv).trans sort)) (y : Y) (i : I) (w : W i)
    (picked : sort.symm y=⟨i,w⟩) :
    all.symm y=start.symm ⟨i,(localEquiv i).symm w⟩ := by
  subst all
  exact congrArg (fun pair => start.symm ((Equiv.sigmaCongrRight localEquiv).symm pair)) picked

local notation3 (prettyPrint := false) "reportPins" => fun raw : SharedWords ar decl => (B raw).pins
local notation3 (prettyPrint := false) "assignedCharts" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).layout
local notation3 (prettyPrint := false) "assignedCells" => fun (raw : SharedWords ar decl) (c : Subtype (B raw).pins)
  (u : Fin (R+1)) => ((B raw).localRows c u).cells
local notation3 (prettyPrint := false) "allSorted" => jointRowReportsEquiv ar owners decl reportPins assignedCharts assignedCells
local notation3 (prettyPrint := false) "inputsOf(" p ")" => (pinnedMatchingEquiv ar owners decl reportPins).symm p

/-- Taking the inverse at the declared row cut recovers the unique native
word table together with its selected owned and local returns. -/
theorem PreparationFrame.returnEquiv_input (pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins))
    (rs : let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
      (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells) :
    let x := (pinnedMatchingEquiv ar owners decl (fun raw => (B raw).pins)).symm pn
    (F.returnEquiv fixed id owners B).symm ⟨pn,rs⟩ =
      (F.preparedRawEquiv (id:=id) fixed).symm ⟨x.1,(F.reportInputEquiv fixed B x.1).symm ⟨x.2,rs⟩⟩ := by
  have shapeProof := F.returnEquiv_decomposition fixed B
  have sorted := jointRowReportsEquiv_rebuilt ar owners decl reportPins assignedCharts assignedCells pn rs
  with_reducible_and_instances
    have actual := orderedInverse (V:=F.RoutedInputs (id:=id) fixed) (W:=F.LocalSelections fixed B)
      (F.returnEquiv fixed id owners B) (F.preparedRawEquiv (id:=id) fixed) (fun raw => F.reportInputEquiv fixed B raw)
      allSorted shapeProof ⟨pn,rs⟩ (inputsOf(pn)).1 ⟨(inputsOf(pn)).2,rs⟩ sorted
  dsimp only at actual ⊢
  with_reducible_and_instances exact actual

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedReportCutSupport

/-! # Restoring the whole indexed prefix on joint pre-call support -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open TeamContraction TeamContraction.ProcessorSlots CellMacro.Generator BorderVNP.Cube

variable {X : Type} {R n w axes box lanes selectors symbols : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {positive support : X → Prop} (U : {x // positive x} → Fin (R+1) → PinStart gen n w)
    (prepared : ∀ x : {x // positive x}, support x.val ↔ jointSupport id (U x))
    (T : {x // positive x ∧ support x} → Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)


private theorem castPrefix_pair {A B : PinStart gen n w} (h : A=B) (p : A.Prefix id) :
    (⟨B, Equiv.cast (congrArg (fun M : PinStart gen n w => M.Prefix id) h) p⟩ :
      Σ M : PinStart gen n w, M.Prefix id) = ⟨A,p⟩ := by
  subst B
  rfl

/-- The inverse restriction to supported teams recovers the entire indexed
starting machine and prefix, including the native pin return and every visit. -/
theorem positivePrefixes_symm_pair (a : (x : {x // positive x}) × ((u : Fin (R+1)) → (U x u).Prefix id))
    (u : Fin (R+1)) :
    let z := (positivePrefixes U prepared T same).symm a
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U a.1 u,a.2 u⟩ := by
  let x : {x // positive x ∧ support x} := ⟨a.1.val,a.1.property,(prepared a.1).2 (fun v => ⟨a.2 v⟩)⟩
  exact castPrefix_pair (same x u).symm (a.2 u)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (width : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation "Cube" => Physical.Broadcast axes groups cap
local notation "Claim" => (Fin ((R+1)*dim*tally) → Bool)
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable {box lanes selectors symbols : ℕ} {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)

variable {Hist : Type} {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (code : Hist ↪ (Fin reserve → Bool))
    (valid : ∀ (i : Fin d → Bool) (p : PositiveFields reserve axes groups cap (R+1) dim tally),
      ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i p → ∃ q, code q=p.profile)
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth id i ⟨code q,c,claim⟩) ≃
      Σ v : Route q,Report i q v)

local notation3 (prettyPrint := false) "prep" => jointPreparedFields (id := id) (gen := gen) G args live L fixed hw size base fit width U ib hb sb
  pinWidth code valid routed

variable {support : (Exterior R r link → Bool) → Prop}
    (prepared : ∀ x : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext},
      support x.val ↔ PinStart.jointSupport id (U x))
    (T : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext ∧ support ext} →
      Fin (R+1) → PositiveTeam id gen n w)
    (same : ∀ x u, (T x u).start=U ⟨x.val,x.property.1⟩ u)

local notation3 (prettyPrint := false) "decoded" => supportedPreparedFields G args live L fixed hw size base fit width
  U ib hb sb pinWidth code valid routed prepared T same


set_option maxHeartbeats 325000 in
/-- Joining the profile, relay, and proposed header reconstructs the actual
supported team and its entire prefix from the routed decoder, as one
dependent pair. Consequently every intermediate return may be read on it. -/
theorem supportedPreparedFields_symm_pair (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    (⟨(T z.1 u).start,z.2 u⟩ : Σ M : PinStart gen n w, M.Prefix id) = ⟨U ext u,original⟩ :=
  PinStart.positivePrefixes_symm_pair U prepared T same ((prep).symm ⟨i,q,v,c,a⟩) u

open RoutingISA.Evaluator.SignedPrep DiagonalTallyCellReports

set_option maxHeartbeats 400000 in
/-- Restore the fitted reports and the observed argument launcher on the
actual supported positive team's prefix. The layout, source tape and scalar
description are all retained. -/
theorem supportedPreparedFields_reportCut (i : Fin d → Bool) (q : Hist) (v : Route q)
    (c : Claim) (a : Report i q v) (u : Fin (R+1)) {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (cur : ReportCursor) (desc : ℕ) :
    let z := (decoded).symm ⟨i,q,v,c,a⟩
    let seen := (routed i q c).symm ⟨v,a⟩
    let ext := (headers).symm ⟨(⟨code q,seen.1,c⟩ : Fields),seen.2.1⟩
    let original : (U ext u).Prefix id := ⟨_,seen.2.2 u⟩
    Nonempty (ReportArgumentCut ((U ext u).visited original).reports rows cur desc) →
      Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc) := by
  let observation (s : Σ M : PinStart gen n w, M.Prefix id) :=
    Nonempty (ReportArgumentCut (s.1.visited s.2).reports rows cur desc)
  exact (congrArg observation (supportedPreparedFields_symm_pair G args live L fixed hw size base fit width U ib hb sb
    pinWidth code valid routed prepared T same i q v c a u)).mpr


end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReceivedFinish

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The signed tally receipt on the actual owned report tape and final prepared state -/

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (uses : PowerSlot (Fin sa.cube.teams) (Fin sa.p.parameters) B → UseRead)
    (cells : ∀ c : Fin sa.cube.cells, CellRead {v : N.Site // cell v=c} sa.p.report.gadgets)
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

local notation "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local notation "reports" => rc.reportedWithTape stream (fun _ => 0)
local notation "order" => rc.ledgerOrder tags words label team a hosts t
local notation "ordering" => Orders.withNativeVertices tags words label team a t order
local notation "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- On every genuine preparatory path, the selected cube IDs, cell operand count
and prepared arrays come from that return itself. The compact ordinal order
also identifies its report tape with this mathematical path's retained rows. -/
theorem receivedFinish {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (useBit : ∀ i,(uses i).bit=words.localUse (pathEdges slot a) (fun _ port => x port.val) i.1 i.2.1 i.2.2)
    (siteID : ∀ c (v : {v : N.Site // cell v=c}) g,(((cells c).observed v).filterMap Prod.snd).count g.val=
      (counters (tags v.val (pathEdges slot a v.val) (fun port => x port.val))).2 g)
    (source : UseOccurrence cs ≃ {i // routedPowerOwner tags words label team a i=t})
    (align : ∀ a', let i := (source a').val
      occurrencePair cs a'=(i.2.1.val,if (uses i).bit then 2^i.2.2.val else 0))
    (fields : ∀ c,(cells c).directory.reportedCounts=countFields ((reports c).privateWires+(reports c).supplied)
      gadgets (layout).countWidth)
    (digits : ∀ c g j,(reports c).counts g j=(cells c).bank
      ((reports c).privateWires+(reports c).supplied+g.val*(layout).countWidth+j.val))
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width := by
  intro state
  let assigned := cellsOfTape (rc.cells t) ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
  have current : cs=assigned := by
    apply Eq.trans (rc.teamReports_withTape label team a tags words hosts stream (fun _ => 0) t)
    change cellsOfTape (rc.cells t) (tapes t)=_
    rw [tape]
  have allocation : ReportAllocation sa.before sa.after banks layout assigned cursor := alloc.tape _ _
  obtain ⟨selection,supplied,count⟩ := prepared_operands_on_visits sa t.val offsets ctl live ports (Fin.val ∘ team) D data
    V seed alloc deck H openPlace openReady rfl bankStart bankCount bankStride rfl wpos reportDim reportWidth marks
    sortedLo sortedHi ctlLo ctlHi place fit pointer controls nc nr cc endFit placed geom extra production
  change DiagonalTallyMaterialize.supplied _ (cellEnd assigned cursor) (cursor).descriptors (cellOperands assigned cursor) at supplied
  change (_ : Word w).val=(cellOperands assigned cursor).length at count
  rw [← current] at allocation supplied count
  exact preparedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a t order uses cells packets reports A p
    mac state V.arguments.val.2.2 allocation bankStart bankCount bankStride frame parsed selection supplied count codes vertexCap
    digitsFit headerSize position endFit teamsFit widthFit wpos useBit siteID source align fields digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalPrefixRegistration

/-! # Applying an issued prefix on the positive run that owns its first-stage state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA

/-- The issued local continuation has been built on a particular physical
ownership return. It may now be read on the original processor that reaches
that same public register bank, event sequence and memory. -/
structure RegisteredOriginalPrefix {w : ℕ}
    (active issued : (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w) (result : Prop) : Prop where
  /-- Read the prepared result on the named original prefix once the decoder
      has identified its complete return with the issued one. -/
  atSource : active=issued → result

end TeamContraction

end BorderVNP
end Computability
end OAI

end
