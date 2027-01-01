module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0563B
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0503
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0482B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedOriginalVisits

/-! # Original cell numbers are independent of every guessed report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports

/-- Recover the physical original-cell occurrence from its semantic row number. -/
theorem SameReportCells.originalVisit {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (number : ℕ) (found : ∃ d∈ds, d.number=number) :
    ∃ c∈cs, number=c.number := by
  have stored : number∈ds.map ReportCell.number := List.mem_map.mpr found
  rw [←same.numbers] at stored
  obtain ⟨c,hc,equal⟩ := List.mem_map.mp stored
  exact ⟨c,hc,equal.symm⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourcePhysicalReportCursor

/-! # The physical starting cursor of a recovered signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation SignedTaskArena
open FiniteEvaluator TeamContraction.JointHeader

variable {w team offsets ctl live ports bundles b reserve axes groups cap width raw : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- A local builder that prepares a source report on the attained memory
necessarily uses the physical descriptor, packed-operand and reference bases.
The report layout may be related to the selected one by equality of its
frame and control addresses alone. -/
theorem physical_report_cursor (opened : Returns controls pub mac bank entry)
    (seed : PreparedReportInput pub opened.val.2.2 cs cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    cur=sa.after.reportCursor := by
  have image := ((OpenSuffix.run H ready).sound opened.property).2
  have high := sa.open_table_order.1
  have held (x : ℕ) (bound : x<sa.cube.cellBank) (unchanged : x≠frame+90) :
      readings opened.val.2.2 x=readings entry x :=
    (congrFun image x).trans (sa.open_image_low owner header placement x bound unchanged)
  obtain ⟨_,_,_,_,ds,_,_,_,_,_,pk,refs,_⟩ := seed.seeded
  have atFrame : l.frame=frame := seed.framePointer.symm
  rw [atFrame] at ds
  rw [controlAt] at pk refs
  have descriptor : cur.descriptors=sa.after.descriptors :=
    ds.symm.trans ((held _ (by omega) (by omega)).trans copied.seed.words.1)
  have packed : cur.packed=sa.after.packed :=
    pk.symm.trans ((held _ (by omega) (by omega)).trans (words 25))
  have references : cur.refs=sa.after.refs :=
    refs.symm.trans ((held _ (by omega) (by omega)).trans (words 26))
  have zero := seed.first
  cases cur
  simp_all only [AfterTasks.reportCursor]

/-- On the recovered execution the report tape is the exact chosen source
tape, with the startup cursor used by the final operand ledger. -/
theorem ReportArgumentCut.physical_tape (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    ∃ seed : PreparedReportInput pub opened.val.2.2 cs sa.after.reportCursor description,
      (reportAssignmentEquiv cs).symm src=(reportReturnEquiv seed mac opened.val.2.1).symm report := by
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish controlAt words
  exact ⟨cut.seed,cut.chosen⟩

/-- Both programs on the attained cut use the cursor of the selected post arena. -/
theorem ReportArgumentCut.atPhysicalCursor (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa p pub raw team entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (controlAt : l.control=ctl) (words : ∀ i : Fin 37, readings entry (ctl+i.val)=sa.controls i.val) :
    Nonempty (ReportArgumentCut report src sa.after.reportCursor description) := by
  obtain ⟨seed,chosen⟩ := cut.physical_tape sa owner header opened report copied ready placement start finish controlAt words
  exact ⟨⟨seed,chosen,cut.argument⟩⟩

/-- Recover both the selected allocator's cursor and its fragment header
from the boot words of the original physical writer. The physical scanner
identifies even the control pointer of the source layout on this execution. -/
theorem ReportArgumentCut.allocator_and_fragment (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {src : ReportAssignments cs} (cut : ReportArgumentCut report src cur description)
    {p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width} (copied : HeaderSeed sa p pub raw team entry)
    {initial written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (placement : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (start : frame+112 ≤ ctl) (finish : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial) (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl l cs sa.after.reportCursor)
    (bankStart : bl.bankStart=sa.cube.cellBank) :
    ∃ realCut : ReportArgumentCut report src sa.after.reportCursor description, realCut.argument=cut.argument ∧
      let data := readings report.val.2.2
      (FragmentRows.Layout.fromFrame frame data).Fits w data ∧ data (frame+92)=ctl ∧
        (∀ j : Fin 37, data (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame frame data).host.count=sa.cube.cables ∧
          data (frame+9) ≤ sa.cube.maxRows ∧ data (frame+11)=sa.cube.cells := by
  have bound := keep.primary
  have access := ((OpenSuffix.run H ready).sound opened.property).2
  have low := sa.open_table_order.1
  have before : frame+92 < sa.cube.header.header := by omega
  have control : l.control=ctl := by
    have atFrame := cut.seed.framePointer
    have rd := cut.seed.seeded.1
    rw [←atFrame] at rd
    exact rd.symm.trans ((congrFun access _).trans ((sa.open_image_low owner header placement _ (before.trans_le low)
      (by omega)).trans ((keep.lower _ before (by omega) (by omega)).trans fields.controlWord)))
  have loaded (i : Fin 37) : readings entry (ctl+i.val)=sa.controls i.val := by
    have := i.isLt
    exact (keep.geometry start (ctl+i.val) (by omega) (by omega)).trans (words i)
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied ready placement start finish control loaded
  exact ⟨cut,rfl,cut.header_from_profile sa owner header opened report keep ready placement alloc bankStart start finish fields words entries cells⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportDirectoryAllocation

/-! # The chosen frozen report allocation for one local opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local notation3 (prettyPrint := false) "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local notation3 (prettyPrint := false) "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)

/-- The frozen task has exactly the original tile roster, magnitude-bit
width and hidden leaf/copy cardinality used in the local allocation. -/
theorem JointSchedule.frozenReportAllocation_shape
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α) :
    (task).p.report = reportBounds (task).cube (leaves*GridHosts.tileCount axes depth)
        (seedSiteCapacity (k+1) r axes depth) (task).p.parameters digits (task).p.report.gadgets w ∧
      leaves*copies=(task).cube.teams := by
  have shape := (b.frozenSignedTask_reports cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs).2.2.2.1
  rw [←length,chart,Nat.add_sub_cancel,←history,←seedPortCount (D:=D) depth] at shape
  refine ⟨shape,?_⟩
  have actual := (b.sizes (Nat.succ_pos k)).1
  change b.physical.teamsPred (k+1)+1=TeamScales.width (k+1) sc.α*(epochCopies S)^epochs sc.τ (k+1) at actual
  rw [history,copyCount,mul_comm]
  exact actual.symm

/-- Allocate the actual compact report rows from one returned native
opening. The team embedding and grammar numbering are those of the frozen
seed plan; the private bank contents can be arbitrary. -/
theorem JointSchedule.frozenReportDirectory_allocation
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copyCount : copies=TeamScales.width (k+1) sc.α)
    (home : Fin J → Fin (task).cube.cells) (axis : Fin ((task).cube.n+1)) (owned : ℕ → ℕ)
    (counts : ℕ → Fin (task).p.report.gadgets → Fin (task).p.report.countWidth → Bool)
    (room : (task).OpenRoom frame offsets ctl live nports J (2^bitWidth) w)
    (place : OpenSuffix.Placement ((task).openInputs team frame offsets ctl live nports J bitWidth home
      (ReportBundle.header ∘ source)) (task).cube (task).before frame owned)
    {wp wd X P L reader : ℕ} (windows : (task).FinishWindows r w wp wd digits X P L reader)
    (supplied : ∀ c : Fin (task).cube.cells, owned (offsets+2*(task).cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5)) :
    let directory := (task).bundleLayout frame ctl J
    let rows := (task).controlRows team frame offsets ctl live nports
    let rep := reportLayout (task).before (task).after frame ctl (task).p.parameters (task).p.siteWidth (task).p.bodyCap (task).cube.stop
    let opened := grouped directory home source (OpenSuffix.hostImage frame owned)
    let original := directoryCells directory rows rep home source opened counts
    ReportAllocation (task).before (task).after ((task).cube.cellWriter frame ctl axis) rep original (task).after.reportCursor := by
  have shapes := b.frozenReportAllocation_shape (size:=size) cube initial dir headerFactor profile ceiling outputs field dirs
    length chart history copyCount
  let teamNumbers := (finProdFinEquiv.trans (finCongr shapes.2)).toEmbedding
  let params := (ParseTable.numberedLabelEquiv (ParseTable.pairedNumbering (k+1)) k size).toEmbedding
  have hr : 1≤r := by rw [length]; exact stretch_one b.ρ (k+1)
  have stride : 3*(r*(k+1))^2+1 ≤ (task).cube.cellStride := by rw [length]; rfl
  exact W.localDirectory_allocation position origin code sites edges ports channels groups slot base bank
    task home teamNumbers params axis owned counts room place shapes.1 windows hr stride supplied

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalReportPreparation

/-! # Entering the native report traversal on one original control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyCellReports ReportDirectory DiagonalTallyAllocation
open Evaluator FiniteEvaluator Packing.BottomReports DiagonalResidueRAM TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

variable (task : Layout) {w team frame offsets ctl live ports bundles b : ℕ}
    (home : Fin bundles → Fin task.cube.cells) (payload : Fin bundles → ReportBundle)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs : Bank w} {mem : Memory w}

local notation3 (prettyPrint := false) "rep" => reportLayout task.before task.after frame ctl
  task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "file" => task.bundleLayout frame ctl bundles
local notation3 (prettyPrint := false) "rows" => task.controlRows team frame offsets ctl live ports
local notation3 (prettyPrint := false) "prog" => task.openInputs team frame offsets ctl live ports bundles b home
  (ReportBundle.header ∘ payload)
local notation3 (prettyPrint := false) "host" => OpenSuffix.hostImage frame (readings mem)
local notation3 (prettyPrint := false) "cs" => directoryCells file rows rep home payload (grouped file home payload host) digits

/-- The executable report's input follows from its original allocated directory,
the retained private literals and the returned host/group/control publication.
The verification of this state precedes every submitted sparse call. -/
theorem Layout.preparedOriginalReportOnReturn (axis : Fin (task.cube.n+1)) (description : ℕ)
    (r : Returns SignedPrep.controls pub mac regs mem)
    {profile : ℕ → ℕ} {supplied : Fin task.cube.cells → ℕ}
    (control : FrozenControlEntry task prog frame (pub 0).val ctl offsets w supplied profile (readings mem))
    (room : task.OpenRoom frame offsets ctl live ports bundles (2^b) w)
    {reserve axes symbols cap width raw : ℕ} {fields : PositiveFields reserve axes symbols cap task.cube.teams task.dim width}
    (header : HeaderSeed task fields pub raw team mem)
    (owner : Fin task.cube.header.d → ℕ) (demand : ℕ)
    (data : Data task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.K task.cube.s)
    (deck : CubePacket.WordPrepared (gadgetLookup task pub owner team demand data) task.id pub mem)
    (allocated : ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep cs task.after.reportCursor)
    (literals : ∀ j,(∃ c∈cs,(home j).val=c.number) →
      (payload j).delivered rep description host ∧ (payload j).SiteRoom rep w description)
    (intervals : SiteIntervals cs description task.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : task.p.siteWidth≤w) (sourceFit : task.p.siteWidth+task.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : task.endAddress w u v k<2^w) :
    PreparedReportInput pub r.val.2.2 cs task.after.reportCursor description := by
  have returned := (OpenSuffix.control_return_facts prog control.ready r).2.2.2
  rw [control.frame] at returned
  have inputs := task.signedReportWords control.frame header deck rfl
  have apart := control.frameEnd
  obtain ⟨seed,settings⟩ := task.signedReportSeed home payload control.placement room control.controlWord inputs control.controls
  have ctrlTop := room.controlEnd.trans task.open_table_order.1
  have space : task.after.fresh<2^w ∧ task.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  exact preparedInput_owned (description:=description) (pub:=pub) (m:=r.val.2.2) (l:=rep)
    (pre:=task.before) (post:=task.after) (banks:=task.cube.cellWriter frame ctl axis) (q:=task.after.reportCursor)
    file rows home payload host digits (task.signedReportBindings room) control.frame
    seed (room.controls_fit team) settings (by change ctl+28≤task.cube.cellBank; omega)
    (.inr (by change frame+96≤ctl; omega)) literals widthFit space.2 sourceFit space.1
    allocated intervals privateFit returned

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedOwnerTable

/-! # The real call owner table after the emitted sparse and typed arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open CellDispatch ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- All global owners selected by the physical scanner survive the genuine fragment, supplemental,
compressed and typed task writers. The intermediate owner table and the produced roster use the
same chronological fragment return for the very same prefix. -/
theorem Visits.ownerTable_after_emission {teams : ℕ} (who : Fin a.cube.cells → Fin teams)
    (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    e.output=parts.1.val.2.2 → ∀ (packet : SparseCallInput pub parts.2.1.val.2.2),
      ProducedRoster a cols (readings e.output) placed geom extra packet →
      OwnerTable pub (visitsEquiv id pub mac s m V).val.2.2 ⟨team,a.before.limit,a.cube.cells⟩
        (PositiveTeam.ownerWord who) := by
  intro parts banked packet produced
  have observed := V.owners_at_emission a owner header axis room position ready seed alloc e ptr (PositiveTeam.ownerWord who)
    (fun c => (source c).trans (by simp only [PositiveTeam.ownerWord, dite_eq_left c.isLt]))
  rw [banked] at observed produced
  have roster := ownerTable_on_arguments V.arguments (cols) a ctl placed geom extra packet rfl
    produced.fields produced.room produced.span produced.frameLow.1 produced.frameLow.2
    produced.callsHigh.1 produced.callsHigh.2 produced.merge produced.count produced.layout
    produced.globals produced.widths produced.early rfl le_rfl
  rw [visitsEquiv_outState id pub mac V]
  exact ⟨roster.frame,fun i hi => (roster.atRow i hi).trans (observed ⟨i,hi⟩)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
