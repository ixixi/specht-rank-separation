module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0554B
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0555B
public import OAI.Computability.BorderVNP.PlaneProof.S0541B
public import OAI.Computability.BorderVNP.PlaneProof.S0430B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReportFragmentHeader

/-! # The occupied fragment frame on the signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports ScheduleClock
open SignedTaskArena

variable {w team offsets ctl live ports bundles b description : ℕ} (sa : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin sa.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {initial written : ℕ → ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "H" => sa.openInputs team (pub 0).val offsets ctl live ports bundles b owner header

/-- The signed report changes its descriptor counter and cell banks. The
fragment launcher reads its five header fields and all thirty-seven controls
from the original fitted public profile. -/
theorem ReportArgumentCut.header_from_profile {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {banks : CellBanks.Layout} {src : ReportAssignments cs}
    (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (cut : ReportArgumentCut report src q description)
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w)
    (position : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (allocation : ReportAllocation sa.before sa.after banks l cs q) (start : banks.bankStart=sa.cube.cellBank)
    (before : frame+112 ≤ ctl) (last : ctl+37 ≤ sa.cube.header.header)
    (fields : sa.OpenFields team frame offsets ctl live ports bundles initial)
    (words : ∀ i : Fin 37, initial (ctl+i.val)=sa.controls i.val)
    (entries : initial (frame+9) ≤ sa.cube.maxRows) (cells : initial (frame+11)=sa.cube.cells) :
    let raw := readings report.val.2.2
    (FragmentRows.Layout.fromFrame frame raw).Fits w raw ∧ raw (frame+92)=ctl ∧
      (∀ i : Fin 37, raw (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame frame raw).host.count=sa.cube.cables ∧
      raw (frame+9) ≤ sa.cube.maxRows ∧ raw (frame+11)=sa.cube.cells := by
  intro raw
  have openImage := ((OpenSuffix.run H ready).sound opened.property).2
  have frameID : l.frame=frame := cut.seed.framePointer.symm
  have read (x : ℕ) (low : x<sa.cube.header.header) (n13 : x≠frame+13) (n35 : x≠frame+35)
      (n46 : x≠frame+46) (n90 : x≠frame+90) : raw x=initial x := by
    have small := low.trans_le sa.open_table_order.1
    have stayed := report_return_before_cells cut.seed allocation report (x:=x) (start ▸ small) (frameID ▸ n35)
    exact (congrArg Fin.val stayed).trans ((congrFun openImage x).trans
      ((sa.open_image_low owner header position x small n90).trans (keep.lower x low n13 n46)))
  have primary := keep.primary
  refine ⟨cut.fragment_fit, (read (frame+92) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.controlWord,
    fun i => ?_,(read (frame+7) (by omega) (by omega) (by omega) (by omega) (by omega)).trans fields.cables,
    (read (frame+9) (by omega) (by omega) (by omega) (by omega) (by omega)).trans_le entries,
    (read (frame+11) (by omega) (by omega) (by omega) (by omega) (by omega)).trans cells⟩
  have := i.isLt
  exact (read (ctl+i.val) (by omega) (by omega) (by omega) (by omega) (by omega)).trans (words i)

/-- The two remaining fragment-row header fields come from the literal
published sparse-directory length and the geometry header on this boot. -/
theorem published_fragment_counts {axis : Fin (sa.cube.n+1)} {R origin raw : ℕ}
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (placed : Memory w)
    (base : ℕ) {input output : ℕ → ℕ}
    (entry : NativeEntry sa.cube base ctl axis R input
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))) output)
    (primary : base+112 ≤ sa.cube.header.header)
    (hdr : Packing.RoutingOutputs.Header base origin sa.cube.cables sa.cube.cells dir.entries
      (readings (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp))))
    (capacity : (dir.directory pp lp).length ≤ sa.cube.maxRows) :
    output (base+9) ≤ sa.cube.maxRows ∧ output (base+11)=sa.cube.cells := by
  have count := entry.low (base+9) (by omega)
  have cells := entry.low (base+11) (by omega)
  refine ⟨count.trans_le ?_,cells.trans hdr.cells⟩
  change (Packing.Directory.ISA.publish placed base raw (dir.directory pp lp) (base+9)).val ≤ _
  rw [Packing.Directory.ISA.publish,Function.update_self]
  exact (Nat.mod_le ..).trans capacity

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBareFragmentRoom

/-! # The fragment input before a signed argument return exists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube FiniteEvaluator CellMacro.Generator DiagonalTallyAllocation DiagonalTallyCellReports
open Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs GeometryAdvice
open DiagonalTallyPacketEmit

variable {R w n s np bits lenBits cellBits dim : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ}
    (a : SignedTaskArena.Layout)
    (pub : Arg → Word w) {mac : TeamOpcode.Macros w 8} {bank : Bank w} {before : Memory w} (u : Fin (R+1))
    (opened : Returns Evaluator.SignedPrep.controls pub mac bank before)
    (reported : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (N : Network dim P sizes) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields s a.cube.cables np a.cube.cells cellBits lenBits bits σ) {x : σ → Bool}
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (start prof gates words width tail : ℕ)
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "first" => start+7*dir.candidates
local notation3 (prettyPrint := false) "origin" => Allocation.dest (start+7*dir.candidates) prof gates words width
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
local notation3 (prettyPrint := false) "ctl" => controlsBase origin a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "out" => readings reported.val.2.2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
/-- Starting with the published geometry and the actual opened control
directory, every returned signed report fits the fragment RAM. The number
of raw deliveries is exactly the length of the compacted public directory. -/
theorem Layout.signed_fragment_room {geom placed : Memory w} {written input : ℕ → ℕ} {gap : ℕ}
    {original : Fin dir.entries → N.Site} {live : Fin (dir.teams*dir.sites) → P}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    {description bankBits : ℕ} (owner : Fin dir.entries → Fin a.cube.cells)
    (hdr : Fin dir.entries → BottomReports.BundleHeader)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (image : Image F (siteID ∘ original) (portID ∘ live) x origin (readings geom))
    (place : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings geom) dir.entries (readings placed))
    {readerIn readerGuess readerGates : ℕ} (high : a.endAddress w readerIn readerGuess readerGates < 2^w)
    (reserve : a.cube.header.header=Allocation.stop first prof gates words width w)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells dir.entries (dir.teams*dir.sites)+
      ((a.cube.cells+(dir.entries+a.cube.cells))+(37+tail))) ≤ words)
    (base : head+112 ≤ start) (rawAt : readings placed (head+8)=start)
    (capacity : (rows).length+a.cube.header.d.choose 2 ≤ a.cube.maxRows)
    (wordsAt : ∀ i : Fin 37, written (ctl+i.val)=a.controls i.val)
    (axis : Fin (a.cube.n+1)) :
    let initial := readings (Directory.ISA.publish placed head start rows)
    let opens := a.openInputs u.val head (tables).ends ctl (tables).livePairs (dir.teams*dir.sites) dir.entries bankBits owner hdr
    Header head origin a.cube.cables a.cube.cells dir.entries initial →
    initial (head+92)=ctl → initial (head+72)=a.cube.hostDirectory →
    LabelIndex.Endpoints (LabelIndex.layout head initial) initial →
    NativeEntry a.cube head ctl axis R input initial written →
    CubeAllocation.HostRetention a.cube head initial written (readings before) →
    OpenSuffix.Ready opens head (readings before) w →
    OpenSuffix.Placement opens a.cube a.before head (readings before) →
    PreparedReportInput pub opened.val.2.2 cs q description →
    ReportAllocation a.before a.after banks l cs q → banks.bankStart=a.cube.cellBank →
    ∃ fr : FragmentDirectoryInput pub reported.val.2.2,
      (FragmentRows.Layout.fromFrame head out).Fits w out ∧ fr.layout.count=(rows).length ∧
      fr.bucket=a.fragments.bucket (fr.layout.stream out).length ∧ a.fragments.cells=fr.layout.cells ∧
      fr.layout.host.count=a.cube.cables ∧ fr.control=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=a.controls i.val) ∧
      FragmentRows.SparseGeometry a fr.layout (tables).ends ctl := by
  intro initial opens header control host endpoints entry keep ready position seed alloc bank
  have retained := a.signed_report_words owner hdr opened reported seed keep ready position alloc bank
  obtain ⟨fr,bucket,cells,cables,_,pointer,controls,geometry⟩ := retained.fragment_input
    pub reported.val.2.2 a N cell aux siteID edgeID portID F dir pp lp start prof gates words width tail
    rep codes fieldFit stride image place high reserve complete base rawAt capacity wordsAt axis header control host endpoints entry
  have limit := (FragmentRows.fragment_limit_le a w readerIn readerGuess readerGates).trans_lt high
  have last := (FragmentRows.arena_order a).2.2.2
  exact ⟨fr,fr.loaded ▸ fr.fit,(show fr.layout.count=(rows).length by rw [fr.loaded]; exact retained.compacted_count (by omega)),bucket,cells,cables,pointer,controls,geometry⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOneTeamOpenedReports

/-! # A single local opened report and the original source state it represents -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator Evaluator.SignedPrep
open Packing Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open scoped Classical

variable {R J : ℕ} (t : Layout) (u : Fin (R+1)) (frame origin ports : ℕ)
    (home : Fin J → Fin t.cube.cells) (header : Fin J → BundleHeader)
    (body factors : Fin J → List CellSparse.Factor) (who supply wire : ℕ → ℕ) (w : ℕ)
local notation "table" => bases origin t.cube.cables t.cube.cells J
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells J ports
local notation "rep" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "directory" => t.bundleLayout frame ctl J
local notation "rows" => t.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation3 (prettyPrint := false) "packet" bits => fun j : Fin J => physicalBundle (header j) (body j) (factors j) (bits j)

/-- The single team's native state from writer entry through its directory
opening. The owner and width fields identify its actual published columns. -/
structure SingleOpenedReport where
  /-- Depth of the padded original bundle directory. -/
  bits : ℕ
  /-- Memory used to decode the receiving owner of each physical cell. -/
  input : ℕ → ℕ
  /-- Memory after publishing the geometry and the two per-cell width columns. -/
  published : ℕ → ℕ
  /-- Entry-writer memory whose retained tables are available to the owning team. -/
  written : ℕ → ℕ
  /-- Memory returned by this team’s owned traversal. -/
  owned : ℕ → ℕ
  /-- Coordinate of the cube declaration recovered by this team. -/
  axis : Fin (t.cube.n+1)
  /-- Bits read at each original bundle’s local input bank. -/
  bank : Fin J → ℕ → Bool
  /-- Count digits assigned to the native rows in global cell order. -/
  counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool
  entry : NativeEntry t.cube frame ctl axis R input published written
  keep : CubeAllocation.HostRetention t.cube frame published written owned
  placement : OpenSuffix.Placement
    (t.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports J bits home (ReportBundle.header ∘ (packet bank)))
    t.cube t.before frame owned
  room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports J (2^bits) w
  selected : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val
  widths : ∀ c : Fin t.cube.cells, published ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
    published ((table).livePairs+2*ports+c.val)=wire c.val

variable {t u frame origin ports home header body factors who supply wire w}
    (o : SingleOpenedReport (R:=R) (J:=J) t u frame origin ports home header body factors who supply wire w)

/-- The installed local list comes from the actual post-open bank and stable
source ordering. Its digits and sampled bundle bank are those of this team. -/
noncomputable def SingleOpenedReport.cells : List (ReportCell rep) :=
  directoryCells directory rows rep home (packet o.bank)
    (grouped directory home (packet o.bank) (OpenSuffix.hostImage frame o.owned)) o.counts

/-- Clearing report choices yields the canonical source cells at the same
owner, bank and two physical packet widths. -/
theorem SingleOpenedReport.same_source :
    SameReportCells o.cells (sourceCells rep home (packet (fun _ _ => false)) u.val who
      (fun c => t.cube.cellBank+c*t.cube.cellStride) supply wire (fun _ _ _ => false)) :=
  t.signedReport_sourceCells u o.axis home header body factors o.bank o.input o.published o.written o.owned
    o.entry o.keep o.placement o.room who supply wire o.selected o.widths o.counts

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalReportAllocation

/-! # Allocating a returning team's own original report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA
open SignedTaskArena FiniteEvaluator ReportDirectory Packing.BundleDirectory
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical BigOperators

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves copies : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin s) (edges : (W.routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa)
    (slot base : Fin N → ℕ) (bank : Fin N → ℕ → Bool)
    (task : SignedTaskArena.Layout) (home : Fin N → Fin task.cube.cells)
    (teamNumbers : Fin leaves × Fin copies ↪ Fin task.cube.teams)
    (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin task.p.parameters)
    {frame ctl team offsets live nports b w : ℕ}

local notation3 (prettyPrint := false) "src" => W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups slot base bank
local notation3 (prettyPrint := false) "prog" => task.openInputs team frame offsets ctl live nports N b home (ReportBundle.header ∘ src)
local notation3 (prettyPrint := false) "dir" => task.bundleLayout frame ctl N
local notation3 (prettyPrint := false) "ctrl" => task.controlRows team frame offsets ctl live nports
local notation3 (prettyPrint := false) "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "reserve" => reportBounds task.cube (leaves*GridHosts.tileCount q depth)
  (seedSiteCapacity n r q depth) task.p.parameters (Nat.clog 2 (r*(2*d.val+1)+1)) task.p.report.gadgets w

include teamNumbers params in
/-- The scanner's original cell list is allocated on the memory of this team's
own opening. Each stable source row comes from its real wired seed. -/
theorem localDirectory_allocation (axis : Fin (task.cube.n+1)) (owned : ℕ → ℕ)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    (room : task.OpenRoom frame offsets ctl live nports N (2^b) w)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (layout : task.p.report=reserve)
    {wp wd X P L reader : ℕ}
    (windows : task.FinishWindows r w wp wd (Nat.clog 2 (r*(2*d.val+1)+1)) X P L reader)
    (rpos : 1≤r) (stride : 3*(r*n)^2+1 ≤ task.cube.cellStride)
    (supplied : ∀ c : Fin task.cube.cells, owned (offsets+2*task.cube.cables+c.val) ≤ TeamScales.width n (1/5)) :
    let initial := grouped dir home src (OpenSuffix.hostImage frame owned)
    let original := directoryCells dir ctrl rep home src initial digits
    ReportAllocation task.before task.after (task.cube.cellWriter frame ctl axis) rep original task.after.reportCursor := by
  have ranges := physicalReportRows_room (copies:=copies) (fun _ : Fin leaves => W) position origin code
    (fun _ => sites) (fun _ => edges) ports channels groups slot base bank task.cube teamNumbers params
    task.p.report.gadgets w home
  have expanded : (∑ j,(src j).useCount) ≤ task.p.report.uses := by
    rw [layout]
    exact ranges.2.2.1
  have word : task.p.report.countWidth=w := congrArg Bounds.countWidth layout
  have uses : task.p.report.uses=task.cube.teams*(task.p.parameters*Nat.clog 2 (r*(2*d.val+1)+1)) :=
    congrArg Bounds.uses layout
  have receive c := windows.reportSupplyStride rpos (Nat.zero_lt_of_lt d.isLt) word uses stride
    src home expanded owned offsets c (supplied c)
  apply task.signedDirectoryAllocation home src place room axis digits receive
  · rw [layout]
    exact ranges.2.2.2
  · rw [layout]
    exact ranges.2.1
  · rw [layout]
    exact ranges.2.2.1

end Packing.DeckGrid.WiredWitness

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing RoutingOutputs DiagonalTallyAllocation

variable (task : Layout) {frame origin ports bundles R b w : ℕ} (u : Fin (R+1))
    (axis : Fin (task.cube.n+1)) (home : Fin bundles → Fin task.cube.cells)
    (payload : Fin bundles → ReportBundle)
local notation "table" => bases origin task.cube.cables task.cube.cells bundles
local notation "ctl" => controlsBase origin task.cube.cables task.cube.cells bundles ports
local notation "rows" => task.controlRows u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
local notation "file" => task.bundleLayout frame ctl bundles
local notation "rep" => reportLayout task.before task.after frame ctl task.p.parameters task.p.siteWidth task.p.bodyCap task.cube.stop
local notation3 (prettyPrint := false) "prog" => task.openInputs u.val frame (Bases.ends table) ctl (Bases.livePairs table) ports
  bundles b home (ReportBundle.header ∘ payload)

/-- The raw directory allocated on the owned return is precisely the
source-cell list submitted to the sparse report scanner on this prefix.
Each cell reads its bank, supplied width and private width from its
actual retained publication. -/
theorem Layout.localDirectory_sourceCells (prof initial written owned : ℕ → ℕ)
    (entry : NativeEntry task.cube frame ctl axis R prof initial written)
    (keep : CubeAllocation.HostRetention task.cube frame initial written owned)
    (place : OpenSuffix.Placement prog task.cube task.before frame owned)
    (room : task.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) ports bundles (2^b) w)
    (after : ℕ → ℕ)
    (assignment : ∀ c : Fin task.cube.cells, (rows).owner after c.val=(task.cube.receivingOwner frame axis R prof c.val).val)
    (digits : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool) :
    let middle := grouped file home payload (OpenSuffix.hostImage frame owned)
    directoryCells file rows rep home payload middle digits =
      sourceCells rep home payload u.val ((rows).owner after)
        (fun c => task.cube.cellBank+c*task.cube.cellStride)
        (fun c => initial ((table).ends+2*task.cube.cables+c))
        (fun c => initial ((table).livePairs+2*ports+c)) digits := by
  intro middle
  apply directoryCells_sourceCells rep file rows home payload middle rfl
  intro c hc
  have words := task.signedReportColumns u axis home payload prof initial written owned entry keep place room ⟨c,hc⟩
  exact ⟨words.1.trans (assignment ⟨c,hc⟩).symm,words.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedEmittedPrivateBudget

/-! # Exact signed call budgets on the true stable fragment rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments
set_option maxRecDepth 9000
set_option maxHeartbeats 1200000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {a : SignedTaskArena.Layout} {T D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout a.cube.cells) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin a.cube.cells → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T)
open VPVNP.BurstRAM TypedTaskBuilder FragmentRows Diagonal.ExternalSew.Fragments

variable {f : FragmentRows.Layout} {mem : Memory w} {fit : f.Fits w (readings mem)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f mem fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
local notation3 (prettyPrint := false) "arena" => a.controlRows team frame offsets ctl live ports
local notation3 (prettyPrint := false) "raw" => readings e.output
local notation3 (prettyPrint := false) "num" => (arena).before raw (arena).cells
local notation3 (prettyPrint := false) "idx" => globalCell (arena).toLayout raw
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
  SparseCell a f mem data i.val)
local notation3 (prettyPrint := false) "source" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets)
  (ctl:=ctl) (live:=live) (ports:=ports) e rows
local notation3 (prettyPrint := false) "wire" => fun v => (cell v).val
local notation3 (prettyPrint := false) "programs" => fun v => (state v).program
local notation3 (prettyPrint := false) "base(" c ")" => FinalCell.countBase N wire programs (c).val
local notation3 (prettyPrint := false) "inputs(" c ")" => FinalCell.cellInput N wire siteID edgeID portID owner programs
  (c).val (layout u).gadgets (layout u).countWidth

include b paid in
/-- Apply the selected private-call schedule to the physical source width,
actual stable nonempty spans, and this proposal's report bytes. The unique
owned-array ordinal gives every globally addressed call its exact cutoff. -/
theorem ReceivedBounds.scheduled_emitted_calls
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (count : num=(R.cells u).length) (order : ∀ i, (rows i).number.val=idx i.val)
    (cellsAt : ∀ i : Fin num, (rows i).number=R.order ⟨u,Fin.cast count i⟩)
    (widths : ∀ i : Fin num, readings mem (f.supplied+(rows i).number.val)=suppliedSize N wire (rows i).number.val)
    (tails : ∀ i : Fin num, (rows i).tail.length=((R.cells u).get (Fin.cast count i)).tailWidth)
    (p : ℕ → CellPacket.Placed Origin) (extra : ℕ → List Record)
    (seen : ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩; let field := (source c.val).field
      SparseExterior.logicalCell (p c.val) (extra c.val) field =
        FinalCell.withWiring (inputs(c) field.values)
          (supplements (base(c)+(layout u).gadgets*(layout u).countWidth) ((origins c).map bundle))) :
    ∀ c < (arena).cells, (arena).owner raw c=(arena).team →
      let field := (source c).field
      let logical := SparseExterior.logicalCell (p c) (extra c) field
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro c hc owned field logical
  let target : Fin a.cube.cells := ⟨c,hc⟩
  obtain ⟨i,number,width,trail,sorted,positive⟩ := e.measuredField rows order target owned
  let j₀ := Fin.cast count i
  have received : R.order ⟨u,j₀⟩=target := (cellsAt i).symm.trans number
  have receivedIndex : (R.order ⟨u,j₀⟩).val=c := congrArg Fin.val received
  have extent : field.width=suppliedSize N wire (R.order ⟨u,j₀⟩).val := by
    rw [received]
    exact width.trans (number ▸ widths i)
  have tail : field.tail.length=((R.cells u).get j₀).tailWidth :=
    (congrArg List.length trail).trans (tails i)
  have actual := seen j₀
  have typed : SparseExterior.logicalCell (p c) (extra c) field =
      FinalCell.withWiring (inputs(R.order ⟨u,j₀⟩) field.values)
        (supplements (base(R.order ⟨u,j₀⟩)+(layout u).gadgets*(layout u).countWidth) ((origins (R.order ⟨u,j₀⟩)).map bundle)) := by
    simpa only [receivedIndex] using actual
  exact b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u j₀
    hn hr hH hm he hw hwn digits size field sorted positive extent tail (p c) (extra c) typed

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
