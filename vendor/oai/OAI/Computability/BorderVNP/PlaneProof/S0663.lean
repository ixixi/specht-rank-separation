module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0655B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0655B
public import OAI.Computability.BorderVNP.PlaneProof.S0645
public import OAI.Computability.BorderVNP.PlaneProof.S0610B
public import OAI.Computability.BorderVNP.PlaneProof.S0656
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0612B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPairedIssuedWindow

/-! # The original schedule and the window on its jointly deployed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

variable {teams n w offsets ctl live ports wp wd B J os' ctl' live' ports' : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A : Type} [Fintype P] [Fintype A]

local notation3 (prettyPrint := false) "old" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J
local notation3 (prettyPrint := false) "new" => EmittedReport b U u q dir os' ctl' live' ports' E I P A wp wd B J

/-- The emitter, patched bank, issued rows and the full native issue record
belong to the initial report, including their dependent indices. -/
structure EmittedReport.OriginalPackets (d : old) (placed : new) : Prop where
  emission : HEq placed.emission d.emission
  patch : HEq placed.patch d.patch
  rows : HEq placed.row d.row
  issued : HEq placed.issued d.issued

/-- Both allocations use the original report return and the same replayed
directory assignment. The executable operands remain those of the original
report through the change of layout and of the three public addresses. -/
def EmittedReport.WindowPair (d : old) (placed : new) (X budget : ℕ) {Z : Type}
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  placed.emission.output=d.emission.output ∧ placed.emission.bank=d.emission.bank ∧
  HEq placed.seed d.seed ∧ HEq placed.launch d.launch ∧ HEq placed.issued.roster d.issued.roster ∧
  ∃ z assigned, observed z assigned ∧
    (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
    ∃ win : placed.Window X budget, win.profile=profile z ∧ win.assigned=assigned ∧ d.OriginalPackets placed

/-- The original report's argument return fits the selected budget. -/
theorem EmittedReport.WindowPair.plannerWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (d.Window X budget) := by
  obtain ⟨_,_,_,⟨win,_⟩,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The jointly deployed report has the same charged argument window. -/
theorem EmittedReport.WindowPair.deployedWindow {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : Nonempty (placed.Window X budget) := by
  obtain ⟨_,_,_,_,win,_⟩ := pair.2.2.2.2.2
  exact ⟨win⟩

/-- The window pair retains the complete named emitter and report inputs. -/
theorem EmittedReport.WindowPair.originalPackets {d : old} {placed : new} {X budget : ℕ} {Z : Type}
    {profile : Z → ℕ → ℕ} {observed : Z → (ℕ → ℕ) → Prop}
    (pair : d.WindowPair placed X budget profile observed) : d.OriginalPackets placed := by
  obtain ⟨_,_,_,_,_,_,_,same⟩ := pair.2.2.2.2.2
  exact same

/-- The charged directory and its observations on a particular emitted bank. -/
def EmittedReport.CandidateWindow (d : old) (X budget : ℕ) {Z : Type}
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop) : Prop :=
  ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned

/-- Supply the registered native charge to the genuine joint report transport,
after identifying the four coordinate fields of the funded source packet. -/
theorem EmittedReport.deploy_issued_packet (d : old) {X budget : ℕ} {Z : Type}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : d.CandidateWindow X budget decl label recv incoming profile observed)
    (move : ∀ {T : Type} (header : T → ℕ → ℕ) (returned : T → (ℕ → ℕ) → Prop),
      d.WindowPair d X budget header returned → (placed : new) ×' d.WindowPair placed X budget header returned) :
    Nonempty ((placed : new) ×' d.WindowPair placed X budget profile observed) := by
  obtain ⟨z,assigned,ran,paid,_⟩ := d.reindex_issued_packet (q:=p) rfl HEq.rfl coordinates profile observed source
  obtain ⟨win,headerAt,assignedAt⟩ := paid
  exact ⟨move profile observed ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,z,assigned,ran,⟨win,headerAt,assignedAt⟩,
    win,headerAt,assignedAt,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩⟩

section Rectangle

variable (dir : Packing.Directory.Layout) (base : ℕ) {before after : SignedTaskArena.Layout × ℕ × ℕ}
local notation3 (prettyPrint := false) "table(" c ")" => Packing.RoutingOutputs.bases base c.2.2 c.2.1 dir.entries
local notation3 (prettyPrint := false) "ctrl(" c ")" =>
  Packing.RoutingOutputs.controlsBase base c.2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "row(" c "," run ")" =>
  EmittedReport c.1 U u run dir (table(c)).ends ctrl(c) (table(c)).livePairs ports E I P A wp wd B J

/-- Deploy the authentic issued window with the true report when both the task
and the physical rectangle feeding its addresses are relabelled. -/
theorem EmittedReport.deploy_issued_rectangle {p₀ : (U u).Prefix before.1.id} {p₁ : (U u).Prefix after.1.id}
    (d : row(before,p₀)) (rect : before=after) (samePrefix : HEq p₀ p₁)
    {X budget : ℕ} {Z : Type} {decl : LengthDeclaration before.1.cube.n before.1.cube.header.d}
    {label : Fin before.1.cube.cells → Cube.Label (before.1.cube.n+1) before.1.cube.header.d}
    {recv : A → Fin before.1.cube.cells} {incoming : A → ℕ}
    (coords : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (charged : d.CandidateWindow X budget decl label recv incoming profile observed) :
    Nonempty ((placed : row(after,p₁)) ×' d.WindowPair placed X budget profile observed) :=
  d.deploy_issued_packet coords profile observed charged (fun headerAt returned starting =>
    EmittedReport.reindexPublication (before:=before) (after:=after) dir base d
      (fun _ _ report => d.WindowPair report X budget headerAt returned) rect p₁ samePrefix starting)

end Rectangle

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReportTaskImage

/-! # The marked source packet consumed by the issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

open GeometryAdvice

/-- Scalar operands and marker bounds of the selected source packet, all
read on its original profile RAM. -/
structure ReportTaskImage (task : SignedTaskArena.Layout) (entries activePorts base origin word : ℕ)
    (mem : ℕ → ℕ) : Prop where
  /-- Extents of the complete published packet, including the inverse ranks. -/
  extents : ∃ fresh cap gates outputs field column,
    origin=Allocation.dest fresh cap gates outputs field ∧ base+112≤fresh ∧
    task.cube.cells≤task.p.report.cells ∧
    task.cube.cables*3+(Packing.RoutingOutputs.count task.cube.cables task.cube.cells entries activePorts+
      ((task.cube.cells+(entries+task.cube.cells))+(37+(column+2*task.p.padded))))≤outputs ∧
    task.cube.header.header=Allocation.stop fresh cap gates outputs field word ∧
    task.p.sorted=controlsBase origin task.cube.cables task.cube.cells entries activePorts+37+column
  /-- Stored ranks in the selected descriptor section. -/
  markers : (SignedTaskArena.GeometryDirectories.mk task.p.sorted task.p.padded task.p.stops
    task.p.bundlePayload task.p.bundleInverse).MarkerBounds task.cube.cells mem
  /-- Early physical task words retained on this same memory. -/
  words : mem (base+30)=word ∧ mem (base+14)=task.before.limit ∧ mem (base+89)=(task.tasks 0 0 0 0).tasks

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

section OriginalReport

local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)

/-- The original local control and report visit already provide the physical
geometry used by its private argument, before an argument return exists. -/
theorem issuedGeometryOnReport
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out))
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (opening.2 u) (publication.place u) (publication.low u) (publication.reserve u) advance alloc seed reportRun
    dest low fits total stop sorted packet.markers startBank stride (publication.space u) packet.words

end OriginalReport

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "nativeControl" => (V).controls.val.2.2
local notation3 (prettyPrint := false) "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local notation3 (prettyPrint := false) "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local notation3 (prettyPrint := false) "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local notation3 (prettyPrint := false) "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- Before any sparse argument has been constructed, the earlier report
publication and reached opening already give its complete native geometry
on the original team's two consecutive control and report returns. -/
theorem issuedGeometryOnPublishedPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (publication : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.1)
      (out:=fun z => (PinStart.visits t.id U (active z)).owned.val.2.2))
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  exact issuedGeometryOnReport N t cell recv size raw site origin state siteID portID F original live
    host hdr body factors bank slot counts publication opening u (V).controls (V).reports alloc seed startBank stride packet

/-- On the original report and owned return, one geometry packet supplies
every descriptor bound and startup word used by the sparse argument. -/
theorem ReturnedCandidateReports.issuedGeometryFromPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  obtain ⟨fresh,cap,gates,words,field,column,dest,low,fits,total,stop,sorted⟩ := packet.extents
  exact actual.issuedGeometryOnPrefix N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts U active u pubAt owned alloc seed startBank stride
    dest low fits total stop sorted packet.markers packet.words

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOpenedSourceCellRows

/-! # The reached source's ordered report rows before argument initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))



/-- The earlier publication, capacity, and original owned opening suffice to
identify the native list at this team with the true routed source roster.
No subsequent argument or private call has yet been assumed. -/
theorem physicalRowsAtOpening
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (receipt : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (capacity : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=ep) (em:=em) (er:=er) (out:=out))
    (declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),
        fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))) (u : Fin (R+1)) :
    SameReportCells (cs(u)) ((source).cells q u) := by
  have identified {cap : ℕ}
      (h : cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
      (word : Broadcast t.cube.n t.cube.header.d cap) (range : declarationInRange word)
      (decoded : (Scatter.Assignment.Routed.encode owns q).declaration =
        (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) word.1),fun p j => readCode (cap+1) (word.2 p j))) :
      h ▸ word=broadcast t.cube.b t.cube.s q.1 := by
    subst cap
    exact congrArg Subtype.val ((declared_iff_routeBroadcast t.cube owns ⟨word,range⟩ q).mp decoded)
  have actual (h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks
      t.cube.b t.cube.h t.cube.s) := identified h raw capacity.range declared
  have fixed := (site u).owned_local_reports N t cell recv size raw (origin:=origin u) (ownedPub:=ep u)
    (ownedMac:=em u) (ownedReg:=er u) (out:=out u) state siteID edgeID portID F
    original live u host hdr body factors (bank u) (receipt.old u) receipt.pin receipt.subtotal (receipt.literal u)
    (receipt.address u) capacity.descFit capacity.paramFit q actual slot (opening.2 u) (receipt.space u)
    (receipt.image u) (capacity.net u) capacity.codes capacity.widths (receipt.place u) (receipt.low u)
    (receipt.reserve u) (receipt.rest u) capacity.fit (receipt.words u) (counts u)
  exact fixed.1

open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)

/-- Visit an original bundle of the semantic routed source on the real
joint prefix. The four stages preceding private initialization supply its
actual host bytes and all site bounds on the original report layout. -/
theorem sourceHostOnPublishedPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (receipt : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (capacity : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2))
    (delivered : CandidateBundleDelivery N t cell recv size raw site origin state host hdr body factors bank
      slot counts q (out:=fun z => (visit z).owned.val.2.2))
    (declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),
        fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))) (u : Fin (R+1)) :
    ∀ j : Fin d.entries, (∃ c∈(source).cells q u, c.number=(host j).val) →
      (frozen j).delivered (report(u)) d.description (OpenSuffix.hostImage ((U u).pub 0).val (readings (visit u).owned.val.2.2)) ∧
      (frozen j).SiteRoom (report(u)) w d.description := by
  have physical := physicalRowsAtOpening N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts receipt capacity opening declared u
  exact originalHostOnOpenedPrefix N t cell recv size raw site origin state host hdr body factors bank slot counts U active
    opening delivered u physical ((source).cells q u) physical

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarObservedWriterOnOriginal

/-! # The writer history and the physical owner return of an original calendar field -/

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

open Lean Meta
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0655B (argument atHead argumentsOf applyNamed preparedFamilies
 )

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000


set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

/-- Read the route and subtotal from the calendar's actual field. The two component
proofs use its selected preparation and its own checked owner census. -/
private def checkedHistory : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected selected calendar routes"
  forallTelescope shape.value fun parameters selected => do
    let roster ← atHead selected ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
    let native := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let (whole, routes, reports) ← preparedFamilies roster
    let physical ← argumentsOf roster
    let some mv ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the calibrated input matrices"
    withLocalDeclD `f whole fun f => do
      let pin := mkProj ``Sigma 0 f
      let historyAndEntries := mkProj ``Sigma 1 f
      let history := mkProj ``Sigma 0 historyAndEntries
      let entries := mkProj ``Sigma 1 historyAndEntries
      let route := mkProj ``Sigma 0 entries
      let proposal := mkProj ``Sigma 1 entries
      let subtotal := mkProj ``Prod 0 proposal
      let rows := mkProj ``Prod 1 proposal
      let checked := mkAppN parameters.back! #[pin,history,subtotal]
      let frames := mkProj ``CheckedRouteInputs 0 checked
      let passes := mkProj ``CheckedRouteInputs 1 checked
      let common ← argumentsOf (← atHead (← inferType frames) ``AdmittedPinnedFrames)
      let honest := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenRouteAllowedForOwner)
        ((parameters.extract 0 (mv+1)).push history)
      let seen ← applyNamed ``AdmittedPinnedFrames.originalObservation
        (#[ (`count,← argument common `entries), (`candidates,frames), (`checked,passes), (`honest,honest), (`q,route), (`reports,rows) ] ++ common)
      let same ← applyNamed ``BootedPinStart.routedBareTuple_owner_observation
        (#[ (`gen,mkConst ``SparseExterior.driver), (`ar,← argument common `ar), (`Route,routes),
            (`Report,reports), (`routed,native), (`f,f) ] ++ physical)
      let atVisit := mkProj ``And 1 same
      let full := mkAppN (mkConst ``And.intro) #[← inferType seen,← inferType atVisit,seen,atVisit]
      mkLambdaFVars (parameters.push f) full

local elab "observedRegisteredWriter%" : term => do inferType (← checkedHistory)

/-- The actual selected writer history and owner scan at any validated source-entry family. -/
abbrev SignedCalendarAt.OriginalWriterHistoryStatement : Prop := observedRegisteredWriter%

/-- Retain the full shared transmission and the original native return for each decoded field. -/
theorem SignedCalendarAt.frozenObservedWriterOnEntries : SignedCalendarAt.OriginalWriterHistoryStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← checkedHistory)
    Lean.Elab.Tactic.replaceMainGoal []


/-- Specialize only the source-entry coordinate. All other inputs and the original
field remain those of the actual routed calendar. -/
private def selectedWriterOnEntries : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected calendar's issuing routes"
  forallTelescope shape.value fun parameters _ => do
    let some matrices ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
      | throwError "expected the calendar's matrices"
    let some entries ← parameters.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `entries)
      | throwError "expected a source-entry family"
    let before := parameters.extract 0 entries
    let counts := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenFrameEntries)
      (parameters.extract 0 (matrices+1))
    let general ← mkConstWithLevelParams ``SignedCalendarAt.frozenObservedWriterOnEntries
    mkLambdaFVars before (mkAppN general (before.push counts))

local elab "observedAtOriginalEntries%" : term => do inferType (← selectedWriterOnEntries)

/-- The writer history and the native owner scan at the calendar's actual entry counts. -/
abbrev SignedCalendarAt.OriginalWriterAtFrameEntries : Prop := observedAtOriginalEntries%

/-- Recover the table, row map, complete writer history, and pin substitution on
the original registered frame, together with the equality to its native owner scan. -/
theorem SignedCalendarAt.frozenObservedWriterOnOriginal : SignedCalendarAt.OriginalWriterAtFrameEntries := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← selectedWriterOnEntries)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end
