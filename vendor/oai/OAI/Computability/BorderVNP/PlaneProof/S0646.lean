module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0632
public import OAI.Computability.BorderVNP.PlaneProof.S0602B
public import OAI.Computability.BorderVNP.PlaneProof.S0635
public import OAI.Computability.BorderVNP.PlaneProof.S0621

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedReportTransport

/-! # Relabelling the report issued on one actual argument prefix -/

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
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments

/-- The report issuer's actual emitter and its dependent operands, including the
original report seed and the roster returned at that emitter's argument cut. -/
structure EmittedReport where
  /-- The returned memory fits the fragment layout decoded from its own controls. -/
  fit : (fr).Fits w (readings orig)
  /-- The decoded layout has exactly the cells reserved by the signed arena. -/
  cells : a.fragments.cells=(fr).cells
  /-- The actual emitter and bucket program on the returned reports. -/
  emission : SparseEmission a fr orig fit cells
  /-- Physical bit function read to build the sparse cell rows. -/
  data : ℕ → ℕ → Bool
  /-- The placed cells and packet bodies installed by this emitter. -/
  patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output)
  /-- Original cell inputs in the native compressed order. -/
  row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) →
    SparseCell a fr orig data i.val
  /-- Lengths of the rows in the original public declaration. -/
  declaration : LengthDeclaration a.cube.n a.cube.header.d
  /-- The group labels of the original physical cells. -/
  label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d
  /-- Receiving cell for each physical incidence. -/
  recv : A → Fin a.cube.cells
  /-- Width of each incoming incidence. -/
  incoming : A → ℕ
  /-- Layout in which the original reports were formed. -/
  layout : ReportLayout
  /-- The receiving cell of each input bundle. -/
  home : Fin J → Fin a.cube.cells
  /-- The original bundles in source order. -/
  payload : Fin J → ReportBundle
  /-- The external bits counted at each source cell. -/
  external : ℕ → ℕ
  /-- The supplied bits counted at each source cell. -/
  supply : ℕ → ℕ
  /-- Width of the private argument at each source cell. -/
  privateWidth : ℕ → ℕ
  /-- Scalar report bits indexed by their original positions. -/
  digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool
  /-- The cursor used to open the original report tape. -/
  cursor : ReportCursor
  /-- The tape seed on the exact owned cell list scanned by the emitter. -/
  seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
    (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
    cursor dir.description
  /-- The input returned by the native sparse argument builder. -/
  launch : SparseEmission.NativeInputAt (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) a.id U p emission patch row dir.description
  /-- The physical report assembled for that same input. -/
  issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=a.cube.teams)
    (H:=a.p.parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming
    layout home payload external supply privateWidth digits seed
  /-- Issuer and argument builder observed exactly the same native source. -/
  native_eq : issued.native=launch.native
  /-- The bucket registers equal the registers at the actual returned stage. -/
  bank_eq : emission.bank=(stages).1.val.2.1
  /-- The bucket RAM equals the RAM at the actual returned stage. -/
  output_eq : emission.output=(stages).1.val.2.2

variable {a U u p dir offsets ctl live ports E I P A wp wd B J}
local notation3 (prettyPrint := false) "rowAt(" task "," run ")" =>
  EmittedReport task U u run dir offsets ctl live ports E I P A wp wd B J

/-- The argument window uses the word array produced by this report's emitter. -/
abbrev EmittedReport.Window (d : rowAt(a,p)) (X budget : ℕ) :=
  PinStart.PublishedArgumentWindow a a.id U p d.declaration d.label d.recv d.incoming X dir.description
    wp wd a.cube.teams a.p.parameters B fr scan (readings d.emission.output) budget

/-- Relabel every operand together at an equal layout on the same recorded prefix. -/
def EmittedReport.reindex (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) : rowAt(b,q) := by
  subst b
  obtain rfl := eq_of_heq same
  exact d

/-- Any further dependent observation on the report, including the published window
with its specified profile and assignment, travels with the same emitter. -/
def EmittedReport.reindexWith (d : rowAt(a,p))
    (Q : (b : SignedTaskArena.Layout) → (q : (U u).Prefix b.id) → rowAt(b,q) → Sort*)
    {b : SignedTaskArena.Layout} (layoutEq : a=b) (q : (U u).Prefix b.id) (same : HEq p q)
    (observed : Q a p d) : Q b q (d.reindex layoutEq q same) := by
  subst b
  obtain rfl := eq_of_heq same
  exact observed

/-- The report's original seed, launch, issued data and roster all have their
original values after relabelling. The untyped RAM outputs are literally equal. -/
theorem EmittedReport.reindex_observations (d : rowAt(a,p)) {b : SignedTaskArena.Layout} (layoutEq : a=b)
    (q : (U u).Prefix b.id) (same : HEq p q) :
    let d' := d.reindex layoutEq q same
    d'.emission.output=d.emission.output ∧ d'.emission.bank=d.emission.bank ∧
      d'.layout=d.layout ∧ d'.payload=d.payload ∧ HEq d'.seed d.seed ∧
      HEq d'.launch d.launch ∧ HEq d'.issued d.issued ∧ HEq d'.issued.roster d.issued.roster := by
  subst b
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

section Publication

variable (dir : Packing.Directory.Layout) (origin : ℕ)
local notation3 (prettyPrint := false) "offsetAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).ends
local notation3 (prettyPrint := false) "controlAt(" c ")" =>
  Packing.RoutingOutputs.controlsBase origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries ports
local notation3 (prettyPrint := false) "liveAt(" c ")" =>
  (Packing.RoutingOutputs.bases origin (c : SignedTaskArena.Layout × ℕ × ℕ).2.2 c.2.1 dir.entries).livePairs
local notation3 (prettyPrint := false) "publishedRow(" c "," run ")" =>
  EmittedReport (c : SignedTaskArena.Layout × ℕ × ℕ).1 U u run dir offsetAt(c) controlAt(c) liveAt(c)
    ports E I P A wp wd B J

/-- Relabel the task and the physical rectangle used for the three row
addresses together, preserving any observation on the original report. -/
def EmittedReport.reindexPublication {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) : (report : publishedRow(after,q)) ×' Q after q report := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨d,observed⟩

/-- Even when the report addresses are rewritten with the network rectangle,
the emitter, issued source, native roster and its attached witness are precisely
the ones originally returned on this prefix. -/
theorem EmittedReport.reindexPublication_preserves {before after : SignedTaskArena.Layout × ℕ × ℕ}
    {source : (U u).Prefix before.1.id} (d : publishedRow(before,source))
    (Q : (c : SignedTaskArena.Layout × ℕ × ℕ) → (q : (U u).Prefix c.1.id) → publishedRow(c,q) → Sort*)
    (eq : before=after) (q : (U u).Prefix after.1.id) (same : HEq source q)
    (observed : Q before source d) :
    let moved := d.reindexPublication dir origin Q eq q same observed
    moved.1.emission.output=d.emission.output ∧ moved.1.emission.bank=d.emission.bank ∧
      HEq moved.1.seed d.seed ∧ HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧
      HEq moved.2 observed := by
  subst after
  obtain rfl := eq_of_heq same
  exact ⟨rfl,rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

end Publication

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedIssuedGeometry

/-! # The source-specific marked geometry at an actual returned candidate -/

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


open SignedTaskArena FragmentRows GeometryAdvice
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
set_option maxRecDepth 6500
set_option maxHeartbeats 2600000

/-- Every actual control and report return on the recovered source reads the
emitted owner's original frame, public packet, descriptor ranks and host banks.
The supplied rows are those from the reached source's native storage. -/
theorem ReturnedCandidateReports.issuedGeometry {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (u : Fin (R+1))
    (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
    (reportRun : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) (cs(u)) cur)
    (seed : PreparedReportInput (ep u) advance.val.2.2 (cs(u)) cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    let sourceWords := grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))
    IssuedGeometry t u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings advance.val.2.2) (readings reportRun.val.2.2) := by
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    (actual.opened.2 u) (actual.place u) (actual.low u) (actual.reserve u) advance alloc seed reportRun
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
