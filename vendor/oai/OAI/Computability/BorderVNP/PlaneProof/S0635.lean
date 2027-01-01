module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0623
public import OAI.Computability.BorderVNP.PlaneProof.S0612
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0623B
public import OAI.Computability.BorderVNP.PlaneProof.S0576B
public import OAI.Computability.BorderVNP.PlaneProof.S0621

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateIssuedArgument

/-! # The argument window on the retained native candidate and ownership route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open ProcessorSlots RoutingISA.CompactMachine
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (origin gap : ℕ)

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w) (active : PinStart.JointPrefix task.id U)
variable {decl : LengthDeclaration task.cube.n task.cube.header.d} {template : DiagonalTallyPacketEmit.Frame}
    {count : ℕ} {common : List Bool} {publicAt : HeaderExterior L common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior L common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regAt : HeaderExterior L common → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L common → Fin (R+1) → Memory w}
    (frame : PreparationFrame G L task.cube decl common pin publicAt macroAt regAt memAt)
    (seen : HeaderExterior L common) (alphabet : 0<task.cube.header.d)

variable {X packetDim bankDim : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
    (a : StartupArena) (slotTeam : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w packetDim)
    (bf : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands slotTeam slot packet).layout)
    (bitsAt : Fin bankDim → Bool) {postPin : Bank w} {pinMem : Memory w}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {dest : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (X:=X) task.cube dir (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands slotTeam slot packet).layout fields bf guess (U u).pub (CompactMachine.install SparseExterior.driver e₀ (U u).routines)
      postPin pinMem host keys sizes N cell dest amount)

local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local notation3 (prettyPrint := false) "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings site.middle) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings site.middle) (tabs).livePairs
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width
local notation3 (prettyPrint := false) "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local notation3 (prettyPrint := false) "v" => PinStart.visits task.id U (active u)
local notation3 (prettyPrint := false) "afterArg" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 afterArg).symm (v).arguments

open RoutingISA.CompactMachine

include net ids wireFit hk wordFit positive liveWidth in
/-- At the same site as the actual publication and ownership return, construct the
argument-window witness for the sparse emitter's real returned memory. Its only
timing input is the uniform directory arithmetic for the frozen table, before a
particular return or its resulting label-index dimensions have been chosen. -/
theorem PreparationFrame.ReturnedOwnershipAt.candidate_issued_argument
    (publication : PublishedPin task dir N cell edgeID portID original live a slotTeam slot packet origin gap bf hdr
      fields pub mac bitsAt postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (image : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (header : Header head origin task.cube.cables task.cube.cells dir.entries (readings site.geometry))
    (scratch : a.next+7*dir.candidates≤origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (processors : dir.processors≤2^w) (fieldCount : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (below : origin+3*task.cube.cables≤task.cube.header.header)
    (source : frame.source seen u=readings site.receipt.history.sharedInput)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1),
      fun pair j => readCode (task.cube.header.cap+1) (word.2 pair j))=decl)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (team : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b))
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (returned : frame.ReturnedOwnershipAt task seen ext template count q (PinStart.ownedVisits (ar:=task.cube) U active))
    (packetBits p d₁ J parameters expBits budget : ℕ)
    (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader)
    (Kpos : 1≤task.cube.K) (wpos : 0<w) (desc : 1≤dir.description)
    (ready : Ready (task.openInputs u.val head (tabs).ends site.control (tabs).livePairs
      (dir.teams*dir.sites) dir.entries packetBits box body) head (readings (v).owned.val.2.2) w)
    (reported : IssuedReportFrame task pub afterArg (tabs).ends site.control (list).length)
    {fragmentFit : (FragmentRows.Layout.fromFrame head (readings afterArg)).Fits w (readings afterArg)}
    {fragmentCells : task.fragments.cells=(FragmentRows.Layout.fromFrame head (readings afterArg)).cells}
    (emission : FragmentRows.SparseEmission task (FragmentRows.Layout.fromFrame head (readings afterArg)) afterArg fragmentFit fragmentCells)
    (bank : emission.output=(parts).1.val.2.2)
    (rate : ∀ pp' lp' (frameAddr axis : ℕ) (after : ℕ → ℕ), let geometry := LabelIndex.layout frameAddr after
      geometry.cells=task.cube.cells → geometry.cableCount=task.cube.cables →
      geometry.deliveryCount=(dir.directory pp' lp').length → geometry.labels=task.cube.alphabet →
      (CubeConstants.install task.id).slots+argumentDirectory task.cube.cells dir.entries+
        32*descriptorTicks geometry after (task.cube.alphabet-1) (task.cube.n+1)
          (weightLayout task.cube frameAddr axis) (teamLayout task.cube R)+
        (82*geometry.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
          (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
        cellWork w (2^p+2^d₁) (J*(parameters*expBits)) X ≤ budget) :
    ∃ (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac
        site.published.val.2.1 site.published.val.2.2) (assigned : ℕ → ℕ),
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      CubeArena.DirectoryImage task.cube head site.control decl.1 R prof assigned (readings site.receipt.history.dataInput) ∧
      ∃ win : PinStart.PublishedArgumentWindow task task.id U (u:=u) (active u) decl lab recv width₀ X dir.description p d₁
        J parameters expBits (FragmentRows.Layout.fromFrame head (readings afterArg))
        (task.openInputs u.val head (tabs).ends site.control (tabs).livePairs (dir.teams*dir.sites) dir.entries packetBits box body).control
        (readings emission.output) budget, win.profile=prof ∧ win.assigned=assigned := by
  obtain ⟨placed,fit,⟨write⟩,raw,publishedAt,dataReady,records⟩ := PublishedPin.candidate_argument_publication task dir N cell
    edgeID portID original live a slotTeam slot packet origin gap bf hdr fields pub mac bitsAt postPin pinMem site
    aux siteID F x net ids wireFit bounds liveWidth image publication
  have headEq : head = a.frame := site.origin
  let windows : PreparationFrame.IssuedArgumentWindows (u:=u) (dir:=dir) (N:=N) (cell:=cell)
      (siteID:=siteID) (edgeID:=edgeID) (portID:=portID) (F:=F) (x:=x)
      (original:=original) (live:=live) (bounds:=bounds) (base:=a.next) (origin:=origin) (gap:=gap)
      (before:=site.geometry) (mid:=site.middle) (U:=U) (active:=active)
      (incoming:=pub) (runtime:=mac) (frame:=frame) (seen:=seen) (alphabet:=alphabet) :=
    PreparationFrame.ReturnedOwnershipAt.pinned_argument_window u dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds a.next origin gap site.geometry site.middle U active
    frame seen alphabet q returned
  obtain ⟨z,assigned,shape,directory,provide⟩ := @windows _ _ _ _ _ _ (by simpa only [headEq] using write)
    image (by simpa only [headEq] using placed) (by simpa only [headEq] using fit) header scratch originFit teams processors
    fieldCount literal cells stride below bf site.old site.fresh site.gates site.outputs site.width site.off site.ell site.control X
    site.profile site.claims site.pad word (by simpa only [headEq] using raw) decoded site.published.val.2.2
    (by simpa only [headEq] using publishedAt) _ _ _ _ site.receipt.history dataReady records source templateFit team cap
  have eqRows := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x a.frame
    origin (readings site.geometry) (readings site.middle) net ids wireFit bounds liveWidth image placed fit
  have rowCount : (list).length=(dir.directory pp lp).length := by
    exact congrArg List.length eqRows
  obtain ⟨fr,_,frRows,_,frCells,frCables,_⟩ := reported
  refine ⟨z,assigned,directory,?_⟩
  apply provide packetBits p d₁ J parameters expBits (CubeConstants.install task.id).slots box body Kpos wpos desc le_rfl ready fr
    frCables ((frRows.trans (rowCount.trans shape.2.2.1.symm)).le) ((frCells.symm.trans shape.1.symm).le)
    (readings emission.output) budget (congrArg readings bank)
  exact rate pp lp head decl.1.val _ shape.1 shape.2.1 shape.2.2.1 shape.2.2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedCandidateGeometry

/-! # The reached control words and typed geometry on an issued report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open CubeHeaderInstall CubeArena TeamContraction TeamContraction.JointHeader LocalRow Transmission
open VPVNP.BurstRAM
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

open SignedTaskArena FragmentRows GeometryAdvice

/-- The issued sparse compiler reads the returned report RAM. Its input
contains the same grouped rows and the untouched public marker tables
that the native opening received at this site. -/
structure IssuedGeometry (task : SignedTaskArena.Layout) (team frame offsets ctl live ports word : ℕ)
    (profile source opened reported : ℕ → ℕ) : Prop where
  /-- The grouped rows at the return of the original control scan. -/
  grouped : opened=(task.controlRows team frame offsets ctl live ports).published source
  /-- The packet body, after the fixed 37 control words, retains the profile image. -/
  body : ∀ z, ctl+37≤z → z<task.cube.header.header → opened z=profile z
  /-- The scalar frame of the actual compact task rows. -/
  fields : (task.controlRows team frame offsets ctl live ports).Fields reported
  /-- The native word width at primary word 30. -/
  wordWidth : reported (frame+30)=word
  /-- The first private call directory follows the pre-task allocation. -/
  callLimit : reported (frame+14)=task.before.limit
  /-- The actual location of the emitted task array. -/
  tasks : reported (frame+89)=(task.tasks team frame offsets ctl).tasks
  /-- The indirect pointer to the real task controls. -/
  pointer : reported (frame+92)=ctl
  /-- All scalar controls are the ones installed for this task. -/
  controls : ∀ i : Fin 37, reported (ctl+i.val)=task.controls i.val
  /-- The report address ranges fit the native sparse reservation. -/
  placement : task.SparsePlacement frame ctl
  /-- The marked sections retain their stored counts, inverses, and owner. -/
  geometry : TaskSourceGeometry task frame offsets ctl reported (some team)

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {initialBase receivingBase : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {I : Type*} [Fintype I] {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
local notation3 (prettyPrint := false) "dec" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
variable (site : CandidateSite (X:=X) t.cube D₀ pp lp raw representative
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receivingBase pins fields f guess pub mac reg mem resides keyID sizes N cell recv size)
    {origin : ℕ}
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation "table" => bases origin t.cube.cables t.cube.cells D₀.entries
local notation "ctl" => controlsBase origin t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)
variable (team : Fin (R+1)) (host : Fin D₀.entries → Fin t.cube.cells) (source : Fin D₀.entries → ReportBundle)
    {b gap : ℕ} {ownedPub : Arg → Word w} {ownedMac : TeamOpcode.Macros w 8} {ownedReg : Bank w} {out : Memory w}
local notation "prog" => t.openInputs team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
  D₀.entries b host (ReportBundle.header ∘ source)
local notation "pre" => t.controlRows team.val frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
local notation "groups" => t.bundleLayout frame ctl D₀.entries


open SignedTaskArena FragmentRows GeometryAdvice
variable {fresh fieldHeader gates outputs bitWidth descriptorColumn : ℕ}
local notation3 (prettyPrint := false) "tapeStart" => Allocation.dest fresh fieldHeader gates outputs bitWidth
local notation3 (prettyPrint := false) "report₀" => reportLayout t.before t.after frame ctl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "dirs" => SignedTaskArena.GeometryDirectories.mk t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
local notation3 (prettyPrint := false) "cs₀" => directoryCells groups pre report₀ host source
  (grouped groups host source (OpenSuffix.hostImage frame (readings out))) counts

set_option maxRecDepth 7000
set_option maxHeartbeats 2200000


local notation3 (prettyPrint := false) "baseRAM" => readings site.geometry

omit [Fintype P] [Fintype A] in
/-- Extract all physical control and geometry fields of a reached candidate
before launching its sparse encoder. The source is the opened host, and the
output is this very report return. -/
theorem CandidateSite.issued_report_geometry
    {supplied : Fin t.cube.cells → ℕ}
    (control : FrozenControlEntry t prog frame (ownedPub 0).val ctl (Bases.ends table) w supplied
      (readings site.receipt.history.dataInput) (readings out))
    (place : (privateLayout frame origin t.cube.cables t.cube.cells D₀.entries D₀.description gap).Image
      (readings site.geometry) D₀.entries (readings site.middle))
    (lo : frame+112≤receivingBase) (storage : receivingBase+7*D₀.candidates≤origin)
    (advance : Returns SignedPrep.controls ownedPub ownedMac ownedReg out)
    {banks : CellBanks.Layout} {q : ReportCursor} {description : ℕ}
    (alloc : ReportAllocation t.before t.after banks report₀ cs₀ q) (seed : PreparedReportInput ownedPub advance.val.2.2 cs₀ q description)
    (report : Returns prepareCellReports ownedPub ownedMac advance.val.2.1 advance.val.2.2)
    (dest : origin=tapeStart) (start : frame+112 ≤ fresh) (cap : t.cube.cells≤t.p.report.cells)
    (total : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells D₀.entries (D₀.teams*D₀.sites)+
      ((t.cube.cells+(D₀.entries+t.cube.cells))+(37+(descriptorColumn+2*t.p.padded)))) ≤ outputs)
    (cube : t.cube.header.header=Allocation.stop fresh fieldHeader gates outputs bitWidth w)
    (sorted : t.p.sorted=ctl+37+descriptorColumn) (ranks : (dirs).MarkerBounds t.cube.cells (readings site.geometry))
    (bank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    (room : t.OpenRoom frame (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites) D₀.entries (2^b) w)
    (original : baseRAM (frame+30)=w ∧ baseRAM (frame+14)=t.before.limit ∧ baseRAM (frame+89)=(t.tasks 0 0 0 0).tasks)
    : IssuedGeometry t team.val (ownedPub 0).val (Bases.ends table) ctl (Bases.livePairs table) (D₀.teams*D₀.sites)
      w (readings site.geometry) (grouped groups host source (OpenSuffix.hostImage frame (readings out)))
      (readings advance.val.2.2) (readings report.val.2.2) := by
  have outer := site.task_header_inputs N t cell recv size raw place lo (by omega) original
  have boot := control.writerOpenFields t host (ReportBundle.header ∘ source)
  have scalars := control.reported_fields t host (ReportBundle.header ∘ source) boot outer.1 outer.2.1 outer.2.2
    room advance report seed alloc bank
  have geometry := site.report_task_geometry N t cell recv size raw team host source counts control place lo storage
    advance alloc seed report dest start cap total cube sorted ranks bank stride
  have opened := site.opened_original_packet N t cell recv size raw team host source control place lo storage advance
  rw [control.frame]
  exact ⟨opened.1,opened.2,scalars.1,scalars.2.1,scalars.2.2.1,scalars.2.2.2.1,
    scalars.2.2.2.2.1,scalars.2.2.2.2.2,geometry.1,geometry.2⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateIssuedEmission

/-! # The actual fragment emitter recovered from the checked writer and report -/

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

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

/-- The reconstructed public candidate and its own report determine the
fragment emitter on the original joint prefix, even for arbitrary guessed
report bits. Its registers and RAM are the states consumed by the first
native argument return. -/
theorem ReturnedCandidateReports.issuedEmissionOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)
    (assigned : host=cell ∘ original) (fresh : (site u).fresh=up) (destination : origin u=dst)
    {suffix : ℕ} (complete : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries
      (d.teams*d.sites) 37 suffix ≤ (site u).outputs)
    (caps : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {bl : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput core (V).controls.val.2.2 cs cur description)
    (alloc : ReportAllocation t.before t.after bl l cs cur) (bankAt : bl.bankStart=t.cube.cellBank)
    (arena : StartupArena) {res axes groups cap width inputs guesses gates : ℕ}
    (bounds : t.FinishAddresses arena (ctl(u)) res axes groups cap width w inputs guesses gates)
    (head : (core 0).val=arena.frame) :
    IssuedReportFrame t core mp (tables(u)).ends (ctl(u)) dataRows ∧
    ∃ (fit : (sc).Fits w (readings mp)) (cells : t.fragments.cells=(sc).cells) (e : FragmentRows.SparseEmission t sc mp fit cells),
      e.bank=(steps).1.val.2.1 ∧ e.output=(steps).1.val.2.2 ∧ FragmentRows.SparseGeometry t sc (tables(u)).ends (ctl(u)) ∧
      ∀ i : Fin 37, readings mp (ctl(u)+i.val)=t.controls i.val := by
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have native := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  rw [actual.address u] at native
  have opened := actual.opened.2 u
  rw [assigned,pubAt,owned] at opened
  have placed := actual.place u
  rw [(site u).origin] at placed caps native opened
  have reserve : t.cube.header.header=Allocation.stop up (site u).profile.length (site u).gates (site u).outputs (site u).width w := by
    rw [←fresh]
    exact congrArg CubeHeaderInstall.Inputs.header (site u).input.geometry
  have report := (site u).issuedFragmentRoom t (fun v => Site.size (state v)) siteID edgeID portID F
    (prof:=(site u).profile.length) (gates:=(site u).gates) (words:=(site u).outputs) (width:=(site u).width)
    (tail:=suffix) (gap:=gap) (bankBits:=b) (original:=original) (live:=live)
    u (V).controls (V).reports hdr (actual.net u) actual.codes actual.widths actual.allocation
    (by rw [←destination]; exact actual.image u)
    (by rw [←destination]; exact placed)
    (by rw [←destination]; exact caps)
    bounds.endFit reserve complete
    (by rw [←destination]; exact native)
    (by rw [←destination]; exact opened) seed alloc bankAt
  rw [←destination] at report
  have rowsFit := (Nat.le_add_right dataRows (t.cube.header.d.choose 2)).trans (site u).input.records
  refine ⟨report,?_⟩
  exact PinStart.issuedEmissionAtFrame t U active u (tables(u)).ends (ctl(u)) dataRows arena bounds head report rowsFit


/-- The host word on this very owned return is the original receiving owner
recorded by the matching site's public scheduler. -/
theorem ReturnedCandidateReports.fundedOwnerWord
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw (site) origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (owned : out u=(V).owned.val.2.2) :
    ∀ c : Fin t.cube.cells, readings (V).owned.val.2.2 (t.cube.hostDirectory+2*c.val)=(owner c.val).val := by
  have loaded := (site u).input
  rw [actual.literal u] at loaded
  have entry := (site u).receipt.native_entry t (site u).placement (f u) (actual.old u) (origin u)
    t.cube.cables t.cube.cells actual.pin actual.subtotal (site u).fresh (site u).gates (site u).outputs
    (site u).width (site u).off (site u).ell (site u).control (site u).profile (site u).claims
    (site u).pad raw (site u).actual loaded
  have kept := (actual.opened.2 u).retained
  intro c
  rw [←owned]
  exact (t.retainedOwner entry ⟨kept.primary,fun i hi s₁ s₂ =>
    (kept.lower i hi s₁ s₂).trans (entry.low i hi),kept.tables⟩ c).trans
      (congrArg Fin.val ((site u).receipt.owners c))

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts}

/-- The reporter's own directory publication, before its native ownership
and report scans. The indexed certificate fixes which site published it. -/
noncomputable abbrev ReturnedCandidateReports.sourcePublication
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (_ : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (team : Fin (R+1)) : Memory w := (site team).published.val.2.2

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
