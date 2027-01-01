module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0536B
public import OAI.Computability.BorderVNP.PlaneProof.S0493
public import OAI.Computability.BorderVNP.PlaneProof.S0471B
public import OAI.Computability.BorderVNP.PlaneProof.S0490
public import OAI.Computability.BorderVNP.PlaneProof.S0540
public import OAI.Computability.BorderVNP.PlaneProof.S0541B
public import OAI.Computability.BorderVNP.PlaneProof.S0360

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedCoreTerminal

/-! # The published cell directory and the source used by the signed path decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellSparse.Packet
open RoutingISA.CompactMachine SparseExterior

variable {D n d blocks b h K teams slots : ℕ} {P Orig : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) (fs : Orig → List Factor)
    (header : ℕ) (places : Fin (B.cells+1) → CellPacket.Placed Orig)
    (shape : TypedBatch.SourceShape places geometry) (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout) (c : Fin B.cells)

local notation3 (prettyPrint := false) "sites" => fun v => (B.programs v).program
local notation3 (prettyPrint := false) "home" => fun v => (B.cell v).val
local notation3 (prettyPrint := false) "counts" => countFields (FinalCell.countBase N home sites c.val) layout.gadgets layout.countWidth

include shape occupied
/-- Private wiring and the whole sorted sparse directory of a genuine cell of
the returned placement. The floor between the used cells and the spare row is
the same one used by the native ownership scan. -/
theorem CoreDirectory.placedAtReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    : (places c.castSucc).directory = FinalCell.directory parsedOwner N home B.siteID B.edgeID B.portID sites c.val counts ∧
      (places c.castSucc).privateWires=FinalCell.privateBits N home sites c.val := by
  let placed := places c.castSucc
  have emitted : placed.directory=(geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory := by
    change CellSparse.Directory.mk (placed.boxes.map (Source.factors placed.factors)) placed.rows placed.reports =
      CellSparse.Directory.mk ((geometry.cellBoxes c.castSucc).map (Source.factors fs)) (geometry.cellRecords c.castSucc)
        (geometry.reports c.castSucc)
    simp only [placed,shape.boxes,shape.records,shape.reports,body]
  have merged := emitted.trans published
  rw [reported] at merged
  have owners := FinalCell.directory_congr_occupied N home B.siteID B.edgeID B.portID sites
    parsedOwner publishedOwner occupied c.val counts
  exact ⟨merged.trans owners.symm,(shape.privateWires c.castSucc).trans wires⟩

/-- Read a real cell of the published terminal (before the spare row) on its
native allocation. Only occupied site ordinals affect the directory; guessed
subtotal and use bits can be arbitrary. -/
theorem CoreDirectory.logicalReceivedCell
    (body : (places c.castSucc).factors = fs)
    (wires : geometry.privateWires c.castSucc = FinalCell.privateBits N home sites c.val)
    (reported : geometry.reports c.castSucc = counts)
    (published : ((geometry.placed c.castSucc header (fun _ => 0) fs 0 0 0 0 0 []).directory) =
      FinalCell.directory publishedOwner N home B.siteID B.edgeID B.portID sites c.val (geometry.reports c.castSucc))
    (report : ReportCell layout) (cursor : LocalReportCursor) (field : Field) (supply : List Bool)
    (bytes : field.values=supply++report.bits) :
    logicalCell (places c.castSucc) (bindingRows report.bundles cursor) field =
      FinalCell.withWiring (FinalCell.cellInput N home B.siteID B.edgeID B.portID parsedOwner sites c.val
        layout.gadgets layout.countWidth (supply++report.bits)) (bindingRows report.bundles cursor) := by
  obtain ⟨live,pw⟩ := B.placedAtReceivedCell geometry fs header places shape parsedOwner publishedOwner occupied layout c
    body wires reported published
  change CellInput.mk (BottomReports.appendRows (places c.castSucc).directory _) (places c.castSucc).privateWires field.values = _
  rw [live,pw,bytes]
  rfl

end Cube.Physical.NativeAssignments

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- A true native geometry publication yields one common pair of marker tables
for all owned cells. For every genuine cell the directory and width agree with
the signed core used by the path decoder, on this same reached memory. -/
theorem CoreDirectory.nativePublishedRows
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc)) :
    ∃ hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p,
    ∃ hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk,
      let places := atRanges (dest := dest) (H := header) geometry ptr hf hs ram slot fs ext scratch burst bytes
      (∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c).val))) ram) ∧
      ∀ c : Fin B.cells,
        (places c.castSucc).directory = FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (countFields
            (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
        (places c.castSucc).privateWires = FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  obtain ⟨hf,hs,shape,mem⟩ := publication.places geometry ptr ram slot fs ext scratch burst bytes address
  refine ⟨hf,hs,mem,fun c => ?_⟩
  exact B.placedAtReceivedCell geometry fs header _ shape parsedOwner publishedOwner occupied layout c rfl
    (returned c).1.1 (returned c).1.2 ((returned c).2 (fun _ => 0) 0 0 0 0 0 [])

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedHostReportBody

/-! # Report-bound original verifier bytes after the selected host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator DiagonalTallyCellReports CellSparse.Packet.Source
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0540 (ReportAllocation.unique_number)

/-- A genuine report source on the emitted host image gives the original
verifier bytes at the same address in every returning signed report. Bounds
come from the complete native report's actual site intervals. -/
theorem Layout.host_to_report_body (a : Layout) {w description ctl : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {reg : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac reg entry)
    {axis : Fin (a.cube.n+1)} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) l cs q)
    (seed : PreparedReportInput pub opened.val.2.2 cs q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals cs description a.cube.cellStride)
    (i : Fin cs.length) (b : ReportBundle) (existsIn : b∈cs[i.val].bundles)
    (full : b.delivered l description (OpenSuffix.hostImage (pub 0).val (readings entry)))
    (room : b.SiteRoom l w description) :
    Delivered (description:=description) (readings run.val.2.2) b.header.siteSlot l.fieldWidth b.factors := by
  have hr := List.getElem_mem (l:=cs) i.isLt
  let c : Fin a.cube.cells := ⟨cs[i.val].number,alloc.bankNumber _ hr⟩
  let bank := a.cube.cellBank+c.val*a.cube.cellStride
  let start := b.header.siteSlot-bank
  obtain ⟨lower,upper⟩ := intervals _ hr b existsIn
  have base : cs[i.val].external=bank := (alloc.receiving _ hr).1
  rw [base] at lower upper
  have address : bank+start=b.header.siteSlot := by dsimp only [start]; omega
  have inBank : start+description≤a.cube.cellStride := by omega
  have original := (siteWithTally_read _ _ _ _ _ _ room.body room.descriptionRoom full).1
  have received : Delivered (description:=description) (readings opened.val.2.2) (bank+start) l.fieldWidth b.factors := by
    intro bit used
    let pos : Fin a.cube.cellStride := ⟨start+bit.val,by have := bit.isLt; omega⟩
    have kept := a.opened_host_word H ready placed first opened c pos
    change readings opened.val.2.2 (bank+(start+bit.val))=OpenSuffix.hostImage (pub 0).val (readings entry) (bank+(start+bit.val)) at kept
    rw [←Nat.add_assoc] at kept
    rw [kept,address]
    exact original bit used
  have tails (row : ReportCell l) (member : row∈cs) (same : row.number=c.val) : row.supplied+row.tailWidth≤ start := by
    have eqn : row=cs[i.val] := ReportAllocation.unique_number alloc member hr same
    rw [eqn]
    omega
  have kept := returned_opaque alloc seed run c start l.fieldWidth b.factors inBank tails received
  change Delivered (description:=description) (readings run.val.2.2) (bank+start) l.fieldWidth b.factors at kept
  rwa [address] at kept

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSparseReportLaunch

/-! # A returned signed report launches its authentic compact native cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m) (i : Fin cs.length) (c : Fin arena.fragments.cells)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run
local notation3 (prettyPrint := false) "report" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "ss" => spans ((f).stream mem) data c.val
local notation3 (prettyPrint := false) "field" => (⟨(report).supplied,ss,(report).bits⟩ : SparseExterior.Field)

include place alloc header in
/-- From an arbitrary scanner return, take the global row which its real
header names. The published seven-word directory and scattered native
source words determine its sparse spans. The clocked private packet bound
pays its physical byte window. Its restored value includes every logical
lane of the original end assignment, followed by exactly this report. -/
theorem exists_returned_sparse_cell (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (global : c.val=(report).number) (executing : actual c=run.val.2.2)
    (address : mem ((f).host.cells+2*c.val+1)=(report).external) (sup : supplied c.val=(report).supplied)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (num : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n p : ℕ} (packet : CellSparse.Directory) (hn : 1≤n) (hw : 0<w) (hw' : w≤n)
    (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n)
    (paid : (CompactFrame.pack w (Packet.input packet p (field).bytes)).length≤TeamScales.width n (1/2)) :
    ∃ v : FragmentRows.SparseCell arena f run.val.2.2 data i.val, v.number=c ∧ v.tail=(report).bits ∧
      (v.owned (fit:=fits) (cells:=hCells)).field.values=
        List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(report).bits := by
  have stream := published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old run.val.2.2
    actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends c (report).bits rows counts
    privateAfter bases read original apart len words ptr num kept
  have order : SparseExterior.Ordered (report).supplied 0 ss := sup ▸ stream.1
  have sources : ∀ span ∈ ss, span.Reads run.val.2.2 := executing ▸ stream.2.1
  have occupied := (SignedTaskArena.windows_of_packet packet field hn hw hw' paid).1
  have extent : (SparseExterior.encode (report).supplied (report).bits 0 ss).length ≤ arena.fragments.stride :=
    occupied.trans_eq window.symm
  let v := sparseCellOfReportReturn arena banks f data alloc seed header run i c global address sup bankStart stride
    order sources extent
  refine ⟨v,rfl,rfl,?_⟩
  let pos : Fin (chosen).val.length := ⟨i.val,i.isLt.trans_eq (chosen).length.symm⟩
  let cursor := ((chosen).val.take i.val).foldl (fun a c => c.after a) q
  have reportRead : (report).BindingReadback cursor mem := returned_report_binding alloc seed run pos
  exact owned_report_values (entries:=entries) (desc:=desc) arena N cell edgeID finProdFinEquiv.toEmbedding head base old run.val.2.2
    fits hCells rows hg room pp lp place counts privateAfter input ends v report cursor reportRead global alloc.widths.symm
    address sup original apart len words ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
