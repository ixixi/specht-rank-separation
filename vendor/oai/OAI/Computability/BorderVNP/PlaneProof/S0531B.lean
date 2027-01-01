module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0499B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedReportFrame

/-! # The compact report frame recovered at the actual sparse emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator.ScheduleClock TeamContraction.ProcessorSlots

variable {w : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w} {m : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings m)

/-- The real fragment return and the installed scalar controls recover the
complete report frame. The row count is measured on the original report RAM. -/
theorem SparseEmission.issuedFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings m)).Fits w (readings m)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings m)).cells}
    (e : SparseEmission task f m fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates rows : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (count : (f).count=rows) : IssuedReportFrame task pub m offsets ctl rows := by
  have low : head+112 ≤ ctl := by
    rw [atFrame]
    apply le_trans _ addresses.controlAbove
    unfold StartupArena.next StartupArena.hbase StartupArena.ibase StartupArena.broadcastBase StartupArena.dense
    omega
  let actual := FragmentDirectoryInput.ofArena pub m task fit geometry.control words low
    (geometry.controller.trans (arena_order task).1) e.cables e.raw cells.symm addresses.endFit
  exact ⟨actual,fit,count,rfl,cells,e.cables,rfl,words,geometry⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorFragmentReportWords

/-! # Original words at a finite scalar reporter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA.Evaluator ScheduleClock
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

/-- The immutable part of the primary frame and the actual cell bank pointers
at a scalar report exit. A signed report may additionally write the descriptor count at frame word 35. -/
structure ReportWords (a : Layout) (frame : ℕ) (initial written result : ℕ → ℕ) (signed : Bool := false) : Prop where
  primary : frame+112 ≤ a.cube.header.header
  lower : ∀ x < a.cube.header.header, x≠frame+13 → x≠frame+46 → x≠frame+90 → (signed = true → x≠frame+35) → result x=initial x
  banks : ∀ c<a.cube.cells, result (a.cube.hostDirectory+c*2+1)=written (a.cube.hostDirectory+c*2+1)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- A chronological report can only touch its assigned banks and report
directories. Below those banks the opened control count is the one extra
primary word changed by the four opening passes. -/
theorem Layout.report_words {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {entry : Memory w} {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (H) frame (readings entry) w)
    (place : OpenSuffix.Placement (H) a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry) {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (dir : Reports.Directory pub opened.val.2.2 a.before banks (a.controlRows team frame offsets control live ports)
      source scalars digits) (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2) :
    ReportWords a frame initial written (readings reported.val.2.2) := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by simpa only [base] using valid
  have img := ((OpenSuffix.run (H) atFrame).sound opened.property).2
  rw [base] at img
  have opening (x : ℕ) (low : x<a.cube.cellBank) (ne : x≠frame+90) :
      readings reported.val.2.2 x=readings entry x :=
    (dir.low reported _ (bankAt.symm ▸ low)).trans ((congrFun img x).trans (a.open_image_low owner hdr place x low ne))
  obtain ⟨headBelow,_,_,hostBelow,_,_⟩ := host_order a.cube
  refine ⟨keep.primary,fun x hx n13 n46 n90 _ => (opening x (hx.trans_le headBelow) n90).trans
    (keep.lower x hx n13 n46),?_⟩
  intro c hc
  obtain ⟨first,pubEnd,link,ownerEnd,pairEnd,hostEnd,_,_⟩ := a.cube.writer_order
  have before := keep.primary
  have inTable : a.cube.publicBase ≤ a.cube.hostDirectory+c*2+1 ∧
      a.cube.hostDirectory+c*2+1 < a.cube.records := by omega
  exact (opening _ (by omega) (by omega)).trans (keep.tables _ inTable.1 inTable.2)

variable {a : Layout} {initial written result : ℕ → ℕ} {signed : Bool} (h : ReportWords a frame initial written result signed)

include h

/-- Original primary words outside the three updated counters. -/
theorem ReportWords.frame_word (j : ℕ) (old : j<112) (a13 : j≠13) (a46 : j≠46) (a90 : j≠90)
    (a35 : signed = true → j≠35 := by simp) :
    result (frame+j)=initial (frame+j) := by
  have low := h.primary
  exact h.lower _ (by omega) (by omega) (by omega) (by omega) (by intro hs; have := a35 hs; omega)

/-- The whole geometry buffer survives the report below the secondary arena. -/
theorem ReportWords.geometry (x : ℕ) (lo : frame+112 ≤ x) (hi : x<a.cube.header.header) : result x=initial x :=
  h.lower x hi (by omega) (by omega) (by omega) (by intro; omega)

/-- All native label chooser frame words remain available at the later report. -/
theorem ReportWords.labelLayout : LabelIndex.layout frame result = LabelIndex.layout frame initial := by
  dsimp only [LabelIndex.layout]
  congr 1 <;> exact h.frame_word _ (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)

/-- Endpoints decoded by the reported fragment generator are exactly the
earlier populated endpoints, including all zero-width cable slots. -/
theorem ReportWords.endpoints (e : LabelIndex.Endpoints (LabelIndex.layout frame initial) initial)
    {origin cableCount raw count : ℕ} (cables : initial (frame+6)=origin) (edges : initial (frame+7)=cableCount)
    (delivery : initial (frame+8)=raw) (entries : initial (frame+9)=count)
    (cableLow : frame+112 ≤ origin) (cableHigh : origin+3*cableCount ≤ a.cube.header.header)
    (rawLow : frame+112 ≤ raw) (rawHigh : raw+7*count ≤ a.cube.header.header) :
    LabelIndex.Endpoints (LabelIndex.layout frame result) result := by
  rw [h.labelLayout]
  constructor
  · intro i hi
    have src := (e.cables i hi).1
    have dst := (e.cables i hi).2
    change i < initial (frame+7) at hi
    rw [edges] at hi
    dsimp only [LabelIndex.cableAt,LabelIndex.layout] at src dst ⊢
    rw [cables] at src dst ⊢
    rw [h.geometry (origin+i*3) (by omega) (by omega),h.geometry (origin+i*3+1) (by omega) (by omega)]
    exact ⟨src,dst⟩
  · intro i hi
    have row := e.deliveries i hi
    change i < initial (frame+9) at hi
    rw [entries] at hi
    dsimp only [LabelIndex.deliveryAt,LabelIndex.layout] at row ⊢
    rw [delivery] at row ⊢
    rw [h.geometry (raw+i*7+4) (by omega) (by omega)]
    exact row

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellWindows

/-! # Compressed field-cell operands in the actual signed task windows

The public owner and scratch starts are read from the seven-word task table.
The fixed-stride compressed region lies strictly below that table. The
frame, scalar tail words and global call owner survive all sparse updates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator DiagonalTallyAllocation FiniteEvaluator SparseExterior CellPacket.Supplement
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0448 (output_windows)

variable (a : Layout) (team frame offsets ctl count w : ℕ) (raw : ℕ → ℕ)
variable (os : ℕ → SparseExterior.Owned)
local notation "l" => a.tasks team frame offsets ctl
local notation "sl" => batchLayout a frame ctl count

/-- Every scalar and call field needed after exterior encoding is outside
all sparse writes. Both the allocation header and the per-cell scalar tails
are true retained input ranges of the private dispatcher. -/
theorem Layout.field_windows (place : a.SparsePlacement frame ctl)
    (global : ∀ i < count, (os i).global<a.fragments.cells) (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride) :
    Reports.SparseMetaOutside l sl os ∧ (l).SourceRange ctl 8 ∧ (l).SourceRange (l).tails (l).cells ∧
      ∀ k < 8, ¬(l).outputAt (ctl+k) := by
  have ord := a.sparse_order place.cells
  have early := place.beforeControl
  have base := place.beforeBank
  have frag : a.fragments.start≤a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have below : ctl+8≤a.fragments.external := by omega
  have extent : a.before.tailWidths+a.cube.cells≤a.before.limit := by
    rw [a.before.footprint]
    change a.before.start+a.cube.cells≤a.before.start+16*a.p.report.cells+_+_
    have h := place.cells
    omega
  have old : a.fragments.limit≤a.before.tailWidths := le_rfl
  have limit : a.fragments.external≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
  have calls : a.before.limit≤(l).scratch := by
    change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells
    omega
  have tailLo : a.fragments.limit≤a.before.limit := old.trans ((Nat.le_add_right ..).trans extent)
  refine ⟨?_,⟨(below.trans limit).trans (tailLo.trans calls),.inl ((below.trans limit).trans tailLo)⟩,
    ⟨extent.trans calls,.inl extent⟩,?_⟩
  · intro i hi
    have safe {addr : ℕ} (h : inputRegion a count addr) := inputRegion_outside a frame ctl count os global width hi h
    refine ⟨fun k hk => safe (.inl (by change frame+k<a.fragments.external; omega)),
      fun k hk => safe (.inl (by change ctl+k<a.fragments.external; omega)),?_⟩
    intro c hc
    change c<a.cube.cells at hc
    refine ⟨safe (.inr (.inl ⟨?_,?_⟩)),safe (.inr (.inl ⟨?_,?_⟩))⟩
    · change a.fragments.limit≤a.before.tailWidths+c; omega
    · change a.before.tailWidths+c<a.before.limit+3*a.cube.cells; omega
    · change a.fragments.limit≤a.before.limit+3*c; omega
    · change a.before.limit+3*c<a.before.limit+3*a.cube.cells; omega
  · intro k hk
    change ¬((a.before.limit+3*a.cube.cells ≤ ctl+k ∧ _) ∨
      (∃ c < a.cube.cells, ctl+k=a.before.limit+3*c) ∨ ctl+k=frame+90)
    rintro (⟨_,_⟩|⟨c,_,_⟩|h) <;> omega

/-- The observed seven task words determine the allocator's scratch, burst
and dispatch row for the genuine compact rank. -/
private theorem task_starts (t : TypedTaskBuilder.Layout) (mem : ℕ → ℕ) (built : Memory w)
    (room : t.Room mem w) (published : readings built=t.published mem) (i : ℕ) (hi : i<t.before mem t.cells)
    (row : TypedBatch.Task) (stored : row.Stored built t.tasks i) :
    let c := TypedTaskBuilder.globalCell t mem i
    row.callRow=t.call c ∧ row.cell.scratchBase=t.scratch+t.scratchStride*c ∧
      row.cell.burstBase=t.bursts+t.burstStride*c := by
  intro c
  obtain ⟨hc,own,rank⟩ := TypedTaskBuilder.global_spec t mem hi
  change t.before mem c=i at rank
  have get (k : Fin 7) : readings built (t.tasks+7*i+k.val)=(t.row mem c)[k.val]'(by simpa only [TypedTaskBuilder.Layout.row,List.length_cons,List.length_nil] using k.isLt) := by
    have selected := t.image_word mem room hc le_rfl own k
    have fresh := room.outputs.2
    rw [rank] at selected
    rw [published,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : t.tasks+7*i+k.val≠t.frame+90)]
    exact selected
  obtain ⟨_,_,_,_,scratch,burst,call⟩ := stored
  exact ⟨call.symm.trans (get 6),scratch.symm.trans (get 4),burst.symm.trans (get 5)⟩

/-- All allocation fields for the sparse finite private cell call follow from
the real seven-word headers, their source-window endpoints and compressed
payload sizes. The global cells are recovered by compact rank. -/
theorem Layout.compressed_arenas {Site : Type} (src : ℕ → Batch.Owned Site) (built : Memory w)
    (room : (l).Room raw w) (published : readings built=(l).published raw)
    (card : count=(l).before raw (l).cells) (stored : ∀ i < count, (src i).typed.Stored built (l).tasks i)
    (global : ∀ i < count, (os i).global<a.fragments.cells)
    (width : ∀ i < count, (os i).field.bytes.length≤a.fragments.stride)
    (descriptors : ∀ i < count, (src i).typed.cell.descriptorBase+3*(src i).typed.cell.chunks.length≤a.before.limit)
    (chunks : ∀ i < count, ∀ c ∈ (src i).typed.cell.chunks, c.endSource≤a.before.limit)
    (sizes : ∀ i < count, ((os i).typed sl (src i).typed).cell.payload.length≤a.p.scratchStride ∧
      (((os i).typed sl (src i).typed).cell.burst w).length≤a.p.burstStride) :
    (l).Arenas raw w (fun i => (os i).typed sl (src i).typed) ∧
      ∀ i < count, (src i).callRow=(l).call (TypedTaskBuilder.globalCell l raw i) := by
  have starts (i : ℕ) (hi : i<count) := task_starts w l raw built room published i (card ▸ hi) (src i).typed (stored i hi)
  have below : a.fragments.counts≤a.before.limit := by
    rw [a.before.footprint]
    have before : a.before.start=a.fragments.limit := rfl
    have after : a.fragments.counts≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit]; omega
    omega
  have source (base size : ℕ) (small : base+size≤a.before.limit) : (l).SourceRange base size :=
    ⟨small.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl small⟩
  constructor
  · constructor
    · change a.before.limit+3*a.cube.cells≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega
    · exact le_rfl
    · exact le_rfl
    · exact fun i hi => starts i (card ▸ hi)
    · exact fun i hi => source _ _ (descriptors i (card ▸ hi))
    · intro i hi
      exact source _ _ ((output_windows a frame ctl count os global width i (card ▸ hi)).2.1.trans below)
    · intro i hi c hc
      have e := chunks i (card ▸ hi) c hc
      exact ⟨e.trans (by change a.before.limit≤a.before.limit+3*a.cube.cells+7*a.cube.cells; omega),.inl e⟩
    · exact fun i hi => sizes i (card ▸ hi)
  · exact fun i hi => (starts i hi).1

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSparseReportSources

/-! # The actual signed fragment rows in the native report and cell clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- Read the occupied source stream, packet width, sorted intervals and sampled tail on the
unique compact row of a global cell. The tail can contain any guess that reached the writer. -/
theorem SparseEmission.reportFields (length : Fin a.cube.cells → ℕ)
    (counts : ∀ i, (rows i).tail.length=length (rows i).number)
    (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    let z := (owned c.val).field
    z.spans=spans (f.stream (readings orig)) data c.val ∧ Ordered z.width 0 z.spans ∧ z.width<2^w ∧ z.tail.length=length c := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  dsimp only
  rw [cellRow]
  refine ⟨?_,(rows i).ordered,((orig (f.supplied+(rows i).number.val)).isLt),?_⟩
  · change spans _ _ (rows i).number.val=_
    rw [number]
  · exact (counts i).trans (congrArg length number)

end RoutingISA.FragmentRows

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch

variable {Site E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows team frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B description : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

include ownerOrder in
set_option maxHeartbeats 1800000 in
/-- The returning fragment emitter and actual seven-word sparse producer supply all
cell counts, clocks' indexed source arrays, report widths and sorted spans. The
remaining inputs are the selected network's crossing and delivery bounds, its
public count fields, and the native scanner's occupied binding and bundle rows. -/
noncomputable def SparseReportSources.ofEmitted
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (located : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I Site ns (arena.cube.cells+1)) (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (L : ReportLayout) (rs : Fin arena.cube.cells → ReportCell L) (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(rs (rows j).number).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (digits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (hidden : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (sent : BitDelivery (fun j : (c : Fin arena.cube.cells) × Fin (rs c).bundles.length => j.1) (fun _ => description) recv incoming)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=team → extra c.val=bindingRows (rs c).bundles (cursor c))
    (bundles : ∀ c, owner c=team → bundleInputs w L description (rs c).bundles (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=team}) × UsePositions (rs c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) :
    SparseReportSources Site E I P a D label recv incoming assigned team description p d R H B src f bank rows₀ mem := by
  have reads (c : Fin arena.cube.cells) (hc : owner c=team) := e.reportFields rows ownerOrder (fun j => (rs j).tailWidth) rowTail c
    ((owners c).trans hc)
  have ownerTable := roster.compressed pub built arena rows₀ mem places geom extra fp image rfl le_rfl
  have countFit : src.layout.count=(rows₀).before mem (rows₀).cells := by rw [roster.layout]; exact roster.count
  exact ⟨z,bits,N,host,ne,np,nc,edge,port,ord,cables,located,pairBound,cells,places,geom,extra,rfl,rfl,roster.count,countFit,
    data,fun c h => (reads c h).1,fun c h => (reads c h).2.1,fun c h => (reads c h).2.2.1,
    ns,template,site,arg,emit,shape,pubRoom,descRoom,L,rs,cursor,base,source,counts,digits,fun c h => (reads c h).2.2.2,
    hidden,sent,congrArg CellDispatch.Frame.count ownerTable.frame,body,owners,bind,bundles,marked,ownedRows,typed⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
