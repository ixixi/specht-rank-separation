module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0504
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0456B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPostReportWords

/-! # The signed control words read on each actual frozen report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The compacted directory and the words returned by the native fragment
launcher on this team's own report memory. -/
abbrev IssuedReportFrame {w : ℕ} (task : SignedTaskArena.Layout) (pub : Arg → Word w) (m : Memory w)
    (offsets ctl rows : ℕ) : Prop :=
  let out := readings m
  ∃ fr : FragmentDirectoryInput pub m,
    (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ fr.layout.count=rows ∧
    fr.bucket=task.fragments.bucket (fr.layout.stream out).length ∧ task.fragments.cells=fr.layout.cells ∧
    fr.layout.host.count=task.cube.cables ∧ fr.control=ctl ∧
    (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧ FragmentRows.SparseGeometry task fr.layout offsets ctl

/-- Read the six post-report conditions directly from the compacted directory
at the returned memory. The row count is the one consumed by the native
fragment program. -/
theorem FragmentDirectoryInput.postReportWords {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    (fr : FragmentDirectoryInput pub m) (task : SignedTaskArena.Layout) {offsets ctl num : ℕ}
    (compacted : fr.layout.count=num) (cells : task.fragments.cells=fr.layout.cells)
    (cables : fr.layout.host.count=task.cube.cables)
    (controls : ∀ i : Fin 37, readings m (ctl+i.val)=task.controls i.val)
    (sparse : FragmentRows.SparseGeometry task fr.layout offsets ctl) (room : num ≤ task.cube.maxRows) :
    let head := (pub 0).val
    let out := readings m
    let actual := FragmentRows.Layout.fromFrame head out
    actual.Fits w out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro head out actual
  have atFrame : fr.layout=actual := fr.loaded
  refine ⟨atFrame ▸ fr.fit, ?_, controls, atFrame ▸ cables, ?_, ?_⟩
  · exact (congrArg FragmentRows.Layout.control atFrame).symm.trans sparse.control
  · exact (congrArg FragmentRows.Layout.count atFrame).symm.le.trans (compacted.trans_le room)
  · exact (congrArg FragmentRows.Layout.cells atFrame).symm.trans cells.symm

end RoutingISA.Evaluator.ScheduleClock

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena
open TeamContraction TeamContraction.ProcessorSlots GeometryAdvice BorderVNP.Cube BorderVNP.Cube.Physical
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- On the chosen frozen task, the reserved row table contains all public
directory entries. Each returning visited report thus has its complete
fragment frame, including an empty compacted directory. -/
theorem JointSchedule.frozen_post_report_words (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
    (pp lp : ℕ → ℕ × ℕ) {offsets ctl R : ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n (b.physical.word n)) :
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ (u : Fin (R+1)) (p : (U u).Prefix task.id),
    let pub := (U u).pub
    let head := (pub 0).val
    let reported := (PinStart.visits task.id U p).reports.val.2.2
    let out := readings reported
    let actual := FragmentRows.Layout.fromFrame head out
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length →
    actual.Fits (b.physical.word n) out ∧ out (head+92)=ctl ∧ (∀ i : Fin 37, out (ctl+i.val)=task.controls i.val) ∧
      actual.host.count=task.cube.cables ∧ out (head+9)≤task.cube.maxRows ∧ out (head+11)=task.cube.cells := by
  intro task u p pub head reported out actual receipt
  obtain ⟨fr,_,count,_,cells,cables,_,controls,geo⟩ := receipt
  exact fr.postReportWords task count cells cables controls geo
    ((dir.directory_length_le pp lp).trans (Nat.le_add_right dir.candidates (task.cube.header.d.choose 2)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorRetainedClockGeometry

/-! # The public geometry counts used by the finite post-routing clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator Packing BorderVNP.Cube VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ScheduleClock
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

variable (a : Layout) {team frame offsets control live ports bundles b : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (hdr : Fin bundles → BottomReports.BundleHeader)
local notation "H" => a.openInputs team frame offsets control live ports bundles b owner hdr

/-- The published label chooser and later host scan use precisely the same
cable count. The three remaining opening-loop lengths fit in the physical
word array of the retained emitter, including its private controls and tail. -/
theorem Layout.retained_open_counts {initial written ready : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention a.cube frame initial written ready)
    (liveCount controls packetWords : ℕ) :
    let out := a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells bundles liveCount+
      ((a.cube.cells+(bundles+a.cube.cells))+(controls+packetWords)))
    (HostScatter.Layout.fromFrame frame ready).count=(LabelIndex.layout frame initial).cableCount ∧
      (H).bundles.cells ≤ out ∧ (H).bundles.bundles ≤ out ∧ (H).control.cells ≤ out ∧ packetWords ≤ out := by
  intro out
  have base := keep.primary
  refine ⟨keep.lower (frame+7) (by omega) (by omega) (by omega),?_⟩
  change a.cube.cells ≤ out ∧ bundles ≤ out ∧ a.cube.cells ≤ out ∧ packetWords ≤ out
  dsimp only [out]
  omega

/-- The physical task columns lie in the same public power-of-two buffer as
the actual packet geometry template, including the degenerate empty grid. -/
theorem Layout.retained_cell_fit {E I Orig : Type} {s : ℕ}
    (T : CellPacketGeometry.LiveWords.Template E I Orig s a.cube.cells) (team frame offsets control : ℕ) :
    (a.tasks team frame offsets control).cells ≤ 2^T.publicDepth := by
  change a.cube.cells ≤ 2^T.publicDepth
  exact (Nat.le_add_right a.cube.cells T.atoms.length).trans ((Nat.le_add_right _ _).trans T.sort_rooms.1)

variable {w : ℕ} {s : Bank w} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {entry : Memory w}
    {initial written : ℕ → ℕ} (base : (pub 0).val=frame)
    (keep : CubeAllocation.HostRetention a.cube frame initial written (readings entry))
    (valid : OpenSuffix.Ready (a.openInputs team frame offsets control live ports bundles b owner hdr) frame (readings entry) w)
    (place : OpenSuffix.Placement (a.openInputs team frame offsets control live ports bundles b owner hdr)
      a.cube a.before frame (readings entry))
    (opened : Returns OpenSuffix.code pub mac s entry)
    {banks : CellBanks.Layout} {scalars digits : ℕ} {source : ℕ → ℕ}
    (directory : Reports.Directory pub opened.val.2.2 a.before banks
      (a.controlRows team frame offsets control live ports) source scalars digits)
    (bankAt : banks.bankStart=a.cube.cellBank)
    (reported : Returns prepareReports pub mac opened.val.2.1 opened.val.2.2)
    (fr : FragmentDirectoryInput pub reported.val.2.2)

include base keep valid place directory bankAt in
/-- On every actual open and scalar-report return, the three sparse input scans
use exactly the earlier charged public chooser counts, including holes in the
cable table and only populated delivery rows. The report matrix can be arbitrary. -/
theorem Layout.retained_fragment_counts :
    fr.layout.host.count=(LabelIndex.layout frame initial).cableCount ∧
      fr.layout.count=(LabelIndex.layout frame initial).deliveryCount ∧
      fr.layout.cells=(LabelIndex.layout frame initial).cells := by
  have atFrame : OpenSuffix.Ready (H) (pub 0).val (readings entry) w := by
    simpa only [base] using valid
  have read : readings opened.val.2.2=(H).image (pub 0).val (readings entry) :=
    ((OpenSuffix.run (H) atFrame).sound opened.property).2
  have image : readings opened.val.2.2=(H).image frame (readings entry) :=
    read.trans (congrArg (fun z => (H).image z (readings entry)) base)
  have preserves (j : ℕ) (old : j<112) (h13 : j ≠ 13) (h46 : j ≠ 46) (h90 : j ≠ 90) :
      readings reported.val.2.2 (frame+j)=initial (frame+j) := by
    have rb := keep.primary
    have low : frame+j<a.cube.cellBank := (show frame+j < a.cube.header.header by omega).trans_le (host_order a.cube).1
    exact (directory.low reported _ (bankAt.symm ▸ low)).trans ((congrFun image _).trans
      ((a.open_image_low owner hdr place _ low (by omega)).trans (keep.lower _ (by omega) (by omega) (by omega))))
  rw [fr.loaded]
  change readings reported.val.2.2 ((pub 0).val+7)=initial (frame+7) ∧
    readings reported.val.2.2 ((pub 0).val+9)=initial (frame+9) ∧
    readings reported.val.2.2 ((pub 0).val+11)=initial (frame+11)
  rw [base]
  exact ⟨preserves 7 (by decide) (by decide) (by decide) (by decide),
    preserves 9 (by decide) (by decide) (by decide) (by decide),
    preserves 11 (by decide) (by decide) (by decide) (by decide)⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedGlobalSparseLaunch

/-! # Physical signed report rows in the global call directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA FragmentRows SparseExterior DiagonalTallyAllocation Diagonal.ExternalSew.Fragments

/-- The signed scanner has already written the exact bit tail and tail width.
Appending these returned words to the routed physical spans constructs the
live row consumed by the sparse exterior encoder. -/
noncomputable def ReportCell.BindingReadback.sparseRow {w i : ℕ} {orig : Memory w} {l : ReportLayout}
    {report : ReportCell l} {cursor : ReportCursor} (readback : report.BindingReadback cursor (readings orig))
    (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (data : ℕ → ℕ → Bool)
    (cell : report.number < a.fragments.cells) (sameWidth : a.before.tailWidths=l.tailWidths)
    (bank : readings orig (f.host.cells+2*report.number+1)=report.external)
    (placed : report.external=a.cube.cellBank+report.number*a.cube.cellStride)
    (width : readings orig (f.supplied+report.number)=report.supplied)
    (full : report.supplied+report.tailWidth≤a.cube.cellStride)
    (six : readings orig (a.before.six+6*i)=report.number ∧ readings orig (a.before.six+6*i+2)=report.supplied)
    (ordered : Ordered report.supplied 0 (spans (f.stream (readings orig)) data report.number))
    (sources : ∀ z ∈ spans (f.stream (readings orig)) data report.number, z.Reads orig)
    (extent : (encode report.supplied report.bits 0 (spans (f.stream (readings orig)) data report.number)).length≤a.fragments.stride) :
    SparseCell a f orig data i := by
  refine ⟨⟨report.number,cell⟩,report.bits,bank.trans placed,?_,six.1,six.2.trans width.symm,?_,?_,sources,?_,?_⟩
  · simpa only [width,ReportCell.bits_length] using full
  · simpa only [sameWidth,ReportCell.bits_length] using readback.width
  · simpa only [width] using ordered
  · intro j hj
    change readings orig (readings orig (f.host.cells+2*report.number+1)+readings orig (f.supplied+report.number)+j) = _
    rw [bank,width]
    have read := readback.bits (⟨j,by simpa using hj⟩ : Fin (report.bits.map Bool.toNat).length)
    simpa only [List.getElem_map] using read
  · simpa only [width] using extent

end DiagonalTallyCellReports

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SignedTaskArena SparseExterior TypedTaskBuilder
open Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)

variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)

/-- Label the actual compact received rows by their global cells. Values
outside this team's owner scan never enter a call on that processor. -/
noncomputable def SparseEmission.globalCells : ℕ → SparseExterior.Owned :=
  Function.extend (fun i : Fin num => idx i.val) (fun i => (rows i).owned (fit:=fit) (cells:=cells))
    (fun c => ⟨c,0,0,⟨0,[],[]⟩⟩)

/-- Looking up a compact task by its genuine global cell recovers its physical sparse row. -/
theorem SparseEmission.globalCells_at (i : Fin num) :
    e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
      rows (idx i.val) = (rows i).owned (fit:=fit) (cells:=cells) := by
  apply Function.Injective.extend_apply
  apply StrictMono.injective
  intro j k lt
  exact global_strict (R).toLayout (readings e.output) lt k.isLt

local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e rows

include ownerOrder in
/-- The actual bucket bounds, dense bank and received report imply all five
per-cell word/area obligations of the signed argument producer at each
global cell assigned to this team, including on nonpassing reports. -/
theorem SparseEmission.globalCells_bounds (c : ℕ) (hc : c < (R).cells) (belongs : (R).owner (readings e.output) c=(R).team) :
    let z := field c
    z.global=c ∧ z.field.bytes.length≤a.fragments.stride ∧ z.first+z.field.spans.length≤a.fragments.capacity ∧
      z.dense+z.field.width+z.field.tail.length≤a.fragments.start ∧
      ∀ r ∈ z.field.spans, r.source+r.bits.length≤a.fragments.start := by
  let i := (R).before (readings e.output) c
  have hi : i<num := (R).toLayout.before_strict (readings e.output) hc belongs
  let j : Fin num := ⟨i,hi⟩
  have atCell : idx j.val=c := global_at (R).toLayout (readings e.output) hc belongs
  have atRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j
  rw [atCell] at atRow
  simp only [atRow]
  let row := rows j
  have src := owned_bank_bounds a f (readings orig) row.number data row.tail row.bank row.full row.ordered
  exact ⟨(ownerOrder j).trans atCell,row.extent,e.triples_bound data row.number,src.2,src.1⟩

include ownerOrder in
/-- At every compact task the sparse writer starts on the real post-patch
memory with precisely the record indexed by the global call directory. -/
theorem SparseEmission.globalCells_initial {Site : Type} {u v k : ℕ}
    (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (placement : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) :
    ∀ i < num, (field (idx i)).Initial (batchLayout a frame ctl num) i patch.memory := by
  intro i hi
  let j : Fin num := ⟨i,hi⟩
  change (field (idx j.val)).Initial _ _ _
  rw [e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows j]
  exact e.initial_in_patch patch placement geo high hi (rows j) (ownerOrder j)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparsePatchedCells

/-! # Field-cell preparation on the actual patched and compressed RAM

The original chunk headers and private sections are read before the
supplemental splice. The sparse writer then replaces the exterior operands.
The same returned memory gives the owner, scalar report lengths, packet
descriptors and compressed bits required by the two finite private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA Evaluator CellPacket CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w} (X : Inputs pub m)

/-- Frame, count and scalar tail fields at the actual RAM after the supplemental patch. -/
structure PatchedFields (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (mem : Memory w) : Prop where
  frame : l.Fields (readings mem)
  width : readings mem (l.frame+30)=w
  count : readings mem (l.frame+90)=l.before raw l.cells
  owners : ∀ c < l.cells, readings mem (l.call c)=l.owner raw c
  tails : ∀ c < l.cells, readings mem (l.tails+c)=raw (l.tails+c)

/-- Transport the genuine task publication through the supplemental stores.
The rank and owner words come from the native builder on the exact stable
bucket image. The tail words remain the actual per-global-cell report sizes. -/
theorem Inputs.patched_fields {Site : Type} (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (merge : X.merge=fun i => (src i).cell)
    (width : X.bucketImage (X.tasks.frame+30)=w)
    (control : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k))
    (apart : Reports.MetaOutside X.tasks X.count src) : PatchedFields X.tasks X.bucketImage X.patched := by
  let l := X.tasks
  have built := X.built_words ready mac s
  have keep (a : ℕ) (h : ∀ i < X.count, (src i).cell.Outside a) :
      readings X.patched a=l.published X.bucketImage a := by
    have original := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count)
      a (fun i _ hi => merge ▸ h i hi))
    exact original.trans (congrFun built a)
  have frame (k : ℕ) (hk : k < 112) (ne : k≠90) :
      readings X.patched (l.frame+k)=X.bucketImage (l.frame+k) :=
    (keep _ (fun i hi => (apart i hi).1 k hk)).trans (l.published_field X.bucketImage ready.taskRoom ne hk)
  have header (k : ℕ) (hk : k < 8) : readings X.patched (l.control+k)=X.bucketImage (l.control+k) :=
    (keep _ (fun i hi => (apart i hi).2.1 k hk)).trans (Batch.task_published_outside l X.bucketImage _ (control k hk))
  have live : l.Fields (readings X.patched) := by
    obtain ⟨a,b,c,d,e,f,g,h⟩ := ready.taskFields.outer
    obtain ⟨i,j,k,p,q,r,t,v⟩ := ready.taskFields.header
    exact ⟨⟨(frame 0 (by decide) (by decide)).trans a,(frame 7 (by decide) (by decide)).trans b,
      (frame 14 (by decide) (by decide)).trans c,(frame 15 (by decide) (by decide)).trans d,
      (frame 72 (by decide) (by decide)).trans e,(frame 87 (by decide) (by decide)).trans f,
      (frame 89 (by decide) (by decide)).trans g,(frame 92 (by decide) (by decide)).trans h⟩,
      ⟨(header 0 (by decide)).trans i,(header 1 (by decide)).trans j,(header 2 (by decide)).trans k,
       (header 3 (by decide)).trans p,(header 4 (by decide)).trans q,(header 5 (by decide)).trans r,
       (header 6 (by decide)).trans t,(header 7 (by decide)).trans v⟩⟩
  refine ⟨live,(frame 30 (by decide) (by decide)).trans width,?_,?_,?_⟩
  · exact (keep _ (fun i hi => (apart i hi).1 90 (by decide))).trans (Function.update_self ..)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).2)).trans (l.published_owner X.bucketImage ready.taskRoom hc)
  · intro c hc
    exact (keep _ (fun i hi => ((apart i hi).2.2 c hc).1)).trans
      (Batch.task_published_outside l X.bucketImage _ (ready.taskRoom.input c hc _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))))

/-- Genuine patched task headers, original descriptors and private chunk
sources suffice for both finite calls at the computed compressed memory. -/
theorem Inputs.cells_prepared {Site : Type} {F : Type*} [Fintype F] {n : ℕ}
    (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (src : ℕ → Batch.Owned Site) (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (merge : X.merge=fun i => (src i).cell) (width : X.bucketImage (X.tasks.frame+30)=w)
    (controlClear : ∀ k < 8, ¬X.tasks.outputAt (X.tasks.control+k)) (splice : Reports.MetaOutside X.tasks X.count src)
    (count : X.count=X.tasks.before X.bucketImage X.tasks.cells) (total : X.exterior.count=X.count)
    (table : X.exterior.tasks=X.tasks.tasks)
    (original : ∀ i < X.count, ScheduleClock.MergeFields (src i) X.tasks.tasks X.controls i X.built)
    (ranges : ScheduleClock.MergeRanges src X.count X.tasks.tasks X.controls)
    (safe : SparseExterior.Protected X.exterior X.owned (fun i => (src i).typed))
    (apart : Reports.SparseMetaOutside X.tasks X.exterior X.owned)
    (arenas : X.tasks.Arenas X.bucketImage w (fun i => (X.owned i).typed X.exterior (src i).typed))
    (control : X.tasks.SourceRange X.tasks.control 8) (tails : X.tasks.SourceRange X.tasks.tails X.tasks.cells)
    (call : ∀ i < X.count, (src i).callRow=X.tasks.call (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (zero : ∀ i < X.count, (src i).extra=[])
    (field : ∀ i < X.count, (X.owned i).field=fields (TypedTaskBuilder.globalCell X.tasks X.bucketImage i))
    (data : ∀ i < X.count, (X.owned i).field.tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < X.count, X.bucketImage (X.tasks.tails+TypedTaskBuilder.globalCell X.tasks X.bucketImage i)=
      (FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < X.count, 2*digits i*Fintype.card F < CompactMachine.nativeClock n)
    (cap : ∀ i < X.count, (((X.owned i).typed X.exterior (src i).typed).cell.burst w).length≤TeamScales.width n (1/2))
    (legal : ∀ i < X.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (X.owned i).field ≤ n^25) :
    let cells := Reports.sparseInputs X.tasks X.bucketImage (fun i => (X.owned i).supplemental X.exterior (src i)) fields digits claims
    Cells.Prepared cells pub X.imageMemory n (.sparse fields) ∧
      ∀ c < X.tasks.cells, readings X.imageMemory (X.tasks.call c)=X.tasks.owner X.bucketImage c := by
  intro cells
  let ret := (return_unique X ready mac s).exists.choose
  have final := (return_facts X ready ret).2.2
  have wordEq := X.eq_imageMemory ret.val.2.2 final
  have post : readings X.imageMemory=X.image := wordEq ▸ final
  have scalars := X.patched_fields ready mac s src merge width controlClear splice
  have source (i : ℕ) (hi : i < X.exterior.count) :
      (src i).typed.Stored X.patched X.exterior.tasks i ∧
      WordsAt (readings X.patched) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks) ∧
      ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings X.patched) := by
    rw [Inputs.patched,merge,table]
    exact ranges.sources X.built original i (total ▸ hi)
  have readyCells := Reports.sparsePrepared pub X.patched X.imageMemory X.tasks X.bucketImage src X.exterior
    X.owned fields digits claims ready.taskFrame scalars.frame scalars.width scalars.count (total.trans count) table post
    safe apart ready.taskRoom arenas control tails (fun i hi => (source i hi).1)
    (fun i hi => (source i hi).2.1) (fun i hi => (source i hi).2.2) scalars.owners
    (total ▸ call) (total ▸ zero) (total ▸ field) (fun i hi => field i (total ▸ hi) ▸ data i (total ▸ hi))
    (fun i hi => (scalars.tails _ (TypedTaskBuilder.global_spec X.tasks X.bucketImage (count ▸ total ▸ hi)).1).trans (tail i (total ▸ hi)))
    (total ▸ scalar) (total ▸ cap) (total ▸ legal)
  refine ⟨readyCells,?_⟩
  intro c hc
  have actual := SparseExterior.written_preserve X.exterior X.owned (readings X.patched) (i:=0)
    (Nat.zero_le X.exterior.count) (X.tasks.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
  exact (congrFun post _).trans (actual.trans (scalars.owners c hc))

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end
