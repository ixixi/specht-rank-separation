module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0540
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0477B
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0539
public import OAI.Computability.BorderVNP.PlaneProof.S0514B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProducedSections

/-! # Source intervals of the actual signed sparse tasks

The public packet supplies the geometry beneath the sorted marker bank. Each
opaque chunk instead uses its receiving site's bounded slot. After the two
sources are concatenated, only the per-cell supplement and its merged count
address the later report allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0480B (chunk_intervals)

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw p geom extra
local notation "num" => (R).before raw (R).cells

/-- In native owner order every row of the genuine descriptor prefix and all
supplemental/merged operands lie in the sparse writer's protected source regions.
Only opaque slots that occur in a particular cell's packet require a bound. -/
theorem Layout.produced_signed_sections (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1 =
      3*((p c).parts.length+3))
    (publicEnd : ∀ c < (R).cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (p c).boxes →
      (p c).slot j+(p c).headerWidth+(boxBody ((p c).factors j)).length ≤ a.fragments.external)
    (supp : ∀ c < (R).cells, ((extra c).flatMap record).length ≤ (R).stride)
    (ends : ∀ i < num, (src i).placed.descriptorBase+(descriptors (prefixChunks (src i).placed)).length=(src i).layout.tail)
    {i : ℕ} (hi : i < num) : a.CellSections (src i) := by
  let c := globalCell (R).toLayout raw i
  have hc : c < (R).cells := (global_spec (R).toLayout raw hi).1
  have order := a.sparse_order place.cells
  have stop : a.fragments.start ≤ a.fragments.external := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]
    omega
  have sorted : (R).sorted+(R).padded ≤ a.fragments.external :=
    place.sortedBank.trans (order.1.trans (order.2.1.trans stop))
  have positions := produced_addresses R raw p geom extra room hi span
  have whole : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have atEnd := publicEnd c hc
  rw [whole,List.flatMap_append,List.flatMap_singleton] at atEnd
  simp only [Part.publicBuffer,List.length_append] at atEnd
  have old := chunk_intervals (p c).slot (p c).headerWidth (p c).factors (prefixParts (p c)) (p c).publicBase
    (R).sorted 0 a.fragments.external (by omega) (by
      intro j member
      have inside : Sum.inr j ∈ (p c).boxes := by
        obtain h | h := List.mem_cons.mp member
        · contradiction
        · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
          cases b with
          | inl fs => contradiction
          | inr k => cases eq; exact hb
      exact ⟨Nat.zero_le _,slots c hc j inside⟩)
  have lower : a.fragments.limit ≤ a.before.supplement := Nat.le_add_right ..
  have total := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt (hc.trans_le place.cells))
  rw [Nat.succ_mul] at total
  change c*a.before.bound.supplementStride+a.before.bound.supplementStride ≤ a.before.bound.cells*a.before.bound.supplementStride at total
  have tail : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride ≤ a.before.limit := by
    change a.before.counters ≤ a.before.limit
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have upper := supp c hc
  change ((extra c).flatMap record).length ≤ a.before.bound.supplementStride at upper
  refine ⟨ends i hi,positions.2.2.1.le.trans sorted,?_,?_,?_,?_⟩
  · intro chunk member
    rcases old chunk member with lo | ⟨_,h⟩
    · exact lo.trans ((Nat.le_add_right ..).trans sorted)
    · exact h
  · change geom c+1+((p c).rows.flatMap record).length+(fieldList vector (p c).reports).length ≤ a.fragments.external
    rw [geometry c hc]
    simp only [fieldList,List.length_cons] at atEnd ⊢
    omega
  · change a.fragments.limit ≤ a.before.merged+c ∧ a.before.merged+c+1 ≤ a.before.limit
    have bound : c+1 ≤ a.cube.cells := hc
    have merged := order.2.2.1
    have later := order.2.2.2.1
    have last := order.2.2.2.2.1
    omega
  · change a.fragments.limit ≤ a.before.supplement+a.before.bound.supplementStride*c ∧
      a.before.supplement+a.before.bound.supplementStride*c+((extra c).flatMap record).length ≤ a.before.limit
    rw [Nat.mul_comm a.before.bound.supplementStride c]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSparsePreparedReports

/-! # The charged report scanner on the selected global source-cell order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0435B (redecode redecodeCell)

/-- Changing the sampled digits of a report assignment preserves every input
condition at the scanner entry, even when the new digits will fail in the cell. -/
theorem PreparedReportInput.of_same {w description : ℕ} {L : ReportLayout} {pub : Arg → Word w}
    {m : Memory w} {cs ds : List (ReportCell L)} {q : ReportCursor}
    (seed : PreparedReportInput pub m cs q description) (same : eraseReportBits cs=eraseReportBits ds) :
    PreparedReportInput pub m ds q description := by
  have count : cs.length=ds.length := by
    simpa only [eraseReportBits,tapeCells_length] using congrArg List.length same
  refine ⟨seed.framePointer,seed.first,count ▸ seed.seeded,seed.frameRoom,seed.controlRoom,count ▸ seed.headerRoom,
    seed.rawRoom,?_⟩
  intro tape
  have words : tapeCells tape 0 cs=tapeCells tape 0 ds := by
    simpa only [eraseReportBits,redecode] using congrArg (tapeCells tape 0) same
  exact words ▸ seed.inputs tape

/-- The erasure used by the native report scanner ignores an independently
chosen input tape and offset at every cell of the selected list. -/
theorem eraseReportBits_localTapes {α : Type*} {L : ReportLayout} (indices : List α) (source : α → ReportCell L)
    (tape : α → ℕ → Bool) (start : α → ℕ) :
    eraseReportBits (indices.map fun i => (source i).withTape (tape i) (start i)) =
      eraseReportBits (indices.map source) := by
  have aux (p : ℕ) : tapeCells (fun _ => false) p (indices.map fun i => (source i).withTape (tape i) (start i)) =
      tapeCells (fun _ => false) p (indices.map source) := by
    induction indices generalizing p with
    | nil => rfl
    | cons i is ih => simp only [List.map_cons,tapeCells,redecodeCell,ReportCell.withTape_tailWidth,ih]
  exact aux 0

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Read the arrays of the same sparse submission after transporting its
existential witness across a reached prefix. The native scanner's rows retain
both their candidate values and their original allocation shapes. -/
structure SparseReportSources.LocalReadback (geometry : ℕ → ℕ) (places : ℕ → CellPacket.Placed Site)
    (extra : ℕ → List CellSparse.Record) (submitted : ℕ → SparseExterior.Owned) {layout : ReportLayout}
    (atCell : Fin a.cells → ReportCell layout) (original sampled : List (ReportCell layout)) : Prop where
  /-- The selected scanner's native count and use field layout. -/
  layoutEq : S.layout=layout
  /-- Global placed sparse packets, before compaction by owner. -/
  placedEq : S.places=places
  /-- Addresses of the original public geometry. -/
  geometryEq : S.geometry=geometry
  /-- Exact emitted supplemental records. -/
  extraEq : S.extra=extra
  /-- Raw physical field proposal at every owned global ordinal. -/
  cellsEq : S.cells=submitted
  /-- All sampled report digits on the underlying uncompressed cell array. -/
  reportsEq : HEq S.reports atCell
  /-- The local scanner enumerates the same candidate sequence as the typed packets. -/
  sampledEq : HEq (S.reportRows (team:=team)) sampled
  /-- The original report allocation is valid on this exact selected array. -/
  same : HEq (eraseReportBits original) (eraseReportBits (S.reportRows (team:=team)))

/-- The charged scanner sees the increasing global-cell list produced by its
actual owner scan. Only the entries retained in this team enter the list. -/
theorem SparseReportSources.reportRows_scan (atCell : ℕ → ReportCell S.layout) (who : ℕ → ℕ)
    (names : ∀ c : Fin a.cells, who c.val=owner c)
    (rows : ∀ c, owner c=team.val → S.reports c=atCell c.val) :
    S.reportRows=((List.range a.cells).filter (fun c => decide (who c=team.val))).map atCell := by
  let ord := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  let ids := List.ofFn fun i : Fin (l.before mem l.cells) => globalCell l.toLayout mem i.val
  have same : S.reportRows=ids.map atCell := by
    simp only [SparseReportSources.reportRows,ids,List.map_ofFn,Function.comp_def]
    apply congrArg List.ofFn
    funext i
    exact (rows (ord i).val (ord i).property).trans (congrArg atCell
      (SparseExterior.programOrder_val l mem owner team.val S.cellCount S.teamID S.owners i))
  apply same.trans
  apply congrArg (List.map atCell)
  apply (globalCell_prefix l.toLayout mem l.cells le_rfl).trans
  rw [S.cellCount]
  apply List.filter_congr
  intro c hc
  have bound : c<a.cells := List.mem_range.mp hc
  rw [S.teamID,show l.owner mem c=who c from (S.owners ⟨c,bound⟩).trans (names ⟨c,bound⟩).symm]

/-- If the cell list of the charged native scan is a sampled version of the
returned physical source list, it uses that source's actual scanner input. -/
theorem SparseReportSources.preparedReports {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (cs : List (ReportCell S.layout)) (seed : PreparedReportInput pub buf cs q description)
    (picked : ∀ c, owner c=team.val → S.reports c=source c.val)
    (same : eraseReportBits cs=eraseReportBits (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source)) :
    PreparedReportInput pub buf S.reportRows q description := by
  apply seed.of_same
  rw [S.reportRows_scan source who names picked]
  exact same

/-- On a genuine sampled cell list the four controls and all its candidate-
dependent inputs are those of the source scan, in its original global order. -/
theorem SparseReportSources.preparedAtLocalTapes {buf : Memory w} {q : ReportCursor}
    (source : ℕ → ReportCell S.layout) (who : ℕ → ℕ) (names : ∀ c : Fin a.cells, who c.val=owner c)
    (seed : PreparedReportInput pub buf (((List.range a.cells).filter (fun c => decide (who c=team.val))).map source) q description)
    (tape : ℕ → ℕ → Bool) (start : ℕ → ℕ)
    (picked : ∀ c, owner c=team.val → S.reports c=(source c.val).withTape (tape c.val) (start c.val)) :
    PreparedReportInput pub buf S.reportRows q description := by
  exact S.preparedReports (fun i => (source i).withTape (tape i) (start i)) who names _ seed picked
    (eraseReportBits_localTapes _ source tape start).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentArgumentInputArena

/-! # Real public argument inputs on the signed fragment and task arenas -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Place the emitter, stable bucket and task builder in the actual signed
argument stage. The final sparse continuation is queried at its own builder's
published image for each returning bucket memory. -/
noncomputable def ArgumentInput.ofOwnedArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m := by
  have order := a.sparse_order place.cells
  have below : ctl+37 ≤ a.fragments.quads := place.beforeBank.trans (order.1.trans order.2.1)
  have src := task_inputs_of_return_owned pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  exact ⟨FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high,
    task,rfl,fun x => (src x).1,fun x => (src x).2,continuation⟩

/-- Construct the public argument input when every cell extent is already fitted. -/
noncomputable def ArgumentInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9) ≤ a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k < 2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (continuation : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m,
      ∀ result : Memory w, readings result=(task).published (readings x.val.2.2) → SparseCallInput pub result) :
    ArgumentInput pub mac s m :=
  ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) continuation

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedHostSupply

/-! # The scattered endpoint and free-literal words after the signed report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation
open FiniteEvaluator CompactMachine

/-- The public controls and the actual report scanner after an owned return. The
returned report may serve a fit proof before its sparse argument writer is run. -/
structure ReportsThrough {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The host copies and public cell controls start at the returning owned registers and memory. -/
  controls : Returns SignedPrep.controls pub mac s m
  /-- The cell report scanner starts from that actual control return. -/
  reports : Returns prepareCellReports pub mac controls.val.2.1 controls.val.2.2

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac s m) {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem ReportsThrough.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings m) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings m))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings V.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings m) (cs[i.val].external+j.val) := by
  rw [returned_report_supply alloc seed V.reports i j]
  have member : cs[i.val]∈cs := List.getElem_mem _
  have low := (alloc.banksOrdered cs[i.val] member).1
  rw [alloc.widths] at low
  change cs[i.val].external+cs[i.val].supplied+cs[i.val].tailWidth≤pre.start at low
  have below : cs[i.val].external+j.val<pre.start := by have bound := j.isLt; omega
  have window : pre.start ≤ pre.four ∧ pre.start≤pre.six ∧ pre.start≤pre.ranges ∧ pre.start≤pre.bundleTable := by
    simp only [BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,
      BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
    omega
  apply HostScatter.read_host_after_controls H ready V.controls.property
  · exact Or.inl (below.trans_le (placed.ranges ▸ window.2.2.1))
  · exact Or.inl (below.trans_le (placed.bundles ▸ window.2.2.2))
  · rw [CellControlRows.Layout.outputs,placed.four,placed.six,ready.controlBase,seed.framePointer]
    have frame := alloc.frameBefore
    have bank := (alloc.receiving cs[i.val] member).1
    simp only [CellBanks.Layout.bank] at bank
    omega


/-- Discard the argument return from an already completed signed visit. -/
def Visits.throughReports {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (V : Visits id pub mac s m) : ReportsThrough pub mac V.owned.val.2.1 V.owned.val.2.2 :=
  ⟨V.controls,V.reports⟩

variable {n b h copies symbols : ℕ} {id : TableEntry n b h copies symbols → ℕ}
    (visit : Visits id pub mac s m)

/-- Every supplied source word remains exactly the one copied by the
host from its selected packet or singleton. This compares the actual
intermediate host image with the actual memory after both later blocks. -/
theorem Visits.report_host_word (a : CubeArena.Layout) (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings visit.owned.val.2.2) w)
    (placed : OpenSuffix.Placement H a pre (pub 0).val (readings visit.owned.val.2.2))
    (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub visit.controls.val.2.2 cs q description)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings visit.reports.val.2.2 (cs[i.val].external+j.val) =
      OpenSuffix.hostImage (pub 0).val (readings visit.owned.val.2.2) (cs[i.val].external+j.val) := by
  exact visit.throughReports.report_host_word a H ready placed alloc seed i j

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReferenceCalibration

/-! # The calibrated reference route on the common geometric cell owners -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube BorderVNP.Cube.Physical Tally LocalRow CubeHeaderInstall JointHeader PackedHistoryCircuit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {header : ℕ}
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ}
variable {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
variable {startReg endReg : Fin (R+1) → Bank w} {initial final : Fin (R+1) → Memory w}
variable {log : Fin (R+1) → List (TeamRAM.Event w)} {dst ib hb sb : Fin (R+1) → ℕ}
variable {guess : Fin (R+1) → ℕ → Bool}

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (List.length (D.directory pp lp)+ar.header.d.choose 2)
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "PF" => fun u => G.processorFields u pin ext (ib u) (hb u) (sb u)
local notation "BF" => fun u => G.transferFrame u header (dst u)

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000

/-- At a genuine reference return, use the geometric owner function on all valid physical cells.
The calibration follows the populated directory, so its capacity and word bounds extend to
this common representation, including headers with zero-width live rows. -/
theorem signed_reference_writer_layout {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    (H : ∀ u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub u) (mac u) (startReg u) (initial u)
      (log u) (endReg u) (final u))
    (base : ∀ u,(pub u 0).val=frame)
    (pointers : ∀ u,TablePointers tab (readings (initial u)))
    (sources : ∀ u,ProfileRouteInputs ((PF) u) ((BF) u) (pub u) (guess u) (initial u))
    (inputRoom : ∀ u,((PF) u).header.length≤frame)
    (subRoom : ∀ u,frame+13 < ib u ∧ ib u+((PL) u).count ≤ ar.header.header)
    (frameFit : ∀ u, ((BF) u).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (widths : I → ℕ)
    (slotted : Memory w) (dest : ℕ) (P : SlottedWriter ar D pp lp ((PL) 0) (pub 0) slotted dest cell id widths)
    (published : initial 0 = Packing.Directory.ISA.publish slotted (pub 0 0).val dest (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (sourceTeams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headerRoom : (header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=slotted)
      (base:=dest) ((BF) 0) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r scale))
    (representative : ℕ → Fin (R+1)) (groups : Fin ar.header.d → Fin (R+1))
    (valid : declarationInRange word) (selected : Memory w) {es reg}
    (label : Runs (pub 0) (mac 0) (.seq LabelIndex.directoryProgram NativeIntervals.prepare) (startReg 0) (initial 0) es reg selected) :
    let axis := Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1)
    let decl : LengthDeclaration ar.n ar.header.d := ⟨axis,fun p j => readCode (ar.header.cap+1) (word.2 p j)⟩
    let input := powerHeaderImage ar ((BF) 0).dst (readings selected)
    let wl := weightLayout ar frame axis.val
    let group := fun j : Fin ar.header.d => TeamNative.owner R (wl.weight input) j.val
    let owner := ar.receivingOwner frame axis R input
        let row := RouteRecords.combinedRow (D.directory pp lp) representative ar.header.blocks ar.K ar.h decl groups
    (∀ c : Fin ar.cells, owner c.val=representative c.val) → group=groups →
    (∀ u, ReturnedWriters ar D pp lp representative decl groups ((PL) u) (H u)) →
    ∃ L : WireLayout (R+1) r link, L.header=header ∧
      SharedRoutePrepared G pin ext L D pp lp representative ar.cellBank ar.cellStride tab row pub final dst ib hb sb guess := by
  intro axis decl input wl group owner row owners groupEq done
  have physical (u : Fin (R+1)) : ReturnedWriters ar D pp lp owner decl group ((PL) u) (H u) :=
    (done u).congr_tables rfl P.placement P.destinations (fun c hc => (owners ⟨c,hc⟩).symm) groupEq.symm
  obtain ⟨L,head,_,prepared,_⟩ := signed_calibrated_writer_layout fit H base pointers sources inputRoom subRoom frameFit cell id
    widths slotted dest P published processors literal sourceTeams literalRoom headerRoom old fresh gates outputs bitWidth
    off ell controls profile claims pad word room valid selected label physical
  let physicalRow := RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
  have eqn : physicalRow = row := RouteRecords.combinedRow_congr _ _ _ _ rfl
    (fun i => owners ⟨_,BankPlacement.populated_cell_lt P.placement P.destinations i⟩) groupEq
  dsimp only [physicalRow,row] at eqn
  refine ⟨L,head,?_⟩
  apply (SharedRoutePrepared.of_complete_schedules (wire:=L) H done room.teamArena.symm fit.teams
    (by rw [←eqn]; exact prepared.widths)
    (fit.tables pp lp).1 fit.ceiling (by rw [←eqn]; exact prepared.rowFit)
    (by rw [←eqn]; exact prepared.capacity) fit.frameBefore base pointers ?_ inputRoom subRoom
    ?_ cell id widths P.placement P.destinations P.slabs processors literal).1
  · simpa only [head] using sources
  · simpa only [head] using frameFit

end TeamContraction

end BorderVNP
end Computability
end OAI

end
