module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public import OAI.Computability.BorderVNP.PlaneProof.S0485
public import OAI.Computability.BorderVNP.PlaneProof.S0490
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0514B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedBundleRows

/-! # The bundle inputs of each actual row of a prepared native report scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0499B (originalInputs)

variable {l : ReportLayout} {w description : ℕ}

/-- The report cursor advances through exactly the earlier rows of this local scan. -/
def previousReportCursor (cs : List (ReportCell l)) (q : ReportCursor) (i : ℕ) : ReportCursor :=
  (cs.take i).foldl (fun previous cell => cell.after previous) q

/-- The numeric memory immediately before a row is the ordered image of the
preceding compiled cell writes. -/
def previousReportMemory (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  cellImages (cs.take i) q m

private theorem cellInput_get (cs : List (ReportCell l)) (q : ReportCursor) (base : ℕ) (m : ℕ → ℕ)
    (inputs : cellInputs w description cs q base m) (i : Fin cs.length) :
    (cs.get i).Input (previousReportCursor cs q i.val) w (base+6*i.val) description (previousReportMemory cs q m i.val) := by
  induction cs generalizing q base m with
  | nil => exact Fin.elim0 i
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa only [Fin.val_zero,Nat.mul_zero,Nat.add_zero,previousReportCursor,previousReportMemory,List.take_zero,
        List.foldl_nil,cellImages,List.get_cons_zero] using inputs.1
    · have after := ih (c.after q) (base+6) (c.image q m) inputs.2 j
      simpa only [Fin.val_succ,previousReportCursor,previousReportMemory,List.take_succ_cons,List.foldl_cons,cellImages,
        List.get_cons_succ',Nat.mul_add,Nat.mul_one,Nat.add_assoc,Nat.add_comm 6 (6*j.val)] using after

/-- Extract the actual native private-bundle scanner inputs at any compact
row, with the same count image and six-word bundle pointer as the compiler. -/
theorem PreparedReportInput.bundleAt {pub : Arg → Word w} {mem : Memory w} {cs : List (ReportCell l)} {q : ReportCursor}
    (seed : PreparedReportInput pub mem cs q description) (i : Fin cs.length) :
    let c := cs.get i
    let prev := previousReportCursor cs q i.val
    bundleInputs w l description c.bundles (c.localStart prev) (l.bundleTable+6*c.first)
      ((c.countFrame prev).image .count (previousReportMemory cs q (readings mem) i.val)) :=
  (cellInput_get cs q l.headers (readings mem) (originalInputs seed) i).1.bundles

open RoutingISA.TypedTaskBuilder

/-- The source reports visited by the actual local owner scan, indexed using
the global cell determined by the running count. -/
noncomputable def visitedReportRows (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :=
  List.ofFn fun i : Fin (rows.before raw rows.cells) => atCell (globalCell rows.toLayout raw i.val)

/-- This compact list is exactly the increasing restriction of all global
cells to the processor's local owner word. -/
theorem visitedReportRows_scan (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l) :
    visitedReportRows rows raw atCell =
      ((List.range rows.cells).filter fun c => decide (rows.owner raw c=rows.team)).map atCell := by
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl]
  simp only [visitedReportRows,List.map_ofFn,Function.comp_def]

/-- Each physically owned global cell occurs at the index given by the owner
prefix counter, even when a different team proposed different owners. -/
theorem visitedReportRows_owned (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    ∃ j : Fin cs.length, j.val=rows.before raw c ∧ cs.get j=atCell c := by
  have member : c ∈ ((List.range rows.cells).filter fun x => decide (rows.owner raw x=rows.team)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr realCell,by simp only [owned,decide_true]⟩
  rw [←globalCell_prefix rows.toLayout raw rows.cells le_rfl,List.mem_ofFn] at member
  obtain ⟨i,address⟩ := member
  have previous := (global_spec rows.toLayout raw i.isLt).2.2
  change globalCell rows.toLayout raw i.val=c at address
  rw [address] at previous
  let cs := visitedReportRows rows raw atCell
  let j : Fin cs.length := ⟨i.val,by simpa only [cs,visitedReportRows,List.length_ofFn] using i.isLt⟩
  have selected : cs.get j = atCell c := by
    simpa only [cs,j,visitedReportRows,List.get_eq_getElem,List.getElem_ofFn] using congrArg atCell address
  exact ⟨j,previous.symm,selected⟩

/-- A prepared scanner yields the compiler's actual bundle inputs at the
local prefix length of each owned global ordinal. -/
theorem PreparedReportInput.ownedBundleAt {pub : Arg → Word w} {mem : Memory w} {q : ReportCursor}
    (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (seed : PreparedReportInput pub mem (visitedReportRows rows raw atCell) q description)
    (c : ℕ) (realCell : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let cs := visitedReportRows rows raw atCell
    let previous := previousReportCursor cs q (rows.before raw c)
    let r := atCell c
    bundleInputs w l description r.bundles (r.localStart previous) (l.bundleTable+6*r.first)
      ((r.countFrame previous).image .count (previousReportMemory cs q (readings mem) (rows.before raw c))) := by
  let cs := visitedReportRows rows raw atCell
  obtain ⟨j,previous,selected⟩ := visitedReportRows_owned rows raw atCell c realCell owned
  have native := seed.bundleAt j
  change bundleInputs w l description (cs.get j).bundles ((cs.get j).localStart (previousReportCursor cs q j.val))
    (l.bundleTable+6*(cs.get j).first) (((cs.get j).countFrame (previousReportCursor cs q j.val)).image .count
      (previousReportMemory cs q (readings mem) j.val)) at native
  rw [selected,previous] at native
  exact native

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedRetainedPacket

/-! # Original packet readback across the entire signed routing and report prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Packing.RoutingOutputs PackedHistoryCircuit FiniteEvaluator DiagonalTallyAllocation
open DiagonalTallyCellReports CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry.History.Native

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {origin cables cells entries desc gap next rect team offsets live ports bundles b : ℕ}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {before placed : Memory w} (rows : List Directory.Row) (V : SignedPrep.Visits id pub mac s m)
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local notation "frame₀" => readings pub 0
local notation "ctl₀" => controlsBase origin cables cells entries rect
local notation "H" => a.openInputs team frame₀ offsets ctl₀ live ports bundles b owner header
local notation "initial" => readings (Directory.ISA.publish placed frame₀ next rows)
variable (slots : (privateLayout (readings pub 0) origin cables cells entries desc gap).Image
      (readings before) entries (readings placed))
    (lower : readings pub 0+112≤next) (space : next+7*rows.length≤origin)
    {written : ℕ → ℕ} (retained : CubeAllocation.HostRetention a.cube (readings pub 0)
      (readings (Directory.ISA.publish placed (readings pub 0) next rows)) written (readings V.owned.val.2.2))
    (position : OpenSuffix.Placement (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) a.cube a.before (readings pub 0) (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team (readings pub 0) offsets (controlsBase origin cables cells entries rect) live ports bundles b owner header) (readings pub 0) (readings V.owned.val.2.2) w)

include slots lower space retained position ready in
/-- Every word from the signed public packet survives the private-slot writer,
seven-word demand compaction, checked schedule/ownership and all four control
passes. The address is compared to the original geometry result, before all
route and private assignments. -/
theorem signed_geometry_word_on_visits (z : ℕ) (lo : ctl₀+37≤z) (hi : z<a.cube.header.header) :
    V.controls.val.2.2 z=before z := by
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have control : ctl₀+(z-ctl₀)=z := by omega
  have raw := directoryPublished_control (live:=rect) rows slots lower space (z-ctl₀)
  change Directory.ISA.publish placed frame₀ next rows (ctl₀+(z-ctl₀)) = before (ctl₀+(z-ctl₀)) at raw
  rw [control] at raw
  have h := congrFun ((OpenSuffix.run (H) ready).sound V.controls.property).2 z
  change readings V.controls.val.2.2 z=(H).image frame₀ (readings V.owned.val.2.2) z at h
  have frame : frame₀+112≤z := by omega
  have openWord := a.open_image_low owner header position z (hi.trans_le a.open_table_order.1) (by omega)
  apply Fin.ext
  exact (h.trans openWord).trans ((retained.lower z hi (by omega) (by omega)).trans (congrArg Fin.val raw))

include slots lower space retained position ready in
/-- At the actual report return, each original descriptor, public geometry
block and reserved triple still equals the data emitted by the geometry DAG.
The reported counts and use digits can be arbitrary. -/
theorem signed_report_packet_on_visits {O : Type} {P : Placed O} {g last description : ℕ}
    {l : ReportLayout} {reports : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout}
    (source : CellMemory P g last (readings before))
    (allocated : ReportAllocation a.before a.after banks l reports q)
    (seed : PreparedReportInput pub V.controls.val.2.2 reports q description)
    (bank : a.cube.header.header ≤ banks.bankStart)
    (descriptors : ctl₀+37≤P.descriptorBase ∧ last≤a.cube.header.header)
    (publicRange : ctl₀+37≤P.publicBase ∧ P.publicBase+((Supplement.prefixParts P).flatMap Part.publicBuffer).length≤a.cube.header.header)
    (geom : ctl₀+37≤g ∧ g+(fieldList record P.rows++fieldList vector P.reports).length≤a.cube.header.header) :
    CellMemory P g last (readings V.reports.val.2.2) := by
  have sourceAt : CellMemory P g last (readings V.controls.val.2.2) :=
    source.at_checkpoint descriptors publicRange geom (fun z lo hi =>
      congrArg Fin.val (signed_geometry_word_on_visits rows V owner header slots lower space retained position ready z lo hi))
  have start : origin ≤ ctl₀ := by dsimp only [controlsBase,bases]; omega
  have same : frame₀=l.frame := seed.framePointer
  exact sourceAt.report_return allocated seed V.reports ⟨by rw [←same]; omega,bank⟩ descriptors publicRange geom

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalArgumentFromReachedTask

/-! # Preparing an argument input from its reached task-builder memory

The first two deterministic native producers can run before any sparse call
has returned. A sparse input on their one reached memory suffices on every
published image in the report continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows

variable {w u v k ctl team offsets live ports : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "task" => a.tasks team head offsets ctl

/-- Run the emitter, stable bucket and typed task builder on the post-report
memory, then use the sparse source at their actual return. Observing a full
argument return is unnecessary for constructing the inverse report fiber. -/
theorem ArgumentInput.ofOwnedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team))
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  have order := a.sparse_order place.cells
  have below := place.beforeBank.trans (order.1.trans order.2.1)
  let fr := FragmentDirectoryInput.ofArena pub m a fit ptr words place.beforeControl below cables raw cellCount high
  obtain ⟨events,bank,bucket,run,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns emitBucket pub mac s m := ⟨(events,bank,bucket),run⟩
  obtain ⟨e,hb,hm⟩ := emission_of_return pub mac s m a fit ptr words place.beforeControl below cables raw cellCount high run
  have fields := e.task_fields ptr place outer calls tasks words
  have room := e.task_room_owned (team:=team) ptr place geometry high
  obtain ⟨trace,r,mt,rb,_,image⟩ := TypedTaskBuilder.program_run pub mac e.bank e.output task rfl fields room
  let next : Returns TypedTaskBuilder.program pub mac e.bank e.output := ⟨(trace,r,mt),rb⟩
  obtain ⟨arg⟩ := sparse first e hb hm next image
  refine ⟨ArgumentInput.ofOwnedArena pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry ?_⟩
  intro x result published
  have settled := (x.property.unique_of_deterministic (by decide) run).2.2
  have eqReads : readings result=readings mt :=
    published.trans ((congrArg (fun z : Memory w => (task).published (readings z)) (settled.trans hm.symm)).trans image.symm)
  have eqMemory : mt=result := funext fun z => Fin.ext (congrFun eqReads z).symm
  exact eqMemory ▸ arg

/-- Specialize the reached-task construction when all global extents are fitted. -/
theorem ArgumentInput.ofReachedTask (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (cables : (f).host.count=a.cube.cables)
    (raw : mem (head+9)≤a.cube.maxRows) (cellCount : mem (head+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w)
    (outer : (a.controlRows team head offsets ctl live ports).Fields mem)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(task).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem)
    (sparse : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(task).published (readings e.output) → Nonempty (SparseCallInput pub next.val.2.2)) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks
    (geometry.atTeam team) sparse

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalVisitedReaderWords

/-! # Protected words through all signed controls, reports, and private task writers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation
open DiagonalTallyCellReports TeamContraction.ProcessorSlots CellPacket CellPacket.Supplement.Batch
open SignedTaskArena
set_option maxHeartbeats 1600000

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {a : SignedTaskArena.Layout} {u v k ctl team offsets live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
local notation "head" => readings pub 0
local notation "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation "rows" => a.controlRows team head offsets ctl live ports

/-- A returning public suffix through its actual published compact task list
preserves all low startup banks. Only the report and owned-task counts are
published below the public control directory. -/
def KeptToCalls {w : ℕ} (A : StartupArena) (frame : ℕ) (owned calls : Memory w) : Prop :=
  ∀ x < A.next, x≠frame+35 → x≠frame+90 → calls x=owned x

/-- Inspect the actual emitted reports and all six returning argument stages.
The physical task source bounds the writes of the sparse compressor and typed
serializer at their true destination row, even for a zero-length task list. -/
theorem keptToCalls_on_visits {Site : Type} (A : StartupArena)
    (V : SignedPrep.Visits id pub mac s m) (axis : Fin (a.cube.n+1))
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (words : ∀ i : Fin 37,readings V.reports.val.2.2 (ctl+i.val)=a.controls i.val)
    (cables : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (rawCount : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows)
    (cells : readings V.reports.val.2.2 (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w)
    (belowCube : A.next ≤ a.cube.header.header) (belowControl : A.next ≤ ctl)
    (belowGeometry : A.next ≤ a.p.sorted)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old p geom extra src →
      KeptToCalls A head V.owned.val.2.2 (SignedPrep.visitsEquiv id pub mac s m V).val.2.2 := by
  intro parts old src roster x hx ne35 ne90
  obtain ⟨bank,_,_,_,_,_,external,counts,_,merged,calls,tasks,_⟩ :=
    a.reader_bounds A team head offsets ctl belowCube
  have cellLow : x < a.cube.cellBank := hx.trans_le bank
  have controls := ((OpenSuffix.run H ready).sound V.controls.property).2
  have ctlWord : V.controls.val.2.2 x = V.owned.val.2.2 x :=
    Fin.ext ((congrFun controls x).trans (a.open_image_low owner header position x cellLow ne90))
  have repWord := report_return_before_cells seed alloc V.reports (x:=x) cellLow
    (by rw [←seed.framePointer]; exact ne35)
  have frWord := fragment_return_before_cells fit ptr words place cables rawCount cells high parts.1 cellLow (by omega)
  obtain ⟨_,_,_,taskRun,_,taskImage⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    (rows).toLayout rfl roster.fields roster.room
  have im : readings parts.2.1.val.2.2=(rows).toLayout.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) taskRun).2.2]
    exact taskImage
  let patched := written parts.2.1.val.2.2 src.merge src.count
  have patch : patched x=parts.1.val.2.2 x := by
    dsimp only [patched]
    rw [roster.merge,roster.count]
    exact ReaderKept.afterSupplement_word (rows) parts.1.val.2.2 parts.2.1.val.2.2 p geom extra
      roster.room im roster.span A.next x hx ne90 ⟨calls,tasks,belowGeometry,merged⟩
  have sparse := ReaderKept.afterSparse_word src.layout src.owned src.image A.next x hx (by
    rw [roster.layout]; exact ⟨external,tasks,counts⟩)
  have tab : TypedBatch.written src.compressed src.tasks src.count x=src.compressed x := by
    apply TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) x
    intro i _ hi
    rw [roster.count] at hi
    exact TypedTaskBuilder.below (rows).toLayout old roster.taskArena hi
      (hx.trans_le (calls.trans ((Nat.le_add_right ..).trans roster.taskArena.calls))) (.inl (hx.trans_le calls))
  have endState := congrArg (fun r : Returns SignedPrep.arguments pub mac V.reports.val.2.1 V.reports.val.2.2 => r.val.2.2)
    ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).apply_symm_apply V.arguments)
  change parts.2.2.val.2.2=V.arguments.val.2.2 at endState
  rw [SignedPrep.visitsEquiv_outState,←endState,src.return_memory parts.2.2]
  exact tab.trans (sparse.trans (patch.trans ((Fin.ext frWord).trans (repWord.trans ctlWord))))

/-- Reader snapshot at the actual entry to the private calls. -/
theorem KeptToCalls.reader {A : StartupArena} {entries pins : ℕ} {boot pinMem owned calls : Memory w}
    (h : KeptToCalls A A.frame owned calls) (old : ReaderKept A entries pins boot pinMem owned)
    (packet : entries*w≤A.copied) (index : pins≤A.count) : ReaderKept A entries pins boot pinMem calls := by
  apply old.advance
  intro x hx
  exact h x (hx.below packet index) (hx.ne_field (by decide) (by decide)) (hx.ne_field (by decide) (by decide))

/-- The copied subtotal field and every boot operand used for its later
comparison are protected by the same stage-by-stage word equality. -/
theorem KeptToCalls.headerSeed {reserve axes groups cap width : ℕ} {A : StartupArena} {a : SignedTaskArena.Layout}
    {u : ℕ} {owned calls : Memory w}
    (p : TeamContraction.JointHeader.PositiveFields reserve axes groups cap a.cube.teams a.dim width)
    (h : KeptToCalls A (pub 0).val owned calls) (frame : (pub 0).val=A.frame)
    (size : A.header=TeamContraction.JointHeader.PositiveFields.width reserve axes groups cap a.cube.teams a.dim width) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed a p pub raw u owned → HeaderSeed a p pub raw u calls := by
  intro raw old
  apply old.transfer
  intro x hx
  have read := frame ▸ hx
  obtain ⟨low,_,next⟩ := rawAddress_room a A size
  exact h x ((seedRead_before_pins a A size read).trans_le next)
    (frame ▸ headerSeedRead_other read low (j:=35) (by decide) (by decide))
    (frame ▸ headerSeedRead_other read low (j:=90) (by decide) (by decide))

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
