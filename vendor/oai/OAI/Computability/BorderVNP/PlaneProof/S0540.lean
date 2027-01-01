module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0440B
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0532
public import OAI.Computability.BorderVNP.PlaneProof.S0404B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedDeclarationImage

/-! # The fixed signed network's capacity predicate on arbitrary copied declarations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex
open Cube.MeanChoice LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader Transmission
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (ar : CubeArena.Layout) {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {slotted : Memory w} {base : ℕ}
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
    {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ} (N : Network dim P bits)
    (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (amount : A → ℕ)
local notation3 (prettyPrint := false) "m₀" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir₀" => LabelIndex.layout (pub 0).val (readings m₀)
local notation3 (prettyPrint := false) "index" => readCode (ar.n+1) rawDecl.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) index
local notation3 (prettyPrint := false) "decl" => (axis,fun (pair : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (rawDecl.2 pair j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val (axis).val

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1400000 in
/-- The first two public scheduling passes on an in-range raw declaration
recover the common history's original cell labels and seven-word deliveries.
This holds for every return, before checking its least coordinate or team loads. -/
theorem pinned_declaration_image (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    PhysicalImage wl (powerHeaderImage ar f.dst (readings z.val.2.2)) ar.header.blocks ar.b ar.K ar.h decl
      (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount := by
  obtain ⟨_,_,last,first,_,_,_,read⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell mac reg
    m₀ G claims pad rawDecl room.boot room.geometry room.frameSpace room.copied hd room.blocks room.bank room.arena room.labels
  obtain rfl : last=z.val.2.2 := (first.unique_of_deterministic (by decide) z.property).2.2
  obtain ⟨_,lastReg,lastMem,_,_,decoded⟩ := read.complete valid
  have fit : ar.alphabet < 2^w := by
    have low : ar.alphabet ≤ ar.alphabet^2 := by rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos hd _)
    have stop := room.arena
    obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
    omega
  have native := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg m₀ room.boot
    z.property room.labels room.arena fit room.cells hd axis rawDecl (.ofWords lastReg lastMem) decoded
  exact numbered_directory_image (l := wl) («dir» := dir₀) (before := readings m₀)
    (m := powerHeaderImage ar f.dst (readings z.val.2.2)) (ep := room.labels.endpoints) (n := ar.n)
    (blocks := ar.header.blocks) (b := ar.b) (K := ar.K) (h := ar.h)
    (edgeOrd := edgeOrd) (dataOrd := dataOrd) N cell recv amount room.cells.symm placed hd decl native

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
/-- The eligible raw declarations are independent of the team, substituted
pin, and discarded external bits. The selected native state tests exactly
the common candidate predicate at every in-range header. -/
theorem pinned_allowed_iff (hd : 0 < ar.header.d) {edgeOrd : N.CrossingEdge cell ↪ Fin (dir₀).cableCount}
    {dataOrd : A ↪ Fin (dir₀).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv amount) (fromTables dir₀ (readings m₀) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange rawDecl) (reg : Bank w)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg m₀) :
    broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
        (meanPackedLabel N cell recv amount (List.finRange ar.cells) ar.n ar.header.d hd) recv amount rawDecl ↔
      declaredMinimum rawDecl ∧ capacities (weightLayout ar (pub 0).val index) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings z.val.2.2)) := by
  have img := pinned_declaration_image ar f old fresh gates outputs width off ell controls G claims pad rawDecl R X
    room N cell recv amount hd placed valid reg z
  have bound := declarationCapacity_iff (t := teamLayout ar R) (X := X) img
  have ix : (axis).val=index := Nat.mod_eq_of_lt valid.1
  apply and_congr_right
  intro _
  simpa only [ix, weightLayout, teamLayout] using bound.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseCellSections

/-! # Original finite cell sections in the signed sparse arena

The genuine geometric prefix, private box chunks, patched geometry suffix
and merged count occupy their published ranges. Their endpoints protect
the metadata and supply the input bounds of the sparse finite dispatcher.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator CellSparse CellSparse.Packet CellPacket CellPacket.Supplement
open DiagonalTallyAllocation FiniteEvaluator SparseExterior TypedTaskBuilder

variable {Site : Type} (a : Layout)

/-- Bounds on the actual original chunk stream and patched geometric suffix.
These are read from their published locations in the signed sparse arena. -/
structure Layout.CellSections (o : Batch.Owned Site) : Prop where
  prefixEnd : o.placed.descriptorBase+(descriptors (prefixChunks o.placed)).length=o.layout.tail
  descriptors : o.layout.tail+12≤a.fragments.external
  inputs : ∀ c ∈ prefixChunks o.placed, c.endSource≤a.fragments.external
  geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length≤a.fragments.external
  merged : a.fragments.limit≤o.layout.merged ∧ o.layout.merged+1≤a.before.limit
  supplement : a.fragments.limit≤o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length≤a.before.limit

/-- All patched descriptor, original-box, geometry and count sources end below
the typed task windows, including empty records. -/
theorem Layout.CellSections.ranges {o : Batch.Owned Site} (sections : a.CellSections o) :
    o.typed.cell.descriptorBase+3*o.typed.cell.chunks.length≤a.before.limit ∧
      ∀ c ∈ o.typed.cell.chunks, c.endSource≤a.before.limit := by
  have low : a.fragments.external≤a.before.limit := by
    rw [a.before.footprint]
    have start : a.before.start=a.fragments.limit := rfl
    have room : a.fragments.external≤a.fragments.limit := by dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts]; omega
    omega
  have prefixEnd := sections.prefixEnd
  rw [descriptors_length] at prefixEnd
  constructor
  · change o.placed.descriptorBase+3*(prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra).length≤_
    rw [List.length_append,show (tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add,←Nat.add_assoc,prefixEnd]
    exact sections.descriptors.trans low
  · intro c hc
    change c ∈ prefixChunks o.placed++tailChunks o.layout o.placed o.geometry o.extra at hc
    rcases List.mem_append.mp hc with before|after
    · exact (sections.inputs c before).trans low
    · simp only [tailChunks,List.mem_cons,List.not_mem_nil,or_false] at after
      have geom := sections.geometry.trans low
      have merged := sections.merged.2
      have supplement := sections.supplement.2
      rcases after with rfl|rfl|rfl|rfl <;> simp only [Chunk.endSource,List.length_cons,List.length_nil] <;> omega

variable {w : ℕ} (team frame offsets ctl live ports : ℕ) (raw : ℕ → ℕ)
variable (placed : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => Batch.produced R raw placed geometry extra
local notation "taskCount" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) raw (TypedTaskBuilder.Layout.cells (CellControlRows.Layout.toLayout R))

/-- All primary words, eight task controls, per-cell report tails and global
call owners are disjoint from the real merged counts and twelve patched
descriptor words of every owned cell. -/
theorem Layout.produced_meta (place : a.SparsePlacement frame ctl)
    (room : (R).toLayout.Room raw w)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((placed c).parts.length+3)) : Reports.MetaOutside (R).toLayout taskCount src := by
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have bank : a.cube.cellBank≤a.before.merged := order.1.trans (order.2.1.trans (frag.trans order.2.2.1))
  have tails : a.before.tailWidths+a.cube.cells≤a.before.merged := by
    have cells := place.cells
    dsimp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement]
    change a.before.tailWidths+a.cube.cells≤a.before.tailWidths+a.p.report.cells+_+_
    omega
  have low : a.cube.cellBank≤a.before.tailWidths := order.1.trans (order.2.1.trans frag)
  have limit : a.before.merged+a.cube.cells≤a.before.limit :=
    order.2.2.2.1.trans ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  intro i hi
  obtain ⟨merged,_,endAt,beginAt⟩ := produced_addresses R raw placed geometry extra room hi span
  have gc : globalCell (R).toLayout raw i<a.cube.cells := (global_spec (R).toLayout raw hi).1
  change (src i).layout.merged=a.before.merged+globalCell (R).toLayout raw i at merged
  change (src i).layout.tail+12<a.p.sorted+a.p.padded at endAt
  change a.p.sorted≤(src i).layout.tail at beginAt
  have before := place.beforeBank
  have primary := place.primary
  have ctlStart := place.beforeControl
  have sorted := place.sortedBank
  have away (z : ℕ) (sort : z<a.p.sorted ∨ a.p.sorted+a.p.padded≤z)
      (mrg : z<a.before.merged ∨ a.before.merged+a.cube.cells≤z) : (src i).cell.Outside z := by
    change z≠(src i).layout.merged ∧ (z<(src i).layout.tail ∨ (src i).layout.tail+12≤z)
    omega
  refine ⟨fun j hj => away (frame+j) (.inl (by omega)) (.inl (by omega)),?_,?_⟩
  · intro j hj
    have sep := place.controller
    exact away (ctl+j) (by omega) (.inl (by omega))
  · intro c hc
    change c<a.cube.cells at hc
    exact ⟨away (a.before.tailWidths+c) (.inr (by omega)) (.inl (by omega)),
      away (a.before.limit+3*c) (.inr (by omega)) (.inr (by omega))⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportSupplyPreserved

/-! # The true input prefix of a receiving cell survives every report store -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation

variable {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

private theorem ReportAllocation.unique_number (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (number : c.number=v.number) : c=v := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hv
  obtain ⟨rows,names⟩ := alloc.owned
  have agree : rows i=rows j := Fin.ext ((names i).symm.trans (number.trans (names j)))
  exact congrArg cs.get (rows.injective agree)

private theorem ReportAllocation.before_tail (alloc : ReportAllocation pre post banks l cs q)
    {c v : ReportCell l} (hc : c∈cs) (hv : v∈cs) (j : Fin c.supplied) (s : ReportWrite)
    (writer : s.within (v.external+v.supplied) (v.external+v.supplied+v.tailWidth)) :
    c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have jSmall := j.isLt
  obtain ⟨lo,hi⟩ := writer
  rcases lt_trichotomy c.number v.number with earlier|same|later
  · obtain ⟨start,size⟩ := alloc.receiving c hc
    obtain ⟨next,_⟩ := alloc.receiving v hv
    have endLe := Nat.mul_le_mul_right banks.stride earlier
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega
  · obtain rfl := alloc.unique_number hc hv same
    omega
  · obtain ⟨start,size⟩ := alloc.receiving v hv
    obtain ⟨next,_⟩ := alloc.receiving c hc
    have endLe := Nat.mul_le_mul_right banks.stride later
    rw [Nat.succ_mul] at endLe
    simp only [CellBanks.Layout.bank] at start next
    omega

/-- Every counted or weighted use entry is appended after the supplied
bits of its own bank. No other owned cell can overwrite this input range. -/
theorem ReportAllocation.suppliedPrefix (alloc : ReportAllocation pre post banks l cs q)
    (c : ReportCell l) (owned : c∈cs) (j : Fin c.supplied) :
    ∀ s∈prepareWrites cs q, c.external+j.val<s.address ∨ s.address+s.data.length≤c.external+j.val := by
  have ready := (alloc.banksOrdered c owned).1
  rw [alloc.widths] at ready
  change c.external+c.supplied+c.tailWidth ≤ pre.start at ready
  have index := j.isLt
  have bank := (alloc.receiving c owned).1
  have frame := alloc.frameBefore
  have mid : pre.start≤pre.limit := by rw [pre.footprint]; omega
  have packed : post.start≤post.packed ∧ post.packed≤post.refs ∧ post.refs≤post.descriptors := by
    simp only [AfterTasks.descriptors,AfterTasks.refs,AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,
      AfterTasks.lookupRows]
    omega
  intro z hz
  rw [prepareWrites,List.mem_append] at hz
  rcases hz with body|last
  · rcases cellWrites_range cs q z body with stream|⟨v,hv,cell⟩
    · simp only [cursorRange,ReportWrite.within,alloc.initial] at stream
      left
      have := alloc.preBefore
      omega
    · simp only [cellRange] at cell
      rcases cell with supp|counters|width|tail
      · left
        have low := supp.1
        rw [alloc.supplement] at low
        simp only [BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := counters.1
        rw [alloc.counters] at low
        simp only [BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at low
        omega
      · left
        have low := width.1
        rw [alloc.widths] at low
        change pre.start+v.number≤z.address at low
        omega
      · exact alloc.before_tail owned hv j z tail
  · obtain rfl := List.mem_singleton.mp last
    right
    change l.frame+35+1≤c.external+j.val
    simp only [CellBanks.Layout.bank] at bank
    omega

/-- On any returning report path, all originally supplied values in an
owned cell are exactly the words in memory before sampling its report. -/
theorem returned_report_supply {w description : ℕ} {pub : Arg → Word w} {m : Memory w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m)
    (i : Fin cs.length) (j : Fin cs[i.val].supplied) :
    readings r.val.2.2 (cs[i.val].external+j.val)=readings m (cs[i.val].external+j.val) := by
  let e := assignedReportReturnEquiv seed mac s
  let rows := e.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have newAlloc : ReportAllocation pre post banks l rows.val q := same ▸ alloc.tape _ _
  let i' : Fin rows.val.length := Fin.cast rows.length.symm i
  let row := rows.val[i'.val]
  have addr := congrArg ReportCell.external (rows.row_eq i)
  change row.external=cs[i.val].external at addr
  have size := congrArg ReportCell.supplied (rows.row_eq i)
  change row.supplied=cs[i.val].supplied at size
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  rw [show assignedReportReturnEquiv seed mac s rows=r from e.apply_symm_apply r,prepareWrites_image] at image
  rw [image,←addr]
  exact writes_outside _ _ _ (newAlloc.suppliedPrefix row (List.getElem_mem _) (j.cast size.symm))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end
