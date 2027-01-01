module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0252
public import OAI.Computability.BorderVNP.PlaneProof.S0425
public import OAI.Computability.BorderVNP.PlaneProof.S0416
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import Mathlib.Data.Nat.Choose.Bounds
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0334

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocationRate

/-! # Polynomial address room for length-only residue query pointers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

/-- One-past-last query bit produced for any legal count in the indicated dimensions. -/
def AfterTasks.endAddress (a : AfterTasks) (dim teams w : ℕ) :=
  a.localBase+dim+teams*dim+dim+dim+1+dim*w

/-- A fixed polynomial controls the entire post-task region including the right-aligned
sparse record bank, common subtotal arrays and all serialized Fourier query words. -/
theorem AfterTasks.endAddress_le (a : AfterTasks) {K dim teams w : ℕ}
    (hb : a.bound.Le K) (hd : dim ≤ 2*K) (ht : teams ≤ K) (hw : w ≤ K) :
    a.endAddress dim teams w ≤ a.start+64*(K+1)^3 := by
  have b := a.polynomial_room hb
  have td := Nat.mul_le_mul ht hd
  have dw := Nat.mul_le_mul hd hw
  have cg := Nat.mul_le_mul hb.cells hb.gadgets
  unfold endAddress localBase Bounds.operands
  nlinarith [hb.uses,hb.vertices]

/-- The allocation formulas separate the live geometry sources and the complete
per-cell counter, row and header banks from the later typed task windows. -/
theorem BeforeTasks.ordered (a : BeforeTasks) :
    a.tailWidths+a.bound.cells ≤ a.supplement ∧
    a.supplement+a.bound.cells*a.bound.supplementStride ≤ a.counters ∧
    a.counters+2*a.bound.cells ≤ a.merged ∧ a.merged+a.bound.cells ≤ a.four ∧
    a.four+4*a.bound.cells ≤ a.six ∧ a.six+6*a.bound.cells ≤ a.ranges ∧
    a.ranges+2*a.bound.cells ≤ a.bundleTable ∧ a.bundleTable+6*a.bound.bundles ≤ a.limit := by
  exact ⟨le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl,le_rfl⟩

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportReadExtent

/-! # Locating every word probed by an emitted cell operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyOperandArray TallySidecar

/-- A concrete word in one of the actual successive native write ranges. -/
def writtenWord (ws : List ReportWrite) (a : ℕ) :=
  ∃ w∈ws, w.address ≤ a ∧ a<w.address+w.data.length

private theorem writtenWord_mem {xs ys : List ReportWrite} {a : ℕ} (h : writtenWord xs a)
    (subset : ∀ x∈xs,x∈ys) : writtenWord ys a := by
  obtain ⟨x,hx,lo,hi⟩ := h
  exact ⟨x,subset x hx,lo,hi⟩

/-- Splitting a physical operand stream retains the starting pointer of the second part. -/
theorem reads_append (p a : ℕ) (xs ys : List Operand) :
    operandReads p (xs++ys) a ↔ operandReads p xs a ∨ operandReads (p+5*xs.length) ys a := by
  induction xs generalizing p with
  | nil => simp [operandReads]
  | cons o os ih =>
    simp only [List.cons_append,operandReads,ih,List.length_cons,Nat.mul_succ]
    rw [show p+(5*os.length+5)=p+5+5*os.length by omega]
    simp only [or_assoc]

private theorem reads_ofFn {n : ℕ} (p a : ℕ) (os : Fin n → Operand) (read : operandReads p (List.ofFn os) a) :
    ∃ i, operandReads (p+5*i.val) [os i] a := by
  induction n generalizing p with
  | zero => simp [operandReads] at read
  | succ n ih =>
    rw [List.ofFn_succ,← List.singleton_append,reads_append] at read
    rcases read with head|tail
    · exact ⟨0,by simpa using head⟩
    · obtain ⟨i,hi⟩ := ih (p+5) (fun i => os i.succ) (by simpa using tail)
      exact ⟨i.succ,by simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hi⟩

private theorem descriptor_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.descriptors ≤ a)
    (hi : a<f.descriptors+5*f.nrows k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem reference_word (f : DiagonalTallyOperandArray.Frame) (k : Kind) {a : ℕ} (lo : f.refs ≤ a)
    (hi : a<f.refs+f.nrefs k) : writtenWord (operandWrites f k) a :=
  ⟨⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
    by simp [operandWrites],lo,by simpa using hi⟩

private theorem count_reads {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn fun g => (c.countFrame q).countRow g (c.counts g)) a) :
    writtenWord (operandWrites (c.countFrame q) .count) a ∨ a=l.zeroAddr ∨
      c.external+c.supplied ≤ a ∧ a<c.external+c.supplied+l.gadgets*l.countWidth := by
  obtain ⟨g,hg⟩ := reads_ofFn _ _ _ read
  have gi := g.isLt
  change g.val<l.gadgets at gi
  have endG := Nat.mul_le_mul_right l.countWidth gi
  rw [Nat.succ_mul] at endG
  simp only [operandReads,Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,
    List.mem_reverse,List.mem_ofFn,or_false,ReportCell.countFrame] at hg
  rcases hg with d|z|z|r|⟨p,⟨j,rfl⟩,rfl⟩
  · left
    apply descriptor_word _ .count
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*l.gadgets; omega
  · exact .inr (.inl z)
  · exact .inr (.inl z)
  · left
    apply reference_word _ .count
    · change q.refs ≤ a; omega
    · change a<q.refs+l.gadgets*l.countWidth; omega
  · right; right
    have ji := j.isLt
    change c.external+c.supplied ≤ c.external+c.supplied+g.val*l.countWidth+j.val ∧
      c.external+c.supplied+g.val*l.countWidth+j.val<c.external+c.supplied+l.gadgets*l.countWidth
    omega

private theorem unary_reads (l : ReportLayout) (b : ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (List.ofFn (b.operand q.toReportCursor q.external)) a) :
    writtenWord (b.writes l q) a ∨ q.external ≤ a ∧ a<q.external+b.useCount := by
  obtain ⟨i,h⟩ := reads_ofFn _ _ _ read
  have hi := i.isLt
  have hb : 0<b.header.copies := by
    by_contra! bad
    have z : b.header.copies=0 := by omega
    simp [ReportBundle.useCount,z] at hi
  have j : i.val/b.header.copies<b.positions.length := (Nat.div_lt_iff_lt_mul hb).mpr hi
  simp only [operandReads,ReportBundle.operand,unaryOperand,List.length_cons,List.length_nil,
    List.mem_singleton,exists_eq_left,or_false,Nat.zero_add] at h
  let f := b.frame l q.toReportCursor q.external
  have sub {x : ℕ} (e : writtenWord (operandWrites f .unary) x) : writtenWord (b.writes l q) x :=
    writtenWord_mem e fun _ hx => List.mem_append_right _ hx
  have src {x : ℕ} (lo : q.packed ≤ x) (hi : x<q.packed+1+3*b.positions.length) : writtenWord (b.writes l q) x :=
    ⟨⟨q.packed,fields b.positions⟩,List.mem_append_left _ List.mem_cons_self,lo,by simpa [fields_length,Nat.add_assoc] using hi⟩
  rcases h with d|p|p|r|e
  · left; apply sub; apply descriptor_word f .unary
    · change q.descriptors ≤ a; omega
    · change a<q.descriptors+5*b.useCount; omega
  · left; exact src (by omega) (by omega)
  · left; exact src (by omega) (by omega)
  · left; apply sub; apply reference_word f .unary
    · change q.refs ≤ a; omega
    · change a<q.refs+b.useCount; omega
  · right; change q.external+i.val=a at e; omega

private theorem use_reads (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (bundleOperands bs q.toReportCursor q.external) a) :
    writtenWord (bundleWrites l bs q) a ∨ q.external ≤ a ∧ a<q.external+weightedCopies bs := by
  induction bs generalizing q with
  | nil => exact False.elim read
  | cons b bs ih =>
    rw [bundleOperands,reads_append] at read
    simp only [List.length_ofFn] at read
    have amount : weightedCopies (b::bs)=b.useCount+weightedCopies bs := rfl
    rw [amount]
    rcases read with h|h
    · rcases unary_reads l b q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · right; omega
    · rcases ih (q.advance b) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · change q.external+b.useCount ≤ a ∧ a<q.external+b.useCount+weightedCopies bs at h
        right; omega

/-- Every indirect or descriptor word read for this owned cell was actually written by
its preparation, except the separately installed constant zero. -/
theorem ReportCell.reads_covered {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (c.operands q) a) : writtenWord (c.writes q) a ∨ a=l.zeroAddr := by
  have fromBits (lo : c.external+c.supplied ≤ a) (hi : a<c.external+c.supplied+c.tailWidth) :
      writtenWord (c.writes q) a :=
    ⟨⟨c.external+c.supplied,c.bits.map Bool.toNat⟩,
      List.mem_append_right _ (by simp [finalWrites]),lo,by simpa [c.bits_length] using hi⟩
  rw [operands,reads_append] at read
  rcases read with h|h
  · rcases count_reads c q a h with h|h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_left _ hx))
    · exact .inr h
    · exact .inl (fromBits h.1 (by unfold tailWidth; omega))
  · simp only [List.length_ofFn] at h
    rcases use_reads l c.bundles (c.localStart q) a h with h|h
    · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ (List.mem_append_right _ hx))
    · change c.external+c.supplied+l.gadgets*l.countWidth ≤ a ∧
        a<c.external+c.supplied+l.gadgets*l.countWidth+weightedCopies c.bundles at h
      exact .inl (fromBits (by omega) (by simpa [tailWidth,weightedCopies,Nat.add_assoc] using h.2))

/-- Concrete coverage for the entire native input stream, enabling preservation through
the separate typed-task windows and generated cube-ID output interval. -/
theorem cell_reads_covered {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (a : ℕ)
    (read : operandReads q.descriptors (cellOperands cs q) a) : writtenWord (cellWrites cs q) a ∨ a=l.zeroAddr := by
  induction cs generalizing q with
  | nil => exact False.elim read
  | cons c cs ih =>
    rw [cellOperands,reads_append] at read
    rcases read with h|h
    · rcases c.reads_covered q a h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_left _ hx)
      · exact .inr h
    · rw [← c.after_descriptors] at h
      rcases ih (c.after q) h with h|h
      · exact .inl (writtenWord_mem h fun _ hx => List.mem_append_right _ hx)
      · exact .inr h

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedArenaFacts

/-! # Row directory, table, and pointer bounds for an actual evaluation arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned BorderVNP.Cube.TeamRows
open BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks BorderVNP.Cube.TeamRowSources VPVNP.BurstRAM

/-- Native fixed-length selector spelling for every distinct symbol row of the arena. -/
def Layout.rowSelectorBits (a : Layout) := a.header.volume a.n (selectorWidth a.n a.K a.h)

/-- The true selector-prefix field equals the number of raw selector bits used
by the side iterator. -/
theorem Layout.rowSelectorBits_eq (a : Layout) : a.rowSelectorBits =
    2*a.header.blocks*(a.header.d.choose 2)^a.n*
      VPVNP.MotifWidths.selectorBits a.K (Fintype.card (Edge (a.n+1))) a.h := by
  simp [rowSelectorBits,CubeHeaderInstall.Inputs.volume,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

/-- The real native row inputs and the geometric local-check inputs have the
same layout when the packet base is placed at its arena address. -/
theorem Layout.rowLayout_eq (a : Layout) (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s) (packet : A.packetBase = a.header.packetBase) :
    TeamRowSources.rowLayout A (a.scanner frame team axis sels) a.powerBase =
      LocalRow.rowLayout a.header a.b a.h a.powerBase := by
  simp [TeamRowSources.rowLayout,LocalRow.rowLayout,scanner,packet]

/-- The allocated directory covers all triples emitted by a team, including a
team that owns both roles of every strict row. -/
theorem Layout.scanner_capacity (a : Layout) (frame team axis sels : ℕ) (owner : ℕ → ℕ) :
    let l := a.scanner frame team axis sels
    a.vertexBase+3*vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.publicBase := by
  intro l
  have each : strictVertices a.n a.header.d a.header.blocks ≤
      packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
    have ch : a.header.d.choose 2 ≤ a.header.d*a.header.d := by
      simpa only [pow_two] using Nat.choose_le_pow a.header.d 2
    have pow := Nat.pow_le_pow_left ch a.n
    have slots := Nat.mul_le_mul_left (2*a.header.blocks) pow
    have corners : 2^a.n ≤ 2^(a.n+1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ _)
    have bounds := Nat.mul_le_mul slots corners
    simpa only [strictVertices,packetTrials,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using bounds
  have num : vertexPrefix l owner a.n a.header.blocks (l.d*l.d) ≤ a.vertexCap := by
    unfold vertexPrefix
    calc
      _ ≤ ∑ _k ∈ Finset.range (l.d*l.d), packetTrials a.n a.header.d a.header.blocks*2^(a.n+1) := by
        apply Finset.sum_le_sum
        intro k _
        split
        · exact each
        · exact Nat.zero_le _
      _ = a.vertexCap := by simp [vertexCap,l,scanner,pow_two,Nat.mul_assoc]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left 3 num) _

/-- All native outer row cursor calculations fit in the shared arena. -/
theorem Layout.scanner_fits (a : Layout) (w frame team axis : ℕ)
    (low : frame+112 ≤ a.header.header) (high : a.stop < 2^w) (square : a.header.d*a.header.d < 2^w) :
    (a.scanner frame team axis a.rowSelectorBits).Fits w := by
  let l := a.scanner frame team axis a.rowSelectorBits
  have bank := a.separated
  have pr := a.source_order
  have pairStop : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans (bank.2.2.2.2.1 ▸ bank.2.2.2.2.2)
  have header : a.header.header+13 ≤ a.packetEnd := by
    unfold packetEnd CubeHeaderInstall.bankStop CubeHeaderInstall.Inputs.packetBase
    omega
  have endTo : a.packetEnd < a.publicBase := by
    have before := bank.2.1
    unfold singleBank at before
    unfold publicBase
    omega
  refine ⟨by dsimp only [scanner]; omega,by dsimp only [scanner]; omega,square,pr.2.2.trans (pairStop.trans high.le),?_⟩
  intro q hq
  change q < a.header.d*a.header.d at hq
  have iq := Nat.mul_le_mul_left a.pairStride hq
  rw [Nat.mul_succ] at iq
  have endView : a.pairBase+a.pairStride*(a.header.d*a.header.d) ≤ a.stop := by
    rw [← pow_two,Nat.mul_comm]
    exact bank.2.2.2.2.1 ▸ bank.2.2.2.2.2
  have sz : a.rowSelectorBits < a.pairStride := by unfold rowSelectorBits pairStride; omega
  change a.pairBase+a.pairStride*q+(if q/a.header.d=q%a.header.d then 0 else a.rowSelectorBits) < 2^w
  split <;> omega

/-- The actual declared table and H[0], H[1] reside in the protected sources of
the outer scan, so future row writes cannot invalidate their word addresses. -/
theorem Layout.checkImage (a : Layout) {w : ℕ} (frame team axis sels : ℕ)
    (A : Data a.n a.header.d a.header.blocks a.b a.h a.K a.s)
    (m : Memory w) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a = a.n+1)
    (actual : readings m a.header.header = a.header.header+13)
    (claimed : readings m (a.header.header+1) = a.header.header+13+a.header.entries)
    (table : CubeLengths.StoredRows (readings m) (a.header.header+13+a.header.entries) rows) :
    let l := a.scanner frame team axis sels
    CheckImage (TeamRowSources.rowLayout A l a.powerBase) (source l a.powerBase a.n) a.n
      (a.header.header+13) (a.header.header+13+a.header.entries) rows m := by
  intro l
  refine ⟨actual,claimed,table,?_,?_⟩
  · have he (k : ℕ) (hk : k < 13) : a.header.header+k ∈ source l a.powerBase a.n :=
      Or.inr (Or.inl (Or.inl (Or.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩)))
    exact ⟨he 0 (by decide),he 1 (by decide)⟩
  · intro u v j
    have hv := (CubeLengths.entryOrder a.header.d (a.n+1) ((u,v),j)).isLt
    apply Or.inl
    apply Or.inl
    change _ ≤ _ ∧ _ < _
    simp only [l,scanner,TeamRowSources.rowLayout,CubeHeaderInstall.Inputs.entries,axes] at *
    omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteDataFields

/-! # Public fields for the cell-bank and pair writers at the checked group return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube LocalRow VPVNP.BurstRAM CubeHeaderInstall

/-- The checked scheduler supplies the selected coordinate and divisor, labels,
cell count, group count and owner array. The two output pointers and the three
control-directory words are the other reads of the following native writers. -/
theorem Layout.writer_fields (a : Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    {R w X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a frame axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a frame axis.val) (teamLayout a R) orig scheduled)
    (frameLow : frame+112 ≤ a.header.header)
    (host : scheduled (frame+72)=a.hostDirectory) (pair : scheduled (frame+91)=a.pairDirectory)
    (controlsAt : scheduled (frame+92)=controls) (banks : scheduled (controls+9)=a.cellBank)
    (stride : scheduled (controls+10)=a.cellStride) :
    (a.cellWriter frame controls axis).Fields scheduled ∧ (a.pairWriter frame).Fields scheduled := by
  obtain ⟨head,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_,_,pw,gw,gt,tot,_⟩ := a.group_order
  have keep (x : ℕ) (hx : x < a.groupWeights) : scheduled x = orig x := by
    apply out.other
    · change ∀ j < a.header.d, x ≠ a.groupWeights+j; omega
    · change ∀ j : Fin (R+1), x ≠ a.teamTotals+j.val; omega
    · change ∀ j < a.header.d, x ≠ a.ownerBase+j; omega
  have primary (k : ℕ) (hk : k < 112) := keep (frame+k) (by omega)
  have secondary (k : ℕ) (hk : k < 13) := keep (a.header.header+k) (by omega)
  have power := keep (a.powerBase+axis.val) (by have := axis.isLt; omega)
  have f := checked.fields
  constructor
  · exact ⟨(primary 11 (by decide)).trans f.cells,(primary 74 (by decide)).trans checked.frame.groupCount,
      (primary 48 (by decide)).trans f.labels,(primary 77 (by decide)).trans checked.frame.ownerBase,host,
      (primary 62 (by decide)).trans f.powers,(primary 63 (by decide)).trans f.header,controlsAt,
      (secondary 5 (by decide)).trans f.axis,power.trans f.place,banks,stride⟩
  · exact ⟨(primary 56 (by decide)).trans f.alphabet,(primary 59 (by decide)).trans f.groups,
      (primary 60 (by decide)).trans f.axes,(primary 63 (by decide)).trans f.header,
      (secondary 7 (by decide)).trans f.blocks,pair⟩

/-- Read the destination and pair-directory pointers from the actual 81-word boot
extension. The genuine geometry return supplies the controls pointer and the two
fixed cell-bank words in the lower region before the group prefix starts. -/
theorem Layout.writer_fields_from_boot {w : ℕ} (a : Layout) (pub : Arg → Word w) (f : BroadcastFrame)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    {bits : List Bool} {entry : Memory w}
    (pins : BootPins pub f (jointFields (a.extension old) fresh profile gates outputs width off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) bits entry)
    (controls : ℕ) (axis : Fin (a.n+1)) {R X : ℕ} {orig scheduled : ℕ → ℕ}
    (checked : GroupWeights.CheckedFrame (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig w X)
    (out : GroupWeights.ScheduleResult (weightLayout a (pub 0).val axis.val) (teamLayout a R) orig scheduled)
    (frameLow : (pub 0).val+112 ≤ a.header.header) (ctrlLow : controls+10 < a.header.header)
    (room : a.stop < 2^w) (kept : ∀ x < a.header.header, scheduled x = readings entry x)
    (controlsAt : readings entry ((pub 0).val+92)=controls)
    (banks : readings entry (controls+9)=a.cellBank) (stride : readings entry (controls+10)=a.cellStride) :
    (a.cellWriter (pub 0).val controls axis).Fields scheduled ∧ (a.pairWriter (pub 0).val).Fields scheduled := by
  obtain ⟨_,_,_,_,ph,hr,rp,ps⟩ := a.writer_order
  have hostFit : a.hostDirectory < 2^w := by omega
  have pairFit : a.pairDirectory < 2^w := by omega
  exact a.writer_fields (pub 0).val controls axis checked out frameLow
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl hostFit))
    ((kept _ (by omega)).trans (pins.arenaOperand a old fresh profile gates outputs width off ell rfl pairFit))
    ((kept _ (by omega)).trans controlsAt) ((kept _ (by omega)).trans banks) ((kept _ ctrlLow).trans stride)

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalStagedFields

/-! # The physical private-program staging widths on the sewn network

The exterior sewing stage replaces every surviving site's incident ports.
Its private prefix is the retained program's complete former extent. The
new extent adds the true current cable and external-port lanes. The joined
source evaluates the old geometry once and forwards the newly scanned sizes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalCells

open Packing Packing.Inherited Packing.Inherited.WorkWords Packing.CellAddressCircuit Packing.CellAddressPhysical
open Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {σ Γ : Type} [Fintype σ] [Fintype Γ] {s m n C d k w : ℕ}
    (F : Fields s m n C d k w (σ ⊕ Bool)) (src : Frame Γ (σ ⊕ Bool))

/-- Current public fields, the final private staging extent per site, and the
original shared Boolean constants of the terminal geometry. -/
abbrev StagedWires (σ : Type) (s w : ℕ) := (σ ⊕ (Fin s × Fin w)) ⊕ Bool

private def oldWire : σ ⊕ Bool → StagedWires σ s w := Sum.map Sum.inl id

/-- One evaluation of the sewn routing source followed by the shared
per-site incidence scan. The constant wires remain available for controls. -/
noncomputable def stagedSource : Frame Γ (StagedWires σ s w) :=
  (((sewnExtent F (Frame.initial (id : σ ⊕ Bool → _))).withInput).select
    (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inl) Sum.inr) (Sum.inl ∘ Sum.inr))).subst src

private theorem staged_old (x : Γ → Bool) (z : σ ⊕ Bool) :
    (stagedSource F src).eval x (oldWire z) = src.eval x z := by
  cases z <;> simp [oldWire,stagedSource]

/-- The staged field bus forwards both original constant inputs verbatim. -/
theorem staged_constant (x : Γ → Bool) (b : Bool) :
    (stagedSource F src).eval x (.inr b) = src.eval x (.inr b) := staged_old F src x (.inr b)

/-- The scanned extent word is the one read from the original native
branch's shared source assignment. -/
theorem staged_word (x : Γ → Bool) (i : Fin s) (j : Fin w) :
    (stagedSource F src).eval x (.inl (.inr (i,j))) = (sewnExtent F src).eval x (i,j) := by
  have eq : (Frame.initial (id : σ ⊕ Bool → _)).eval (src.eval x) = src.eval x := funext fun _ => Frame.initial_eval ..
  simp [stagedSource,sewnExtent,Frame.subst_eval,eq]

/-- Only the staging column is changed. All remaining columns refer to the
real previous fields, including the updated exterior edges and attachments. -/
def stagedFields : Fields s m n C d k w (StagedWires σ s w) where
  sites := F.sites
  cells := F.cells
  owner i := oldWire ∘ F.owner i
  ptr e := oldWire ∘ F.ptr e
  edgeWidth i := oldWire ∘ F.edgeWidth i
  auxWidth i j := .inl (.inr (i,j))
  portWidth i := oldWire ∘ F.portWidth i

/-- The real scanned source costs one use of the terminal source plus one
near-linear pass on the current sparse sewn rows. -/
theorem staged_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n s ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+4000*R*(W+1)^3 := by
  have charge := sewnExtent_cubic (source := Frame.initial (id : σ ⊕ Bool → _)) F rows width depth
  simpa only [Frame.initial_size,zero_add,stagedSource,Frame.subst_size,Frame.select_size,Frame.withInput_size] using
    (Nat.add_le_add_left charge src.size)

/-- The complete signed/field packet estimator can charge this scan to
the same fixed routing-row count, even if there are more sites than cells. -/
theorem staged_routing_cost (F : Fields s m n C w k w (σ ⊕ Bool)) {R W : ℕ}
    (rows : 1+count s m n C ≤ R) (width : w≤W) (depth : Nat.clog 2 R ≤ W) :
    (stagedSource F src).size ≤ src.size+432000*R*(W+1)^3 := by
  have range : 1+count s m n s ≤ 4*R := by unfold count at *; omega
  have bound : R ≤ 2^W := (Nat.le_pow_clog (by decide : 1<2) R).trans (Nat.pow_le_pow_right (by decide) depth)
  have enlarged : 4*R ≤ 2^(W+2) := by rw [pow_add,show (2:ℕ)^2=4 by decide,Nat.mul_comm (2^W) 4]; exact Nat.mul_le_mul_left 4 bound
  have log := (Nat.clog_mono_right 2 enlarged).trans (by rw [Nat.clog_pow _ _ (by decide : 1<2)])
  have work := staged_cost (src:=src) F range (width.trans (Nat.le_add_right W 2)) log
  have p : ((W+2)+1)^3 ≤ (3*(W+1))^3 := Nat.pow_le_pow_left (by omega) 3
  apply work.trans (Nat.add_le_add_left _ _)
  calc
    4000*(4*R)*((W+2)+1)^3 ≤ 4000*(4*R)*(3*(W+1))^3 := Nat.mul_le_mul_left _ p
    _ = 432000*R*(W+1)^3 := by ring

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (site : N.Site ↪ Fin s) (edge : N.Edge ↪ Fin m) (port : P ↪ Fin n)
    (cell : N.Site → Fin C) (state : N.Site → Site) (runs : N.Site → List SewnField.Interval) (x : Γ → Bool)

/-- Every final slot, occupied or vacant, represents the actual adapted
private program on this sewn physical network. -/
theorem staged_represents (rep : CellAddressPhysical.Represents N cell (fun v => (state v).size) site edge port F (src.eval x))
    (room : ∀ v, (state v).size+incoming N v < 2^w) :
    CellAddressPhysical.Represents N cell (fun v => (SewnField.stage (state v) (incoming N v) (runs v)).size)
      site edge port (stagedFields F) ((stagedSource F src).eval x) := by
  have extent := sewnExtent_covers F src N site edge port cell state runs x rep room
  constructor
  all_goals simp only [stagedFields,Function.comp_def,staged_old,staged_word]
  exacts [rep.owner,rep.src,rep.dst,rep.attach,rep.edge,extent.live,rep.port,rep.edgeHole,extent.hole,rep.portHole]

end PackedHistoryCircuit.TerminalCells

end BorderVNP
end Computability
end OAI

end
