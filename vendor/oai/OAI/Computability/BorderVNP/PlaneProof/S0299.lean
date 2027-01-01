module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0258
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0249
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0278

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskMemory

/-! # Memory image and ownership of the native task builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

/-- Natural-word image of a run of consecutive scalar stores. -/
def putNat (mem : ℕ → ℕ) (base : ℕ) : List ℕ → ℕ → ℕ
  | [] => mem
  | v::vs => putNat (Function.update mem base v) (base+1) vs

/-- Stores preserve addresses on either side of their half-open interval. -/
theorem putNat_outside (mem : ℕ → ℕ) (base a : ℕ) (values : List ℕ)
    (h : a < base ∨ base+values.length ≤ a) : putNat mem base values a = mem a := by
  induction values generalizing mem base with
  | nil => rfl
  | cons v vs ih =>
    simp only [List.length_cons] at h
    rw [putNat,ih (Function.update mem base v) (base+1) (by omega),Function.update_of_ne (by omega : a ≠ base)]

/-- Read back a word of the exact emitted row. -/
theorem putNat_read (mem : ℕ → ℕ) (base : ℕ) (values : List ℕ) (i : Fin values.length) :
    putNat mem base values (base+i.val) = values[i] := by
  induction values generalizing mem base with
  | nil => exact i.elim0
  | cons v vs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [Fin.val_zero,Nat.add_zero,putNat]
      rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_self]
      rfl
    · simpa [putNat,Nat.add_assoc,Nat.add_comm 1] using ih (Function.update mem base v) (base+1) j

/-- Chronological shared-memory image through all cells before the given cursor. -/
def Layout.image (l : Layout) (original : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => original
  | c+1 =>
    let m := Function.update (l.image original c) (l.call c) (l.owner original c)
    if l.owner original c = l.team then putNat m (l.tasks+7*l.before original c) (l.row original c) else m

/-- Exact native image after publishing the populated task count. -/
def Layout.published (l : Layout) (mem : ℕ → ℕ) : ℕ → ℕ :=
  Function.update (l.image mem l.cells) (l.frame+90) (l.before mem l.cells)

private theorem row_len (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : (l.row mem c).length = 7 := rfl

/-- Any address not reserved for this stage is still present at every iteration. -/
theorem Layout.image_outside (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (hi : i ≤ l.cells)
    (a : ℕ) (h : ¬l.outputAt a) : l.image mem i a = mem a := by
  induction i with
  | zero => rfl
  | succ c ih =>
    have hc : c < l.cells := by omega
    have old : a ≠ l.call c := fun hh => h (Or.inr (Or.inl ⟨c,hc,hh⟩))
    have region : a < l.tasks ∨ l.tasks+7*l.cells ≤ a := by
      by_contra! hn
      exact h (Or.inl hn)
    have hj := l.before_le mem c
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rw [row_len]; omega),Function.update_of_ne old,ih (by omega)]
    · rw [Function.update_of_ne old,ih (by omega)]

/-- The actual addresses consulted by a cell gather still have their original values. -/
theorem Layout.image_input {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {i c a : ℕ} (hi : i ≤ l.cells) (hc : c < l.cells) (ha : l.inputAt c a) :
    l.image mem i a = mem a := l.image_outside mem i hi a (room.input c hc a ha)

/-- A previously emitted task remains strictly before all subsequent task starts. -/
theorem Layout.before_strict (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (h : i < j) (ho : l.owner mem i = l.team) :
    l.before mem i < l.before mem j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases eq : i = j
    · subst j; simp [before,ho]
    · exact (ih (by omega)).trans_le (by rw [before]; omega)

private theorem ownerOutside {w : ℕ} (l : Layout) {mem : ℕ → ℕ} (room : l.Room mem w)
    {c i : ℕ} (hc : c < l.cells) (hi : i < l.cells) :
    l.call c < l.tasks+7*l.before mem i ∨ l.tasks+7*l.before mem i+7 ≤ l.call c := by
  have := l.before_le mem i
  rcases room.ownerTasks with h|h <;> unfold Layout.call <;> omega

/-- All global call rows receive the actual owner, including rows owned by another team. -/
theorem Layout.image_owner {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) : l.image mem i (l.call c) = l.owner mem c := by
  induction i with
  | zero => omega
  | succ i ih =>
    have stable := ownerOutside l room (c := c) (i := i) (by omega) (by omega)
    rw [image]
    split
    · rw [putNat_outside _ _ _ _ (by rwa [row_len])]
      by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]
    · by_cases eq : c=i
      · subst c; exact Function.update_self ..
      · rw [Function.update_of_ne (by unfold Layout.call; omega : l.call c ≠ l.call i),ih (by omega) (by omega)]

/-- Read any word of a previously emitted seven-word row in the compact local table. -/
theorem Layout.image_word {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    {c i : ℕ} (hc : c < i) (hi : i ≤ l.cells) (ho : l.owner mem c=l.team) (b : Fin 7) :
    l.image mem i (l.tasks+7*l.before mem c+b.val) = (l.row mem c)[b.val]'(by rw [row_len]; exact b.isLt) := by
  induction i with
  | zero => omega
  | succ i ih =>
    have size := l.before_le mem c
    have idx := b.isLt
    have apart : l.tasks+7*l.before mem c+b.val ≠ l.call i := by
      rcases room.ownerTasks with ha|ha <;> unfold Layout.call <;> omega
    by_cases eq : c = i
    · subst i
      rw [image,ite_eq_left ho]
      exact putNat_read _ _ (l.row mem c) ⟨b.val,by rw [row_len]; exact b.isLt⟩
    · have lt := l.before_strict mem (show c < i by omega) ho
      rw [image]
      split
      · rw [putNat_outside _ _ _ _ (Or.inl (by omega)),Function.update_of_ne apart,ih (by omega) (by omega)]
      · rw [Function.update_of_ne apart,ih (by omega) (by omega)]

/-- Every populated local task index is produced by an owned global cell. -/
theorem Layout.before_surjective (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃ c < i, l.owner mem c=l.team ∧ l.before mem c=j := by
  induction i with
  | zero => exact (Nat.not_lt_zero _ hj).elim
  | succ i ih =>
    by_cases prev : j < l.before mem i
    · obtain ⟨c,hc,hh⟩ := ih prev
      exact ⟨c,by omega,hh⟩
    · have own : l.owner mem i=l.team := by by_contra hn; simp [before,hn,prev] at hj
      have := by simpa [before,own] using hj
      exact ⟨i,by omega,own,by omega⟩

/-- Unique owned global cell at every emitted task ordinal. -/
theorem Layout.before_unique (l : Layout) (mem : ℕ → ℕ) {i j : ℕ} (hj : j < l.before mem i) :
    ∃! c, c < i ∧ l.owner mem c=l.team ∧ l.before mem c=j := by
  obtain ⟨c,hc,ho,he⟩ := l.before_surjective mem hj
  refine ⟨c,⟨hc,ho,he⟩,?_⟩
  rintro d ⟨_,hd,hj'⟩
  rcases lt_trichotomy d c with h|h|h
  · have := l.before_strict mem h hd; omega
  · exact h
  · have := l.before_strict mem h ho; omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskGather

/-! # Reading a typed initializer row from the actual sorted descriptor return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM

/-- The part of shared memory observed by one row gather. -/
def Layout.Reads (l : Layout) (original mem : ℕ → ℕ) (i : ℕ) : Prop :=
  ∀ a, l.inputAt i a → mem a = original a

/-- Computed output fields of a gather, retaining the immutable low register bank. -/
structure Layout.Gathered (l : Layout) (original : ℕ → ℕ) (i j : ℕ) (z : NatState) : Prop where
  /-- The row cursors and base registers. -/
  ready : l.Ready i j z
  /-- Next compact seven-word start. -/
  next : z.reg 20 = l.tasks+7*j
  /-- Public owner used for the native comparison. -/
  owner : z.reg 21 = l.owner original i
  /-- Exact seven words consumed by the packet initializer. -/
  fields : l.owner original i=l.team → [24,25,26,27,28,29,30].map z.reg = l.row original i
  /-- Address of the global owner column. -/
  call : z.reg 30 = l.call i

private theorem observed (l : Layout) (mem : ℕ → ℕ) (i : ℕ) (z : NatState) (hs : l.Reads mem z.mem i) :
    z.mem (l.banks+2*i) = mem (l.banks+2*i) ∧
    z.mem (l.banks+2*i+1) = mem (l.banks+2*i+1) ∧
    z.mem (l.offsets+2*l.cables+i) = mem (l.offsets+2*l.cables+i) ∧
    z.mem (l.sorted+l.padded+i) = mem (l.sorted+l.padded+i) ∧
    z.mem (l.sorted+l.padded+(l.stops+i)) = mem (l.sorted+l.padded+(l.stops+i)) ∧ z.mem (l.tails+i) = mem (l.tails+i) :=
  ⟨hs _ (.inl rfl),hs _ (.inr (.inl rfl)),hs _ (.inr (.inr (.inl rfl))),
    hs _ (.inr (.inr (.inr (.inl rfl)))),hs _ (.inr (.inr (.inr (.inr (.inl rfl))))),hs _ (.inr (.inr (.inr (.inr (.inr rfl)))))⟩

set_option maxHeartbeats 1600000 in
/-- All seven output columns are arithmetic and addressed loads of the current input rows. -/
theorem gather_eval (l : Layout) (mem : ℕ → ℕ) (pub : Arg → ℕ) (i j : ℕ) (z : NatState)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    l.Gathered mem i j (gather.fixedEval pub z) ∧ (gather.fixedEval pub z).mem = z.mem := by
  have hv := hr
  unfold Layout.Ready at hv
  obtain ⟨h1,h2,h3,h4,h5,h6⟩ := observed l mem i z hs
  refine ⟨⟨fun r h => (Code.fixedEval_protected gather pub z (by decide) r h).trans (hr r h),?_,?_,?_,?_⟩,?_⟩
  all_goals by_cases own : mem (l.banks+2*i)=l.team <;> simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.evalNat,own,
    addressOp,hv,Layout.regValue,Layout.owner,Layout.call,Layout.row,h1,h2,h3,h4,h5,h6]

set_option maxHeartbeats 1600000 in
/-- Every actual pointer and intermediate product is within the machine word. -/
theorem gather_safe {w : ℕ} (l : Layout) (mem : ℕ → ℕ) (room : l.Room mem w)
    (pub : Arg → ℕ) (i j : ℕ) (z : NatState) (hi : i < l.cells) (hj : j ≤ i)
    (hr : l.Ready i j z) (hs : l.Reads mem z.mem i) :
    gather.fixedSafe w pub z := by
  unfold Layout.Ready at hr
  obtain ⟨h1,_,h3,h4,h5,h6⟩ := observed l mem i z hs
  obtain ⟨rank0,rank1⟩ := room.ranks i hi
  have := room.frame
  have := room.calls
  have := room.banks
  have := room.tails
  have := room.offsets
  have := room.tasks
  have := room.sorted
  have := room.markers
  have ss := Nat.mul_le_mul_left l.scratchStride hi.le
  have sb := Nat.mul_le_mul_left l.burstStride hi.le
  have := room.scratch
  have := room.bursts
  by_cases own : mem (l.banks+2*i)=l.team
  · have extent := room.external i hi own
    simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega
  · simp (config := {decide:=true}) [gather,Code.block,Code.fixedEval,Code.fixedSafe,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,hr,Layout.regValue,h1,h3,h4,h5,h6,own]
    omega

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedTaskSetup

/-! # Native setup for the owned cell-task table scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedTaskBuilder

open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0289 (controlWord)

private theorem controlEval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (controlWord d f).fixedEval pub z = ⟨Function.update
      (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 61+f.val)) d
        (z.mem (z.reg 61+f.val)),z.mem⟩ := by
  simp (config := {decide:=true}) [controlWord,Code.block,Code.fixedEval,Code.evalNat,addressOp]

set_option maxHeartbeats 2000000 in
/-- Load the public directory and allocation headers without writing any shared word. -/
theorem setup_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (hp : (pub 0).val = l.frame) (fields : l.Fields (readings m)) (room : l.Room (readings m) w) :
    BoundedRun pub mac setup s m setup.slots (fun z => l.Ready 0 0 z ∧ z.mem=readings m) := by
  have hpub : readings pub 0 = l.frame := hp
  obtain ⟨⟨ft,fm,fc,fn,fb,fo,fr,fh⟩,⟨h0,h1,h2,h3,h4,h5,h6,h7⟩⟩ := fields
  have fs (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by rw [hpub]; have := room.frame; omega)
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide:=true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,addressOpFits,addressOp,NatState.ofWords,hpub,ft,fm,fc,fn,fb,fo,fr,fh,
      h0,h1,h2,h3,h4,h5,h6,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 92),fs _ _ _ (by decide : (15 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (14 : Word 8).val ≤ 92),fs _ _ _ (by decide : (72 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (87 : Word 8).val ≤ 92),fs _ _ _ (by decide : (7 : Word 8).val ≤ 92),
      fs _ _ _ (by decide : (92 : Word 8).val ≤ 92),fs _ _ _ (by decide : (89 : Word 8).val ≤ 92),controlWord]
    have := room.frame
    have := room.control
    have := room.sorted
    have := room.offsets
    have hw : 0 < w := by by_contra! z; have := Nat.eq_zero_of_le_zero z; subst w; norm_num at *
    have hpow := Nat.one_lt_pow (by omega : w ≠ 0) (by decide : 1 < 2)
    omega
  apply (setup.runFixed pub mac s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro r hr
    rcases r with ⟨r,hr'⟩
    change r < 20 at hr
    interval_cases r <;> simp (config := {decide:=true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,controlEval,NatState.ofWords,addressOp,Layout.regValue,hpub,ft,fm,fc,fn,fb,fo,fr,fh,h0,h1,h2,h3,h4,h5,h6,h7]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,controlEval,NatState.ofWords]

end RoutingISA.TypedTaskBuilder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBudget

/-! # Total burst charge of the physically prepared cell rows

Each owned call has one of the locally prepared pointers. Different calls occupy
different three-word rows, hence use different tasks. Summing the word lengths of
these actual calls is bounded by the sum of all lengths emitted by the local batch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM CellDispatch CompactMachine

/-- The true directory charge reads every locally assigned packed argument at most once. -/
theorem PlacedRows.total_burst_le {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ((f.ownedRows mt 0 f.count).map (fun i => (mt (f.address i+2)).val)).sum ≤
      ∑ j ∈ Finset.range count, ((tasks j).cell.burst w).length := by
  classical
  intro f mt
  let rows := f.ownedRows mt 0 f.count
  have listed (i : ℕ) (hi : i ∈ rows) : i < f.count ∧ (m (f.address i)).val = f.team := by
    obtain ⟨h,own⟩ := List.mem_filter.mp hi
    have hlt : i < f.count := by simpa using h
    have owner : mt (f.address i) = m (f.address i) := control.survives.2 i hlt
    exact ⟨hlt,by simpa only [decide_eq_true_eq,owner] using own⟩
  have assigned (i : ℕ) (hi : i ∈ rows) := placed.task i (listed i hi).1 (listed i hi).2
  let pick (i : ℕ) := if hi : i ∈ rows then (assigned i hi).choose else 0
  have picked (i : ℕ) (hi : i ∈ rows) : pick i < count ∧ (tasks (pick i)).callRow = f.address i := by
    simp only [pick,dite_eq_left hi]
    exact ⟨(assigned i hi).choose_spec.1,(assigned i hi).choose_spec.2.1⟩
  have q (i : ℕ) (hi : i ∈ rows) :
      (mt (f.address i+2)).val = ((tasks (pick i)).cell.burst w).length := by
    obtain ⟨h,row⟩ := picked i hi
    rw [← row]
    exact (layout.output_words m _ h (room _ h)).2.1
  have nodup : rows.Nodup := List.Nodup.filter _ (List.nodup_range' ..)
  have inj : Set.InjOn pick rows.toFinset := by
    intro i hi k hk eq
    have a := (picked i (List.mem_toFinset.mp hi)).2
    have b := (picked k (List.mem_toFinset.mp hk)).2
    rw [eq,b] at a
    simp [Frame.address] at a
    omega
  calc
    _ = ∑ i ∈ rows.toFinset, (mt (f.address i+2)).val := (List.sum_toFinset _ nodup).symm
    _ = ∑ i ∈ rows.toFinset, ((tasks (pick i)).cell.burst w).length :=
      Finset.sum_congr rfl (fun i hi => q i (List.mem_toFinset.mp hi))
    _ = ∑ j ∈ rows.toFinset.image pick, ((tasks j).cell.burst w).length := (Finset.sum_image (f := fun j => ((tasks j).cell.burst w).length) inj).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
      exact Finset.mem_range.mpr (picked i (List.mem_toFinset.mp hi)).1)

/-- Every owned row in final memory retains the cap on its own physically constructed burst. -/
theorem PlacedRows.final_cap {w table count n : ℕ} {pub : Arg → Word w} {m : Memory w}
    {tasks : ℕ → Task} {cells : ℕ → CellInput} (placed : PlacedRows pub m tasks count n cells)
    (layout : Allocated w table count tasks) (room : ∀ i < count, (tasks i).cell.Room w)
    (control : ControlLayout pub m tasks count) :
    let f := Frame.ofMemory pub m
    let mt := written m tasks count
    ∀ i < f.count, (mt (f.address i)).val=f.team → (mt (f.address i+2)).val ≤ TeamScales.width n (1/2) := by
  intro f mt i hi own
  have owner := control.survives.2 i hi
  obtain ⟨j,hj,row,_⟩ := placed.task i hi (by simpa only [← owner] using own)
  rw [← row,(layout.output_words m j hj (room j hj)).2.1]
  exact placed.cap j hj

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSignedRangeSweepCost

/-! # Physical clocks for the signed and range passes on the isolated directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

set_option maxHeartbeats 1800000
set_option maxRecDepth 30000

private theorem prepared_sweep_width {ps : Directory → Local.Params} (mode : Local.Pass)
    (hp : Procedure Typed.directory Local.paramsCode ps)
    (measured : Procedure.Measured blockSpan 30 (hp.pair (Procedure.identity Typed.directory)) id)
    (hw : ∀ (D : Directory) {p U : ℕ}, RawFields D p U → Local.ParamsWidth (ps D) (U.size+1))
    (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤ C*(M+1)^62*L^k := by
  obtain ⟨P,hP,prep⟩ := meter_width_of_blockSpan measured A B j
  obtain ⟨S,k,hS,hk,sweep⟩ := Local.sweepPrinter_meter_static_width mode A T B j
  refine ⟨6*(P+S),max (j*30) k,by positivity,lt_max_of_lt_right hk,?_⟩
  intro D p M U L hL hs hstore hraw hu ht
  have hp' := prep D p M U L hL hs hstore hraw hu
  have hd := hw D hraw
  have hw' : Local.ParamsWidth (ps D) (B*L^j) :=
    ⟨hd.1.trans hu,hd.2.1.trans hu,hd.2.2.trans hu⟩
  have hs' := sweep (ps D) D p M U L hL hs hstore hraw hu hw' ht
  let t := (M+1)^62*L^(max (j*30) k)
  have h₁ : (hp.pair (Procedure.identity Typed.directory)).meter D ≤ P*t := by
    calc _ ≤ P*(M+1)^(2*30)*L^(j*30) := hp'
      _ ≤ P*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul
        (Nat.mul_le_mul_left P (Nat.pow_le_pow_right (by omega) (by decide)))
        (Nat.pow_le_pow_right hL (le_max_left ..))
      _ = P*t := Nat.mul_assoc ..
  have h₂ : (Local.sweepPrinter mode).meter (ps D,D) ≤ S*t := by
    calc _ ≤ S*(M+1)^62*L^k := hs'
      _ ≤ S*(M+1)^62*L^(max (j*30) k) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hL (le_max_right ..))
      _ = S*t := Nat.mul_assoc ..
  have hcomp := Procedure.meter_comp (Local.sweepPrinter mode) (hp.pair (Procedure.identity Typed.directory)) D
  change (Local.sweepStmt mode (Procedure.identity Typed.directory) hp).meter D ≤
    6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D)) at hcomp
  exact hcomp.trans (by
    calc 6*((hp.pair (Procedure.identity Typed.directory)).meter D+(Local.sweepPrinter mode).meter (ps D,D))
        ≤ 6*(P*t+S*t) := Nat.mul_le_mul_left _ (Nat.add_le_add h₁ h₂)
      _ = _ := by dsimp only [t]; ring)

/-- The real signed-factor pass prepares the zero parameter tuple, retains the typed
directory, and prints every original signed factor with a uniform physical clock. -/
theorem factorSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      factorSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold factorSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U _
    change Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simp

/-- The real range pass computes the length of the reported-count list in binary
before printing the identifier checks. Its scalar arguments obey the same clock
regardless of the numerical magnitudes of the global identifiers. -/
theorem rangeSweep_meter_width (A T B j : ℕ) :
    ∃ C k : ℕ, 0 < C ∧ 0 < k ∧ ∀ (D : Directory) (p M U L : ℕ), 0 < L →
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U → U.size+1 ≤ B*L^j →
      (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      rangeSweep.meter D ≤ C*(M+1)^62*L^k := by
  unfold rangeSweep
  apply prepared_sweep_width
  · exact Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=1) (by simp [blockSpan])
  · intro D p U h
    change D.reportedCounts.length.size+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1 ∧ Nat.size 0+1 ≤ U.size+1
    simpa using Nat.size_le_size h.lengths.2.2

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellReportRowScale

/-! # Mixed local-load and global-bit-width clock for every actual subtotal row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator ExactQuantumFactoring.BitStackProgram

/-- The true installed child of the native subtotal traversal has degree at most
62 in the local incidence load. The widths of the scalar identifiers and of each
announced subtotal enter only in a fixed polynomial in the separate bit scale. -/
theorem reportRow_meter_static_width (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U L : ℕ) (i : Fin D.reportedCounts.length),
      0 < L → D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U.size+1 ≤ B*L^j → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨G,_,hg⟩ := getVisitCount_meter_static_width A B j
  obtain ⟨S,s,_,_,hs⟩ := Local.sweepPrinter_meter_static_width .gadget A T (17*B) j
  obtain ⟨Q,q,hq⟩ := scalarRow_polylog (17*B) j
  obtain ⟨F,t,hf⟩ := terminalRow_polylog B j R k
  let P := (300*(8*A+4)+8*A)*B
  let C := P+G+Q+S+F+scopedGlue+1
  let e := j+j*30+s+q+t+1
  refine ⟨10^149*C,e,Nat.mul_pos (by norm_num) (Nat.succ_pos _),Nat.succ_pos _,?_⟩
  intro D p M U L i hL st store raw hu tables width
  let X := M+1
  let bs := D.reportedCounts[i]
  let c := D.visitCount
  let aux := (c+1)*(c+1)
  let params : Local.Params := (c,aux,i.val)
  let Z := X^62*L^e
  have hx : 1 ≤ X := Nat.succ_pos M
  have grow (b a : ℕ) (hb : b ≤ 62) (ha : a ≤ e) : X^b*L^a ≤ Z :=
    Nat.mul_le_mul (Nat.pow_le_pow_right hx hb) (Nat.pow_le_pow_right hL ha)
  have pure (a : ℕ) (ha : a ≤ e) : L^a ≤ Z := by simpa only [pow_zero,one_mul] using grow 0 a (by decide) ha
  have one : 1 ≤ Z := by simpa only [pow_zero] using pure 0 (Nat.zero_le _)
  have hc := report_params_width D i raw
  have enlarge : 17*(U.size+1) ≤ (17*B)*L^j := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ hu
  have hh : Local.ParamsWidth params ((17*B)*L^j) :=
    ⟨hc.1.trans enlarge,hc.2.1.trans enlarge,hc.2.2.trans enlarge⟩
  have hr : U.size+1 ≤ (17*B)*L^j := hu.trans (Nat.mul_le_mul_right _ (by omega))
  have heG := hg D p M U L hL st store raw hu
  have heS := hs params D p M U L hL st store raw hr hh tables
  have heQ := hq c L hL hh.1
  have heF := hf D p U L i hL raw hu (width _ (List.getElem_mem i.isLt))
  have heP : (Typed.directory D).length ≤ P*Z := by
    have hdir : (Typed.directory D).length ≤ blockSpan D := Nat.le_add_right ..
    apply hdir.trans ((blockSpan_static_width D p st store raw).trans ?_)
    calc (300*(8*A+4)+8*A)*(M+1)^2*(U.size+1) ≤ (300*(8*A+4)+8*A)*X^2*(B*L^j) := Nat.mul_le_mul_left _ hu
         _ = P*(X^2*L^j) := by dsimp only [P]; ring
         _ ≤ P*Z := Nat.mul_le_mul_left _ (grow 2 j (by decide) (by dsimp [e]; omega))
  have g : getVisitCount.meter D ≤ G*Z := heG.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 60 (j*30) (by decide) (by dsimp [e]; omega)))
  have sw : (Local.sweepPrinter .gadget).meter (params,D) ≤ S*Z := heS.trans (by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (grow 62 s (by decide) (by dsimp [e]; omega)))
  have scalar : gadgetRectangle.meter c+gadgetInit.meter c ≤ Q*Z := heQ.trans
    (Nat.mul_le_mul_left _ (pure q (by dsimp [e]; omega)))
  have term : Finish.printer.meter (0,aux,c,bs) ≤ F*Z := heF.trans
    (Nat.mul_le_mul_left _ (pure t (by dsimp [e]; omega)))
  have glue : scopedGlue ≤ scopedGlue*Z := Nat.le_mul_of_pos_right _ one
  have charge : (Typed.directory D).length+scopedGlue+rowCharge D i bs+1 ≤ C*Z := by
    change (Typed.directory D).length+scopedGlue+
      (getVisitCount.meter D+gadgetRectangle.meter c+gadgetInit.meter c+
        (Local.sweepPrinter .gadget).meter (params,D)+Finish.printer.meter (0,aux,c,bs))+1 ≤ _
    dsimp only [C]; simp only [Nat.add_mul,Nat.one_mul]
    omega
  apply (reportRow_meter_components D i).trans
  rw [show (10^149*C)*(M+1)^62*L^e = 10^149*(C*Z) by dsimp [Z,X]; ring]
  exact Nat.mul_le_mul_left _ charge

/-- If every raw scalar is polynomial in a numeric size parameter, its binary
width condition follows from the size of that parameter. -/
theorem reportRow_meter_static (A T B j R k : ℕ) :
    ∃ C e : ℕ, 0 < C ∧ 0 < e ∧ ∀ (D : Directory) (p M U n L : ℕ) (i : Fin D.reportedCounts.length),
      D.StaticBounds A M → storedMass D ≤ A*(M+1)^2 → RawFields D p U →
      U ≤ B*(n+2)^j → n.size+1 ≤ L → (∀ fs ∈ D.boxes, ∀ f ∈ fs, f.TableBound T) →
      (∀ bs ∈ D.reportedCounts, bs.length ≤ R*L^k) →
      reportRow.meter (D,i.val,D.reportedCounts[i]) ≤ C*(M+1)^62*L^e := by
  obtain ⟨C,e,hC,he,h⟩ := reportRow_meter_static_width A T (B.size+j+1) 1 R k
  refine ⟨C,e,hC,he,fun D p M U n L i st store raw hu hL tables widths =>
    h D p M U L i (by omega) st store raw ?_ tables widths⟩
  have hh := size_of_polynomial_field hu
  rw [pow_one,Nat.add_mul,Nat.one_mul,Nat.add_mul]
  have h₁ := Nat.le_mul_of_pos_right B.size (by omega : 0 < L)
  have h₂ := Nat.mul_le_mul_left j hL
  omega

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleDirectoryISA

/-! # Compacting the live sorted six-word bundle directory

The stable geometry sort returns a payload array and an inverse-rank array.
Two ranks give the exact sorted interval for every global cell. This fixed
assembly fragment copies just those intervals, writes the first and past
bundle ordinals, and advances through empty cells as well.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA

/-- Global frame and the four distinct directory allocations. -/
structure Layout where
  /-- Global ABI frame base. -/
  frame : ℕ
  /-- Address in global frame slot 92 of the 22-word tally-control table. -/
  control : ℕ
  /-- Number of final cells, in frame slot 15. -/
  cells : ℕ
  /-- Number of original retained bundles, in frame slot 66. -/
  bundles : ℕ
  /-- First/past ordinal output array in control word 18. -/
  ranges : ℕ
  /-- Compacted six-word rows in control word 19. -/
  output : ℕ
  /-- Sorted payload bank in control word 20. -/
  payload : ℕ
  /-- Inverse-rank bank in control word 21. -/
  rank : ℕ

/-- The stop markers occur after the start markers and all six-word input rows. -/
def Layout.stopRank (l : Layout) := l.rank+l.cells+6*l.bundles

/-- Absolute addresses of the first and one-past-last actual source words of a cell. -/
def Layout.start (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.rank+c)+1

/-- Absolute address of the right marker. -/
def Layout.stop (l : Layout) (m : ℕ → ℕ) (c : ℕ) := l.payload+m (l.stopRank+c)

/-- Read one fixed field of the tally-control directory. -/
private def controlField (dst : Reg) (k : Word 8) : Code :=
  .block [.constant 63 k,.binary .add 62 60 63,.load dst 62]

/-- Load C, N, both input banks, both output banks, and the scalar constants. -/
def setup : Code := .block [readFrame 31 62 63 15,readFrame 34 62 63 66,
  readFrame 60 62 63 92,controlField 35 18,controlField 36 19,
  controlField 32 20,controlField 33 21,.constant 37 6,.binary .mul 34 37 34,
  .binary .add 34 31 34,.binary .add 34 33 34,.copy 52 36,.constant 38 0,.constant 39 0,
  .constant 63 1]

/-- Read the two ranks and skip the left marker to obtain a half-open copy range. -/
def openSection : Code := .block [.binary .add 40 33 38,.load 40 40,
  .binary .add 41 34 38,.load 41 41,.binary .add 50 32 40,.binary .add 50 50 63,
  .binary .add 51 32 41]

/-- Write bundle ordinals (one per six scalar words), then advance to the next cell. -/
def closeSection : Code := .block [.store 35 39,.binary .add 35 35 63,
  .binary .sub 39 52 36,.binary .div 39 39 37,.store 35 39,
  .binary .add 35 35 63,.binary .add 38 38 63]

/-- Both pointer words are written even if the selected range is empty. -/
def cellStep : Code := .block [openSection,copySection,closeSection]

/-- Length-independent native compaction after the marked sort's physical return. -/
def program : Code := .seq setup (.whileLt 38 31 cellStep)

/-- Header values read from the actual shared frame. -/
def Layout.loaded (l : Layout) (frameBase : ℕ) (m : ℕ → ℕ) : Prop :=
  frameBase = l.frame ∧ m (l.frame+15) = l.cells ∧ m (l.frame+66) = l.bundles ∧
  m (l.frame+92) = l.control ∧ m (l.control+18) = l.ranges ∧ m (l.control+19) = l.output ∧
  m (l.control+20) = l.payload ∧ m (l.control+21) = l.rank

/-- Half-open disjoint allocations; either physical address order is allowed. -/
def apart (a len b size : ℕ) : Prop := a+len ≤ b ∨ b+size ≤ a

/-- End pointers and all addresses used by the native fragment fit the hardware word width. -/
structure Layout.Fits (l : Layout) (w width : ℕ) : Prop where
  /-- The last scalar in the global frame header can be addressed. -/
  frameEnd : l.frame+92 < 2^w
  /-- The last control word can be addressed. -/
  controlEnd : l.control+21 < 2^w
  /-- Capacity of each of the two stable sort banks. -/
  markers : l.cells+6*l.bundles+l.cells ≤ width
  /-- The one-past pointer of the sorted payload bank fits. -/
  payloadEnd : l.payload+width < 2^w
  /-- The one-past pointer of the inverse-rank bank fits. -/
  rankEnd : l.rank+width < 2^w
  /-- The two-word cell range pointer fits, including at termination. -/
  rangesEnd : l.ranges+2*l.cells < 2^w
  /-- The six-word bundle pointer fits, including at termination. -/
  outputEnd : l.output+6*l.bundles < 2^w
  /-- Range words and bundle fields occupy separate banks. -/
  rangesOutput : apart l.ranges (2*l.cells) l.output (6*l.bundles)
  /-- Range writes preserve all live rank words. -/
  rangesRank : apart l.ranges (2*l.cells) l.rank width
  /-- Range writes preserve the sorted source words. -/
  rangesPayload : apart l.ranges (2*l.cells) l.payload width
  /-- Bundle writes preserve the inverse-rank bank. -/
  outputRank : apart l.output (6*l.bundles) l.rank width
  /-- Bundle writes preserve the sorted payload bank. -/
  outputPayload : apart l.output (6*l.bundles) l.payload width

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallBoot

/-! # Physical cube-header inputs at the end of the booted geometry allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM TeamContraction.JointHeader TeamContraction.ProcessorSlots

/-- Place the cube's secondary header after every geometry gate, gathered
output, deinterleaved bit, and packed program word. -/
def geometryInputs (fresh profile gates outputs width w d n blocks b h s : ℕ) : Inputs :=
  ⟨GeometryAdvice.Allocation.stop fresh profile gates outputs width w, d, n+1, blocks,
    profile, Cube.Physical.declarationCap n d blocks b h s⟩

/-- The loaded constructor state from the jointly placed 81-word extension. -/
theorem resident_inputs {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  let l := geometryInputs fresh profile gates outputs width w d n blocks b h s
  have h0 : l.header < 2^w := by have := room.bank; dsimp only [Inputs.packetBase] at this; exact (by dsimp [l]; omega)
  have hD : d < 2^w := by
    have hs : d*d < 2^w := room.square
    by_cases hd : d = 0
    · simp [hd]
    · exact (Nat.le_mul_of_pos_right d (Nat.zero_lt_of_ne_zero hd)).trans_lt hs
  have ha : n+1 < 2^w := by
    have ha := room.bank
    dsimp [Inputs.packetBase,geometryInputs] at ha
    omega
  have hb : blocks < 2^w := by
    have hh : 2*blocks*max 1 (d.choose 2^n) < 2^w := room.packets
    have := Nat.le_mul_of_pos_right (2*blocks) (show 0 < max 1 (d.choose 2^n) by omega)
    omega
  have hc : Cube.Physical.declarationCap n d blocks b h s < 2^w := Nat.lt_of_succ_lt room.cap
  have take (field value : ℕ) := resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s installed (field := field) (value := value)
  constructor
  · exact ⟨take 63 _ rfl h0, take 59 _ rfl hD,
      take 60 _ rfl ha,take 109 _ rfl hb,
      take 110 _ rfl profileFit,take 111 _ rfl hc⟩
  · exact take 61 _ rfl blockFit

/-- All six native constructor inputs, and the physical scalar-block width,
come from the actual pin-decoded processor extension. -/
theorem boot_inputs {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {selectorBits : ℕ} (room : (geometryInputs fresh profile gates outputs width w d n blocks b h s).Fits
      w n selectorBits (pub 0).val)
    (profileFit : profile < 2^w) (blockFit : h*b < 2^w) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).Loaded (readings pub) (readings m) ∧
    frameField (readings pub) (readings m) 61 = h*b := by
  exact resident_inputs pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) room profileFit blockFit

/-- The initialized shared-list prefix is the exact physical selector count
for a distinct symbol row. -/
theorem geometry_selector_length (fresh profile gates outputs width w d n blocks b h s K : ℕ)
    (i : Fin (n+1)) (pair : Cube.Symbols d) :
    (geometryInputs fresh profile gates outputs width w d n blocks b h s).volume n
      (VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h) =
    Cube.Physical.rowSelectorBits n d blocks K h i (Sym2.mk pair.val.1 pair.val.2) :=
  (Cube.Physical.Owned.strict_rowSelectorBits K h i pair).symm

/-- The full packet bank and its end sentinel lie beyond both square row
arrays and the directional totals. -/
def bankStop (l : Inputs) (n bankWidth : ℕ) : ℕ :=
  l.packetBase + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth

/-- All global packet-bank blocks use addresses in this one fixed allocation. -/
theorem bankAt_room (l : Inputs) {n w bankWidth : ℕ} (i : Fin (n+1)) (pair : Cube.Symbols l.d)
    (t : Fin (Cube.Physical.Owned.packetTrials n l.d l.blocks)) (positive : 0 < bankWidth)
    (room : bankStop l n bankWidth ≤ 2^w) :
    l.packetBase + Cube.Physical.Owned.trialPacketIndex l.d ((l.d*l.d)^i.val) l.blocks
      pair.val.1.val pair.val.2.val t.val * bankWidth < 2^w :=
  Cube.Physical.Owned.trialPacketBase_lt i pair t positive room

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryInput

/-! # Geometry operands obtained from the booted site and the copied physical header

The public queries begin immediately after the mode bit. The circuit program comes from the
second literal stripe, and the remaining operand words come from the extension of the chosen
reader packet. This connects the actual startup memory to the multi-output circuit evaluator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open GeometryAdvice GeometryFrameEncoding DiagonalResidueRAM

/-- Physical word addresses of the varying public profile pins. -/
def profileSources (f : BroadcastFrame) {reserve : ℕ} (i : Fin reserve) := f.dst+1+i.val

private theorem installed_resident {w : ℕ} (m : Memory w) (base : ℕ) (fs : Fin 81 → Word w)
    (fields : ∀ i, m (base+31+i.val) = fs i) : ExtendedFrame.installed m base fs = m := by
  funext addr
  by_cases h : base+31 ≤ addr ∧ addr < base+112
  · let i : Fin 81 := ⟨addr-(base+31),by omega⟩
    have eq : base+31+i.val = addr := by dsimp [i]; omega
    rw [← eq,ExtendedFrame.installed_at,fields]
  · exact ExtendedFrame.installed_outside m base fs addr (by omega)

/-- The ordinary boot layout and the public stripe reader use the same physical processor
count, literal width, and distance between successive processors. -/
theorem packet_dimensions {L : Pins.Layout} {f : BroadcastFrame} {A : AdviceLayout} {k w : ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A k w pub mem) :
    L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride := by
  obtain ⟨_,teams,procs,literal,link,_,_⟩ := h.broadcast
  refine ⟨h.pins.processors.symm.trans procs,h.pins.literal.symm.trans literal,?_⟩
  rw [Pins.Layout.stride,Pins.Layout.offset,← h.pins.literal,literal,← h.pins.teams,teams,← h.pins.link,link,
    BroadcastFrame.stride]; omega

/-- The copied evaluation prefix and jointly programmed literal supply all the native
geometry inputs on their actual addresses. The geometry can use arbitrary initialized
or uninitialized values in all of its scratch regions. -/
theorem profile_geometry_input {w reserve o b d teams tallyDim : ℕ} {L : Pins.Layout}
    (P : Pins.ProcessorFields L) (f : BroadcastFrame) (A : AdviceLayout) (rp : ReferencePacket w d)
    (pub : Arg → Word w) (m : Memory w) (word : Fin reserve → Bool)
    (declarations : List Bool) (tally extra : ℕ) (claims : Fin teams → Fin tallyDim → ℕ)
    (post : ProfileOperands P f A rp pub (padded (evaluation (List.ofFn word++declarations) tally claims) extra) m)
    (D : Packing.Directory.Layout) (head free team : ℕ) (boot : Stripe) (bootBits : List Bool)
    (strings : Fin D.entries → Fin D.description → Bool) (t : Table (Fin reserve ⊕ Fin 0) o b)
    (fresh off ell : ℕ) (old : Fin 81 → Word w) (fit : f.Fits w (pub 0).val) :
    let st := Allocation.stripe fresh reserve t.size o b off ell
    let dest := Allocation.output fresh reserve t.size o b w
    let packed := Allocation.packed fresh reserve t.size o b w
    let src := profileSources (reserve := reserve) f
    let bits := serialized (packet (w := w) fresh packed t src)
    let fs := Allocation.fields old fresh reserve t.size o b off ell
    JointImage D head free boot st bootBits bits strings team P → rp.extension = fs →
    (pub 0).val+112 ≤ f.dst → f.dst+1+reserve ≤ fresh → b ≤ w → 0 < ell →
    off+ell ≤ f.literal → GeometryOutput.packetCount reserve t.size o b*w ≤ f.processors*ell →
    Allocation.stop fresh reserve t.size o b w < 2^w →
    st.Fits f w (pub 0).val ∧ GeometryOutput.Placement pub dest fresh packed st.dense src t ∧
      PhysicalInput pub m f st L P dest fresh packed src t word := by
  intro st dest packed src bits fs image ext past before width positive literal cap room
  have dims := packet_dimensions post.frame
  have clear (i : Fin reserve) : (pub 0).val+112 ≤ src i := by change _ ≤ f.dst+1+i.val; omega
  have srcBefore (i : Fin reserve) : src i < fresh := by have := i.isLt; change f.dst+1+i.val < _; omega
  have frame : (pub 0).val+112 ≤ fresh := by omega
  have stripe := Allocation.stripe_fits pub fresh off ell f t frame positive literal cap room
  have place := Allocation.placement pub fresh t src frame srcBefore width room
  have keep := image.stripe_install_eq false st bits (by simp) positive (by
    dsimp only [bits]; rw [serialized_length,packet_length,dims.1]; exact cap)
  have fields (i : Fin 81) : m ((pub 0).val+31+i.val) = fs i := (post.extension i).trans (congrFun ext i)
  have fixed := installed_resident m (pub 0).val fs fields
  have litword : f.literal < 2^w := post.frame.broadcast.2.2.2.1 ▸ (m ((pub 0).val+3)).isLt
  have read (i : Fin reserve) : m (src i) = wordBit w (word i) :=
    profile_word_at_padded word declarations claims post.header i
  have h := Allocation.physicalInput pub m old fresh off ell f L P src t word dims post.frame.broadcast fit
    srcBefore (fun i => Or.inr (clear i)) read (by omega) (by omega) room
  have input : (st.install P bits).ContainsInput m := keep.symm ▸ post.input
  exact ⟨stripe,place,fixed ▸ h input⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalPrepare

/-! # The consecutive supplemental and typed argument scans in the signed cell evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellSparse CellSparse.Packet

/-- The physical placement and measured private records of one owned generator cell. -/
structure Owned (Site : Type) where
  /-- Actual sparse packet with original boxes, ordinary rows, reports and external wires. -/
  placed : Placed Site
  /-- The four supplemental controls and the reserved tail position. -/
  layout : Layout
  /-- Beginning of the ordinary geometry record array. -/
  geometry : ℕ
  /-- Supplemental records emitted from private original site descriptions. -/
  extra : List Record
  /-- Owner column of the subsequent call row. -/
  callRow : ℕ

/-- The quantities compared with the actual runtime sidecar counters. -/
def Owned.cell {Site : Type} (o : Owned Site) : Cell :=
  ⟨o.layout,measured o.geometry o.placed.rows o.extra⟩

/-- Actual typed argument of this cell, with four tail descriptors in the order
emitted by the supplemental prepass. -/
def Owned.typed {Site : Type} (o : Owned Site) : TypedBatch.Task :=
  ⟨Supplement.task o.layout o.placed o.geometry o.extra,o.callRow⟩

variable {Site : Type} {w tasks controls count : ℕ}

/-- Physical data from the task and control table producers, public geometry, private
sidecar scan and boundary delivery. The record count of the public geometry is read
from the first word of its existing array. -/
structure Initial (o : Owned Site) (tasks controls i : ℕ) (m : Memory w) : Prop where
  taskRow : o.typed.Stored m tasks i
  controlRow : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords]
  tailBase : readings m (o.layout.tail+1) = o.geometry
  tailLength : readings m (o.layout.tail+2) = 1+(o.placed.rows.flatMap record).length+o.layout.reportWords
  privateCount : readings m o.layout.counters = o.extra.length
  privateWords : readings m (o.layout.counters+1) = (o.extra.flatMap record).length
  report : o.layout.reportWords = (fieldList vector o.placed.reports).length
  prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length = o.layout.tail
  original : Original o.placed o.layout o.geometry o.extra m
  mergeRoom : Room o.cell w
  typedRoom : o.typed.callRow+2 < 2^w ∧ o.typed.cell.Room w
  separateCount : o.layout.merged < o.layout.tail ∨ o.layout.tail+12 ≤ o.layout.merged

/-- Decode all ten initial supplemental reads from the two actual table rows and
the original producer arrays. The exclusive descriptor endpoint follows from the
seven-word row and the known number of trailing descriptors. -/
theorem Initial.stored {m : Memory w} {o : Owned Site} {i : ℕ} (h : Initial o tasks controls i m) :
    Stored o.cell tasks controls i m := by
  have geom := h.original.geom ⟨0,by simp [fieldList]⟩
  refine ⟨tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra h.prefixEnd h.taskRow,
    h.controlRow ⟨0,by simp⟩,h.controlRow ⟨1,by simp⟩,h.controlRow ⟨2,by simp⟩,
    h.controlRow ⟨3,by simp⟩,h.tailBase,h.tailLength,?_,h.privateCount,h.privateWords⟩
  simpa [fieldList,Owned.cell,measured] using geom

/-- Address protection for the two successive scans. The physical task and scalar
frame words must survive the supplemental descriptor patches. The typed batch then
uses its own chronological source and output separation. -/
structure Allocation (frame tasks controls count w : ℕ) (owned : ℕ → Owned Site) : Prop where
  scanReads : ∀ j < count, ∀ k < j, ∀ a ∈ (owned j).cell.sources tasks controls j, (owned k).cell.Outside a
  originals : ∀ i < count, ∀ k ≤ i, ∀ a, originalSource (owned i).placed (owned i).layout
    (owned i).geometry (owned i).extra a → (owned k).cell.Outside a
  patched : ∀ i < count, ∀ k, i < k → k < count → ∀ a,
    (owned i).typed.SourceAt tasks i a → (owned k).cell.Outside a
  taskRows : ∀ i < count, ∀ k < count, ∀ j < 7, (owned k).cell.Outside (tasks+7*i+j)
  frameWords : ∀ k < count, ∀ j ∈ [30,89,90], (owned k).cell.Outside (frame+j)
  typed : TypedBatch.Allocated w tasks count (fun i => (owned i).typed)

/-- The two consecutive native entries used by the real signed evaluator. -/
def prepareArguments : Code := .seq entry TypedBatch.entry

set_option maxRecDepth 3500 in
/-- First patch only the owned cells using their private counts, then run the real
typed initializer on all patched chunks and publish both argument fields in each call
row. Both stages share one memory and the ordinary evaluator frame. -/
theorem prepareArguments_run {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30) = w) (len : readings m ((pub 0).val+90) = count)
    (base : readings m ((pub 0).val+89) = tasks) (ctrl : readings m (readings m ((pub 0).val+92)+11) = controls)
    (taskFit : tasks+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) tasks controls i m)
    (alloc : Allocation (pub 0).val tasks controls count w owned) :
    let cells := fun i => (owned i).cell
    let rows := fun i => (owned i).typed
    let patched := written m cells count
    ∃ es t, Runs pub mac prepareArguments s m es t (TypedBatch.written patched rows count) ∧
      traceCost es ≤ 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
        (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (rows k).cell.cost w) j)+1 ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧ TypedBatch.Ready tasks count count t := by
  intro cells rows patched
  obtain ⟨xs,u,merge,b₁,_,_⟩ := entry_run (pub := pub) (mac := mac) s m cells frame pointer len base ctrl
    taskFit controlFit (fun i hi => ⟨(init i hi).stored,(init i hi).mergeRoom⟩) alloc.scanReads
  have kept (j : ℕ) (hj : j ∈ [30,89,90]) : patched ((pub 0).val+j) = m ((pub 0).val+j) :=
    preserve m cells (i := 0) (Nat.zero_le _) _ (fun k _ hk => alloc.frameWords k hk j hj)
  have source (i : ℕ) (hi : i < count) : (rows i).Stored patched tasks i ∧ (rows i).cell.Stored patched := by
    have h := init i hi
    exact ⟨task_row m cells _ h.taskRow (alloc.taskRows i hi),
      typed_stored m cells hi (owned i).placed (owned i).geometry (owned i).callRow (owned i).extra rfl
        h.report h.prefixEnd h.stored h.mergeRoom h.original h.separateCount (alloc.originals i hi) (alloc.patched i hi)⟩
  obtain ⟨ys,t,initRun,b₂,done⟩ := TypedBatch.entry_run pub mac u patched rows (by omega)
    ((congrArg Fin.val (kept 30 (by decide))).trans width) ((congrArg Fin.val (kept 89 (by decide))).trans base)
    ((congrArg Fin.val (kept 90 (by decide))).trans len) taskFit alloc.typed source (fun i hi => (init i hi).typedRoom)
  have full := merge.seq initRun
  refine ⟨_,t,full,?_,full.unsigned_events (by decide),done⟩
  rw [show traceCost (xs++ys) = traceCost xs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
  omega

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end
