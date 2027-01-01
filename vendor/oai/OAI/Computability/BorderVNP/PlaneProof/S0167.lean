module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0113
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0100

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalInit

/-! # Native initialization of the directed cable interval scan

The public setup loads the six pointers and sizes from the frame. A counted loop
clears the entire square table, including equal-label pairs. It makes no writes
to cable ordinals. Their entries are assigned when the scan reaches the cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the geometry and scratch configuration, then compute the square table length. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3,
  readFrame 3 62 63 6, readFrame 4 62 63 7, readFrame 5 62 63 48,
  readFrame 6 62 63 56, readFrame 7 62 63 57, readFrame 8 62 63 58,
  .binary .mul 9 6 6]

private theorem read_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState) :
    (readFrame d 62 63 f).fixedEval pub s = ⟨Function.update
      (Function.update (Function.update s.reg 63 f.val) 62 (pub 0+f.val)) d
        (s.mem (pub 0+f.val)), s.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedEval, Code.evalNat, addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem read_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (s : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub s := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.fixedSafe, Code.fixedEval,
    Code.safeReadOnly, Code.evalNat, addressOpFits, hf]
  omega

/-- Execute the fixed configuration code from any incoming register bank. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  obtain ⟨h3,h4,h5,h6,h7,h8⟩ := fields
  have hs : l.alphabet*l.alphabet < 2^w := by simpa only [pow_two] using fit.squareFit
  have ha := fit.frameFit
  have hf' : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 58) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    read_safe d f _ _ _ (by rw [hf']; omega)
  apply (Code.runFixed setup pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · intro j hj
      rcases j with ⟨j,hj'⟩
      change j ≤ 9 at hj
      interval_cases j <;>
        simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
          addressOp, NatState.ofWords, hf', h3,h4,h5,h6,h7,h8, Layout.regValue, pow_two]
    · simp (config := { decide := true }) [setup, Code.block, read_eval, Code.fixedEval, Code.evalNat,
        NatState.ofWords]
  · simp (config := { decide := true }) [setup, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, read_eval, NatState.ofWords, hf', h6, hs,
      fs _ _ _ (by decide : (6 : Word 8).val ≤ 58), fs _ _ _ (by decide : (7 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (48 : Word 8).val ≤ 58), fs _ _ _ (by decide : (56 : Word 8).val ≤ 58),
      fs _ _ _ (by decide : (57 : Word 8).val ≤ 58), fs _ _ _ (by decide : (58 : Word 8).val ≤ 58)]
    constructor
    · rintro rfl
      simp at ha
    · omega

/-- Clear one directed label-pair entry on each loop iteration. -/
def clear : Code := .block [
  .copy 13 0, .whileLt 13 9 (.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1])]

private theorem zero_succ (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- After clearing, all directed widths are zero and the other addresses have their incoming words. -/
theorem run_clear {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (widthsFit : l.widths+l.alphabet^2 ≤ 2^w) (squareFit : l.alphabet^2 < 2^w) :
    BoundedRun pub macros clear s m (4*l.alphabet^2+2)
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  let b := Code.block [.binary .add 14 7 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 9 = l.alphabet^2 :=
    ⟨h.2.1, h.1 9 (by decide)⟩
  have step (i : ℕ) (hi : i < l.alphabet^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h7 : z.reg 7 = l.widths := h.1 7 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := by omega
    have inc : i+1 < 2^w := by omega
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h7,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨Layout.Ready.fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h7,h13,h0]
      rw [show z.mem = _ from h.2.2, zero_succ]
  have start := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := start.seq (b := .whileLt 13 9 b) (t := (l.alphabet^2-0)*(3+1)+1) (Q := P (l.alphabet^2))
    (fun u mu hu => run_counted_loop pub macros 13 9 b (l.alphabet^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨Layout.Ready.fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.alphabet^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

/-- Load the geometry configuration and initialize its pair-width scratch array. -/
def init : Code := .seq setup clear

/-- Full native initialization, with the instruction budget uniform in the incoming bank and memory. -/
theorem run_init {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (fields : l.Fields (readings m)) :
    BoundedRun pub macros init s m (setup.slots+(4*l.alphabet^2+2))
      (fun z => l.Ready z ∧ z.mem = zeroPrefix l.widths (l.alphabet^2) (readings m)) := by
  apply (run_setup pub macros s m l fit hf fields).seq
  intro u mu hu
  exact (run_clear pub macros l u mu hu.1 fit.widthsFit fit.squareFit).mono le_rfl
    fun z hz => ⟨hz.1, by rw [hz.2, show readings mu = readings m from hu.2]⟩

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalKernel

/-! # Native per-cable instruction block for the public cube-packet interval pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the two processed cells and their width. Preserve direction, and add the
whole live cable to its ordered-label counter with one native store per result. -/
def cableStep : Code := .block [
  .binary .mul 14 2 13, .binary .add 14 3 14, .load 15 14,
  .binary .add 14 14 1, .load 16 14, .binary .add 14 14 1, .load 17 14,
  .binary .add 18 8 13,
  .ifEq 15 16 (.store 18 0) (.block [
    .binary .add 19 5 15, .load 19 19, .binary .add 20 5 16, .load 20 20,
    .binary .mul 19 19 6, .binary .add 19 19 20, .binary .add 19 7 19,
    .load 20 19, .store 18 20, .binary .add 20 20 17, .store 19 20]),
  .binary .add 13 13 1]

set_option maxHeartbeats 2000000 in
/-- The fixed native instruction block reads this cable's real row and label words,
stores its correct ordered-bin ordinal, and retains every other completed interval. -/
theorem run_cableStep {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {i : ℕ} (hi : i < l.count)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i)
    (image : l.Image before i (readings m)) :
    BoundedRun pub macros cableStep s m cableStep.slots (fun z =>
      l.Ready z ∧ z.reg 13 = i+1 ∧ l.Image before (i+1) z.mem) := by
  let z := NatState.ofWords s m
  have r0 : z.reg 0 = 0 := ready 0 (by decide)
  have r1 : z.reg 1 = 1 := ready 1 (by decide)
  have r2 : z.reg 2 = 3 := ready 2 (by decide)
  have r3 : z.reg 3 = l.cables := ready 3 (by decide)
  have r5 : z.reg 5 = l.labels := ready 5 (by decide)
  have r6 : z.reg 6 = l.alphabet := ready 6 (by decide)
  have r7 : z.reg 7 = l.widths := ready 7 (by decide)
  have r8 : z.reg 8 = l.ordinals := ready 8 (by decide)
  have r13 : z.reg 13 = i := idx
  have same (a : ℕ) (ha : a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
      l.labels+l.src before i,l.labels+l.dst before i]) : z.mem a = before a :=
    image.outside _ (fit.input i hi a ha).1 (fit.input i hi a ha).2
  have e0 : z.mem (l.cables+3*i) = l.src before i := same _ (by simp)
  have e1 : z.mem (l.cables+3*i+1) = l.dst before i := same _ (by simp)
  have e2 : z.mem (l.cables+3*i+1+1) = l.width before i := same (l.cables+3*i+2) (by simp)
  have ls : z.mem (l.labels+l.src before i) = before (l.labels+l.src before i) := same _ (by simp)
  have ld : z.mem (l.labels+l.dst before i) = before (l.labels+l.dst before i) := same _ (by simp)
  have key := l.key_lt fit hi
  have width := image.widths _ key
  change z.mem (l.widths+l.key before i) = l.prefix before i (l.key before i) at width
  have keyEq : before (l.labels+l.src before i)*l.alphabet+before (l.labels+l.dst before i) = l.key before i := rfl
  have a0 : 3*i < 2^w := by have := fit.cableFit; omega
  have a1 : l.cables+3*i < 2^w := by have := fit.cableFit; omega
  have a2 : l.cables+3*i+1 < 2^w := by have := fit.cableFit; omega
  have a3 : l.cables+3*i+1+1 < 2^w := by have := fit.cableFit; omega
  have ao : l.ordinals+i < 2^w := by have := fit.ordinalsFit; omega
  have ai : i+1 < 2^w := by have := fit.countFit; omega
  have asrc := (fit.labelsFit i hi (l.src before i) (by simp)).1
  have adst := (fit.labelsFit i hi (l.dst before i) (by simp)).1
  have ak : l.key before i < 2^w := key.trans fit.squareFit
  have am : before (l.labels+l.src before i)*l.alphabet < 2^w := by omega
  have aw : l.widths+l.key before i < 2^w := by have := fit.widthsFit; omega
  have updateFits (hc : l.src before i ≠ l.dst before i) :
      z.mem (l.widths+l.key before i)+l.width before i < 2^w := by
    rw [width]
    simpa [Layout.prefix,Finset.sum_range_succ,hc] using fit.volume (i+1) hi (l.key before i)
  have safe : cableStep.fixedSafe w (readings pub) z := by
    by_cases eq : l.src before i = l.dst before i
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r0,r1,r2,r3,r8,r13,e0,e1,e2,
        eq,a0,a1,a2,a3,ai,ao]
    · simp (config := {decide := true}) [cableStep,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,
        keyEq,eq,a0,a1,a2,a3,ai,ao,asrc,adst,ak,am,aw,updateFits eq]
  apply (cableStep.runFixed pub macros s m safe).mono le_rfl
  rintro t rfl
  refine ⟨ready.fixed (c := cableStep) (by decide) _,?_,?_⟩
  · change (cableStep.fixedEval (readings pub) z).reg 13 = i+1
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,eq]
  have wrote : (cableStep.fixedEval (readings pub) z).mem = l.store before z.mem i := by
    by_cases eq : l.src before i = l.dst before i <;>
      simp (config := {decide := true}) [cableStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        r0,r1,r2,r3,r5,r6,r7,r8,r13,e0,e1,e2,ls,ld,keyEq,eq,Layout.store]
  rw [wrote]
  exact image.store fit hi

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsLoad

/-! # Native field calculation for the shared record of two distinct groups -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The rank of a real pair fits in the reserved triangular suffix. -/
theorem Layout.index_lt {l : Layout} {s t : ℕ} (hs : s < t) (ht : t < l.groups) :
    l.rowIndex s t < l.dataCount+l.groups.choose 2 := by
  have h := Nat.choose_le_choose 2 ht
  rw [choose_succ_two] at h
  dsimp [rowIndex]
  omega

private theorem square_key {s t d : ℕ} (hs : s < d) (ht : t < d) : s*d+t < d^2 := calc
  _ < (s+1)*d := by rw [Nat.add_mul,one_mul]; omega
  _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two _).symm

/-- The fixed instruction block for reading the two owners and the declared width,
and forming the addresses of their two views. The inner symbol is in register 14. -/
def loadFields : Code := .block [
  .binary .mul 16 2 15,.binary .add 16 11 16,
  .binary .add 17 6 14,.load 17 17,.binary .add 18 6 13,.load 18 18,
  .binary .mul 22 14 3,.binary .add 22 22 13,.binary .mul 23 13 3,.binary .add 23 23 14,
  .binary .mul 24 22 4,.binary .add 24 7 24,.binary .add 24 24 5,.load 19 24,.binary .add 19 8 19,
  .binary .mul 20 10 22,.binary .add 20 9 20,.binary .mul 21 10 23,.binary .add 21 9 21]

/-- The buffered row fields, with the original loop indices intact. -/
structure Buffered (l : Layout) (before : ℕ → ℕ) (s t : ℕ) (z : NatState) : Prop where
  /-- Immutable configuration registers. -/
  ready : l.Ready z
  /-- Outer and inner loop counters and output cursor. -/
  counters : z.reg 13 = t ∧ z.reg 14 = s ∧ z.reg 15 = l.rowIndex s t
  /-- Absolute start of this seven-word output. -/
  record : z.reg 16 = l.address (l.rowIndex s t)
  /-- Actual first and second owner, list width and both destination addresses. -/
  fields : z.reg 17 = before (l.owners+s) ∧ z.reg 18 = before (l.owners+t) ∧
    z.reg 19 = l.selectors+l.crossWidth before s t ∧ z.reg 20 = l.view s t ∧ z.reg 21 = l.view t s

set_option maxHeartbeats 2000000 in
/-- Correct natural contents and address safety of the physical group-row read.
The fresh descriptor is computed from the real declaration and owner arrays. -/
theorem run_loadFields {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (before : ℕ → ℕ) (fit : l.Fits w before) {s t : ℕ} (hs : s < t) (ht : t < l.groups)
    (bank : Bank w) (m : Memory w) (ready : l.Ready (.ofWords bank m))
    (ct : (bank 13).val = t) (cs : (bank 14).val = s) (ci : (bank 15).val = l.rowIndex s t)
    (image : l.Image before (l.rowIndex s t) (readings m)) :
    BoundedRun pub macros loadFields bank m loadFields.slots (fun z =>
      Buffered l before s t z ∧ z.mem = readings m) := by
  let z := NatState.ofWords bank m
  have r2 : z.reg 2 = 7 := ready 2 (by decide)
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have r4 : z.reg 4 = l.axes := ready 4 (by decide)
  have r5 : z.reg 5 = l.axis := ready 5 (by decide)
  have r6 : z.reg 6 = l.owners := ready 6 (by decide)
  have r7 : z.reg 7 = l.lengths := ready 7 (by decide)
  have r8 : z.reg 8 = l.selectors := ready 8 (by decide)
  have r9 : z.reg 9 = l.banks := ready 9 (by decide)
  have r10 : z.reg 10 = l.stride := ready 10 (by decide)
  have r11 : z.reg 11 = l.records := ready 11 (by decide)
  have r13 : z.reg 13 = t := ct
  have r14 : z.reg 14 = s := cs
  have r15 : z.reg 15 = l.rowIndex s t := ci
  have hrow := l.index_lt hs ht
  have hout := fit.recordsFit
  change l.records+7*(l.dataCount+l.groups.choose 2) ≤ 2^w at hout
  have ext (a : ℕ) (ha : a ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13]) :
      z.mem a = before a := by
    apply image.outside
    have ho := fit.separate t ht s hs a ha
    dsimp [Layout.address] at *
    omega
  have ro := ext (l.owners+s) (by simp)
  have rt := ext (l.owners+t) (by simp)
  have rd : z.mem (l.lengths+(s*l.groups+t)*l.axes+l.axis) = l.crossWidth before s t := ext _ (by simp)
  have ks := square_key (hs.trans ht) ht
  have kt := square_key ht (hs.trans ht)
  have kl (k : ℕ) (hk : k < l.groups^2) : l.lengths+k*l.axes+l.axis < 2^w := by
    have h := Nat.mul_le_mul_right l.axes hk
    rw [Nat.succ_mul] at h
    have := fit.lengthsFit
    have := fit.axisFit
    omega
  have kb (k : ℕ) (hk : k < l.groups^2) : l.banks+l.stride*k < 2^w := by
    have h := Nat.mul_le_mul_left l.stride hk
    rw [Nat.mul_succ] at h
    by_cases hz : l.stride = 0
    · have hb : l.banks < 2^w := r9 ▸ (bank 9).isLt
      simpa [hz] using hb
    · have := fit.viewsFit; omega
  have kvs := kb _ ks
  have kvt := kb _ kt
  have kvl := kl _ ks
  have hstride : l.stride < 2^w := r10 ▸ (bank 10).isLt
  have hlen := (fit.widthFit t ht s hs).trans_lt hstride
  have hsafe : loadFields.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,
      rd,hlen]
    have := fit.square
    have := fit.ownersFit
    omega
  apply (loadFields.runFixed pub macros bank m hsafe).mono le_rfl
  rintro result rfl
  change Buffered l before s t (loadFields.fixedEval (readings pub) z) ∧ (loadFields.fixedEval (readings pub) z).mem = z.mem
  refine ⟨⟨ready.fixed (c := loadFields) (by decide) _,?_,?_,?_⟩,?_⟩
  all_goals simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.address,Layout.view,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r13,r14,r15,rd,ro,rt]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeBudget

/-! # The paper's joint-weight bound on native team totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

/-- Every team total actually written by the public pass, measured in the paper's
units, is at most the mean weight plus the largest permitted group weight. -/
theorem Tables.team_weight_le {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) (M : ℚ) (hM : 0 ≤ M)
    (hw : ∀ i < l.groups, unscale (ws i) ≤ M) (j : Fin (l.r+1)) :
    unscale (mem (l.totals+j.val)) ≤
      ((List.range l.groups).map (fun i => unscale (ws i))).sum/(l.r+1)+M := by
  rw [t.totals, congrFun (loads_unscale l.r ws l.groups) j]
  apply assigned_weight_le _ M hM
  intro y hy
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hy
  exact ⟨by unfold unscale; positivity, hw i (List.mem_range.mp hi)⟩

/-- The owner stored for group `i` minimizes the current rational joint load, with
the paper's numerical tie rule. -/
theorem Tables.owner_eq_rational {l : Layout} {ws orig mem : ℕ → ℕ}
    (t : Tables l ws orig l.groups mem) {i : ℕ} (hi : i < l.groups) :
    mem (l.owners+i) = (firstMinimum (assignGroups
      ((List.range i).map (fun k => unscale (ws k))) (fun _ : Fin (l.r+1) => 0))).val := by
  rw [t.owners i hi, ← loads_unscale l.r ws i, firstMinimum_unscale]
  rfl

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamBudgetGuard

/-! # Exact native rejection of team schedules exceeding their physical budgets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After testing the current word against both limits, subtract it from the
remaining aggregate allowance and advance to the next team. -/
def row : Code := .block [.binary .add 21 3 0,.load 22 21,
  .ifLt 4 22 .reject (.ifLt 5 22 .reject (.block [.binary .sub 5 5 22,.binary .add 0 0 1]))]

/-- Public, memory-preserving check of all the actual team totals. -/
def check : Code := setup.seq (.whileLt 0 2 row)

/-- Both capacity checks of Section 8.2 in scaled integer units. -/
def Layout.Passes (l : Layout) (m : ℕ → ℕ) : Prop :=
  (∀ i < l.teams, m (l.totals+i) ≤ l.teamLimit) ∧ l.prefix m l.teams ≤ l.totalLimit

private theorem prefix_good {l : Layout} {m : ℕ → ℕ} :
    (∀ i, 0 ≤ i → i < l.teams →
      m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) ↔ l.Passes m := by
  constructor
  · intro h
    refine ⟨fun i hi => (h i (by omega) hi).1, ?_⟩
    cases he : l.teams with
    | zero => simp [Layout.prefix]
    | succ r => exact (h r (by omega) (by omega)).2
  · rintro ⟨h,hs⟩ i _ hi
    exact ⟨h i hi,(Finset.sum_le_sum_of_subset (Finset.range_mono hi)).trans hs⟩

private theorem row_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (m : ℕ → ℕ) (frame : ℕ) (fit : l.Fits frame w) (i : ℕ) (hi : i < l.teams)
    (s : Bank w) (mu : Memory w) (h : Prefix l m i (.ofWords s mu)) :
    TestRun pub macros row s mu row.slots
      (m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit) (Prefix l m (i+1)) := by
  let ok := m (l.totals+i) ≤ l.teamLimit ∧ l.prefix m (i+1) ≤ l.totalLimit
  have r0 : readings s 0 = i := h.cursor
  have r1 : readings s 1 = 1 := h.one
  have r2 : readings s 2 = l.teams := h.teams
  have r3 : readings s 3 = l.totals := h.totals
  have r4 : readings s 4 = l.teamLimit := h.limit
  have r5 : readings s 5 = l.totalLimit-l.prefix m i := h.remaining
  have hm : readings mu = m := h.mem
  have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.teams ▸ (s 2).isLt)
  have addr := fit.address i hi
  have old := h.within
  have next : l.prefix m (i+1) = l.prefix m i + m (l.totals+i) := Finset.sum_range_succ ..
  have res : TestRun pub macros row s mu row.slots ok (fun z => ok → Prefix l m (i+1) z) := by
    apply CubeLengths.readTest _ _ _ _ _ (by decide)
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.relaxReject,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha]
      omega
    · by_cases hp : l.teamLimit < m (l.totals+i) <;>
        by_cases ha : l.totalLimit-l.prefix m i < m (l.totals+i) <;>
        simp (config := {decide := true}) [row,Code.block,Code.safeReadOnly,Code.evalNat,
          addressOp,addressOpFits,r0,r1,r3,r4,r5,hm,addr,inc,hp,ha,ok,next] <;> omega
    · rintro ⟨hp,ha⟩
      have hper := not_lt.mpr hp
      have hrem : ¬ l.totalLimit-l.prefix m i < m (l.totals+i) := by omega
      constructor <;>
        simp (config := {decide := true}) [row,Code.block,Code.evalNat,addressOp,r0,r1,r2,r3,r4,r5,hm,
          hper,hrem,next] <;> omega
  exact ⟨fun good => (res.complete good).mono le_rfl (fun _ h' => h' good),fun r =>
    ⟨(res.sound r).1, (res.sound r).2 (res.sound r).1⟩⟩

/-- The check returns exactly for arrays satisfying the individual and aggregate
limits. A malformed word can be rejected before any budget subtraction. -/
theorem check_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (fields : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    TestRun pub macros check s m (setup.slots+l.teams*(row.slots+1)+1) (l.Passes (readings m))
      (fun z => z.mem = readings m) := by
  let I := Prefix l (readings m)
  let good i := readings m (l.totals+i) ≤ l.teamLimit ∧ l.prefix (readings m) (i+1) ≤ l.totalLimit
  have regs (i : ℕ) (z : NatState) (h : I i z) : z.reg 0 = i ∧ z.reg 2 = l.teams :=
    ⟨h.cursor,h.teams⟩
  have step (i : ℕ) (hi : i < l.teams) (u : Bank w) (mu : Memory w)
      (h : I i (.ofWords u mu)) : TestRun pub macros row u mu row.slots (good i) (I (i+1)) :=
    row_test pub macros l (readings m) _ fit i hi u mu h
  have start := (run_setup pub macros l s m fields fit).asTest (by decide)
  apply (start.seq fun u mu hz => test_counted_loop 0 2 row l.teams (fun _ => row.slots)
    good I regs step 0 (Nat.zero_le _) u mu hz).mono
  · simp [Finset.sum_const,Nat.add_assoc]
  · simpa only [true_and] using (show True ∧ (∀ i, 0 ≤ i → i < l.teams → good i) ↔ _ by
      rw [true_and]; exact prefix_good)
  · exact fun _ hz => hz.mem

/-- The reflected check uses the paper's rational limits on actual word totals. -/
theorem Layout.passes_iff_rational (l : Layout) (m : ℕ → ℕ) :
    l.Passes m ↔ (∀ i < l.teams, TeamNative.unscale (m (l.totals+i)) ≤ (l.X₀ : ℚ)/256) ∧
      TeamNative.unscale (l.prefix m l.teams) ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  simp only [Layout.Passes,l.le_teamLimit,l.le_totalLimit]

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexTrialRoom

/-! # Space and width bounds for all linked scans of the sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Scoring and committing consume exactly the arrays constructed by initialization. -/
def Layout.trialFrame (l : Layout) (labels : ℕ) : Frame :=
  ⟨l.labels,l.cells,labels,l.heads,l.nodes,l.data,l.cableMean,l.dataMean⟩

/-- The frame decoders for the constructor and consumer agree definitionally. -/
theorem trialFrame_decode (b : ℕ) (m : ℕ → ℕ) :
    (layout b m).trialFrame (m (b+48)) = Frame.decode b m := rfl

/-- Every opposite endpoint in the scan is a cell and the sum of the widths at
a cell is bounded by the sum of the original cable widths. -/
theorem incidents_bounded (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : ℕ)
    {j : ℕ} (hj : j ≤ l.cableCount) :
    let es := incidents (cableAt l m) c j
    (∀ e ∈ es, e.other < l.cells) ∧ (es.map Incident.width).sum ≤ sumWidth (Cable.width ∘ cableAt l m) j := by
  induction j with
  | zero => simp [incidents,sumWidth]
  | succ j ih =>
    have old := ih (Nat.le_of_succ_le hj)
    have ⟨hs,hd⟩ := ep.cables j hj
    dsimp only at old ⊢
    by_cases eq : (cableAt l m j).src = (cableAt l m j).dst
    · simp only [incidents,Cable.prepend,ite_eq_left eq,sumWidth,Function.comp_apply]
      exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩
    · by_cases src : c = (cableAt l m j).src <;> by_cases dst : c = (cableAt l m j).dst
      · exact (eq (src.symm.trans dst)).elim
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_left src,ite_eq_right dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hd,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_left dst,
          List.forall_mem_cons,List.map_cons,List.sum_cons,sumWidth,Function.comp_apply]
        exact ⟨⟨hs,old.1⟩,by omega⟩
      · simp only [incidents,Cable.prepend,ite_eq_right eq,ite_eq_right src,ite_eq_right dst,sumWidth]
        exact ⟨old.1,old.2.trans (Nat.le_add_right ..)⟩

private theorem weight_bounds (q : Query) (m : ℕ → ℕ) (e : Incident) (hz : 0 < q.Z) :
    (q.weights m e).1 ≤ e.width*q.Z^2 ∧ (q.weights m e).2 ≤ e.width*q.Z^2 := by
  let f := if e.dir = 0 then q.dst else q.src
  let old := edgeBefore q.Z q.cell e.other (m (q.labels+e.other)) f e.width
  have lo : old ≤ e.width*q.Z := by
    dsimp [old,edgeBefore]
    split
    · split <;> first | exact Nat.zero_le _ | exact le_rfl
    · exact Nat.le_mul_of_pos_right _ hz
  have bigger := Nat.le_mul_of_pos_right (e.width*q.Z) hz
  rw [pow_two, ← Nat.mul_assoc]
  refine ⟨lo.trans bigger,?_⟩
  change edgeAfter q.Z q.cand _ old ≤ _
  unfold edgeAfter
  split_ifs <;> first | exact Nat.mul_le_mul_right _ lo | exact Nat.zero_le _

/-- Every prefix and full incidence sum fits once the width sum scaled by `Z²` fits. -/
theorem sums_le (q : Query) (m : ℕ → ℕ) (es : List Incident) (hz : 0 < q.Z) :
    (q.sums m es).1 ≤ (es.map Incident.width).sum*q.Z^2 ∧
    (q.sums m es).2 ≤ (es.map Incident.width).sum*q.Z^2 := by
  induction es with
  | nil => simp [Query.sums]
  | cons e es ih =>
    simp only [Query.sums,List.map_cons,List.sum_cons,Nat.add_mul] at ih ⊢
    have both := weight_bounds q m e hz
    exact ⟨Nat.add_le_add both.1 ih.1,Nat.add_le_add both.2 ih.2⟩

/-- All native probes and row products along a linked list fit the allocated word. -/
theorem Linked.queryRoom {m : ℕ → ℕ} (q : Query) {bound ptr : ℕ} {es : List Incident}
    (h : Linked m q.nodes bound ptr es) (w cells : ℕ) (nodes : q.nodes+4*bound ≤ 2^w)
    (labels : q.labels+cells ≤ 2^w) (other : ∀ e ∈ es, e.other < cells)
    (width : (es.map Incident.width).sum*q.Z^2 < 2^w) : q.room w m ptr es := by
  induction es generalizing ptr with
  | nil => trivial
  | cons e es ih =>
    have own := other e (by simp)
    have cap := h.2.1
    have live := h.1
    simp only [List.map_cons,List.sum_cons,Nat.add_mul] at width
    refine ⟨?_,by omega,by omega,ih h.2.2.2.2.2 (fun b hb => other b (by simp [hb])) (by omega)⟩
    unfold nodeAddr; omega

/-- Across arbitrary trials and commits the label and mean words can change.
Agreement on the heads, linked nodes and per-cell delivery widths is sufficient
for all remaining address and overflow guards. -/
theorem frame_room {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) (t : ℕ → ℕ) (labelBase w c v i : ℕ)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels)
    (heads : t (l.heads+c) = a.mem (l.heads+c))
    (nodes : ∀ x, l.nodes ≤ x → x < l.nodes+8*l.cableCount → t x = a.mem x)
    (data : t (l.data+c) = a.mem (l.data+c)) (addr : l.dataMean+l.labels ≤ 2^w)
    (labs : labelBase+l.cells ≤ 2^w)
    (cw : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w)
    (dw : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w) :
    (l.trialFrame labelBase).room w c v i t (incidents (cableAt l m) c l.cableCount) := by
  let es := incidents (cableAt l m) c l.cableCount
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  have link : Linked t l.nodes (2*l.cableCount) (t (l.heads+c)) es := by
    rw [heads]; exact (view.lists c hc).copy le_rfl (fun x hx hy => nodes x hx (by omega))
  obtain ⟨other,widths⟩ := incidents_bounded l m ep c le_rfl
  have mass := (Nat.mul_le_mul_right (l.labels^2) widths).trans_lt cw
  have de := view.data c hc
  have demand := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = c then (deliveryAt l m j).2 else 0)
    (g := Prod.snd ∘ deliveryAt l m) (i := l.deliveryCount) le_rfl
    (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
  let p := l.trialFrame labelBase
  let q := p.query c v i
  change p.room w c v i t es
  have square : l.labels*l.labels = l.labels^2 := (pow_two _).symm
  refine ⟨hz,?_,?_⟩
  · change (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) < 2^w
    split <;> omega
  · change if i < l.labels^2 then l.heads+c < 2^w ∧ Chain t l.nodes (t (l.heads+c)) es ∧
      q.room w t (t (l.heads+c)) es ∧ (q.sums t es).1 < 2^w ∧ (q.sums t es).2 < 2^w
      else l.data+c < 2^w ∧ t (l.data+c)*l.labels^2 < 2^w
    split
    · have sum := sums_le q t es hz
      exact ⟨by omega,link.chain,link.queryRoom q w l.cells (show l.nodes+4*(2*l.cableCount) ≤ 2^w by omega)
        labs other mass,sum.1.trans_lt mass,sum.2.trans_lt mass⟩
    · rw [data,de]
      exact ⟨by omega,(Nat.mul_le_mul_right _ demand).trans_lt dw⟩

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstall

/-! # Native installation of the static cube header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM Packing.Directory.ISA

/-- Retain the coordinate width and initialize the row-width computation. -/
def nextWidth : Code := .block [.copy 31 46,.binary .add 45 33 1]

/-- The fixed installation fragment reads the primary frame, calculates both
binary widths and the packet volume, then writes the thirteen consecutive cells. -/
def install (n bits : ℕ) : Code := .seq setup (.seq (volumeCode n bits)
  (.seq HeaderInstall.width (.seq nextWidth (.seq HeaderInstall.width
  (.seq (.copy 32 46) (pushWords columns))))))

/-- Opcode tick allowance, including every loop test in both binary-width computations. -/
def Inputs.cost (l : Inputs) (n bits : ℕ) : ℕ :=
  95+n+bits+4*Nat.clog 2 l.a+4*Nat.clog 2 (l.cap+1)

/-- Static installation has a unique physical execution. -/
theorem install_deterministic (n bits : ℕ) : (install n bits).deterministic = true := by
  simp only [install,volumeCode,Code.deterministic,repeatOp_deterministic,HeaderInstall.width_deterministic,
    show setup.deterministic = true by decide,show nextWidth.deterministic = true by decide,
    show (pushWords columns).deterministic = true by decide,Bool.and_true]

private theorem outsideWidth (r : Reg) (h : r.val ≤ 33) : r.val < 45 ∨ 50 < r.val := Or.inl (by omega)

/-- The unique native initializer installs exactly the specified memory image on every
fitting input, regardless of the initial register bank or initial header contents. -/
theorem install_run {w n bits : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Inputs) (loaded : l.Loaded (readings pub) (readings m))
    (fit : l.Fits w n bits (readings pub 0)) :
    BoundedRun pub mac (install n bits) s m (l.cost n bits) (fun z => z.mem = l.image n bits (readings m)) := by
  have hw : 2 < 2^w := by have h := fit.primary; omega
  let cw := Nat.clog 2 l.a
  let rw := Nat.clog 2 (l.cap+1)
  have cost : l.cost n bits = setup.slots + (((n+1)+(bits+1)) + ((12+4*cw) +
      (2 + ((12+4*rw) + (1+27))))) := by
    change 95+n+bits+4*cw+4*rw = 39+_
    omega
  rw [cost]
  apply (setup_run pub mac s m l loaded fit).seq
  rintro t mt ⟨st,h40,h36,h27,h45,m0⟩
  apply (volumeCode_run pub mac t mt l fit h40 h36 h27).seq
  rintro u mu ⟨vol,keep,m1⟩
  have su := st.congr (fun j hj j27 _ _ => keep j j27 (by intro h; subst j; contradiction))
  have a : readings u 45 = l.a := (keep 45 (by decide) (by decide)).trans h45
  have run := HeaderInstall.width_run pub mac u mu hw
  rw [a] at run
  apply run.seq
  rintro v mv ⟨width1,keepMem,keepRegs⟩
  have sv := su.congr (fun j hj _ _ _ => keepRegs j (outsideWidth _ hj))
  have v27 := (keepRegs 27 (by decide)).trans vol
  have v46 : readings v 46 = cw := width1
  have vc : readings v 33 = l.cap := sv.cap
  have vone : readings v 1 = 1 := sv.one
  have room : nextWidth.fixedSafe w (readings pub) (.ofWords v mv) := by
    simpa (config := {decide := true}) [nextWidth,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,NatState.ofWords,vc,vone] using fit.cap
  apply (Code.runFixed nextWidth pub mac v mv room).seq
  rintro aBank aMem he
  let vv := (nextWidth.fixedEval (readings pub) (.ofWords v mv)).reg
  have ha : readings aBank = vv := congrArg NatState.reg he
  have am : readings aMem = readings mv := congrArg NatState.mem he
  have k (j : Reg) (h31 : j ≠ 31) (h45 : j ≠ 45) : readings aBank j = readings v j := by
    simp [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,h31,h45]
  have sa := sv.congr (fun j hj _ h31 _ => k j h31 (by intro h; subst j; contradiction))
  have a27 := (k 27 (by decide) (by decide)).trans v27
  have a31 : readings aBank 31 = cw := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,v46]
  have a45 : readings aBank 45 = l.cap+1 := by
    simp (config := {decide := true}) [ha,vv,nextWidth,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,vc,vone]
  have w2 := HeaderInstall.width_run pub mac aBank aMem hw
  rw [a45] at w2
  apply w2.seq
  rintro b mb ⟨width2,km,kr⟩
  have sb := sa.congr (fun j hj _ _ _ => kr j (outsideWidth _ hj))
  have b27 := (kr 27 (by decide)).trans a27
  have b31 := (kr 31 (by decide)).trans a31
  apply (Code.runFixed (.copy 32 46) pub mac b mb trivial).seq
  rintro c mc hc
  have cr : readings c = Function.update (readings b) 32 (readings b 46) := congrArg NatState.reg hc
  have cm : readings mc = readings mb := congrArg NatState.mem hc
  have kc (j : Reg) (j32 : j ≠ 32) : readings c j = readings b j := by simp [cr,j32]
  have sc := sb.congr (fun j _ _ _ j32 => kc j j32)
  have c32 : readings c 32 = rw := by rw [cr,Function.update_self]; exact width2
  have final := write_run pub mac c mc l fit sc ((kc 27 (by decide)).trans b27)
    ((kc 31 (by decide)).trans b31) c32
  have eq : readings mc = readings m := cm.trans (km.trans (am.trans (keepMem.trans (m1.trans m0))))
  simpa only [eq] using final

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderOffsets

/-! # Compact offsets of the cube declaration in the common header

The coordinate word comes first. The remaining words visit sorted symbol
pairs in row-major order with candidate cuts varying fastest. The native
dense row table includes a zero lower triangle, but this triangle consumes
no input bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.DeclarationBits

open RoutingISA.CubeLengths

/-- Whether dense row-major field `k` belongs to the unordered-pair triangle. -/
def upper (d a k : ℕ) : Prop := k/a/d ≤ k/a%d

instance (d a k : ℕ) : Decidable (upper d a k) := inferInstanceAs (Decidable (_ ≤ _ : Prop))

/-- The number of actual declaration fields preceding the dense table cursor. -/
def fieldsBefore (d a : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => fieldsBefore d a k + (decide (upper d a k)).toNat

/-- Address of the next actual field at this dense cursor. -/
def fieldStart (source d a cw rw k : ℕ) : ℕ := source+cw+fieldsBefore d a k*rw

/-- Division and remainder in the native loop test exactly the ordered pair
used by the square table's finite enumeration. -/
theorem upper_iff {d a : ℕ} (k : Fin (d*d*a)) :
    upper d a k.val ↔ ((entryOrder d a).symm k).1.1 ≤ ((entryOrder d a).symm k).1.2 := Iff.rfl

end Cube.DeclarationBits

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelTrafficRead

/-! # Reading the incident bin subtotals from the actual label directory

The native edge test consults an opposite cell's stored label precisely when it precedes the
current cell. Incoming data uses its aggregated cell word. The following identities account
for every affected row, in either cable orientation, with the common `Z²` denominator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube Cube.MeanChoice Cube.LabelIndex Finset
open scoped BigOperators

variable {n z : ℕ}

private def side (after : Bool) (ab : ℕ × ℕ) := if after then ab.2 else ab.1

private def oneQuery (c : Fin n) (v u t : Fin (z+1)) (lab nodes : ℕ) : Query :=
  ⟨z+1,c.val,v.val,u.val,t.val,lab,nodes⟩

private theorem one_weight (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (c o : Fin n)
    (v u t : Fin (z+1)) (lab nodes dir w : ℕ) (m : ℕ → ℕ) (hc : c ∉ s) (ho : o ≠ c)
    (prior : o ∈ s ↔ o < c) (read : o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    side after ((oneQuery c v u t lab nodes).weights m ⟨dir,o.val,w⟩) =
      rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
        (.inl (u,t)) (orientedCable dir c o w) := by
  have h := edgeContrib_rows s x c o v u t dir w hc ho prior
  have old : edgeBefore (z+1) c.val o.val (m (lab+o.val)) (if dir = 0 then t.val else u.val) w =
      edgeBefore (z+1) c.val o.val (x o).val (if dir = 0 then t.val else u.val) w := by
    by_cases hp : o < c
    · rw [read hp]
    · simp only [edgeBefore,(show ¬o.val < c.val from hp),ite_false]
  cases after
  · simpa only [side,Bool.false_eq_true,ite_false,Query.weights,oneQuery,old] using h.1
  · simpa only [side,ite_true,Query.weights,oneQuery,old] using h.2

private theorem one_atCell (e : Cable) (hs : e.src < n) (hd : e.dst < n) (c : Fin n)
    (s : Finset (Fin n)) (x : Fin n → Fin (z+1)) (v u t : Fin (z+1)) (lab nodes : ℕ) (m : ℕ → ℕ)
    (prior : ∀ o, o ∈ s ↔ o < c) (read : ∀ o : Fin n, o < c → m (lab+o.val) = (x o).val)
    (after : Bool) :
    e.atCell c.val (fun i => side after ((oneQuery c v u t lab nodes).weights m i)) =
      if touches c (e.traffic hs hd) then
        rowNat (if after then insert c s else s) (if after then Function.update x c v else x)
          (.inl (u,t)) (e.traffic hs hd) else 0 := by
  let a : Fin n := ⟨e.src,hs⟩
  let b : Fin n := ⟨e.dst,hd⟩
  have hc : c ∉ s := (prior c).not.mpr (lt_irrefl c)
  by_cases hsame : e.src = e.dst
  · simp [Cable.atCell,Cable.traffic,liveWidth,hsame,rowNat]
  by_cases ha : a = c
  · subst c
    have hb : b ≠ a := fun h => hsame (congrArg Fin.val h).symm
    have h := one_weight s x a b v u t lab nodes 0 e.width m hc hb (prior b) (read b) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame] using h
  by_cases hb : b = c
  · subst c
    have h := one_weight s x b a v u t lab nodes 1 e.width m hc ha (prior a) (read a) after
    simpa [Cable.atCell,Cable.traffic,liveWidth,orientedCable,touches,a,b,hsame,Ne.symm hsame] using h
  · have ha' : c.val ≠ e.src := fun h => ha (Fin.ext h.symm)
    have hb' : c.val ≠ e.dst := fun h => hb (Fin.ext h.symm)
    simp [Cable.atCell,hsame,ha',hb',Cable.traffic,touches,Fin.ext_iff,Ne.symm ha',Ne.symm hb']

private theorem cable_side (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) (after : Bool) :
    ((incidents (cableAt l before) c.val l.cableCount).map
      (fun i => side after ((oneQuery c v u t lab nodes).weights m i))).sum =
      incidentSum (fromTables l before ep) c (if after then insert c s else s)
        (if after then Function.update x c v else x) (.inl (u,t)) := by
  rw [incidents_sum,incidentSum,sum_filter,Fintype.sum_sum_type]
  conv_rhs => rhs; equals 0 =>
    apply sum_eq_zero
    intro j _
    split_ifs <;> rfl
  rw [add_zero]
  apply sum_congr rfl
  intro i _
  exact one_atCell (cableAt l before i) (ep.cables i i.isLt).1
    (ep.cables i i.isLt).2 c s x v u t lab nodes m prior read after

/-- Old and new cable subtotals from the actual indexed incident list. -/
theorem cable_subtotals (l : Layout) (before : ℕ → ℕ) (ep : Endpoints l before) (m : ℕ → ℕ)
    (c : Fin l.cells) (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (v u t : Fin (z+1))
    (lab nodes : ℕ) (prior : ∀ o, o ∈ s ↔ o < c)
    (read : ∀ o : Fin l.cells, o < c → m (lab+o.val) = (x o).val) :
    (Query.mk (z+1) c.val v.val u.val t.val lab nodes).sums m (incidents (cableAt l before) c.val l.cableCount) =
      (incidentSum (fromTables l before ep) c s x (.inl (u,t)),
       incidentSum (fromTables l before ep) c (insert c s) (Function.update x c v) (.inl (u,t))) := by
  apply Prod.ext
  · exact cable_side l before ep m c s x v u t lab nodes prior read false
  · exact cable_side l before ep m c s x v u t lab nodes prior read true

/-- The summed delivery rows in one bin use exactly the per-cell data word written during indexing. -/
theorem data_subtotal (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (c : Fin l.cells)
    (s : Finset (Fin l.cells)) (x : Fin l.cells → Fin (z+1)) (u : Fin (z+1)) :
    incidentSum (fromTables l m ep) c s x (.inr u) =
      sumWidth (fun i => if (deliveryAt l m i).1 = c.val then (deliveryAt l m i).2 else 0) l.deliveryCount *
        (z+1)*factor s x c u := by
  rw [incidentSum,Finset.sum_filter,Fintype.sum_sum_type]
  conv_lhs => lhs; equals 0 =>
    apply sum_eq_zero
    intro i _
    split_ifs <;> rfl
  rw [zero_add,sumWidth_eq_fin,Finset.sum_mul,Finset.sum_mul]
  apply sum_congr rfl
  intro i _
  let a : Fin l.cells := ⟨(deliveryAt l m i).1,ep.deliveries i i.isLt⟩
  change (if a = c then (deliveryAt l m i).2*(z+1)*factor s x a u else 0) = _
  by_cases h : a = c
  · have e := congrArg Fin.val h
    change (deliveryAt l m i).1 = c.val at e
    rw [h,ite_eq_left rfl,ite_eq_left e]
  · have e : (deliveryAt l m i).1 ≠ c.val := fun eq => h (Fin.ext eq)
    rw [ite_eq_right h,ite_eq_right e]; simp

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanPhysicalTables

/-! # The sparse public cable and delivery tables return the physical packing labels

The chooser reads the source and destination cell words and the width from each cable
triple. Each delivery contributes its destination and width from the seven-word row.
Slot placement may leave holes or rows for cables absorbed into one cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open MeanChoice LabelIndex Crossing Finset

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable (N : Network D P bits) (cell : N.Site → Cell)
variable {A : Type*} [Fintype A] (recv : A → Cell) (dataWidth : A → ℕ)

/-- Descriptor rows before public numbering and padding. Every live wire and
delivered datum represents its actual number of unit bits. -/
abbrev networkRows :=
  trafficRows (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth

/-- A native label scan starts with the cache decoded from the original traffic tables. -/
def tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m) (z : ℕ) : Fin l.cells → Fin (z+1) :=
  scanNat (fromTables l m ep) (List.finRange l.cells) ∅ (fun _ => 0) (cache (fromTables l m ep) ∅ (fun _ => 0))

omit [Fintype Cell] [DecidableEq Cell] [Fintype A] in
/-- The row and column conditions on the actual input that suffice for transporting the
physical load calculation. Zero-width rows may name any valid dummy endpoints. -/
theorem placement_of_columns (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) (edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount) (dataOrd : A ↪ Fin l.deliveryCount)
    (hc : ∀ e, let t := cableAt l m (edgeOrd e)
      (t.src = (cells (crossSrc N cell e)).val ∧ t.dst = (cells (crossDst N cell e)).val ∧ t.width = crossWidth N cell e) ∨
      (liveWidth t = 0 ∧ crossWidth N cell e = 0))
    (ha : ∀ a, let t := deliveryAt l m (dataOrd a)
      (t.1 = (cells (recv a)).val ∧ t.2 = dataWidth a) ∨ (t.2 = 0 ∧ dataWidth a = 0))
    (ec : ∀ i ∉ Set.range edgeOrd, liveWidth (cableAt l m i) = 0)
    (dc : ∀ i ∉ Set.range dataOrd, (deliveryAt l m i).2 = 0) :
    RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd) := by
  constructor
  · rintro (e|a)
    · let t := cableAt l m (edgeOrd e)
      rcases hc e with ⟨hs,hd,hw⟩ | hz
      · left
        have hdiff : t.src ≠ t.dst := by
          intro h
          exact e.property (cells.injective (Fin.ext (hs.symm.trans (h.trans hd))))
        change Traffic.cable ⟨t.src,_⟩ ⟨t.dst,_⟩ (liveWidth t) =
          Traffic.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)
        rw [liveWidth,ite_eq_right hdiff,hw]
        exact congrArg₂ (fun a b => Traffic.cable a b (crossWidth N cell e)) (Fin.ext hs) (Fin.ext hd)
      · exact Or.inr hz
    · rcases ha a with ⟨hr,hw⟩ | hz
      · left
        change Traffic.delivery ⟨(deliveryAt l m (dataOrd a)).1,_⟩ (deliveryAt l m (dataOrd a)).2 =
          Traffic.delivery (cells (recv a)) (dataWidth a)
        exact congrArg₂ Traffic.delivery (Fin.ext hr) hw
      · exact Or.inr hz
  · rintro (i|j) h
    · exact ec i (fun ⟨e,he⟩ => h ⟨.inl e,congrArg Sum.inl he⟩)
    · exact dc j (fun ⟨a,ha⟩ => h ⟨.inr a,congrArg Sum.inr ha⟩)

/-- Visiting the actual cells in increasing public ordinal order yields their original
physical packing codes, including sparse arrays and absorbed edges. -/
theorem tableCodes_eq_meanPackedCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd)) (z : ℕ) :
    tableCodes l m ep z = meanPackedCodes N cell recv dataWidth ((List.finRange l.cells).map cells.symm) z ∘ cells.symm := by
  let cs := (List.finRange l.cells).map cells.symm
  have order : cs.map cells = List.finRange l.cells := by simp [cs,List.map_map,Function.comp_def]
  have h := p.scan cs ∅ (fun _ => (0 : Fin (z+1)))
  rw [order,map_empty] at h
  have hf := scanNat_eq_follow (crossSrc N cell) (crossDst N cell) recv (crossWidth N cell) dataWidth
    (fun e => e.property) cs ∅ (fun _ => (0 : Fin (z+1)))
  change tableCodes l m ep z = (scanNat (networkRows N cell recv dataWidth) cs ∅ (fun _ => 0)
    (cache (networkRows N cell recv dataWidth) ∅ (fun _ => 0))) ∘ cells.symm at h
  rw [hf] at h
  exact h

/-- Decoding an output symbol from the physical arrays produces the same product label
used for the directed packet bins. -/
theorem decoded_tableCodes (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) (c : Cell) :
    decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c)) =
      meanPackedLabel N cell recv dataWidth ((List.finRange l.cells).map cells.symm) n d hd c := by
  rw [tableCodes_eq_meanPackedCodes N cell recv dataWidth l m ep cells p]
  simp [meanPackedLabel]

/-- The two simultaneous load bounds for the labels decoded directly from the original public
arrays, with zero slots and ascending public cell order. -/
theorem tableCodes_balanced (l : Layout) (m : ℕ → ℕ) (ep : Endpoints l m)
    (cells : Cell ≃ Fin l.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin l.cableCount} {dataOrd : A ↪ Fin l.deliveryCount}
    (p : RowPlacement (networkRows N cell recv dataWidth) (fromTables l m ep) cells (edgeOrd.sumMap dataOrd))
    (n d : ℕ) (hd : 0 < d) {W : ℝ} {M : ℕ} (h : PackedLabelBudget N cell recv dataWidth W M (d^(n+1))) :
    let label := fun c => decodeProduct n d hd (tableCodes l m ep (d^(n+1)-1) (cells c))
    (∀ u v, Balancing.load (Balancing.cable (fun b : LiveBit N cell => crossSrc N cell b.1)
      (fun b : LiveBit N cell => crossDst N cell b.1) u v) label ≤ 4*W/(d^(n+1) : ℕ)^2) ∧
    ∀ u, Balancing.load (Balancing.datum (fun b : Balancing.Bits dataWidth => recv b.1) u) label ≤ 4*W/(d^(n+1) : ℕ) := by
  intro label
  let cs := (List.finRange l.cells).map cells.symm
  have eq : label = meanPackedLabel N cell recv dataWidth cs n d hd :=
    funext (decoded_tableCodes N cell recv dataWidth l m ep cells p n d hd)
  have hd' : cs.Nodup := List.Nodup.map cells.symm.injective (List.nodup_finRange l.cells)
  have hc' : cs.toFinset = univ := by
    ext c
    simp [cs,List.mem_map]
    exact cells.symm.surjective c
  rw [eq]
  exact meanPackedLoads N cell recv dataWidth cs hd' hc' n d hd h

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowSetupModel

/-! # Addressed inputs of the physical cube row iterators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Primary and secondary scalars needed by the row setup code. -/
structure Layout where
  /-- Symbol alphabet. -/
  d : ℕ
  /-- Number of physical blocks. -/
  blocks : ℕ
  /-- Scalar block width. -/
  bc : ℕ
  /-- Base of the table of alphabet powers. -/
  power : ℕ
  /-- Secondary header base. -/
  header : ℕ
  /-- Packet bank base. -/
  bank : ℕ

/-- Real frame and table words read by the native setup. -/
structure Layout.Loaded (l : Layout) (n : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Alphabet. -/
  d : frameField pub mem 59 = l.d
  /-- Direction count. -/
  axes : frameField pub mem 60 = n+1
  /-- Scalar width. -/
  bc : frameField pub mem 61 = l.bc
  /-- Power table pointer. -/
  power : frameField pub mem 62 = l.power
  /-- Header pointer. -/
  header : frameField pub mem 63 = l.header
  /-- Physical blocks. -/
  blocks : mem (l.header+7) = l.blocks
  /-- Actual bank pointer. -/
  bank : mem (l.header+8) = l.bank
  /-- Every table entry used by a valid axis, including the last. -/
  powers : ∀ j ≤ n, mem (l.power+j) = l.d^j

/-- Address and arithmetic bounds for the mixed-radix row loop setup. -/
structure Layout.Fits (l : Layout) (w n frame : ℕ) : Prop where
  /-- Last primary-frame address read. -/
  primary : frame+63 < 2^w
  /-- Last secondary field read. -/
  header : l.header+8 < 2^w
  /-- Last addressed power. -/
  powers : l.power+n < 2^w
  /-- Symbol square radix. -/
  square : l.d*l.d < 2^w
  /-- Whole singleton trial bound. -/
  endpoints : l.d^n*l.d^n < 2^w
  /-- Bits in the oriented scalar-block rectangle. -/
  single : l.blocks*l.bc < 2^w

/-- Calling registers kept across each row setup. -/
abbrev Held (j : Reg) : Prop := j ∈ ([0,1,3,4,7,14,15,22,23,36,37] : List Reg)

/-- Native setup common to the packet and singleton iterators. It also computes the
singleton trial count and the per-orientation number of scalar bits. -/
def single : Code := .block [readFrame 10 62 63 59,readFrame 5 62 63 60,.binary .sub 5 5 1,
  readFrame 51 62 63 63,.constant 54 7,.binary .add 54 51 54,.load 13 54,
  .constant 54 8,.binary .add 54 51 54,.load 17 54,readFrame 52 62 63 62,
  .binary .add 53 52 4,.load 12 53,.binary .add 53 52 5,.load 11 53,
  .binary .mul 19 11 11,readFrame 55 62 63 61,.binary .mul 21 13 55,
  .copy 18 0,.constant 2 2]

/-- Read-only register result before selecting an orientation or a packet stride. -/
structure Prepared (l : Layout) (n i : ℕ) (reg : Reg → ℕ) : Prop where
  /-- Orientation radix. -/
  two : reg 2 = 2
  /-- Number of other coordinates. -/
  dim : reg 5 = n
  /-- Symbol radix. -/
  radix : reg 10 = l.d
  /-- Number of other-coordinate labels. -/
  labels : reg 11 = l.d^n
  /-- Grouping coordinate place. -/
  place : reg 12 = l.d^i
  /-- Packet blocks. -/
  blocks : reg 13 = l.blocks
  /-- Packet-bank base. -/
  bank : reg 17 = l.bank
  /-- Initial trial cursor. -/
  cursor : reg 18 = 0
  /-- Ordered endpoint label trial count. -/
  trials : reg 19 = singlePairTrials n l.d
  /-- Bits at one singleton orientation. -/
  bits : reg 21 = l.blocks*l.bc

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end
