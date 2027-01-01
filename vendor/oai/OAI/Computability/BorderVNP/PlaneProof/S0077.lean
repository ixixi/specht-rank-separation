module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0071
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.RationalHitting.SignedArithmetic
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0024
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.Data.Nat.Size

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryVerifierCore

/-! # The combined AND/NOT verifier of a residue summand

The input field expressions share a query tape with the grid-validity and threshold
checks. The projection receives the original tape together with the computed field
result, so the column basis index may select a different linear functional per query.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifierCore

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open BorderVNP.ResidueEntryField

variable {I K : Type*} [Fintype I] {p n d w k b : ℕ} [Fact p.Prime]
  [Field K] [Algebra (ZMod p) K]

/-- Evaluate the given field SLP on its supplied operand circuits. The bijection of the
finite variable type with numbered registers preserves every gate. -/
noncomputable def evaluate (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) : BooleanNetwork n (d*w) :=
  let e := Fintype.equivFin I
  (wordBlocks fun i => inputs (e.symm i)).comp (compile B hp (C.subst (Sum.inl ∘ e) id))

/-- The field register represents the arithmetic result for each query whose operand registers
represent the assigned field inputs. -/
theorem evaluate_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (x : Fin n → Bool) (f : I → K)
    (hf : ∀ i, Represents B ((inputs i).eval x) (f i)) :
    Represents B ((evaluate B hp C inputs).eval x) (C.eval id f) := by
  let e := Fintype.equivFin I
  let A := wordBlocks fun i => inputs (e.symm i)
  let C' := C.subst (Sum.inl ∘ e) id
  have h (i) : Represents B (block (A.eval x) i) (f (e.symm i)) := by
    rw [show block (A.eval x) i = (inputs (e.symm i)).eval x from wordBlocks_eval ..]
    exact hf _
  have hc : C'.eval id (f ∘ e.symm) = C.eval id f := by
    simp [C', Circuit.eval_subst, Function.comp_def]
  rw [evaluate, eval_comp, ← hc]
  exact compile_value B hp C' _ (f ∘ e.symm) h

/-- Cost of evaluating the SLP and reading all supplied input networks. -/
theorem evaluate_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (evaluate B hp C inputs).net.count ≤ Fintype.card I*(d*w)*a + k*stepCost d w + d*w*w := by
  rw [evaluate, count_comp]
  have h := wordBlocks_count (fun i => inputs ((Fintype.equivFin I).symm i)) (fun i => ha _)
  have hc := compile_count B hp (C.subst (Sum.inl ∘ Fintype.equivFin I) id)
  exact (Nat.add_le_add h hc).trans (by omega)

/-- The full residue verifier network, including the indexed projection and binary guess test. -/
noncomputable def verifier (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) : BooleanNetwork n 1 :=
  valid.band (threshold y (((select id).pair (evaluate B hp C inputs)).comp project))

/-- Return the validity-filtered threshold bit in the processor's shared AND/NOT gate model. -/
noncomputable def build (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) :
    BooleanTranscript.Circuit (Fin n) (verifier B hp C inputs valid y project).net.count :=
  Transcript.circuit _ 0

/-- The combined verifier accepts exactly the valid queries with a successful final guess.
The arithmetic and projection hypotheses are needed only for an accepted validity test. -/
theorem build_eval (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w) (hb : b ≤ w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w)
    (x : Fin n → Bool) (f : I → K) (v : ZMod p)
    (hf : valid.eval x 0 = true → ∀ i, Represents B ((inputs i).eval x) (f i))
    (hπ : valid.eval x 0 = true → ∀ z, Represents B z (C.eval id f) →
      value (project.eval (Fin.append x z)) = v.val) :
    (build B hp C inputs valid y project).eval x = true ↔
      valid.eval x 0 = true ∧ value (y.eval x) < v.val := by
  rw [build, Transcript.circuit_eval, verifier, eval_band, Bool.and_eq_true]
  refine and_congr_right fun hv => threshold_eval hb _ _ _ v ?_
  simp only [eval_comp, eval_pair, eval_select, Function.comp_id]
  exact hπ hv _ (evaluate_value B hp C inputs x f (hf hv))

/-- Total bit gate budget. The arithmetic part grows linearly in the shared DAG size;
the projection contributes exactly its own network size. -/
theorem build_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K I k) (inputs : I → BooleanNetwork n (d*w)) (valid : BooleanNetwork n 1)
    (y : BooleanNetwork n b) (project : BooleanNetwork (n+d*w) w) (a : ℕ)
    (ha : ∀ i, (inputs i).net.count ≤ a) :
    (verifier B hp C inputs valid y project).net.count ≤ Fintype.card I*(d*w)*a +
      k*stepCost d w + d*w*w + valid.net.count + y.net.count + project.net.count + 49*w + 9 := by
  have h := evaluate_count B hp C inputs a ha
  have ht := threshold_count y (((select id).pair (evaluate B hp C inputs)).comp project)
  simp only [count_comp, count_pair, count_select, zero_add] at ht
  rw [verifier, count_band]
  omega

end ResidueEntryVerifierCore

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckBitArithmetic

/-!
# Bit cost of modular tile-address multiplication

The word-operation count of Lemma 5.1 is output-linear up to a polynomial in
the cover depth. Each modular quaternion multiplication can be carried out by
one fixed binary stack program in polynomially many bit steps. Its inputs
are the positive modulus and the eight residue coordinates in binary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open RationalHitting RationalHitting.StackLanguage Function

private def remainderRoutine : Program (Fin 10) :=
  .seq divide (.seq (clear 7) (clear 5))

private theorem eval_remainder (a m : ℕ) (hm : 0 < m) :
    ∃ t ≤ 400*(a.bits.length+m.bits.length+1)^2,
      Eval remainderRoutine (both (0 : Fin 10) 5 a.bits m.bits) (single 0 (a%m).bits) t := by
  let s := both (0 : Fin 10) 5 a.bits m.bits
  obtain ⟨t,ht,he⟩ := eval_divide s (by simp [s,divScratch,both,single])
    (by simp [s,both,single]) (by simp [s,both,single]) (by simpa [s] using hm)
  simp only [s,both_first (by decide : (0 : Fin 10) ≠ 5),both_second,wordValue_bits] at ht he
  let u := update (update s 0 (a%m).bits) 7 (a/m).bits
  let v := update u 7 []
  have hc := Eval.seq he (Eval.seq (eval_clear 7 u) (eval_clear 5 v))
  have hend : update v 5 [] = single 0 (a%m).bits := by
    funext k
    by_cases h0 : k = 0 <;> by_cases h5 : k = 5 <;> by_cases h7 : k = 7 <;>
      simp_all [v,u,s,both,single]
  rw [hend] at hc
  refine ⟨_,?_,hc⟩
  simp [v,u,s]
  have hq := nat_bits_mono (Nat.div_le_self a m)
  have hprod : (a.bits.length+1)*(m.bits.length+1) ≤
      (a.bits.length+m.bits.length+1)^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul (by omega) (by omega)
  nlinarith only [ht,hprod,hq,Nat.zero_le a.bits.length,Nat.zero_le m.bits.length,
    Nat.zero_le (a.bits.length^2),Nat.zero_le (m.bits.length^2)]

/-- Binary long division on the existing stack machine computes the canonical
remainder with a quadratic bit-step bound. -/
theorem modularRemainder_poly : Poly (fun p : ℕ × {n : ℕ // 0 < n} => p.1 % p.2.val) := by
  refine ⟨Procedure.fromBinary remainderRoutine 0 5 0 (by decide)
    (400*TimeBound.variable^2) ?_ ?_⟩
  · intro a b
    change ∃ t ≤ 400*(a.bits.length+b.val.bits.length+1)^2,
      Eval remainderRoutine (both 0 5 a.bits b.val.bits) (single 0 (a%b.val).bits) t
    exact eval_remainder a b.val b.2
  · intro a b
    have h := nat_bits_mono (Nat.mod_le a b.val)
    change (a%b.val).bits.length ≤ 400*(a.bits.length+b.val.bits.length+1)^2
    have hh : a.bits.length+b.val.bits.length+1 ≤ (a.bits.length+b.val.bits.length+1)^2 :=
      Nat.le_self_pow (by decide) _
    omega

attribute [local fun_prop] modularRemainder_poly

/-- Four natural coordinates in the binary residue representation. -/
abbrev BinaryCoords := ℕ × ℕ × ℕ × ℕ

/-- Inputs to one uniform modular quaternion product. -/
abbrev ProductInput := {n : ℕ // 0 < n} × BinaryCoords × BinaryCoords

private def negDigit (m b : ℕ) := ((m : ℤ) - (b : ℤ)).natAbs

@[local fun_prop] private theorem negDigit_poly : Poly (fun t : ℕ × ℕ => negDigit t.1 t.2) :=
  Poly.natDifferenceAbs

/-- Multiply modular quaternion coordinates by natural additions and
multiplications, using the additive inverse of a reduced second-operand
coordinate for each negative term. -/
def binaryProduct (p : ProductInput) : BinaryCoords :=
  let m := p.1
  let x := p.2.1
  let y := p.2.2
  let nz := negDigit m.val
  ((x.1*y.1 + 2*x.2.1*y.2.1 + 3*x.2.2.1*y.2.2.1 + 6*x.2.2.2*nz y.2.2.2) % m.val,
   (x.1*y.2.1 + x.2.1*y.1 + 3*x.2.2.1*nz y.2.2.2 + 3*x.2.2.2*y.2.2.1) % m.val,
   (x.1*y.2.2.1 + 2*x.2.1*y.2.2.2 + x.2.2.1*y.1 + 2*x.2.2.2*nz y.2.1) % m.val,
   (x.1*y.2.2.2 + x.2.1*y.2.2.1 + x.2.2.1*nz y.2.1 + x.2.2.2*y.1) % m.val)

/-- A single bit-stack program computes the modular product, with a
polynomial bound uniform in the modulus and its binary operands. -/
theorem binaryProduct_poly : Poly binaryProduct := by
  have rem {f : ProductInput → ℕ} (hf : Poly f) :
      Poly (fun p => f p % p.1.val) := modularRemainder_poly.comp (hf.pair Poly.fst)
  unfold binaryProduct
  exact Poly.pair (rem (by fun_prop))
    (Poly.pair (rem (by fun_prop)) (Poly.pair (rem (by fun_prop))
      (rem (by fun_prop))))

/-- Extract the four natural representatives of a modular address. -/
def binaryCoords (l : ℕ) (x : Address l) : BinaryCoords :=
  (x.re.val,x.imI.val,x.imJ.val,x.imK.val)

/-- The stack program's output is exactly the canonical four-residue encoding
of the quaternion product used by the enumerator. -/
theorem binaryProduct_correct (l : ℕ) (x y : Address l) :
    binaryProduct (⟨7^l, by positivity⟩,binaryCoords l x,binaryCoords l y) =
      binaryCoords l (x*y) := by
  let n := 7^l
  have hn : 0 < n := by dsimp [n]; positivity
  let : NeZero n := ⟨hn.ne'⟩
  have minus (v : ZMod (7^l)) : (negDigit (7^l) v.val : ZMod (7^l)) = -v := by
    have hv := ZMod.val_lt v
    have hi : 0 ≤ (n : ℤ) - (v.val : ℤ) := by omega
    have hcast : (((n : ℤ) - (v.val : ℤ)).natAbs : ℤ) = (n : ℤ) - (v.val : ℤ) := by
      rw [Int.natCast_natAbs,abs_of_nonneg hi]
    have hh := congrArg (fun z : ℤ => (z : ZMod n)) hcast
    change (((n : ℤ) - (v.val : ℤ)).natAbs : ZMod n) = -v
    simpa only [Int.cast_natCast,Int.cast_sub,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val] using hh
  have hc (a : ℕ) (z : ZMod n) (h : (a : ZMod n) = z) : a % n = z.val := by
    simpa only [ZMod.val_natCast] using congrArg ZMod.val h
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨u,v,w,z⟩
  apply Prod.ext
  · apply hc
    simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
      ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
    ring
  · apply Prod.ext
    · apply hc
      simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
        ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
      ring
    · apply Prod.ext
      all_goals
        apply hc
        simp only [binaryCoords, Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,
          ZMod.natCast_zmod_val,minus,QuaternionAlgebra.mk_mul_mk]
        ring

/-- The canonical binary product input has length linear in the cover depth. -/
theorem binaryProduct_input_length (l : ℕ) (x y : Address l) :
    (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y) : ProductInput)).length
      + 1 ≤ 80*(l+1) := by
  have bits (z : ZMod (7^l)) : z.val.bits.length ≤ 3*l := by
    rw [Nat.size_eq_bits_len,Nat.size_le]
    exact residue_lt_bit_bound l z
  have bm : (7^l).bits.length ≤ 3*l+1 := by
    rw [Nat.size_eq_bits_len,Nat.size_le,pow_succ]
    have hh := Nat.pow_le_pow_left (show 7 ≤ 2^3 by decide) l
    rw [← pow_mul] at hh
    have hp : 0 < 2^(3*l) := by positivity
    omega
  simp only [binaryCoords,prod_code_length,nat_code_length]
  change 2 * (7^l).bits.length + 1 + _ + 1 ≤ _
  have b1 := bits x.re
  have b2 := bits x.imI
  have b3 := bits x.imJ
  have b4 := bits x.imK
  have b5 := bits y.re
  have b6 := bits y.imI
  have b7 := bits y.imJ
  have b8 := bits y.imK
  omega

/-- One fixed finite stack program realizes every modular multiplication in
the listing algorithm, with a polynomial bit-step bound in the cover depth.
The output is the exact coordinate encoding of the product. -/
theorem binaryProduct_bit_steps :
    ∃ p : Procedure code code binaryProduct,
      ∀ (l : ℕ) (x y : Address l), ∃ t ≤ p.bound.eval (80*(l+1)),
        Eval p.program
          (single p.input (code ((⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
            : ProductInput)))
          (single p.output (code (binaryCoords l (x*y)))) t := by
  obtain ⟨p⟩ := binaryProduct_poly
  refine ⟨p,?_⟩
  intro l x y
  obtain ⟨t,ht,he⟩ := p.correct (⟨7^l, by positivity⟩, binaryCoords l x, binaryCoords l y)
  rw [binaryProduct_correct] at he
  exact ⟨t, ht.trans (p.bound.monotone (binaryProduct_input_length l x y)), he⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.StackFrameCodec

/-!
# Fixed-width numerical words and binary stack slots

The sort and arithmetic frames read most significant bits first. The stack
encoding of a natural number instead lists its bits least significant first
and ends at the last one bit. Its encoding of zero is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def present {w : ℕ} (j : Fin w) : Expr (Fin w) :=
  Expr.disjoin (List.ofFn fun k : Fin w =>
    if j ≤ k then .input k.rev else .const false)

private theorem present_eval {w : ℕ} (j : Fin w) (x : Fin w → Bool) :
    (present j).eval x = decide (j.val < (value x).bits.length) := by
  apply Bool.eq_iff_iff.mpr
  simp only [present, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    decide_eq_true_eq, Nat.size_eq_bits_len, Nat.lt_size]
  constructor
  · rintro ⟨k,hk⟩
    by_cases hj : j ≤ k
    · have hx : (value x).testBit k.val = true := by
        simpa [hj, Expr.eval, ParseBatchVerifier.value_testBit] using hk
      have hle : 2^k.val ≤ value x := by
        by_contra! h
        simp [Nat.testBit_eq_false_of_lt h] at hx
      exact (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hj).trans hle
    · simp [hj, Expr.eval] at hk
  · intro hj
    have hn : value x ≠ 0 := Nat.ne_of_gt ((Nat.two_pow_pos _).trans_le hj)
    let k : Fin w := ⟨(value x).log2, (Nat.log2_lt hn).mpr (value_lt _)⟩
    have hk : j ≤ k := (Nat.le_log2 hn).mpr hj
    refine ⟨k,?_⟩
    simpa [hk, Expr.eval, ← ParseBatchVerifier.value_testBit, k] using Nat.testBit_log2 hn

private theorem present_size {w : ℕ} (j : Fin w) : (present j).size ≤ 2*w+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [Nat.mul_comm]
  · intro e he
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
    split <;> rfl

private def natSlot {w : ℕ} : Slots w → Expr (Fin w)
  | (j, none) => .not (present j)
  | (j, some false) => .and (present j) (.not (.input j.rev))
  | (j, some true) => .and (present j) (.input j.rev)

private theorem natSlot_eval {w : ℕ} (x : Fin w → Bool) (i : Slots w) :
    (natSlot i).eval x = padded w (value x).bits i := by
  obtain ⟨j,b⟩ := i
  by_cases hj : j.val < (value x).bits.length
  · have hb : (value x).bits[j.val] = x j.rev :=
      (List.getI_eq_getElem _ hj).symm.trans <|
        (Nat.testBit_eq_inth _ _).symm.trans (ParseBatchVerifier.value_testBit x j)
    cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded, hb]
  · cases b with
    | none => simp [natSlot, Expr.eval, present_eval, hj, padded]
    | some b => cases b <;> simp [natSlot, Expr.eval, present_eval, hj, padded]

/-- Serialize a fixed-width numerical word into its padded canonical binary
stack representation, including the absent slots above its highest one bit. -/
noncomputable def natEncodeFrame (w : ℕ) : Frame (Fin w) (Slots w) :=
  (Frame.initial id).step natSlot

/-- Every stack slot carries the exact symbol or absence flag of `Nat.bits`. -/
theorem natEncodeFrame_correct {w : ℕ} (x : Fin w → Bool) :
    (natEncodeFrame w).eval x = padded w (value x).bits := by
  funext i
  rw [natEncodeFrame, Frame.step_eval]
  have hi : (Frame.initial id).eval x = x := funext fun _ => by simp
  rw [hi]
  exact natSlot_eval x i

/-- The serializer uses quadratically many Boolean gates in the word width. -/
theorem natEncodeFrame_size (w : ℕ) :
    (natEncodeFrame w).size ≤ 12*w*(w+1) := by
  have hs (i : Slots w) : (natSlot i).size ≤ 2*w+4 := by
    obtain ⟨j,b⟩ := i
    have hp := present_size j
    cases b with
    | none => simp only [natSlot, Expr.size]; omega
    | some b => cases b <;> simp only [natSlot, Expr.size] <;> omega
  apply (Frame.step_size_le (Frame.initial id) _ _ hs).trans
  simp [Slots]
  nlinarith

/-- Reverse the slot order and read its true-bit wire. This supplies the
leading zeroes of the fixed-width numerical word for free. -/
noncomputable def natDecodeFrame (w : ℕ) : Frame (Slots w) (Fin w) :=
  Frame.initial fun j => (j.rev,some true)

/-- Deserialization recovers the canonical fixed-width representative. -/
theorem natDecodeFrame_correct {w : ℕ} (a : Fin (2^w)) :
    (natDecodeFrame w).eval (padded w a.val.bits) = (numberWords w).symm a := by
  funext j
  have h := ParseBatchVerifier.value_testBit ((numberWords w).symm a) j.rev
  rw [Fin.rev_rev, value_encode, Nat.testBit_eq_inth, List.getI_eq_getElem?_getD] at h
  rw [← h, natDecodeFrame, Frame.initial_eval]
  change decide (a.val.bits[j.rev.val]? = some true) = (a.val.bits[j.rev.val]?).getD false
  cases a.val.bits[j.rev.val]? with
  | none => rfl
  | some b => cases b <;> rfl

/-- The deserializer selects existing wires and introduces zero gates. -/
theorem natDecodeFrame_size (w : ℕ) : (natDecodeFrame w).size = 0 := rfl

end StackFrame

end BorderVNP
end Computability
end OAI

end
