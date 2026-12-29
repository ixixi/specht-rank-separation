module

public import SpechtRankSeparation.OperatorRows

/-! Worst-case length for the two-letter alphabet, even if shorter
words of different lengths may be combined. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankSeparation.Operator

def target (m : ℕ) : Dual ℂ (Input m) := LinearMap.proj 0

lemma target_eq (m : ℕ) (x : Input m) : (input m x).eval (2 * Complex.I) = target m x := by
  have he : A.eval (2*Complex.I) = 0 := by simp [A,mul_pow,Complex.I_sq];ring
  simp only [input,LinearMap.coe_mk,AddHom.coe_mk,eval_finsetSum,eval_smul,eval_pow,he]
  rw [sum_eq_single_of_mem 0 (mem_univ _)]
  · simp [target]
  intro i _ hi
  simp [zero_pow (show i.val ≠ 0 from fun h => hi (Fin.ext h))]

theorem exact_length {Λ : Dual ℂ P} (h : Λ 1 ≠ 0) (m : ℕ) :
    target m ∈ Submodule.span ℂ (observed Λ m) := by
  rw [classification]
  exact Submodule.subset_span ⟨0,0,le_rfl,Nat.zero_le _,by simpa using h,rfl⟩

lemma order_step (p : P) (n : ℕ) (h : ∀ i, i < n+1 → p.coeff i = 0) (b : Bool) :
    ∀ i, i < n → (letter b p).coeff i = 0 := by
  intro i hi
  cases b with
  | false =>
    cases i <;> simp [letter,h _ (show 0 < n+1 by omega)]
    exact h _ (by omega)
  | true =>
    change (A * derivative p).coeff i = 0
    rw [A,add_mul,coeff_add,coeff_C_mul,coeff_derivative,h (i+1) (by omega),zero_mul,mul_zero,add_zero]
    rw [sq,mul_assoc]
    cases i with
    | zero => rw [coeff_X_mul_zero]
    | succ i =>
      rw [coeff_X_mul]
      cases i with
      | zero => rw [coeff_X_mul_zero]
      | succ i => rw [coeff_X_mul,coeff_derivative,h _ (by omega),zero_mul]

lemma order_word (w : List Bool) (p : P) (n : ℕ) (h : ∀ i, i < n → p.coeff i = 0)
    (hw : w.length < n) : (word w p).coeff 0 = 0 := by
  induction w generalizing p n with
  | nil => exact h _ hw
  | cons b w ih =>
    cases n with
    | zero => omega
    | succ n => exact ih _ _ (order_step p n h b) (by simpa using hw)

def atZero : Dual ℂ P where
  toFun p := p.coeff 0
  map_add' p q := by simp
  map_smul' c p := by simp

lemma example_input (m : ℕ) : ∃ x : Input m, input m x = X^(2*m) := by
  let f : P := (X - C 4)^m
  have hf : f.natDegree = m := by simp [f,natDegree_pow]
  let x : Input m := fun i => f.coeff i.val
  have he : enc x = f := by
    have hs := f.as_sum_range_C_mul_X_pow
    rw [hf,← Fin.sum_univ_eq_sum_range] at hs
    simpa only [enc,x,smul_eq_C_mul] using hs.symm
  refine ⟨x,?_⟩
  rw [← write_enc, he]
  simp [write,f,pow_comp,sub_comp,A,pow_mul]

def shorter (m : ℕ) : Set (Dual ℂ (Input m)) :=
  {l | ∃ w : List Bool, w.length < 2*m ∧ l = atZero.comp ((word w).comp (input m))}

theorem optimal (m : ℕ) : atZero 1 ≠ 0 ∧ target m ∉ Submodule.span ℂ (shorter m) := by
  refine ⟨by simp [atZero],?_⟩
  obtain ⟨x,hx⟩ := example_input m
  have hx' : x ∈ (Submodule.span ℂ (shorter m)).dualCoannihilator := by
    rw [annihilator]
    rintro l ⟨w,hw,rfl⟩
    change (word w (input m x)).coeff 0 = 0
    rw [hx]
    exact order_word w _ (2*m) (fun i hi => by simp [coeff_X_pow,hi.ne]) hw
  intro h
  have hh := (Submodule.mem_dualCoannihilator x).mp hx' _ h
  rw [← target_eq,hx,eval_pow,eval_X] at hh
  exact (pow_ne_zero _ (mul_ne_zero (by norm_num) Complex.I_ne_zero)) hh

end SpechtRankSeparation.Operator
