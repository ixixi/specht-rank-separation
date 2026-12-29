module
public import SpechtRankSeparation.BoundaryUnion
public import SpechtRankSeparation.OutsideRelations

/-! Evaluation at minus one isolates the balanced partition.
The power of the imaginary unit accounts for the pair signs. -/
@[expose] public section
noncomputable section
open Polynomial Finset
namespace SpechtRankSeparation.BoundaryWork
open Bernoulli Split
variable {t : ℕ}

theorem W_signed (x y z : Harmonic (3*t) t) :
    W t x y z = (-1)^(3*t) * (lhs x y z).eval (-1) := by
  have h : lhs x y z = unionPoly x y z := by
    change gen x y z = _
    rw [union_eq (by omega),show 3*t-(t+t+t) = 0 by omega,pow_zero,one_mul]
  rw [h,union_eval,show t+t+t=3*t by omega,← mul_assoc,← pow_add,
    show 3*t+3*t=2*(3*t) by omega,pow_mul,neg_one_sq,one_pow,one_mul]
  rfl

theorem W_coefficient {j : ℕ} (h : 2*j ≤ t) :
    (-1:ℂ)^(3*t+t+j) * 2^(t-2*j) = (-1:ℂ)^j * 2^(t-2*j) ∧
    (-1:ℂ)^j * 2^(t-2*j) = Complex.I^(3*t) * (2*Complex.I)^(t-2*j) := by
  have h₁ : (-1:ℂ)^(3*t+t+j) = (-1:ℂ)^j := by
    rw [show 3*t+t+j=2*(2*t)+j by omega,pow_add,pow_mul,neg_one_sq,one_pow,one_mul]
  refine ⟨by rw [h₁],?_⟩
  have hi : (-1:ℂ)^j = Complex.I^(3*t) * Complex.I^(t-2*j) := by
    rw [← pow_add,← h₁,← Complex.I_sq,← pow_mul,
      show 2*(3*t+t+j)=4*(t+j)+(3*t+(t-2*j)) by omega,
      pow_add,pow_mul,Complex.I_pow_four,one_pow,one_mul]
  rw [hi,mul_pow]
  ring

theorem W_series (x y z : Harmonic (3*t) t) :
    W t x y z = Complex.I^(3*t) * (Outside.series x y z).eval (2*Complex.I) := by
  classical
  rw [W_signed,poly_eq (by omega)]
  simp only [rhs,padded,kernel,Nat.add_zero,Nat.sub_self,pow_zero,one_mul,Outside.series,eval_finsetSum,
    eval_mul,eval_C,eval_X,eval_pow,eval_sub,eval_one,F_as_sum,sum_mul,ite_mul,zero_mul]
  rw [sum_comm (s := range _)]
  simp only [mul_sum]
  apply sum_congr rfl
  rintro ⟨Z,A,B,D⟩ _
  by_cases h : term x y z (Z,A,B,D) = 0
  · simp [h]
  have ht := h
  unfold term at ht
  split at ht
  · rename_i hg
    have hm := value_degree x y z Z A B D hg ht
    simp only [index]
    rw [sum_eq_single_of_mem A.card (mem_range.mpr (by omega))]
    · simp only [↓reduceIte]
      rw [show (1:ℂ)- -1=2 by norm_num]
      obtain ⟨h₁,h₂⟩ := W_coefficient (t:=t) (j:=A.card) (by omega)
      rw [Nat.add_assoc (3*t),pow_add _ (3*t)] at h₁
      linear_combination term x y z (Z,A,B,D) * (h₁.trans h₂)
    · intro i _ hn
      simp [hn.symm]
  · contradiction

end SpechtRankSeparation.BoundaryWork
