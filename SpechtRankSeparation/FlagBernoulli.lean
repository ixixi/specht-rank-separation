module

public import SpechtRankSeparation.FlagMoments

/-! Bernoulli identity and triangular change of basis for the orbit flag. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.Bernoulli
open Split
variable {N t : ℕ}

def lhs (x y z : Harmonic N t) : ℂ[X] :=
  ∑ S : Finset (Fin N), C (ell N t S x * ell N t S y * ell N t S z) * X^S.card

def kernel (N t i : ℕ) : ℂ[X] := (1+X)^(N-3*t) * (1-X)^(t-2*i)

def padded (b : ℕ) (x y z : Harmonic N t) : ℂ[X] :=
  ∑ q : Quad N, C (term x y z q) * (kernel (N+b) t (index q) * X^(t+index q))

def rhs (x y z : Harmonic N t) := padded 0 x y z

theorem poly_padded {b : ℕ} (hN : 3*t ≤ N+b) (x y z : Harmonic N t) :
    lhs x y z * (1+X)^b = padded b x y z := by
  have hn : (1 + X : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    simp at this
  apply mul_right_cancel₀ (pow_ne_zero (3*t) hn)
  apply Polynomial.funext
  intro u
  rw [mul_right_comm]
  simpa only [lhs,padded,kernel,eval_finsetSum,eval_mul,eval_add,eval_sub,eval_pow,
    eval_C,eval_X,eval_one,leftSide,factorAt] using moment_sum_padded hN x y z u

theorem poly_eq (hN : 3*t ≤ N) (x y z : Harmonic N t) :
    lhs x y z = rhs x y z := by
  simpa [rhs] using poly_padded (b := 0) hN x y z

theorem lhs_coeff (x y z : Harmonic N t) (k : ℕ) :
    (lhs x y z).coeff k = G N t k x y z := by
  simp only [lhs,finsetSum_coeff,coeff_C_mul,coeff_X_pow,G,sum_subsets,subset_univ,true_and]
  apply sum_congr rfl
  intro S _
  by_cases h : S.card = k
  · simp [h]
  · simp [h,Ne.symm h]

theorem padded_coeff (b : ℕ) (x y z : Harmonic N t) (j : ℕ) :
    (padded b x y z).coeff (t+j) =
      ∑ i ∈ range (j+1), (kernel (N+b) t i).coeff (j-i) * F N t i x y z := by
  simp only [padded,finsetSum_coeff,coeff_C_mul,coeff_mul_X_pow',F_as_sum,mul_sum]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro q _
  by_cases hi : index q ≤ j
  · rw [sum_eq_single_of_mem (index q) (mem_range.mpr (Nat.lt_succ_of_le hi))]
    · simp [hi,mul_comm,show t+j-(t+index q) = j-index q by omega]
    · intro i _ h
      simp [Ne.symm h]
  · rw [sum_eq_zero]
    · simp [hi]
    · intro i hk
      have h : index q ≠ i := by
        have := mem_range.mp hk
        omega
      simp [h]

theorem rhs_coeff (x y z : Harmonic N t) (j : ℕ) :
    (rhs x y z).coeff (t+j) =
      ∑ i ∈ range (j+1), (kernel N t i).coeff (j-i) * F N t i x y z :=
  padded_coeff 0 x y z j

theorem triangle (hN : 3*t ≤ N) : FlagTriangle N t := by
  intro j _
  refine ⟨fun i => (kernel N t i).coeff (j-i), ?_⟩
  funext x y z
  rw [← lhs_coeff,poly_eq hN,rhs_coeff,sum_range_succ]
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Nat.sub_self,
    coeff_zero_eq_eval_zero,kernel,eval_mul,eval_pow,eval_add,eval_sub,eval_one,eval_X,
    add_zero,sub_zero,one_pow,one_mul]
  rw [add_comm]

theorem relation (b : ℕ) (hN : 3*t ≤ N+b) (j : ℕ) :
    G N t (t+j) + ∑ i ∈ range j, ((1+X : ℂ[X])^b).coeff (j-i) • G N t (t+i) =
    F N t j + ∑ i ∈ range j, (kernel (N+b) t i).coeff (j-i) • F N t i := by
  funext x y z
  have h := congrArg (fun p : ℂ[X] => p.coeff (t+j)) (poly_padded hN x y z)
  rw [padded_coeff,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i d => (lhs x y z).coeff i * ((1+X : ℂ[X])^b).coeff d),
    Nat.succ_eq_add_one, add_assoc t, sum_range_add] at h
  have hh (i : ℕ) (hi : i ∈ range t) : (lhs x y z).coeff i = 0 := by
    rw [lhs_coeff]
    apply sum_eq_zero
    intro S hS
    have hc := (mem_powersetCard.mp hS).2
    have hm := mem_range.mp hi
    have he : S.powersetCard t = ∅ := powersetCard_eq_empty.mpr (hc.trans_lt hm)
    simp [ell,he]
  rw [sum_eq_zero (fun i hi => by rw [hh i hi,zero_mul]),zero_add,
    sum_range_succ,sum_range_succ] at h
  simp only [Nat.add_sub_add_left,lhs_coeff,Nat.sub_self,coeff_zero_eq_eval_zero,
    kernel,eval_mul,eval_pow,eval_add,eval_sub,eval_one,eval_X,add_zero,sub_zero,
    one_pow,one_mul,mul_one] at h
  simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,kernel]
  simpa only [add_comm,mul_comm] using h

theorem triangle_all (N t : ℕ) : FlagTriangle N t := by
  intro j hj
  induction j using Nat.strong_induction_on with
  | h j ih =>
    let S := Submodule.span ℂ (Set.range (fun i : Fin j => F N t i))
    have hf (i : ℕ) (hi : i < j) : F N t i ∈ S := Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩
    have hg (i : ℕ) (hi : i < j) : G N t (t+i) ∈ S := by
      obtain ⟨v,hv⟩ := ih i hi (by omega)
      rw [hv]
      apply S.add_mem (hf i hi)
      apply S.sum_mem
      exact fun k hk => S.smul_mem _ (hf k (lt_trans (mem_range.mp hk) hi))
    have hmem : G N t (t+j) - F N t j ∈ S := by
      have h := relation (N := N) (3*t) (by omega : 3*t ≤ N+3*t) j
      have hs (a b c d : CForm N t) (he : a+b=c+d) : a-c=d-b := by
        rw [sub_eq_sub_iff_add_eq_add,he,add_comm d]
      rw [hs _ _ _ _ h]
      exact S.sub_mem (S.sum_mem (fun k hk => S.smul_mem _ (hf k (mem_range.mp hk))))
        (S.sum_mem (fun k hk => S.smul_mem _ (hg k (mem_range.mp hk))))
    obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hmem
    let u : ℕ → ℂ := fun i => if h : i < j then v ⟨i,h⟩ else 0
    refine ⟨u,?_⟩
    rw [add_comm (F N t j), ← sub_eq_iff_eq_add, ← hv,← Fin.sum_univ_eq_sum_range]
    simp [u]

end SpechtRankSeparation.Bernoulli
