module
public import SpechtRankSeparation.BoundaryMoment

/-! Inserting one old point in the first leg.
The two recentering terms are killed by harmonicity in the other legs. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.BoundaryWork
open Cube
variable {n t : ℕ}

def centered (q : ℂ) (a b c : Sets n) : ℂ[X] :=
  wt (C q - 2*X) (1 + C q*X-X^2) a b c

lemma atom_zero (q : ℂ) (a b c : Sets n) (i : Fin n) :
    (atom (C q - 2*X) (1+C q*X-X^2) a b c i).eval 0 = atom q 1 a b c i := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;>
    simp [atom,ha,hb,hc]

lemma atom_diff (q : ℂ) (a b c : Sets n) (i : Fin n) :
    (derivative (atom (C q - 2*X) (1+C q*X-X^2) a b c i)).eval 0 =
      (if i ∉ a then atom q 1 (insert i a) b c i else 0) -
      (if i ∈ b then atom q 1 a (b.erase i) c i else 0) -
      (if i ∈ c then atom q 1 a b (c.erase i) i else 0) := by
  by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;>
    simp [atom,ha,hb,hc,derivative_mul,derivative_pow]; ring

lemma wt_erase (q : ℂ) (a b c : Sets n) (i : Fin n) :
    wt q 1 a b c = (∏ j ∈ univ.erase i, atom q 1 a b c j) * atom q 1 a b c i :=
  (prod_erase_mul _ _ (mem_univ _)).symm

lemma center_diff (q : ℂ) (a b c : Sets n) :
    (derivative (centered q a b c)).eval 0 =
      down (fun u => wt q 1 u b c) a -
      up (fun u => wt q 1 a u c) b -
      up (fun u => wt q 1 a b u) c := by
  have fe (s : Sets n) (f : Fin n → ℂ) :
      ∑ i ∈ s, f i = ∑ i, if i ∈ s then f i else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simp only [centered,wt,derivative_prod_finset,eval_finsetSum,eval_mul,eval_prod,atom_zero,
    atom_diff]
  change _ = (∑ i ∈ aᶜ, wt q 1 (insert i a) b c) - (∑ i ∈ b, wt q 1 a (b.erase i) c) -
    (∑ i ∈ c, wt q 1 a b (c.erase i))
  rw [fe aᶜ,fe b,fe c,← sum_sub_distrib,← sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [wt_erase q (insert i a) b c i,wt_erase q a (b.erase i) c i,wt_erase q a b (c.erase i) i]
  have h₁ : (∏ j ∈ univ.erase i, atom q 1 (insert i a) b c j) =
      ∏ j ∈ univ.erase i, atom q 1 a b c j := by
    apply prod_congr rfl
    intro j hj
    simp [atom,(mem_erase.mp hj).1]
  have h₂ : (∏ j ∈ univ.erase i, atom q 1 a (b.erase i) c j) =
      ∏ j ∈ univ.erase i, atom q 1 a b c j := by
    apply prod_congr rfl
    intro j hj
    simp [atom,(mem_erase.mp hj).1]
  have h₃ : (∏ j ∈ univ.erase i, atom q 1 a b (c.erase i) j) =
      ∏ j ∈ univ.erase i, atom q 1 a b c j := by
    apply prod_congr rfl
    intro j hj
    simp [atom,(mem_erase.mp hj).1]
  simp only [h₁,h₂,h₃,mem_compl,mul_sub,mul_ite,mul_zero]

lemma adjoint (x f : V (Fin n)) :
    ∑ a, down f a * x a = ∑ a, f a * up x a := by
  have h := DFunLike.congr_fun (dual_lower x) f
  change ∑ a, x a * down f a = ∑ a, up x a * f a at h
  simpa only [mul_comm] using h

lemma erase_zero (x : Harmonic n t) (f : V (Fin n)) : ∑ a, up f a * x.val a = 0 := by
  have h := adjoint f x.val
  rw [x.property.2] at h
  simpa [mul_comm] using h.symm

lemma insert_sum (q : ℂ) (x y z : Harmonic n t) :
    (∑ a, ∑ b, ∑ c, (derivative (centered q a b c)).eval 0 * (x.val a * y.val b * z.val c)) =
      contract q 1 (up x.val) y.val z.val := by
  simp only [center_diff,sub_mul,sum_sub_distrib]
  have hz (a b : Sets n) : (∑ c, up (fun u => wt q 1 a b u) c *
      (x.val a * y.val b * z.val c)) = 0 := by
    simp only [mul_left_comm _ (x.val a * y.val b),← mul_sum,erase_zero,mul_zero]
  have hy (a : Sets n) : (∑ b, ∑ c, up (fun u => wt q 1 a u c) b *
      (x.val a * y.val b * z.val c)) = 0 := by
    rw [sum_comm]
    apply sum_eq_zero
    intro c _
    simp_rw [show ∀ b, up (fun u => wt q 1 a u c) b * (x.val a * y.val b * z.val c) =
      x.val a * (up (fun u => wt q 1 a u c) b * y.val b) * z.val c from fun _ => by ring]
    rw [← sum_mul,← mul_sum,erase_zero,mul_zero,zero_mul]
  simp only [hz,hy,sum_const_zero,sub_zero,contract]
  rw [sum_comm, sum_comm (s:=univ) (f:=fun a b =>
    ∑ c, wt q 1 a b c * (up x.val a * y.val b * z.val c))]
  apply sum_congr rfl
  intro b _
  rw [sum_comm, sum_comm (f:=fun a c => wt q 1 a b c * (up x.val a * y.val b * z.val c))]
  apply sum_congr rfl
  intro c _
  simp only [← mul_assoc,← sum_mul,adjoint]


lemma centered_sum (q : ℂ) (x y z : Harmonic n t) :
    (∑ a, ∑ b, ∑ c, centered q a b c * C (x.val a * y.val b * z.val c)) =
    ∑ j ∈ range (t/2+1),
      (C q - 2*X)^(t-2*j) * (1+C q*X-X^2)^j * C (F n t j x y z) := by
  apply Polynomial.funext
  intro v
  have eq (a b c : Sets n) (i : Fin n) :
      (atom (C q - 2*X) (1+C q*X-X^2) a b c i).eval v =
        atom (q-2*v) (1+q*v-v^2) a b c i := by
    by_cases ha : i ∈ a <;> by_cases hb : i ∈ b <;> by_cases hc : i ∈ c <;>
      simp [atom,ha,hb,hc,eval_ofNat]
  simpa only [centered,contract,wt,eval_finsetSum,eval_mul,eval_prod,eq,eval_C,eval_add,
    eval_sub,eval_pow,eval_one,eval_X,eval_ofNat] using
    contract_eq (q-2*v) (1+q*v-v^2) x y z

lemma centered_term (q u : ℂ) (h j : ℕ) :
    (derivative ((C q-2*X)^h * (1+C q*X-X^2)^j * C u)).eval 0 =
      ((j:ℂ)*q^(h+1) - 2*h*q^(h-1))*u := by
  simp only [derivative_mul,derivative_pow,derivative_sub,derivative_add,derivative_C,
    derivative_X,derivative_one, derivative_ofNat,eval_zero,eval_one,eval_add,eval_sub,
    eval_mul,eval_C,eval_X,eval_ofNat,eval_pow]
  simp
  ring_nf; exact Or.inl True.intro

/-- K_t: the contraction with Ux is the linear coefficient of the centered array. -/
theorem K_coeff (q : ℂ) (x y z : Harmonic n t) :
    contract q 1 (up x.val) y.val z.val =
      (∑ j ∈ range (t/2+1),
        (C q - 2*X)^(t-2*j) * (1+C q*X-X^2)^j * C (F n t j x y z)).coeff 1 := by
  rw [← centered_sum, ← insert_sum]
  have he (p : ℂ[X]) : p.coeff 1 = (derivative p).eval 0 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  simp only [he,derivative_sum,derivative_mul,derivative_C,mul_zero,add_zero,
    eval_finsetSum,eval_mul,eval_C]

theorem K_eq (q : ℂ) (x y z : Harmonic n t) :
    2 * contract q 1 (up x.val) y.val z.val =
      (t:ℂ)*q*(Outside.series x y z).eval q -
        (q^2+4)*(derivative (Outside.series x y z)).eval q := by
  rw [K_coeff]
  have he (p : ℂ[X]) : p.coeff 1 = (derivative p).eval 0 := by
    simp [← coeff_zero_eq_eval_zero, coeff_derivative]
  rw [he,derivative_sum,eval_finsetSum]
  unfold Outside.series
  simp only [centered_term,derivative_sum,derivative_C_mul_X_pow,eval_finsetSum,eval_mul,
    eval_pow,eval_X,eval_C, mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro j hj
  have hj' := mem_range.mp hj
  have ht : (t:ℂ) = ↑(t-2*j) + 2*(j:ℂ) := by exact_mod_cast (show t=t-2*j+2*j by omega)
  rw [ht]
  generalize t-2*j = h
  cases h with
  | zero => simp; ring
  | succ h => simp [pow_succ]; ring

end SpechtRankSeparation.BoundaryWork
