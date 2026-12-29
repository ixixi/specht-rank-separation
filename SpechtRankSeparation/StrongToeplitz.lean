module
public import SpechtRankSeparation.BlockLaw
public import Mathlib.Algebra.Polynomial.Taylor
/-! Log-concavity of the uncorrected count. All matrices are restricted to
finite intervals before using the two-row form of Cauchy–Binet. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.Strong

def toe (f : ℝ[X]) (i j : ℕ) : ℝ := if i ≤ j then f.coeff (j-i) else 0

def TP (f : ℝ[X]) :=
  ∀ i i' j j' : ℕ, i ≤ i' → j ≤ j' → toe f i j' * toe f i' j ≤ toe f i j * toe f i' j'

theorem toe_mul (f g : ℝ[X]) (i j m : ℕ) (h : j ≤ m) :
    toe (f*g) i j = ∑ k ∈ range (m+1), toe f i k * toe g k j := by
  by_cases hij : i ≤ j
  · rw [toe,ite_eq_left hij,coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k l => f.coeff k * g.coeff l)]
    rw [← sum_subset (show Icc i j ⊆ range (m+1) from fun k hk =>
        mem_range.mpr (by have := mem_Icc.mp hk; omega))
      (f := fun k => toe f i k * toe g k j) (by
        intro k _ hk
        simp only [mem_Icc, not_and] at hk
        unfold toe
        split_ifs <;> first | omega | simp)]
    refine sum_bij' (fun k _ => i+k) (fun k _ => k-i) ?_ ?_ ?_ ?_ ?_
    all_goals
      intro k hk
      simp only [mem_range,mem_Icc] at hk ⊢
    all_goals try omega
    rw [toe,toe,ite_eq_left (by omega),ite_eq_left (by omega)]
    rw [show i+k-i = k by omega,show j-i-k = j-(i+k) by omega]
  · rw [toe,ite_eq_right hij]
    symm
    apply sum_eq_zero
    intro k _
    unfold toe
    split_ifs <;> first | omega | simp

theorem TP.mul {f g : ℝ[X]} (hf : TP f) (hg : TP g) : TP (f*g) := by
  intro i i' j j' hi hj
  let S := range (j'+1)
  let a := toe f i
  let b := toe f i'
  let u := fun k => toe g k j
  let v := fun k => toe g k j'
  have hd (k l : ℕ) : 0 ≤ (a k * b l - a l * b k) * (u k * v l - u l * v k) := by
    rcases le_total k l with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hf i i' k l hi h))
        (sub_nonneg.mpr (by rw [mul_comm (u l)]; exact hg k l j j' h hj))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf i i' l k hi h))
      (sub_nonpos.mpr (by rw [mul_comm (u k)]; exact hg l k j j' h hj))
  have he : 0 ≤ ∑ k ∈ S, ∑ l ∈ S,
      ((a k * u k) * (b l * v l) + (b k * v k) * (a l * u l) -
       (a k * v k) * (b l * u l) - (b k * u k) * (a l * v l)) := by
    refine sum_nonneg fun k _ => sum_nonneg fun l _ => ?_
    convert hd k l using 1
    ring
  simp only [sum_sub_distrib,sum_add_distrib,← mul_sum,← sum_mul] at he
  rw [toe_mul f g _ _ _ (le_refl j'), toe_mul f g _ _ _ hj,
    toe_mul f g _ _ _ hj, toe_mul f g _ _ _ (le_refl j')]
  dsimp only [a,b,u,v,S] at he
  linarith only [he]

theorem TP.narrow (f : ℝ[X]) (hn : ∀ k, 0 ≤ f.coeff k)
    (hs : ∀ k, 1 < k → f.coeff k = 0) : TP f := by
  intro i i' j j' hi hj
  rcases eq_or_lt_of_le hi with rfl | hi
  · exact le_of_eq (mul_comm ..)
  rcases eq_or_lt_of_le hj with rfl | hj
  · exact le_rfl
  have hz : toe f i j' * toe f i' j = 0 := by
    by_cases h : i' ≤ j
    · rw [toe, ite_eq_left (by omega), hs _ (by omega),zero_mul]
    simp [toe,h]
  rw [hz]
  unfold toe
  split_ifs <;> first | exact mul_nonneg (hn _) (hn _) | simp

theorem TP.pow {f : ℝ[X]} (hf : TP f) (n : ℕ) : TP (f^n) := by
  induction n with
  | zero =>
    rw [pow_zero]
    exact TP.narrow _ (by intro k; simp [coeff_one]; split <;> norm_num)
      (by intro k hk; simp [coeff_one,show k ≠ 0 by omega])
  | succ n ih => rw [pow_succ]; exact ih.mul hf

def hit (b : ℕ) : ℝ[X] := (1+X)^b-1

lemma hit_coeff (b k : ℕ) : (hit b).coeff k = if k = 0 then 0 else (b.choose k:ℝ) := by
  rw [hit, coeff_sub, coeff_one_add_X_pow,coeff_one]
  split <;> simp_all

lemma hit_tp (b : ℕ) : TP (hit b) := by
  have h : TP ((1+X:ℝ[X])^b) := by
    apply TP.pow
    refine TP.narrow _ ?_ ?_
    · intro k
      simp only [coeff_add,coeff_one,coeff_X]
      split_ifs <;> norm_num
    intro k hk
    simp [coeff_one,coeff_X,show k ≠ 0 by omega,show 1 ≠ k by omega]
  intro i i' j j' hi hj
  by_cases hs : i' < j
  · have ht := h i i' j j' hi hj
    simp only [toe, hit_coeff, coeff_one_add_X_pow, ite_eq_left (show i ≤ j by omega),
      ite_eq_left (show i ≤ j' by omega), ite_eq_left (show i' ≤ j by omega), ite_eq_left (show i' ≤ j' by omega),
      ite_eq_right (show j-i ≠ 0 by omega), ite_eq_right (show j'-i ≠ 0 by omega),
      ite_eq_right (show j-i' ≠ 0 by omega), ite_eq_right (show j'-i' ≠ 0 by omega)] at ht ⊢
    exact ht
  have hz : toe (hit b) i' j = 0 := by simp [toe,hit_coeff,show j-i'=0 by omega]
  rw [hz,mul_zero]
  unfold toe
  simp only [hit_coeff]
  split_ifs <;> positivity

lemma hit_power (b l r : ℕ) : ((hit b)^l).coeff r = (Active.blockCount b l r:ℝ) := by
  have he : (hit b)^l = ∑ k ∈ range (l*b+1), C (Active.blockCount b l k:ℝ) * X^k := by
    apply Polynomial.funext
    intro x
    rw [eval_finsetSum]
    simp only [hit,eval_pow,eval_sub,eval_add,eval_one,eval_X,eval_mul,eval_C,Active.block_power]
  rw [he, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  by_cases h : r ≤ l*b
  · simp [h]
  have hz : Active.blockCount b l r = 0 := by
    unfold Active.blockCount
    rw [card_eq_zero]
    ext s
    simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false]
    have h' := card_le_univ s
    simp only [Fintype.card_prod, Fintype.card_fin] at h'
    omega
  simp [hz,h]

open Active

theorem count_pos {b l r : ℕ} (hb : 1 ≤ b) (hl : l ≤ r) (hr : r ≤ l*b) :
    0 < (blockCount b l r:ℝ) := by
  rw [← hit_power]
  induction l generalizing r with
  | zero =>
    simp only [zero_mul] at hr
    simp [show r = 0 by omega]
  | succ l ih =>
    rw [Nat.succ_mul] at hr
    let k := max 1 (r-l*b)
    have hk : 1 ≤ k := le_max_left _ _
    have hk' : k ≤ b := by unfold k; omega
    have hlb : l ≤ l*b := Nat.le_mul_of_pos_right l hb
    have hk'' : k ≤ r-l := by unfold k; omega
    have ht := ih (r:=r-k) (by omega) (by unfold k; omega)
    rw [pow_succ',coeff_mul]
    refine sum_pos' ?_ ⟨(k,r-k), mem_antidiagonal.mpr (by dsimp; omega), ?_⟩
    · intro i _
      rw [hit_power, hit_coeff]
      split <;> positivity
    simp only [hit_coeff,ite_eq_right (show k ≠ 0 by omega)]
    exact mul_pos (by exact_mod_cast Nat.choose_pos hk') ht

theorem count_ratio (b l : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (blockCount b l (j+1):ℝ)*blockCount b l i ≤
    (blockCount b l (i+1):ℝ)*blockCount b l j := by
  have ht := (hit_tp b).pow l 0 1 (i+1) (j+1) (by omega) (by omega)
  simpa [toe,hit_power] using ht

theorem mode {b l r : ℕ} (hb : 1 ≤ b) (hl : l < r) (hr : r ≤ l*b) :
    ∃ z : ℝ, 0 < z ∧ ∀ i, (blockCount b l i:ℝ)*z^i ≤ (blockCount b l r:ℝ)*z^r := by
  let d := fun i => (blockCount b l i:ℝ)
  let z := d (r-1) / d r
  have hp : 0 < d r := count_pos hb hl.le hr
  have hq : 0 < d (r-1) := count_pos hb (by omega) (by omega)
  have hz : 0 < z := div_pos hq hp
  have up (i : ℕ) (hi : i < r) : d i * z^i ≤ d (i+1)*z^(i+1) := by
    rw [pow_succ',← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show z = d (r-1) / d r from rfl, ← mul_div_assoc, le_div_iff₀ hp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega), mul_comm, d] using
      count_ratio b l (show i ≤ r-1 by omega)
  have down (i : ℕ) (hi : r ≤ i) : d (i+1)*z^(i+1) ≤ d i * z^i := by
    rw [pow_succ',← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [show z = d (r-1) / d r from rfl, ← mul_div_assoc, div_le_iff₀ hp]
    simpa only [Nat.sub_add_cancel (show 1 ≤ r by omega), mul_comm, d] using
      count_ratio b l (show r-1 ≤ i by omega)
  refine ⟨z,hz,fun i => ?_⟩
  change d i * z^i ≤ d r * z^r
  rcases le_total r i with h|h
  · induction i, h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (down i hi).trans ih
  induction h using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i hi ih => exact (up i hi).trans ih

end SpechtRankSeparation.Strong
