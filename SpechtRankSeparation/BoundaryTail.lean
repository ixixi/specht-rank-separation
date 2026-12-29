module
public import SpechtRankSeparation.BlockEntropy

/-! The entropy bound for the initial segment of a row of Pascal's triangle. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation.BoundaryWork

theorem partial_entropy {n r : ℕ} {p : ℝ}
    (hp : 0 ≤ p) (hp' : p ≤ 1/2) (hr : (r:ℝ) ≤ n*p) :
    (↑(∑ j ∈ range (r+1), n.choose j):ℝ) ≤ exp (n * binEntropy p) := by
  rcases hp.eq_or_lt with h|hp
  · subst p
    have : r = 0 := by simpa using hr
    simp [this]
  have hq : 0 < 1-p := by linarith
  have hlog := log_le_log hp (show p ≤ 1-p by linarith)
  have hrn : r ≤ n := by
    exact_mod_cast hr.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  have hwt (j : ℕ) (hj : j ∈ range (r+1)) :
      exp (-(n * binEntropy p)) ≤ p^j * (1-p)^(n-j) := by
    have hjr := Nat.le_of_lt_succ (mem_range.mp hj)
    have hj' : (j:ℝ) ≤ n*p := le_trans (by exact_mod_cast hjr) hr
    rw [← le_log_iff_exp_le (by positivity),log_mul (by positivity) (by positivity),
      log_pow,log_pow,Nat.cast_sub (hjr.trans hrn),binEntropy_expand,log_inv,log_inv]
    linarith only [mul_le_mul_of_nonneg_left hlog (sub_nonneg.mpr hj')]
  rw [← one_mul (exp _),← div_le_iff₀ (exp_pos _),div_eq_mul_inv,← exp_neg,mul_comm,
    Nat.cast_sum,mul_sum]
  calc
    _ ≤ ∑ j ∈ range (r+1), p^j * (1-p)^(n-j) * n.choose j :=
      sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (hwt j hj) (by positivity)
    _ ≤ ∑ j ∈ range (n+1), p^j * (1-p)^(n-j) * n.choose j :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)
    _ = 1 := by rw [← add_pow]; simp

end SpechtRankSeparation.BoundaryWork
