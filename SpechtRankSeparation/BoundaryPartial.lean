module
public import SpechtRankSeparation.BoundaryTail
public import SpechtRankSeparation.BoundaryCosts

/-! The explicit deficit for a truncated binomial sum. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation.BoundaryWork

theorem partial_tail_bounds {n r k : ℕ} (h : 2*r+k ≤ n) :
    (↑(∑ j ∈ range (r+1), n.choose j):ℝ) ≤
      exp (n * binEntropy (1/2 - (k:ℝ)/(2*n))) ∧
    exp (n * binEntropy (1/2 - (k:ℝ)/(2*n))) ≤ exp ((n:ℝ)*log 2 - (k:ℝ)^2/(2*n)) := by
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [show r=0 by omega]
  let p := (1:ℝ)/2-k/(2*n)
  have hk : (k:ℝ) ≤ n := by exact_mod_cast (show k ≤ n by omega)
  have hp : 0 ≤ p := sub_nonneg.mpr ((div_le_iff₀ (by positivity : (0:ℝ)<2*n)).mpr (by linarith))
  have hp' : p ≤ 1/2 := sub_le_self _ (by positivity)
  have hr : (r:ℝ) ≤ n*p := by
    have ht : 2*(r:ℝ)+k ≤ n := by exact_mod_cast h
    unfold p
    field_simp
    linarith
  refine ⟨partial_entropy hp hp' hr, ?_⟩
  change exp (n * binEntropy p) ≤ _
  apply exp_le_exp.mpr
  apply (mul_le_mul_of_nonneg_left (entropy_gap hp hp') (Nat.cast_nonneg n)).trans
  unfold p
  apply le_of_eq
  field_simp
  ring

theorem partial_tail {n r k : ℕ} (h : 2*r+k ≤ n) :
    (↑(∑ j ∈ range (r+1), n.choose j):ℝ) ≤ exp ((n:ℝ)*log 2 - (k:ℝ)^2/(2*n)) :=
  (partial_tail_bounds h).1.trans (partial_tail_bounds h).2

end SpechtRankSeparation.BoundaryWork
