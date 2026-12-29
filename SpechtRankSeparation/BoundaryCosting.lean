module
public import SpechtRankSeparation.BoundaryInduction
public import SpechtRankSeparation.BoundaryRecovery
public import SpechtRankSeparation.BoundaryRestriction

/-! Choice of the common even word length, independent of all coefficients. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.BoundaryWork

def radius (j : ℕ) := √((j:ℝ)*log (j+1))
def halfLength (C : ℝ) (j : ℕ) := ⌈C*√(6*(j:ℝ)*log (6*j+1)/log 2)⌉₊

/-- With A₀ = 2C, this is the least even length above the prescribed threshold. -/
theorem half_min {C : ℝ} (hc : 36 ≤ C) {j : ℕ} (hj : 1 ≤ j) :
    let a := 2*C*√(6*(j:ℝ)*log (6*j+1)/log 2)
    0 < 2*halfLength C j ∧ a ≤ (↑(2*halfLength C j):ℝ) ∧
      ∀ k : ℕ, Even k → a ≤ (k:ℝ) → 2*halfLength C j ≤ k := by
  let u := C*√(6*(j:ℝ)*log (6*j+1)/log 2)
  have he : 2*C*√(6*(j:ℝ)*log (6*j+1)/log 2) = 2*u := mul_assoc _ _ _
  have hp : 0 < u := by
    have h₁ : 0 < C := by linarith
    have h₂ : 0 < log (6*(j:ℝ)+1) := log_pos (by linarith [show 1 ≤ (j:ℝ) by exact_mod_cast hj])
    unfold u
    positivity
  have h₀ : u ≤ (halfLength C j:ℝ) := Nat.le_ceil _
  dsimp only
  rw [he]
  refine ⟨by exact Nat.mul_pos (by decide) (Nat.ceil_pos.mpr hp),by push_cast; linarith,?_⟩
  rintro k ⟨i,rfl⟩ h
  push_cast at h
  have hh : halfLength C j ≤ i := Nat.ceil_le.mpr (show u ≤ (i:ℝ) by linarith)
  omega

theorem radius_prop {j : ℕ} (hj : 1 ≤ j) :
    1/2 ≤ radius j ∧ log (j+1:ℝ) ≤ radius j ∧ log (6*j+1:ℝ) ≤ 4*log (j+1) := by
  have h : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hl : log 2 ≤ log (j+1:ℝ) := log_le_log (by norm_num) (by linarith)
  have hl' : 0 ≤ log ((j:ℝ)+1) := by linarith [log_two_gt_d9]
  unfold radius
  refine ⟨?_,?_,?_⟩
  · rw [le_sqrt (by norm_num) (by positivity)]
    nlinarith [log_two_gt_d9]
  · rw [le_sqrt hl' (by positivity)]
    nlinarith [log_le_sub_one_of_pos (by positivity : (0:ℝ)<j+1)]
  · have h₁ : (6:ℝ)*j+1 ≤ ((j:ℝ)+1)^4 := by
      nlinarith [show 0 ≤ (j:ℝ)^3 by positivity,show 0 ≤ (j:ℝ)^4 by positivity]
    simpa only [log_pow,Nat.cast_ofNat] using log_le_log (by positivity) h₁

theorem half_bounds {C : ℝ} (hc : 36 ≤ C) {j : ℕ} (hj : 1 ≤ j) :
    12*j*((C+1)*log (6*j+1)) ≤ (2*(halfLength C j:ℝ))^2 ∧
      (halfLength C j:ℝ) ≤ (8*C+2)*radius j := by
  have hp : 0 < C := by linarith
  have hl := (radius_prop hj).2.2
  have hh : 0 ≤ log (6*j+1:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
  have h₀ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have h₂ : 0 < log 2 := by linarith
  let a := 6*(j:ℝ)*log (6*j+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have he := Nat.le_ceil (C*√(a/log 2))
  change C*√(a/log 2) ≤ (halfLength C j:ℝ) at he
  constructor
  · have hs := pow_le_pow_left₀ (by positivity) he 2
    rw [mul_pow,sq_sqrt (by positivity)] at hs
    have he₁ : C^2*a ≤ C^2*(a/log 2) :=
      mul_le_mul_of_nonneg_left ((le_div_iff₀ h₂).mpr (mul_le_of_le_one_right ha log_two_le))
        (sq_nonneg _)
    have he₂ := mul_le_mul_of_nonneg_right (show C+1 ≤ 2*C^2 by nlinarith) ha
    unfold a at *
    linarith
  · have hu : (halfLength C j:ℝ) < C*√(a/log 2)+1 := Nat.ceil_lt_add_one (by positivity)
    have h₃ : √(a/log 2) ≤ 8*radius j := by
      have h₄ : 0 ≤ log ((j:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) j])
      rw [radius,← sqrt_sq (show (0:ℝ)≤8 by norm_num),← sqrt_mul (by positivity)]
      apply sqrt_le_sqrt
      rw [div_le_iff₀ h₂]
      unfold a
      linarith only [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg j),
        mul_le_mul_of_nonneg_left h₀ (show 0 ≤ (j:ℝ)*log (j+1) by positivity),
        show 0 ≤ (j:ℝ)*log (j+1) by positivity]
    linarith only [hu,mul_le_mul_of_nonneg_left h₃ hp.le,(radius_prop hj).1]

theorem length_small {C : ℝ} (hc : 36 ≤ C) :
    ∀ᶠ j : ℕ in atTop, 2*halfLength C j < j := by
  have h₁ := log_nat_small.comp (tendsto_add_atTop_nat 1)
  have h₂ := (natCast_grows.const_div_atTop 1).const_add 1
  have h₃ := ((h₁.mul h₂).sqrt.const_mul (2*(8*C+2)))
  simp only [zero_mul,sqrt_zero,mul_zero] at h₃
  filter_upwards [eventually_ge_atTop 1,h₃.eventually (gt_mem_nhds (show (0:ℝ)<1 by norm_num))]
    with j hj h
  have hp : (0:ℝ) < j := by positivity
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one] at h
  have he : log ((j:ℝ)+1)/(j+1)*(1+1/j) = j*log (j+1)/(j:ℝ)^2 := by field_simp
  rw [he,sqrt_div (mul_nonneg hp.le (log_nonneg (by linarith))),sqrt_sq hp.le,← mul_div_assoc,
    div_lt_iff₀ hp,one_mul] at h
  have hu := (half_bounds hc hj).2
  unfold radius at hu
  exact_mod_cast (show 2*(halfLength C j:ℝ) < j by linarith)

theorem error_half {C : ℝ} (hc : 36 ≤ C) {j t : ℕ} (hj : 1 ≤ j) (ht : 0 < t) (ht' : t ≤ 2*j) :
    exp (3*t*log 2-(2*(halfLength C j:ℝ))^2/(6*t)) ≤
    exp (3*t*log 2-C*log (t+1))/2 := by
  have h := (half_bounds hc hj).1
  have h₁ : log ((t:ℝ)+1) ≤ log (6*j+1:ℝ) :=
    log_le_log (by positivity) (by exact_mod_cast (show t+1 ≤ 6*j+1 by omega))
  have h₂ : log 2 ≤ log (6*j+1:ℝ) :=
    log_le_log (by norm_num) (by exact_mod_cast (show 2 ≤ 6*j+1 by omega))
  have h₃ : 0 ≤ log (t+1:ℝ) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) t])
  have hp : 0 < C := by linarith
  have ha : C*log (t+1:ℝ) + log 2 ≤ (2*(halfLength C j:ℝ))^2/(6*t) := by
    rw [le_div_iff₀ (by positivity),mul_comm]
    apply le_trans _ h
    exact mul_le_mul (by linarith [show (t:ℝ) ≤ 2*j by exact_mod_cast ht'])
      (by nlinarith) (by positivity) (by positivity)
  rw [← le_log_iff_exp_le (by positivity),log_div (by positivity) (by norm_num),log_exp]
  linarith

end SpechtRankSeparation.BoundaryWork
