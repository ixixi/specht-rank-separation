module
public import SpechtRankSeparation.StrongBounds
/-! Perturbed saddle at the last density interval. -/
@[expose] public section
namespace SpechtRankSeparation.Strong
open Real Set Num
noncomputable section

def root (b : ℕ) (a : ℝ) := Num.root b (a / κ b)
def droot (b : ℕ) (a : ℝ) := (dmean b (root b a))⁻¹ * (3*(1 / (κ b:ℝ))*b/2)

lemma end_lt {b : ℕ} (hb : 3 ≤ b) {a : ℝ} (ha' : a ≤ 1/3) :
    3*(a / κ b)*b/2 < mean b 1 := by
  by_cases h : b = 3
  · norm_num [h,κ,c,mean]
    linarith
  simpa [κ,c,h] using Num.end_lt hb ha'

lemma middle_lt {b : ℕ} {a : ℝ} (ha : 1 < 3*a*b/2) (ha₀ : 0 < a) :
    1 < 3*(a / κ b)*b/2 := by
  have hk := κ_pos b
  have he : a ≤ a / κ b := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right ha₀.le (κ_range b).2)
  exact ha.trans_le (by gcongr)

lemma tilt_root {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) : tilt b (a / κ b) (root b a) :=
  Num.tilt_root' hb (middle_lt ha (by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α:=ℝ) b)])) (end_lt hb ha')

lemma root_deriv {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) :
    HasDerivAt (root b) (droot b a) a := by
  have ha₀ : 0 < a := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonpos_of_nonneg h (Nat.cast_nonneg (α:=ℝ) b)]
  have h := ((((hasDerivAt_id' a).div_const (κ b:ℝ)).const_mul 3).mul_const (b:ℝ)).div_const 2
  have hh := (saddle_deriv hb (middle_lt ha ha₀) (end_lt hb ha')).comp a h
  exact hh

lemma root_log_bound {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) (ha₀ : 0 < a) :
    1 / (a * (1 - 3*a/2)) ≤ droot b a / root b a := by
  have hb' : 0 < b := by omega
  have hb'' : 0 < (b:ℝ) := by exact_mod_cast hb'
  have hx := tilt_root hb ha ha'
  have hp := hx.1
  have hv := variance_bound hb hp
  have hd := dmean_pos hb hp
  rw [tilt_mean hb' hx] at hv
  rw [show 3*(a / κ b)*b/2 / (b:ℝ) = 3*(a / κ b)/2 by field_simp] at hv
  have hk := κ_pos b
  have he : a ≤ a / κ b := (le_div_iff₀ hk).mpr (mul_le_of_le_one_right ha₀.le (κ_range b).2)
  have h₁ := hv.trans (mul_le_mul_of_nonneg_left (show 1 - 3*(a / κ b)/2 ≤ 1 - 3*a/2 by linarith)
    (by positivity))
  have h : 0 < 1 - 3*a/2 := by linarith
  unfold droot
  rw [inv_mul_eq_div]
  have ht : 0 < 2 - 3*a := by linarith
  field_simp at h₁ ⊢
  linarith only [h₁]

def curve (b : ℕ) (a : ℝ) := rate b a (root b a)

lemma curve_deriv {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) :
    HasDerivAt (curve b) (-9/8 * log (root b a)) a := by
  have hb' : 0 < b := by omega
  have hx := tilt_root hb ha ha'
  have hp := hx.1
  have hpoly := poly_pos hb' hp
  have hd := root_deriv hb ha ha'
  have hμ := ((((hasDerivAt_id' a).div_const (κ b:ℝ)).const_mul 3).mul_const (b:ℝ)).div_const 2
  have hc := (((hd.const_add 1).pow b).sub_const 1).log hpoly.ne'
  have h := (((hc.sub (hμ.mul (hd.log hp.ne'))).const_mul (κ b:ℝ)).const_add (offset b)).const_mul (3 / (4*(b:ℝ)))
  unfold curve rate
  simp only [ite_eq_right hb'.ne']
  convert h using 1
  change _ = (3 / (4 * (b:ℝ))) * ((κ b:ℝ) * ((b * (1+root b a)^(b-1) * droot b a) / ((1+root b a)^b-1) -
    (3*(1 / κ b)*b/2 * log (root b a) + 3*(a / κ b)*b/2 * (droot b a / root b a))))
  have he : (b * (1+root b a)^(b-1) * droot b a) / ((1+root b a)^b-1) =
      3*(a / κ b)*b/2 * (droot b a / root b a) := by
    rw [div_eq_iff hpoly.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hp.ne']
    linear_combination droot b a * hx.2.2
  rw [he]
  have hk := κ_pos b
  field_simp
  ring
end
end SpechtRankSeparation.Strong
