module
public import SpechtRankSeparation.Strong

@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

theorem all_label_bounds {p l : ℕ} (h : 2*l ≤ p) (h' : p ≤ 3*l) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Vacant.Layout p l P Q ∧
      log (p.choose (2*l)) - err p ≤ log P ∧
      log (p.choose l) - log (p.choose (2*l)) - err p ≤ log Q := by
  obtain ⟨P,Q,hp,hq,ht,hP,hQ⟩ := Vacant.select_aux p l h h'
  have ha := Nat.choose_pos h
  have hb := Nat.choose_pos (show l ≤ p by omega)
  have hd := Nat.choose_pos (show l ≤ p-l by omega)
  have hd' := (Nat.choose_le_two_pow (p-l) l).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show p-l ≤ 100*p by omega))
  have h₁ := hP.trans (Nat.mul_le_mul_right P
    (Nat.mul_le_mul_right _ (by decide : 1152 ≤ 100000)))
  have h₂ := hQ.trans (Nat.mul_le_mul_right Q (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (by decide : 576 ≤ 100000))))
  rw [mul_assoc (100000*_)] at h₂
  have hh := price_from_roth hb (Nat.mul_pos ha hq) hd hd' h₂
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hh
  exact ⟨P,Q,hp,hq,ht,price_from_roth ha hp hd hd' h₁,by linarith⟩

theorem label_error_small :
    Tendsto (fun p : ℕ => err p / p) atTop (𝓝 0) := by
  have hs := (natCast_grows.const_div_atTop 100).sqrt
  have hh := (natCast_grows.const_div_atTop (log 100000)).add (hs.const_mul 4)
  simp only [sqrt_zero, mul_zero, add_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with p hp
  have hp' : 0 < (p:ℝ) := by positivity
  have he : √(100/(p:ℝ)) = √(100*(p:ℝ))/p := by
    rw [show 100/(p:ℝ) = 100*p/(p:ℝ)^2 by field_simp,
      sqrt_div (by positivity), sqrt_sq hp'.le]
  simp only [err, he, add_div, mul_div_assoc]

end SpechtRankSeparation.Strong
