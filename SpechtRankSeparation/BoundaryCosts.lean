module
public import SpechtRankSeparation.Sharp

/- Numerical steps in the entropy and logarithmic cost estimates.
   All logarithms below are natural. In cost_sq, 'gap' is the bound
   on the entropy deficit times 3m, after expanding the square. -/
@[expose] public section
noncomputable section
open Real
namespace SpechtRankSeparation.BoundaryWork

lemma cost_sq {m D v : ℝ} (hm : 0 < m)
    (lo : 3*m*log 2 - 9*log (m+1) ≤ v)
    (gap : v ≤ 3*m*log 2 - D^2/(6*m)) :
    D^2 ≤ 54*m*log (m+1) := by
  have h : D^2/(6*m) ≤ 9*log (m+1) := by linarith
  have hh := (div_le_iff₀ (by positivity : 0 < 6*m)).mp h
  linarith

/-- One induction step in the logarithmic loss estimate for W. -/
lemma loss_step {b l m C : ℝ} (hC : 36 ≤ C) (hb : 0 ≤ b)
    (hm : 0 ≤ m) (hmb : m ≤ b) (hl : log (l+1) ≤ 3/4*log (b+1)) :
    9*log (m+1) + C*log (l+1) ≤ C*log (b+1) := by
  have hp := log_nonneg (show 1 ≤ b+1 by linarith)
  have hh := log_le_log (by linarith : 0 < m+1) (show m+1 ≤ b+1 by linarith)
  linarith only [hh, mul_le_mul_of_nonneg_left hl (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_right hC hp]

/-- If the error tensor costs at most half of W, the restriction suffices. -/
lemma half_transfer {W S T err : ℝ} (hW : 0 < W) (hadd : W ≤ S + err)
    (herr : err ≤ W/2) (hres : S ≤ T) :
    log W - log 2 ≤ log T := by
  rw [← log_div hW.ne' (by norm_num)]
  exact log_le_log (by positivity) (by linarith)

open Set

lemma log_slope {p : ℝ} (hp : 0 < p) (h : p ≤ 1/2) :
    0 ≤ log (1-p) - log p + (4*p-2) := by
  let f := fun x : ℝ => log (1-x) - log x + (4*x-2)
  have hd (x : ℝ) (hx : x ∈ Icc p (1/2:ℝ)) :
      HasDerivAt f (-1 / (1-x) - 1/x + 4) x := by
    have hx' : 0 < x := hp.trans_le hx.1
    have hy : 0 < 1-x := by linarith [hx.2]
    simpa [f,Pi.add_def,Pi.sub_def] using (((hasDerivAt_id' x).const_sub 1).log hy.ne' |>.sub
      ((hasDerivAt_id' x).log hx'.ne')).add (((hasDerivAt_id' x).const_mul 4).sub_const 2)
  have hm : AntitoneOn f (Icc p (1/2)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun x hx => (hd x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hd x hx').deriv]
    have h₀ : 0 < x := hp.trans_le hx'.1
    have h₁ : 0 < 1-x := by linarith [hx'.2]
    field_simp
    nlinarith [sq_nonneg (2*x-1)]
  have h₀ : f (1/2) = 0 := by simp only [f]; norm_num
  exact h₀.symm.le.trans (hm (left_mem_Icc.mpr h) (right_mem_Icc.mpr h) h)

lemma entropy_gap {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1/2) :
    binEntropy p ≤ log 2 - 2*(1/2-p)^2 := by
  let f := fun x : ℝ => binEntropy x + 2*(1/2-x)^2
  have hd (x : ℝ) (hx : x ∈ Ioo (0:ℝ) (1/2)) :
      HasDerivAt f (log (1-x) - log x + (4*x-2)) x := by
    have hx' : x ≠ 1 := by linarith [hx.2]
    convert (hasDerivAt_binEntropy hx.1.ne' hx').add
      ((((hasDerivAt_id' x).const_sub (1/2)).pow 2).const_mul 2) using 1
    ring
  have hm : MonotoneOn f (Icc 0 (1/2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) (by unfold f; fun_prop)
    · rw [interior_Icc]
      exact fun x hx => (hd x hx).differentiableAt.differentiableWithinAt
    rw [interior_Icc]
    intro x hx
    rw [(hd x hx).deriv]
    exact log_slope hx.1 hx.2.le
  have hh : f (1/2) = log 2 := by simp [f,one_div]
  exact (le_sub_iff_add_le.mpr ((hm ⟨hp,hp'⟩ (right_mem_Icc.mpr (by norm_num)) hp').trans_eq hh))

lemma component_sq {d m : ℕ} (hm : 1 ≤ m) (hd : d ≤ 3*m)
    (hx : 3*m*log 2 - 9*log (m+1) ≤ 3*m*binEntropy (((3*m-d:ℕ):ℝ)/(2*(3*m:ℝ)))) :
    (d:ℝ)^2 ≤ 54*m*log (m+1) := by
  have h₀ : 0 < (m:ℝ) := by exact_mod_cast hm
  have h₁ : (d:ℝ) ≤ 3*m := by exact_mod_cast hd
  rw [Nat.cast_sub hd,Nat.cast_mul,Nat.cast_ofNat] at hx
  apply cost_sq h₀ hx
  have hf := entropy_gap (p := (3*m-d)/(2*(3*m:ℝ))) (by exact div_nonneg (by linarith) (by positivity))
    ((div_le_iff₀ (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) d]))
  refine (mul_le_mul_of_nonneg_left hf (show 0 ≤ 3*(m:ℝ) by positivity)).trans_eq ?_
  field_simp
  ring

end SpechtRankSeparation.BoundaryWork
