module

public import SpechtRankSeparation.OutsideBoundary

/-! An entropy estimate on an interval above the stable density. -/
@[expose] public section
noncomputable section
open Real Filter Topology Set
namespace SpechtRankSeparation.Outside

theorem convex :
    ConvexOn ℝ (Icc (1/3:ℝ) (4/9)) (fun x => binEntropy x + 9/4*x^2) := by
  apply StrictConvexOn.convexOn
  apply strictConvexOn_of_deriv2_pos (convex_Icc _ _) (by fun_prop)
  rw [interior_Icc]
  intro x hx
  have he : deriv (fun a => binEntropy a + 9/4*a^2) =ᶠ[𝓝 x]
      (fun a => log (1-a) - log a + 9/4*(2*a)) := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with a ha
    have hd := (hasDerivAt_binEntropy (by linarith [ha.1] : a ≠ 0)
      (by linarith [ha.2] : a ≠ 1)).add (((hasDerivAt_id' a).pow 2).const_mul (9/4))
    simpa [Pi.add_def] using hd.deriv
  have hp : 0 < x := by linarith [hx.1]
  have hn : 0 < 1-x := by linarith [hx.2]
  have hd := ((((hasDerivAt_id' x).const_sub 1).log hn.ne').sub
    ((hasDerivAt_id' x).log hp.ne')).add (((hasDerivAt_id' x).const_mul 2).const_mul (9/4))
  change 0 < deriv (deriv _) x
  simp only [Pi.add_def,Pi.sub_def] at hd
  rw [he.deriv_eq, hd.deriv]
  field_simp
  nlinarith [hx.1,hx.2]

theorem defect_terms {u a c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 47/50)
    (ha : 1/3 ≤ a) (ha' : a ≤ 17/50) (hc : a = u/3 + (1-u)*c) :
    c = 1/3 + (a-1/3)/(1-u) ∧ 1/3 ≤ c ∧ c ≤ 4/9 ∧
    binEntropy a - u*binEntropy (1/3) - (1-u)*binEntropy c ≤ 9/4*u*(a-1/3)*(c-1/3) ∧
    9/4*u*(a-1/3)*(c-1/3) ≤ u/600 := by
  have h₁ : 1/3 ≤ c := by nlinarith
  have h₂ : c ≤ 4/9 := by nlinarith
  have h := convex.2 (show (1/3:ℝ) ∈ Icc (1/3:ℝ) (4/9) by constructor <;> norm_num)
    ⟨h₁,h₂⟩ hu (show 0 ≤ 1-u by linarith) (by ring)
  simp only [smul_eq_mul] at h
  rw [show u*(1/3)+(1-u)*c = a by linarith] at h
  have hh : a^2 + u * ((a-1/3)*(c-1/3)) = u*(1/3)^2 + (1-u)*c^2 := by rw [hc]; ring
  have h₃ : (a-1/3)*(c-1/3) ≤ 1/1350 := by nlinarith
  refine ⟨?_, h₁, h₂, ?_, ?_⟩
  · have : 0 < 1-u := by linarith
    field_simp
    linarith
  · linarith
  · linarith [mul_le_mul_of_nonneg_left h₃ hu]

theorem defect {u a c : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 47/50)
    (ha : 1/3 ≤ a) (ha' : a ≤ 17/50) (hc : a = u/3 + (1-u)*c) :
    binEntropy a ≤ u*binEntropy (1/3) + (1-u)*binEntropy c + u/600 := by
  obtain ⟨_,_,_,hl,hupp⟩ := defect_terms hu hu' ha ha' hc
  linarith

theorem log3 : 1 < log 3 :=
  (lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [exp_one_lt_d9])

theorem slope_margin : 6/600 < (5/72-1/17)*log 3 := by linarith [log3]

theorem strict_margin :
    binEntropy (17/50) < 47/50 * (log 2 - log 3 / 102 - 1/10000) := by
  have h₁ := Num.LogWitness.sound (w := ⟨-2,1/7⟩) (y := 1/3) (by decide +kernel)
  have h₂ := Num.LogWitness.sound (w := ⟨-2,9/59⟩) (y := 17/50) (by decide +kernel)
  have h₃ := Num.LogWitness.sound (w := ⟨-1,4/29⟩) (y := 33/50) (by decide +kernel)
  norm_num [Num.LogWitness.lo] at h₁ h₂ h₃
  rw [one_div,log_inv] at h₁
  rw [Num.entropy_eq,log_inv,log_inv,show (1:ℝ)-17/50=33/50 by norm_num]
  linarith [Real.log_two_gt_d9]

theorem entropy_loss {N t J : ℝ} (hn : 0 < N) (ha : N ≤ 3*t) (ha' : 50*t ≤ 17*N)
    (hj : 0 ≤ J) (hj' : 50*(6*J) ≤ 47*N) :
    N * binEntropy (t/N) - (N-6*J) * binEntropy ((t-2*J)/(N-6*J)) + J*log 3/17 ≤
      6*J*(binEntropy (1/3) + 5/432*log 3) := by
  have hpos : 0 < N-6*J := by linarith
  have h := defect (u := 6*J/N) (a := t/N) (c := (t-2*J)/(N-6*J)) (by positivity)
    ((div_le_iff₀ hn).mpr (by linarith)) ((le_div_iff₀ hn).mpr (by linarith))
    ((div_le_iff₀ hn).mpr (by linarith)) (by field_simp;ring)
  have h' := mul_le_mul_of_nonneg_left h hn.le
  rw [mul_add,mul_add,← mul_assoc,mul_div_cancel₀ _ hn.ne',← mul_assoc,
    mul_sub,mul_one,mul_div_cancel₀ _ hn.ne',← mul_div_assoc,
    mul_div_cancel₀ _ hn.ne'] at h'
  linarith [mul_le_mul_of_nonneg_left slope_margin.le hj]

end SpechtRankSeparation.Outside
