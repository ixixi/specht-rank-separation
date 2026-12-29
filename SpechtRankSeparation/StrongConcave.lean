module

public import SpechtRankSeparation.StrongTilt
public import SpechtRankSeparation.StrongTable

/-! Interpolate the certified endpoints on the ten intervals. -/

@[expose] public section
namespace SpechtRankSeparation.Strong
open Real Set Filter Topology
noncomputable section

def slope (a : ℝ) := log (1-a) - 149/144 * log a - 5/144

def curvature (a : ℝ) := -1 / (1-a) - 149/144 * (1/a)

def majorant (a : ℝ) := -9/8 * (1/(a*(1-3*a/2)))

lemma target_continuous : Continuous target := by
  have he : target = fun x => binEntropy x + 5 * negMulLog x / 144 := by
    ext
    rw [target, one_div, log_inv, negMulLog_def]
    ring
  rw [he]
  exact Real.binEntropy_continuous.add ((Real.continuous_negMulLog.const_mul 5).div_const 144)

lemma target_deriv {a : ℝ} (h : 0 < a) (h' : a ≤ 1/3) : HasDerivAt target (slope a) a := by
  have hd := ((hasDerivAt_id' a).const_mul 5).div_const 144
  have hl := ((hasDerivAt_id' a).log h.ne').neg
  have ht := (Real.hasDerivAt_binEntropy h.ne' (by linarith : a ≠ 1)).add (hd.mul hl)
  unfold target slope
  simp only [one_div, log_inv]
  convert ht using 1
  simp
  field_simp
  ring

lemma slope_deriv {a : ℝ} (h : 0 < a) (h' : a ≤ 1/3) :
    HasDerivAt slope (curvature a) a :=
  ((((hasDerivAt_id' a).const_sub 1).log (by linarith : 1-a ≠ 0)).sub
    (((hasDerivAt_id' a).log h.ne').const_mul (149/144))).sub_const (5/144)

lemma majorant_lt {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    majorant a < curvature a := by
  have h₁ : 0 < 1-a := by linarith
  have h₂ : 0 < 1-3*a/2 := by linarith
  have h₃ : 0 < 2-a*3 := by linarith
  unfold majorant curvature
  field_simp
  nlinarith

lemma gap_concave {l r : ℝ} {f f' f'' : ℝ → ℝ} (hl : 0 ≤ l) (hr : r ≤ 1/3)
    (hc : ContinuousOn f (Icc l r))
    (h₁ : ∀ a ∈ Ioo l r, HasDerivAt f (f' a) a)
    (h₂ : ∀ a ∈ Ioo l r, HasDerivAt f' (f'' a) a)
    (h₃ : ∀ a ∈ Ioo l r, f'' a ≤ majorant a) :
    StrictConcaveOn ℝ (Icc l r) (f - target) := by
  apply strictConcaveOn_of_deriv2_neg (convex_Icc l r) (hc.sub target_continuous.continuousOn)
  rw [interior_Icc]
  intro a ha
  have hd : deriv (f - target) =ᶠ[𝓝 a] (f' - slope) := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2] with y hy
    exact ((h₁ y hy).sub (target_deriv (hl.trans_lt hy.1) (hy.2.le.trans hr))).deriv
  have h₂' := (h₂ a ha).sub (slope_deriv (hl.trans_lt ha.1) (ha.2.le.trans hr))
  change deriv (deriv (f - target)) a < 0
  rw [hd.deriv_eq, h₂'.deriv]
  exact sub_neg.mpr ((h₃ a ha).trans_lt (majorant_lt (hl.trans_lt ha.1) (ha.2.le.trans hr)))

lemma pair_concave :
    StrictConcaveOn ℝ (Icc (0:ℝ) (1/1000)) (curve 0 - target) := by
  refine gap_concave (f' := fun y => (log (1-3*y/2) - log (3*y/2)) * 9/8)
    (f'' := majorant) le_rfl (by norm_num) ?_ ?_ ?_ (fun _ _ => le_rfl)
  · unfold curve rate
    simp only [↓reduceIte]
    fun_prop
  · intro y hy
    have hl : 0 < 3*y/2 := by linarith [hy.1]
    have hr : 3*y/2 < 1 := by linarith [hy.2]
    have hd := ((hasDerivAt_id' y).const_mul 3).div_const 2
    have ht := ((Real.hasDerivAt_binEntropy hl.ne' hr.ne).comp y hd).const_mul (3/4)
    unfold curve rate
    simp only [↓reduceIte]
    convert ht using 1
    · rfl
    ring
  · intro y hy
    have hl : 0 < y := hy.1
    have hr : 0 < 1 - 3*y/2 := by linarith [hy.2]
    have hr' : 0 < 2 - y*3 := by linarith [hy.2]
    have hd := ((hasDerivAt_id' y).const_mul 3).div_const 2
    have ht := (((hd.const_sub 1).log hr.ne').sub (hd.log (by positivity))).mul_const (9/8)
    convert ht using 1
    · funext; simp; ring
    · unfold majorant
      field_simp
      ring

lemma pair_positive {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/1000) :
    target a < curve 0 a := by
  have h : 0 < (curve 0 - target) (1/1000) :=
    sub_pos.mpr (pairEnd _ (Or.inl rfl))
  have hz : (curve 0 - target) 0 = 0 := by simp [curve,rate,target]
  have h₁ : (0:ℝ) ∈ Icc (0:ℝ) (1/1000) := ⟨le_rfl,by norm_num⟩
  have h₂ : (1/1000:ℝ) ∈ Icc (0:ℝ) (1/1000) := ⟨by norm_num,le_rfl⟩
  have ht := pair_concave.concaveOn.2 h₁ h₂ (show 0 ≤ 1-1000*a by linarith)
    (show 0 ≤ 1000*a by linarith) (by ring)
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, hz, mul_zero,
    zero_add, zero_add, show 1000*a*(1/1000) = a by ring] at ht
  exact sub_pos.mp ((mul_pos (show 0 < 1000*a by positivity) h).trans_le ht)

lemma on_interval {l r a : ℝ} {b : ℕ} (hb : 3 ≤ b) (hl : 0 < l) (hr : r ≤ 1/3)
    (hm : 1 < 3*l*b/2) (hL : Endpoint b l) (hR : Endpoint b r) (ha : a ∈ Icc l r) :
    1 < 3*a*b/2 ∧ target a < curve b a := by
  have H : ∀ y ∈ Icc l r, 1 < 3*y*b/2 := fun _ hy => hm.trans_le (by gcongr; exact hy.1)
  have hc : StrictConcaveOn ℝ (Icc l r) (curve b - target) := by
    refine gap_concave (f' := fun y => -9/8 * log (root b y))
      (f'' := fun y => -9/8 * (droot b y / root b y)) hl.le hr ?_ ?_ ?_ ?_
    · exact fun _ hy => (curve_deriv hb (H _ hy) (hy.2.trans hr)).continuousAt.continuousWithinAt
    · exact fun _ hy => curve_deriv hb (H _ (Ioo_subset_Icc_self hy)) (hy.2.le.trans hr)
    · intro y hy
      have h := H _ (Ioo_subset_Icc_self hy)
      have h' := hy.2.le.trans hr
      exact ((root_deriv hb h h').log (tilt_root hb h h').1.ne').const_mul (-9/8)
    · intro y hy
      exact mul_le_mul_of_nonpos_left
        (root_log_bound hb (H _ (Ioo_subset_Icc_self hy)) (hy.2.le.trans hr)
          (hl.trans hy.1)) (by norm_num)
  have hlr := ha.1.trans ha.2
  have h₁ : 0 < (curve b - target) l :=
    sub_pos.mpr (hL _ (Or.inr (tilt_root hb hm (hlr.trans hr))))
  have h₂ : 0 < (curve b - target) r :=
    sub_pos.mpr (hR _ (Or.inr (tilt_root hb (H _ ⟨hlr,le_rfl⟩) hr)))
  have ht := hc.concaveOn.ge_on_segment (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
    (show a ∈ segment ℝ l r by rwa [segment_eq_Icc hlr])
  exact ⟨H a ha, sub_pos.mp ((lt_min h₁ h₂).trans_le ht)⟩
end
end SpechtRankSeparation.Strong
