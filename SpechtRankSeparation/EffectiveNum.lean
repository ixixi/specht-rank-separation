module
public import SpechtRankSeparation.EffectiveTable
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real Set Num
lemma on_interval {l r a : ℝ} {b : ℕ} (hb : 3 ≤ b) (hl : 0 < l) (hr : r ≤ 1/3)
    (hm : 1 < 3*l*b/2) (hL : Endpoint b l) (hR : Endpoint b r) (ha : a ∈ Icc l r) :
    target a + a/(den b:ℝ) < curve b a := by
  have H : ∀ y ∈ Icc l r, 1 < 3*y*b/2 := fun _ hy => hm.trans_le (by gcongr; exact hy.1)
  let f := fun y : ℝ => curve b y - y / (den b:ℝ)
  have hc : StrictConcaveOn ℝ (Icc l r) (f - target) := by
    refine gap_concave (f' := fun y => -9/8 * log (root b y) - 1/(den b:ℝ))
      (f'' := fun y => -9/8 * (droot b y / root b y)) hl.le hr ?_ ?_ ?_ ?_
    · exact fun _ hy => ((curve_deriv hb (H _ hy) (hy.2.trans hr)).sub ((hasDerivAt_id' _).div_const (den b:ℝ))).continuousAt.continuousWithinAt
    · exact fun _ hy => (curve_deriv hb (H _ (Ioo_subset_Icc_self hy)) (hy.2.le.trans hr)).sub ((hasDerivAt_id' _).div_const (den b:ℝ))
    · intro y hy
      have h := H _ (Ioo_subset_Icc_self hy)
      have h' := hy.2.le.trans hr
      exact (((root_deriv hb h h').log (tilt_root hb h h').1.ne').const_mul (-9/8)).sub_const _
    · intro y hy
      exact mul_le_mul_of_nonpos_left
        (root_log_bound hb (H _ (Ioo_subset_Icc_self hy)) (hy.2.le.trans hr)
          (hl.trans hy.1)) (by norm_num)
  have hlr := ha.1.trans ha.2
  have h₁ : 0 < (f - target) l :=
    sub_pos.mpr (lt_sub_iff_add_lt.mpr (hL _ (Or.inr (tilt_root hb hm (hlr.trans hr)))))
  have h₂ : 0 < (f - target) r :=
    sub_pos.mpr (lt_sub_iff_add_lt.mpr (hR _ (Or.inr (tilt_root hb (H _ ⟨hlr,le_rfl⟩) hr))))
  have ht := hc.concaveOn.ge_on_segment (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr)
    (show a ∈ segment ℝ l r by rwa [segment_eq_Icc hlr])
  exact lt_sub_iff_add_lt.mp (sub_pos.mp ((lt_min h₁ h₂).trans_le ht))

structure Row (b : ℕ) (a : ℝ) : Prop where
  hb : 3 ≤ b
  ha : 1/1000 ≤ a
  ha' : a ≤ 1/3
  hm : 1 < 3*a*b/2
  hm' : 3*a*b/2 ≤ 33/4
  edge : b = 3 → 3/10 ≤ a
  room : b ≠ 3 → 3*a*b/2 ≤ 39*(1-31/10*a)
  margin : target a + a/(den b:ℝ) < curve b a

theorem rows {a : ℝ} (ha : 1/1000 ≤ a) (ha' : a ≤ 1/3) : ∃ b, Row b a := by
  by_cases h1 : a ≤ 7/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left785 right785 (show a ∈ Icc _ _ from ⟨ha,h1⟩)
    refine ⟨785,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h2 : a ≤ 13/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left118 right118 (show a ∈ Icc _ _ from ⟨(not_le.mp h1).le,h2⟩)
    refine ⟨118,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h3 : a ≤ 63/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left34 right34 (show a ∈ Icc _ _ from ⟨(not_le.mp h2).le,h3⟩)
    refine ⟨34,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h4 : a ≤ 59/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left15 right15 (show a ∈ Icc _ _ from ⟨(not_le.mp h3).le,h4⟩)
    refine ⟨15,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h5 : a ≤ 17/100
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left8 right8 (show a ∈ Icc _ _ from ⟨(not_le.mp h4).le,h5⟩)
    refine ⟨8,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h6 : a ≤ 109/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left6 right6 (show a ∈ Icc _ _ from ⟨(not_le.mp h5).le,h6⟩)
    refine ⟨6,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h7 : a ≤ 247/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left5 right5 (show a ∈ Icc _ _ from ⟨(not_le.mp h6).le,h7⟩)
    refine ⟨5,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  by_cases h8 : a ≤ 3/10
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left4 right4 (show a ∈ Icc _ _ from ⟨(not_le.mp h7).le,h8⟩)
    refine ⟨4,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
  have h9 := ha'
  have h := on_interval (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) left3 right3 (show a ∈ Icc _ _ from ⟨(not_le.mp h8).le,h9⟩)
  refine ⟨3,by constructor <;> first | exact h | (norm_num; all_goals linarith)⟩
end SpechtRankSeparation.Effective
