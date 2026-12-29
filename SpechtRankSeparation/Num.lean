module

public import SpechtRankSeparation.NumConcave

/-! A continuous local lower bound at each positive limiting density.
The endpoint at 1/3 is an analytic extension only. -/

@[expose] public section
namespace SpechtRankSeparation.Num
open Real Set Filter Topology
noncomputable section

lemma cover {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    ∃ b : ℕ, ((b = 0 ∧ a ≤ 1/100) ∨ 3 ≤ b ∧ 1 < 3*a*b/2) ∧
      target a < curve b a := by
  by_cases h0 : a ≤ 1/1000
  · exact ⟨0,Or.inl ⟨rfl,by linarith⟩,pair_positive ha h0⟩
  by_cases h1 : a ≤ 7/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left785 right785 (show a ∈ Icc _ _ from ⟨(not_le.mp h0).le,h1⟩)
    exact ⟨785, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h2 : a ≤ 13/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left118 right118 (show a ∈ Icc _ _ from ⟨(not_le.mp h1).le,h2⟩)
    exact ⟨118, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h3 : a ≤ 63/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left34 right34 (show a ∈ Icc _ _ from ⟨(not_le.mp h2).le,h3⟩)
    exact ⟨34, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h4 : a ≤ 59/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left15 right15 (show a ∈ Icc _ _ from ⟨(not_le.mp h3).le,h4⟩)
    exact ⟨15, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h5 : a ≤ 17/100
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left8 right8 (show a ∈ Icc _ _ from ⟨(not_le.mp h4).le,h5⟩)
    exact ⟨8, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h6 : a ≤ 109/500
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left6 right6 (show a ∈ Icc _ _ from ⟨(not_le.mp h5).le,h6⟩)
    exact ⟨6, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h7 : a ≤ 247/1000
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left5 right5 (show a ∈ Icc _ _ from ⟨(not_le.mp h6).le,h7⟩)
    exact ⟨5, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  by_cases h8 : a ≤ 3/10
  · have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left4 right4 (show a ∈ Icc _ _ from ⟨(not_le.mp h7).le,h8⟩)
    exact ⟨4, Or.inr ⟨by norm_num, h.1⟩, h.2⟩
  have h9 := ha'
  have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left3 right3 (show a ∈ Icc _ _ from ⟨(not_le.mp h8).le,h9⟩)
  exact ⟨3, Or.inr ⟨by norm_num, h.1⟩, h.2⟩

theorem certified {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    ∃ (b : ℕ) (g : ℝ → ℝ),
      ((b = 0 ∧ a ≤ 1/100) ∨ 3 ≤ b ∧ 1 < 3*a*b/2) ∧
      target a < g a ∧ ContinuousAt g a ∧
      ∀ᶠ γ in 𝓝 a, ∃ x : ℝ, (b = 0 ∨ tilt b γ x) ∧ g γ = rate b γ x := by
  obtain ⟨b,hb,h⟩ := cover ha ha'
  refine ⟨b,curve b,hb,h,?_⟩
  rcases hb with ⟨rfl,ha₀⟩ | ⟨hb,hm⟩
  · refine ⟨?_,Eventually.of_forall (fun y => ⟨root 0 y,Or.inl rfl,rfl⟩)⟩
    unfold curve rate
    simp only [↓reduceIte]
    fun_prop
  · refine ⟨(curve_deriv hb hm ha').continuousAt, ?_⟩
    have hc : ContinuousAt (fun y : ℝ => 3*y*b/2) a := by fun_prop
    filter_upwards [hc.eventually (Ioo_mem_nhds hm (end_lt hb ha'))] with y hy
    exact ⟨root b y,Or.inr (tilt_root' hb hy.1 hy.2),rfl⟩
end
end SpechtRankSeparation.Num
