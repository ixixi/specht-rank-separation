module
public import SpechtRankSeparation.StrongMain
public import SpechtRankSeparation.BlockStandalone
/-! The isolated tensor and the full lower limit before the numerical comparison. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

def Valid (b : ℕ) (γ : ℝ) := (b = 0 ∧ γ < 1/9) ∨ (3 ≤ b ∧ 1 < 3*γ*b/2)

theorem valid_scheme {b : ℕ} {γ : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1/3) (hb : Valid b γ) :
    Scheme γ (curve b γ) := by
  rcases hb with ⟨rfl,h⟩|⟨hb,h⟩
  · exact pair_scheme hg h
  exact block_scheme rich hb hg hg' h

theorem isolated {R : Entry → ℝ} (φ : MatrixPoint R) (hm : ArrayMonotone φ)
    {γ : ℝ} {b : ℕ} (hg : 0 < γ) (hg' : γ ≤ 1/3) (hb : Valid b γ) :
    Family (fun n j w => Isolated φ n j w ∧ (γ = 1/3 → n = 6*j)) γ (curve b γ) := by
  obtain ⟨n,w,hn,hw,he⟩ := valid_scheme hg hg' hb
  refine ⟨n,w,hn,hw,?_⟩
  filter_upwards [he] with j hj
  obtain ⟨⟨L,W,I,hL,hW,hI,h,hl,hw,hi,hpr⟩,hez⟩ := hj
  exact ⟨active_value φ hm h hl hw hi
    ((sub_le_self _ (log_nonneg (by norm_num : (1:ℝ) ≤ 125))).trans hpr),hez⟩

theorem bulk_lower {x : ℕ → Entry} {R : ℕ → Entry → ℝ} (φ : ∀ i, MatrixPoint (R i))
    {a : ℝ} (ha₀ : 0 < a) (ha' : a ≤ 1/3) {b : ℕ} (hb : Valid b a)
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hj : Tendsto (fun i => (x i).J) atTop atTop)
    {v : ℝ} (hv : v < 2/a*(curve b a - binEntropy a)) :
    ∀ᶠ i in atTop, v*(x i).J ≤ (x i).gap (log (R i (x i))) := by
  have hgc : ContinuousAt (curve b) a := by
    rcases hb with ⟨rfl,h⟩|⟨hb,h⟩
    · unfold curve rate
      simp only [↓reduceIte]
      fun_prop
    exact (curve_deriv hb h ha').continuousAt
  have hev : ∀ᶠ γ in 𝓝 a, Valid b γ := by
    rcases hb with ⟨rfl,h⟩|⟨hb,h⟩
    · filter_upwards [gt_mem_nhds h] with γ hγ using Or.inl ⟨rfl,hγ⟩
    have ht : ContinuousAt (fun y : ℝ => 3*y*b/2) a := by fun_prop
    filter_upwards [ht.eventually (lt_mem_nhds h)] with γ hγ using Or.inr ⟨hb,hγ⟩
  have hc : ContinuousAt (fun γ => Gain a γ (curve b γ) v) a := by
    unfold Gain
    have : a ≠ 0 := ha₀.ne'
    fun_prop
  have hp : 0 < Gain a a (curve b a) v := by rw [Gain,max_self];linarith
  have hsel : ∃ γ, 0 < γ ∧ (a < γ ∨ γ = 1/3) ∧ 0 < Gain a γ (curve b γ) v ∧
      Scheme γ (curve b γ) := by
    rcases ha'.eq_or_lt with heq|hlt
    · exact ⟨a,ha₀,Or.inr heq,hp,valid_scheme ha₀ ha' hb⟩
    have hu : ∀ᶠ γ in 𝓝[>] a, a < γ ∧ γ < 1/3 :=
      by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
           with γ h₁ h₂ using ⟨h₁,h₂⟩
    obtain ⟨γ,⟨hγ,hγ'⟩,hgain,hpl⟩ :=
      (hu.and (((hc.eventually (lt_mem_nhds hp)).and hev).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨γ,ha₀.trans hγ,Or.inl hγ,hgain,valid_scheme (ha₀.trans hγ) hγ'.le hpl⟩
  obtain ⟨γ,hγ,hγ',hgain,m,w,hm,hw,he⟩ := hsel
  have h₂ := (tendsto_const_nhds (x := (2:ℝ))).div ha ha₀.ne'
  have hf : ∀ᶠ i in atTop, (x i).Fits (m (x i).J) := by
    rcases hγ' with hg|hee
    · have hh : 2/γ < 2/a := by gcongr
      filter_upwards [(hm.comp hj).eventually_lt h₂ hh, hj.eventually (eventually_ge_atTop 1)]
        with i hi hji
      apply Entry.fits_under
      have ht := (div_lt_iff₀ (show 0 < ((x i).J:ℝ) by positivity)).mp hi
      rw [Pi.div_apply,div_mul_eq_mul_div] at ht
      exact ht.le
    filter_upwards [hj.eventually he] with i hi
    rw [hi.2 hee]
    exact (x i).fits_under (six_under _)
  have ht := ((((hw.comp hj).sub (((hm.comp hj).max h₂).mul
      (binEntropy_continuous.continuousAt.tendsto.comp ha))).sub_const v).sub
      ((natCast_grows.const_div_atTop (4 + log 25 + log 125)).comp hj))
  rw [sub_zero] at ht
  filter_upwards [hf,hj.eventually (eventually_ge_atTop 1), hj.eventually he,
    ht.eventually (lt_mem_nhds hgain)] with i hi hji hci hgi
  have hprice : (x i).Credit (log (R i (x i))) (m (x i).J) (w (x i).J) := by
    intro hfit
    exact (sub_le_self _ (log_nonneg (by norm_num : (1:ℝ) ≤ 125))).trans
      (hci.1.lower (φ i) (x i) hfit)
  exact gain_lower _ hji hprice hi hgi

end SpechtRankSeparation.Strong
