module
public import SpechtRankSeparation.StrongScheme
/-! Compactness in density only. The entries and the fixed spectral point can
both vary along a hypothetical sequence of unbounded deficits. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

def deficit (e : Entry) (V : ℝ) := 5/72*e.scale - e.gap V

lemma six_under (e : Entry) : ((6*e.J:ℕ):ℝ) ≤ 2*e.J/e.a := by
  rw [le_div_iff₀ e.posa]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left e.a_le (Nat.cast_nonneg (α:=ℝ) e.J)]

lemma six_price {R : Entry → ℝ} (φ : MatrixPoint R) (e : Entry) :
    -(2*e.J/e.a) * binEntropy e.a - 4 - log 25 - log 125 ≤ e.gap (log (R e)) := by
  have hc : e.Credit (log (R e)) (6*e.J) 0 := by
    intro hf
    linarith [(six e.J).lower φ e hf]
  have h := e.apply_credit hc (e.fits_under (six_under e))
  rwa [max_eq_right (six_under e), zero_sub,← neg_mul] at h

lemma j_forced {x : ℕ → Entry} {R : ℕ → Entry → ℝ} (φ : ∀ i, MatrixPoint (R i))
    {a : ℝ} (ha : 0 < a) (ht : Tendsto (fun i => (x i).a) atTop (𝓝 a))
    (hd : Tendsto (fun i => deficit (x i) (log (R i (x i)))) atTop atTop) :
    Tendsto (fun i => (x i).J) atTop atTop := by
  let f := fun y : ℝ => 5/72 * log (1/y) + 2/y * binEntropy y
  have hc : ContinuousAt f a := by
    unfold f
    have : a ≠ 0 := ha.ne'
    have : 1/a ≠ 0 := by positivity
    fun_prop
  apply tendsto_atTop.mpr
  intro n
  have hf := hc.tendsto.comp ht
  let k := |f a| + 1
  have hfk : f a < k := by unfold k; linarith [le_abs_self (f a)]
  filter_upwards [hf.eventually (gt_mem_nhds hfk),
    hd.eventually (eventually_ge_atTop (n*k + (4+log 25+log 125)))] with i hi hdi
  by_contra! hni
  have h' : ((x i).J:ℝ)*f (x i).a < n*k := by
    have hk : 0 < k := by unfold k; positivity
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hi.le (Nat.cast_nonneg _))
      (mul_lt_mul_of_pos_right (by exact_mod_cast hni) hk)
  unfold f at h'
  unfold deficit Entry.scale at hdi
  have hs := six_price (φ i) (x i)
  simp only [div_eq_mul_inv] at hdi hs h'
  linarith

lemma sparse_control {x : ℕ → Entry} {R : ℕ → Entry → ℝ} (φ : ∀ i, MatrixPoint (R i))
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 0)) :
    ∀ᶠ i in atTop, deficit (x i) (log (R i (x i))) ≤ 4+log 25 + log 125 := by
  have hg : Tendsto (fun i => (x i).a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun i => (x i).posa⟩
  have ht := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hg)
  filter_upwards [ha.eventually (gt_mem_nhds (show (0:ℝ) < 1/9 by norm_num)),
    ht.eventually (eventually_ge_atTop 100)] with i hi hlog
  unfold deficit
  rcases Nat.eq_zero_or_pos (x i).J with hj|hj
  · have h := six_price (φ i) (x i)
    simp [Entry.scale,hj] at h ⊢
    linarith
  have hlog' : 100 ≤ log (1/(x i).a) := by rw [one_div]; exact hlog
  have hc := sparse _ (pair_credit (φ i) (x i)) hj hi.le
  have hs : 100*(x i).J ≤ (x i).scale :=
    mul_comm (100:ℝ) ((x i).J:ℝ) ▸ mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg _)
  linarith [Nat.cast_nonneg (α := ℝ) (x i).J]

lemma bulk_control (hL : Rich) {x : ℕ → Entry} {R : ℕ → Entry → ℝ} (φ : ∀ i, MatrixPoint (R i))
    {a : ℝ} (ha₀ : 0 < a) (ha' : a ≤ 1/3)
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hj : Tendsto (fun i => (x i).J) atTop atTop) :
    ∀ᶠ i in atTop, deficit (x i) (log (R i (x i))) ≤ 0 := by
  obtain ⟨γ,L,hγ,hγ',hgain,m,w,hm,hw,hc⟩ := choose_scheme hL ha₀ ha'
  have h₂ := (tendsto_const_nhds (x := (2:ℝ))).div ha ha₀.ne'
  have hf : ∀ᶠ i in atTop, (x i).Fits (m (x i).J) := by
    rcases hγ' with hg|he
    · have hh : 2/γ < 2/a := by gcongr
      filter_upwards [(hm.comp hj).eventually_lt h₂ hh, hj.eventually (eventually_ge_atTop 1)]
        with i hi hji
      apply Entry.fits_under
      have ht := (div_lt_iff₀ (show 0 < ((x i).J:ℝ) by positivity)).mp hi
      rw [Pi.div_apply,div_mul_eq_mul_div] at ht
      exact ht.le
    filter_upwards [hj.eventually hc] with i hi
    rw [hi.2 he]
    exact (x i).fits_under (six_under _)
  have he := (((tendsto_const_nhds (x:=(1:ℝ))).div ha ha₀.ne').log (by positivity)).const_mul (5/72)
  have ht := ((((hw.comp hj).sub (((hm.comp hj).max h₂).mul
      (binEntropy_continuous.continuousAt.tendsto.comp ha))).sub he).sub
      ((natCast_grows.const_div_atTop (4 + log 25 + log 125)).comp hj))
  rw [sub_zero] at ht
  filter_upwards [hf,hj.eventually (eventually_ge_atTop 1), hj.eventually hc,
    ht.eventually (lt_mem_nhds hgain)] with i hi hji hci hgi
  have hprice : (x i).Credit (log (R i (x i))) (m (x i).J) (w (x i).J) := by
    intro hfit
    exact (sub_le_self _ (log_nonneg (by norm_num : (1:ℝ) ≤ 125))).trans
      (hci.1.lower (φ i) (x i) hfit)
  have hh := gain_lower _ hji hprice hi hgi
  unfold deficit Entry.scale
  simp only [Pi.div_apply] at hh
  linarith

theorem uniform_bound_of_rich (hL : Rich) :
    ∃ C : ℝ, ∀ R : Entry → ℝ, MatrixPoint R → ∀ e : Entry,
      5/72 * e.scale - C ≤ e.gap (log (R e)) := by
  by_contra! bad
  choose R φ x hx using fun j : ℕ => bad j
  have hd : Tendsto (fun j => deficit (x j) (log (R j (x j)))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) natCast_grows
    unfold deficit
    linarith [hx j]
  obtain ⟨a,⟨ha,ha'⟩,f,hf,hta⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (x j).a) (fun j => Set.mem_Icc.mpr ⟨(x j).posa.le,(x j).a_le⟩)
  let y := fun i => x (f i)
  have ht : Tendsto (fun i => (y i).a) atTop (𝓝 a) := hta
  have hh : Tendsto (fun i => deficit (y i) (log (R (f i) (y i)))) atTop atTop :=
    hd.comp hf.tendsto_atTop
  rcases ha.eq_or_lt with he|ha
  · subst a
    obtain ⟨i,h₁,h₂⟩ := ((sparse_control (fun i => φ (f i)) ht).and
      (hh.eventually (eventually_ge_atTop (5+log 25+log 125)))).exists
    linarith
  have hj := j_forced (fun i => φ (f i)) ha ht hh
  obtain ⟨i,h₁,h₂⟩ := ((bulk_control hL (fun i => φ (f i)) ha ha' ht hj).and
      (hh.eventually (eventually_ge_atTop 1))).exists
  linarith
end SpechtRankSeparation.Strong
