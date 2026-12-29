module
public import SpechtRankSeparation.StrongPlan
/-! All densities. At 1/3 there is an exact six-points-per-unit restriction. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

lemma six (j : ℕ) : Supply (6*j) j (-log 125) := by
  have hd : 0 < Active.blockCount 1 0 0 := by
    exact_mod_cast count_pos (b:=1) (r:=0) (l:=0) le_rfl le_rfl le_rfl
  have h := assigned_price (K:=0) (r:=0) (by decide : 4*0 ≤ 2*0*1)
    (Vacant.full 0) (by decide) (by decide) hd
  simpa using h.pad (J:=j) (by simp)

lemma pair_scheme {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1/9) : Scheme γ (curve 0 γ) := by
  unfold Scheme curve rate
  simp only [↓reduceIte]
  apply pair_family _ hg hg'
  intro u j hj hu
  have hd := d_pos hj hu
  refine ⟨⟨Unit,Fin (d u j),Unit,inferInstance,inferInstance,inferInstance,
    pair_active hj (by omega), by simp, by simpa, by simp,?_⟩,by intro; linarith⟩
  simp only [Fintype.card_fin,Fintype.card_unit,Nat.cast_one, log_one]
  linarith [pair_dim hj hu]

lemma scheme (hL : Rich) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    ∃ b, target a < curve b a ∧ ContinuousAt (curve b) a ∧
      ∀ᶠ γ in 𝓝 a, 0 < γ → γ ≤ 1/3 → Scheme γ (curve b γ) := by
  obtain ⟨b,hb,hc⟩ := cover ha ha'
  refine ⟨b,hc,curve_cont ha' hb,?_⟩
  rcases hb with ⟨rfl,h⟩ | ⟨hb,hm⟩
  · filter_upwards [gt_mem_nhds (show a < 1/9 by linarith)] with γ hγ hg _ using pair_scheme hg hγ
  have ht : ContinuousAt (fun y : ℝ => 3*y*b/2) a := by fun_prop
  filter_upwards [ht.eventually (lt_mem_nhds hm)] with γ hγ hg hg' using block_scheme hL hb hg hg' hγ

theorem endpoint_of_rich (hL : Rich) :
    ∀ᶠ j : ℕ in atTop, Supply (6*j) j (6*j*(binEntropy (1/3) + 5/432 * log 3)) := by
  obtain ⟨b,hb,_,he⟩ := scheme hL (show (0:ℝ) < 1/3 by norm_num) le_rfl
  obtain ⟨m,w,_,hw,hc⟩ := he.self_of_nhds (by norm_num) le_rfl
  have hh : 6*(binEntropy (1/3) + 5/432 * log 3) < 2/(1/3)*curve b (1/3) := by
    unfold target at hb
    norm_num at hb ⊢
    linarith
  filter_upwards [hw.eventually (lt_mem_nhds hh),hc,eventually_ge_atTop 1] with j hj hp hj'
  rw [← hp.2 rfl]
  refine hp.1.weaken ?_
  have hh' := (lt_div_iff₀ (show 0 < (j:ℝ) by positivity)).mp hj
  linarith

lemma choose_scheme (hL : Rich) {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    ∃ γ L, 0 < γ ∧ (a < γ ∨ γ = 1/3) ∧ 0 < Gain a γ L (5/72 * log (1/a)) ∧ Scheme γ L := by
  obtain ⟨b,hb,hg,he⟩ := scheme hL ha ha'
  have hc : ContinuousAt (fun γ => Gain a γ (curve b γ) (5/72 * log (1/a))) a := by
    unfold Gain
    have : a ≠ 0 := ha.ne'
    fun_prop
  have hp : 0 < Gain a a (curve b a) (5/72 * log (1/a)) := by
    rw [Gain,max_self]
    unfold target at hb
    field_simp
    linarith
  rcases ha'.eq_or_lt with heq | hlt
  · exact ⟨a,curve b a,ha,Or.inr heq,hp,he.self_of_nhds ha ha'⟩
  have hu : ∀ᶠ γ in 𝓝[>] a, a < γ ∧ γ < 1/3 :=
    by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt)]
         with γ h₁ h₂ using ⟨h₁,h₂⟩
  obtain ⟨γ,⟨hγ,hγ'⟩,hgain,hpl⟩ :=
    (hu.and (((hc.eventually (lt_mem_nhds hp)).and he).filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨γ,curve b γ,ha.trans hγ,Or.inl hγ,hgain,hpl (ha.trans hγ) hγ'.le⟩

end SpechtRankSeparation.Strong
