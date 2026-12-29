module

public import SpechtRankSeparation.BlockRate

/-! Assembly of the lower bound. The second compact coordinate is q = 2J/N.
For positive limiting a = t/N the conventional coordinate 2J/t tends to q/a. -/
@[expose] public section
noncomputable section
open Real Filter Topology

namespace SpechtRankSeparation

def Room (a q γ : ℝ) : Prop := q/γ < 1 ∧ 20*(a-q) < 7*(1-q/γ)

def Gain (a γ L E : ℝ) := 2/γ * L - max (2/γ) (2/a) * binEntropy a - E

theorem gain_pos {a L : ℝ} (ha : 0 < a) (h : Num.target a < L) :
    0 < Gain a a L (log (1/a)/17) := by
  rw [Gain, max_self]
  unfold Num.target at h
  field_simp
  linarith

theorem select_density {V : Entry → ℝ} {g : ℝ → ℝ} {E : ℝ}
    {a q : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (hq : q ≤ a) (hq' : q < 1/3)
    (hgc : ContinuousAt g a) (hev : ∀ᶠ γ in 𝓝 a, 0 < γ → γ < 1/3 → Plan V γ (g γ))
    (hg : 0 < Gain a a (g a) E) :
    ∃ γ L, 0 < γ ∧ γ < 1/3 ∧ Room a q γ ∧ 0 < Gain a γ L E ∧ Plan V γ L := by
  have hc : ContinuousAt (fun γ => Gain a γ (g γ) E) a := by
    unfold Gain
    have : a ≠ 0 := ha.ne'
    fun_prop
  have hgood : ∀ᶠ γ in 𝓝 a, 0 < γ ∧ 0 < Gain a γ (g γ) E ∧ (γ < 1/3 → Plan V γ (g γ)) := by
    filter_upwards [lt_mem_nhds ha, hc.eventually (lt_mem_nhds hg), hev]
      with γ hγ hgain hpl using ⟨hγ,hgain,hpl hγ⟩
  by_cases haa : a < 1/3
  · have hu : ∀ᶠ γ in 𝓝[>] a, a < γ ∧ γ < 1/3 :=
      by filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds haa)] with γ h₁ h₂ using ⟨h₁,h₂⟩
    obtain ⟨γ,⟨hγ,hγ'⟩,hγp,hgain,hpl⟩ :=
      (hu.and (hgood.filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨γ,g γ,hγp,hγ',⟨(div_lt_one hγp).mpr (hq.trans_lt hγ),?_⟩,hgain,hpl hγ'⟩
    have hh : 20*γ*(a-q) ≤ 7*(a-q) := by nlinarith
    field_simp
    linarith
  · have heq : a = 1/3 := by linarith
    have hq₀ : q/a < 1 := (div_lt_one ha).mpr (by linarith)
    have hslack : 20*(a-q) < 7*(1-q/a) := by rw [heq]; linarith
    have h₁ : ContinuousAt (fun γ => q/γ) a := continuousAt_const.div continuousAt_id ha.ne'
    have h₂ : ContinuousAt (fun γ => 7*(1-q/γ)) a := by fun_prop
    have hu : ∀ᶠ γ in 𝓝[<] a, γ < a := self_mem_nhdsWithin
    obtain ⟨γ,hγ,⟨hγp,hgain,hpl⟩,hroom₁,hroom₂⟩ := (hu.and
      ((hgood.and ((h₁.eventually (gt_mem_nhds hq₀)).and
        (h₂.eventually (lt_mem_nhds hslack)))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨γ,g γ,hγp,hγ.trans_le ha',⟨hroom₁,hroom₂⟩,hgain,hpl (hγ.trans_le ha')⟩

theorem fits_of_fraction (e : Entry) {m : ℕ} (hm : (m:ℝ)/e.N < 1)
    (hf : 20*(e.a-e.q) < 7*(1-(m:ℝ)/e.N)) : e.Fits m := by
  have hle : m ≤ e.N := by exact_mod_cast ((div_lt_one e.posN).mp hm).le
  have hp := e.posN
  rw [Entry.a, Entry.q] at hf
  field_simp at hf
  refine ⟨hle, ?_⟩
  have hr : 20*((e.t-2*e.J:ℕ):ℝ) ≤ 7*((e.N-m:ℕ):ℝ) := by
    rw [Nat.cast_sub e.hj, Nat.cast_sub hle]
    push_cast
    linarith
  exact_mod_cast hr

theorem eventually_fits {x : ℕ → Entry} {a q γ : ℝ}
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hq : Tendsto (fun i => (x i).q) atTop (𝓝 q))
    (hj : Tendsto (fun i => (x i).J) atTop atTop)
    (hr : Room a q γ) {m : ℕ → ℕ} (hm : Tendsto (fun j => (m j:ℝ)/j) atTop (𝓝 (2/γ))) :
    ∀ᶠ i in atTop, (x i).Fits (m (x i).J) := by
  have hu : Tendsto (fun i => (m (x i).J:ℝ)/(x i).N) atTop (𝓝 (q/γ)) := by
    rw [show q/γ = (2/γ)*(q/2) by ring]
    apply ((hm.comp hj).mul (hq.div_const 2)).congr'
    filter_upwards [hj.eventually (eventually_ge_atTop 1)] with i hi
    have hp : (0:ℝ) < (x i).J := by positivity
    simp only [Function.comp_def, Entry.q]
    field_simp
  have hh := ((ha.sub hq).const_mul 20).eventually_lt ((hu.const_sub 1).const_mul 7) hr.2
  filter_upwards [hu.eventually (gt_mem_nhds hr.1), hh] with i h₁ h₂ using fits_of_fraction _ h₁ h₂

theorem gain_lower (e : Entry) {V w E : ℝ} {m : ℕ}
    (hj : 1 ≤ e.J) (h : e.Credit V m w) (hf : e.Fits m)
    (hg : 0 < w / e.J - max ((m:ℝ)/e.J) (2/e.a) * binEntropy e.a -
      E - (4+log 25 + log 125)/e.J) : E*e.J ≤ e.gap V := by
  have hp : (0:ℝ) < e.J := by positivity
  have hmax : max (m:ℝ) (2*e.J/e.a) =
      max ((m:ℝ)/e.J) (2/e.a) * e.J := by
    rw [max_mul_of_nonneg _ _ hp.le, div_mul_cancel₀ _ hp.ne', div_mul_eq_mul_div]
  have he := e.apply_credit h hf
  rw [hmax] at he
  have hh := mul_pos hg hp
  rw [sub_mul, div_mul_cancel₀ _ hp.ne', sub_mul, sub_mul, div_mul_cancel₀ _ hp.ne'] at hh
  linarith

theorem bulk_lower {V : Entry → ℝ} {g E : ℝ → ℝ}
    {x : ℕ → Entry} {a q : ℝ} (ha₀ : 0 < a) (ha' : a ≤ 1/3) (hqa : q ≤ a) (hq' : q < 1/3)
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hq : Tendsto (fun i => (x i).q) atTop (𝓝 q))
    (hj : Tendsto (fun i => (x i).J) atTop atTop)
    (hgc : ContinuousAt g a) (hev : ∀ᶠ γ in 𝓝 a, 0 < γ → γ < 1/3 → Plan V γ (g γ))
    (he : ContinuousAt E a) (hg : 0 < Gain a a (g a) (E a)) :
    ∀ᶠ i in atTop, E (x i).a * (x i).J ≤ (x i).gap (V (x i)) := by
  obtain ⟨γ,L,_,_,hr,hgain,m,w,hm,hw,hc⟩ := select_density ha₀ ha' hqa hq' hgc hev hg
  have hf := eventually_fits ha hq hj hr hm
  have h₂ := (tendsto_const_nhds (x := (2:ℝ))).div ha ha₀.ne'
  have ht := ((((hw.comp hj).sub (((hm.comp hj).max h₂).mul
      (binEntropy_continuous.continuousAt.tendsto.comp ha))).sub (he.tendsto.comp ha)).sub
      ((natCast_grows.const_div_atTop (4 + log 25 + log 125)).comp hj))
  rw [sub_zero] at ht
  filter_upwards [hf,hj.eventually (eventually_ge_atTop 1), hj.eventually hc,
    ht.eventually (lt_mem_nhds hgain)] with i hi hji hci hgi
  exact gain_lower _ hji (hci (x i) rfl) hi hgi

/-- Lower limit, expressed by eventual bounds for all strict lower tests. -/
theorem bulk {V : Entry → ℝ} {g : ℝ → ℝ}
    {x : ℕ → Entry} {a q : ℝ} (ha₀ : 0 < a) (ha' : a ≤ 1/3) (hqa : q ≤ a) (hq' : q < 1/3)
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hq : Tendsto (fun i => (x i).q) atTop (𝓝 q))
    (hj : Tendsto (fun i => (x i).J) atTop atTop)
    (hgc : ContinuousAt g a) (hev : ∀ᶠ γ in 𝓝 a, 0 < γ → γ < 1/3 → Plan V γ (g γ))
    (z : ℝ) (hz : z < 2/a * (g a - binEntropy a)) :
    ∀ᶠ i in atTop, z ≤ (x i).gap (V (x i)) / (x i).J := by
  have hg : 0 < Gain a a (g a) z := by
    rw [Gain,max_self]
    linarith
  filter_upwards [bulk_lower ha₀ ha' hqa hq' ha hq hj hgc hev
    (continuousAt_const (y:=z)) hg, hj.eventually (eventually_ge_atTop 1)] with i hi hji
  exact (le_div_iff₀ (show (0:ℝ)<(x i).J by positivity)).mpr hi

theorem interior {V : Entry → ℝ} (hlaw : Active.LatticeLocalLimit)
    (hp : ∀ e, PairCredit e (V e)) (hb : ∀ e, Active.BlockCredit e (V e))
    {x : ℕ → Entry} {a q : ℝ} (ha₀ : 0 < a) (ha' : a ≤ 1/3) (hqa : q ≤ a) (hq' : q < 1/3)
    (ha : Tendsto (fun i => (x i).a) atTop (𝓝 a)) (hq : Tendsto (fun i => (x i).q) atTop (𝓝 q))
    (hj : Tendsto (fun i => (x i).J) atTop atTop) :
    ∀ᶠ i in atTop, (x i).deficit (V (x i)) ≤ 0 := by
  obtain ⟨g,hg,hgc,hev⟩ := Active.local_plan hlaw hp hb ha₀ ha'
  have he : ContinuousAt (fun t : ℝ => log (1/t)/17) a := by
    have h₁ : a ≠ 0 := ha₀.ne'
    have h₂ : 1/a ≠ 0 := by positivity
    fun_prop
  filter_upwards [bulk_lower ha₀ ha' hqa hq' ha hq hj hgc hev he (gain_pos ha₀ hg)] with i hi
  unfold Entry.deficit Entry.scale
  linarith

/-- The quantitative boundary estimate can use a different spectral point.
All entries of each given J use the same error function. -/
def Boundary (V : Entry → ℝ) : Prop :=
  ∃ f : ℕ → ℝ, Tendsto (fun j => f j / j) atTop (𝓝 0) ∧
    ∀ e : Entry, 1 ≤ e.J → 6*e.J*log 2 - f e.J ≤ V e

theorem corner_step (e : Entry) {V f : ℝ} (hv : 6*e.J*log 2 - f ≤ V) (hj : 1 ≤ e.J)
    (h : binEntropy e.a <
      e.q/2 * (6*log 2 - f/e.J - log (1/e.a)/17)) : e.deficit V ≤ 0 := by
  have hp : 0 < (e.J:ℝ) := by positivity
  have hn := e.posN
  have hh := mul_lt_mul_of_pos_left h hn
  rw [Entry.q,
    ← mul_assoc, show (e.N:ℝ) * (2*e.J / e.N / 2) = e.J by field_simp,
    mul_sub, mul_sub, mul_div_cancel₀ _ hp.ne'] at hh
  unfold Entry.deficit Entry.gap Entry.scale
  linarith [e.dim_entropy]

theorem corner_case {V : Entry → ℝ} (hv : Boundary V)
    {x : ℕ → Entry} (ha : Tendsto (fun i => (x i).a) atTop (𝓝 (1/3)))
    (hq : Tendsto (fun i => (x i).q) atTop (𝓝 (1/3)))
    (hj : Tendsto (fun i => (x i).J) atTop atTop) :
    ∀ᶠ i in atTop, (x i).deficit (V (x i)) ≤ 0 := by
  obtain ⟨f,hf,hv⟩ := hv
  have h₁ := binEntropy_continuous.continuousAt.tendsto.comp ha
  have h₂ := (hq.div_const 2).mul (((hf.comp hj).const_sub (6*log 2)).sub
    ((((tendsto_const_nhds (x := (1:ℝ))).div ha (by norm_num)).log (by norm_num)).div_const 17))
  have hcorner := Num.corner
  unfold Num.target at hcorner
  filter_upwards [hj.eventually (eventually_ge_atTop 1),
    h₁.eventually_lt h₂ (by linarith)] with i hi hh
  exact corner_step _ (hv _ hi) hi hh

theorem sparse_case {V : Entry → ℝ} (hp : ∀ e, PairCredit e (V e))
    {x : ℕ → Entry} (ha : Tendsto (fun i => (x i).a) atTop (𝓝 0))
    (hs : Tendsto (fun i => (x i).scale) atTop atTop) :
    ∀ᶠ i in atTop, (x i).deficit (V (x i)) ≤ 4+log 25 + log 125 := by
  have hg : Tendsto (fun i => (x i).a) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha, Eventually.of_forall fun i => (x i).posa⟩
  have ht := tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero.comp hg)
  filter_upwards [ha.eventually (gt_mem_nhds (show (0:ℝ) < 1/9 by norm_num)),
    ht.eventually (eventually_ge_atTop 100),hs.eventually (eventually_ge_atTop 1)]
    with i hi hlog hsc
  have hlog' : 100 ≤ log (1/(x i).a) := by rw [one_div]; exact hlog
  have hj : 1 ≤ (x i).J := by
    by_contra! hj
    have : (x i).J = 0 := by omega
    norm_num [Entry.scale, this] at hsc
  have hc := sparse _ (hp (x i)) hj hi.le
  have hs' : 100*(x i).J ≤ (x i).scale := by
    unfold Entry.scale
    nlinarith [mul_le_mul_of_nonneg_left hlog' (Nat.cast_nonneg (α := ℝ) (x i).J)]
  unfold Entry.deficit
  linarith [Nat.cast_nonneg (α := ℝ) (x i).J]

theorem j_grows {x : ℕ → Entry} {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3)
    (ht : Tendsto (fun i => (x i).a) atTop (𝓝 a))
    (hs : Tendsto (fun i => (x i).scale) atTop atTop) :
    Tendsto (fun i => (x i).J) atTop atTop := by
  have h : 0 < log (1/a) := log_pos ((one_lt_div ha).mpr (by linarith))
  have hl := ((tendsto_const_nhds (x := (1:ℝ))).div ht ha.ne').log (by positivity)
  apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
  apply (hs.atTop_mul_pos (inv_pos.mpr h) (hl.inv₀ h.ne')).congr'
  filter_upwards [hl.eventually (lt_mem_nhds h)] with i hi
  exact mul_inv_cancel_right₀ hi.ne' _

/-- Compactness yields a single additive constant before all entries and
coefficient vectors. No uniform rate of convergence of the local plans is assumed. -/
theorem uniform_bound {V : Entry → ℝ} (hlaw : Active.LatticeLocalLimit)
    (hflat : ∀ e : Entry, 0 ≤ e.gap (V e)) (hp : ∀ e, PairCredit e (V e))
    (hb : ∀ e, Active.BlockCredit e (V e)) (hv : Boundary V) :
    ∃ C : ℝ, ∀ e : Entry, e.scale/17 - C ≤ e.gap (V e) := by
  by_contra! bad
  choose y hy using fun j : ℕ => bad j
  have hd : Tendsto (fun j => (y j).deficit (V (y j))) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) natCast_grows
    unfold Entry.deficit
    linarith [hy j]
  have hs : Tendsto (fun j => (y j).scale) atTop atTop := by
    refine tendsto_atTop_mono (fun j => ?_) (hd.const_mul_atTop (show (0:ℝ)<17 by norm_num))
    unfold Entry.deficit
    linarith [hflat (y j)]
  obtain ⟨a,⟨ha,ha'⟩,f,hf,hta⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (y j).a) (fun j => Set.mem_Icc.mpr ⟨(y j).posa.le,(y j).a_le⟩)
  obtain ⟨q,⟨_,hq⟩,g,hg,htq⟩ := isCompact_Icc.tendsto_subseq
    (x := fun j => (y (f j)).q) (fun j => Set.mem_Icc.mpr ⟨(y (f j)).q_nonneg,
      (y (f j)).q_le.trans (y (f j)).a_le⟩)
  let x : ℕ → Entry := fun i => y (f (g i))
  have hsub := hf.tendsto_atTop.comp hg.tendsto_atTop
  have h₁ : Tendsto (fun i => (x i).a) atTop (𝓝 a) := hta.comp hg.tendsto_atTop
  have h₂ : Tendsto (fun i => (x i).q) atTop (𝓝 q) := htq
  have h₃ : Tendsto (fun i => (x i).scale) atTop atTop := hs.comp hsub
  have h₄ : Tendsto (fun i => (x i).deficit (V (x i))) atTop atTop := hd.comp hsub
  rcases ha.eq_or_lt with h0|ha
  · subst a
    obtain ⟨i,h₅,h₆⟩ := ((sparse_case hp h₁ h₃).and
      (h₄.eventually (eventually_ge_atTop (5 + log 25 + log 125)))).exists
    linarith
  have hj := j_grows ha ha' h₁ h₃
  have hqa := le_of_tendsto_of_tendsto h₂ h₁ (Eventually.of_forall fun i => (x i).q_le)
  have hno : ∀ᶠ i in atTop, (x i).deficit (V (x i)) ≤ 0 := by
    rcases hq.eq_or_lt with heq | hlt
    · have heq' : a = 1/3 := by linarith
      rw [heq'] at h₁
      rw [heq] at h₂
      exact corner_case hv h₁ h₂ hj
    exact interior hlaw hp hb ha ha' hqa hlt h₁ h₂ hj
  obtain ⟨i,h₅,h₆⟩ := (hno.and (h₄.eventually (eventually_ge_atTop 1))).exists
  linarith

end SpechtRankSeparation
