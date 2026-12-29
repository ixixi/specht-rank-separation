module

public import SpechtRankSeparation.Block
public import SpechtRankSeparation.Active

/-! From finite allocations to asymptotic prices with controlled pool size. -/
@[expose] public section
noncomputable section
open Filter Topology Real

namespace SpechtRankSeparation

def Family (Q : ℕ → ℕ → ℝ → Prop) (γ L : ℝ) : Prop :=
  ∃ (m : ℕ → ℕ) (w : ℕ → ℝ),
    Tendsto (fun j => (m j : ℝ) / j) atTop (𝓝 (2 / γ)) ∧
    Tendsto (fun j => w j / j) atTop (𝓝 (2 / γ * L)) ∧
    ∀ᶠ j in atTop, Q (m j) j (w j)

def Plan (V : Entry → ℝ) := Family (fun m j w => ∀ e : Entry, e.J = j → e.Credit (V e) m w)

theorem log_nat_small :
    Tendsto (fun j : ℕ => log j / j) atTop (𝓝 0) :=
  Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop

theorem natCast_grows : Tendsto (fun j : ℕ => (j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop

theorem pair_family {Q : ℕ → ℕ → ℝ → Prop}
    (h : ∀ u j : ℕ, 1 ≤ j → 3*j ≤ u →
      Q (3*u) j (9/4 * (u * binEntropy ((j:ℝ)/u) - log j / 2 - 3)))
    {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 9) :
    Family Q γ (3/4 * binEntropy (3*γ/2)) := by
  let k₀ := 2/(3*γ)
  let u : ℕ → ℕ := fun j => ⌊k₀ * j⌋₊
  have hl : 3 < k₀ := by unfold k₀; rw [lt_div_iff₀ (by positivity)]; linarith
  have hlp : 0 < k₀ := by linarith
  have hu : Tendsto (fun j : ℕ => (u j:ℝ)/j) atTop (𝓝 k₀) :=
    (tendsto_nat_floor_mul_div_atTop hlp.le).comp natCast_grows
  refine ⟨fun j => 3*u j, fun j => 9/4 *
    (u j * binEntropy ((j:ℝ)/(u j)) - log j / 2 - 3), ?_, ?_, ?_⟩
  · rw [show 2/γ = 3*k₀ by unfold k₀; ring]
    simpa [mul_div_assoc] using hu.const_mul 3
  · have hh := binEntropy_continuous.continuousAt.tendsto.comp (hu.inv₀ hlp.ne')
    have hh' : Tendsto (fun j : ℕ => binEntropy ((j:ℝ)/(u j))) atTop (𝓝 (binEntropy (3*γ/2))) := by
      rw [show 3*γ/2 = k₀⁻¹ by simp [k₀]]
      simpa [Function.comp_def] using hh
    have hw := (((hu.mul hh').sub (log_nat_small.div_const 2)).sub
      (natCast_grows.const_div_atTop 3)).const_mul (9/4)
    rw [show 2/γ * (3/4 * binEntropy (3*γ/2)) =
        9/4 * (k₀ * binEntropy (3*γ/2) - 0/2 - 0) by unfold k₀; ring]
    apply hw.congr'
    filter_upwards with j
    ring
  · filter_upwards [eventually_ge_atTop 1, hu.eventually (lt_mem_nhds hl)] with j hj hju
    have hj' : 0 < (j:ℝ) := by positivity
    have hu' : 3*j ≤ u j := by exact_mod_cast ((lt_div_iff₀ hj').mp hju).le
    exact h _ _ hj hu'

theorem pair_plan {V : Entry → ℝ} (h : ∀ e, PairCredit e (V e))
    {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1 / 9) :
    Plan V γ (3/4 * binEntropy (3*γ/2)) := by
  unfold Plan
  refine pair_family ?_ hg hg'
  intro u j hj hu e he
  subst j
  intro hf
  linarith [h e u hj hu hf, pair_dim hj hu]

namespace Active

theorem central_binomial :
    Tendsto (fun l : ℕ => log ((2*l).choose l) / l) atTop (𝓝 (2 * log 2)) := by
  have hl := ((tendsto_const_nhds (x := 2*log 2)).sub (log_nat_small.div_const 2)).sub
    (natCast_grows.const_div_atTop 2)
  have hu := ((tendsto_const_nhds (x := 2*log 2)).sub (log_nat_small.div_const 2)).add
    (natCast_grows.const_div_atTop 2)
  simp only [zero_div, sub_zero, add_zero] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [eventually_ge_atTop 1] with l hl'
    have hp : 0 < (l:ℝ) := by positivity
    have h := log_choose_bounds (n := 2*l) (r := l) le_rfl
    rw [Nat.cast_mul, Nat.cast_ofNat, show (l:ℝ)/(2*l) = 2⁻¹ by field_simp,
      binEntropy_two_inv] at h
    field_simp
    linarith

variable {μ : ℝ}

theorem R_ratio (hm : 1 ≤ μ) : Tendsto (fun l : ℕ => (R μ l:ℝ)/l) atTop (𝓝 μ) :=
  (tendsto_nat_floor_mul_div_atTop (show 0 ≤ μ by linarith)).comp natCast_grows

theorem J_ratio (hm : 1 ≤ μ) :
    Tendsto (fun l : ℕ => (J μ l:ℝ)/(l:ℝ)^2) atTop (𝓝 (4*μ)) := by
  apply ((R_ratio hm).const_mul 4).congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hp : 0 < (l:ℝ) := by positivity
  simp only [J, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

theorem next_J_ratio (hm : 1 ≤ μ) :
    Tendsto (fun l : ℕ => (J μ (l+1):ℝ)/(l:ℝ)^2) atTop (𝓝 (4*μ)) := by
  have h₁ := (J_ratio hm).comp (tendsto_add_atTop_nat 1)
  have h₂ := ((natCast_grows.const_div_atTop 1).const_add 1).pow 2
  have h := h₁.mul h₂
  simp only [add_zero, one_pow, mul_one] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hp : 0 < (l:ℝ) := by positivity
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  field_simp

theorem round_limits (hm : 1 ≤ μ) {l : ℕ → ℕ}
    (h : ∀ j, J μ (l j) ≤ j ∧ j < J μ (l j+1)) :
    Tendsto l atTop atTop ∧
    Tendsto (fun j : ℕ => (j:ℝ)/(l j:ℝ)^2) atTop (𝓝 (4*μ)) := by
  have hl : Tendsto l atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [eventually_ge_atTop (J μ b)] with j hj
    by_contra! hsmall
    have hp : 0 ≤ μ := by linarith
    have hle : J μ (l j + 1) ≤ J μ b := by
      unfold J R
      have hle : l j + 1 ≤ b := by omega
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hle)
        (Nat.floor_mono (mul_le_mul_of_nonneg_left (by exact_mod_cast hle) hp))
    exact (not_lt_of_ge (hle.trans hj)) (h j).2
  refine ⟨hl, tendsto_of_tendsto_of_tendsto_of_le_of_le
    ((J_ratio hm).comp hl) ((next_J_ratio hm).comp hl) ?_ ?_⟩
  · exact fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr (h j).1) (by positivity)
  · exact fun j => div_le_div_of_nonneg_right (Nat.cast_le.mpr (h j).2.le) (by positivity)

theorem padded_ratio (b : ℕ) (hm : 1 ≤ μ) {l : ℕ → ℕ}
    (h : ∀ j, J μ (l j) ≤ j ∧ j < J μ (l j+1)) :
    Tendsto (fun j => (padded b μ (l j) j:ℝ)/j) atTop (𝓝 (12*b/(4*μ))) := by
  obtain ⟨hl, hj⟩ := round_limits hm h
  have hp : 0 < μ := by linarith
  have hr := ((R_ratio hm).div_atTop natCast_grows).comp hl
  have ht := ((hr.const_mul 6).const_add (12*(b:ℝ))).add
    ((hj.sub ((J_ratio hm).comp hl)).const_mul 6)
  have hlim := ht.div hj (by positivity)
  simp only [mul_zero, sub_self, add_zero] at hlim
  apply hlim.congr'
  filter_upwards [hl.eventually (eventually_ge_atTop 1)] with j hlj
  have hlp : 0 < (l j:ℝ) := by positivity
  simp only [Function.comp_def, Pi.div_apply, padded, points, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_pow, Nat.cast_sub (h j).1]
  field_simp

end Active
end SpechtRankSeparation
