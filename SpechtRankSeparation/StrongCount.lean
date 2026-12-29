module
public import SpechtRankSeparation.StrongToeplitz
public import SpechtRankSeparation.StrongTilt
/-! Finite coefficient bounds without a local limit theorem. -/
@[expose] public section
noncomputable section
open Finset Real Filter Topology
namespace SpechtRankSeparation.Strong
open Active Num

def cost (b : ℕ) (μ x : ℝ) := log ((1+x)^b-1) - μ*log x

theorem cost_deriv {b : ℕ} {μ z : ℝ} (hb : 1 ≤ b) (hz : 0 < z) :
    HasDerivAt (cost b μ) ((mean b z-μ)/z) z := by
  have h := ((((hasDerivAt_id' z).const_add 1).pow b).sub_const 1).log (poly_pos hb hz).ne'
  convert h.sub (((hasDerivAt_id' z).log hz.ne').const_mul μ) using 1
  · rfl
  have hp := poly_pos hb hz
  have he : (1+z)^(b-1)*(1+z) = (1+z)^b := by rw [← pow_succ,Nat.sub_add_cancel hb]
  simp only [mean,mul_one,Pi.pow_apply]
  field_simp
  linear_combination -(b:ℝ)*z*he

theorem cost_min {b : ℕ} {μ x z : ℝ} (hb : 1 ≤ b) (hx : 0 < x)
    (hm : mean b x = μ) (hz : 0 < z) : cost b μ x ≤ cost b μ z := by
  rcases le_total x z with h|h
  · have hh : MonotoneOn (cost b μ) (Set.Ici x) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici x)
        (fun y hy => (cost_deriv hb (hx.trans_le hy)).continuousAt.continuousWithinAt)
        (fun y hy => (cost_deriv hb (hx.trans_le (interior_subset hy))).hasDerivWithinAt)
      intro y hy
      have hxy : x ≤ y := interior_subset hy
      have hp := hx.trans_le hxy
      exact div_nonneg (sub_nonneg.mpr (hm ▸ mono_mean hb hx hp hxy)) hp.le
    exact hh le_rfl h h
  have hh : AntitoneOn (cost b μ) (Set.Icc z x) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc z x)
      (fun y hy => (cost_deriv hb (hz.trans_le hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => (cost_deriv hb (hz.trans_le (interior_subset hy).1)).hasDerivWithinAt)
    intro y hy
    have hzy := interior_subset hy
    have hp := hz.trans_le hzy.1
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ((mono_mean hb hp hx hzy.2).trans hm.le)) hp.le
  exact hh ⟨le_rfl,h⟩ ⟨h,le_rfl⟩ h

theorem count_bounds {b l r : ℕ} {x : ℝ} (hb : 1 ≤ b) (hl : l < r) (hr : r ≤ l*b)
    (hx : 0 < x) (hm : mean b x = (r:ℝ)/l) :
    l * cost b ((r:ℝ)/l) x - log (l*b+1:ℝ) ≤ log (blockCount b l r) ∧
    log (blockCount b l r) ≤ l * cost b ((r:ℝ)/l) x := by
  have hp := count_pos hb hl.le hr
  have hl' : 0 < l := by by_contra! h; simp [Nat.eq_zero_of_le_zero h] at hr hl; omega
  have hcost (v : ℝ) :
      l * cost b ((r:ℝ)/l) v = l * log ((1+v)^b-1) - r * log v := by
    unfold cost
    field_simp
  constructor
  · obtain ⟨z,hz,hz'⟩ := mode hb hl hr
    have h := sum_le_sum (s := range (l*b+1)) (fun i _ => hz' i)
    rw [block_power,sum_const,card_range,nsmul_eq_mul] at h
    have hpz := poly_pos hb hz
    have hh := log_le_log (by positivity) h
    rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_pow] at hh
    push_cast at hh
    have he := mul_le_mul_of_nonneg_left (cost_min hb hx hm hz) (Nat.cast_nonneg (α:=ℝ) l)
    rw [hcost z] at he
    linarith
  have hh : (blockCount b l r:ℝ) * x^r ≤ ((1+x)^b-1)^l := by
    rw [← block_power]
    exact single_le_sum (f:=fun i => (blockCount b l i:ℝ) * x^i) (fun _ _ => by positivity)
      (mem_range.mpr (by omega))
  have ht := log_le_log (by positivity) hh
  rw [log_mul (by positivity) (by positivity), log_pow, log_pow] at ht
  rw [hcost]
  linarith

theorem count_limit {b : ℕ} (hb : 3 ≤ b) {μ : ℝ} (hm : 1 < μ)
    (hm' : μ < mean b 1) (hm'' : μ < b) :
    Tendsto (fun l : ℕ => log (blockCount b l (R μ l)) / l) atTop
      (𝓝 (cost b μ (saddle b μ))) := by
  let q := fun l : ℕ => (R μ l:ℝ)/l
  have ht : Tendsto q atTop (𝓝 μ) := R_ratio hm.le
  have hx := (saddle_eq hb hm hm').1.1
  have hxp := poly_pos (show 0 < b by omega) hx
  have hs := (saddle_deriv hb hm hm').continuousAt.tendsto.comp ht
  have hc : Tendsto (fun l => cost b (q l) (saddle b (q l))) atTop (𝓝 (cost b μ (saddle b μ))) :=
    (((((hs.const_add 1).pow b).sub_const 1).log hxp.ne').sub (ht.mul (hs.log hx.ne')))
  have herr : Tendsto (fun l : ℕ => log (l*b+1:ℝ)/l) atTop (𝓝 0) := by
    have hh := log_nat_small.add ((natCast_grows.const_div_atTop 1).const_add (b:ℝ) |>.log
      (show (b:ℝ) + 0 ≠ 0 by positivity) |>.div_atTop natCast_grows)
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1] with l hl
    have hl' : 0 < (l:ℝ) := by positivity
    simp only [← add_div]
    rw [← log_mul hl'.ne' (by positivity),mul_add,mul_one_div_cancel hl'.ne']
  have hlo := hc.sub herr
  rw [sub_zero] at hlo
  have hbds : ∀ᶠ l in atTop,
      cost b (q l) (saddle b (q l)) - log (l*b+1:ℝ)/l ≤ log (blockCount b l (R μ l)) / l ∧
      log (blockCount b l (R μ l)) / l ≤ cost b (q l) (saddle b (q l)) := by
    filter_upwards [eventually_ge_atTop 1,ht.eventually (lt_mem_nhds hm),
      ht.eventually (gt_mem_nhds hm'),ht.eventually (gt_mem_nhds hm'')] with l hl hq hq' hq''
    have hl' : 0 < (l:ℝ) := by positivity
    have h₁ : l < R μ l := by
      have := (lt_div_iff₀ hl').mp hq
      rw [one_mul] at this
      exact_mod_cast this
    have h₂ : R μ l ≤ l*b := by
      have := (div_lt_iff₀ hl').mp hq''
      rw [mul_comm] at this
      exact_mod_cast this.le
    have hx' := saddle_eq hb hq hq'
    have hh := count_bounds (by omega : 1 ≤ b) h₁ h₂ hx'.1.1 hx'.2
    rw [le_div_iff₀ hl',div_le_iff₀ hl',sub_mul,div_mul_cancel₀ _ hl'.ne',mul_comm _ (l:ℝ)]
    exact hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hc (hbds.mono fun _ h => h.1)
    (hbds.mono fun _ h => h.2)

end SpechtRankSeparation.Strong
