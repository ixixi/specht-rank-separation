module

public import SpechtRankSeparation.NumBounds
public import Mathlib.Analysis.Calculus.Deriv.Inverse
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Tactic

/-! Differentiation of the tilted block distribution and of its inverse. -/

@[expose] public section
namespace SpechtRankSeparation.Num
open Real Set Filter Topology
noncomputable section

def dmean (b : ℕ) (x : ℝ) :=
  b * (1+x)^b * ((1+x)^b - 1 - b*x) / ((1+x) * ((1+x)^b - 1))^2

lemma dmean_pos {b : ℕ} (hb : 3 ≤ b) {x : ℝ} (hx : 0 < x) :
    0 < dmean b x := by
  have hb' : 0 < b := by omega
  have h' : (1:ℝ) + ↑(b-1) * x ≤ (1+x)^(b-1) :=
    one_add_mul_le_pow (by linarith) _
  have h := mul_le_mul_of_nonneg_right h' (show 0 ≤ 1+x by positivity)
  rw [← pow_succ, Nat.sub_add_cancel hb', Nat.cast_sub hb', Nat.cast_one] at h
  have hb2 : 3 ≤ (b:ℝ) := by exact_mod_cast hb
  have hg : 0 < (1+x)^b - 1 - b*x := by
    nlinarith [mul_pos (show 0 < (b:ℝ)-1 by linarith) (sq_pos_of_pos hx)]
  have := poly_pos hb' hx
  unfold dmean
  positivity

lemma strict_mean {b : ℕ} (hb : 3 ≤ b) : StrictMonoOn (mean b) (Ioi 0) := by
  have hb' : 0 < b := by omega
  exact strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioi (0:ℝ))
    (fun _ hx => (deriv_mean hb' hx).continuousAt.continuousWithinAt)
    (fun _ hx => (deriv_mean hb' (interior_subset hx)).hasDerivWithinAt)
    (fun _ hx => dmean_pos hb (interior_subset hx))

lemma variance_bound {b : ℕ} (hb : 3 ≤ b) {x : ℝ} (hx : 0 < x) :
    x * dmean b x ≤ mean b x * (1 - mean b x / b) := by
  have hb' : 0 < b := by omega
  have hb2 : 1 ≤ (b:ℝ) := by exact_mod_cast hb'
  have hp := poly_pos hb' hx
  have hd : 0 < ((1+x)*((1+x)^b - 1))^2 := by positivity
  have he : mean b x * (1 - mean b x / b) - x * dmean b x =
      b * ((b:ℝ)-1) * x^2 * (1+x)^b / ((1+x)*((1+x)^b - 1))^2 := by
    unfold mean dmean
    field_simp
    ring
  rw [← sub_nonneg, he]
  have := sub_nonneg.mpr hb2
  positivity

lemma end_mean {b : ℕ} (hb : 3 ≤ b) : (b:ℝ) / 2 < mean b 1 := by
  have hb' : 0 < b := by omega
  have hp := poly_pos hb' zero_lt_one
  unfold mean
  rw [lt_div_iff₀ (by positivity)]
  linarith [show 0 < (b:ℝ) by positivity]

lemma exists_mean {b : ℕ} (hb : 3 ≤ b) {m : ℝ} (hm : 1 < m) (hm' : m < mean b 1) :
    ∃ x : ℝ, x ∈ Ioo 0 1 ∧ mean b x = m := by
  have hb' : 0 < b := by omega
  have h : ContinuousAt (fun u : ℝ => (1+u)^b) 0 := by fun_prop
  have ht := h.eventually (gt_mem_nhds (show (1+(0:ℝ))^b < m by simpa))
  have hev : ∀ᶠ l in 𝓝[>] (0:ℝ), 0 < l ∧ l < 1 ∧ (1+l)^b < m := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
      mem_nhdsWithin_of_mem_nhds ht] with l hl hl' hpow using ⟨hl,hl',hpow⟩
  obtain ⟨l,hl,hl',hpow⟩ := hev.exists
  change 0 < l at hl
  have hml : mean b l < m := by
    apply lt_of_le_of_lt _ hpow
    have hp := poly_pos hb' hl
    unfold mean
    rw [div_le_iff₀ (by positivity), mul_comm _ ((1+l)^b)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hll : b*l ≤ (1+l)^b - 1 := by
      linarith [one_add_mul_le_pow (show -2 ≤ l by linarith) b]
    exact hll.trans (le_mul_of_one_le_left hp.le (by linarith))
  have hc : ContinuousOn (mean b) (Icc l 1) := fun _ hx =>
    (deriv_mean hb' (hl.trans_le hx.1)).continuousAt.continuousWithinAt
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hl'.le hc (show m ∈ Icc _ _ from ⟨hml.le,hm'.le⟩)
  exact ⟨x, ⟨hl.trans_le hx.1, lt_of_le_of_ne hx.2 (by rintro rfl; linarith)⟩,he⟩

def saddle (b : ℕ) (m : ℝ) : ℝ :=
  Function.invFunOn (mean b) (Ioi 0) m

lemma saddle_eq {b : ℕ} (hb : 3 ≤ b) {m : ℝ} (hm : 1 < m) (hm' : m < mean b 1) :
    saddle b m ∈ Ioo 0 1 ∧ mean b (saddle b m) = m := by
  obtain ⟨x,hx,rfl⟩ := exists_mean hb hm hm'
  have he : saddle b (mean b x) = x := (strict_mean hb).injOn.leftInvOn_invFunOn hx.1
  rw [he]
  exact ⟨hx,rfl⟩

lemma saddle_deriv {b : ℕ} (hb : 3 ≤ b) {m : ℝ} (hm : 1 < m) (hm' : m < mean b 1) :
    HasDerivAt (saddle b) (dmean b (saddle b m))⁻¹ m := by
  obtain ⟨hx,he⟩ := saddle_eq hb hm hm'
  have ht : ∀ᶠ y in 𝓝 m, saddle b y ∈ Ioo 0 1 ∧ mean b (saddle b y) = y := by
    filter_upwards [Ioo_mem_nhds hm hm'] with y hy using saddle_eq hb hy.1 hy.2
  have hc : ContinuousAt (saddle b) m := by
    apply tendsto_order.mpr
    constructor
    · intro l hl
      by_cases hp : 0 < l
      · have hml := strict_mean hb hp hx.1 hl
        rw [he] at hml
        filter_upwards [ht, lt_mem_nhds hml] with y hy hy'
        exact lt_of_not_ge fun hle => (not_le.mpr hy') (hy.2 ▸ mono_mean (by omega : 0 < b) hy.1.1 hp hle)
      · filter_upwards [ht] with y hy using (le_of_not_gt hp).trans_lt hy.1.1
    · intro r hr
      have hp := hx.1.trans hr
      have hmr := strict_mean hb hx.1 hp hr
      rw [he] at hmr
      filter_upwards [ht, gt_mem_nhds hmr] with y hy hy'
      exact lt_of_not_ge fun hle => (not_le.mpr hy') (hy.2 ▸ mono_mean (by omega : 0 < b) hp hy.1.1 hle)
  exact HasDerivAt.of_local_left_inverse hc (deriv_mean (by omega : 0 < b) hx.1)
    (dmean_pos hb hx.1).ne' (ht.mono fun _ hy => hy.2)
def root (b : ℕ) (a : ℝ) := saddle b (3*a*b/2)

def droot (b : ℕ) (a : ℝ) := (dmean b (root b a))⁻¹ * (3*b/2)

lemma tilt_root' {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : 3*a*b/2 < mean b 1) : tilt b a (root b a) := by
  have hb' : 0 < b := by omega
  have ⟨hx,he⟩ := saddle_eq hb ha ha'
  refine ⟨hx.1, hx.2.le, ?_⟩
  have ht : (1+root b a)^(b-1) * (1+root b a) = (1+root b a)^b := by
    rw [← pow_succ, Nat.sub_add_cancel hb']
  have hp : 0 < root b a := hx.1
  have hm : mean b (root b a) = 3*a*b/2 := he
  unfold mean at hm
  rw [div_eq_iff (mul_pos (by positivity) (poly_pos hb' hp)).ne'] at hm
  apply mul_right_cancel₀ (show 1+root b a ≠ 0 by positivity)
  linear_combination hm + (b:ℝ) * root b a * ht

lemma end_lt {b : ℕ} (hb : 3 ≤ b) {a : ℝ} (ha' : a ≤ 1/3) :
    3*a*b/2 < mean b 1 := by
  have hb' : (0:ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  nlinarith [end_mean hb]

lemma tilt_root {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) : tilt b a (root b a) :=
  tilt_root' hb ha (end_lt hb ha')

lemma root_deriv {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) :
    HasDerivAt (root b) (droot b a) a := by
  have h : HasDerivAt (fun y : ℝ => 3*y*b/2) (3*b/2) a := by
    simpa using (((hasDerivAt_id' a).const_mul 3).mul_const (b:ℝ)).div_const 2
  exact (saddle_deriv hb ha (end_lt hb ha')).comp a h

lemma root_log_bound {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) (ha₀ : 0 < a) :
    1 / (a * (1 - 3*a/2)) ≤ droot b a / root b a := by
  have hb' : 0 < b := by omega
  have hb'' : 0 < (b:ℝ) := by exact_mod_cast hb'
  have hx := tilt_root hb ha ha'
  have hp := hx.1
  have hv := variance_bound hb hp
  have hd := dmean_pos hb hp
  rw [tilt_mean hb' hx] at hv
  rw [show 3*a*b/2 / (b:ℝ) = 3*a/2 by field_simp] at hv
  have h : 0 < 1 - 3*a/2 := by linarith
  unfold droot
  rw [inv_mul_eq_div]
  have ht : 0 < 2 - a*3 := by linarith
  field_simp
  linarith only [hv]

def curve (b : ℕ) (a : ℝ) := rate b a (root b a)

lemma curve_deriv {b : ℕ} (hb : 3 ≤ b) {a : ℝ}
    (ha : 1 < 3*a*b/2) (ha' : a ≤ 1/3) :
    HasDerivAt (curve b) (-9/8 * log (root b a)) a := by
  have hb' : 0 < b := by omega
  have hx := tilt_root hb ha ha'
  have hp := hx.1
  have hpoly := poly_pos hb' hp
  have hd := root_deriv hb ha ha'
  have hμ := (((hasDerivAt_id' a).const_mul 3).mul_const (b:ℝ)).div_const 2
  have hc := ((((hd.const_add 1).pow b).sub_const 1).log hpoly.ne').const_add (log 2)
  have h := (hc.sub (hμ.mul (hd.log hp.ne'))).const_mul (3 / (4*(b:ℝ)))
  unfold curve rate
  simp only [ite_eq_right hb'.ne']
  convert h using 1
  change _ = (3 / (4 * (b:ℝ))) * ((b * (1+root b a)^(b-1) * droot b a) / ((1+root b a)^b-1) -
    (3*1*b/2 * log (root b a) + 3*a*b/2 * (droot b a / root b a)))
  have he : (b * (1+root b a)^(b-1) * droot b a) / ((1+root b a)^b-1) =
      3*a*b/2 * (droot b a / root b a) := by
    rw [div_eq_iff hpoly.ne', mul_div_assoc', div_mul_eq_mul_div, eq_div_iff hp.ne']
    linear_combination droot b a * hx.2.2
  rw [he]
  field_simp
  ring
end
end SpechtRankSeparation.Num
