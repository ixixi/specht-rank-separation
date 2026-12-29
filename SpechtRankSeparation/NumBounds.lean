module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr

/-! Rational witnesses for the entropy inequalities. All logarithms are natural. -/

@[expose] public section
namespace SpechtRankSeparation.Num

open Real Set
noncomputable section

lemma entropy_eq (a : ℝ) : binEntropy a = a * log a⁻¹ + (1-a) * log (1-a)⁻¹ := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_inv, log_inv]
  ring

def target (a : ℝ) : ℝ := binEntropy a + a / 34 * log (1 / a)

def rate (b : ℕ) (a x : ℝ) : ℝ :=
  if b = 0 then 3 / 4 * binEntropy (3 * a / 2)
  else 3 / (4 * (b : ℝ)) * (log 2 + log ((1 + x)^b - 1) - (3 * a * b / 2) * log x)

def tilt (b : ℕ) (a x : ℝ) : Prop :=
  0 < x ∧ x ≤ 1 ∧
  (b : ℝ) * x * (1 + x)^(b - 1) = 3 * a * b / 2 * ((1 + x)^b - 1)

def mean (b : ℕ) (x : ℝ) : ℝ :=
  b * x * (1 + x)^b / ((1 + x) * ((1 + x)^b - 1))

lemma poly_pos {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) : 0 < (1 + x)^b - 1 :=
  sub_pos.mpr (one_lt_pow₀ (by linarith) hb.ne')

lemma tilt_mean {b : ℕ} (hb : 0 < b) {a x : ℝ} (h : tilt b a x) :
    mean b x = 3 * a * b / 2 := by
  have hp : 0 < 1 + x := by linarith [h.1]
  unfold mean
  rw [div_eq_iff (mul_pos hp (poly_pos hb h.1)).ne']
  have he : (1+x)^(b-1) * (1+x) = (1+x)^b := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  linear_combination (1+x) * h.2.2 - (b:ℝ) * x * he

lemma deriv_mean {b : ℕ} (hb : 0 < b) {x : ℝ} (hx : 0 < x) :
    HasDerivAt (mean b)
      (b * (1+x)^b * ((1+x)^b - 1 - b*x) / ((1+x) * ((1+x)^b - 1))^2) x := by
  have hp : 0 < 1 + x := by positivity
  have he : (1+x)^(b-1) * (1+x) = (1+x)^b := by
    rw [← pow_succ, Nat.sub_add_cancel hb]
  have h : HasDerivAt (fun y : ℝ => 1 + y) 1 x := (hasDerivAt_id' x).const_add 1
  have hr := h.pow b
  have hnum := ((hasDerivAt_id' x).const_mul (b:ℝ)).mul hr
  have hden := h.mul (hr.sub_const 1)
  convert hnum.div hden (mul_pos hp (poly_pos hb hx)).ne' using 1
  · rfl
  change _ = (((b:ℝ) * 1 * (1+x)^b + b*x*(b*(1+x)^(b-1)*1)) * ((1+x)*((1+x)^b-1)) -
      b*x*(1+x)^b*(1*((1+x)^b-1)+(1+x)*(b*(1+x)^(b-1)*1))) / ((1+x)*((1+x)^b-1))^2
  congr 1
  linear_combination (b:ℝ)^2 * x * he

lemma mono_mean {b : ℕ} (hb : 0 < b) : MonotoneOn (mean b) (Ioi 0) := by
  apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioi (0:ℝ))
    (fun x hx => (deriv_mean hb hx).continuousAt.continuousWithinAt)
    (fun x hx => (deriv_mean hb (interior_subset hx)).hasDerivWithinAt)
  intro x hx
  have hx' : 0 < x := interior_subset hx
  have h : 0 ≤ (1+x)^b - 1 - b*x := by
    linarith [one_add_mul_le_pow (show -2 ≤ x by linarith) b]
  positivity

/-- A lower approximation to a logarithm.  The exact arithmetic is deliberately
kept small by giving the binary exponent and a rounded argument separately. -/
structure LogWitness where
  k : ℤ
  z : ℚ

def LogWitness.valid (w : LogWitness) (y : ℚ) : Prop :=
  0 ≤ w.z ∧ w.z < 1 ∧ (2:ℚ)^w.k * ((1 + w.z) / (1 - w.z)) ≤ y

def LogWitness.lo (w : LogWitness) : ℚ :=
  w.k * (if w.k < 0 then (693147181:ℚ)/1000000000 else 693147180/1000000000) +
   2 * (w.z + w.z^3/3 + w.z^5/5 + w.z^7/7 + w.z^9/9 + w.z^11/11)

lemma LogWitness.sound {w : LogWitness} {y : ℚ} (h : w.valid y) :
    (w.lo:ℝ) ≤ log (y:ℝ) := by
  obtain ⟨h₀,h₁,h₂⟩ := h
  have hz : (0:ℝ) ≤ w.z := by exact_mod_cast h₀
  have hz' : (w.z:ℝ) < 1 := by exact_mod_cast h₁
  have hd : (0:ℝ) < 1 - w.z := sub_pos.mpr hz'
  have hl : (2:ℝ)^w.k * ((1 + w.z) / (1 - w.z)) ≤ (y:ℝ) := by
    have hc : (((2:ℚ)^w.k * ((1 + w.z) / (1 - w.z)) : ℚ):ℝ) ≤ (y:ℝ) := by exact_mod_cast h₂
    push_cast at hc
    exact hc
  have hk : ((w.k:ℤ):ℝ) *
      (if w.k < 0 then (693147181:ℝ)/1000000000 else 693147180/1000000000)
        ≤ (w.k:ℝ) * log 2 := by
    split_ifs with hneg
    · exact mul_le_mul_of_nonpos_left (by linarith [Real.log_two_lt_d9])
        (by exact_mod_cast hneg.le)
    · exact mul_le_mul_of_nonneg_left (by linarith [Real.log_two_gt_d9])
        (by exact_mod_cast le_of_not_gt hneg)
  have hs := Real.sum_range_le_log_div hz hz' 6
  norm_num [Finset.sum_range_succ] at hs
  apply le_trans _ (Real.log_le_log (by positivity) hl)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_zpow]
  unfold lo
  split_ifs at hk ⊢ <;> push_cast <;>
  linarith only [hk, hs]

instance (w : LogWitness) (y : ℚ) : Decidable (w.valid y) := by
  unfold LogWitness.valid
  infer_instance

def boundTarget (a : ℚ) (u v : LogWitness) : ℚ :=
  -a * u.lo - (1-a)*v.lo - a/34*u.lo

lemma boundTarget_sound {a : ℚ} {u v : LogWitness} (ha : 0 ≤ a) (ha' : a ≤ 1)
    (hu : u.valid a) (hv : v.valid (1-a)) :
    target a ≤ (boundTarget a u v : ℝ) := by
  have h₀ : (0:ℝ) ≤ a := by exact_mod_cast ha
  have h₁ : 0 ≤ 1 - (a:ℝ) := sub_nonneg.mpr (by exact_mod_cast ha')
  have h := LogWitness.sound hu
  have h' := LogWitness.sound hv
  push_cast at h'
  unfold boundTarget target
  rw [entropy_eq]
  rw [one_div, log_inv, log_inv]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h h₀, mul_le_mul_of_nonneg_left h' h₁]

/-- Lower and upper trial tilts, and logarithm certificates for a, 1-a,
the block polynomial and the reciprocal of the upper trial tilt. -/
structure BlockWitness where
  l : ℚ
  r : ℚ
  u : LogWitness
  v : LogWitness
  p : LogWitness
  q : LogWitness

def BlockWitness.valid (w : BlockWitness) (b : ℕ) (a : ℚ) : Prop :=
  0 < b ∧ 0 < a ∧ a ≤ 1 ∧ 0 < w.l ∧ 0 < w.r ∧
  (b:ℚ)*w.l*(1+w.l)^b / ((1+w.l)*((1+w.l)^b-1)) < 3*a*b/2 ∧
  3*a*b/2 < (b:ℚ)*w.r*(1+w.r)^b / ((1+w.r)*((1+w.r)^b-1)) ∧
  w.u.valid a ∧ w.v.valid (1-a) ∧ w.p.valid ((1+w.l)^b-1) ∧ w.q.valid w.r⁻¹ ∧
  boundTarget a w.u w.v <
    3/(4*(b:ℚ)) * (693147180/1000000000 + w.p.lo + (3*a*b/2)*w.q.lo)

instance (w : BlockWitness) (b : ℕ) (a : ℚ) : Decidable (w.valid b a) := by
  unfold BlockWitness.valid
  infer_instance

lemma BlockWitness.sound {a : ℚ} {b : ℕ} {w : BlockWitness} (h : w.valid b a)
    {x : ℝ} (hx : tilt b a x) : target a < rate b a x := by
  obtain ⟨hb,ha,ha',hl,hr,hlo,hhi,hu,hv,hp,hq,hm⟩ := h
  have hl' : 0 < (w.l : ℝ) := by exact_mod_cast hl
  have hr' : 0 < (w.r : ℝ) := by exact_mod_cast hr
  have h₁ := (Rat.cast_lt (K:=ℝ)).mpr hlo
  have h₂ := (Rat.cast_lt (K:=ℝ)).mpr hhi
  push_cast at h₁ h₂
  have hxl : (w.l:ℝ) ≤ x := by
    by_contra! hn
    have hlm : mean b w.l < 3 * a * b / 2 := h₁
    exact (not_lt_of_ge ((tilt_mean hb hx).symm.le.trans (mono_mean hb hx.1 hl' hn.le))) hlm
  have hxr : x ≤ (w.r:ℝ) := by
    by_contra! hn
    have hrm : 3 * a * b / 2 < mean b w.r := h₂
    exact (not_lt_of_ge ((mono_mean hb hr' hx.1 hn.le).trans (tilt_mean hb hx).le)) hrm
  have hlp := LogWitness.sound hp
  have hrq := LogWitness.sound hq
  push_cast at hlp hrq
  have h₃ : (w.p.lo:ℝ) ≤ log ((1+x)^b - 1) :=
    hlp.trans (Real.log_le_log (poly_pos hb hl') (by gcongr))
  have h₄ : (w.q.lo:ℝ) ≤ -log x := by
    rw [Real.log_inv] at hrq
    exact hrq.trans (neg_le_neg (Real.log_le_log hx.1 hxr))
  have h₅ : (693147180:ℝ)/1000000000 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have hm' := (Rat.cast_lt (K:=ℝ)).mpr hm
  refine lt_of_le_of_lt (boundTarget_sound ha.le ha' hu hv) (lt_of_lt_of_le hm' ?_)
  rw [rate, ite_eq_right hb.ne', sub_eq_add_neg, ← mul_neg]
  push_cast
  have hp' : 0 < (a : ℝ) := by exact_mod_cast ha
  gcongr

lemma pair_sound {a : ℚ} {u v p q : LogWitness}
    (h : 0 < a ∧ a ≤ 1 ∧ 3*a/2 < 1 ∧ u.valid a ∧ v.valid (1-a) ∧
      p.valid (3*a/2)⁻¹ ∧ q.valid (1-3*a/2)⁻¹ ∧
      boundTarget a u v < 3/4*((3*a/2)*p.lo + (1-3*a/2)*q.lo)) (x : ℝ) :
    target a < rate 0 a x := by
  obtain ⟨ha,ha',he,hu,hv,hp,hq,hm⟩ := h
  have hlp := LogWitness.sound hp
  have hrq := LogWitness.sound hq
  have he' := (Rat.cast_lt (K:=ℝ)).mpr he
  have hm' := (Rat.cast_lt (K:=ℝ)).mpr hm
  push_cast at hlp hrq he'
  refine lt_of_le_of_lt (boundTarget_sound ha.le ha' hu hv) (lt_of_lt_of_le hm' ?_)
  simp only [rate, ↓reduceIte, entropy_eq]
  push_cast
  have hp' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hq' := sub_nonneg.mpr he'.le
  gcongr

end
end SpechtRankSeparation.Num
