module
public import SpechtRankSeparation.NumTilt
/-! Rational endpoint certificates, with empty blocks in the last interval. -/
@[expose] public section
namespace SpechtRankSeparation.Strong
open Real Set Num
noncomputable section

def c (b : ℕ) : ℕ := if b = 3 then 49 else 50
def κ (b : ℕ) : ℚ := c b / 50
def offset (b : ℕ) : ℝ := binEntropy (1 - (κ b:ℝ))/3 + binEntropy ((κ b:ℝ)/2)
def offsetBound (b : ℕ) : ℚ :=
  if b = 3 then 7256268/10000000 else 693147180/1000000000

lemma κ_range (b : ℕ) : 49/50 ≤ (κ b:ℝ) ∧ (κ b:ℝ) ≤ 1 := by
  unfold κ c
  split <;> norm_num

lemma κ_pos (b : ℕ) : (0:ℝ) < κ b := by linarith [(κ_range b).1]

lemma offset_lower (b : ℕ) : (offsetBound b:ℝ) ≤ offset b := by
  by_cases h : b = 3
  · have hl (w : LogWitness) (x : ℚ) (hw : w.valid x) : (w.lo:ℝ) ≤ log (x:ℝ) :=
      LogWitness.sound hw
    have h₁ := hl ⟨5,219512195/1000000000⟩ 50 (by decide +kernel)
    have h₂ := hl ⟨0,10101010/1000000000⟩ (50/49) (by decide +kernel)
    have h₃ := hl ⟨1,10101010/1000000000⟩ (100/49) (by decide +kernel)
    have h₄ := hl ⟨0,324503311/1000000000⟩ (100/51) (by decide +kernel)
    norm_num [offsetBound, offset, h, κ, c, entropy_eq, LogWitness.lo] at h₁ h₂ h₃ h₄ ⊢
    linarith
  · norm_num [offsetBound,offset, κ, c, h, entropy_eq]
    linarith [Real.log_two_gt_d9]

def target (a : ℝ) : ℝ := binEntropy a + 5 * a / 144 * log (1 / a)

def rate (b : ℕ) (a x : ℝ) : ℝ :=
  if b = 0 then 3 / 4 * binEntropy (3 * a / 2)
  else 3 / (4 * (b : ℝ)) * (offset b + (κ b:ℝ) *
    (log ((1 + x)^b - 1) - (3 * (a / κ b) * b / 2) * log x))

def boundTarget (a : ℚ) (u v : LogWitness) : ℚ :=
  -a * u.lo - (1-a)*v.lo - 5*a/144*u.lo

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
  (b:ℚ)*w.l*(1+w.l)^b / ((1+w.l)*((1+w.l)^b-1)) < 3*(a / κ b)*b/2 ∧
  3*(a / κ b)*b/2 < (b:ℚ)*w.r*(1+w.r)^b / ((1+w.r)*((1+w.r)^b-1)) ∧
  w.u.valid a ∧ w.v.valid (1-a) ∧ w.p.valid ((1+w.l)^b-1) ∧ w.q.valid w.r⁻¹ ∧
  boundTarget a w.u w.v <
    3/(4*(b:ℚ)) * (offsetBound b + κ b * (w.p.lo + (3*(a / κ b)*b/2)*w.q.lo))

instance (w : BlockWitness) (b : ℕ) (a : ℚ) : Decidable (w.valid b a) := by
  unfold BlockWitness.valid
  infer_instance

lemma BlockWitness.sound {a : ℚ} {b : ℕ} {w : BlockWitness} (h : w.valid b a)
    {x : ℝ} (hx : tilt b (a / κ b) x) : target a < rate b a x := by
  obtain ⟨hb,ha,ha',hl,hr,hlo,hhi,hu,hv,hp,hq,hm⟩ := h
  have hl' : 0 < (w.l : ℝ) := by exact_mod_cast hl
  have hr' : 0 < (w.r : ℝ) := by exact_mod_cast hr
  have h₁ := (Rat.cast_lt (K:=ℝ)).mpr hlo
  have h₂ := (Rat.cast_lt (K:=ℝ)).mpr hhi
  push_cast at h₁ h₂
  have hxl : (w.l:ℝ) ≤ x := by
    by_contra! hn
    have hlm : mean b w.l < 3 * (a / κ b) * b / 2 := h₁
    exact (not_lt_of_ge ((tilt_mean hb hx).symm.le.trans (mono_mean hb hx.1 hl' hn.le))) hlm
  have hxr : x ≤ (w.r:ℝ) := by
    by_contra! hn
    have hrm : 3 * (a / κ b) * b / 2 < mean b w.r := h₂
    exact (not_lt_of_ge ((mono_mean hb hr' hx.1 hn.le).trans (tilt_mean hb hx).le)) hrm
  have hlp := LogWitness.sound hp
  have hrq := LogWitness.sound hq
  push_cast at hlp hrq
  have h₃ : (w.p.lo:ℝ) ≤ log ((1+x)^b - 1) :=
    hlp.trans (Real.log_le_log (poly_pos hb hl') (by gcongr))
  have h₄ : (w.q.lo:ℝ) ≤ -log x := by
    rw [Real.log_inv] at hrq
    exact hrq.trans (neg_le_neg (Real.log_le_log hx.1 hxr))
  have h₅ := offset_lower b
  have hk := κ_pos b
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
end SpechtRankSeparation.Strong
