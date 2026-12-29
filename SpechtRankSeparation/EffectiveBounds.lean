module
public import SpechtRankSeparation.NumConcave
/-! Separate margins for the effective 1/17 theorem. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real Num
def den (b : ℕ) : ℚ := if b = 3 then 8000 else 150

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
  boundTarget a w.u w.v + a/den b <
    3/(4*(b:ℚ)) * (693147180/1000000000 + w.p.lo + (3*a*b/2)*w.q.lo)

instance (w : BlockWitness) (b : ℕ) (a : ℚ) : Decidable (w.valid b a) := by
  unfold BlockWitness.valid
  infer_instance

lemma BlockWitness.sound {a : ℚ} {b : ℕ} {w : BlockWitness} (h : w.valid b a)
    {x : ℝ} (hx : tilt b a x) : target a + a/(den b:ℝ) < rate b a x := by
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
  have hlo' := boundTarget_sound ha.le ha' hu hv
  refine lt_of_le_of_lt ?_ (lt_of_lt_of_le hm' ?_)
  · push_cast
    exact add_le_add hlo' le_rfl
  rw [rate, ite_eq_right hb.ne', sub_eq_add_neg, ← mul_neg]
  push_cast
  have hp' : 0 < (a : ℝ) := by exact_mod_cast ha
  gcongr


end SpechtRankSeparation.Effective
