module
public import SpechtRankSeparation.EffectiveDense
/-! Sparse and bounded-size cases for the explicit constant. Logarithms inside
the proof remain natural, so the finite budget is 1000 log 2. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real

lemma sharper_pair {j u : ℕ} (hj : 1 ≤ j) (hu : 3*j ≤ u) :
    j*(log ((u:ℝ)/j) + (1-j/(u:ℝ))) - log j/2 - 3 ≤ log (d u j) := by
  have hup : 0 < (u:ℝ) := by exact_mod_cast show 0 < u by omega
  have hp : 0 < 1 - (j:ℝ)/u := by
    rw [sub_pos,div_lt_one hup]
    exact_mod_cast show j < u by omega
  have ht : j/(u:ℝ) ≤ log (1-(j:ℝ)/u)⁻¹ := by
    rw [log_inv]
    linarith [log_le_sub_one_of_pos hp]
  have hh := mul_le_mul_of_nonneg_left ht (mul_nonneg hup.le hp.le)
  rw [mul_assoc, mul_comm (1-_) ((j:ℝ)/u), ← mul_assoc, mul_div_cancel₀ _ hup.ne'] at hh
  have hd := pair_dim hj hu
  rw [binEntropy_expand, inv_div, mul_add, ← mul_assoc, mul_div_cancel₀ _ hup.ne'] at hd
  linarith

lemma sparse_bid (e : Entry) {V : ℝ} (hc : PairCredit e V) (hj : 1 ≤ e.J)
    (ha : e.a ≤ 1/9) {B D : ℝ} (hb : 0 < B) (hb' : B ≤ 2/3-e.a)
    (hd : D ≤ 1 - e.a/B - (1/B-1)) :
    e.J * (log (1/e.a)/4 + (9/4)*D - 2) - 9/8 * log e.J - 20 ≤ e.gap V := by
  let u := ⌊2*(e.J:ℝ)/3/e.a⌋₊
  have hp := e.posa
  have hj' : (1:ℝ) ≤ e.J := by exact_mod_cast hj
  have hjp : (0:ℝ) < e.J := by linarith
  have hlo : (2/3-e.a)*e.J ≤ u*e.a := by
    have hh : 2*(e.J:ℝ)/3/e.a < (u:ℝ)+1 := Nat.lt_floor_add_one _
    nlinarith [(div_lt_iff₀ hp).mp hh]
  have h₃ : 3*e.J ≤ u := by
    have hh : 3*(e.J:ℝ) ≤ u := by
      apply le_of_mul_le_mul_right _ hp
      nlinarith
    exact_mod_cast hh
  have hup : 0 < (u:ℝ) := by exact_mod_cast show 0 < u by omega
  have h₄ : ((3*u:ℕ):ℝ) ≤ 2*e.J/e.a := by
    push_cast
    unfold u
    linarith [Nat.floor_le (show 0 ≤ 2*(e.J:ℝ)/3/e.a by positivity),
      show 2*(e.J:ℝ)/e.a = 3*(2*(e.J:ℝ)/3/e.a) by ring]
  have hg := e.apply_credit (hc u hj h₃) (e.fits_under h₄)
  rw [max_eq_right h₄] at hg
  have hh := mul_le_mul_of_nonneg_left (entropy_upper hp (by linarith))
    (show 0 ≤ 2*(e.J:ℝ)/e.a by positivity)
  rw [mul_add, ← mul_assoc, div_mul_cancel₀ _ hp.ne'] at hh
  have he : B*e.J ≤ u*e.a := (mul_le_mul_of_nonneg_right hb' hjp.le).trans hlo
  have he' : (e.J:ℝ)/u ≤ e.a/B := (div_le_div_iff₀ hup hb).mpr (by linarith)
  have hl : 1/e.a ≤ (1/B)*((u:ℝ)/e.J) := by field_simp; linarith
  have ht := log_le_log (by positivity) hl
  rw [log_mul (by positivity) (by positivity)] at ht
  have hf : log (1/e.a)+D ≤ log ((u:ℝ)/e.J)+(1-(e.J:ℝ)/u) := by
    linarith [log_le_sub_one_of_pos (show 0<1/B by positivity)]
  linarith only [fixed_loss,hg,hh,sharper_pair hj h₃,mul_le_mul_of_nonneg_left hf hjp.le]

lemma sparse {R : Entry → ℝ} (φ : MatrixPoint R) (e : Entry) (hj : 1 ≤ e.J)
    (ha : e.a ≤ 1/1000) : e.scale/17 - 1000*log 2 ≤ e.gap (log (R e)) := by
  have hd : 2/5 ≤ 1 - e.a/(33/50)-(1/(33/50)-1) := by linarith
  have hh := sparse_bid e (pair_credit φ e) hj (by linarith) (by norm_num) (by linarith) hd
  have hl' : 9*log 2 ≤ log (1/e.a) := by
    have ht := log_le_log (by norm_num : (0:ℝ)<2^9)
      (show (2:ℝ)^9 ≤ 1/e.a by rw [le_div_iff₀ e.posa];linarith)
    simpa [log_pow] using ht
  have ht := tangent hj 4
  norm_num at ht
  unfold Entry.scale
  have hk : 6.2 ≤ log (1/e.a) := by linarith [log2_low]
  linarith [mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg (α:=ℝ) e.J),
    Nat.cast_nonneg (α:=ℝ) e.J,log2_low,log2_high]

lemma bounded {R : Entry → ℝ} (φ : MatrixPoint R) (e : Entry) (hj : e.J < 100) :
    e.scale/17 - 1000*log 2 ≤ e.gap (log (R e)) := by
  have hj' : (e.J:ℝ) ≤ 99 := by exact_mod_cast (show e.J ≤ 99 by omega)
  rcases Nat.eq_zero_or_pos e.J with hz|hz
  · have ht := Strong.six_price φ e
    simp [Entry.scale,hz] at ht ⊢
    linarith [fixed_loss,log2_low]
  by_cases ha : e.a ≤ 1/9
  · have hd : -1 ≤ 1 - e.a/(1/2)-(1/(1/2)-1) := by linarith
    have hh := sparse_bid e (pair_credit φ e) hz ha (by norm_num) (by linarith) hd
    have ht := tangent hz 5
    norm_num at ht
    have he : 0 ≤ log (1/e.a) := log_nonneg ((one_le_div e.posa).mpr (by linarith))
    unfold Entry.scale
    linarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) e.J) he,log2_low,log2_high]
  have hlog : log (1/e.a) ≤ 3*log 2+1/8 := by
    have ht := log_le_log (by exact one_div_pos.mpr e.posa : 0 < 1/e.a)
      (show 1/e.a ≤ 2^3*(9/8) by rw [div_le_iff₀ e.posa]; linarith)
    rw [log_mul (by norm_num) (by norm_num),log_pow] at ht
    norm_num at ht
    rw [one_div,log_inv]
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<9/8)]
  have hc : charge e.a ≤ 27/4 := by linarith [charge_le e.posa (by linarith [e.a_le]),log2_high]
  have ht := mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg (α:=ℝ) e.J)
  have hg := Strong.six_price φ e
  unfold Entry.scale
  unfold charge at ht
  simp only [div_eq_mul_inv] at ht hg ⊢
  linarith [fixed_loss,log2_low]

theorem of_credit {R : Entry → ℝ} (φ : MatrixPoint R) (hc : Credit R) (e : Entry) :
    scale₂ e / 17 - 1000 ≤ logb 2 (R e / e.dim) := by
  have hh : e.scale/17 - 1000*log 2 ≤ e.gap (log (R e)) := by
    rcases lt_or_ge e.J 100 with hj|hj
    · exact bounded φ e hj
    rcases le_total e.a (1/1000) with ha|ha
    · exact sparse φ e (by omega) ha
    exact dense hc e ha hj
  rw [scale_base, ← log_div_log, log_div (Strong.positive φ e).ne' e.dim_pos.ne']
  have hp : 0 < log 2 := by linarith [log2_low]
  unfold Entry.gap at hh
  field_simp
  linarith

end SpechtRankSeparation.Effective
