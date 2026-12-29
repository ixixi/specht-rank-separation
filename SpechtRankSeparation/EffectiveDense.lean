module
public import SpechtRankSeparation.EffectiveFinite
public import SpechtRankSeparation.StrongMain
/-! The finite log losses, including the three simultaneous copy filters. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real

def Credit (R : Entry → ℝ) : Prop :=
  ∀ (e : Entry) {b l r H : ℕ}, 4*r ≤ 2*l*b → 0 < Active.blockCount b l r →
    11 ≤ H → 4*(2*l*b+1) ≤ 3^(2*H)*(2*l*b-4*r+1) → 2*r+2*H ≤ e.J →
    e.Credit (log (R e)) (3*(2*l*b+4*H)+6*(e.J-(2*r+2*H))) (bid b l r)

lemma log2_low : 69/100 < log 2 := by linarith [Real.log_two_gt_d9]
lemma log2_high : log 2 < 7/10 := by linarith [Real.log_two_lt_d9]

lemma fixed_loss : 4 + log 25 + log 125 ≤ 13 := by
  have ht := log_le_log (by norm_num : (0:ℝ) < 25) (by norm_num : (25:ℝ) ≤ 2^5)
  have hu := log_le_log (by norm_num : (0:ℝ) < 125) (by norm_num : (125:ℝ) ≤ 2^7)
  rw [log_pow] at ht hu
  norm_num at ht hu
  linarith [log2_high]

lemma tangent {j : ℕ} (hj : 1 ≤ j) (k : ℕ) :
    log j ≤ k*log 2 + j/2^k - 1 := by
  have hh := log_le_sub_one_of_pos (show 0 < (j:ℝ)/2^k by positivity)
  rw [log_div (by positivity) (by positivity),log_pow] at hh
  linarith

lemma charge_le {a : ℝ} (ha : 0 < a) (ha' : a < 1) :
    charge a ≤ 2 + 35/17*log (1/a) := by
  have hh := mul_le_mul_of_nonneg_left (entropy_upper ha ha') (show 0 ≤ 2/a by positivity)
  rw [mul_add,← mul_assoc, div_mul_cancel₀ _ ha.ne'] at hh
  unfold charge
  linarith

variable {b l r j : ℕ} {a : ℝ}

lemma Allocation.pay (h : Allocation b a j r l) (hj : 100 ≤ j) :
    ((j:ℝ)-2*r)*charge a + 12*log j ≤ 4*r/(den b:ℝ) + 479 := by
  have hp : 0 < a := by linarith [h.ha]
  have hc := charge_le hp (by linarith [h.ha'])
  have hjr : 2*(r:ℝ)+2*H b j ≤ j := by exact_mod_cast h.hj
  have hδ : 0 ≤ (j:ℝ)-2*r := by linarith [Nat.cast_nonneg (α:=ℝ) (H b j)]
  have hjp : 1 ≤ j := by omega
  by_cases hb : b = 3
  · have ht : log (1/a) ≤ 2 * log 2 := by
      have hh := log_le_log (show 0 < 1/a by positivity)
        (show 1/a ≤ 2^2 by rw [div_le_iff₀ hp]; linarith [h.edge hb])
      simpa [log_pow] using hh
    have hv : charge a ≤ 5 := by linarith [log2_high]
    have hw := log_nat_mono (Nat.pow_log_le_self 2 (show j ≠ 0 by omega))
    rw [Nat.cast_pow, Nat.cast_ofNat,log_pow] at hw
    have hjr' : (j:ℝ) ≤ 2*r + 2*H b j + 5 := by exact_mod_cast h.hj'
    rw [H,ite_eq_left hb,Nat.cast_add, Nat.cast_ofNat] at hjr'
    have hl : (Nat.log 2 j:ℝ) ≤ 3/2*log j := by
      nlinarith [mul_le_mul_of_nonneg_left log2_low.le (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 j)),
        Nat.cast_nonneg (α:=ℝ) (Nat.log 2 j)]
    have htt := tangent hjp 17
    norm_num at htt
    have hd : (den b:ℝ) = 8000 := by norm_num [den,hb]
    rw [hd]
    linarith [log2_high, mul_le_mul_of_nonneg_left hv hδ,
      Nat.cast_nonneg (α:=ℝ) j,log_nonneg (show 1 ≤ (j:ℝ) by exact_mod_cast hjp)]
  have ht : log (1/a) ≤ 10 * log 2 := by
    have hh := log_le_log (show 0 < 1/a by positivity)
      (show 1/a ≤ 2^10 by rw [div_le_iff₀ hp]; linarith [h.ha])
    simpa [log_pow] using hh
  have hv : charge a ≤ 33/2 := by linarith [log2_high]
  have htt := tangent hjp 11
  norm_num at htt
  have hjr' : (j:ℝ) ≤ 2*r + 23 := by exact_mod_cast h.hj'' hb
  have hd : (den b:ℝ) = 150 := by norm_num [den,hb]
  rw [hd]
  linarith [log2_high,mul_le_mul_of_nonneg_left hv hδ,Nat.cast_nonneg (α:=ℝ) r]

lemma Allocation.total (h : Allocation b a j r l) (hj : 100 ≤ j) :
    j*charge a - 1000*log 2 ≤ bid b l r - 4 - log 25 - log 125 := by
  have hh := log_le_log (by positivity) h.mid
  rw [log_mul (by norm_num) (by positivity),show (1024:ℝ) = 2^10 by norm_num,log_pow] at hh
  norm_num at hh
  linarith only [h.finite,h.pay hj,hh,log2_low,log2_high,fixed_loss]

theorem dense {R : Entry → ℝ} (hc : Credit R) (e : Entry)
    (ha : 1/1000 ≤ e.a) (hj : 100 ≤ e.J) :
    e.scale/17 - 1000 * log 2 ≤ e.gap (log (R e)) := by
  obtain ⟨b,hb⟩ := rows ha e.a_le
  obtain ⟨r,l,h⟩ := choose hb hj
  have hd : 0 < Active.blockCount b l r := by
    exact_mod_cast Strong.count_pos (by have := h.hb;omega : 1 ≤ b)
      h.hlr.le (by have := h.hn;rw [mul_assoc] at this;omega)
  have hf := e.fits_under h.small
  have hg := e.apply_credit (hc e h.hn hd (H_lb b hj) h.prob h.hj) hf
  rw [← size,max_eq_right h.small] at hg
  have hh := h.total hj
  unfold Entry.scale
  unfold charge at hh
  simp only [div_eq_mul_inv] at hg hh ⊢
  linarith

end SpechtRankSeparation.Effective
