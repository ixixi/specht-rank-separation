module

public import Mathlib.Analysis.SpecialFunctions.Stirling
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Tactic

/-! Uniform loss of the binomial coefficient under the deletion of the active pool.
The logarithms in the estimates are natural. -/
@[expose] public section
noncomputable section
open Real
namespace SpechtRankSeparation

theorem binEntropy_expand (x : ℝ) : binEntropy x = x * log x⁻¹ + (1-x)*log (1-x)⁻¹ := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_def, log_inv, log_inv]
  ring

theorem log_two_le : log 2 ≤ 1 := by
  linarith [log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

/-- The half-log term must be retained even for a deletion of sublinear size. -/
theorem factorial_bounds (n : ℕ) :
    0 ≤ log n.factorial - (n * log n - n + log n / 2) ∧
    log n.factorial - (n * log n - n + log n / 2) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have hp : 0 < ((n+1 : ℕ) : ℝ) := by positivity
    have e : log (Stirling.stirlingSeq (n+1)) =
        log (n+1).factorial - ((n+1:ℕ) * log (n+1:ℕ) - (n+1:ℕ) + log (n+1:ℕ) / 2) - log 2 / 2 := by
      rw [Stirling.log_stirlingSeq_formula, log_mul (by norm_num) hp.ne',
        log_div hp.ne' (exp_pos 1).ne', log_exp]
      ring
    have h : log (Stirling.stirlingSeq (n+1)) ≤ log (Stirling.stirlingSeq 1) :=
      Stirling.log_stirlingSeq'_antitone (Nat.zero_le n)
    rw [Stirling.stirlingSeq_one, log_div (exp_pos _).ne' (by positivity),
      log_exp, log_sqrt (by norm_num)] at h
    constructor <;> linarith [Stirling.log_stirlingSeq_bounded_by_constant n]

theorem entropy_identity {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) (hyx : y < x) :
    x * binEntropy (y / x) = x * log x - y * log y - (x-y) * log (x-y) := by
  rcases hy.eq_or_lt with rfl | h
  · simp
  have hsub := sub_pos.mpr hyx
  rw [binEntropy_expand, show 1-y/x=(x-y)/x by field_simp, log_inv, log_inv,
    log_div h.ne' hx.ne', log_div hsub.ne' hx.ne']
  field_simp
  ring

/-- Bound the `t`-th summand by the whole binomial expansion. This gives
the exact entropy upper bound used at the corner. -/
theorem log_choose_entropy {N t : ℕ} (ht : 0 < t) (hlt : t < N) :
    log (N.choose t) ≤ N * binEntropy ((t:ℝ)/N) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast ht.trans hlt
  have hrest : 0 < (N:ℝ)-t := by exact sub_pos.mpr (by exact_mod_cast hlt)
  have hc := Nat.choose_pos hlt.le
  have h : (t:ℝ)^t * ((N:ℝ)-t)^(N-t) * N.choose t ≤ (N:ℝ)^N := by
    calc
      _ ≤ ((t:ℝ) + ((N:ℝ)-t))^N := by
        rw [add_pow]
        exact Finset.single_le_sum (f := fun i => (t:ℝ)^i * ((N:ℝ)-t)^(N-i) * N.choose i)
          (fun _ _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_of_le hlt.le))
      _ = _ := by rw [add_sub_cancel]
  have hlog := log_le_log (by positivity) h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_pow, log_pow, log_pow, Nat.cast_sub hlt.le] at hlog
  rw [entropy_identity hn (by positivity) (by exact_mod_cast hlt)]
  linarith

theorem log_choose_bounds {n r : ℕ} (hr : 2*r ≤ n) :
    -2 ≤ log (n.choose r) - (n * binEntropy ((r:ℝ)/n) - log r / 2) ∧
    log (n.choose r) - (n * binEntropy ((r:ℝ)/n) - log r / 2) ≤ 2 := by
  by_cases hn : n = 0
  · have : r = 0 := by omega
    simp [hn, this]
  have hnr : r < n := by omega
  have nn : 0 < (n : ℝ) := by positivity
  have hp := Nat.choose_pos hnr.le
  have h : (n.choose r : ℝ) * r.factorial * (n-r).factorial = n.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hnr.le
  have hh := congrArg log h
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity)] at hh
  have le : log (n-r : ℕ) ≤ log n :=
    log_le_log (by exact_mod_cast show (0:ℕ) < n-r by omega)
      (by exact_mod_cast Nat.sub_le n r)
  have ge : log n ≤ 1 + log (n-r : ℕ) := by
    have hrp : 0 < ((n-r : ℕ) : ℝ) := by exact_mod_cast show (0:ℕ) < n-r by omega
    calc
      _ ≤ log (2 * ((n-r:ℕ) : ℝ)) :=
        log_le_log nn (by exact_mod_cast show n ≤ 2 * (n-r) by omega)
      _ ≤ _ := by rw [log_mul (by norm_num) hrp.ne']; gcongr; exact log_two_le
  rw [entropy_identity nn (by positivity) (by exact_mod_cast hnr),
      ← Nat.cast_sub hnr.le]
  have eq : ((n-r:ℕ):ℝ) + r = n := by rw [Nat.cast_sub hnr.le]; ring
  constructor <;> linarith [factorial_bounds n, factorial_bounds r, factorial_bounds (n-r)]

theorem log_nat_mono {n m : ℕ} (h : m ≤ n) : log m ≤ log n := by
  rcases m.eq_zero_or_pos with hm | hm
  · rw [hm, Nat.cast_zero, log_zero]
    rcases n.eq_zero_or_pos with hn | hn
    · simp [hn]
    exact log_nonneg (by exact_mod_cast hn)
  exact log_le_log (by positivity) (by exact_mod_cast h)

theorem entropy_chord {a b : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hba : b ≤ a) :
    b / a * binEntropy a ≤ binEntropy b := by
  have h := strictConcave_binEntropy.concaveOn.2
    (show a ∈ Set.Icc (0:ℝ) 1 from ⟨ha.le, ha'⟩)
    (show (0:ℝ) ∈ Set.Icc (0:ℝ) 1 by norm_num)
    (show 0 ≤ b / a by positivity)
    (show 0 ≤ 1 - b/a by rw [sub_nonneg, div_le_one ha]; exact hba)
    (by ring)
  simpa [smul_eq_mul, div_mul_cancel₀ _ ha.ne'] using h

theorem entropy_loss {N n a r j : ℝ} (ha : 0 < a) (ha' : a ≤ 1/2)
    (hn : 0 ≤ n) (hr : 0 ≤ r) (h2 : 2*r ≤ n) (hj : r + 2*j = N*a) :
    N * binEntropy a - n * binEntropy (r/n) ≤ max (N-n) (2*j/a) * binEntropy a := by
  have ha1 : a ≤ 1 := by linarith
  have he := binEntropy_nonneg ha.le ha1
  rcases le_total (r/n) a with h | h
  · have eh := entropy_chord ha ha1 (by positivity) h
    have hs : n * (r/n/a) = N - 2*j/a := by
      by_cases hn' : n = 0
      · have h0 : r = 0 := by linarith
        rw [hn', zero_mul]; field_simp; linarith
      field_simp
      linarith
    have he' := mul_le_mul_of_nonneg_left eh hn
    rw [← mul_assoc, hs] at he'
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) he)
    linarith
  · have hn' : 0 < n := lt_of_le_of_ne hn (by rintro h0; rw [← h0, div_zero] at h; linarith)
    have hb' : r/n ≤ 1/2 := by rw [div_le_iff₀ hn']; linarith
    have hb := binEntropy_strictMonoOn.monotoneOn
      (show a ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨ha.le, by simpa using ha'⟩)
      (show r/n ∈ Set.Icc (0:ℝ) 2⁻¹ from ⟨ha.le.trans h, by simpa using hb'⟩) h
    apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_left _ _) he)
    linarith [mul_le_mul_of_nonneg_left hb hn]

/-- The difference of the half-log terms is nonpositive even for an empty
residual level. No uniform lower bound is needed here. -/
theorem half_log_correction {r t : ℕ} (ht : 1 ≤ t) (hr : r ≤ t) :
    (log (max 1 r : ℕ) - log t) / 2 ≤ 0 :=
  div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (log_nat_mono (max_le ht hr))) (by norm_num)

/-- Uniform in all six parameters, including an empty residual pool. -/
theorem log_choose_loss {N t J n r : ℕ} (ht : 1 ≤ t) (hN : 2*t ≤ N)
    (hr : 2*r ≤ n) (hjr : r + 2*J = t) :
    log (N.choose t) - log (n.choose r) ≤
      max ((N:ℝ)-n) (2*J/((t:ℝ)/N)) * binEntropy ((t:ℝ)/N) + 4 := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast show 0 < N by omega
  have hat : (t:ℝ) / N ≤ 1 / 2 := by
    rw [div_le_iff₀ hn]
    linarith [show 2*(t:ℝ) ≤ N by exact_mod_cast hN]
  have h := entropy_loss (N := N) (a := (t:ℝ)/N) (n := n) (r := r) (j := J)
    (by positivity) hat (by positivity) (by positivity) (by exact_mod_cast hr)
    (by rw [mul_div_cancel₀ _ hn.ne']; exact_mod_cast hjr)
  have hc := half_log_correction ht (show r ≤ t by omega)
  have he : log (max 1 r : ℕ) = log r := by
    rcases r.eq_zero_or_pos with h0 | h0
    · simp [h0]
    rw [max_eq_right h0]
  rw [he] at hc
  linarith [(log_choose_bounds hN).2, (log_choose_bounds hr).1]

theorem entropy_upper {a : ℝ} (_ha : 0 < a) (h : a < 1) :
    binEntropy a ≤ a * log (1 / a) + a := by
  have hp := sub_pos.mpr h
  rw [binEntropy_expand, one_div]
  have hlog := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (inv_pos.mpr hp)) hp.le
  rw [mul_sub, mul_inv_cancel₀ hp.ne'] at hlog
  linarith
end SpechtRankSeparation
