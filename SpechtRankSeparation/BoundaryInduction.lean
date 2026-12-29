module
public import SpechtRankSeparation.BoundaryRestore
public import SpechtRankSeparation.SpectralBasis
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A logarithmic loss for the harmonic partition tensor, with one fixed
point and all finite initial sizes covered. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.BoundaryWork

def buffer (b : ℕ) := ⌈8*√((b:ℝ)*log (b+1)/log 2)⌉₊

theorem buffer_sq (b : ℕ) :
    54*b*log (b+1) ≤ (buffer b:ℝ)^2 ∧
    (↑(buffer b)+1:ℝ)^2 ≤ 256*b*log (b+1)+8 := by
  have h₀ : 0 ≤ log ((b:ℝ)+1) := log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) b])
  have h₂ : 1/2 ≤ log 2 := by linarith [log_two_gt_d9]
  have hp : 0 < log 2 := by linarith
  let a := (b:ℝ)*log (b+1)
  have ha : 0 ≤ a := by unfold a; positivity
  have he : (8*√(a/log 2))^2 = 64*(a/log 2) := by
    rw [mul_pow,sq_sqrt (by positivity)]; ring
  have hl : a ≤ a/log 2 := (le_div_iff₀ hp).mpr (mul_le_of_le_one_right ha log_two_le)
  have hu : a/log 2 ≤ 2*a := (div_le_iff₀ hp).mpr (by nlinarith)
  have hlo : 8*√(a/log 2) ≤ (buffer b:ℝ) := Nat.le_ceil _
  have hup : (buffer b:ℝ) < 8*√(a/log 2)+1 := Nat.ceil_lt_add_one (by positivity)
  constructor
  · have h := pow_le_pow_left₀ (by positivity) hlo 2
    change 54*b*log (b+1) ≤ _
    unfold a at *
    linarith
  · have h := pow_le_pow_left₀ (by positivity) (show (buffer b:ℝ)+1 ≤ 8*√(a/log 2)+2 by linarith) 2
    have hh := sq_nonneg (8*√(a/log 2)-2)
    unfold a at *
    linarith

theorem buffer_small :
    ∀ᶠ b : ℕ in atTop, buffer b < b ∧ log (buffer b+1:ℝ) ≤ 3/4*log (b+1) := by
  have lim := (isLittleO_log_rpow_atTop (show (0:ℝ)<1/2 by norm_num)).bound
    (show (0:ℝ)<1/512 by norm_num)
  filter_upwards [eventually_ge_atTop 16,(natCast_grows.comp (tendsto_add_atTop_nat 1)).eventually lim]
    with b hb h
  have hb' : 16 ≤ (b:ℝ) := by exact_mod_cast hb
  have hlog : 0 ≤ log ((b:ℝ)+1) := log_nonneg (by linarith)
  simp only [Function.comp_apply,Nat.cast_add,Nat.cast_one,Real.norm_eq_abs,abs_of_nonneg hlog,← Real.sqrt_eq_rpow,
    abs_of_nonneg (sqrt_nonneg _)] at h
  have hs : 1 ≤ √((b:ℝ)+1) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    linarith
  have hsq : ((buffer b:ℝ)+1)^2 ≤ ((b:ℝ)+1)*√((b:ℝ)+1) := by
    linarith only [(buffer_sq b).2,hs,mul_le_mul_of_nonneg_left h (Nat.cast_nonneg b),
      mul_le_mul_of_nonneg_right hb' (sqrt_nonneg ((b:ℝ)+1))]
  have hl := log_le_log (by positivity) hsq
  rw [log_pow,log_mul (by positivity) (by positivity),log_sqrt (by positivity)] at hl
  push_cast at hl
  have h₀ : 0 < log ((b:ℝ)+1) := log_pos (by linarith)
  have hlt := (log_lt_log_iff (by positivity) (by positivity)).mp
    (show log (buffer b+1:ℝ) < log (b+1) by linarith)
  exact ⟨by exact_mod_cast (show (buffer b:ℝ) < b by linarith),by linarith⟩

theorem W_upper (φ : Point) (b : ℕ) : φ.AtMost (W b) (φ.price (3*b) b (W b)) := by
  have he : W b = T (3*b) b (b/2) (fun j => Complex.I^(3*b)*(2*Complex.I)^(b-2*j)) := by
    funext x y z
    rw [W_series]
    simp only [Outside.series,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_X,T,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  intro L M N _ _ _ x y z
  exact φ.price_upper x y z

theorem W_range (φ : Point) (b : ℕ) :
    1 ≤ φ.price (3*b) b (W b) ∧ log (φ.price (3*b) b (W b)) ≤ 3*b*log 2 := by
  have hp := (W_unit φ b).le (W_upper φ b)
  refine ⟨hp,(log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one hp)).mpr ?_⟩
  apply (φ.realizes (W b)).le
  intro L M N _ _ _ x y z
  have h := Q_deficit φ (n:=3*b) (u:=b) (v:=b) (w:=b) (d:=0) (by omega) x y z
  simpa only [W,Nat.cast_zero,zero_pow (by decide : 2 ≠ 0),zero_div,sub_zero,
    Nat.cast_mul,Nat.cast_ofNat] using h

theorem W_step {φ : Point} (h : Liu φ) {b l m : ℕ} (hl : l < b) (hl' : l = buffer b)
    (he : b=m+l) {w : ℝ} (hw : φ.AtLeast (W l) w) (hw₀ : 0 ≤ w) :
    φ.AtLeast (W b) (exp (3*m*log 2 - 9*log (m+1))*w) := by
  obtain ⟨i,j,k,hi,hj,hk,hD,hc⟩ := large_component h m (by omega)
  have hd : i+j+k ≤ l := by
    have hm : (m:ℝ) ≤ b := by exact_mod_cast (show m ≤ b by omega)
    have h₁ : (↑(i+j+k):ℝ)^2 ≤ (l:ℝ)^2 := by
      rw [hl']
      refine hD.trans (le_trans ?_ (buffer_sq b).1)
      gcongr
      exact log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) m])
    exact_mod_cast le_of_sq_le_sq h₁ (by positivity)
  have ht := hc.mul hw (by positivity) hw₀
  have hr := ht.restrict (liftPair he hi (by omega)) (liftPair he hj (by omega))
    (liftPair he hk (by omega)) (restore he hi hj hk (by omega) (by omega) (by omega))
  exact hr

/-- The recursion for the loss on the actual partition price. -/
theorem W_loss {φ : Point} (h : Liu φ) {b l m : ℕ} (hl : l < b) (hl' : l = buffer b)
    (he : b=m+l) :
    3*b*log 2 - log (φ.price (3*b) b (W b)) ≤
      9*log (m+1) + (3*l*log 2 - log (φ.price (3*l) l (W l))) := by
  have hp := lt_of_lt_of_le zero_lt_one (W_range φ l).1
  have hv := (W_step h hl hl' he (φ.realizes (W l)) hp.le).le (W_upper φ b)
  have hh := log_le_log (mul_pos (exp_pos _) hp) hv
  rw [log_mul (exp_pos _).ne' hp.ne',log_exp] at hh
  have he' : (b:ℝ) = m+l := by exact_mod_cast he
  linarith only [hh,congrArg (fun q : ℝ => 3*q*log 2) he']

theorem W_price {φ : Point} (h : Liu φ) :
    ∃ C : ℝ, 36 ≤ C ∧ ∀ b : ℕ, φ.AtLeast (W b) (exp (3*b*log 2-C*log (b+1))) := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 buffer_small
  let C := 36 + 3*(N:ℝ)
  have hC : 36 ≤ C := by unfold C; linarith [Nat.cast_nonneg (α:=ℝ) N]
  refine ⟨C,hC,?_⟩
  intro b
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b < N
    · apply (W_unit φ b).mono
      rw [exp_le_one_iff,sub_nonpos]
      rcases b.eq_zero_or_pos with rfl|hb'
      · simp
      have hc : 3*(b:ℝ) ≤ C := by unfold C; linarith [show (b:ℝ)<N by exact_mod_cast hb]
      exact mul_le_mul hc (log_le_log (by norm_num) (by
        linarith [show (1:ℝ) ≤ b by exact_mod_cast hb'])) (by positivity) (by linarith)
    obtain ⟨hl,hlog⟩ := hN b (le_of_not_gt hb)
    let l := buffer b
    let m := b-l
    have he : b = m+l := (Nat.sub_add_cancel hl.le).symm
    have hr := W_step h hl rfl he (ih l hl) (by positivity)
    apply hr.mono
    rw [← exp_add,exp_le_exp]
    have hs := loss_step (m:=m) hC (Nat.cast_nonneg b) (Nat.cast_nonneg m)
      (by exact_mod_cast (show m ≤ b by omega)) hlog
    have he' : (b:ℝ) = m+l := by exact_mod_cast he
    change 9*log ((m:ℝ)+1)+C*log ((l:ℝ)+1) ≤ _ at hs
    linarith only [hs,congrArg (fun q : ℝ => 3*q*log 2) he']

end SpechtRankSeparation.BoundaryWork
