module

public import SpechtRankSeparation.BlockEntropy
public import SpechtRankSeparation.Flag

/-! Finite estimates and the sparse regime. The natural logarithm of the
asymptotic rank is denoted by V. -/
@[expose] public section
noncomputable section
open Real Filter Topology

namespace SpechtRankSeparation

structure Entry where
  N : ℕ
  t : ℕ
  J : ℕ
  c : ℕ → ℂ
  ht : 1 ≤ t
  hN : 3*t ≤ N
  hj : 2*J ≤ t
  top : c J ≠ 0

namespace Entry

variable (e : Entry)
def a := (e.t:ℝ)/e.N
def q := 2*(e.J:ℝ)/e.N
def dim := d e.N e.t
def scale := e.J * log (1 / e.a)
def gap (V : ℝ) := V - log e.dim
def deficit (V : ℝ) := e.scale / 17 - e.gap V
def Fits (m : ℕ) : Prop := m ≤ e.N ∧ 20 * (e.t - 2*e.J) ≤ 7*(e.N-m)

/-- At least the stated log-price `w` on `m` points, tensored with the
diagonal minor of the residual pool. -/
def Credit (V : ℝ) (m : ℕ) (w : ℝ) : Prop :=
  e.Fits m → w + log ((e.N-m).choose (e.t-2*e.J)) - log 25 - log 125 ≤ V

theorem posN : 0 < (e.N:ℝ) := by
  exact_mod_cast show 0 < e.N by have := e.ht; have := e.hN; omega

theorem posa : 0 < e.a := by
  have ht : 0 < (e.t:ℝ) := by exact_mod_cast e.ht
  exact div_pos ht e.posN

theorem a_le : e.a ≤ 1/3 := by
  rw [a, div_le_iff₀ e.posN]
  linarith [show 3*(e.t:ℝ) ≤ e.N by exact_mod_cast e.hN]

theorem q_nonneg : 0 ≤ e.q := by unfold q; positivity

theorem q_le : e.q ≤ e.a := by
  exact div_le_div_of_nonneg_right (by exact_mod_cast e.hj) e.posN.le

theorem log_dim_upper : log e.dim ≤ log (e.N.choose e.t) :=
  log_nat_mono (Nat.sub_le _ _)

theorem dim_entropy : log e.dim ≤ e.N * binEntropy e.a :=
  e.log_dim_upper.trans (log_choose_entropy e.ht (by have := e.hN; have := e.ht; omega))

theorem apply_credit {V w : ℝ} {m : ℕ} (hc : e.Credit V m w) (hf : e.Fits m) :
    w - max (m:ℝ) (2*e.J/e.a) * binEntropy e.a - 4 - log 25 - log 125 ≤ e.gap V := by
  have := e.hN
  have h := log_choose_loss (t := e.t) (N := e.N) (n := e.N-m) (J := e.J)
    (r := e.t-2*e.J) e.ht (by omega) (by have := hf.2; omega)
    (Nat.sub_add_cancel e.hj)
  rw [Nat.cast_sub hf.1, sub_sub_cancel] at h
  unfold gap a
  linarith [e.log_dim_upper, hc hf]

theorem fits_under {m : ℕ} (hm : (m:ℝ) ≤ 2*e.J/e.a) : e.Fits m := by
  have ha := e.posa
  rw [le_div_iff₀ ha] at hm
  have tj : 2 * (e.J:ℝ) ≤ e.t := by exact_mod_cast e.hj
  have hat : e.N * e.a = e.t := mul_div_cancel₀ _ e.posN.ne'
  have hle : m ≤ e.N := by
    exact_mod_cast le_of_mul_le_mul_right ((hm.trans tj).trans_eq hat.symm) ha
  refine ⟨hle, ?_⟩
  have h' : 3 * ((e.t:ℝ)-2*e.J) ≤ (e.N:ℝ)-m := by
    have hh : ((e.N:ℝ)-m)*e.a ≤ ((e.N:ℝ)-m)*(1/3) :=
      mul_le_mul_of_nonneg_left e.a_le (sub_nonneg.mpr (by exact_mod_cast hle))
    rw [sub_mul, hat] at hh
    linarith
  have hl : 3 * (e.t-2*e.J) ≤ e.N-m := by
    have hn : (3:ℝ) * ↑(e.t-2*e.J) ≤ ↑(e.N-m) := by
      rw [Nat.cast_sub hle, Nat.cast_sub e.hj]
      push_cast
      exact h'
    exact_mod_cast hn
  omega
end Entry

/-- Finite estimate for a three-pair restriction. -/
def PairCredit (e : Entry) (V : ℝ) : Prop :=
  ∀ u : ℕ, 1 ≤ e.J → 3*e.J ≤ u →
    e.Credit V (3*u) (9/4 * log (d u e.J))

theorem pair_dim {u j : ℕ} (hj : 1 ≤ j) (hu : 3*j ≤ u) :
    u * binEntropy ((j:ℝ)/u) - log j / 2 - 3 ≤ log (d u j) := by
  have h := log_nat_mono (choose_le_twice_d hj hu)
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by norm_num) (by exact_mod_cast (d_pos hj hu).ne')] at h
  linarith [log_two_le, (log_choose_bounds (show 2*j ≤ u by omega)).1]

theorem pair_sparse {u j : ℕ} {a : ℝ} (hj : 1 ≤ j) (hu : 3*j ≤ u)
    (ha : 0 < a) (hu' : (j:ℝ)/3/a ≤ u) :
    j * log (1/a) - 6*j ≤ log (d u j) := by
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have hjp : (0:ℝ) < j := by linarith
  have hup : 0 < (u:ℝ) := by exact_mod_cast show 0 < u by omega
  have hp : 0 < 1 - (j:ℝ)/u := by
    rw [sub_pos, div_lt_one hup]
    exact_mod_cast show j < u by omega
  have hq := mul_nonneg hp.le
    (log_nonneg (one_le_inv₀ hp |>.2 (sub_le_self _ (by positivity))))
  have hbin : j * log ((u:ℝ)/j) ≤ u * binEntropy ((j:ℝ)/u) := by
    rw [binEntropy_expand, inv_div, mul_add, ← mul_assoc, mul_div_cancel₀ _ hup.ne']
    exact le_add_of_nonneg_right (mul_nonneg hup.le hq)
  have hl : log (1/a) ≤ 2 + log ((u:ℝ)/j) := by
    have hh : 1/a ≤ 3 * ((u:ℝ)/j) := by
      rw [div_le_iff₀ ha] at hu'
      field_simp
      linarith
    have hh' := log_le_log (by positivity) hh
    rw [log_mul (by norm_num) (by positivity)] at hh'
    linarith [log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  linarith [pair_dim hj hu, mul_le_mul_of_nonneg_left hl hjp.le, log_le_sub_one_of_pos hjp]

/-- The estimate is uniform even when J stays bounded. -/
theorem sparse (e : Entry) {V : ℝ} (hc : PairCredit e V)
    (hj : 1 ≤ e.J) (ha : e.a ≤ 1/9) :
    e.scale / 4 - 16*e.J - 4 - log 25 - log 125 ≤ e.gap V := by
  let u := ⌊2*(e.J:ℝ)/3/e.a⌋₊
  have hp := e.posa
  have hj' : (1:ℝ) ≤ e.J := by exact_mod_cast hj
  have hjp : (0:ℝ) < e.J := by linarith
  have h₁ : (3:ℝ) * e.J ≤ e.J / (3:ℝ) / e.a := by
    rw [le_div_iff₀ hp]
    nlinarith
  have h₂ : (e.J:ℝ)/3/e.a ≤ u := by
    have h := Nat.lt_floor_add_one (2*(e.J:ℝ)/3/e.a)
    unfold u
    linarith [show 2*(e.J:ℝ)/3/e.a = 2*(e.J/3/e.a) by ring]
  have h₃ : 3*e.J ≤ u := by exact_mod_cast h₁.trans h₂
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
  unfold Entry.scale
  linarith [pair_sparse hj h₃ hp h₂]
end SpechtRankSeparation
