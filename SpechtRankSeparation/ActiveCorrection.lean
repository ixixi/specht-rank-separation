module

public import SpechtRankSeparation.ActiveDim

/-! Harmonic correction into later layers and a private terminal. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation.Active
open Cube

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

def coeff (p : ℕ) : ℕ → ℂ
  | 0 => 1
  | j+1 => - coeff p j / (((j:ℂ)+1) * (p-j))

theorem coeff_step {p j : ℕ} (h : j < p) :
    coeff p (j+1) * (((j:ℂ)+1) * (p-j)) = -coeff p j := by
  have hj : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hp : (p:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast h.ne')
  rw [coeff, div_mul_cancel₀ _ (mul_ne_zero hj hp)]

theorem coeff_eq {p j : ℕ} (h : j ≤ p) :
    coeff p j = (-1:ℂ)^j / ((j.factorial:ℂ) * p.descFactorial j) := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff, ih (by omega), pow_succ, Nat.factorial_succ, Nat.descFactorial_succ,
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (show j ≤ p by omega), Nat.cast_add, Nat.cast_one,
      ← neg_div, div_div]
    ring_nf

theorem suffix_slack {r n : ℕ} (q : ℕ) (hn : 2*r ≤ n) :
    q*n + r - 2*(q*r) = q*(n - 2*r) + r ∧ r ≤ q*(n - 2*r) + r := by
  have hm := Nat.mul_le_mul_left q hn
  rw [Nat.mul_sub_left_distrib, ← mul_assoc q 2, mul_comm q 2, mul_assoc]
  rw [← mul_assoc q 2, mul_comm q 2, mul_assoc] at hm
  omega

theorem lower_support {r : ℕ} {x : V α} (hx : ∀ s, s.card ≠ r → x s = 0) (j : ℕ)
    (s : Finset α) (hs : s.card + j ≠ r) : (down^[j] x) s = 0 := by
  induction j generalizing s with
  | zero => exact hx s hs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply sum_eq_zero
    intro i hi
    apply ih
    rw [card_insert_of_notMem (mem_compl.mp hi)]
    omega

omit [Fintype β] in
theorem raise_support {t : ℕ} {y : V β} (hy : ∀ s, s.card ≠ t → y s = 0) (j : ℕ)
    (s : Finset β) (hs : s.card ≠ t+j) : (up^[j] y) s = 0 := by
  induction j generalizing s with
  | zero => exact hy s hs
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    apply sum_eq_zero
    intro i hi
    apply ih
    have := card_pos.mpr ⟨i,hi⟩
    rw [card_erase_of_mem hi]
    omega

theorem lower_raise {t : ℕ} {y : V β} (hy : y ∈ harmonic β t)
    (ht : 2*t ≤ Fintype.card β) (j : ℕ) (s : Finset β) :
    down (up^[j+1] y) s =
      (((j:ℂ)+1) * ((↑(Fintype.card β - 2*t):ℂ) - j)) * (up^[j] y) s := by
  have h := (mem_harmonic.mp hy).1
  have hd := (mem_harmonic.mp hy).2
  induction j generalizing s with
  | zero =>
    simp only [Function.iterate_zero_apply,Function.iterate_one, Nat.cast_zero, zero_add, one_mul,
      sub_zero, Nat.cast_sub ht, Nat.cast_mul, Nat.cast_ofNat]
    have hc := commute y s
    rw [hd, show up (0 : V β) s = 0 by simp [up], sub_zero] at hc
    rw [hc]
    by_cases hs : s.card = t
    · rw [hs]
    · rw [h s hs,mul_zero,mul_zero]
  | succ j ih =>
    let c := ((j:ℂ)+1) * ((↑(Fintype.card β - 2*t):ℂ) - j)
    have hh : up (down (up^[j+1] y)) s = c * (up^[j+1] y) s := by
      conv_rhs => rw [Function.iterate_succ_apply' up j]
      change ∑ i ∈ s, down (up^[j+1] y) (s.erase i) = c * ∑ i ∈ s, (up^[j] y) (s.erase i)
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => ih _)
    rw [Function.iterate_succ_apply' up (j+1)]
    have hc := commute (up^[j+1] y) s
    rw [hh] at hc
    by_cases hs : s.card = t+(j+1)
    · unfold c at hc
      rw [hs, Nat.cast_sub ht] at hc
      rw [Nat.cast_sub ht]
      push_cast at *
      linear_combination hc
    · rw [raise_support h _ _ hs,mul_zero,mul_zero,sub_zero] at hc
      rw [hc,raise_support h _ _ hs,mul_zero]

def correction (r p : ℕ) (x : V α) (y : V β) (s : Finset α) (u : Finset β) : ℂ :=
  ∑ j ∈ range (r+1), coeff p j * (down^[j] x) s * (up^[j] y) u

def jointDown (f : Finset α → Finset β → ℂ) (s : Finset α) (u : Finset β) : ℂ :=
  down (fun v => f v u) s + down (f s) u

omit [Fintype β] in
theorem correction_support {r t : ℕ} {x : V α} {y : V β}
    (hx : ∀ s, s.card ≠ r → x s = 0) (hy : ∀ u, u.card ≠ t → y u = 0)
    (p : ℕ) (s : Finset α) (u : Finset β) (h : s.card + u.card ≠ r+t) :
    correction r p x y s u = 0 := by
  apply sum_eq_zero
  intro j _
  by_cases hs : s.card+j = r
  · rw [raise_support hy j u (by omega),mul_zero]
  · rw [lower_support hx j s hs,mul_zero,zero_mul]

theorem correction_down {r t : ℕ} {x : V α} {y : V β}
    (hx : ∀ s, s.card ≠ r → x s = 0) (hy : y ∈ harmonic β t)
    (ht : 2*t ≤ Fintype.card β) (hr : r ≤ Fintype.card β - 2*t)
    (s : Finset α) (u : Finset β) :
    jointDown (correction r (Fintype.card β - 2*t) x y) s u = 0 := by
  let p := Fintype.card β - 2*t
  let A (j : ℕ) := coeff p j * (down^[j+1] x) s * (up^[j] y) u
  let B (j : ℕ) := coeff p j * (down^[j] x) s * down (up^[j] y) u
  have ha : down (fun v => correction r p x y v u) s = ∑ j ∈ range (r+1), A j := by
    unfold down correction
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold A
    rw [Function.iterate_succ_apply', down,mul_sum,sum_mul]
  have hb : down (correction r p x y s) u = ∑ j ∈ range (r+1), B j := by
    unfold down correction
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    unfold B
    rw [down,mul_sum]
  have hzero : B 0 = 0 := by simp [B,(mem_harmonic.mp hy).2]
  have hend : A r = 0 := by
    unfold A
    rw [lower_support hx (r+1) s (by omega),mul_zero,zero_mul]
  have hcancel (j : ℕ) (hj : j ∈ range r) : A j + B (j+1) = 0 := by
    have step := coeff_step (p := p) (show j < p from lt_of_lt_of_le (mem_range.mp hj) hr)
    unfold A B
    rw [lower_raise hy ht]
    change _ + _ * (((j:ℂ)+1)*((p:ℂ)-j) * _) = 0
    linear_combination (down^[j+1] x) s * (up^[j] y) u * step
  unfold jointDown
  rw [ha,hb,sum_range_succ, sum_range_succ' B, hzero, hend, add_zero, add_zero,
    ← sum_add_distrib]
  exact sum_eq_zero hcancel

end SpechtRankSeparation.Active
