module

public import SpechtRankSeparation.ActiveStep

/-! Shortened harmonic lifts, including nonprimitive inputs with
nilpotence degree below the initial layer size. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Split Pools Cube Active
variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

theorem short_down {r t : ℕ} {x : V α} {y : V β}
    (hx : down^[r+1] x = 0) (hy : y ∈ harmonic β t)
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
    rw [hx,Pi.zero_apply,mul_zero,zero_mul]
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

variable {m n N d h t : ℕ}

theorem full_down {x : Input m} (hx : ∀ s, s.card ≠ d → x s = 0) :
    down^[d+1] x = 0 := by
  funext s
  exact lower_support hx _ _ (by omega)

def correct (e : Fin N ≃ Fin m ⊕ Fin n) {x : Input m} (hx : ∀ s, s.card ≠ d → x s = 0)
    (hd : down^[h+1] x = 0) (y : Harmonic n t) (hy : 2*t+h ≤ n) : Harmonic N (d+t) :=
  ⟨combine e (correction h (n-2*t) x y.val),by
    constructor
    · intro S hS
      have := split_card e S
      unfold combine correction
      apply sum_eq_zero
      intro j _
      by_cases hs : (split e S).1.card + j = d
      · rw [raise_support y.property.1 j _ (by omega),mul_zero]
      · rw [lower_support hx j _ hs,mul_zero,zero_mul]
    · funext S
      rw [down_combine]
      have hh : y.val ∈ harmonic (Fin n) t := mem_harmonic.mpr y.property
      have hc := short_down hd hh (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega) (split e S).1 (split e S).2
      rw [Fintype.card_fin] at hc
      exact hc⟩

theorem correct_base (e : Fin N ≃ Fin m ⊕ Fin n) {x : Input m} (hx : ∀ s, s.card ≠ d → x s = 0)
    (hd : down^[h+1] x = 0) (y : Harmonic n t) (hy : 2*t+h ≤ n)
    (s : Finset (Fin N)) (hs : (split e s).1.card = d) :
    (correct e hx hd y hy).val s = prod e x y.val s := by
  simp only [correct,combine,prod,correction]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [coeff]
  · intro j _ hj
    rw [lower_support hx j _ (by omega),mul_zero,zero_mul]

theorem up_mono {y : Input n} (k : ℕ) (s : Finset (Fin n))
    (hs : (up^[k] y) s ≠ 0) : ∃ u ⊆ s, y u ≠ 0 := by
  induction k generalizing s with
  | zero => exact ⟨s,Subset.rfl,hs⟩
  | succ k ih =>
    rw [Function.iterate_succ_apply',up] at hs
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hs
    obtain ⟨u,h₁,h₂⟩ := ih _ hi
    exact ⟨u,h₁.trans (erase_subset _ _),h₂⟩

theorem correct_mono (e : Fin N ≃ Fin m ⊕ Fin n) {x : Input m} (hx : ∀ s, s.card ≠ d → x s = 0)
    (hd : down^[h+1] x = 0) (y : Harmonic n t) (hy : 2*t+h ≤ n)
    (s : Finset (Fin N)) (hs : (correct e hx hd y hy).val s ≠ 0) :
    ∃ u ⊆ (split e s).2, y.val u ≠ 0 := by
  simp only [correct,combine,correction] at hs
  obtain ⟨j,_,hj⟩ := exists_ne_zero_of_sum_ne_zero hs
  exact up_mono j _ (mul_ne_zero_iff.mp hj).2

theorem correct_le (e : Fin N ≃ Fin m ⊕ Fin n) {x : Input m} (hx : ∀ s, s.card ≠ d → x s = 0)
    (hd : down^[h+1] x = 0) (y : Harmonic n t) (hy : 2*t+h ≤ n)
    (s : Finset (Fin N)) (hs : (correct e hx hd y hy).val s ≠ 0) :
    (split e s).1.card ≤ d := by
  obtain ⟨u,hu,hu'⟩ := correct_mono e hx hd y hy s hs
  have := card_le_card hu
  have := split_card e s
  have := by_contra fun he => hu' (y.property.1 _ he)
  have := by_contra fun he => hs ((correct e hx hd y hy).property.1 _ he)
  omega

end SpechtRankSeparation.Bidir
