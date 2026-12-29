module

public import SpechtRankSeparation.Flag
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Tactic.LinearCombination

/-! Commutation on each interval of the Boolean lattice and injectivity below the middle. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation

variable {α : Type} [DecidableEq α] {Ω : Finset α}

def downOn (Ω : Finset α) (x : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ i ∈ Ω \ s, x (insert i s)

theorem commuteOn (x : Finset α → ℂ) (s : Finset α) (hs : s ⊆ Ω) :
    downOn Ω (up x) s - up (downOn Ω x) s =
      (Ω.card - 2*(s.card:ℂ)) * x s := by
  have h₁ : downOn Ω (up x) s = ((Ω \ s).card : ℂ) * x s +
      ∑ i ∈ Ω \ s, ∑ j ∈ s, x (insert i (s.erase j)) := by
    have aux (i) (hi : i ∈ Ω \ s) :
        up x (insert i s) = x s + ∑ j ∈ s, x (insert i (s.erase j)) := by
      have hn := (mem_sdiff.mp hi).2
      rw [up, sum_insert hn, erase_insert hn]
      congr 1
      apply sum_congr rfl
      intro j hj
      rw [erase_insert_of_ne (show i ≠ j from fun e => hn (e.symm ▸ hj))]
    rw [downOn, sum_congr rfl aux, sum_add_distrib, sum_const, nsmul_eq_mul]
  have h₂ : up (downOn Ω x) s = (s.card:ℂ) * x s +
      ∑ j ∈ s, ∑ i ∈ Ω \ s, x (insert i (s.erase j)) := by
    have aux (j) (hj : j ∈ s) :
        downOn Ω x (s.erase j) = x s + ∑ i ∈ Ω \ s, x (insert i (s.erase j)) := by
      have he : Ω \ s.erase j = insert j (Ω \ s) := by
        ext i
        by_cases h : i = j
        · simp [h, hs hj]
        · simp [h]
      rw [downOn, he, sum_insert (by simp [hj]), insert_erase hj]
    rw [up, sum_congr rfl aux, sum_add_distrib, sum_const, nsmul_eq_mul]
  rw [h₁, h₂, sum_comm, card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]
  ring

theorem commute [Fintype α] (x : Finset α → ℂ) (s : Finset α) :
    down (up x) s - up (down x) s = (Fintype.card α - 2*(s.card:ℂ)) * x s := by
  simpa only [card_univ, show downOn (univ : Finset α) = down by rfl] using commuteOn x s (subset_univ s)

theorem commute_bottom [Fintype α] (x : Finset α → ℂ) :
    down (up x) ∅ = (Fintype.card α : ℂ) * x ∅ := by
  simpa [up] using commute x ∅

theorem commute_level {N t : ℕ} (ht : 1 ≤ t) (x : Finset (Fin N) → ℂ)
    (s : Finset (Fin N)) (hs : s.card = t-1) :
    down (up x) s - up (down x) s = ((N:ℂ) - 2*t + 2) * x s := by
  rw [commute, hs, Fintype.card_fin, Nat.cast_sub ht]
  ring


/-- A local eigenvalue identity. Applying the completion operator shifts
the eigenvalue by the degree-dependent commutator. -/
theorem downOn_eigen {x x' : Finset α → ℂ} {k a : ℕ} (h : 2*k ≤ Ω.card)
    (he : ∀ s ⊆ Ω, s.card = k+1 → up x s = -(a:ℂ) * x' s)
    (hD : x = downOn Ω x') :
    ∀ s ⊆ Ω, s.card = k → up (downOn Ω x) s = -((a+(Ω.card-2*k) : ℕ):ℂ) * x s := by
  intro s hs hk
  have hh : downOn Ω (up x) s = -(a:ℂ) * x s := by
    unfold downOn
    rw [show x s = downOn Ω x' s by rw [← hD], downOn, mul_sum]
    apply sum_congr rfl
    intro i hi
    apply he _ (insert_subset (mem_sdiff.mp hi).1 hs)
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hk]
  have hc := commuteOn x s hs
  rw [hh, hk] at hc
  rw [Nat.cast_add, Nat.cast_sub h, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -hc

theorem no_negative_eigen (x : Finset α → ℂ) {k a : ℕ}
    (h : 2*k ≤ Ω.card) (ha : 0 < a)
    (he : ∀ s ⊆ Ω, s.card = k → up (downOn Ω x) s = -(a:ℂ) * x s) :
    ∀ s ⊆ Ω, s.card = k → x s = 0 := by
  induction k generalizing a x with
  | zero =>
    intro s hs hk
    have hh := he s hs hk
    have : up (downOn Ω x) s = 0 := by simp [up, card_eq_zero.mp hk]
    rw [this, eq_comm, mul_eq_zero] at hh
    exact hh.resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne'))
  | succ k ih =>
    have hk : 2*k ≤ Ω.card := by omega
    have hm := downOn_eigen hk he rfl
    have hzero := ih (downOn Ω x) hk (by omega) hm
    intro s hs hs'
    have hh := he s hs hs'
    have : up (downOn Ω x) s = 0 := by
      apply sum_eq_zero
      intro i hi
      exact hzero _ ((erase_subset i s).trans hs) (by rw [card_erase_of_mem hi, hs']; rfl)
    rw [this, eq_comm, mul_eq_zero] at hh
    exact hh.resolve_left (neg_ne_zero.mpr (Nat.cast_ne_zero.mpr ha.ne'))

/-- Works on the full ground set and after deleting one block. -/
theorem up_injectiveOn (x : Finset α → ℂ) {k : ℕ} (h : 2*k < Ω.card)
    (he : ∀ s ⊆ Ω, s.card = k+1 → up x s = 0) :
    ∀ s ⊆ Ω, s.card = k → x s = 0 := by
  apply no_negative_eigen x h.le (Nat.sub_pos_of_lt h)
  intro s hs hk
  have hh : downOn Ω (up x) s = 0 := by
    apply sum_eq_zero
    intro i hi
    apply he _ (insert_subset (mem_sdiff.mp hi).1 hs)
    rw [card_insert_of_notMem (mem_sdiff.mp hi).2, hk]
  have hc := commuteOn x s hs
  rw [hh, hk] at hc
  rw [Nat.cast_sub h.le, Nat.cast_mul, Nat.cast_ofNat]
  linear_combination -hc

end SpechtRankSeparation
