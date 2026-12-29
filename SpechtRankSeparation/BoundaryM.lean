module
public import SpechtRankSeparation.OutsideRelations
public import SpechtRankSeparation.OutsideBoundary
public import SpechtRankSeparation.Operator

@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.BoundaryWork
open Outside Split

def triple (a b : ℂ) : Harmonic 3 1 :=
  ⟨fun s => if s.card = 1 then (if 0 ∈ s then a else if 1 ∈ s then b else -(a+b))
    else 0, by
    constructor
    · intro s hs
      simp [hs]
    · funext s
      by_cases hs : s = ∅
      · subst s
        simp [down, Fin.sum_univ_three]
      apply sum_eq_zero
      intro i hi
      have h : (insert i s).card ≠ 1 := by
        rw [card_insert_of_notMem (mem_compl.mp hi)]
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        omega
      simp [h]⟩

def firstM := triple 1 0
def receiver := triple 1 (-1)

lemma new_triple : F 3 1 0 firstM receiver receiver = 1 := by
  simp [F,powersetCard_one,sum_map,Fin.sum_univ_three,firstM,receiver,triple]

variable {N n t : ℕ} (σ : Fin N ≃ Fin n ⊕ Fin 3)
  (x y z : Harmonic n t)

lemma M_coefficient (j : ℕ) :
    F N (t+1) j (attach σ (rfl : t+1 = t+1) firstM x) (attach σ (rfl : t+1 = t+1) receiver y)
      (attach σ (rfl : t+1 = t+1) receiver z) = F n t j x y z := by
  change F N (t+1) j (join σ (rfl : t+1 = t+1) x firstM) (join σ (rfl : t+1 = t+1) y receiver)
    (join σ (rfl : t+1 = t+1) z receiver) = _
  rw [join_F, sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_self _)),
    Nat.sub_self, new_triple, mul_one]
  intro i hi hij
  have hlt : i < j := by have := mem_range.mp hi; omega
  rw [F_above firstM receiver receiver (j := j-i) (by omega), mul_zero]

theorem letter_M :
    series (attach σ (rfl : t+1 = t+1) firstM x) (attach σ (rfl : t+1 = t+1) receiver y) (attach σ (rfl : t+1 = t+1) receiver z) =
      Operator.letter false (series x y z) := by
  change _ = X * series x y z
  unfold series
  rw [mul_sum]
  have hsub : range (t/2+1) ⊆ range ((t+1)/2+1) := range_mono (by omega)
  rw [← sum_subset hsub]
  · apply sum_congr rfl
    intro j hj
    have := mem_range.mp hj
    rw [M_coefficient, show t+1-2*j = t-2*j+1 by omega, pow_succ]
    ring
  · intro j _ hj
    have hn : t < 2*j := by simp at hj; omega
    rw [M_coefficient, F_above x y z hn, map_zero, zero_mul]

end SpechtRankSeparation.BoundaryWork
