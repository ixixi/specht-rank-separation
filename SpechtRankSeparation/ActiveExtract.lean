module

public import SpechtRankSeparation.Flag

/-! The top coefficient after restriction. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation

theorem extract_top {N t J : ℕ} {α β γ : Type} {X : α → Harmonic N t}
    {Y : β → Harmonic N t} {Z : γ → Harmonic N t}
    (hlower : ∀ i < J, ∀ a b c, F N t i (X a) (Y b) (Z c) = 0)
    (coeff : ℕ → ℂ) (a : α) (b : β) (c : γ) :
    T N t J coeff (X a) (Y b) (Z c) = coeff J * F N t J (X a) (Y b) (Z c) := by
  rw [T, sum_range_succ, sum_eq_zero, zero_add]
  intro i hi
  rw [hlower i (mem_range.mp hi), mul_zero]

end SpechtRankSeparation
