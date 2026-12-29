module

public import SpechtRankSeparation.Flag
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Fintype.Prod

/-! The integer parameters for the direct construction. Both m and K are 2l. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation.Active

def R (μ : ℝ) (l : ℕ) : ℕ := ⌊μ*l⌋₊
def J (μ : ℝ) (l : ℕ) : ℕ := 4*l*R μ l
def points (b : ℕ) (μ : ℝ) (l : ℕ) : ℕ := 12*b*l^2 + 6*R μ l
def padded (b : ℕ) (μ : ℝ) (l j : ℕ) : ℕ := points b μ l + 6*(j-J μ l)

/-- All blocks have at least one selected point. -/
def Hits {b l : ℕ} (s : Finset (Fin l × Fin b)) : Prop :=
  ∀ i : Fin l, ∃ j : Fin b, (i,j) ∈ s

open scoped Classical in
def blockCount (b l r : ℕ) : ℕ :=
  ((univ.powersetCard r : Finset (Finset (Fin l × Fin b))).filter Hits).card

/-- Used for r ≥ 1. -/
def D (b l r : ℕ) : ℕ := blockCount b l r - blockCount b l (r-1)

theorem R_ge {μ : ℝ} (hm : 1 ≤ μ) (l : ℕ) : l ≤ R μ l := by
  apply Nat.le_floor
  exact le_mul_of_one_le_left (by positivity) hm

theorem round_exists {μ : ℝ} (hm : 1 ≤ μ) (j : ℕ) :
    ∃ l, J μ l ≤ j ∧ j < J μ (l+1) := by
  have hex : ∃ k, j < J μ k := by
    use j+1
    unfold J
    have h := R_ge hm (j+1)
    nlinarith
  let k := Nat.find hex
  have h : j < J μ k := Nat.find_spec hex
  have hk : k ≠ 0 := by
    intro h0
    simp [h0, J] at h
  refine ⟨k-1, le_of_not_gt (Nat.find_min hex (show k-1 < k by omega)), ?_⟩
  rwa [Nat.sub_add_cancel (show 1 ≤ k by omega)]

end SpechtRankSeparation.Active
