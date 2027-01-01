module
public import SpechtRankSeparation.SpectralMatrix
public import SpechtRankSeparation.DirectSum
public import OAI.LinearAlgebra.MatrixExponent.RankCriterion

@[expose] public section

/-! The coefficient equations for the square matrix product.
Tensor powers use a cyclic third edge, while RankLE uses the output position. -/
noncomputable section
open Finset OAI.LinearAlgebra.MatrixExponent
namespace SpechtRankSeparation.MatrixCoordinates

def bits (n : ℕ) : Fin (2^n) ≃ (Fin n → Fin 2) := Fintype.equivOfCardEq (by simp)

def pair (n : ℕ) (x : Pos (2^n)) (i : Fin n) : Fin 2 × Fin 2 :=
  (bits n x.1 i,bits n x.2 i)

lemma power (n : ℕ) (x y z : Pos (2^n)) :
    ∏ i, matrix (Fin 2) (pair n x i) (pair n y i) (pair n z.swap i) =
      if x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2 then 1 else 0 := by
  have he : (∀ i, bits n x.1 i = bits n z.1 i ∧ bits n x.2 i = bits n y.1 i ∧
      bits n y.2 i = bits n z.2 i) ↔ (x.1 = z.1 ∧ x.2 = y.1 ∧ y.2 = z.2) := by
    rw [forall_and,forall_and,← funext_iff,← funext_iff,← funext_iff]
    simp
  split
  · rename_i h
    exact prod_eq_one fun i _ => ite_eq_left (he.mpr h i)
  rename_i h
  obtain ⟨i,hi⟩ := not_forall.mp (mt he.mp h)
  exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem rankLE (n r : ℕ) (a b c : Fin r → (Fin n → Fin 2 × Fin 2) → ℂ)
    (h : ∀ x y z, ∏ i, matrix (Fin 2) (x i) (y i) (z i) =
      ∑ j, a j x * b j y * c j z) : RankLE ℂ (2^n) r := by
  refine ⟨fun i x => a i (pair n x),fun i y => b i (pair n y),
    fun i z => c i (pair n z.swap),?_⟩
  intro x y z
  rw [← h,power]

theorem power_lower (hω : 9/4 ≤ omega ℂ) (n r : ℕ) (hn : 0 < n)
    (a b c : Fin r → (Fin n → Fin 2 × Fin 2) → ℂ)
    (h : ∀ x y z, ∏ i, matrix (Fin 2) (x i) (y i) (z i) =
      ∑ j, a j x * b j y * c j z) : ((2:ℝ)^(9/4:ℝ))^n ≤ (r:ℝ) := by
  have h₂ : 2 ≤ 2^n := by exact Nat.le_self_pow hn.ne' 2
  by_contra! hr
  apply hω.not_gt
  refine omega_lt_of_rank h₂ (rankLE n r a b c h) ?_
  rw [Nat.cast_pow,Nat.cast_ofNat,← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2),
    mul_comm,Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2)]
  exact hr

theorem spectrum (hω : 9/4 ≤ omega ℂ) :
    ∃ φ : Point, φ.DirectSum ∧ φ.MatrixTwo :=
  Point.exists_directSum (matrix (Fin 2)) (Real.one_le_rpow (by norm_num) (by norm_num))
    (power_lower hω)

end SpechtRankSeparation.MatrixCoordinates
