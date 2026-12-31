module

public import SpechtRankExponents.Duality.Point

/-! Additivity on block sums distinguishes the classical spectrum from
the class of points sufficient for the comparison inequalities. -/
@[expose] public section
noncomputable section
open SpechtRankExponents.Duality
namespace SpechtRankSeparation.Point

def DirectSum (φ : Point) : Prop :=
  ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
    φ.val (blockSum f g) = φ.val f + φ.val g

theorem exists_directSum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (X : I → J → K → ℂ) {R : ℝ} (hr : 1 ≤ R)
    (H : ∀ n r : ℕ, 0 < n → ∀ (a : Fin r → (Fin n → I) → ℂ)
      (b : Fin r → (Fin n → J) → ℂ) (c : Fin r → (Fin n → K) → ℂ),
      (∀ x y z, ∏ k, X (x k) (y k) (z k) = ∑ i, a i x * b i y * c i z) → R^n ≤ (r:ℝ)) :
    ∃ φ : Point, φ.DirectSum ∧ R ≤ φ.val X := by
  obtain ⟨F,hF,h⟩ := character_of_power_bound X hr H
  refine ⟨asPoint F hF,?_,h⟩
  intro I J K L M N i j k l m n f g
  exact asPoint_add F hF f g

end SpechtRankSeparation.Point
