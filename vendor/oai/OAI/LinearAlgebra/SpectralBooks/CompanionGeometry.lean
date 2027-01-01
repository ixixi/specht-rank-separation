module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Retained the part of the argument used to construct the spectral plane. -/
public import OAI.LinearAlgebra.SpectralBooks.BorderStretchConsequences

@[expose] public section

/- Selected from OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE. -/
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter HyperbolicObstruction

/-- A two-dimensional profile shortening forces a hard subcubic grid in the tree case.
Tree compression then supplies a non-tree spectral metric. -/
theorem hasNonTreeWireMetric_of_profile_grid_stretch (K : Type) [Field K] [Infinite K]
    (stretch : Crossing.HasProfileShortening K 2 → ∃ δ : ℝ, 0 < δ ∧ HardSubcubicGrids K δ) :
    HasNonTreeWireMetric K := by
  by_contra tree
  obtain ⟨δ, pos, hard⟩ := stretch (hasProfileShortening_of_tree tree)
  exact tree (hasNonTreeWireMetric_of_hardSubcubicGrids pos hard)

end SpectralBooks
end LinearAlgebra
end OAI
