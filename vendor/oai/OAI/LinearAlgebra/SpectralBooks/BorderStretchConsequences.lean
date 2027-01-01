module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Retained the part of the argument used to construct the spectral plane. -/
public import OAI.LinearAlgebra.SpectralBooks.WireMetricBaseChange
public import OAI.LinearAlgebra.SpectralBooks.TreeGridCompression
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

@[expose] public section

/- Selected from OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE. -/
namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

/-- A small algebraically closed reference field exists for every characteristic. -/
theorem exists_algebraicallyClosed_reference {p : ℕ} (hp : p.Prime ∨ p = 0) :
    ∃ (K : Type) (_ : Field K), IsAlgClosed K ∧ CharP K p := by
  rcases hp with hp | rfl
  · let : Fact p.Prime := ⟨hp⟩
    exact ⟨AlgebraicClosure (ZMod p), inferInstance, inferInstance, inferInstance⟩
  · exact ⟨AlgebraicClosure ℚ, inferInstance, inferInstance, inferInstance⟩

end SpectralBooks
end LinearAlgebra
end OAI
