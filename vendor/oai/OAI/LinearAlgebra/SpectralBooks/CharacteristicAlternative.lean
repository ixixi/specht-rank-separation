module
/- Extracted for the spectral plane proof. Retained the spectral axis extension condition and the missing flat argument. -/
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
public import OAI.LinearAlgebra.SpectralBooks.AbsoluteTensorRank
public import OAI.LinearAlgebra.SpectralBooks.ProfileShortening
public import OAI.LinearAlgebra.SpectralBooks.SpectralAxisComparison
public import OAI.LinearAlgebra.SpectralBooks.SpectralCrossingShortening

@[expose] public section

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

open Filter

universe v

/-- The price-preserving realization of the marked sites used from the CAT(0) extension theorem.
Every nonzero tensor on the old sites retains its normalized log price. -/
def HasSpectralAxisExtensions (F : Type*) [Field F] (D : ℕ) : Prop :=
  ∀ φ : Crossing.AxisSpectrum F D, ∃ (X : Type v) (metric : MetricSpace X),
    letI := metric
    ∃ (_ : HyperbolicObstruction.CATZero X) (P : SpectralPlacementPrices F X)
        (y : Crossing.AxisSite D → X),
      ∀ T : SiteTensor.Raw.{0} (Crossing.AxisSite D) F, T.coeff ≠ 0 →
        P.price T y = Real.logb 2 (φ.val (SiteTensor.ofRaw T) : ℝ)

/-- The missing-flat branch produces a genuine finite fixed-format shortening. -/
theorem shortenedCrossing_of_no_flat (F : Type*) [Field F] {D : ℕ} (hD : 2 ≤ D)
    (extend : HasSpectralAxisExtensions.{v} F D)
    (missing : ¬ Nonempty (SpectralPlacementPrices F (EuclideanSpace ℝ (Fin D)))) :
    ∃ m : ℕ, 0 < m ∧ Crossing.ShortenedCrossing F D m := by
  apply Crossing.exists_shortenedCrossing_of_spectral_gap hD
  intro φ
  obtain ⟨X, metric, hcat, P, y, hold⟩ := extend φ
  let := metric
  exact Crossing.exists_strict_wire_of_missing_flat (by omega) φ P hcat y hold missing


end SpectralBooks
end LinearAlgebra
end OAI
