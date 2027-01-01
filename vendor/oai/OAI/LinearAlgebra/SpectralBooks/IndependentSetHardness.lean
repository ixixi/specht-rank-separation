module
/- Extracted for the spectral plane proof. Retained the polynomial projections argument. Omitted the unused choice table and signed witness results. -/
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
public import OAI.LinearAlgebra.SpectralBooks.BorderCircuitProjection
public import OAI.LinearAlgebra.SpectralBooks.ProjectionGrowth
public import OAI.LinearAlgebra.SpectralBooks.IndependentSetGraph.IndependentSetCompleteGraphs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/-! # Stretched-exponential hardness of subcubic bipartite independent-set grids

A polynomial-size projection at every larger order transfers a border-size
exponent to the corresponding homogeneous graph polynomials. The source order
for target order `N` is the integer part of the inverse polynomial growth law.
-/

namespace OAI
namespace LinearAlgebra
namespace SpectralBooks

open OAI.MatrixMultiplication

noncomputable section
section
open Filter
open scoped Classical

structure SubcubicGrid (N : ℕ) where
  m : ℕ
  k : ℕ
  order : m + k = N
  edge : Fin m → Fin k → Prop
  row_degree : ∀ i, Fintype.card {j // edge i j} ≤ 3
  col_degree : ∀ j, Fintype.card {i // edge i j} ≤ 3

/-- In each sufficiently large order the degree component of the graph polynomial
has the stated border-size lower bound. -/
def HardSubcubicGrids (F : Type*) [Field F] (δ : ℝ) : Prop :=
  ∃ G : (N : ℕ) → SubcubicGrid N, ∀ᶠ N : ℕ in atTop,
    DegreeBorderSizeAtLeast N ((2:ℝ)^((N:ℝ)^δ)) (IndependentSetGrid.polynomial (R := F) (G N).edge)

namespace IndependentSetGraph

theorem GridProjection.borderSize_le {F σ : Type*} [Field F] {N : ℕ} {f : MvPolynomial σ F}
    (G : GridProjection F σ f N) (d : ℕ) :
    degreeBorderSize d f ≤ 2*(N+1)^2*degreeBorderSize N (IndependentSetGrid.polynomial (R := F) G.edge) := by
  have hh := IndependentSetGrid.polynomial_isHomogeneous (R := F) G.edge
  rw [G.size_eq] at hh
  have h := degreeBorderSize_projection_le N d G.pin _ hh
  change degreeBorderSize d (IndependentSetGraph.project G.pin _) ≤ _ at h
  simpa only [G.identity] using h

private def GridProjection.grid {R σ : Type*} [CommRing R] {N : ℕ} {f : MvPolynomial σ R}
    (G : GridProjection R σ f N) : SubcubicGrid N :=
  ⟨G.m, G.k, G.size_eq, G.edge, G.row_degree, G.col_degree⟩

private def fallbackGrid (N : ℕ) : SubcubicGrid N :=
  ⟨N, 0, Nat.add_zero _, fun _ _ => False, by simp, by simp⟩

/-- Projecting a stretched-exponentially hard family from the grids at each
larger order gives the graph lower bound at all sufficiently large orders. -/
theorem hardSubcubicGrids_of_polynomial_projections {F : Type*} [Field F] {σ : ℕ → Type*}
    (f : (n : ℕ) → MvPolynomial (σ n) F) {A b : ℕ} (hA : 0 < A) (hb : 0 < b)
    (projected : ∀ᶠ n : ℕ in atTop, ∀ N : ℕ, A*n^b ≤ N → Nonempty (GridProjection F (σ n) (f n) N))
    {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) (hgap : δ < ε / b)
    (hlower : ∀ᶠ n : ℕ in atTop, DegreeBorderSizeAtLeast n ((2:ℝ)^((n:ℝ)^ε)) (f n)) :
    HardSubcubicGrids F δ := by
  classical
  have hAr : 0 < (A:ℝ) := by exact_mod_cast hA
  have hbr : 0 < (b:ℝ) := by exact_mod_cast hb
  let n := paddingIndex (A := (A:ℝ)) (b := (b:ℝ))
  let good (N : ℕ) := Nonempty (GridProjection F (σ (n N)) (f (n N)) N)
  have eventually_good : ∀ᶠ N : ℕ in atTop, good N := by
    filter_upwards [(paddingIndex_tendsto hAr hbr).eventually projected] with N hp
    apply hp
    have bound := paddingIndex_bound hAr hbr N
    rw [Real.rpow_natCast] at bound
    exact_mod_cast bound
  let G (N : ℕ) : SubcubicGrid N := if hp : good N then hp.some.grid else fallbackGrid N
  refine ⟨G, ?_⟩
  let source (i : ℕ) := degreeBorderSize i (f i)
  let target (N : ℕ) := degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge)
  apply borderSize_lower_of_indexed_padding (source := source) (target := target) hAr hbr
    (C := 2) (by norm_num) hε hδ hgap hlower
  filter_upwards [eventually_good] with N hp
  have hbnd := (hp.some.borderSize_le (n N))
  change (degreeBorderSize (n N) (f (n N)) : ℝ) ≤ 2 * ((N:ℝ)+1)^2 *
    (1+(degreeBorderSize N (IndependentSetGrid.polynomial (R := F) (G N).edge) : ℝ))
  dsimp only [G]
  rw [dite_eq_left hp]
  exact_mod_cast hbnd.trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ 1))

end IndependentSetGraph
end

end

end SpectralBooks
end LinearAlgebra
end OAI
