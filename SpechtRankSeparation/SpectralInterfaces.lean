module
public import SpechtRankSeparation.SpectralMatrix
public import SpechtRankSeparation.SpectralWeights
public import SpechtRankSeparation.StrongMixed
public import SpechtRankSeparation.StrongStandalone
public import SpechtRankSeparation.OutsideUniform
public import SpechtRankSeparation.Effective

/-! The various price interfaces are consequences of a single point.
In the wider range only the bound on the right uses asymptotic rank. -/
@[expose] public section
noncomputable section
open Real Module
namespace SpechtRankSeparation.Point
variable {φ : Point}

def matrixPoint (h : φ.MatrixTwo) : MatrixPoint φ.value where
  val := fun t => φ.val t
  copies := fun L _ _ _ t => φ.copies L t
  exponent := φ.exponent h
  weighted := by
    intro e A I _ _ u X Y Z hw
    exact φ.weighted φ.price_upper X Y Z hw

theorem fixed (h : φ.MatrixTwo) : Strong.Fixed φ.value :=
  ⟨⟨matrixPoint h⟩,φ.arank_bound⟩

theorem monotone (h : φ.MatrixTwo) : ArrayMonotone (matrixPoint h) := by
  intro E A I _ _ _ t u X Y Z hw
  exact φ.weighted (φ.upper t) X Y Z hw

def orderPoint (h : φ.MatrixTwo) : Order.Point φ.value where
  toMatrixPoint := matrixPoint h
  many := by
    intro e A I _ _ u X Y Z hw
    exact φ.stacked φ.price_upper X Y Z hw
  array := by
    intro A B I _ _ _ t u X Y Z hw
    exact φ.weighted (φ.upper t) X Y Z hw

def outside (h : φ.MatrixTwo) : Outside.Matrix where
  val := fun t => φ.val t
  copies := fun L _ _ _ t => φ.copies L t
  exponent := φ.exponent h
  weighted := by
    intro e A I _ _ u X Y Z hw
    exact φ.weighted (Point.AtMost.mono φ.price_upper (φ.arank_bound e)) X Y Z hw
  extended := by
    intro e A I _ _ u X Y Z hw
    exact φ.weighted (Point.AtMost.mono φ.price_upper (φ.outside_bound e)) X Y Z hw

theorem multiplicative (h : φ.MatrixTwo) : Strong.Multiplicative (matrixPoint h) := by
  constructor
  · intro e
    exact φ.price_basis (n:=e.N) (t:=e.t) (j:=e.J) (c:=e.c)
      (finBasisOfFinrankEq ℂ e.space (n := e.dim)
        (finrank_harmonic e.ht (by have := e.hN; omega)))
  · intro p q
    let := p.finite
    let := q.finite
    exact φ.tensor p.array q.array
  · intro p n hd
    let := p.finite
    obtain ⟨x,y,z,he⟩ := hd
    have ht : φ.AtMost p.array (Fintype.card (Fin n)) := φ.decomposes x y z he
    rw [Fintype.card_fin] at ht
    exact (φ.lower _).le ht

end SpechtRankSeparation.Point
