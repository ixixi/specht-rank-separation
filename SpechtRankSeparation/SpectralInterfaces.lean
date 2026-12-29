module
public import SpechtRankSeparation.SpectralMatrix
public import SpechtRankSeparation.SpectralWeights
public import SpechtRankSeparation.StrongMixed
public import SpechtRankSeparation.StrongStandalone
public import SpechtRankSeparation.OutsideUniform
public import SpechtRankSeparation.Effective

/-! The various price interfaces are consequences of a single point.
In the wider range the minor still gives a lower bound on the point value. -/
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

theorem outsidePrices (h : φ.MatrixTwo) :
    Outside.Priced (matrixPoint h) (fun e => φ.price e.N e.t (T e.N e.t e.J e.c)) := by
  intro e A I _ _ u X Y Z hw
  exact φ.weighted φ.price_upper X Y Z hw

theorem outside_middle (h : φ.MatrixTwo) (e : Outside.Data)
    (ha : e.N ≤ 3*e.t) (hu : 50*(6*e.J) ≤ 47*e.N)
    (hs : Strong.Supply (6*e.J) e.J (6*e.J*(binEntropy (1/3) + 5/432 * log 3))) :
    0 < φ.price e.N e.t (T e.N e.t e.J e.c) ∧
    6*e.J*(binEntropy (1/3) + 5/432*log 3) +
      (e.N-6*e.J:ℝ)*binEntropy (((e.t:ℝ)-2*e.J)/(e.N-6*e.J)) -
      e.N*binEntropy ((e.t:ℝ)/e.N) - (4 + 1800*log 2) ≤
      log (φ.price e.N e.t (T e.N e.t e.J e.c)) - log e.dim :=
  (outsidePrices h).middle e ha hu hs

def outside (h : φ.MatrixTwo) : Outside.Matrix where
  val := fun t => φ.val t
  copies := fun L _ _ _ t => φ.copies L t
  exponent := φ.exponent h
  weighted := by
    intro e A I _ _ u X Y Z hw
    exact φ.weighted (Point.AtMost.mono φ.price_upper (φ.arank_bound e)) X Y Z hw
  value := fun e => φ.price e.N e.t (T e.N e.t e.J e.c)
  priced := outsidePrices h
  bound := φ.outside_bound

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
