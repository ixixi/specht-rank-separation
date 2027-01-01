module
public import SpechtRankSeparation.Gap
public import SpechtRankSeparation.MatrixResults
public import SpechtRankSeparation.Sites.Square
public import OAI.LinearAlgebra.SpectralBooks.EveryField

@[expose] public section

/-! A common point for the balanced partition arrays and the rank theorems
at the last layer and throughout the extended density range. -/
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Paper

theorem partition_point : ∃ ψ : Point, ψ.DirectSum ∧ LiuSites ψ :=
  Sites.liuSites_of_nonTree
    (OAI.LinearAlgebra.SpectralBooks.nonTreeWireMetric_every_field ℂ)

theorem endpoint :
    ∃ C : ℝ, ∀ e : Entry, e.N = 6*e.J →
      6*e.J - C*√(e.J*logb 2 (e.J+1)) ≤ logb 2 (arank e) ∧
      logb 2 (arank e) ≤ logb 2 (rank e) ∧ logb 2 (rank e) ≤ logb 2 (symRank e) ∧
      logb 2 (symRank e) ≤ 6*e.J := by
  obtain ⟨_,_,hψ⟩ := partition_point
  exact sharp hψ

/-- The exponent of the ratio on two forms on the very same Specht module. -/
theorem exponential_gap (R S : Entry → ℝ)
    (hr : R = arank ∨ R = rank ∨ R = symRank)
    (hs : S = arank ∨ S = rank ∨ S = symRank) :
    0 < 1 - binEntropy (1/3) / log 2 ∧
    Tendsto (fun n => logb 2 (R (terminal n) / S (initial n)) / (terminal n).N)
      atTop (𝓝 (1 - binEntropy (1/3) / log 2)) := by
  obtain ⟨_,_,hψ⟩ := partition_point
  exact ⟨gap_positive,gap_of_sites hψ R S hr hs⟩

theorem extension :
    ∃ C : ℝ, ∀ e : Outside.Data,
      ThreeInjective (T e.N e.t e.J e.c) ∧
      Outside.scale₂ e / 17 - C ≤ logb 2 (Outside.arank e / e.dim) ∧
      logb 2 (Outside.arank e / e.dim) ≤ logb 2 (Outside.rank e / e.dim) ∧
      logb 2 (Outside.rank e / e.dim) ≤ logb 2 (Outside.symRank e / e.dim) ∧
      logb 2 (Outside.symRank e / e.dim) ≤ Outside.scale₂ e + logb 2 (33/16) := by
  obtain ⟨_,_,hψ⟩ := partition_point
  obtain ⟨_,_,hφ⟩ := matrix_point
  exact extended hφ hψ

theorem extension_invariant :
    ∃ C : ℝ, ∀ {N t : ℕ}, 1 ≤ t → 50*t ≤ 17*N →
      ∀ f : Invariants N t, f ≠ 0 →
      ∃ e : Outside.Data, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      Outside.scale₂ e / 17 - C ≤ logb 2 (Outside.arank e / e.dim) ∧
      logb 2 (Outside.arank e / e.dim) ≤ logb 2 (Outside.rank e / e.dim) ∧
      logb 2 (Outside.rank e / e.dim) ≤ logb 2 (Outside.symRank e / e.dim) ∧
      logb 2 (Outside.symRank e / e.dim) ≤ Outside.scale₂ e + logb 2 (33/16) := by
  obtain ⟨_,_,hψ⟩ := partition_point
  obtain ⟨_,_,hφ⟩ := matrix_point
  exact extended_invariant hφ hψ

theorem extension_scales (R : Outside.Data → ℝ)
    (hr : R = Outside.arank ∨ R = Outside.rank ∨ R = Outside.symRank) (x : ℕ → Outside.Data) :
    (BddAbove (Set.range fun n => Outside.normRatio R (x n)) ↔
      BddAbove (Set.range fun n => Outside.scale₂ (x n))) ∧
    (Tendsto (fun n => Outside.normRatio R (x n)) atTop atTop ↔
      Tendsto (fun n => Outside.scale₂ (x n)) atTop atTop) := by
  obtain ⟨_,_,hψ⟩ := partition_point
  obtain ⟨_,_,hφ⟩ := matrix_point
  exact extended_scales hφ hψ R hr x

end SpechtRankSeparation.Paper
