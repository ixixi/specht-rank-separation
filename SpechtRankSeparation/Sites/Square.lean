module
public import SpechtRankSeparation.Sites.Reflection
public import SpechtRankSeparation.Sites.Grid
public import OAI.LinearAlgebra.SpectralBooks.BinaryJointConvexity
public import OAI.LinearAlgebra.SpectralBooks.FiniteIntervalExtension
public import OAI.LinearAlgebra.SpectralBooks.GridCubeExtension
public import OAI.LinearAlgebra.SpectralBooks.CrossDistance
public import OAI.LinearAlgebra.SpectralBooks.FinitePlaneCriterion

@[expose] public section

/-! Reflection symmetry in the spectral plane. The two private copies
of a doubled square have exactly the old prices at half scale, doubled.
Use the reflected distances between exterior sites on matching normals. -/
noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.HyperbolicObstruction
open OAI.LinearAlgebra.SpectralBooks.Book

theorem chart_across {Y : Type} [MetricSpace Y] (P : SpectralPlacementPrices ℂ Y)
    (hY : CATZero Y) (C : SpectralCubeCharts (Fin 2) P) :
    oppositeDistance (C.chart false) (C.chart true) := by
  let e : Plane := EuclideanSpace.single 0 1
  let v₀ : LiftSphere Plane := ⟨horizontal e, mem_sphere_zero_iff_norm.mpr
    (by simp [e,horizontal])⟩
  have hj : P.JointlyConvexDiagonal hY := P.jointlyConvexDiagonal_of_raw hY (rawDiagonalJointConvexity ℂ)
  have hcmp (p : Plane) (hp : p ∈ upperUnitCubeFacet (0 : Fin 2))
      (_ : ∀ j, j ≠ 0 → p j ∈ Ioo (-1 : ℝ) 1) (r : ℝ) (hr : r ∈ Ioc (0 : ℝ) 1) :
      FacetOutwardComparison (widthSphereMeasure v₀) (0 : Fin 2)
        (fun w => dist (C.chart true w) (C.chart false (p + r • e))) := by
    exact spectral_facetOutwardComparison (ι:= Fin 2) (z:=p + r • e)
      P hY hj _ _ 0 v₀ (C.dist_eq false) (C.dist_eq true) C.agree C.corner_union
      (Ultrafilter.of atTop) (Ultrafilter.of_le atTop) (fun n => (1:ℝ)/(n+1))
      (by intro n; positivity) tendsto_one_div_add_atTop_nhds_zero_nat
      (outward_tip_mem_coordinateCube_two hp ⟨hr.1.le, hr.2⟩)
  intro p hp r s hr hs
  simpa only [dist_self,zero_pow (by decide : 2 ≠ 0),zero_add] using
    doubled_cube_cross_distance (widthSphereMeasure v₀) (isCAT0_of_catZero hY)
      (C.dist_eq false) (C.dist_eq true) C.agree hcmp hp hp hr hs

theorem swapTips (H : SpectralPlacementPrices ℂ Plane) : SwapTips H := by
  have hflat : ∀ (S : Finset Plane) (hs : S.Nonempty), H.diagonal S = meanWidth S hs := by
    intro S hs
    have hE := innerProductSpace_catZero Plane
    simpa using H.flatDiagonalLaw_isometry hE (H.jointlyConvexDiagonal_of_raw hE
      (rawDiagonalJointConvexity ℂ)) isometry_id S hs
  have hm : HasFiniteMidpointExtensions ℂ := SpectralPlacementPrices.exists_finite_midpoint_extension
  have hC : ∀ (Y : Type) [MetricSpace Y] [CompleteSpace Y], SpectralPlacementPrices ℂ Y →
      IsGeodesic Y → CATZero Y := fun _ _ _ Q h => Q.catZero h
  obtain ⟨X, m, Q, hX, ⟨G⟩⟩ :=
    exists_catZero_realizedGridDoubling H hflat (hm.exists_catZero_extension hC)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  let o n := G.place n gridCenter
  let P := SpectralPlacementPrices.metricLimit (o:=o) U Q
  let C := G.spectralCubeCharts hflat U (Ultrafilter.of_le _) hX
  have hp (k : Bool) : chartPrices H P (C.chart k) := by
    intro T p hc
    exact limit_private G hflat U (Ultrafilter.of_le _) k T p hc
  exact swap_of_charts H P _ _ (hp false) (hp true) (C.dist_eq false)
    (chart_across P (MetricLimit.catZero hX) C)

theorem liuSites_of_plane (H : SpectralPlacementPrices ℂ Plane) :
    ∃ φ : Point, φ.DirectSum ∧ Paper.LiuSites φ :=
  liuSites_of_plane_swap swapTips H

theorem liuSites_of_nonTree (h : HasNonTreeWireMetric ℂ) :
    ∃ φ : Point, φ.DirectSum ∧ Paper.LiuSites φ :=
  liuSites_of_plane (exists_jointly_convex_spectral_plane h).choose

end SpechtRankSeparation.Sites
