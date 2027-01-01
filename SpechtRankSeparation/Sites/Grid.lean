module
public import SpechtRankSeparation.Sites.Translation
public import OAI.LinearAlgebra.SpectralBooks.DiagonalMonotonicity
public import OAI.LinearAlgebra.SpectralBooks.IntersectingSubmodularity
public import OAI.LinearAlgebra.SpectralBooks.GridTensorDoubling
public import OAI.LinearAlgebra.SpectralBooks.SpectralMetricLimit

@[expose] public section

/-! Private-grid equality for arbitrary placed tensors, followed by the
ultralimit on the two copies of the doubled square. -/
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks SiteTensor
open OAI.HyperbolicObstruction

variable {I : Type} [Fintype I] {X : ℕ → Type} [∀ n, MetricSpace (X n)]
    {H : SpectralPlacementPrices ℂ Plane} {Q : ∀ n, SpectralPlacementPrices ℂ (X n)}
    (G : RealizedGridDoubling H Q)
include G

theorem grid_private (n : ℕ) (k : Bool) (T : Raw.{0} I ℂ)
    (v : I → cubeGrid (Fin 2) n) :
    (Q n).price T (G.place n ∘ (gridLabel k ∘ v)) =
      2 * H.price T (fun i => (1/2 : ℝ) • (v i : Plane)) := by
  by_cases hT : T.coeff = 0
  · rw [(Q n).zero_tensor _ hT, H.zero_tensor _ hT, mul_zero]
  let σ := gridLabel k ∘ v
  have hs (i : DoubledGridSite (Fin 2) n) (hi : i ∉ gridLabels (Fin 2) n k) :
      Subsingleton ((T.group σ).Leg i) := by
    have : IsEmpty {j : I // σ j = i} := ⟨fun j => hi (j.property ▸
      mem_image_of_mem (gridLabel k) (mem_univ (v j.val)))⟩
    exact inferInstanceAs (Subsingleton ((j : {j : I // σ j = i}) → T.Leg j.val))
  have h := G.private_eq n k (T.group σ) ((T.group_ne_zero_iff _).mpr hT) hs
  change (Q n).price T (G.place n ∘ σ) = _
  rw [(Q n).group,h,sumGridTensorPrices,← H.group,← H.group,← H.group]
  cases k <;> simp [σ, Function.comp_def,H.collapsed,two_mul]

theorem limit_private
    (hflat : ∀ (S : Finset Plane) (hs : S.Nonempty), H.diagonal S = meanWidth S hs)
    (U : Ultrafilter ℕ) (hU : (U : Filter ℕ) ≤ atTop)
    (k : Bool) (T : Raw.{0} I ℂ) (p : I → Plane) (hp : ∀ i, p i ∈ coordinateCube (Fin 2) 2) :
    let F := (G.gridPrices hflat (fun n _ _ _ h => (Q n).diagonal_mono h)
      (fun n => (Q n).intersectingSubmodular)).family
    (SpectralPlacementPrices.metricLimit (o:=fun n => G.place n gridCenter) U Q).price T
      (F.chart U k ∘ p) = 2 * H.price T (fun i => (1/2 : ℝ) • p i) := by
  intro F
  apply tendsto_nhds_unique (SpectralPlacementPrices.metricLimit_price_tendsto U Q T
    (fun i => F.gridSection U k (p i)))
  let v (n : ℕ) (i : I) := (1/2 : ℝ) • gridPoint n (p i)
  have hh : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 ((1/2 : ℝ) • p i)) :=
    fun i => (tendsto_gridPoint (hp i)).const_smul _
  refine (((placement_tendsto H T (p:=fun i => (1/2 : ℝ) • p i) (v:=v) hh).const_mul
    2).mono_left hU).congr (fun n => ?_)
  exact (grid_private G n k T (fun i => ⟨_, gridPoint_mem n (p i)⟩)).symm

end SpechtRankSeparation.Sites
