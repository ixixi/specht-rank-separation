module
public import SpechtRankSeparation.Sites.Endpoint

@[expose] public section

/-! One equilateral triangle in the Euclidean plane, and its cyclic isometry. -/
noncomputable section
open Finset Real
open scoped Classical
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks SiteTensor

abbrev Plane := Space 2
abbrev xy (a b : ℝ) : Plane := !₂[a,b]
def east := xy (1/16) 0
def west := xy (-1/16) 0
def north := xy 0 (√3/16)

theorem dist_sq_plane (p q : Plane) :
    dist p q ^ 2 = (p 0 - q 0)^2 + (p 1 - q 1)^2 := by
  simp [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, sq_abs,
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))]

theorem tip_shape : Equilateral east west north := by
  have h₁ : dist east west ^ 2 = 1/64 := by
    rw [dist_sq_plane]
    norm_num [east,west,xy]
  have h₂ : dist west north ^ 2 = 1/64 := by
    rw [dist_sq_plane]
    norm_num [west,north,xy,div_pow]
  have h₃ : dist north east ^ 2 = 1/64 := by
    rw [dist_sq_plane]
    norm_num [east,north,xy,div_pow]
  refine ⟨?_,?_,?_⟩
  · nlinarith [dist_nonneg (x:=east) (y:=west)]
  · nlinarith [dist_nonneg (x:=east) (y:=west),dist_nonneg (x:=west) (y:=north)]
  · nlinarith [dist_nonneg (x:=east) (y:=west),dist_nonneg (x:=north) (y:=east)]

def turn (p : Plane) := xy ((-p 0 + √3*p 1)/2 - 1/32) ((-√3*p 0 - p 1)/2 + √3/32)

theorem turn_isometry : Isometry turn := by
  apply Isometry.of_dist_eq
  intro x y
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [dist_sq_plane,dist_sq_plane]
  change ((-x 0 + √3*x 1)/2 - 1/32 - ((-y 0 + √3*y 1)/2 - 1/32))^2 +
    ((-√3*x 0 - x 1)/2 + √3/32 - ((-√3*y 0 - y 1)/2 + √3/32))^2 = _
  ring_nf
  norm_num [Real.sq_sqrt]
  ring

theorem turn_east : turn east = west := by
  ext i
  fin_cases i <;> norm_num [turn,east,west,xy]
  ring

theorem turn_west : turn west = north := by
  ext i
  fin_cases i <;> norm_num [turn,west,north,xy]
  ring

theorem turn_north : turn north = east := by
  ext i
  fin_cases i <;> norm_num [turn,east,north,xy]
  ring_nf
  norm_num
  ring

def SwapTips (P : SpectralPlacementPrices ℂ Plane) : Prop :=
  ∀ T : Raw.{0} (Fin 3) ℂ, P.price T ![east,west,north] =
    P.price T ![west,east,north]

theorem tip_rotation (h : ∀ P : SpectralPlacementPrices ℂ Plane, SwapTips P)
    (P : SpectralPlacementPrices ℂ Plane) (T : Raw.{0} (Fin 3) ℂ) :
    P.price T ![east,west,north] = P.price T ![north,east,west] := by
  rw [h P T]
  let Q := P.pullback turn turn_isometry
  let σ : Fin 3 → Fin 3 := ![0,2,1]
  have ht := h Q (T.group σ)
  rw [← Q.group,← Q.group] at ht
  change P.price T (turn ∘ (![east,west,north] ∘ σ)) =
    P.price T (turn ∘ (![west,east,north] ∘ σ)) at ht
  rw [show turn ∘ (![east,west,north] ∘ σ) = ![west,east,north] by
        funext i
        fin_cases i
        exact turn_east
        exact turn_north
        exact turn_west,
      show turn ∘ (![west,east,north] ∘ σ) = ![north,east,west] by
        funext i
        fin_cases i
        exact turn_west
        exact turn_north
        exact turn_east] at ht
  exact ht

theorem charAt_cyclic (h : ∀ P : SpectralPlacementPrices ℂ Plane, SwapTips P)
    (P : SpectralPlacementPrices ℂ Plane) :
    Cyclic (fromCharacter (charAt P tip_shape)) := by
  intro I J K _ _ _ f
  have hp := tip_rotation h P (raw f)
  rw [charAt_rotate P tip_shape] at hp
  change P.price (raw f) (place tip_shape) = _ at hp
  rw [charAt_price] at hp
  have hm : 0 < width P tip_shape := P.diagonal_pos (place tip_shape)
  have hn := mul_left_cancel₀ hm.ne' hp
  let ψ := fromCharacter (charAt P tip_shape)
  change logb 2 (ψ.val f) = logb 2 (ψ.val (fun j k i => f i j k)) at hn
  by_cases hz : ∀ i j k, f i j k = 0
  · have h0 : f = fun _ _ _ => 0 := by funext i j k; exact hz _ _ _
    rw [h0,Point.zero,Point.zero]
  push Not at hz
  obtain ⟨i,j,k,hijk⟩ := hz
  have h₁ : 0 < ψ.val f := zero_lt_one.trans_le ((ψ.nonzero hijk).le (ψ.upper _))
  have h₂ : 0 < ψ.val (fun j k i => f i j k) :=
    zero_lt_one.trans_le ((ψ.nonzero (f:=fun j k i => f i j k) (x:=j) (y:=k) (z:=i) hijk).le (ψ.upper (fun j k i => f i j k)))
  exact (Real.logb_injOn_pos (by norm_num : (1:ℝ)<2) h₁ h₂ hn).symm

theorem liuSites_of_plane_swap (h : ∀ P : SpectralPlacementPrices ℂ Plane, SwapTips P)
    (P : SpectralPlacementPrices ℂ Plane) :
    ∃ φ : Point, φ.DirectSum ∧ Paper.LiuSites φ :=
  ⟨_, fromCharacter_directSum _, liuSites_of_cycle (charAt_cyclic h P)
    (charAt_two P tip_shape (prices_at_equilateral P _ _ _ tip_shape).2)⟩

end SpechtRankSeparation.Sites
