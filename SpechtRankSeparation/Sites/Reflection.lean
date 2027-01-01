module
public import SpechtRankSeparation.Sites.Translation
public import OAI.LinearAlgebra.SpectralBooks.FacetCube

@[expose] public section

/-! A short segment connecting the two outer slabs interchanges a pair
of vertices. The price is constant on its initial part by translation.
Convexity gives one inequality, and the reverse configuration gives equality. -/
noncomputable section
open Finset Real Set
open scoped Classical
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks SiteTensor

def nearSpine (p : Plane) : Prop := p 0 ∈ Icc (-1/16 : ℝ) (1/16) ∧
  p 1 ∈ Icc (-1/2 : ℝ) (1/2)

def pushOut (p : Plane) (s : ℝ) := (2:ℝ) • p + xy (1+s) 0

def rootPoint (p : Plane) := xy 1 (2*p 1)

theorem root_facet (p : Plane) (hp : nearSpine p) : rootPoint p ∈ upperUnitCubeFacet 0 := by
  refine ⟨fun j => ?_,rfl⟩
  fin_cases j
  · change (1:ℝ) ∈ Icc (-1 : ℝ) 1
    constructor <;> norm_num
  · change 2*p 1 ∈ Icc (-1 : ℝ) 1
    constructor <;> linarith only [hp.2.1,hp.2.2]

theorem push_cube (p : Plane) (hp : nearSpine p) {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (1/2)) :
    pushOut p s ∈ coordinateCube (Fin 2) 2 := by
  intro j
  fin_cases j
  · change 2*p 0 + (1+s) ∈ Icc (-2 : ℝ) 2
    constructor <;> linarith only [hp.1.1,hp.1.2,hs.1,hs.2]
  · change 2*p 1 + 0 ∈ Icc (-2 : ℝ) 2
    constructor <;> linarith only [hp.2.1,hp.2.2]

theorem push_eq (p : Plane) (s : ℝ) :
    pushOut p s = rootPoint p + (s + 2*p 0) • EuclideanSpace.single 0 1 := by
  ext i
  fin_cases i <;> simp [pushOut,rootPoint,xy]
  ring

theorem push_gap (p : Plane) :
    dist (pushOut p (1/4)) (pushOut p (1/2)) = (1/4 : ℝ) := by
  apply (sq_eq_sq₀ dist_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mp
  rw [dist_sq_plane]
  simp [pushOut,xy]
  ring

variable {Y : Type} [MetricSpace Y] (H : SpectralPlacementPrices ℂ Plane)
    (Q : SpectralPlacementPrices ℂ Y) (b c : Plane → Y)

def chartPrices (f : Plane → Y) : Prop :=
  ∀ (T : Raw.{0} (Fin 3) ℂ) (x : Fin 3 → Plane), (∀ i, x i ∈ coordinateCube (Fin 2) 2) →
    Q.price T (f ∘ x) = 2 * H.price T (fun i => (1/2 : ℝ) • x i)

theorem pushed_price (hb : chartPrices H Q b)
    (T : Raw.{0} (Fin 3) ℂ) (x : Fin 3 → Plane) (hx : ∀ i, nearSpine (x i))
    {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (1/2)) :
    Q.price T (fun i => b (pushOut (x i) s)) = 2 * H.price T x := by
  refine (hb T _ (fun i => push_cube (x i) (hx i) hs)).trans ?_
  have he (p : Plane) : (1/2 : ℝ) • pushOut p s = p + (1/2 : ℝ) • xy (1+s) 0 := by
    rw [pushOut,smul_add,smul_smul]
    norm_num
  simp_rw [he]
  rw [translate_price]

def oppositeDistance : Prop :=
  ∀ (p : Plane), p ∈ upperUnitCubeFacet 0 → ∀ (r s : ℝ),
    r ∈ Icc (0:ℝ) 1 → s ∈ Icc (0:ℝ) 1 →
    dist (b (p + r • EuclideanSpace.single 0 1)) (c (p + s • EuclideanSpace.single 0 1)) ^ 2 =
      (r+s)^2

theorem across (hab : oppositeDistance b c) (p q : Plane) (hp : nearSpine p)
    (hq : nearSpine q) (h₀ : p 0 = -q 0) (h₁ : p 1 = q 1)
    {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (1/2)) :
    dist (b (pushOut p s)) (c (pushOut q (1/2))) = s + 1/2 := by
  have he : rootPoint q = rootPoint p := by rw [rootPoint,rootPoint,h₁]
  apply (sq_eq_sq₀ dist_nonneg (by linarith only [hs.1] : 0 ≤ s + 1/2)).mp
  rw [push_eq,push_eq,he,hab _ (root_facet p hp)]
  · rw [h₀]
    ring
  · constructor <;> linarith only [hp.1.1,hp.1.2,hs.1,hs.2]
  · constructor <;> linarith only [hq.1.1,hq.1.2]

theorem reflection_le
    (hb : chartPrices H Q b) (hc : chartPrices H Q c)
    (hd : ∀ x ∈ coordinateCube (Fin 2) 2, ∀ y ∈ coordinateCube (Fin 2) 2,
      dist (b x) (b y) = dist x y)
    (hab : oppositeDistance b c)
    (T : Raw.{0} (Fin 3) ℂ) (x y : Fin 3 → Plane)
    (hx : ∀ i, nearSpine (x i)) (hy : ∀ i, nearSpine (y i))
    (h₀ : ∀ i, x i 0 = -y i 0) (h₁ : ∀ i, x i 1 = y i 1) :
    H.price T x ≤ H.price T y := by
  have hs : (1/2 : ℝ) ∈ Icc (1/4 : ℝ) (1/2) := by constructor <;> norm_num
  have ht : (1/4 : ℝ) ∈ Icc (1/4 : ℝ) (1/2) := by constructor <;> norm_num
  have hr (i : Fin 3) {s : ℝ} (hs : s ∈ Icc (1/4 : ℝ) (1/2)) := across b c hab (x i) (y i) (hx i) (hy i) (h₀ i) (h₁ i) hs
  have hv := Q.price_le_of_common_fraction T
    (fun i => b (pushOut (x i) (1/2))) (fun i => b (pushOut (x i) (1/4)))
    (fun i => c (pushOut (y i) (1/2))) (1/4) (by constructor <;> norm_num)
    (fun i => by
      rw [hd _ (push_cube _ (hx i) ht) _ (push_cube _ (hx i) hs),push_gap,hr i hs]
      norm_num)
    (fun i => by rw [hr i ht,hr i hs]; norm_num)
  rw [pushed_price H Q b hb T x hx ht,pushed_price H Q b hb T x hx hs,
      pushed_price H Q c hc T y hy hs] at hv
  linarith only [hv]

theorem swap_of_charts
    (hb : chartPrices H Q b) (hc : chartPrices H Q c)
    (hd : ∀ x ∈ coordinateCube (Fin 2) 2, ∀ y ∈ coordinateCube (Fin 2) 2,
      dist (b x) (b y) = dist x y)
    (hab : oppositeDistance b c) : SwapTips H := by
  let x := ![east,west,north]
  let y := ![west,east,north]
  have hz : nearSpine north := by
    have hs := Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num)
    change (0:ℝ) ∈ Icc (-1/16 : ℝ) (1/16) ∧ √3/16 ∈ Icc (-1/2 : ℝ) (1/2)
    refine ⟨by constructor <;> norm_num,?_⟩
    constructor <;> nlinarith
  have he : nearSpine east := by norm_num [east,nearSpine,xy]
  have hw : nearSpine west := by norm_num [west,nearSpine,xy]
  have hx (i : Fin 3) : nearSpine (x i) := by fin_cases i; exact he; exact hw; exact hz
  have hy (i : Fin 3) : nearSpine (y i) := by fin_cases i; exact hw; exact he; exact hz
  have h₀ (i : Fin 3) : x i 0 = -y i 0 := by
    fin_cases i <;> norm_num [x,y,east,west,north,xy]
  have h₁ (i : Fin 3) : x i 1 = y i 1 := by fin_cases i <;> rfl
  intro T
  exact le_antisymm (reflection_le H Q b c hb hc hd hab T x y hx hy h₀ h₁)
    (reflection_le H Q b c hb hc hd hab T y x hy hx
      (fun i => by rw [h₀, neg_neg]) (fun i => (h₁ i).symm))

end SpechtRankSeparation.Sites
