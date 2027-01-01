module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Combinatorics.Pigeonhole
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.Logic.Equiv.Fintype
public import OAI.Computability.VPVNP.RAMSortLayers
public import OAI.Computability.VPVNP.RAMSortCorrect
public import OAI.Computability.VPVNP.RAMSortPerm
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.ToLin

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverFrameCompactness

/-!
# Compactness of the averages on a homogeneous frame space

Small right translations move a continuous function little in the sup norm,
uniformly on a compact frame space. For a translation-equivariant contraction
the same bound holds for every Cesàro average. Open orbit maps then give
equicontinuity, so Arzelà–Ascoli supplies compactness in the sup norm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open BoundedContinuousFunction Filter Finset Set
open scoped Topology

private theorem norm_iter_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (j : ℕ) :
    ‖P^[j] f‖ ≤ ‖f‖ := by
  induction j with
  | zero => rfl
  | succ j ih => rw [Function.iterate_succ_apply']; exact (hP _).trans ih

/-- Averages of iterates of a contraction preserve the sup-norm bound. -/
theorem norm_mean_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖mean P f n‖ ≤ ‖f‖ := by
  rw [mean, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  calc
    _ ≤ ((n : ℝ) + 1)⁻¹ * ∑ j ∈ range (n+1), ‖f‖ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_iter_le P hP f j))
    _ = _ := by simp [nsmul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]

private theorem mean_sub {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : E →L[ℝ] E) (f g : E) (n : ℕ) :
    mean P (f - g) n = mean P f n - mean P g n := by
  have h (i : ℕ) : P^[i] (f - g) = P^[i] f - P^[i] g := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [Function.iterate_succ_apply' P, ih, map_sub]
  simp only [mean, h, sum_sub_distrib, smul_sub]

variable {X G : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace G] [One G]

/-- Right translation of a bounded continuous function by a motion of the host. -/
noncomputable def translate (move : X → G → X) (hmove : Continuous (Function.uncurry move))
    (g : G) (f : X →ᵇ ℝ) : X →ᵇ ℝ :=
  mkOfCompact ⟨fun x => f (move x g), f.continuous.comp (hmove.comp (continuous_id.prodMk
    continuous_const))⟩

omit [One G] in
private theorem mean_translate (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ))
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f))
    (g : G) (f : X →ᵇ ℝ) (n : ℕ) :
    mean P (translate move hm g f) n = translate move hm g (mean P f n) := by
  have h (j : ℕ) : P^[j] (translate move hm g f) = translate move hm g (P^[j] f) := by
    induction j with
    | zero => rfl
    | succ j ih => simp only [Function.iterate_succ_apply' P, ih, heq]
  ext x
  simp only [mean, h]
  simp [translate, BoundedContinuousFunction.sum_apply]

/-- Translation equivariance of the operator controls all translated Cesàro averages. -/
theorem averages_equicontinuous (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    Equicontinuous (fun (n : ℕ) (x : X) => mean P f n x) := by
  intro x
  rw [Metric.equicontinuousAt_iff_right]
  intro ε hε
  let good : Set (X × G) := {p | dist (f p.1) (f (move p.1 p.2)) < ε}
  have ho : IsOpen good := isOpen_lt ((f.continuous.comp continuous_fst).dist
    (f.continuous.comp hm)) continuous_const
  obtain ⟨U, V, _, hv, hu, hone, huv⟩ := generalized_tube_lemma isCompact_univ
    (isCompact_singleton (x := (1:G))) ho (by
      rintro ⟨x,g⟩ ⟨_, rfl : g = 1⟩; simpa [good, h1] using hε)
  have hs : move x '' V ∈ 𝓝 x := (hop x V hv).mem_nhds ⟨1, hone rfl, h1 _⟩
  filter_upwards [hs] with y hy
  obtain ⟨g, hg, rfl⟩ := hy
  intro n
  have hdist : dist f (translate move hm g f) < ε :=
    (BoundedContinuousFunction.dist_lt_iff_of_compact hε).mpr
      (fun z => huv (show (z, g) ∈ U ×ˢ V from ⟨hu (mem_univ z), hg⟩))
  calc
    dist (mean P f n x) (mean P f n (move x g))
      ≤ dist (mean P f n) (translate move hm g (mean P f n)) :=
        BoundedContinuousFunction.dist_coe_le_dist (f := mean P f n) (g := translate move hm g (mean P f n)) x
    _ = ‖mean P (f - translate move hm g f) n‖ := by
      rw [← mean_translate move hm P heq, dist_eq_norm, mean_sub]
    _ ≤ ‖f - translate move hm g f‖ := norm_mean_le P hP _ _
    _ < ε := by rwa [← dist_eq_norm]

/-- Relative compactness in the uniform norm of all the frame averages. -/
theorem averages_compact (move : X → G → X) (hm : Continuous (Function.uncurry move))
    (h1 : ∀ x, move x 1 = x) (hop : ∀ x, IsOpenMap (move x))
    (P : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ)) (hP : ∀ f, ‖P f‖ ≤ ‖f‖)
    (heq : ∀ g f, P (translate move hm g f) = translate move hm g (P f)) (f : X →ᵇ ℝ) :
    IsCompact (closure (Set.range (mean P f))) := by
  apply BoundedContinuousFunction.arzela_ascoli (Icc (-‖f‖) ‖f‖) isCompact_Icc
  · rintro _ x ⟨n, rfl⟩
    have h := (BoundedContinuousFunction.norm_coe_le_norm (mean P f n) x).trans
      (norm_mean_le P hP f n)
    exact abs_le.mp h
  · intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(Metric.equicontinuousAt_iff_right.mp
      (averages_equicontinuous move hm h1 hop P hP heq f x)) ε hε] with y h
    rintro ⟨_,n,rfl⟩
    exact h n

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochBisectors

/-!
# Turning hyperbolic bisectors into finite geodesic sides

A hyperbolic bisector in the half-plane is vertical or a Euclidean
semicircle centered on the real axis. Both have explicit unit-speed
parametrizations. On a compact lifted tile the inverse parameter is
bounded, so only a finite-length portion of each line is needed in
the boundary strip estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Set Metric

private theorem bounded_parameter {K : Set UpperHalfPlane} (hK : IsCompact K)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) :
    ∃ T ≥ 0, ∀ z ∈ K, |t z| ≤ T := by
  obtain ⟨T,hT⟩ := (isBounded_iff_subset_closedBall (0 : ℝ)).mp (hK.image ht).isBounded
  refine ⟨max T 0, le_max_right _ _, ?_⟩
  intro z hz
  have hh := hT (mem_image_of_mem t hz)
  exact (show |t z| ≤ T by simpa [mem_closedBall, Real.dist_eq] using hh).trans (le_max_left _ _)

private theorem bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    {Γ : ℝ → UpperHalfPlane} (hΓ : Isometry Γ)
    (t : UpperHalfPlane → ℝ) (ht : Continuous t) (bisector : Set UpperHalfPlane)
    (h : ∀ z ∈ bisector, Γ (t z) = z) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K ∩ bisector, ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  obtain ⟨T,hT,hbound⟩ := bounded_parameter hK t ht
  let γ (s : ℝ) := Γ (s-T)
  refine ⟨2*T, by positivity, γ, Isometry.of_dist_eq (fun x y => ?_), ?_⟩
  · simp only [γ, hΓ.dist_eq, Real.dist_eq]
    congr 1
    ring
  · intro z hz
    obtain ⟨ha,hb⟩ := abs_le.mp (hbound z hz.1)
    exact ⟨t z+T, ⟨by linarith, by linarith⟩, by simp [γ, h z hz.2]⟩

/-- The compact part of any vertical bisector lies on a bounded unit-speed side. -/
theorem vertical_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K) (a : ℝ) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, z.re = a → ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := UpperHalfPlane.mk ⟨a, Real.exp t⟩ (exp_pos t)
  let t (z : UpperHalfPlane) := log z.im
  have hΓ : Isometry Γ := UpperHalfPlane.isometry_vertical_line _
  have ht : Continuous t := UpperHalfPlane.continuous_im.log (fun z => z.im_ne_zero)
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | z.re = a}
    (fun z hz => UpperHalfPlane.ext_re_im hz.symm (Real.exp_log z.im_pos))
  exact ⟨L,hL,γ,hi,fun z hz he => h z ⟨hz,he⟩⟩

/-- The spatial x-axis of the hyperboloid maps to the Euclidean unit
semicircle, at unit hyperbolic speed. -/
private theorem unit_semicircle (t : ℝ) :
    (tangentLine 1 t).re = Real.sinh t / Real.cosh t ∧
    (tangentLine 1 t).im = 1 / Real.cosh t := by
  have hv : Real.sinh t • (1 : ℂ) = ((Real.sinh t : ℝ) : ℂ) := by
    rw [Complex.real_smul, mul_one]
  have h : timeCoord (((Real.sinh t : ℝ) : ℂ)) = cosh t := by
    rw [timeCoord, Complex.ofReal_re, Complex.ofReal_im, zero_pow two_ne_zero, add_zero,
      ← Real.cosh_sq', Real.sqrt_sq (cosh_pos _).le]
  change ((Real.sinh t • (1:ℂ)).re / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _) ∧
    (1 / (timeCoord _ - (Real.sinh t • (1:ℂ)).im) = _)
  rw [hv, h, Complex.ofReal_re, Complex.ofReal_im, sub_zero]
  exact ⟨rfl,rfl⟩

/-- The compact part of any Euclidean semicircle centered on the real axis
lies on a bounded unit-speed hyperbolic side. -/
theorem semicircle_bounded_arc {K : Set UpperHalfPlane} (hK : IsCompact K)
    (a R : ℝ) (hR : 0 < R) :
    ∃ L ≥ 0, ∃ γ : ℝ → UpperHalfPlane, Isometry γ ∧
      ∀ z ∈ K, (z.re-a)^2 + z.im^2 = R^2 →
        ∃ s ∈ Icc (0 : ℝ) L, γ s = z := by
  let Γ (t : ℝ) := a +ᵥ ((⟨R,hR⟩ : {r : ℝ // 0 < r}) • tangentLine 1 t)
  let t (z : UpperHalfPlane) := Real.arsinh ((z.re-a)/z.im)
  have hg : Isometry (tangentLine 1) :=
    Isometry.of_dist_eq fun u v => dist_tangentLine _ (by simp) u v
  have hΓ : Isometry Γ :=
    (UpperHalfPlane.isometry_real_vadd a).comp ((UpperHalfPlane.isometry_pos_mul _).comp hg)
  have ht : Continuous t := Real.continuous_arsinh.comp
    ((UpperHalfPlane.continuous_re.sub continuous_const).div UpperHalfPlane.continuous_im
      (fun z => z.im_ne_zero))
  have he (z : UpperHalfPlane) (hz : (z.re-a)^2 + z.im^2 = R^2) : Γ (t z) = z := by
    have hc : Real.cosh (t z) = R / z.im := by
      dsimp [t]
      rw [cosh_arsinh]
      apply (sq_eq_sq₀ (sqrt_nonneg _) (div_pos hR z.im_pos).le).mp
      rw [sq_sqrt (by positivity)]
      field_simp
      linarith only [hz]
    have hs : Real.sinh (t z) = (z.re-a)/z.im := by simp [t]
    apply UpperHalfPlane.ext_re_im
    · simp only [Γ, UpperHalfPlane.vadd_re, UpperHalfPlane.pos_real_re, (unit_semicircle (t z)).1, hc, hs]
      field_simp
      ring
    · simp only [Γ, UpperHalfPlane.vadd_im, UpperHalfPlane.pos_real_im, (unit_semicircle (t z)).2, hc]
      field_simp
  obtain ⟨L,hL,γ,hi,h⟩ := bounded_arc hK hΓ t ht {z | (z.re-a)^2 + z.im^2 = R^2} he
  exact ⟨L,hL,γ,hi,fun z hz e => h z ⟨hz,e⟩⟩

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCongestion

/-!
# Simultaneous congestion in the two-leg routing of Proposition 7.2

Each wire chooses its intermediate site uniformly and independently. A wire visits a given
site at most twice. Averaging the sum of exponential loads over all choices gives a single
routing that satisfies the logarithmic bound at every site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

private theorem exp_visit_le (a : ℕ) (ha : a ≤ 2) :
    Real.exp (a : ℝ) ≤ 1 + 4 * a := by
  interval_cases a
  · simp
  · norm_num
    linarith [Real.exp_one_lt_three]
  · norm_num
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_three, Real.exp_pos 1,
      mul_self_le_mul_self (Real.exp_pos 1).le Real.exp_one_lt_three.le]

private theorem site_moment_bound {W I : Type*} [Fintype W] [Fintype I] [Nonempty I]
    (a : W → I → ℕ) (ha : ∀ w i, a w i ≤ 2) (μ : ℝ)
    (hmean : (∑ w, (∑ i, (a w i : ℝ)) / Fintype.card I) ≤ μ) :
    (∑ c : W → I, Real.exp (∑ w, (a w (c w) : ℝ))) ≤
      (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
  classical
  let m (w : W) := (∑ i, (a w i : ℝ)) / Fintype.card I
  have hcard : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hm (w : W) : 0 ≤ m w := by dsimp [m]; positivity
  have hsum (w : W) :
      (∑ i, Real.exp (a w i : ℝ)) ≤ Fintype.card I * (1 + 4 * m w) := by
    calc
      _ ≤ ∑ i, (1 + 4 * (a w i : ℝ)) := sum_le_sum fun i _ ↦ exp_visit_le _ (ha w i)
      _ = _ := by
        rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum]
        dsimp [m]
        field_simp
  calc
    _ = ∏ w, ∑ i, Real.exp (a w i : ℝ) := by
      simp only [Real.exp_sum, Fintype.prod_sum]
    _ ≤ ∏ w, (Fintype.card I * (1 + 4 * m w)) :=
      prod_le_prod₀ (fun w _ ↦ sum_nonneg fun i _ ↦ (Real.exp_pos _).le) (fun w _ ↦ hsum w)
    _ = (Fintype.card (W → I) : ℝ) * ∏ w, (1 + 4 * m w) := by
      simp [prod_mul_distrib]
    _ ≤ (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply (Real.prod_one_add_le_exp_sum univ (fun w ↦ mul_nonneg (by norm_num) (hm w))).trans
      rw [← mul_sum]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hmean (by norm_num))

/-- Independent intermediate choices can be fixed so all sites simultaneously have load
at most four times the largest expected load plus the natural logarithm of the site count. -/
theorem exists_low_congestion {W S I : Type*} [Fintype W] [Fintype S] [Fintype I]
    [Nonempty S] [Nonempty I] (load : W → S → I → ℕ) (μ : ℝ)
    (htwo : ∀ w s i, load w s i ≤ 2)
    (hmean : ∀ s, (∑ w, (∑ i, (load w s i : ℝ)) / Fintype.card I) ≤ μ) :
    ∃ choice : W → I, ∀ s, (∑ w, (load w s (choice w) : ℝ)) ≤
      4 * μ + Real.log (Fintype.card S) := by
  classical
  let moment (c : W → I) (s : S) := Real.exp (∑ w, (load w s (c w) : ℝ))
  let bound := (Fintype.card S : ℝ) * Real.exp (4 * μ)
  have htot : (∑ c, ∑ s, moment c s) ≤ ∑ _c : W → I, bound := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _s : S, (Fintype.card (W → I) : ℝ) * Real.exp (4 * μ) :=
        sum_le_sum fun s _ ↦ site_moment_bound (fun w i ↦ load w s i)
          (fun w i ↦ htwo w s i) μ (hmean s)
      _ = _ := by simp [bound, mul_left_comm]
  obtain ⟨choice, _, hchoice⟩ := exists_le_of_sum_le univ_nonempty htot
  refine ⟨choice, fun s ↦ Real.exp_le_exp.mp ?_⟩
  calc
    _ = moment choice s := rfl
    _ ≤ ∑ j, moment choice j := single_le_sum (f := moment choice) (fun j _ ↦ (Real.exp_pos _).le) (mem_univ s)
    _ ≤ bound := hchoice
    _ = _ := by rw [Real.exp_add, Real.exp_log (Nat.cast_pos.mpr Fintype.card_pos), mul_comm]

/-- The two translated simple paths of every wire admit a simultaneous choice of intermediate
sites. The bound uses the per-endpoint multiplicity and the maximum number of sites per leg. -/
theorem exists_low_congestion_routes {G W : Type*} [Group G] [Fintype G] [DecidableEq G]
    [Fintype W] (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w ↦ left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w ↦ right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) :
    ∃ middle : W → G, ∀ site : G, (∑ w, (routeVisit path left right w site (middle w) : ℝ))
      ≤ 8 * k * h + Real.log (Fintype.card G) := by
  obtain ⟨middle, hm⟩ := exists_low_congestion (routeVisit path left right) (2 * k * h : ℕ)
    (routeVisit_le_two path left right) (routeVisit_mean_le path left right k h hleft hright hpath)
  refine ⟨middle, fun site ↦ (hm site).trans_eq ?_⟩
  push_cast
  ring

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseFanout

/-! # Splitting shared Boolean variables into bit wires

A constraint can refer to the same Boolean variable as many other constraints.
For each variable make a chain of ternary equality tensors, one for each use.
An external variable is pinned at its first endpoint. The first bit of a private
chain is summed freely. Every choice of private variables extends uniquely to
an assignment of nonzero equality factors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open scoped BigOperators Classical
open Crossing

/-- Incidence list of local factors on visible and private variables.
The slots of the factors are listed exactly once among the uses of their variables. -/
structure Layout (X W T : Type) where
  /-- Number of bit arguments to each local factor. -/
  arity : T → ℕ
  /-- Number of occurrences of each variable, possibly zero. -/
  fanout : X ⊕ W → ℕ
  /-- Assignment of variable occurrences to the slots of factors. -/
  slots : (Σ u, Fin (fanout u)) ≃ (Σ t, Fin (arity t))

namespace Layout

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]
variable (L : Layout X W T)

/-- A junction that distributes a variable to one occurrence in a local factor. -/
abbrev Use := Σ u, Fin (L.fanout u)

/-- Successive wires that carry a variable past its junctions. -/
abbrev Spine := Σ u, Fin (L.fanout u + 1)

/-- The factor vertices, initial endpoints, junctions and final endpoints. -/
abbrev Site := T ⊕ ((X ⊕ W) ⊕ (L.Use ⊕ (X ⊕ W)))

/-- The chain wires and the separate wires from junctions to factor occurrences. -/
abbrev Edge := L.Spine ⊕ L.Use

private abbrev start (u : X ⊕ W) : L.Site := .inr (.inl u)
private abbrev junction (j : L.Use) : L.Site := .inr (.inr (.inl j))
private abbrev finish (u : X ⊕ W) : L.Site := .inr (.inr (.inr u))

/-- The graph with one bit per internal wire and per external port. -/
noncomputable abbrev network : Crossing.Network 0 X (fun _ => 1) where
  Site := L.Site
  Edge := L.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun j => Fin.cases (L.start j.1) (fun i => L.junction ⟨j.1, i⟩) j.2) L.junction
  dst := Sum.elim (fun j => Fin.lastCases (L.finish j.1) (fun i => L.junction ⟨j.1, i⟩) j.2)
    (fun j => .inl (L.slots j).1)
  width _ := 1
  attach x := L.start (.inl x)
  position _ := 0
  in_ball _ := by simp

variable {R : Type*} [CommSemiring R]

/-- Original factor values before splitting variables into wire occurrences. -/
abbrev Factors (R : Type*) := (t : T) → (Fin (L.arity t) → Bool) → R

/-- The original contraction, summed over the private variables only. -/
noncomputable def contract (f : L.Factors R) (x : X → Bool) : R :=
  ∑ w : W → Bool, ∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1

private theorem wire_dst_factor (t : T) (i : Fin (L.arity t)) :
    L.network.dst (.inr (L.slots.symm ⟨t,i⟩)) = .inl t := by simp [network]

/-- Tables for the original factors and the new unary, binary and ternary copy sites. -/
noncomputable def tables (f : L.Factors R) : L.network.Tables R
  | .inl t => fun a _ => f t fun i =>
    a ⟨.inr (L.slots.symm ⟨t,i⟩), Or.inr (L.wire_dst_factor t i)⟩ 0
  | .inr (.inl (.inl x)) => fun a ports =>
    if a ⟨.inl ⟨.inl x,0⟩, Or.inl (by simp [network])⟩ 0 = ports ⟨x,rfl⟩ 0 then 1 else 0
  | .inr (.inl (.inr _)) => fun _ _ => 1
  | .inr (.inr (.inl ⟨u,i⟩)) => fun a _ =>
    let prev := a ⟨.inl ⟨u,i.castSucc⟩, Or.inr (by simp [network])⟩ 0
    let next := a ⟨.inl ⟨u,i.succ⟩, Or.inl (by simp [network])⟩ 0
    let leaf := a ⟨.inr ⟨u,i⟩, Or.inl rfl⟩ 0
    if prev = next ∧ prev = leaf then 1 else 0
  | .inr (.inr (.inr _)) => fun _ _ => 1

/-- The unique wire assignment induced by the original variable values. -/
def wires (x : X → Bool) (w : W → Bool) : L.network.Assignment :=
  fun e _ => Sum.elim (fun j : L.Spine => Sum.elim x w j.1)
    (fun j : L.Use => Sum.elim x w j.1) e

private noncomputable def extract (a : L.network.Assignment) (j : W) : Bool :=
  a (.inl ⟨.inr j, 0⟩) 0

private def Consistent (x : X → Bool) (a : L.network.Assignment) : Prop :=
  (∀ i : X, a (.inl ⟨.inl i,0⟩) 0 = x i) ∧ ∀ j : L.Use,
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inl ⟨j.1,j.2.succ⟩) 0 ∧
    a (.inl ⟨j.1,j.2.castSucc⟩) 0 = a (.inr j) 0

private theorem consistent_wires (x : X → Bool) (w : W → Bool) :
    L.Consistent x (L.wires x w) := ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩

private theorem wires_extract (x : X → Bool) (a : L.network.Assignment)
    (h : L.Consistent x a) : L.wires x (L.extract a) = a := by
  have hc (u : X ⊕ W) (i : Fin (L.fanout u + 1)) :
      Sum.elim x (L.extract a) u = a (.inl ⟨u,i⟩) 0 := by
    induction i using Fin.induction with
    | zero => cases u with
      | inl j => exact (h.1 j).symm
      | inr j => rfl
    | succ i ih => exact ih.trans (h.2 ⟨u,i⟩).1
  funext e b
  have hb : b = 0 := Subsingleton.elim ..
  subst b
  cases e with
  | inl j => exact hc j.1 j.2
  | inr j => exact (hc j.1 j.2.castSucc).trans (h.2 j).2

private theorem product_read (f : L.Factors R) (x : X → Bool) (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if L.Consistent x a then ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0 := by
  classical
  simp only [network, Network.read, Fintype.prod_sum_type, tables, Finset.prod_const_one,
    mul_one, Consistent]
  simp [Finset.prod_boole, ← ite_and, mul_ite]
  congr 1
  exact propext and_comm

/-- Summing the network wires gives exactly the original contraction, over any commutative
semiring. Copying a variable adds no multiplicity. -/
theorem network_value (f : L.Factors R) (x : X → Bool) :
    L.network.value (L.tables f) (fun i _ => x i) = L.contract f x := by
  classical
  trans ∑ a : L.network.Assignment, if L.Consistent x a then
    ∏ t, f t (fun i => a (.inr (L.slots.symm ⟨t,i⟩)) 0) else 0
  · unfold Network.value
    apply Finset.sum_congr _ fun a _ => L.product_read f x a
    ext
    simp
  unfold contract
  rw [← Finset.sum_filter]
  apply Finset.sum_bij' (fun a _ => L.extract a) (fun w _ => L.wires x w)
  · intro _ _; exact Finset.mem_univ _
  · intro _ _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, L.consistent_wires ..⟩
  · intro a h; exact L.wires_extract x a (Finset.mem_filter.mp h).2
  · intro _ _; rfl
  · intro a h
    have hw := L.wires_extract x a (Finset.mem_filter.mp h).2
    apply Finset.prod_congr rfl
    intro t _
    apply congrArg (f t)
    funext i
    exact (congrFun (congrFun hw (.inr (L.slots.symm ⟨t,i⟩))) 0).symm

/-- If the original factor tests force one private assignment, splitting all occurrences
preserves its coefficient and forces the corresponding internal wire assignment. This
identity also applies when the distinguished coefficient is zero. -/
theorem product_read_of_unique (f : L.Factors R) (x : X → Bool) (w₀ : W → Bool) (c : R)
    (hf : ∀ w : W → Bool,
      (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = if w = w₀ then c else 0)
    (a : L.network.Assignment) :
    (∏ v, L.network.read (L.tables f) a (fun i _ => x i) v) =
      if a = L.wires x w₀ then c else 0 := by
  classical
  rw [L.product_read]
  by_cases ha : L.Consistent x a
  · rw [ite_eq_left ha]
    let w := L.extract a
    have hw : L.wires x w = a := L.wires_extract x a ha
    rw [← hw]
    change (∏ t, f t fun i => Sum.elim x w (L.slots.symm ⟨t,i⟩).1) = _
    rw [hf]
    by_cases he : w = w₀
    · simp [he]
    · have hne : L.wires x w ≠ L.wires x w₀ := fun h => he (congrArg L.extract h)
      simp [he, hne]
  · have hne : a ≠ L.wires x w₀ := fun h => ha (h ▸ L.consistent_wires x w₀)
    simp [ha, hne]

end Layout
end ParseBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BitVolume

/-!
# Degree and volume of bit networks

A bit wire has one binary index. A loop supplies two local ports at its
site, and an open wire supplies one local port at its attachment site.
The volume counts vertices and wires, including the external wires.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}

/-- Volume of a network with one bit on every cable and every external port. -/
def bitVolume (N : Network D P bits) : ℕ :=
  Fintype.card N.Site + Fintype.card N.Edge + Fintype.card P

open scoped Classical in
/-- Degree counts incidences, even if the two ends of a cable have the same site. -/
noncomputable def bitDegree (N : Network D P bits) (v : N.Site) : ℕ :=
  (Finset.univ.filter (fun e : P ⊕ N.Edge × Bool =>
    Sum.elim N.attach (fun eb => if eb.2 then N.dst eb.1 else N.src eb.1) e = v)).card

/-- Each index carries a single bit, and no site has more than three ports. -/
def Trivalent (N : Network D P (fun _ => 1)) : Prop :=
  (∀ e, N.width e = 1) ∧ ∀ v, N.bitDegree v ≤ 3

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchScalarExtension

/-! # Specialization of a network over the integer parameter ring -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open Crossing

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Apply a coefficient map to each local table entry, preserving the physical wiring. -/
def mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) : N.Tables S :=
  fun v a x => f (t v a x)

/-- The equality of formal query polynomials from Lemma 2.3 specializes in every
characteristic. Scalar extensions and parameter substitutions commute with the
full finite contraction, including shared-index summation. -/
theorem value_mapTables (N : Network D P bits) (f : R →+* S) (t : N.Tables R) (x : Ports bits) :
    N.value (N.mapTables f t) x = f (N.value t x) := by
  classical
  simp only [Network.value, Network.read, mapTables, map_sum, map_prod]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchSort

/-!
# Batched Boolean sorting of binary parse records

Each of Batcher's addressed layers emits one comparison per record and then
uses its shared output to multiplex every bit of that record. The resulting
ordered Boolean DAG has linear cost in the total number of bits per layer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Live bits in a padded batch of fixed-width records. -/
abbrev Pins (b w : ℕ) := Fin (2 ^ b) × Fin w

variable {σ : Type*} [Fintype σ] {b w : ℕ}

private theorem step_size {τ ρ : Type*} [Fintype τ] [Fintype ρ]
    (f : Frame σ τ) (es : ρ → Expr τ) :
    (f.step es).size = f.size + ∑ j, (es j).size := by
  simp only [Frame.step, Frame.size, CircuitBatch.Frame.step_gate_count_sum,
    StatementCircuit.Expr.size_rename]
  congr 1
  exact (Fintype.equivFin ρ).symm.sum_comp (fun j => (es j).size)

private def mate (j : ℕ) (hj : j < b) (i : Fin (2 ^ b)) : Fin (2 ^ b) :=
  ⟨partner j i.val, partner_lt i.isLt hj⟩

private def flags (j : ℕ) (hj : j < b) : Pins b w ⊕ Fin (2 ^ b) → Expr (Pins b w)
  | .inl z => .input z
  | .inr i => leExpr (fun k => (i, k)) (fun k => (mate j hj i, k))

private def move (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    Expr (Pins b w ⊕ Fin (2 ^ b)) :=
  let p := mate j hj i.1
  let first := if i.1.val < p.val then dir i.1.val else !(dir i.1.val)
  let own : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl i)
  let other : Expr (Pins b w ⊕ Fin (2 ^ b)) := .input (.inl (p, i.2))
  if first then mux (.input (.inr i.1)) own other else mux (.input (.inr i.1)) other own

/-- One addressed comparator layer. The first expression batch computes the
comparison flags. The second reads them by fanout to route each payload bit. -/
noncomputable def layer (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) : Frame σ (Pins b w) := (f.step (flags j hj)).step (move j hj dir)

private theorem flags_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) :
    (f.step (flags j hj)).size = f.size + 2 ^ b * (16 * w + 1) := by
  rw [step_size, Fintype.sum_sum_type]
  simp only [flags, StatementCircuit.Expr.size, leExpr_size, Finset.sum_const, Finset.card_univ,
    Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

private theorem move_size (j : ℕ) (hj : j < b) (dir : ℕ → Bool) (i : Pins b w) :
    (move j hj dir i).size = 8 := by
  dsimp only [move]
  split <;> split <;> rfl

/-- Exact gate count of a layer in the AND/OR/NOT fragment. -/
theorem layer_size (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    (layer f j hj dir).size = f.size + 2 ^ b * (24 * w + 1) := by
  simp only [layer, step_size (f.step (flags j hj)), flags_size, move_size, Finset.sum_const,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  ring

/-- The live bits decode to the indicated integer array on the padded block. -/
def Represents (f : Frame σ (Pins b w)) (x : σ → Bool) (a : ℕ → ℕ) : Prop :=
  ∀ i : Fin (2 ^ b), value (fun k => f.eval x (i, k)) = a i.val

private theorem layer_row (f : Frame σ (Pins b w)) (j : ℕ) (hj : j < b)
    (dir : ℕ → Bool) (x : σ → Bool) (i : Fin (2 ^ b)) :
    (fun k => (layer f j hj dir).eval x (i, k)) =
      let p := mate j hj i
      let own := fun k => f.eval x (i, k)
      let other := fun k => f.eval x (p, k)
      let up := if i.val < p.val then dir i.val else !(dir i.val)
      if up then (if value own ≤ value other then own else other)
      else (if value own ≤ value other then other else own) := by
  dsimp only
  funext k
  simp only [layer, Frame.step_eval, move, apply_ite]
  split <;> simp [mux_eval, StatementCircuit.Expr.eval, flags, leExpr_eval, Function.comp_def, ite_apply]

/-- Bitwise routing realizes the integer compare-exchange layer at each occupied
and padding slot. -/
theorem represents_layer {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ}
    (h : Represents f x a) (j : ℕ) (hj : j < b) (dir : ℕ → Bool) :
    Represents (layer f j hj dir) x (comparatorLayer j dir a) := by
  intro i
  rw [layer_row]
  dsimp only
  have hi' := h i
  have hp' := h (mate j hj i)
  simp only [hi', hp']
  cases hd : dir i.val <;> by_cases hi : i.val < (mate j hj i).val <;>
    by_cases hl : a i.val ≤ a (mate j hj i).val <;>
    simp only [mate] at hi hl hp' ⊢ <;>
    simp [hi, hl, hd, comparatorLayer, lower, upper, min_def, max_def, hi', hp']
  all_goals omega

/-- Compile the decreasing strides of one Batcher merge phase. -/
noncomputable def strides (dir : ℕ → Bool) : (k : ℕ) → k ≤ b →
    Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides dir k (by omega) (layer f k (by omega) dir)

/-- Compile all phases in increasing order of block size. -/
noncomputable def phases : (k : ℕ) → k ≤ b → Frame σ (Pins b w) → Frame σ (Pins b w)
  | 0, _, f => f
  | k + 1, hk, f => strides (phaseDirection (k + 1)) (k + 1) hk (phases k (by omega) f)

private theorem strides_size (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (strides dir k hk f).size = f.size + k * (2 ^ b * (24 * w + 1)) := by
  induction k generalizing f with
  | zero => simp [strides]
  | succ k ih => rw [strides, ih, layer_size]; ring

private theorem represents_strides (dir : ℕ → Bool) (k : ℕ) (hk : k ≤ b)
    {f : Frame σ (Pins b w)} {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (strides dir k hk f) x (runStrides k dir a) := by
  induction k generalizing f a with
  | zero => exact h
  | succ k ih => exact ih _ (represents_layer h k (by omega) dir)

private theorem represents_phases (k : ℕ) (hk : k ≤ b) {f : Frame σ (Pins b w)}
    {x : σ → Bool} {a : ℕ → ℕ} (h : Represents f x a) :
    Represents (phases k hk f) x (runPhases k a) := by
  induction k with
  | zero => exact h
  | succ k ih => exact represents_strides _ _ hk (ih (by omega))

/-- A sort uses at most a quadratic number of addressed layers. -/
theorem phases_size (k : ℕ) (hk : k ≤ b) (f : Frame σ (Pins b w)) :
    (phases k hk f).size ≤ f.size + k ^ 2 * (2 ^ b * (24 * w + 1)) := by
  induction k with
  | zero => simp [phases]
  | succ k ih =>
    rw [phases, strides_size]
    have hh := ih (by omega)
    calc
      _ ≤ (f.size + k ^ 2 * (2 ^ b * (24 * w + 1))) + (k + 1) * (2 ^ b * (24 * w + 1)) :=
        Nat.add_le_add_right hh _
      _ ≤ _ := by rw [Nat.add_assoc, ← Nat.add_mul]; gcongr; nlinarith

/-- The outputs of the Boolean DAG are the records of the ascending Batcher sort.
The earlier gates of an incoming frame remain shared by all outputs. -/
theorem phases_correct (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i, k))) =
      sort b true (fun i => value (fun k => f.eval x (i, k))) := by
  let a (j : ℕ) := if h : j < 2 ^ b then value (fun k => f.eval x (⟨j,h⟩, k)) else 0
  have ha : Represents f x a := fun i => by simp [a, i.isLt]
  have he := represents_phases b le_rfl ha
  have hs := block_runPhases b 0 a
  simp only [Nat.zero_mod, decide_true] at hs
  have hab : block b 0 a = fun i => value (fun k => f.eval x (i, k)) := by
    funext i
    simp [block, a, i.isLt]
  rw [hab] at hs
  funext i
  exact (he i).trans (by simpa [block, a, i.isLt] using congrFun hs i)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordsDecode

/-! # Unique decoding of a locally checked preorder certificate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- Preorder records determine the tree: the split fixes the exact length of each child block. -/
theorem encode_injective (d : Fin n) (h : H) : Function.Injective (encode (V := V) d h) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      intro p q e
      cases p with
      | leaf v =>
        cases q with
        | leaf w =>
          rw [encode, encode] at e
          simpa using e
    | succ k =>
      intro p q e
      cases p with
      | node b i j l r =>
        cases q with
        | node b' i' j' l' r' =>
          rw [encode, encode] at e
          obtain ⟨he, ht⟩ := List.cons.inj e
          have es : (i, b, j) = (i', b', j') := by
            have hp := eq_of_heq (Sigma.mk.inj (Sum.inr.inj he)).2
            simpa using congrArg (fun x => (x.2.2.1, x.2.1, x.2.2.2)) hp
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj es |>.imp_right Prod.mk.inj
          let d : Fin n := ⟨k+1,hk⟩
          obtain ⟨hl, hr⟩ := List.append_inj ht
            ((encode_length (leftDegree d b) i l).trans (encode_length (leftDegree d b) i l').symm)
          have el := ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i hl
          have er := ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j hr
          cases el
          cases er
          rfl

private theorem decode_at (rs : List (GrammarLabel V H n))
    (loc : ∀ u r, rs[u]? = some r → Local rs u r) (d : Fin n) (h : H) (u : ℕ)
    (root : RootAt rs u d.val h) :
    ∃ p : OrderedParse V H d.val, ∀ t < (encode d h p).length,
      rs[u+t]? = (encode d h p)[t]? := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h u with
  | h d ih =>
    obtain ⟨record, hread, hd, hs⟩ := root
    rcases record with ⟨a, v⟩ | ⟨e, a, b, i, j⟩
    · obtain ⟨k,hk⟩ := d
      change 0 = k at hd
      subst k
      change a = h at hs
      subst a
      refine ⟨.leaf v, ?_⟩
      rw [encode]
      intro t ht
      have : t = 0 := by simpa using ht
      subst t
      simpa using hread
    · have de : e = d := Fin.ext hd
      subst e
      change a = h at hs
      subst a
      obtain ⟨k, hk⟩ := d
      cases k with
      | zero => exact Fin.elim0 b
      | succ k =>
        let d : Fin n := ⟨k+1,hk⟩
        have check := loc _ _ hread
        obtain ⟨l, hl⟩ := ih _ (leftDegree_lt d b) i (u+1) check.2.1
        obtain ⟨r, hr⟩ := ih _ (rightDegree_lt d b) j (u+2*(b.val+1)) check.2.2
        refine ⟨.node b i j l r, ?_⟩
        rw [encode.eq_2 h k hk b i j l r]
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d, h, b, i, j⟩
        change ∀ t < (row :: (L ++ R)).length, rs[u+t]? = (row :: (L ++ R))[t]?
        have hL : L.length = 2*b.val+1 := encode_length ..
        intro t ht
        cases t with
        | zero => simpa using hread
        | succ t =>
          rw [List.getElem?_cons_succ]
          by_cases small : t < L.length
          · rw [List.getElem?_append_left small, show u + (t+1) = (u+1) + t by omega]
            exact hl t small
          · rw [List.getElem?_append_right (Nat.le_of_not_gt small)]
            have bound : t-L.length < R.length := by
              simp only [List.length_cons, List.length_append] at ht
              omega
            rw [show u + (t+1) = (u + 2*(b.val+1)) + (t-L.length) by omega]
            exact hr _ bound

/-- A locally valid block encodes exactly one ordered parse of the prescribed layer and state. -/
theorem existsUnique_encode_of_valid {d : Fin n} {h : H} {rs : List (GrammarLabel V H n)}
    (valid : Valid d h rs) : ∃! p : OrderedParse V H d.val, encode d h p = rs := by
  obtain ⟨p, hp⟩ := decode_at rs valid.2.2 d h 0 valid.2.1
  have e : encode d h p = rs := by
    apply List.ext_getElem
    · exact (encode_length ..).trans valid.1.symm
    · intro i hi hi'
      have hi_eq := hp i hi
      simpa only [Nat.zero_add, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi',
        Option.some.injEq] using hi_eq.symm
  exact ⟨p, e, fun q hq => encode_injective d h (hq.trans e.symm)⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordsValid

/-! # Soundness of the preorder encoding for the simultaneous child checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

private def Slice {α : Type*} (xs ys : List α) (offset : ℕ) : Prop :=
  offset + xs.length ≤ ys.length ∧ ∀ i < xs.length, ys[offset+i]? = xs[i]?

private theorem slice_left {α : Type*} (a : α) (xs ys : List α) :
    Slice xs (a :: (xs ++ ys)) 1 := by
  constructor
  · simp; omega
  · intro i hi
    rw [Nat.add_comm, List.getElem?_cons_succ, List.getElem?_append_left hi]

private theorem slice_right {α : Type*} (a : α) (xs ys : List α) :
    Slice ys (a :: (xs ++ ys)) (xs.length+1) := by
  constructor
  · simp; omega
  · intro i _
    rw [show xs.length + 1 + i = (xs.length + i) + 1 by omega,
      List.getElem?_cons_succ, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]

private theorem root_shift {xs ys : List (GrammarLabel V H n)} {v u k : ℕ} {h : H}
    (hs : Slice xs ys v) (hx : RootAt xs u k h) : RootAt ys (v+u) k h := by
  obtain ⟨r, hread, hdepth, hstate⟩ := hx
  exact ⟨r, (hs.2 u (List.getElem?_eq_some_iff.mp hread).choose).trans hread, hdepth, hstate⟩

private theorem local_shift {xs ys : List (GrammarLabel V H n)} {v u : ℕ} {r : GrammarLabel V H n}
    (hs : Slice xs ys v) (hx : Local xs u r) : Local ys (v+u) r := by
  refine ⟨by have := hx.1; have := hs.1; omega, ?_⟩
  rcases r with r | ⟨d, h, b, i, j⟩
  · trivial
  · exact ⟨by simpa only [Nat.add_assoc] using root_shift hs hx.2.1,
           by simpa only [Nat.add_assoc] using root_shift hs hx.2.2⟩

/-- Every preorder certificate emitted by an ordered tree passes all interval, label,
and child-address checks simultaneously. -/
theorem encode_valid (d : Fin n) (h : H) (p : OrderedParse V H d.val) : Valid d h (encode d h p) := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    refine ⟨encode_length .., encode_root .., ?_⟩
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero =>
      cases p with
      | leaf v =>
        rw [encode]
        intro u r hr
        obtain ⟨hu, hval⟩ := List.getElem?_eq_some_iff.mp hr
        have : u = 0 := by simpa using hu
        subst u; subst r
        exact ⟨by simp [depth], trivial⟩
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        let row : GrammarLabel V H n := .inr ⟨d,h,b,i,j⟩
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        have hlLen : L.length = 2*b.val+1 := hl.1
        have hrLen : R.length = 2*(k-b.val)+1 := hr.1
        have sl := slice_left row L R
        have sr := slice_right row L R
        rw [encode]
        change ∀ u t, (row :: (L ++ R))[u]? = some t → Local (row :: (L ++ R)) u t
        intro u t ht
        cases u with
        | zero =>
          have ht' : row = t := Option.some.inj ht
          subst t
          refine ⟨?_, ?_, ?_⟩
          · simp only [row, depth, d, List.length_cons, List.length_append, hlLen, hrLen]
            have := b.isLt; omega
          · have hh := root_shift sl hl.2.1
            exact hh
          · have e : 0+2*(b.val+1) = (L.length+1)+0 := by omega
            rw [e]
            exact root_shift sr hr.2.1
        | succ u =>
          by_cases hu : u < L.length
          · have eq : L[u]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_left hu] using ht
            simpa only [Nat.add_comm 1 u] using local_shift sl (hl.2.2 u t eq)
          · have hu' : L.length ≤ u := by omega
            have eq : R[u-L.length]? = some t := by
              simpa only [List.getElem?_cons_succ, List.getElem?_append_right hu'] using ht
            have e : u+1 = (L.length+1)+(u-L.length) := by omega
            rw [e]
            exact local_shift sr (hr.2.2 _ t eq)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationRelations

/-!
# The finite matrix of polynomial relations

In Lemma 9.1 the rows record the coefficients of bounded-degree monomials after
substitution by a polynomial map. A point in the image closure gives a row
expression for its monomial evaluations over the field of definition. Conversely
a row expression after reduction kills every bounded-degree relation, including
relations whose coefficients belong to an extension of the residue field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- Exponent vectors of monomials of total degree at most `D`. -/
def BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

noncomputable instance {σ : Type*} [Finite σ] (D : ℕ) : Fintype (BoundedMonomial σ D) :=
  (Finsupp.finite_of_degree_le (σ := σ) D).fintype

/-- The substitution matrix of Lemma 9.1 with every monomial of degree at most `D`
as a column and every parameter monomial of degree at most `d * D` as a row. -/
noncomputable def relationMatrix {ι σ R : Type*} [CommSemiring R]
    (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    Matrix (BoundedMonomial σ (d * D)) (BoundedMonomial ι D) R :=
  fun a b => (b.val.prod fun i e => Y i ^ e).coeff a.val

/-- Monomial evaluations at the proposed point of the image closure. -/
noncomputable def pointRow {ι R : Type*} [CommSemiring R] (c : ι → R) (D : ℕ) :
    BoundedMonomial ι D → R := fun b => b.val.prod fun i e => c i ^ e

/-- The polynomial image as a set of points in affine space. -/
def polynomialImage {ι σ K : Type*} [CommSemiring K] (Y : ι → MvPolynomial σ K) :
    Set (ι → K) := Set.range fun x : σ → K => fun i => eval x (Y i)

/-- Row expressions commute with reduction of coefficients and with field extension. -/
theorem map_rowExpression {m n R S : Type*} [Fintype m] [CommSemiring R] [CommSemiring S]
    (f : R →+* S) {A : Matrix m n R} {w : m → R} {u : n → R}
    (hw : w ᵥ* A = u) : (f ∘ w) ᵥ* A.map f = f ∘ u := by
  funext j
  exact (f.map_vecMul A w j).symm.trans (congrArg f (congrFun hw j))

/-- Substitution followed by coefficient reduction gives the reduced matrix. -/
theorem relationMatrix_map {ι σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (Y : ι → MvPolynomial σ R) (d D : ℕ) :
    relationMatrix (fun i => map f (Y i)) d D = (relationMatrix Y d D).map f := by
  ext a b
  simp only [relationMatrix, Matrix.map_apply, Finsupp.prod]
  rw [← coeff_map, map_prod]
  simp only [map_pow]

/-- Reduction of the evaluation point gives the reduced row of monomial values. -/
theorem pointRow_map {ι R S : Type*} [CommSemiring R] [CommSemiring S]
    (f : R →+* S) (c : ι → R) (D : ℕ) :
    pointRow (f ∘ c) D = f ∘ pointRow c D := by
  funext b
  simp [pointRow, Finsupp.prod, map_prod]

/-- The annihilator of the kernel is the row space, written using explicit row weights. -/
theorem rowExpression_iff {m n K : Type*} [Fintype m] [Fintype n] [Field K]
    (A : Matrix m n K) (u : n → K) :
    (∃ w : m → K, w ᵥ* A = u) ↔ ∀ v : n → K, A *ᵥ v = 0 → u ⬝ᵥ v = 0 := by
  classical
  constructor
  · rintro ⟨w, rfl⟩ v hv
    rw [← Matrix.dotProduct_mulVec, hv, dotProduct_zero]
  · intro h
    let φ : (n → K) →ₗ[K] K := ∑ i, u i • LinearMap.proj i
    have hφ (v : n → K) : φ v = u ⬝ᵥ v := by
      simp [φ, dotProduct, LinearMap.sum_apply]
    have hm : φ ∈ LinearMap.range A.mulVecLin.dualMap := by
      rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
      exact fun v hv => (hφ v).trans (h v hv)
    obtain ⟨ψ, hψ⟩ := hm
    let w (i : m) := ψ (fun j => if i = j then 1 else 0)
    refine ⟨w, ?_⟩
    funext j
    have he := DFunLike.congr_fun hψ (Pi.single j 1)
    change ψ (A *ᵥ Pi.single j 1) = φ (Pi.single j 1) at he
    rw [Matrix.mulVec_single_one, hφ, dotProduct_single_one] at he
    rw [LinearMap.pi_apply_eq_sum_univ] at he
    simpa only [Matrix.vecMul, dotProduct, w, smul_eq_mul, Matrix.col_apply, mul_comm] using he

private noncomputable def equation {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (v : BoundedMonomial ι D → K) : MvPolynomial ι K :=
  ∑ b, monomial b.val (v b)

private theorem equation_eval {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (c : ι → K) (v : BoundedMonomial ι D → K) :
    eval c (equation v) = pointRow c D ⬝ᵥ v := by
  simp only [equation, map_sum, eval_monomial, pointRow, dotProduct, mul_comm]

private theorem equation_aeval {ι σ K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = ∑ b, v b • (b.val.prod fun i e => Y i ^ e) := by
  simp only [equation, map_sum, aeval_monomial, smul_eq_C_mul, algebraMap_eq]

private theorem equation_coeff {ι σ K : Type*} [Finite ι] [CommSemiring K] (d D : ℕ)
    (Y : ι → MvPolynomial σ K) (v : BoundedMonomial ι D → K) (a : BoundedMonomial σ (d * D)) :
    (aeval Y (equation v)).coeff a.val = (relationMatrix Y d D *ᵥ v) a := by
  simp only [equation_aeval, coeff_sum, coeff_smul, smul_eq_mul, relationMatrix, Matrix.mulVec,
    dotProduct, mul_comm]

private theorem equation_aeval_degree {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    (aeval Y (equation v)).totalDegree ≤ d * D := by
  rw [equation_aeval]
  apply totalDegree_finsetSum_le
  intro b _
  apply (totalDegree_smul_le _ _).trans
  calc
    _ ≤ ∑ i ∈ b.val.support, (Y i ^ b.val i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ b.val.support, b.val i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (hY i))
    _ ≤ d * D := by
      rw [← Finset.sum_mul, Nat.mul_comm d D]
      exact Nat.mul_le_mul_right _ b.property

private theorem substitution_eq_zero_iff {ι σ K : Type*} [Finite ι] [CommSemiring K] {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (v : BoundedMonomial ι D → K) :
    aeval Y (equation v) = 0 ↔ relationMatrix Y d D *ᵥ v = 0 := by
  constructor
  · intro he
    funext a
    rw [← equation_coeff, he]
    rfl
  · intro hm
    apply MvPolynomial.ext
    intro a
    by_cases h : a ∈ (aeval Y (equation v)).support
    · have ha := (le_totalDegree h).trans (equation_aeval_degree Y hY v)
      exact (equation_coeff d D Y v ⟨a, ha⟩).trans (congrFun hm ⟨a, ha⟩)
    · exact notMem_support_iff.mp h

private theorem equation_of_coeff {ι K : Type*} [Finite ι] [CommSemiring K] {D : ℕ}
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D) :
    equation (fun b : BoundedMonomial ι D => q.coeff b.val) = q := by
  classical
  apply MvPolynomial.ext
  intro a
  rw [equation, coeff_sum]
  by_cases h : a.degree ≤ D
  · let b : BoundedMonomial ι D := ⟨a, h⟩
    have he (i : BoundedMonomial ι D) : i.val = a ↔ i = b :=
      ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    simp only [coeff_monomial, he, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rfl
  · have he (i : BoundedMonomial ι D) : i.val ≠ a := fun hi => h (hi ▸ i.property)
    simp only [coeff_monomial, he, ite_false, Finset.sum_const_zero]
    exact (notMem_support_iff.mp (fun ha => h ((le_totalDegree ha).trans hq))).symm

private theorem eval_substitute {ι σ K : Type*} [CommSemiring K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) (x : σ → K) :
    eval x (aeval Y q) = eval (fun i => eval x (Y i)) q := by
  change eval x (eval₂ C Y q) = _
  rw [eval_eval₂]
  have he : (eval x).comp C = RingHom.id K := by ext; simp
  rw [he, eval₂_id]

/-- Over an infinite field, equations on the image are exactly the kernel of
formal polynomial substitution. -/
theorem vanishes_on_polynomialImage_iff {ι σ K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (q : MvPolynomial ι K) :
    (∀ y ∈ polynomialImage Y, eval y q = 0) ↔ aeval Y q = 0 := by
  constructor
  · intro hv
    apply MvPolynomial.funext
    intro x
    rw [eval_substitute, hv _ ⟨x, rfl⟩, map_zero]
  · rintro hv _ ⟨x, rfl⟩
    rw [← eval_substitute, hv, map_zero]

/-- Relabeling the parameters of a polynomial map leaves its image fixed. -/
theorem polynomialImage_rename {ι σ τ K : Type*} [CommSemiring K]
    (e : σ ≃ τ) (Y : ι → MvPolynomial σ K) :
    polynomialImage (fun i => rename e (Y i)) = polynomialImage Y := by
  ext v
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨x ∘ e, funext fun i => (eval_rename e x (Y i)).symm⟩
  · rintro ⟨x, rfl⟩
    refine ⟨x ∘ e.symm, funext fun i => ?_⟩
    change eval (x ∘ e.symm) (rename e (Y i)) = eval x (Y i)
    rw [eval_rename, Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id]

/-- An actual affine image-closure point satisfies the row criterion at every degree cutoff. -/
theorem rowExpression_of_mem_imageClosure {ι σ K : Type*} [Finite ι] [Finite σ] [Field K]
    {d : ℕ} (D : ℕ) (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (c : ι → K) (hc : c ∈ imageClosure (polynomialImage Y)) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  apply (rowExpression_iff _ _).2
  intro v hv
  rw [← equation_eval]
  apply hc
  rintro _ ⟨x, rfl⟩
  rw [← eval_substitute, (substitution_eq_zero_iff Y hY v).2 hv, map_zero]

/-- Over an infinite field every bounded-degree equation vanishing on the polynomial
image vanishes at a point whose monomial values have a row expression. -/
theorem vanishes_of_rowExpression {ι σ K : Type*} [Finite ι] [Finite σ] [Field K] [Infinite K]
    {d D : ℕ} (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι K) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage Y, eval y q = 0) : eval c q = 0 := by
  let v (b : BoundedMonomial ι D) := q.coeff b.val
  have he : equation v = q := equation_of_coeff q hq
  have hzero := (vanishes_on_polynomialImage_iff Y q).1 hvan
  rw [← he, equation_eval]
  apply (rowExpression_iff _ _).1 hr
  funext a
  rw [← equation_coeff, he, hzero]
  rfl

/-- The row expression can be chosen in the field of definition even when the
image-closure hypothesis is given over its algebraic closure or another field extension. -/
theorem rowExpression_of_mem_imageClosure_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] (f : K →+* E) {d : ℕ} (D : ℕ)
    (Y : ι → MvPolynomial σ K) (hY : ∀ i, (Y i).totalDegree ≤ d) (c : ι → K)
    (hc : f ∘ c ∈ imageClosure (polynomialImage (fun i => map f (Y i)))) :
    ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D := by
  have hg (i : ι) : (map f (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset f (Y i))).trans (hY i)
  have he := rowExpression_of_mem_imageClosure D _ hg _ hc
  rw [relationMatrix_map, pointRow_map] at he
  apply (rowExpression_iff _ _).2
  intro v hv
  have hm : (relationMatrix Y d D).map f *ᵥ (f ∘ v) = 0 := by
    funext a
    rw [← f.map_mulVec, hv]
    exact f.map_zero
  apply f.injective
  rw [f.map_dotProduct, f.map_zero]
  exact (rowExpression_iff _ _).1 he _ hm

/-- A residue-field row expression implies vanishing of every bounded-degree
image equation over any infinite extension, including the algebraic closure. -/
theorem vanishes_of_rowExpression_extension {ι σ K E : Type*}
    [Finite ι] [Finite σ] [Field K] [Field E] [Infinite E] (f : K →+* E) {d D : ℕ}
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hr : ∃ w, w ᵥ* relationMatrix Y d D = pointRow c D)
    (q : MvPolynomial ι E) (hq : q.totalDegree ≤ D)
    (hvan : ∀ y ∈ polynomialImage (fun i => map f (Y i)), eval y q = 0) :
    eval (f ∘ c) q = 0 := by
  obtain ⟨w, hw⟩ := hr
  apply vanishes_of_rowExpression (d := d) (D := D) _ _ _ q hq hvan
  rw [relationMatrix_map, pointRow_map]
  exact ⟨f ∘ w, map_rowExpression f hw⟩

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end
