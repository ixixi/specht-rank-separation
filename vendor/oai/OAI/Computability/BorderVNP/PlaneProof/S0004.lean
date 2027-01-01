module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Tactic
public import Mathlib.Algebra.Quaternion
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Group
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Tactic.Positivity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.Complex.UpperHalfPlane.Measure
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Group.Action.Defs
public import Mathlib.Algebra.Group.Equiv.Basic
public import OAI.Computability.VPVNP.BooleanTranscript
public import OAI.Computability.VPVNP.JointScalarCore
public import OAI.Computability.VPVNP.VerifierMachineNetwork

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochDirections

/-!
# Perpendicular directions in a shortening epoch

The signed coordinate permutations on pages 18–19 of the border-circuit paper act on
the product of real tangent planes indexed by the Boolean cube. The argument works for
any real inner-product space in place of a tangent plane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

noncomputable section

namespace Epoch

/-- Addresses of the `2^D` factors. -/
abbrev Cube (D : ℕ) := Fin D → Bool

/-- Flip one bit of a factor address. -/
def flip {D : ℕ} (i : Fin D) (x : Cube D) : Cube D :=
  fun k => if k = i then !(x k) else x k

@[simp] private theorem flip_twice {D : ℕ} (i : Fin D) (x : Cube D) :
    flip i (flip i x) = x := by
  funext k
  by_cases h : k = i <;> simp [flip, h]

private theorem flip_comm {D : ℕ} (i j : Fin D) (x : Cube D) :
    flip j (flip i x) = flip i (flip j x) := by
  funext k
  simp only [flip]
  split_ifs <;> rfl

private def flipEquiv {D : ℕ} (i : Fin D) : Equiv.Perm (Cube D) where
  toFun := flip i
  invFun := flip i
  left_inv := flip_twice i
  right_inv := flip_twice i

private def bitSign (b : Bool) : ℝ := if b then -1 else 1

/-- The sign is negative precisely when an odd number of earlier bits are set. -/
def prefixSign {D : ℕ} (j : Fin D) (x : Cube D) : ℝ :=
  ∏ k ∈ Finset.Iio j, bitSign (x k)

/-- The accumulated sign squares to one in every component. -/
theorem prefixSign_sq {D : ℕ} (j : Fin D) (x : Cube D) :
    prefixSign j x * prefixSign j x = 1 := by
  unfold prefixSign
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro k _
  cases x k <;> simp [bitSign]

private theorem prefixSign_flip {D : ℕ} (i j : Fin D) (x : Cube D) :
    prefixSign j (flip i x) = (if i < j then -1 else 1) * prefixSign j x := by
  unfold prefixSign
  calc
    _ = ∏ k ∈ Finset.Iio j, ((if k = i then -1 else 1) * bitSign (x k)) := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : k = i
      · subst k
        cases hb : x i <;> simp [flip, bitSign, hb]
      · simp [flip, h]
    _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']; simp

/-- The Euclidean product of all factor spaces. Each factor is a tangent plane in Lemma 6.1. -/
abbrev Direction (D : ℕ) (E : Type*) := PiLp 2 fun _ : Cube D => E

variable {D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The signed permutation `Aᵢ` flips factor bit `i` and multiplies the entire component
by the parity sign of the preceding bits. -/
def signedFlip (i : Fin D) : Direction D E →ₗ[ℝ] Direction D E where
  toFun u := WithLp.toLp 2 fun x => prefixSign i x • u (flip i x)
  map_add' u v := by ext x; simp [smul_add]
  map_smul' r u := by
    ext x
    change prefixSign i x • (r • u (flip i x)) = r • (prefixSign i x • u (flip i x))
    exact smul_comm _ _ _

private theorem signedFlip_apply (i : Fin D) (u : Direction D E) (x : Cube D) :
    signedFlip i u x = prefixSign i x • u (flip i x) := rfl

/-- Each signed coordinate permutation is an involution. -/
theorem signedFlip_involutive (i : Fin D) :
    Function.Involutive (signedFlip i (E := E)) := by
  intro u
  ext x
  simp [signedFlip_apply, prefixSign_flip, smul_smul, prefixSign_sq]

/-- Flipping a bit is self-adjoint for the real product inner product. -/
theorem signedFlip_symmetric (i : Fin D) (u v : Direction D E) :
    inner ℝ (signedFlip i u) v = inner ℝ u (signedFlip i v) := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [signedFlip_apply, real_inner_smul_left, real_inner_smul_right]
  let f := fun x : Cube D => prefixSign i x * inner ℝ (u x) (v (flip i x))
  calc
    _ = ∑ x, f (flipEquiv i x) := by
      apply Finset.sum_congr rfl
      intro x _
      simp [f, flipEquiv, prefixSign_flip]
    _ = _ := Equiv.sum_comp (flipEquiv i) f

/-- Distinct signed flips anticommute. The minus sign arises exactly once,
from the smaller index occurring in the larger index's sign prefix. -/
theorem signedFlip_anticommute {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    signedFlip i (signedFlip j u) = -signedFlip j (signedFlip i u) := by
  ext x
  simp only [signedFlip_apply, PiLp.neg_apply, prefixSign_flip, smul_smul, flip_comm i j x]
  rcases lt_or_gt_of_ne h with hlt | hgt
  · simp [hlt, not_lt_of_gt hlt, mul_comm]
  · simp [hgt, not_lt_of_gt hgt, mul_comm]

/-- The images of every direction under distinct signed flips are perpendicular. -/
theorem signedFlip_orthogonal {i j : Fin D} (h : i ≠ j) (u : Direction D E) :
    inner ℝ (signedFlip i u) (signedFlip j u) = 0 := by
  have hneg : inner ℝ (signedFlip i u) (signedFlip j u) =
      -inner ℝ (signedFlip i u) (signedFlip j u) := by
    calc
      _ = inner ℝ u (signedFlip i (signedFlip j u)) := signedFlip_symmetric i _ _
      _ = -inner ℝ u (signedFlip j (signedFlip i u)) := by
        rw [signedFlip_anticommute h, inner_neg_right]
      _ = -inner ℝ (signedFlip j u) (signedFlip i u) := by rw [signedFlip_symmetric]
      _ = _ := congrArg Neg.neg (real_inner_comm _ _)
  linarith

/-- A single unit direction supplies all `D` orthonormal directions for the crossing. -/
theorem signedFlip_orthonormal (u : Direction D E) (hu : ‖u‖ = 1) :
    Orthonormal ℝ (fun i : Fin D => signedFlip i u) := by
  rw [orthonormal_iff_ite]
  intro i j
  by_cases h : i = j
  · subst j
    rw [ite_eq_left rfl, signedFlip_symmetric, signedFlip_involutive i u, real_inner_self_eq_norm_sq, hu]
    norm_num
  · simpa [h] using signedFlip_orthogonal h u

end Epoch

end

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochTangent

/-!
# Placing tangent-plane configurations in the hyperbolic host

In spatial coordinates on the unit hyperboloid, the map from a Euclidean
plane to the hyperbolic plane is nonexpanding. A point at Euclidean radius
`s` lies at hyperbolic distance `arsinh s` along the prescribed unit-speed
geodesic. The difference is uniformly small relative to `s` at small
scales, and can be charged to the terminal hooks in Section 6.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped UpperHalfPlane Topology
open Real Filter

/-- The time coordinate over a point in the spatial plane of the hyperboloid. -/
noncomputable def timeCoord (v : ℂ) : ℝ := Real.sqrt (1 + v.re ^ 2 + v.im ^ 2)

private theorem timeCoord_sq (v : ℂ) : timeCoord v ^ 2 = 1 + v.re ^ 2 + v.im ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem timeCoord_sub_im_pos (v : ℂ) : 0 < timeCoord v - v.im := by
  have h := timeCoord_sq v
  have ht : 0 ≤ timeCoord v := Real.sqrt_nonneg _
  by_contra! hle
  have hsq := pow_le_pow_left₀ ht (show timeCoord v ≤ v.im by linarith) 2
  nlinarith only [h, hsq, sq_nonneg v.re]

/-- Spatial hyperboloid coordinates, expressed in Mathlib's upper half-plane. -/
noncomputable def tangentChart (v : ℂ) : UpperHalfPlane :=
  ⟨⟨v.re / (timeCoord v - v.im), 1 / (timeCoord v - v.im)⟩,
    one_div_pos.mpr (timeCoord_sub_im_pos v)⟩

/-- Hyperbolic cosine distance in spatial hyperboloid coordinates. -/
theorem cosh_dist_tangentChart (v w : ℂ) :
    cosh (dist (tangentChart v) (tangentChart w)) =
      timeCoord v * timeCoord w - v.re * w.re - v.im * w.im := by
  let p := timeCoord v - v.im
  let q := timeCoord w - w.im
  have hp : p ≠ 0 := (timeCoord_sub_im_pos v).ne'
  have hq : q ≠ 0 := (timeCoord_sub_im_pos w).ne'
  have h1 : v.re ^ 2 + 1 = p * (timeCoord v + v.im) := by
    dsimp [p]; nlinarith only [timeCoord_sq v]
  have h2 : w.re ^ 2 + 1 = q * (timeCoord w + w.im) := by
    dsimp [q]; nlinarith only [timeCoord_sq w]
  rw [UpperHalfPlane.cosh_dist']
  change ((v.re / p - w.re / q)^2 + (1/p)^2 + (1/q)^2) /
      (2 * (1/p) * (1/q)) = _
  field_simp
  calc
    _ = (v.re^2 + 1) * q^2 + (w.re^2 + 1) * p^2 - 2 * v.re * w.re * p * q := by ring
    _ = _ := by rw [h1, h2]; dsimp [p, q]; ring

private theorem one_add_half_sq_le_cosh {s : ℝ} (hs : 0 ≤ s) :
    1 + s ^ 2 / 2 ≤ Real.cosh s := by
  have h := Real.self_le_sinh_iff.mpr (show 0 ≤ s / 2 by positivity)
  have hsinh := pow_le_pow_left₀ (show 0 ≤ s / 2 by positivity) h 2
  rw [show s = 2 * (s / 2) by ring, Real.cosh_two_mul, Real.cosh_sq']
  nlinarith only [hsinh]

/-- Sending any two gadget vertices to their hyperboloid lifts cannot increase
the length of their connecting wire. -/
theorem dist_tangentChart_le (v w : ℂ) : dist (tangentChart v) (tangentChart w) ≤ dist v w := by
  have h1 := one_add_half_sq_le_cosh (dist_nonneg (x := tangentChart v) (y := tangentChart w))
  rw [cosh_dist_tangentChart] at h1
  have h2 : dist v w ^ 2 = (v.re - w.re)^2 + (v.im - w.im)^2 := by
    rw [Complex.dist_eq_re_im, Real.sq_sqrt (by positivity)]
  nlinarith only [h1, h2, timeCoord_sq v, timeCoord_sq w,
    sq_nonneg (timeCoord v - timeCoord w), dist_nonneg (x := v) (y := w),
    dist_nonneg (x := tangentChart v) (y := tangentChart w)]

/-- The geodesic through the center in the spatial direction `u`. -/
noncomputable def tangentLine (u : ℂ) (s : ℝ) : UpperHalfPlane :=
  tangentChart (Real.sinh s • u)

private theorem timeCoord_smul (u : ℂ) (hu : ‖u‖ = 1) (s : ℝ) :
    timeCoord (Real.sinh s • u) = Real.cosh s := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have h := timeCoord_sq (Real.sinh s • u)
  simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, add_zero] at h
  have hr : (u.re)^2 + (u.im)^2 = 1 := by nlinarith only [hnorm]
  rw [mul_pow, mul_pow, add_assoc 1, ← mul_add, hr, mul_one] at h
  have hpos : 0 ≤ timeCoord (Real.sinh s • u) := Real.sqrt_nonneg _
  exact (sq_eq_sq₀ hpos (Real.cosh_pos _).le).mp (h.trans (Real.cosh_sq' s).symm)

/-- The whole signed radial line is a unit-speed geodesic for the upper
half-plane metric. Both orientations of a crossing use this same line. -/
theorem dist_tangentLine (u : ℂ) (hu : ‖u‖ = 1) (r s : ℝ) :
    dist (tangentLine u r) (tangentLine u s) = |r - s| := by
  have hnorm := Complex.sq_norm u
  rw [hu, Complex.normSq_apply] at hnorm
  have hr : u.re^2 + u.im^2 = 1 := by nlinarith only [hnorm]
  have hc : cosh (dist (tangentLine u r) (tangentLine u s)) = cosh (r - s) := by
    rw [tangentLine, tangentLine, cosh_dist_tangentChart, timeCoord_smul u hu,
      timeCoord_smul u hu, Real.cosh_sub]
    simp only [Complex.real_smul, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero]
    linear_combination -Real.sinh r * Real.sinh s * hr
  apply le_antisymm
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.le
  · simpa only [abs_of_nonneg dist_nonneg] using Real.cosh_le_cosh.mp hc.ge

/-- A gadget terminal with Euclidean spatial radius `s` and the unit-speed
geodesic terminal of radius `s` are exactly this far apart. -/
theorem tangentChart_hook (u : ℂ) (hu : ‖u‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    dist (tangentChart (s • u)) (tangentLine u s) = s - Real.arsinh s := by
  have hle : Real.arsinh s ≤ s := by
    rw [← Real.sinh_le_sinh, Real.sinh_arsinh]
    exact Real.self_le_sinh_iff.mpr hs
  rw [show tangentChart (s • u) = tangentLine u (Real.arsinh s) by simp [tangentLine],
    dist_tangentLine u hu, abs_of_nonpos (sub_nonpos.mpr hle)]
  ring

/-- Any prescribed relative terminal hook allowance works throughout a
sufficiently small ball, independently of the tangent direction. -/
theorem uniform_tangent_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ u : ℂ, ‖u‖ = 1 →
      dist (tangentChart (s • u)) (tangentLine u s) ≤ η * s := by
  have hd : HasDerivAt (fun s : ℝ => s - Real.arsinh s) 0 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).sub (Real.hasDerivAt_arsinh 0)
    simpa [Pi.sub_def] using h
  have ht := hasDerivAt_iff_tendsto_slope.mp hd
  have hev := ht.eventually (gt_mem_nhds hη)
  rw [eventually_nhdsWithin_iff] at hev
  obtain ⟨δ, hδ, he⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨δ/2, by positivity, ?_⟩
  intro s hs u hu
  rw [tangentChart_hook u hu hs.1]
  rcases eq_or_lt_of_le hs.1 with h | h
  · simp [← h]
  have hd' : dist s 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos h]; linarith [hs.2]
  have he' := he hd' (show s ∈ ({0} : Set ℝ)ᶜ by simpa using h.ne')
  simpa [slope, vsub_eq_sub, smul_eq_mul, div_eq_inv_mul] using
    (show (s - Real.arsinh s) / s ≤ η by simpa [slope, vsub_eq_sub, smul_eq_mul,
      div_eq_inv_mul] using he'.le) |> (fun hh => (div_le_iff₀ h).mp hh)

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzArithmetic

/-!
# Quaternion arithmetic for the congruence covers

Section 5.1 of *An explicit VNP family requires superpolynomial border circuit size
over every field* uses the order with generators `i² = 2`, `j² = 3`, `ij = -ji`.
Its reduced norm is anisotropic over the integers by descent at the prime three.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The integral quaternion order used for tile addresses. -/
abbrev Order := QuaternionAlgebra ℤ 2 0 3

/-- The reduced norm of the quaternion order, equal to the determinant in its real split model. -/
def norm (x : Order) : ℤ := x.re ^ 2 - 2 * x.imI ^ 2 - 3 * x.imJ ^ 2 + 6 * x.imK ^ 2

/-- Reduced norm respects multiplication, including noncommuting arguments. -/
theorem norm_mul (x y : Order) : norm (x * y) = norm x * norm y := by
  rcases x with ⟨a, b, c, d⟩
  rcases y with ⟨e, f, g, h⟩
  simp only [norm, QuaternionAlgebra.mk_mul_mk]
  ring

private theorem three_dvd_pair {a b t : ℤ} (h : a ^ 2 - 2 * b ^ 2 = 3 * t) :
    3 ∣ a ∧ 3 ∣ b := by
  have modEq := congrArg (fun z : ℤ => (z : ZMod 3)) h
  push_cast at modEq
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h3, zero_mul] at modEq
  have test : ∀ (x y : ZMod 3), x ^ 2 - 2 * y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  obtain ⟨ha, hb⟩ := test _ _ modEq
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

private theorem descend {a b c d : ℤ}
    (h : a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0) :
    ∃ a' b' c' d' : ℤ, a = 3 * a' ∧ b = 3 * b' ∧ c = 3 * c' ∧ d = 3 * d' ∧
      a' ^ 2 - 2 * b' ^ 2 - 3 * c' ^ 2 + 6 * d' ^ 2 = 0 := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ :=
    three_dvd_pair (a := a) (b := b) (t := c ^ 2 - 2 * d ^ 2) (by linarith)
  obtain ⟨⟨c', rfl⟩, ⟨d', rfl⟩⟩ :=
    three_dvd_pair (a := c) (b := d) (t := a' ^ 2 - 2 * b' ^ 2) (by linarith)
  exact ⟨_, _, _, _, rfl, rfl, rfl, rfl, by linarith⟩

/-- Every integral quaternion with vanishing norm vanishes. -/
theorem eq_zero_of_norm_eq_zero (x : Order) (h : norm x = 0) : x = 0 := by
  rcases x with ⟨a, b, c, d⟩
  change a ^ 2 - 2 * b ^ 2 - 3 * c ^ 2 + 6 * d ^ 2 = 0 at h
  generalize hm : a.natAbs + b.natAbs + c.natAbs + d.natAbs = m
  induction m using Nat.strong_induction_on generalizing a b c d with
  | h m ih =>
    obtain ⟨a', b', c', d', rfl, rfl, rfl, rfl, hh⟩ := descend h
    simp only [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 by decide] at hm
    by_cases zero : a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs = 0
    · have : a' = 0 ∧ b' = 0 ∧ c' = 0 ∧ d' = 0 := by
        simpa only [Nat.add_eq_zero_iff, Int.natAbs_eq_zero, and_assoc] using zero
      obtain ⟨rfl, rfl, rfl, rfl⟩ := this
      rfl
    · have smaller := ih _ (show a'.natAbs + b'.natAbs + c'.natAbs + d'.natAbs < m by omega)
          a' b' c' d' hh rfl
      change (QuaternionAlgebra.mk a' b' c' d' : Order) = ⟨0, 0, 0, 0⟩ at smaller
      cases smaller
      rfl

/-- The scalar leading coefficient in a positive-depth norm-one layer is zero mod seven. -/
theorem leading_scalar_dvd (l : ℕ) (x : Order) (h : norm (1 + (7 : ℤ) ^ (l+1) • x) = 1) :
    7 ∣ x.re := by
  let s : ℤ := 7 ^ l
  have hs : s ≠ 0 := pow_ne_zero l (by decide : (7 : ℤ) ≠ 0)
  have hn : 7*s * (2*x.re + 7*s * norm x) = 0 := by
    rcases x with ⟨a,b,c,d⟩
    simp only [norm, QuaternionAlgebra.re_add, QuaternionAlgebra.imI_add,
      QuaternionAlgebra.imJ_add, QuaternionAlgebra.imK_add,
      QuaternionAlgebra.re_one, QuaternionAlgebra.imI_one,
      QuaternionAlgebra.imJ_one, QuaternionAlgebra.imK_one,
      QuaternionAlgebra.re_smul, QuaternionAlgebra.imI_smul,
      QuaternionAlgebra.imJ_smul, QuaternionAlgebra.imK_smul, smul_eq_mul, pow_succ] at h
    dsimp [s, norm]
    linarith
  have eqn := (mul_eq_zero.mp hn).resolve_left (mul_ne_zero (by decide) hs)
  have : 2 * x.re = -(7 * (s * norm x)) := by linarith
  omega

/-- First imaginary generator of the integral order. -/
def basisI : Order := ⟨0, 1, 0, 0⟩
/-- The second generating direction of the integral order. -/
def basisJ : Order := ⟨0, 0, 1, 0⟩
/-- The product of the two generating directions. -/
def basisK : Order := ⟨0, 0, 0, 1⟩

/-- The bracket constants of Lemma 5.1 are invertible modulo seven. -/
theorem basis_brackets :
    basisI * basisJ - basisJ * basisI = (2 : ℤ) • basisK ∧
    basisJ * basisK - basisK * basisJ = (-6 : ℤ) • basisI ∧
    basisK * basisI - basisI * basisK = (-4 : ℤ) • basisJ := by
  exact ⟨rfl, rfl, rfl⟩

/-- The two norm-one elements at depth one used to start the congruence tower. -/
theorem depth_one_generators :
    (3 + 2*basisI)^3 = (⟨99,70,0,0⟩ : Order) ∧
    (2 + basisJ)^8 = (⟨18817,0,10864,0⟩ : Order) ∧
    norm (3 + 2*basisI) = 1 ∧ norm (2 + basisJ) = 1 := by
  exact ⟨rfl, rfl, rfl, rfl⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCorrespondence

/-!
# The Hecke correspondence on the frame quotient

Lemma 5.2 of the border lower-bound paper uses right cosets, written
`Γ ∖ G`. The branches at a representative `x` are indexed by the right
cosets of the intersection subgroup in `Γ`. Their **sum** descends
to the frame quotient. The branch indexed by the identity is left
translation by the particular element `z`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G : Type*} [Group G]

/-- The space of right cosets, with the subgroup acting on the left. -/
abbrev Cosets (Γ : Subgroup G) := Quotient (QuotientGroup.rightRel Γ)

/-- The right coset containing a representative. -/
abbrev coset (Γ : Subgroup G) (x : G) : Cosets Γ := Quotient.mk _ x

/-- The subgroup of `Γ` consisting of the elements conjugated back into `Γ` by `z`. -/
def intersection (Γ : Subgroup G) (z : G) : Subgroup Γ :=
  Γ.comap ((MulAut.conj z).toMonoidHom.comp Γ.subtype)

/-- Right multiplication acts on the right cosets by permutations. -/
def rightMul (Γ : Subgroup G) (y : G) : Cosets Γ ≃ Cosets Γ where
  toFun := Quotient.map (· * y) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  invFun := Quotient.map (· * y⁻¹) fun _ _ h => QuotientGroup.rightRel_apply.mpr (by
    simpa [mul_assoc] using QuotientGroup.rightRel_apply.mp h)
  left_inv := by rintro ⟨x⟩; change coset _ (x * y * y⁻¹) = coset Γ x; simp
  right_inv := by rintro ⟨x⟩; change coset _ (x * y⁻¹ * y) = coset Γ x; simp

/-- The individual branches are independent of the representatives of their *indices*. -/
def branch (Γ : Subgroup G) (z x : G) : Cosets (intersection Γ z) → Cosets Γ :=
  Quotient.lift (fun a : Γ => coset Γ (z * a * x)) fun a b h => by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    have hi := QuotientGroup.rightRel_apply.mp h
    change z * ((b : G) * (a : G)⁻¹) * z⁻¹ ∈ Γ at hi
    simpa [mul_assoc] using hi

/-- The identity-index branch recovers the action of `z`. -/
theorem branch_identity (Γ : Subgroup G) (z x : G) :
    branch Γ z x (coset (intersection Γ z) 1) = coset Γ (z * x) := by
  change coset Γ (z * 1 * x) = _
  rw [mul_one]

/-- Changing the frame representative permutes the branches. -/
theorem branch_translate (Γ : Subgroup G) (z x : G) (a : Γ)
    (i : Cosets (intersection Γ z)) :
    branch Γ z (a * x) i = branch Γ z x (rightMul (intersection Γ z) a i) := by
  rcases i with ⟨b⟩
  change coset Γ (z * b * (a * x)) = coset Γ (z * ((b * a : Γ) : G) * x)
  simp [mul_assoc]

/-- Any symmetric sum of branch values is invariant under changing the frame representative. -/
theorem sum_branches_translate {M : Type*} [AddCommMonoid M] (Γ : Subgroup G)
    (z x : G) [Fintype (Cosets (intersection Γ z))] (a : Γ) (f : Cosets Γ → M) :
    ∑ i, f (branch Γ z (a * x) i) = ∑ i, f (branch Γ z x i) := by
  simp_rw [branch_translate Γ z x a]
  exact Equiv.sum_comp (rightMul (intersection Γ z) a) (fun i => f (branch Γ z x i))

/-- The finite Hecke average on the actual quotient, with normalized weights. -/
noncomputable def average (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) : Cosets Γ → ℝ :=
  Quotient.lift (fun x => (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
    ∑ i, f (branch Γ z x i)) fun a b h => by
      congr 1
      let γ : Γ := ⟨b * a⁻¹, QuotientGroup.rightRel_apply.mp h⟩
      have hγ : (γ : G) * a = b := by simp [γ]
      rw [← hγ]
      exact (sum_branches_translate Γ z a γ f).symm

/-- Evaluation of the descended average at a representative. -/
theorem average_coset (Γ : Subgroup G) (z x : G) [Fintype (Cosets (intersection Γ z))]
    (f : Cosets Γ → ℝ) :
    average Γ z f (coset Γ x) = (Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹ *
      ∑ i, f (branch Γ z x i) := rfl

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeck

/-!
# Conditioning a deck translation on its residue

For the congruence quotient in §5.3 of *An explicit VNP family requires
superpolynomial border circuit size over every field*, the finite group
calculation works for any surjection of finite groups. The correlation on
a chosen residue is obtained from the two residue histograms. In §6 the
residues are refined one level at a time by minimizing this rational score.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J : Type*} [Fintype G] [Fintype H] [DecidableEq H]

/-- The addresses with specified residue. -/
def fiber (π : G → H) (c : H) : Finset G :=
  univ.filter (fun x => π x = c)

/-- Sum of the entries whose addresses reduce to the given residue. -/
def histogram {R : Type*} [AddCommMonoid R] (π : G → H) (A : G → R) (c : H) : R :=
  ∑ x ∈ fiber π c, A x

/-- Uniform rational expectation conditional on one residue. -/
def residueMean (π : G → H) (f : G → ℚ) (c : H) : ℚ :=
  histogram π f c / (fiber π c).card

omit [Fintype H] in
private theorem nonempty_fiber (p : G → H) (hp : Function.Surjective p) (t : H) :
    (fiber p t).Nonempty := by
  obtain ⟨x, hx⟩ := hp t
  exact ⟨x, by simp [fiber, hx]⟩

section Group

variable [Group G] [Group H]

omit [Fintype H] in
private theorem sum_translate (π : G →* H) (A : G → ℚ) (c : H) (x : G) :
    (∑ h ∈ fiber π c, A (h * x)) = histogram π A (c * π x) := by
  apply sum_bij' (fun h _ => h * x) (fun y _ => y * x⁻¹)
  · intro h hh
    simp [fiber, map_mul, (mem_filter.mp hh).2]
  · intro y hy
    simp [fiber, map_mul, (mem_filter.mp hy).2]
  · intros; simp
  · intros; simp
  · intros; rfl

omit [Fintype H] in
/-- Each nonempty deck residue contains as many elements as the kernel. -/
theorem fiber_card_eq_kernel (π : G →* H) (hπ : Function.Surjective π) (c : H) :
    (fiber π c).card = (fiber π 1).card := by
  obtain ⟨x, rfl⟩ := hπ c
  have hc := sum_translate π (fun _ => 1) 1 x
  simpa [histogram, eq_comm] using hc

/-- Lemma 5.3. The expectation of the translated dot product on a fixed deck
residue is the dot product of two histograms divided by the kernel order. -/
theorem residueMean_correlation (π : G →* H) (hπ : Function.Surjective π)
    (A B : G → ℚ) (c : H) :
    residueMean π (fun h => ∑ x, A (h * x) * B x) c =
      (∑ v : H, histogram π A (c * v) * histogram π B v) / (fiber π 1).card := by
  unfold residueMean histogram
  rw [fiber_card_eq_kernel π hπ c]
  congr 1
  rw [sum_comm]
  simp_rw [← sum_mul, sum_translate π A c]
  rw [← sum_fiberwise univ π (fun x => histogram π A (c * π x) * B x)]
  apply sum_congr rfl
  intro v _
  rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  rw [(mem_filter.mp hx).2]
  rfl

end Group

variable [DecidableEq J]

private theorem sum_children {R : Type*} [AddCommMonoid R] (π : G → H) (ρ : H → J)
    (f : G → R) (c : J) :
    (∑ v ∈ fiber ρ c, histogram π f v) = histogram (ρ ∘ π) f c := by
  unfold histogram fiber
  exact sum_fiberwise_eq_sum_filter univ _ π f |>.trans (by simp)

/-- Refining the residue of a uniform translation. Among the children of a
given residue one minimizes the exact rational conditional expectation and
attains a score at most the parent's. This applies to every level of the
congruence tower, including the last level of individual translations. -/
theorem exists_minimizing_child (π : G → H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (f : G → ℚ) (c : J) :
    ∃ v ∈ fiber ρ c,
      (∀ w ∈ fiber ρ c, residueMean π f v ≤ residueMean π f w) ∧
        residueMean π f v ≤ residueMean (ρ ∘ π) f c := by
  obtain ⟨v, hv, hmin⟩ := exists_min_image (fiber ρ c) (residueMean π f) (nonempty_fiber ρ hρ c)
  refine ⟨v, hv, hmin, ?_⟩
  have hcard (w : H) : 0 < ((fiber π w).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber π hπ w)
  have htotal : 0 < ((fiber (ρ ∘ π) c).card : ℚ) := by
    exact_mod_cast card_pos.mpr (nonempty_fiber _ (hρ.comp hπ) c)
  have hsum (w : H) (hw : w ∈ fiber ρ c) :
      histogram π (fun _ => residueMean π f v) w ≤ histogram π f w := by
    simpa [histogram, nsmul_eq_mul, mul_comm] using
      (le_div_iff₀ (hcard w)).mp (hmin w hw)
  have hall := sum_le_sum hsum
  rw [sum_children, sum_children] at hall
  apply (le_div_iff₀ htotal).2
  simpa [histogram, nsmul_eq_mul, mul_comm] using hall

end CoverDeck

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameMixing

/-!
# The analytic steps in finite frame mixing

In the Hecke correspondence of Lemma 5.2, the individual branch values depend
on a choice of representative. Only the sum and the sum of squares need to be
continuous on the quotient. The variance identity forces every branch of a
stationary harmonic function to have the same value. Cesàro averaging then
converges in the uniform norm by compactness and telescoping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open Filter Finset MeasureTheory Set
open scoped Topology

/-- A stationary finite correspondence fixes a harmonic function on every branch.
The assumptions concern the two symmetric sums that descend to the quotient. -/
theorem branch_eq_of_stationary {X I : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] [Fintype I]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (f : X → ℝ) (branch : X → I → ℝ) (hf : Continuous f)
    (hmean : ∀ x, ∑ i, branch x i = (Fintype.card I : ℝ) * f x)
    (hsecond : Continuous (fun x => ∑ i, (branch x i)^2))
    (hstationary : (∫ x, ∑ i, (branch x i)^2 ∂μ) =
      ∫ x, (Fintype.card I : ℝ) * (f x)^2 ∂μ) (x : X) (i : I) :
    branch x i = f x := by
  let gap (t : X) := (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2
  have hgap (t : X) : gap t = ∑ j, (branch t j - f t)^2 := by
    simp only [gap, sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul,
      ← mul_sum, sum_const, card_univ, nsmul_eq_mul, hmean]
    ring
  have hn : 0 ≤ gap := fun t => by rw [hgap]; positivity
  have hc : Continuous gap := hsecond.sub (continuous_const.mul (hf.pow 2))
  have hInt : ∫ t, gap t ∂μ = 0 := by
    rw [show gap = (fun t => (∑ j, (branch t j)^2) - (Fintype.card I : ℝ) * (f t)^2) from rfl,
      integral_sub, hstationary, sub_self]
    · exact hsecond.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · exact (continuous_const.mul (hf.pow 2)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hx : gap x = 0 := by
    by_contra hne
    exact (integral_pos_of_integrable_nonneg_nonzero hc
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hn hne).ne'
      hInt
  have hi := single_le_sum (f := fun j => (branch x j - f x)^2)
    (fun j _ => sq_nonneg _) (mem_univ i)
  rw [← hgap, hx] at hi
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hi (sq_nonneg _)))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Cesàro average of the first positive number of iterates, starting with the identity. -/
noncomputable def mean (P : E →L[ℝ] E) (f : E) (n : ℕ) : E :=
  ((n : ℝ) + 1)⁻¹ • ∑ j ∈ range (n + 1), P^[j] f

private theorem sum_displace (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (∑ j ∈ range n, P^[j] f) - ∑ j ∈ range n, P^[j] f = P^[n] f - f := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_range_succ, map_add, Function.iterate_succ_apply' P]
    rw [show P (∑ j ∈ range n, P^[j] f) = (P^[n] f - f) + ∑ j ∈ range n, P^[j] f from
      sub_eq_iff_eq_add.mp ih]
    abel

/-- Telescoping gives the difference of the last and first iterates divided by length. -/
theorem mean_displacement (P : E →L[ℝ] E) (f : E) (n : ℕ) :
    P (mean P f n) - mean P f n = ((n : ℝ) + 1)⁻¹ • (P^[n+1] f - f) := by
  rw [mean, map_smul, ← smul_sub, sum_displace]

private theorem iter_bound (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) (n : ℕ) :
    ‖P^[n] f‖ ≤ ‖f‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (hP _).trans ih

/-- A contraction has asymptotically fixed Cesàro averages. -/
theorem mean_asymptotically_fixed (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖) (f : E) :
    Tendsto (fun n => P (mean P f n) - mean P f n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  apply squeeze_zero (g := fun n : ℕ => ((n : ℝ) + 1)⁻¹ * (‖f‖ + ‖f‖))
    (fun _ => norm_nonneg _)
  · intro n
    rw [mean_displacement, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      (add_le_add (iter_bound P hP f (n+1)) le_rfl)) (by positivity)
  · simpa [mul_comm] using ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop.const_mul (‖f‖ + ‖f‖)

/-- A continuous invariant statistic selects the limit of relatively compact
Cesàro averages. In the frame-space application the statistic is integration. -/
theorem mean_tendsto (P : E →L[ℝ] E) (hP : ∀ x, ‖P x‖ ≤ ‖x‖)
    (A : E →L[ℝ] ℝ) (hA : ∀ x, A (P x) = A x) (f g : E)
    (hcompact : IsCompact (closure (range (mean P f))))
    (hfixed : ∀ x, P x = x → A x = A f → x = g) :
    Tendsto (mean P f) atTop (𝓝 g) := by
  apply hcompact.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall fun n => subset_closure (mem_range_self n))
  intro x _ hx
  obtain ⟨s, hs, hlim⟩ := hx.tendsto_subseq
  apply hfixed
  · have lim := ((P.continuous.continuousAt.tendsto.comp hlim).sub hlim)
    have lim0 := (mean_asymptotically_fixed P hP f).comp hs.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique lim lim0)
  · have hiter (j : ℕ) : A (P^[j] f) = A f := by
      induction j with
      | zero => rfl
      | succ j ih => rw [Function.iterate_succ_apply', hA, ih]
    have hav (n : ℕ) : A (mean P f n) = A f := by
      simp [mean, map_smul, map_sum, hiter, smul_eq_mul, inv_mul_cancel_left₀ (by positivity : (n:ℝ)+1≠0)]
    apply tendsto_nhds_unique (A.continuous.continuousAt.tendsto.comp hlim)
    simp [Function.comp_def, hav]

end CoverFrameMixing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochBoundary

/-!
# Area of a boundary strip in a hyperbolic polygon

The last motion of Lemma 6.1 rounds each endpoint to its tile site. The
geometric input is that an `r`-neighborhood of finitely many geodesic sides
has area `O(r)`. We bound an actual hyperbolic ball using Mathlib's invariant
area measure `dx dy / y²`, then cover each unit-speed side with balls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Real Metric MeasureTheory Set
open scoped ENNReal NNReal

private theorem sinh_le_cosh_one_mul {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    sinh r ≤ cosh 1 * r := by
  have h := norm_image_sub_le_of_norm_deriv_le_segment'
    (f := Real.sinh) (f' := Real.cosh) (a := 0) (b := 1) (C := cosh 1)
    (fun x _ => (hasDerivAt_sinh x).hasDerivWithinAt)
    (fun x hx => by rw [Real.norm_eq_abs, abs_of_pos (cosh_pos _)]; exact
      cosh_le_cosh.mpr (by simpa [abs_of_nonneg hx.1] using hx.2.le)) r hr
  simpa [Real.norm_eq_abs, abs_of_nonneg (sinh_nonneg_iff.mpr hr.1)] using h

/-- A uniform quadratic upper bound on the area of an actual hyperbolic ball,
independent of its height in the upper half-plane. -/
theorem hyperbolic_ball_area_le (z : UpperHalfPlane) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    volume (closedBall z r) ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
  let region := ((↑) : UpperHalfPlane → ℂ) '' closedBall z r
  let A := exp 1 / z.im
  have hA : 0 ≤ A := (div_pos (exp_pos _) z.im_pos).le
  have hrad : 0 ≤ z.im * sinh r := mul_nonneg z.im_pos.le (sinh_nonneg_iff.mpr hr.1)
  have hf (x : ℂ) (hx : x ∈ region) :
      (↑((1 / ‖x.im‖₊)^2 : ℝ≥0) : ℝ≥0∞) ≤ ENNReal.ofReal (A^2) := by
    obtain ⟨w, hw, rfl⟩ := hx
    have hlog := (UpperHalfPlane.dist_log_im_le w z).trans hw
    rw [Real.dist_eq, abs_le] at hlog
    have hratio : z.im ≤ exp 1 * w.im := by
      rw [← Real.exp_log z.im_pos, ← Real.exp_log w.im_pos, ← exp_add, Real.exp_le_exp]
      linarith [hlog.1, hr.2]
    have hrecip : 1 / w.im ≤ A := (div_le_div_iff₀ w.im_pos z.im_pos).mpr (by simpa using hratio)
    rw [← ENNReal.ofReal_coe_nnreal]
    apply ENNReal.ofReal_le_ofReal
    change (↑((1 / ‖w.im‖₊)^2 : ℝ≥0) : ℝ) ≤ A^2
    push_cast
    rw [Real.norm_eq_abs, abs_of_pos w.im_pos]
    exact pow_le_pow_left₀ (one_div_nonneg.mpr w.im_pos.le) hrecip 2
  rw [UpperHalfPlane.volume_eq_lintegral]
  calc
    _ ≤ ∫⁻ _ : ℂ in region, ENNReal.ofReal (A^2) :=
      setLIntegral_mono measurable_const hf
    _ = ENNReal.ofReal (A^2) * ENNReal.ofReal (z.im * sinh r)^2 * NNReal.pi := by
      simp [region, UpperHalfPlane.image_coe_closedBall, mul_assoc]
    _ = ENNReal.ofReal ((exp 1 * sinh r)^2 * Real.pi) := by
      rw [← ENNReal.ofReal_pow hrad, ← ENNReal.ofReal_mul (sq_nonneg _),
        ← ENNReal.ofReal_coe_nnreal (p := NNReal.pi), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      dsimp [A]
      rw [← mul_pow, ← mul_assoc, div_mul_cancel₀ _ z.im_ne_zero]
    _ ≤ ENNReal.ofReal ((exp 1 * cosh 1)^2 * Real.pi * r^2) := by
      apply ENNReal.ofReal_le_ofReal
      have h := pow_le_pow_left₀ (mul_nonneg (exp_pos 1).le (sinh_nonneg_iff.mpr hr.1))
        (mul_le_mul_of_nonneg_left (sinh_le_cosh_one_mul hr) (exp_pos 1).le) 2
      convert mul_le_mul_of_nonneg_right h Real.pi_pos.le using 1
      ring

/-- Points within distance `r` of some point on a parametrized side. -/
def sideStrip (γ : ℝ → UpperHalfPlane) (L r : ℝ) : Set UpperHalfPlane :=
  {z | ∃ t ∈ Icc (0 : ℝ) L, dist z (γ t) ≤ r}

/-- A side of length `L` needs at most `⌊L/r⌋ + 1` radius-`2r` balls to
cover its radius-`r` strip. The total area is linear in `r`. -/
theorem sideStrip_area_le (γ : ℝ → UpperHalfPlane) (hγ : LipschitzWith 1 γ)
    {L r : ℝ} (hL : 0 ≤ L) (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (sideStrip γ L r) ≤
      ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L+1) * r) := by
  let K := ⌊L / r⌋₊ + 1
  let ballAt (i : Fin K) := closedBall (γ ((i : ℕ) * r)) (2*r)
  have hc : sideStrip γ L r ⊆ ⋃ i : Fin K, ballAt i := by
    intro z hz
    obtain ⟨t, ht, hd⟩ := hz
    let k := ⌊t / r⌋₊
    have hk : k < K := Nat.lt_succ_of_le (Nat.floor_mono (div_le_div_of_nonneg_right ht.2 hr.le))
    refine mem_iUnion.mpr ⟨⟨k,hk⟩, ?_⟩
    have hlo : (k : ℝ) * r ≤ t :=
      (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg ht.1 hr.le))
    have hup := (div_lt_iff₀ hr).mp (Nat.lt_floor_add_one (t / r))
    have hdγ := hγ.dist_le_mul t ((k : ℝ) * r)
    rw [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hlo)] at hdγ
    change dist z (γ ((k : ℝ)*r)) ≤ 2*r
    linarith only [dist_triangle z (γ t) (γ ((k : ℝ)*r)), hd, hdγ, hup]
  let C := (exp 1 * cosh 1)^2 * Real.pi
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (i : Fin K) : volume (ballAt i) ≤ ENNReal.ofReal (C * (2*r)^2) :=
    hyperbolic_ball_area_le _ ⟨by positivity,hr1⟩
  have hK : (K : ℝ) * r ≤ L + r := by
    have h := (le_div_iff₀ hr).mp (Nat.floor_le (div_nonneg hL hr.le))
    dsimp [K]
    push_cast
    linarith
  calc
    _ ≤ volume (⋃ i : Fin K, ballAt i) := measure_mono hc
    _ ≤ ∑ i, volume (ballAt i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ _ : Fin K, ENNReal.ofReal (C * (2*r)^2) := Finset.sum_le_sum fun i _ => hb i
    _ = ENNReal.ofReal ((K : ℝ) * (C * (2*r)^2)) := by
      simp [ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      have hprod := mul_le_mul_of_nonneg_right (hK.trans (show L+r ≤ L+1 by linarith))
        (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hC) hr.le)
      dsimp [C] at hprod ⊢
      linarith only [hprod]

/-- The full strip around finitely many geodesic sides of a polygon has
the same linear bound, with the sum of the side constants. -/
theorem polygonStrip_area_le {E : Type*} [Fintype E] (γ : E → ℝ → UpperHalfPlane)
    (L : E → ℝ) (hγ : ∀ e, LipschitzWith 1 (γ e)) (hL : ∀ e, 0 ≤ L e)
    {r : ℝ} (hr : 0 < r) (hr1 : 2*r ≤ 1) :
    volume (⋃ e, sideStrip (γ e) (L e) r) ≤
      ENNReal.ofReal ((∑ e, 4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1)) * r) := by
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ e, ENNReal.ofReal (4 * (exp 1 * cosh 1)^2 * Real.pi * (L e + 1) * r) :=
      Finset.sum_le_sum fun e _ => sideStrip_area_le _ (hγ e) (hL e) hr hr1
    _ = _ := by
      rw [Finset.sum_mul, ENNReal.ofReal_sum_of_nonneg]
      exact fun e _ => by have := hL e; positivity

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochLocality

/-!
# Locality and rounding bounds for a shortening epoch

A moved tile has only boundedly many possible destination neighbors, and each
destination has only boundedly many source neighbors. The first estimate
below bounds the change in the spatial concentration of the wire counts
under such a move. The second controls rounding back to tile sites, when a
positive-length segment crosses a tile boundary with probability at most
a fixed constant times its length. Neither estimate requires independence
between the segments of a pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Squared concentration of local counts after a move with bounded numbers
of source neighbors and destination neighbors. -/
theorem sum_sq_locality [DecidableEq α] (sources : β → Finset α) (old : α → ℝ) (new : β → ℝ)
    (fanIn fanOut : ℕ) (hnew : ∀ b, 0 ≤ new b)
    (hload : ∀ b, new b ≤ ∑ a ∈ sources b, old a)
    (hIn : ∀ b, (sources b).card ≤ fanIn)
    (hOut : ∀ a, (univ.filter fun b => a ∈ sources b).card ≤ fanOut) :
    ∑ b, new b ^ 2 ≤ (fanIn : ℝ) * fanOut * ∑ a, old a ^ 2 := by
  classical
  have hlocal (b : β) :
      new b ^ 2 ≤ (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 := by
    calc
      _ ≤ (∑ a ∈ sources b, old a) ^ 2 := by
        apply pow_le_pow_left₀ (hnew b) (hload b)
      _ ≤ ((sources b).card : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
        sq_sum_le_card_mul_sum_sq
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hIn b)
        (sum_nonneg fun a _ => sq_nonneg (old a))
  have hsum :
      (∑ b, ∑ a ∈ sources b, old a ^ 2) ≤ (fanOut : ℝ) * ∑ a, old a ^ 2 := by
    calc
      _ = ∑ b, ∑ a, if a ∈ sources b then old a ^ 2 else 0 := by
        simp_rw [← sum_filter]
        simp
      _ = ∑ a, ∑ b, if a ∈ sources b then old a ^ 2 else 0 := sum_comm
      _ ≤ ∑ a, (fanOut : ℝ) * old a ^ 2 := by
        apply sum_le_sum
        intro a _
        rw [← sum_filter]
        simpa using mul_le_mul_of_nonneg_right
          (show ((univ.filter fun b => a ∈ sources b).card : ℝ) ≤ fanOut
            by exact_mod_cast hOut a) (sq_nonneg (old a))
      _ = _ := (mul_sum _ _ _).symm
  calc
    _ ≤ ∑ b, (fanIn : ℝ) * ∑ a ∈ sources b, old a ^ 2 :=
      sum_le_sum fun b _ => hlocal b
    _ = (fanIn : ℝ) * ∑ b, ∑ a ∈ sources b, old a ^ 2 := (mul_sum _ _ _).symm
    _ ≤ _ := by rw [mul_assoc]; gcongr

/-- Some global motion leaves at most the expected upper bound on the total
nonlocal bits. The widths count multiplicities of the original segments. -/
theorem exists_site_rounding (prob : α → ℝ) (width length : β → ℝ)
    (separate : α → β → Bool) (C : ℝ) (hp : ∀ u, 0 ≤ prob u)
    (ht : ∑ u, prob u = 1) (hw : ∀ b, 0 ≤ width b)
    (hcross : ∀ b, (∑ u, if separate u b then prob u else 0) ≤ C * length b) :
    ∃ u, (∑ b, if separate u b then width b else 0) ≤ C * ∑ b, width b * length b := by
  classical
  let crossing (u : α) := ∑ b, if separate u b then width b else 0
  have hexp : ∑ u, prob u * crossing u ≤ C * ∑ b, width b * length b := by
    calc
      _ = ∑ b, width b * ∑ u, if separate u b then prob u else 0 := by
        unfold crossing
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro b _
        apply sum_congr rfl
        intro u _
        cases separate u b <;> simp [mul_comm]
      _ ≤ ∑ b, width b * (C * length b) := by
        exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hcross b) (hw b)
      _ = _ := by simp_rw [mul_left_comm (width _) C, mul_sum]
  by_contra! h
  obtain ⟨u, hu⟩ : ∃ u, 0 < prob u := by
    by_contra! hzero
    have : ∑ u, prob u ≤ 0 := sum_nonpos fun i _ => hzero i
    linarith
  have hstrict : ∑ u, prob u * (C * ∑ b, width b * length b) < ∑ u, prob u * crossing u :=
    sum_lt_sum (fun v _ => mul_le_mul_of_nonneg_left (h v).le (hp v))
      ⟨u, mem_univ u, mul_lt_mul_of_pos_left (h u) hu⟩
  rw [← sum_mul, ht, one_mul] at hstrict
  linarith

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutes

/-! # Mean congestion of translated routes

In Proposition 7.2 the intermediate site is uniform in the finite tile group. For each displacement,
`path` records the sites on a chosen simple path from the identity. The two legs use the same
intermediate site. Independence between the legs is unnecessary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset

variable {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]

/-- Whether the path from `source` to `middle` visits `site`, as a natural number. -/
def legVisit (path : G → Finset G) (source site middle : G) : ℕ :=
  if source⁻¹ * site ∈ path (source⁻¹ * middle) then 1 else 0

/-- The two legs of a wire contribute separately at their common intermediate vertex. -/
def routeVisit (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) : ℕ :=
  legVisit path (left w) site middle + legVisit path (right w) site middle

omit [Fintype G] [Fintype W] in
/-- A wire visits a specified site at most twice. -/
theorem routeVisit_le_two (path : G → Finset G) (left right : W → G) (w : W) (site middle : G) :
    routeVisit path left right w site middle ≤ 2 := by
  unfold routeVisit legVisit
  split <;> split <;> decide

private theorem leg_sum (path : G → Finset G) (site : G) :
    ∑ x : G, ∑ m : G, legVisit path x site m = ∑ u : G, (path u).card := by
  calc
    _ = ∑ x : G, ∑ u : G, if x⁻¹ * site ∈ path u then 1 else 0 := by
      apply sum_congr rfl
      intro x _
      exact Equiv.sum_comp (Equiv.mulLeft x⁻¹) (fun u => if x⁻¹ * site ∈ path u then (1 : ℕ) else 0)
    _ = ∑ u : G, ∑ x : G, if x⁻¹ * site ∈ path u then 1 else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      apply Eq.trans (((Equiv.inv G).trans (Equiv.mulRight site)).sum_comp
        (fun y => if y ∈ path u then (1 : ℕ) else 0))
      simp

omit [Group G] in
private theorem endpoint_sum_le (endpoint : W → G) (k : ℕ)
    (h : ∀ x, (univ.filter fun w => endpoint w = x).card ≤ k) (cost : G → ℕ) :
    ∑ w, cost (endpoint w) ≤ k * ∑ x, cost x := by
  classical
  rw [← univ.sum_fiberwise endpoint (fun w => cost (endpoint w)), mul_sum]
  apply sum_le_sum
  intro x _
  calc
    _ = ∑ _w ∈ univ.filter (fun w => endpoint w = x), cost x := by
      apply sum_congr rfl
      intro w hw
      rw [(mem_filter.mp hw).2]
    _ = _ * cost x := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (h x)

/-- Averaging the two translated paths gives a per-site load at most `2*k*h`.
Here `k` bounds the multiplicity of each endpoint and `h` bounds the number of sites on a path. -/
theorem routeVisit_mean_le (path : G → Finset G) (left right : W → G) (k h : ℕ)
    (hleft : ∀ x, (univ.filter fun w => left w = x).card ≤ k)
    (hright : ∀ x, (univ.filter fun w => right w = x).card ≤ k)
    (hpath : ∀ u, (path u).card ≤ h) (site : G) :
    (∑ w : W, (∑ m : G, (routeVisit path left right w site m : ℝ)) / Fintype.card G)
      ≤ (2 * k * h : ℕ) := by
  have hp : ∑ u, (path u).card ≤ Fintype.card G * h := by
    simpa using (sum_le_sum (s := univ) (fun u _ => hpath u))
  have hs (endpt : W → G) (he : ∀ x, (univ.filter fun w => endpt w = x).card ≤ k) :
      ∑ w, ∑ m, legVisit path (endpt w) site m ≤ k * (Fintype.card G * h) := by
    exact (endpoint_sum_le endpt k he (fun x => ∑ m, legVisit path x site m)).trans
      (by rw [leg_sum path site]; exact Nat.mul_le_mul_left k hp)
  have hb : ∑ w, ∑ m, routeVisit path left right w site m ≤ 2 * k * h * Fintype.card G := by
    simp only [routeVisit, sum_add_distrib]
    have hl := hs left hleft
    have hr := hs right hright
    nlinarith
  rw [← sum_div, div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)]
  exact_mod_cast hb

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanRows

/-! # Local tests for a proposed shared Boolean computation

Every gate is checked on its two operand references (one in the case of negation)
and its proposed output. These tests force the entire gate assignment uniquely.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanRows

open VPVNP.BooleanTranscript

variable {σ : Type*}

/-- The instruction at position `i` can reference exactly the preceding positions. -/
def row : {n : ℕ} → Program σ n → (i : Fin n) → Gate σ i.val
  | _, .nil => fun i => i.elim0
  | _, .snoc p g => Fin.lastCases g (fun i => row p i)

/-- The values of the wires before `i`. -/
def before {n : ℕ} (v : Fin n → Bool) (i : Fin n) (j : Fin i.val) : Bool :=
  v ⟨j.val, j.isLt.trans i.isLt⟩

private theorem before_cast {n : ℕ} (v : Fin (n+1) → Bool) (i : Fin n) :
    before v i.castSucc = before (Fin.init v) i := rfl

private theorem before_last {n : ℕ} (v : Fin (n+1) → Bool) :
    before v (Fin.last n) = Fin.init v := rfl

/-- The product of the local constraints has a single satisfying gate transcript. -/
theorem rows_iff {n : ℕ} (p : Program σ n) (x : σ → Bool) (v : Fin n → Bool) :
    (∀ i, (row p i).eval x (before v i) = v i) ↔ v = p.run x := by
  induction p with
  | nil => simp [Subsingleton.elim v (Program.nil.run x)]
  | @snoc k p g ih =>
    constructor
    · intro h
      have prev : Fin.init v = p.run x := (ih (Fin.init v)).mp fun i => by
        simpa only [row, Fin.lastCases_castSucc, before_cast, Fin.init] using h i.castSucc
      have last : g.eval x (Fin.init v) = v (Fin.last k) := by
        simpa only [row, Fin.lastCases_last, before_last] using h (Fin.last k)
      funext i
      induction i using Fin.lastCases with
      | last => simpa [Program.run, ← prev] using last.symm
      | cast i => simpa only [Program.run, Fin.snoc_castSucc, Fin.init] using congrFun prev i
    · rintro rfl i
      induction i using Fin.lastCases with
      | last => simp [row, before_last, Program.run]
      | cast i =>
        simpa only [row, Fin.lastCases_castSucc, before_cast, Program.run, Fin.init_snoc,
          Fin.snoc_castSucc] using (ih (p.run x)).mpr rfl i

end ParseBatch.BooleanRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingParallelFrame

/-! # Parallel Boolean verifiers on a shared input

The fusion construction tests one local crossing per step. Their input references
can point to the same guessed occupancy bits. Concatenating the verifier programs
retains all outputs and charges each local gate list only once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.VerifierNetwork

variable {σ τ ρ : Type*} [Fintype σ] [Fintype τ] [Fintype ρ]

/-- Run two verifier frames on the same input and expose both output arrays. -/
noncomputable def parallelFrame (f : Frame σ τ) (g : Frame σ ρ) : Frame σ (τ ⊕ ρ) :=
  VPVNP.JointScalar.parallel f g

@[simp] theorem parallelFrame_size (f : Frame σ τ) (g : Frame σ ρ) :
    (parallelFrame f g).size = f.size + g.size := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inl (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (i : τ) :
    (parallelFrame f g).eval x (.inl i) = f.eval x i := by simp [parallelFrame]

@[simp] theorem parallelFrame_eval_inr (f : Frame σ τ) (g : Frame σ ρ) (x : σ → Bool) (j : ρ) :
    (parallelFrame f g).eval x (.inr j) = g.eval x j := by simp [parallelFrame]

/-- A finite family of verifier frames with potentially different output arities
has one combined frame. Only a single shared initialization gate is needed. -/
theorem exists_parallelFrames {ι : Type*} [Fintype ι] {out : ι → Type*} [∀ i, Fintype (out i)]
    (f : ∀ i, Frame σ (out i)) :
    ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i, (f i).size ∧
      ∀ x i j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
  classical
  have partials (s : Finset ι) :
      ∃ p : Frame σ (Σ i, out i), p.size ≤ 1 + ∑ i ∈ s, (f i).size ∧
        ∀ i ∈ s, ∀ x j, p.eval x ⟨i,j⟩ = (f i).eval x j := by
    induction s using Finset.induction_on with
    | empty =>
      let start : Frame σ Empty := Frame.initial Empty.elim
      let init : Frame σ Unit := start.step fun _ => .const false
      have h := Frame.step_size_le start (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
      exact ⟨init.select (fun _ => ()), by simpa [init, start] using h, by simp⟩
    | @insert i s hi ih =>
      obtain ⟨p, hsize, h⟩ := ih
      let pick (a : Σ j, out j) : (Σ j, out j) ⊕ out i :=
        if h : a.1 = i then .inr (h ▸ a.2) else .inl a
      refine ⟨(parallelFrame p (f i)).select pick, ?_, ?_⟩
      · simp only [Frame.select_size, parallelFrame_size, Finset.sum_insert hi]
        omega
      · intro j hj x v
        rcases Finset.mem_insert.mp hj with rfl | hj
        · simp [pick]
        · have hne : j ≠ i := fun e => hi (e ▸ hj)
          simpa [pick, hne] using h j hj x v
  obtain ⟨p, hp, he⟩ := partials Finset.univ
  exact ⟨p, hp, fun x i j => he i (Finset.mem_univ _) x j⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierConjunction

/-! # Conjunctions of independently addressed Boolean checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {σ : Type*}

/-- Test every member of a fixed finite list of predicates. -/
def every : {k : ℕ} → (Fin k → Expr σ) → Expr σ
  | 0, _ => .const true
  | _+1, f => .and (f 0) (every (fun i => f i.succ))

/-- The list test is true precisely when all its constituents are true. -/
theorem every_eval {k : ℕ} (f : Fin k → Expr σ) (z : σ → Bool) :
    (every f).eval z = true ↔ ∀ i, (f i).eval z = true := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.eval]
  | succ k ih =>
    rw [every, StatementCircuit.Expr.eval, Bool.and_eq_true, ih, Fin.forall_fin_succ]

/-- Each check contributes its own expression size and at most one conjunction. -/
theorem every_size {k : ℕ} (f : Fin k → Expr σ) (D : ℕ) (h : ∀ i, (f i).size ≤ D) :
    (every f).size ≤ (D+1)*k + 1 := by
  induction k with
  | zero => simp [every, StatementCircuit.Expr.size]
  | succ k ih =>
    have h' := ih (fun i => f i.succ) (fun i => h i.succ)
    have h₀ := h 0
    simp only [every, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end
