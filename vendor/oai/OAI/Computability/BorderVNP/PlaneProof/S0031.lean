module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0020
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Nullstellensatz
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.RingTheory.Polynomial.Ideal
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.ModelGateExtension
public import OAI.Computability.VPVNP.GradedComponents
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import OAI.Computability.BorderVNP.PlaneProof.S0021
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import OAI.Computability.VPVNP.EffectiveNullstellensatz
public import OAI.Computability.VPVNP.MacaulayReduction
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.VPVNP.Circuits
public import OAI.Computability.VPVNP.BalancedCoefficients

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchJacobianGeneric

/-! # Generic nonvanishing of the cleared Jacobian equation

Pass from the constant field to its rational function field in the deformation
parameter. Specializing only the chart coordinates at a point off the denominator
leaves the monic determinant pencil. Thus the polynomial exceptional function used
in §9.2 is nonzero over the generic parameter field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T ι : Type*} [Field K] [Field T] [Algebra K T]
variable [Fintype ι] [DecidableEq ι]

omit [Algebra K T] in
private theorem map_rationalJacobianAt (inc : K →+* T) (z : ι → K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) :
    inc.mapMatrix (rationalJacobianAt z den num) =
      rationalJacobianAt (inc ∘ z) (map inc den) (fun i => map inc (num i)) := by
  ext i j
  change inc (_ / _) = _ / _
  simp only [map_div₀, map_sub, map_mul, map_pow, aeval_eq_eval, map_eval, pderiv_map]

omit [Algebra K T] in
/-- The monic determinant pencil remains nonzero after an injective evaluation of the parameter ring. -/
theorem determinant_generic_scalar (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k) (A : Matrix ι ι K) :
    (Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A).det ≠ 0 := by
  have he : lift.mapMatrix (Matrix.scalar ι Polynomial.X +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A) =
      Matrix.scalar ι (lift Polynomial.X) + inc.mapMatrix A := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [Matrix.scalar, hc]
    · simp [Matrix.scalar, hij, hc]
  rw [← he, ← RingHom.map_det]
  exact (map_ne_zero_iff lift hi).mpr (determinant_generic_ne_zero A)

/-- Over the rational deformation-parameter field the cleared Jacobian determinant is a
nonzero formal polynomial, for every square rational system with nonzero denominator. -/
theorem generic_jacobianNumerator_ne_zero [Infinite K] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K) (hd : den ≠ 0) :
    (jacobianNumerator (algebraMap (Polynomial K) T Polynomial.X)
      (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))).det ≠ 0 := by
  have hz : ∃ z : ι → K, eval z den ≠ 0 := by
    by_contra! h
    exact hd (MvPolynomial.funext fun z => by simpa using h z)
  obtain ⟨z, hz⟩ := hz
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hd' : aeval (inc ∘ z) (map inc den) ≠ 0 := by
    rw [aeval_eq_eval, ← map_eval]
    exact (map_ne_zero_iff inc inc.injective).mpr hz
  have hc (a : K) : lift (Polynomial.C a) = inc a :=
    (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm
  have hdet := determinant_generic_scalar inc lift (IsFractionRing.injective _ _) hc
    (rationalJacobianAt z den num)
  rw [map_rationalJacobianAt inc z den num] at hdet
  intro he
  have hh := aeval_jacobianNumerator_det (inc ∘ z) (lift Polynomial.X) (map inc den)
    (fun i => map inc (num i)) hd'
  rw [he, map_zero] at hh
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hd')) hdet hh.symm

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchFiberLocus

/-! # Prime components of an isolated fiber

In the coordinate ring of an affine chart, the full list of output residuals and
hyperplanes has finite common zero locus. Consequently every prime containing
these residuals is maximal, which is the base-locus condition for the weighted cuts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K σ A : Type*} [Field K] [IsAlgClosed K] [Finite σ] [CommRing A]

/-- A prime ideal of a polynomial ring over an algebraically closed field with finite
geometric zero set is a closed point. -/
theorem prime_isMaximal_of_finite_locus (P : Ideal (MvPolynomial σ K)) [hP : P.IsPrime]
    (hf : (zeroLocus K P).Finite) : P.IsMaximal := by
  classical
  let points := hf.toFinset
  let m (x : σ → K) := vanishingIdeal K {x}
  have hle : points.inf m ≤ P := by
    intro g hg
    rw [← MvPolynomial.IsPrime.vanishingIdeal_zeroLocus (K := K) P]
    intro x hx
    have hx' : x ∈ points := hf.mem_toFinset.mpr hx
    exact (Finset.inf_le (f := m) hx' hg) x rfl
  obtain ⟨x, _, hx⟩ := hP.inf_le'.mp hle
  have hm : (m x).IsMaximal := inferInstanceAs (vanishingIdeal K {x}).IsMaximal
  exact (hm.eq_of_le hP.ne_top hx) ▸ hm

/-- A finite full-coefficient locus in an affine presentation gives precisely the prime
condition needed for slice descent. The ring presentation need only be surjective. -/
theorem prime_isMaximal_of_finite_coeff_locus (π : MvPolynomial σ K →+* A)
    (hπ : Function.Surjective π) (p : Polynomial A)
    (hf : (zeroLocus K ((Ideal.span (Set.range p.coeff)).comap π)).Finite)
    (P : Ideal A) (hP : P.IsPrime) (hp : ∀ n, p.coeff n ∈ P) : P.IsMaximal := by
  let := hP
  have hinc : Ideal.span (Set.range p.coeff) ≤ P := Ideal.span_le.mpr (Set.range_subset_iff.mpr hp)
  let := prime_isMaximal_of_finite_locus (P.comap π) (hf.subset
    (zeroLocus_anti_mono (Ideal.comap_mono hinc)))
  have hm : ((P.comap π).map π).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le hπ
    (fun _ hx ↦ show _ ∈ P from hx ▸ P.zero_mem)
  simpa [Ideal.map_comap_of_surjective π hπ] using hm

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DecisionDeformationCurve

/-! # A curve above the isolated zero in the special fiber

For the affine coordinate ring, adjoin the deformation parameter and replace
each cut by its sum with the parameter times a perturbation. No genericity of
the perturbations is needed for the existence of the horizontal component.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open Polynomial

variable {R ι : Type*} [CommRing R]

/-- The equation `G + t ℓ` in the coordinate ring of the variety times the affine line. -/
noncomputable def perturbEquation (G ℓ : R) : Polynomial R := C G + X * C ℓ

private theorem isolated_special_fiber {G ℓ : ι → R} {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    m.comap constantCoeff ∈
      (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i))) ⊔
        Ideal.span {(X : Polynomial R)}).minimalPrimes := by
  let f : Polynomial R →+* R := constantCoeff
  let I := Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))
  have surj : Function.Surjective f := constantCoeff_surjective
  have : m.IsPrime := isolated.isPrime
  have him : I.map f = Ideal.span (Set.range G) := by
    rw [Ideal.map_span, ← Set.range_comp]
    congr 2
    funext i
    simp [f, perturbEquation]
  have hker : RingHom.ker f = Ideal.span {X} := ker_constantCoeff
  refine ⟨⟨Ideal.comap_isPrime f m, sup_le (Ideal.map_le_iff_le_comap.mp ?_) ?_⟩, ?_⟩
  · exact him ▸ isolated.le
  · rw [← hker]
    exact Ideal.comap_mono bot_le
  · intro Q hQ hQm
    have : Q.IsPrime := hQ.1
    have hkQ : RingHom.ker f ≤ Q := hker ▸ le_sup_right.trans hQ.2
    have hQim := Ideal.map_isPrime_of_surjective surj hkQ
    have hsub : Ideal.span (Set.range G) ≤ Q.map f := him ▸ Ideal.map_mono (le_sup_left.trans hQ.2)
    have hlim : Q.map f ≤ m := Ideal.map_le_iff_le_comap.mpr hQm
    have hinv := Ideal.comap_mono (f := f) (isolated.2 ⟨hQim, hsub⟩ hlim)
    rwa [Ideal.comap_map_of_surjective f surj, ← RingHom.ker_eq_comap_bot,
      sup_eq_left.mpr hkQ] at hinv

/-- With one equation per dimension, every choice of affine perturbations has
a dominant irreducible curve through the specified isolated zero. -/
theorem deformation_curve {E A : Type*} [Field E] [CommRing A] [Algebra E A]
    [Algebra.FiniteType E A] {d : ℕ} (G ℓ : Fin d → A) (m : Ideal A) [m.IsMaximal]
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range G)).minimalPrimes) :
    ∃ P ∈ (Ideal.span (Set.range (fun i => perturbEquation (G i) (ℓ i)))).minimalPrimes,
      P < m.comap constantCoeff ∧ ringKrullDim (Polynomial A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := E) (Ideal.Quotient.mk P X)) := by
  classical
  let eqns := Finset.univ.image (fun i => perturbEquation (G i) (ℓ i))
  have he : (eqns : Set (Polynomial A)) = Set.range (fun i => perturbEquation (G i) (ℓ i)) := by
    simp [eqns]
  let M := m.comap (constantCoeff : Polynomial A →+* A)
  have : M.IsMaximal := Ideal.comap_isMaximal_of_surjective constantCoeff constantCoeff_surjective
  have : M.LiesOver m := ⟨by ext x; change x ∈ m ↔ constantCoeff (C x) ∈ m; simp⟩
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing E A
  have : Algebra.FiniteType E (Polynomial A) :=
    Algebra.FiniteType.trans (S := A) inferInstance inferInstance
  have hheight : (eqns.card : ℕ∞) < M.height := by
    rw [Polynomial.height_eq_height_add_one m M, height]
    have hcount : eqns.card ≤ d := (Finset.card_image_le).trans_eq (Fintype.card_fin d)
    exact_mod_cast Nat.lt_succ_of_le hcount
  obtain ⟨P, hP, hM, hd, hdom⟩ := Branch.exists_affine_curve (K := E) eqns X M
    (he ▸ isolated_special_fiber (ℓ := ℓ) isolated) hheight
  exact ⟨P, he ▸ hP, hM, hd, hdom⟩

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingTicks

/-!
# The team tick estimate after physical routing

Equation (8.3) separates public record work, individual wire work, and the
fixed-degree loops on labels and teams. This file checks the final comparison
against the team clock, uniformly in the stretched-exponential batch size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Filter TeamScales

/-- The number of labels in the product alphabet of §8.1, with its integer ceiling. -/
noncomputable def labelCount (a : ℕ) (α : ℝ) (n : ℕ) : ℕ :=
  ⌈(n : ℝ) ^ (3 * α)⌉₊ ^ a

private theorem labels_plus_teams {a R n : ℕ} {α : ℝ} (ha : 1 ≤ a) (hα : 0 ≤ α)
    (hn : 1 ≤ n) (hR : (R : ℝ) ≤ (n : ℝ) ^ (2 * α)) :
    (labelCount a α n : ℝ) + R ≤ ((2 : ℝ)^a + 1) * (n : ℝ) ^ (3 * α * a) := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha' : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hbase := Real.one_le_rpow hn' (by positivity : 0 ≤ 3*α)
  have ceilbound := Nat.ceil_lt_add_one (show 0 ≤ (n : ℝ) ^ (3*α) by positivity)
  have hc : (⌈(n : ℝ) ^ (3*α)⌉₊ : ℝ) ≤ 2 * (n : ℝ) ^ (3*α) := by linarith
  have hl : (labelCount a α n : ℝ) ≤ (2 : ℝ)^a * (n : ℝ) ^ (3*α*a) := by
    simpa only [labelCount, Nat.cast_pow, mul_pow, Real.rpow_mul (zero_le_one.trans hn'), Real.rpow_natCast]
      using (pow_le_pow_left₀ (by positivity) hc a)
  have hr := hR.trans (Real.rpow_le_rpow_of_exponent_le hn'
    (show 2 * α ≤ 3 * α * (a : ℝ) by nlinarith [mul_nonneg hα (sub_nonneg.mpr ha')]))
  linarith

/-- The fixed broadcast fits the stated `rn^0.96` envelope. The first term
accounts for the epoch history and the second for the `d′²` pair declarations.
The final linear term also permits the additional `o(r)` bits of §11. -/
theorem eventually_broadcast_bits (D : ℕ) {α : ℝ} (hα : 0 ≤ α) (hsmall : α < 1/100) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      A * (r * (n : ℝ) ^ (93/100 : ℝ) +
        (labelCount 1 α n : ℝ)^2 * (logWidth r n : ℝ)^D + r) <
        r * (n : ℝ) ^ (24/25 : ℝ) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (by norm_num : 0 < (1/100:ℝ))
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have epoch := Packing.eventually_le_rounded_width (by norm_num : (93/100:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  have pairs := Packing.eventually_le_rounded_width (show 6*α + 1/100 < (24/25:ℝ) by linarith)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) (A*9)
  have extra := Packing.eventually_le_rounded_width (by norm_num : (0:ℝ) < 24/25)
    (by norm_num) (by norm_num : 0 < (1/4:ℝ)) A
  filter_upwards [hpoly, epoch, pairs, extra, eventually_ge_atTop 1] with n hp he hg hx hn
  intro r hr hrω
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have hlabel := labels_plus_teams (R := 0) (a := 1) le_rfl hα hn
    (by exact_mod_cast Real.rpow_nonneg hn'.le (2*α))
  norm_num only [Nat.cast_zero, add_zero, pow_one, Nat.cast_one, mul_one] at hlabel
  have hpair : (labelCount 1 α n : ℝ)^2 ≤ 9 * (n : ℝ) ^ (6*α) := by
    have hb := pow_le_pow_left₀ (by positivity) hlabel 2
    rw [show 6*α = (3*α) * 2 by ring, Real.rpow_mul hn'.le, Real.rpow_two]
    nlinarith only [hb]
  rw [Real.rpow_zero, mul_one] at hx
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (24/25))
  change (width n (24/25) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (93/100:ℝ) + 9 * (n : ℝ) ^ (6*α) * (n : ℝ) ^ (1/100:ℝ) + r) := by
      gcongr
    _ = r * (A * (n : ℝ) ^ (93/100:ℝ)) + A*9 * (n : ℝ) ^ (6*α + 1/100) + r*A := by
      rw [Real.rpow_add hn']
      ring
    _ ≤ r * (1/4 * (width n (24/25):ℝ)) + 1/4 * (width n (24/25):ℝ) +
        r * (1/4 * (width n (24/25):ℝ)) := by gcongr
    _ ≤ (3/4:ℝ) * r * (n : ℝ) ^ (24/25:ℝ) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (24/25))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (24/25))]

/-- The full upper expression in (8.3) is strictly below the processor clock.
`D` is the fixed polylogarithm degree and `A` the fixed implicit constant.
The bound allows all `1 ≤ r ≤ 2^(n^ω)` with a common threshold. -/
theorem eventually_team_ticks (a D : ℕ) (ha : 1 ≤ a) {α ξ : ℝ} (hα : 0 ≤ α)
    (hsmall : α * (a : ℝ) < 1 / 10 ^ 6) (hξ : 0 < ξ) (hξ' : ξ < 1 / 25) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r →
      (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) → (R : ℝ) ≤ (n : ℝ) ^ (2 * α) →
      A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (exterior ξ r n + ((labelCount a α n : ℝ) + R)^10) * (logWidth r n : ℝ)^D) <
        r * (n : ℝ) ^ (1 - ξ / 2) := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 4 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A hA
  have hbudget : 0 < 1 - ξ/2 := by linarith
  have pub := Packing.eventually_le_rounded_width
    (show (19/20 : ℝ) < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have wire := Packing.eventually_le_rounded_width
    (show 1 - ξ + ξ/4 < 1 - ξ/2 by linarith) hbudget (by norm_num : 0 < (1/4:ℝ)) A
  have sparse := Packing.eventually_le_rounded_width
    (show (3 * α * (a : ℝ)) * 10 + ξ/4 < 1 - ξ/2 by linarith)
    hbudget (by norm_num : 0 < (1/4:ℝ)) (A * ((2 : ℝ)^a + 1)^10)
  filter_upwards [hpoly, pub, wire, sparse, eventually_ge_atTop 1] with n hp hpub hwire hsparse hn
  intro r R hr hrω hR
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hpol := hp r hr hrω
  have exterior_le : (exterior ξ r n : ℝ) ≤ r * (n : ℝ) ^ (1 - ξ) := by
    rw [exterior, Nat.cast_mul]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Nat.floor_le (Real.rpow_nonneg hn'.le _)
  have lab := labels_plus_teams ha hα hn hR
  have hlabels : ((labelCount a α n : ℝ) + R)^10 ≤ ((2 : ℝ)^a + 1)^10 *
      (n : ℝ) ^ (3 * α * a * 10) := by
    simpa only [mul_pow, Real.rpow_mul hn'.le (3 * α * a) (10 : ℝ), Real.rpow_ofNat] using
      (pow_le_pow_left₀ (by positivity) lab 10)
  have ht := Nat.floor_le (Real.rpow_nonneg hn'.le (1 - ξ/2))
  change (width n (1 - ξ/2) : ℝ) ≤ _ at ht
  calc
    _ ≤ A * (r * (n : ℝ) ^ (19 / 20 : ℝ) +
        (r * (n : ℝ) ^ (1 - ξ) + ((2 : ℝ)^a + 1)^10 * (n : ℝ) ^ (3*α*a*10)) *
        (n : ℝ) ^ (ξ / 4)) := by gcongr
    _ = r * (A * (n : ℝ) ^ (19 / 20 : ℝ)) + r * (A * (n : ℝ) ^ (1 - ξ + ξ/4)) +
        (A * ((2 : ℝ)^a + 1)^10) * (n : ℝ) ^ (3*α*a*10 + ξ/4) := by
      rw [Real.rpow_add hn' (1 - ξ) (ξ/4), Real.rpow_add hn' (3*α*a*10) (ξ/4)]
      ring
    _ ≤ r * (1/4 * (width n (1 - ξ/2) : ℝ)) + r * (1/4 * (width n (1 - ξ/2) : ℝ)) +
        1/4 * (width n (1 - ξ/2) : ℝ) := by gcongr
    _ ≤ (3/4 : ℝ) * r * (n : ℝ) ^ (1 - ξ/2) := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hr') (Nat.cast_nonneg (width n (1-ξ/2))),
        mul_nonneg (zero_le_one.trans hr') (sub_nonneg.mpr ht)]
    _ < _ := by nlinarith only [mul_pos (zero_lt_one.trans_le hr') (Real.rpow_pos_of_pos hn' (1-ξ/2))]

end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelHomogenizeGate

/-! # Homogenization of a multiplication gate

For degree `k` there are `k + 1` possible degree splits. Reading already computed
components through their gate references, one multiplication and one addition per
split suffice to accumulate the product component in any characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Homogenize

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n : ℕ}

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (s : Finset ι)
    (a b : ι → MvPolynomial σ R) (ha : ∀ i ∈ s, HasWire p (a i))
    (hb : ∀ i ∈ s, HasWire p (b i)) :
    ∃ l ≤ n + 2 * s.card, ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (∑ i ∈ s, a i * b i) :=
  Interpreted.append_sum_products C X p s (by simpa only [map_zero] using Interpreted.hasWire_const C X p 0) a b ha hb

/-- One degree component of a product costs at most two gates per degree split.
Every existing reference survives the extension, including the components of both inputs. -/
theorem append_product_component (p : Program R σ n) (k : ℕ) {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2 * (k + 1), ∃ q : Program R σ l, Preserves p q ∧
      HasWire q (homogeneousComponent k (a * b)) := by
  rw [homogeneousComponent_mul]
  simpa only [Finset.Nat.card_antidiagonal] using
    append_sum_products p (Finset.HasAntidiagonal.antidiagonal k) (fun ij => homogeneousComponent ij.1 a)
      (fun ij => homogeneousComponent ij.2 b)
      (fun ij hij => ha ij.1 ((Finset.HasAntidiagonal.mem_antidiagonal.mp hij) ▸ Nat.le_add_right ..))
      (fun ij hij => hb ij.2 ((Finset.HasAntidiagonal.mem_antidiagonal.mp hij) ▸ Nat.le_add_left ..))

end Homogenize

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueLaurentDerivative

/-! # The branch derivative in the Taylor jet

The Laurent derivative of each q-th power vanishes. The finite Frobenius
expansion then identifies the jet of the branch derivative with the formal
derivative of the jet in its nilpotent variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]

/-- The derivative with respect to the Laurent parameter has coefficient
(k+1) a_{k+1} at k, also for negative k. -/
theorem laurentDerivative_coeff (D : LaurentSeries K) (k : ℤ) :
    (LaurentSeries.derivative K D).coeff k = ((k + 1 : ℤ) : K) * D.coeff (k + 1) := by
  rw [LaurentSeries.derivative_apply, LaurentSeries.hasseDeriv_coeff]
  simp [zsmul_eq_mul]

private theorem parameterTerm_coeff (r : ℕ) (V : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * V).coeff k = V.coeff (k - r) := by
  rw [parameter, single_pow, coeff_single_mul]
  simp

omit [PerfectRing K p] in
/-- The derivative differentiates the power of s and kills every q-th power. -/
theorem laurentDerivative_term (hu : 0 < u) (r : ℕ) (U : LaurentSeries K) :
    LaurentSeries.derivative K (parameter K ^ r * U ^ p ^ u) =
      r • (parameter K ^ (r - 1) * U ^ p ^ u) := by
  ext k
  rw [laurentDerivative_coeff, parameterTerm_coeff, coeff_smul, nsmul_eq_mul, parameterTerm_coeff]
  by_cases h : ((p ^ u : ℕ) : ℤ) ∣ k + 1 - r
  · obtain ⟨j, hj⟩ := h
    have hz : ((k + 1 : ℤ) : K) = (r : K) := by
      have hcast := congrArg (fun x : ℤ => (x : K)) hj
      push_cast at hcast ⊢
      rw [CharP.cast_eq_zero K p, zero_pow hu.ne', zero_mul] at hcast
      exact sub_eq_zero.mp hcast
    rw [hz]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k + 1 - r = k - (r - 1) by ring]
  · rw [coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]
    by_cases hr : r = 0
    · simp [hr]
    · rw [Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_one, show k - (r - 1) = k + 1 - r by ring,
        coeff_pow_frobenius_of_not_dvd p u _ _ h, mul_zero]

variable {R : Type*} [CommRing R] [ExpChar R p]

/-- Differentiating the polynomial representative before substitution agrees with
substituting in the Laurent derivative, for any nilpotent perturbation of order q. -/
theorem eval_jetPolynomial_derivative (hu : 0 < u) (f : LaurentSeries K →+* R)
    (δ : R) (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).derivative.eval₂ f δ =
      taylorJet p u f δ hδ (LaurentSeries.derivative K D) := by
  rw [jetPolynomial, Polynomial.derivative_sum, Polynomial.eval₂_finsetSum]
  conv_rhs => rw [← sum_sections p u D]
  simp only [map_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_add_C_pow, laurentDerivative_term p u hu,
    map_nsmul, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X, Polynomial.eval₂_C]
  rw [Polynomial.eval₂_C]
  change f (_ ^ p ^ u) * (f r * (δ + f (parameter K)) ^ (r - 1)) =
    r • jetHom p u f (f (parameter K) + δ) _ (parameter K ^ (r - 1) * _ ^ p ^ u)
  rw [jetHom_term, nsmul_eq_mul, map_natCast, add_comm]
  ring

/-- The value of a Taylor jet at zero is the given Laurent series. -/
theorem taylorJet_zero (f : LaurentSeries K →+* R) (D : LaurentSeries K) :
    taylorJet p u f 0 (zero_pow (expChar_pow_pos K p u).ne') D = f D := by
  change ∑ r ∈ Finset.range _, (f (parameter K) + 0) ^ r * f (sectionSeries p u r D ^ p ^ u) = _
  simpa only [map_sum, map_mul, map_pow, add_zero] using congrArg f (sum_sections p u D)

/-- The coefficient of degree one in the jet gives the Laurent derivative. -/
theorem jetPolynomial_coeff_one (hu : 0 < u) (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff 1 = LaurentSeries.derivative K D := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  have h := eval_jetPolynomial_derivative p u hu (RingHom.id (LaurentSeries K)) 0
    (zero_pow (expChar_pow_pos K p u).ne') D
  rw [taylorJet_zero] at h
  simpa [← Polynomial.eval₂_at_apply, Polynomial.coeff_derivative] using h

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueJetJacobian

/-! # The Jacobian of the chart equations in the parameter jet

The time variable is evaluated in the coefficient ring, while each parameter
coordinate is its branch value plus an independent nilpotent increment. The
linear row of each translated equation is its evaluated Jacobian row. Their
product to the top power has just the expected determinant coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial Matrix
open scoped Classical

variable {ι E B F : Type*} [CommRing E] [CommRing B]

/-- The coefficient algebra embeds in every truncated box, including the empty box. -/
theorem algebraMap_injective (d : ℕ) : Function.Injective (algebraMap B (Carrier ι B d)) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro b hb
  change mk d (C b : MvPolynomial ι B) = 0 at hb
  by_contra h
  obtain ⟨i, hi⟩ := (mem_truncIdeal d (C b : MvPolynomial ι B)).mp
    (Ideal.Quotient.eq_zero_iff_mem.mp hb) 0 (mem_support_iff.mpr (by simpa using h))
  simp at hi

private noncomputable def shiftedValue (a : Option ι → B) : Option ι → MvPolynomial ι B
  | none => C (a none)
  | some i => C (a (some i)) + X i

/-- Evaluate the time variable and translate all parameter variables by their branch values. -/
noncomputable def shiftChart (φ : E →+* B) (a : Option ι → B) :
    MvPolynomial (Option ι) E →+* MvPolynomial ι B :=
  eval₂Hom (C.comp φ) (shiftedValue a)

/-- Evaluating at zero increments recovers the original evaluation. -/
theorem shiftChart_constant (φ : E →+* B) (a : Option ι → B) (f : MvPolynomial (Option ι) E) :
    constantCoeff (shiftChart φ a f) = eval₂Hom φ a f := by
  have h : (constantCoeff : MvPolynomial ι B →+* B).comp (shiftChart φ a) = eval₂Hom φ a := by
    apply ringHom_ext
    · intro c
      simp [shiftChart]
    · rintro (_ | i) <;> simp [shiftChart, shiftedValue]
  exact DFunLike.congr_fun h f

private theorem shiftChart_pderiv (φ : E →+* B) (a : Option ι → B) (i : ι)
    (f : MvPolynomial (Option ι) E) :
    pderiv i (shiftChart φ a f) = shiftChart φ a (pderiv (some i) f) := by
  have hx (j : Option ι) :
      pderiv i (shiftChart φ a (X j)) = shiftChart φ a (pderiv (some i) (X j)) := by
    rcases j with _ | j
    · simp [shiftChart, shiftedValue]
    · by_cases h : j = i
      · subst j
        simp [shiftChart, shiftedValue]
      · simp [shiftChart, shiftedValue, h]
  induction f using MvPolynomial.induction_on with
  | C c => simp [shiftChart]
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f j hf => simp only [map_mul, pderiv_mul, hf, hx, map_add]

/-- The coefficient of an individual parameter increment is the evaluated partial derivative. -/
theorem shiftChart_linear_coeff (φ : E →+* B) (a : Option ι → B)
    (f : MvPolynomial (Option ι) E) (i : ι) :
    (shiftChart φ a f).coeff (Finsupp.single i 1) = eval₂Hom φ a (pderiv (some i) f) := by
  rw [← shiftChart_constant, ← shiftChart_pderiv, constantCoeff_eq, coeff_pderiv]
  simp

variable [Fintype ι] [DecidableEq ι] [Field F]

/-- The matrix of the parameter derivatives, evaluated at a branch point. -/
noncomputable def chartJacobian (φ : E →+* F) (a : Option ι → F)
    (g : ι → MvPolynomial (Option ι) E) : Matrix ι ι F :=
  fun i j => eval₂Hom φ a (pderiv (some j) (g i))

/-- The top-power product of the chart equations in the parameter jet is their
Jacobian determinant to that power times the socle monomial. The coefficient
map ψ may itself be a Taylor homomorphism into a ring with nilpotents. -/
theorem shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0) :
    ∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^ (p ^ u - 1) =
      algebraMap B _ (ψ ((chartJacobian φ a g).det ^ (p ^ u - 1))) *
        socle (ι := ι) (B := B) (p ^ u - 1) := by
  let d := p ^ u - 1
  let G (i : ι) := shiftChart (ψ.comp φ) (ψ ∘ a) (g i)
  have hG (i : ι) : constantCoeff (G i) = 0 := by
    dsimp only [G]
    rw [shiftChart_constant]
    exact (map_eval₂Hom φ a ψ (g i)).symm.trans ((congrArg ψ (hg i)).trans ψ.map_zero)
  have hcoeff (i j : ι) : (G i).coeff (Finsupp.single j 1) = ψ (chartJacobian φ a g i j) := by
    dsimp only [G]
    rw [shiftChart_linear_coeff]
    exact (map_eval₂Hom φ a ψ (pderiv (some j) (g i))).symm
  let Q := Carrier ι B d
  let ρ : F →+* Q := (algebraMap B Q).comp ψ
  let : Algebra F Q := ρ.toAlgebra
  have : ExpChar Q p := expChar_of_injective_ringHom (algebraMap_injective d) p
  have hx (i : ι) : (coord d i : Q) ^ p ^ u = 0 := by
    simpa only [d, Nat.sub_add_cancel (expChar_pow_pos B p u)] using coord_pow (B := B) d i
  change ∏ i, mk d (G i) ^ d = _
  rw [prod_pow_eq_linear d G hG]
  simp only [mk_linearPart, hcoeff]
  exact socle_determinant p u (chartJacobian φ a g) (fun i => (coord d i : Q)) hx

/-- A further test polynomial contributes its constant term to the Jacobian coefficient. -/
theorem top_shiftChart_product (p u : ℕ) [ExpChar B p] (φ : E →+* F) (ψ : F →+* B)
    (a : Option ι → F) (g : ι → MvPolynomial (Option ι) E) (hg : ∀ i, eval₂Hom φ a (g i) = 0)
    (f : MvPolynomial ι B) :
    top (p ^ u - 1) ((∏ i, mk (p ^ u - 1) (shiftChart (ψ.comp φ) (ψ ∘ a) (g i)) ^
      (p ^ u - 1)) * mk (p ^ u - 1) f) =
      ψ ((chartJacobian φ a g).det ^ (p ^ u - 1)) * constantCoeff f := by
  rw [shiftChart_product p u φ ψ a g hg, mul_assoc, mul_comm (socle _), mul_socle,
    ← Algebra.smul_def, map_smul, ← Algebra.smul_def, map_smul]
  simp [socle, top_monomial]

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DecisionComponents

/-! # Finite component decomposition in affine recipe coordinates

Minimal primes describe the irreducible components of the zero set over
an algebraically closed field. Their finite number need not be charged in
the largest individual recipe size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision
open MvPolynomial

variable {K : Type*} [Field K] {I : Type}

/-- Every zero locus is already closed under the affine image closure. -/
theorem imageClosure_zeroLocus (J : Ideal (MvPolynomial I K)) :
    imageClosure (zeroLocus K J) = zeroLocus K J :=
  Set.Subset.antisymm (zeroLocus_anti_mono (le_vanishingIdeal_zeroLocus J)) (subset_imageClosure _)

/-- The zero set of a minimal prime is a maximal irreducible closed piece. -/
theorem component_of_minimalPrime [IsAlgClosed K] [Finite I] {J P : Ideal (MvPolynomial I K)}
    (h : P ∈ J.minimalPrimes) : IsComponent (zeroLocus K P) (zeroLocus K J) := by
  have : P.IsPrime := h.isPrime
  refine ⟨zeroLocus_anti_mono h.le, imageClosure_zeroLocus _, ?_, ?_⟩
  · rw [irreducible_iff_prime, IsPrime.vanishingIdeal_zeroLocus]
    exact h.isPrime
  · intro D hDJ _ hirr hPD
    have prime := (irreducible_iff_prime D).mp hirr
    have below := vanishingIdeal_anti_mono (k := K) hPD
    rw [IsPrime.vanishingIdeal_zeroLocus] at below
    apply le_zeroLocus_iff_le_vanishingIdeal.mpr
    exact h.2 ⟨prime, le_zeroLocus_iff_le_vanishingIdeal.mp hDJ⟩ below

/-- At every point of the zero set, choose a minimal prime beneath the prime
ideal of the point. The resulting pieces form a finite cover. -/
theorem zeroLocus_eq_union_components [IsAlgClosed K] [Finite I] (J : Ideal (MvPolynomial I K)) :
    ∃ c : Finset (Set (I → K)), zeroLocus K J = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V (zeroLocus K J) := by
  classical
  let P := (J.finite_minimalPrimes_of_isNoetherianRing _).toFinset
  let c := P.image (zeroLocus K)
  have hcomp {V} (h : V ∈ c) : IsComponent V (zeroLocus K J) := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    exact component_of_minimalPrime (by simpa [P] using hp)
  refine ⟨c, Set.Subset.antisymm ?_ ?_, fun V h => hcomp h⟩
  · intro x hx
    let m := vanishingIdeal K ({x} : Set (I → K))
    have : m.IsPrime := inferInstanceAs (vanishingIdeal K ({x} : Set (I → K))).IsPrime
    have hJm : J ≤ m := fun p hp y hy => (Set.mem_singleton_iff.mp hy).symm ▸ hx p hp
    obtain ⟨p, hp, hm⟩ := Ideal.exists_minimalPrimes_le hJm
    exact ⟨zeroLocus K p, Finset.mem_image_of_mem _ (by simpa [P] using hp),
      fun r hr => hm hr _ (Set.mem_singleton x)⟩
  · rintro x ⟨V, hV, hx⟩
    exact (hcomp hV).1 hx

/-- Every affine closed set is a finite union of its irreducible components. -/
theorem closed_eq_union_components [IsAlgClosed K] [Finite I] {S : Set (I → K)}
    (h : imageClosure S = S) : ∃ c : Finset (Set (I → K)), S = ⋃₀ (c : Set (Set (I → K))) ∧
      ∀ V ∈ c, IsComponent V S := by
  rw [← h, imageClosure_eq_zeroLocus]
  exact zeroLocus_eq_union_components _

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchPoleEliminant

/-! # Bounded equations for the values on a generic finite fiber

Treat the parameter as an element of the algebraic closure of its rational function
field and the proposed target value as a second indeterminate. The effective weak
Nullstellensatz gives a single bounded Macaulay matrix. Its maximal minor supplies a
bivariate equation before specializing the parameter, including a bound for every
coefficient's degree in the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.CertificateReduction

/-- Upper bound for the number of Macaulay columns at the effective certificate cutoff. -/
def eliminantWidth (h d : ℕ) : ℕ := ((2 * d) ^ (4 * (h + 2)) + d + 1) ^ h

private theorem row_notMem_iff_rank {L I J : Type*} [Field L] [Fintype I] [Fintype J]
    (M : Matrix I J L) (v : J → L) :
    v ∉ Submodule.span L (Set.range M.row) ↔
      M.rank < Matrix.rank (Option.elim' v M : Matrix (Option I) J L) := by
  let N : Matrix (Option I) J L := Option.elim' v M
  have he : Set.range N.row = insert v (Set.range M.row) := by
    ext a
    constructor
    · rintro ⟨(_ | i), rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨i, rfl⟩
    · rintro (rfl | ⟨i, rfl⟩)
      · exact ⟨none, rfl⟩
      · exact ⟨some i, rfl⟩
  change _ ↔ M.rank < N.rank
  rw [M.rank_eq_finrank_span_row, N.rank_eq_finrank_span_row, he]
  constructor
  · intro hv
    apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert ..)) fun eq ↦ hv ?_
    rw [eq]
    exact Submodule.subset_span (Set.mem_insert ..)
  · intro hr hv
    rw [Submodule.span_insert_eq_span hv] at hr
    exact hr.false

/-- Existence of a generic root at `w` is exactly a rank jump of the matrix augmented by
the coefficient vector of one. -/
private theorem fiber_iff_rank_jump {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (w : L) :
    let H := (2 * d) ^ (4 * (h + 2))
    let M := macaulayMatrix G H (H + d)
    let v := coefficientRow (H + d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
    let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
        (Polynomial (Polynomial K)) := Option.elim' v M
    (∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) ↔
      (M.map (Polynomial.eval₂RingHom φ w)).rank < (N.map (Polynomial.eval₂RingHom φ w)).rank := by
  dsimp only
  let H := (2 * d) ^ (4 * (h + 2))
  let ρ := Polynomial.eval₂RingHom φ w
  let F := fun i ↦ map ρ (G i)
  let M := macaulayMatrix F H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) L)
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d)) L := Option.elim' v M
  have hm := macaulayMatrix_map ρ G H (H+d)
  have hn : Matrix.map (Option.elim' (coefficientRow (H+d)
      (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))) (macaulayMatrix G H (H+d))
      : Matrix _ _ _) ρ = N := by
    ext (i | i) j
    · change ρ ((1 : MvPolynomial (Fin h) _).coeff j.val) =
        (1 : MvPolynomial (Fin h) L).coeff j.val
      simp [MvPolynomial.coeff_one, apply_ite]
    · exact congrFun (congrFun hm.symm i) j
  rw [hn, ← hm]
  change _ ↔ M.rank < N.rank
  rw [← row_notMem_iff_rank M v]
  have hdeg (i : I) : (F i).totalDegree ≤ d := (Finset.sup_mono (support_map_subset ρ _)).trans (hx i)
  constructor
  · rintro ⟨x, hx⟩ hmem
    have hv (i : I) : aeval x (F i) = 0 := by
      simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i
    have h := aeval_eq_zero_of_row_mem F hdeg 1 (by simp) hmem x hv
    simp at h
  · intro hmem
    obtain ⟨x, hx⟩ := commonZero_of_one_notMem (E := L) F H d hdeg hmem
      (effective_weakCertificateBound L _ hd)
    exact ⟨x, fun i ↦ by simpa only [aeval_eq_eval, F, ← eval₂_eq_eval_map] using hx i⟩

/-- A finite target-value image on the generic fiber has an eliminant over the original
coefficient field with singly exponential degree in both the target and the parameter.
The input equations may include the inverse of a denominator as an auxiliary variable. -/
theorem generic_fiber_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (G : I → MvPolynomial (Fin h) (Polynomial (Polynomial K))) (hd : 3 ≤ d)
    (hx : ∀ i, (G i).totalDegree ≤ d) (hw : ∀ i μ, ((G i).coeff μ).natDegree ≤ 1)
    (ht : ∀ i μ j, (((G i).coeff μ).coeff j).natDegree ≤ e)
    (hfinite : {w : L | ∃ x : Fin h → L, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth h d ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth h d * e) ∧
      ∀ (w : L) (x : Fin h → L), (∀ i, eval₂ (Polynomial.eval₂RingHom φ w) x (G i) = 0) →
        Q.eval₂ φ w = 0 := by
  let H := (2 * d) ^ (4 * (h + 2))
  let M := macaulayMatrix G H (H+d)
  let v := coefficientRow (H+d) (1 : MvPolynomial (Fin h) (Polynomial (Polynomial K)))
  let N : Matrix (Option (I × BoundedMonomial h H)) (BoundedMonomial h (H+d))
      (Polynomial (Polynomial K)) := Option.elim' v M
  have hf : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite :=
    hfinite.subset (fun _ h ↦ (fiber_iff_rank_jump φ G hd hx _).mpr h)
  have hm (i j) : (M i j).natDegree ≤ 1 := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [hw]
  have he (i j k) : ((M i j).coeff k).natDegree ≤ e := by
    rw [show M = macaulayMatrix G H (H+d) from rfl, macaulayMatrix_apply]
    split_ifs <;> simp [ht]
  obtain ⟨Q, hn, hQ, hQe, hz⟩ := rank_jump_eliminant φ M N hm he hf
  have hcols : Fintype.card (BoundedMonomial h (H+d)) ≤ eliminantWidth h d :=
    card_boundedMonomial_le h (H+d)
  exact ⟨Q, hn, hQ.trans hcols, fun j ↦ (hQe j).trans (Nat.mul_le_mul_right _ hcols),
    fun w x h ↦ hz w ((fiber_iff_rank_jump φ G hd hx w).mp ⟨x, h⟩)⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionTables

/-!
# The integral side tables of the fused cut

Only the occupation-state numbering is supplied as an argument. A mode-state
pair, a sequence of modes, and the padded bridge word are all numbered by
mixed-radix arithmetic. Out-of-range mode or bridge codes give zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- Numbering of the states at each integral energy cutoff. -/
abbrev StateNumbering := ∀ E : ℕ, Fin (stateCountAt E) ≃ EnergyState E

private def extendByZero {r t : ℕ} (f : Fin r → ℤ) (k : Fin t) : ℤ :=
  if h : k.val < r then f ⟨k.val,h⟩ else 0

private theorem sum_extendByZero {r t : ℕ} (h : r ≤ t) (f g : Fin r → ℤ) :
    ∑ k : Fin t, extendByZero f k * extendByZero g k = ∑ k, f k * g k := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_trunc (hf := fun k => by simp [extendByZero, Fin.natAdd])]
  simp [extendByZero]

/-- Section 4.1 coefficient with the `2H` mode padding and explicit
numbering of the state coordinates on the two adjacent cuts. -/
noncomputable def numberedFactor {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (reverse left : Bool) (u : Fin ((2*H)*stateCountAt (E+H)))
    (x : Fin q) (i : Fin (stateCountAt E)) : ℤ :=
  let jk := finProdFinEquiv.symm u
  extendByZero (fun j => w.factors E reverse left (j, num _ jk.2) x (num E i)) jk.1

private theorem numbered_contraction {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (E : ℕ) (r : Bool) (x y : Fin q) (i h : Fin (stateCountAt E)) :
    (∑ u, numberedFactor w num E r true u x i * numberedFactor w num E r false u y h) =
    ∑ jk, w.factors E r true jk x (num E i) * w.factors E r false jk y (num E h) := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  simp only [numberedFactor, Equiv.symm_apply_apply]
  simp_rw [sum_extendByZero w.weight_le]
  exact (num (E+H)).sum_comp (fun K => ∑ j,
    w.factors E r true (j,K) x (num E i) * w.factors E r false (j,K) y (num E h))

private noncomputable def stepAt {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (E : ℕ) :
    IntegralCrossing q (stateCountAt E) ((2*H)*stateCountAt (E+H)) ((2*H)*stateCountAt (E+H)) := by
  refine ⟨numberedFactor w num _ false true, numberedFactor w num _ false false,
    numberedFactor w num _ true true, numberedFactor w num _ true false, ?_⟩
  intro x y i h
  rw [numbered_contraction, numbered_contraction, w.coefficient_identity]
  simp

private def transportStep {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t)) :
    IntegralCrossing q s (M*t') (M*t') := h ▸ T

private theorem sideFactor_transport {q s M t t' : ℕ} (h : t=t') (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t') :
    sideFactor (transportStep h T) left b x j i k = sideFactor T left b x j i (Fin.cast h.symm k) := by
  cases h
  rfl

/-- One numbered step uses the same wire-label slice at every incoming
energy. Its four arrays retain the actual coefficients from Appendix A. -/
noncomputable def numberedStep {H q : ℕ} (w : WireStates H q) (num : StateNumbering) (d : ℕ) :
    IntegralCrossing q (stateCountAt (d*H)) ((2*H)*stateCountAt ((d+1)*H))
      ((2*H)*stateCountAt ((d+1)*H)) :=
  transportStep (congrArg stateCountAt (Nat.succ_mul d H).symm) (stepAt w num (d*H))

/-- Numbered next state interpreted at the cutoff used by the operator. -/
def nextState (num : StateNumbering) (d H : ℕ) (k : Fin (stateCountAt ((d+1)*H))) :
    EnergyState (d*H+H) := num _ (Fin.cast (congrArg stateCountAt (Nat.succ_mul d H)) k)

/-- Each factor in the opened state-path expansion is exactly one of the
four signed coefficient tables, with zero at unused mode codes. -/
theorem sideFactor_numbered {H q : ℕ} (w : WireStates H q) (num : StateNumbering)
    (d : ℕ) (left b : Bool) (x : Fin q) (j : Fin (2*H))
    (i : Fin (stateCountAt (d*H))) (k : Fin (stateCountAt ((d+1)*H))) :
    sideFactor (numberedStep w num d) left b x j i k =
      if h : j.val < w.weight then w.factors (d*H) (!b) (if b then left else !left)
        (⟨j.val,h⟩, nextState num d H k) x (num _ i) else 0 := by
  rw [numberedStep, sideFactor_transport]
  cases left <;> cases b <;>
    change numberedFactor w num _ _ _ (finProdFinEquiv (j,_)) x i = _ <;>
    simp [numberedFactor, extendByZero, nextState]

private def cutNumbering (d M s : ℕ) :
    (Fin d → Fin M) × Fin s ≃ Fin (M^d*s) :=
  (finFunctionFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- The ceiling in the manuscript accommodates every mixed-radix bridge code. -/
theorem cut_capacity (m d : ℕ) (hm : 0 < m) :
    (2*leastEnergy m)^d * stateCountAt (d*leastEnergy m) ≤ (2^m)^(bridgePorts m d) := by
  let H := leastEnergy m
  have hH : (0:ℝ) < H := by exact_mod_cast (leastEnergy_spec m).1
  have hq : (0:ℝ) < stateCountAt (d*H) := by exact_mod_cast cutoffCount_pos _
  have h := Nat.le_ceil ((d * Real.logb 2 (2*(H:ℝ)) + Real.logb 2 (stateCountAt (d*H))) / m)
  have hlog : Real.logb 2 (((2*H)^d * stateCountAt (d*H) : ℕ):ℝ) ≤ (m * bridgePorts m d : ℕ) := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_mul, Nat.cast_ofNat,
      Real.logb_mul (by positivity) hq.ne', Real.logb_pow, Nat.cast_mul, mul_comm (m:ℝ)]
    exact (div_le_iff₀ (by exact_mod_cast hm)).mp h
  have hp : (0:ℝ) < (((2*H)^d * stateCountAt (d*H):ℕ):ℝ) := by push_cast; positivity
  have hc := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) hp).mp hlog
  rw [Real.rpow_natCast] at hc
  rw [← pow_mul]
  exact_mod_cast hc

/-- The side tensor as a function of `d` terminal ports and `p₀` bridge ports.
The bridge word decodes to the old modes and final state, with unused words
sent to zero. -/
noncomputable def sideTable {m : ℕ} (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering)
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin (2^m))
    (u : Fin (bridgePorts m d) → Fin (2^m)) : ℤ :=
  extendByZero (fun i =>
    let jk := (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).symm i
    fusedSide (numberedStep w num) left d b x jk.1 jk.2) (finFunctionFinEquiv u)

/-- Section 4.2's antipodal tensor with the full cut padded to base-`2^m`
ports. Every one of the `2^d` summands uses the same port count. -/
theorem sideTable_identity {m : ℕ} (hm : 0 < m)
    (w : WireStates (leastEnergy m) (2^m)) (num : StateNumbering) (d : ℕ)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, sideTable w num true d b (sideInputs b x y) u *
      sideTable w num false d b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w num)]
  apply Finset.sum_congr rfl
  intro b _
  simp only [sideTable]
  rw [finFunctionFinEquiv.sum_comp (fun i => _ * _), sum_extendByZero (cut_capacity m d hm)]
  rw [← (cutNumbering d (2*leastEnergy m) (stateCountAt (d*leastEnergy m))).sum_comp,
    Fintype.sum_prod_type]
  simp only [Equiv.symm_apply_apply]

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSplitSpecialization

/-!
# The one-hot specialization of the signed universal polynomial

Section 4.3 fixes the program, data, and padding bits. Each of the remaining
bits belongs to a row and represents one possible value of that row's index.
Specializing the zero-bit variables to one and the one-bit variables to their
index variables recovers the full set-multilinear form of the signed table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP
open scoped Classical

variable {n : ℕ} {P I J : Type*}

/-- Physical input with the prescribed fixed bits and exactly the chosen bit in each row. -/
noncomputable def oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (a : I → J) (v : Fin n) : Bool :=
  (layout v).elim pins (fun ij => decide (a ij.1 = ij.2))

/-- One literal projection of the paired bit variables. All fixed bits use the indicator
of their prescribed value. The free alternatives use `1` and `X (i,j)`. -/
def oneHotProjection {R : Type*} [Zero R] [One R]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Projection R (Fin n × Bool) (I × J) := fun (v, b) =>
  (layout v).elim (fun u => .inr (if b = pins u then 1 else 0))
    (fun ij => if b then .inl ij else .inr 1)

private theorem oneHotWord_injective (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) :
    Function.Injective (oneHotWord layout pins) := by
  intro a b hab
  funext i
  simpa [oneHotWord] using congrFun hab (layout.symm (.inr (i, b i)))

private theorem exists_oneHotWord (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool)
    (x : Fin n → Bool) (fixed : ∀ u, x (layout.symm (.inl u)) = pins u)
    (rows : ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) :
    ∃ a : I → J, oneHotWord layout pins a = x := by
  choose a htrue huniq using rows
  refine ⟨a, funext fun v => ?_⟩
  obtain ⟨w, rfl⟩ := layout.symm.surjective v
  rcases w with u | ⟨i,j⟩
  · simpa [oneHotWord] using (fixed u).symm
  · apply Bool.eq_iff_iff.mpr
    simp only [oneHotWord, Equiv.apply_symm_apply, Sum.elim_inr, decide_eq_true_eq]
    exact ⟨fun h => h ▸ htrue i, fun h => (huniq i j h).symm⟩

/-- The formal set-multilinear polynomial of a tensor with one index per row. -/
noncomputable def sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : MvPolynomial (I × J) R :=
  ∑ a : I → J, C (A a) * ∏ i, X (i, a i)

private theorem sidePolynomial_monomials {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : sidePolynomial A =
      ∑ a, monomial (partyExponent Finset.univ a) (A a) := by
  simp only [sidePolynomial, partyExponent, monomial_sum_index, X]

/-- Every monomial in the support has one factor per group. -/
theorem sidePolynomial_isHomogeneous {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) : (sidePolynomial A).IsHomogeneous (Fintype.card I) := by
  rw [sidePolynomial_monomials]
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_monomial _ (by simp)

/-- Reading the coefficient of the monomial selected by all parties recovers the tensor entry. -/
theorem coeff_sidePolynomial {R : Type*} [CommSemiring R] [Fintype I] [Fintype J]
    (A : (I → J) → R) (a : I → J) :
    (sidePolynomial A).coeff (partyExponent Finset.univ a) = A a := by
  classical
  have evalExponent (b : I → J) (i : I) (j : J) :
      partyExponent Finset.univ b (i,j) = if b i = j then 1 else 0 := by
    rw [partyExponent, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Finsupp.single_apply]
    · intro i' _ hi
      simp [hi]
    · simp
  have inj : Function.Injective (partyExponent (Finset.univ : Finset I) (J := J)) := by
    intro b c h
    funext i
    simpa [evalExponent] using DFunLike.congr_fun h (i, c i)
  simp [sidePolynomial_monomials, coeff_monomial, inj.eq_iff]

/-- The signed path program's one-hot tests and signed output imply the exact
specialization of equation (2.1) claimed in §4.3, over every coefficient ring. -/
theorem oneHotProjection_Pstar (R : Type*) [CommRing R] [Fintype P] [Fintype I] [Fintype J]
    (layout : Fin n ≃ P ⊕ (I × J)) (pins : P → Bool) (A : (I → J) → ℤ)
    (correct : ∀ a, signedCount (oneHotWord layout pins a) = A a)
    (reject : ∀ x : Fin n → Bool, (∀ u, x (layout.symm (.inl u)) = pins u) →
      (¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true) → signedCount x = 0) :
    (oneHotProjection (R := R) layout pins).hom (map (Int.castRingHom R) (Pstar n)) =
      sidePolynomial (fun a => (A a : R)) := by
  classical
  let factor (x : Fin n → Bool) (v : Fin n) : MvPolynomial (I × J) R :=
    (oneHotProjection (R := R) layout pins (v, x v)).elim X C
  have product (a : I → J) :
      (∏ v, factor (oneHotWord layout pins a) v) = ∏ i, X (i, a i) := by
    rw [← layout.symm.prod_comp, Fintype.prod_sum_type, Fintype.prod_prod_type]
    simp [factor, oneHotProjection, oneHotWord, apply_ite]
  rw [map_Pstar]
  simp only [Projection.hom, pairedPolynomial, map_sum, map_mul, eval₂Hom_C, map_prod,
    eval₂Hom_X']
  change (∑ x, C (signedCount x : R) * ∏ v, factor x v) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (oneHotWord layout pins))),
    Finset.sum_image (oneHotWord_injective layout pins).injOn, sidePolynomial]
  · exact Finset.sum_congr rfl fun a _ => by rw [correct, product]
  · intro x _ hx
    by_cases fixed : ∀ u, x (layout.symm (.inl u)) = pins u
    · have bad : ¬ ∀ i, ∃! j, x (layout.symm (.inr (i,j))) = true := by
        intro good
        obtain ⟨a, ha⟩ := exists_oneHotWord layout pins x fixed good
        exact hx (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
      simp [reject x fixed bad]
    · obtain ⟨u, hu⟩ := not_forall.mp fixed
      rw [Finset.prod_eq_zero (Finset.mem_univ (layout.symm (.inl u))) (by
        simp [factor, oneHotProjection, hu]), mul_zero]

end Crossing

end BorderVNP
end Computability
end OAI

end
