module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Data.Finsupp.Weight
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Algebraic.Basic
public import OAI.Computability.VPVNP.GrammarLabels
public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.LinearAlgebra.Lagrange
public import OAI.Computability.BorderVNP.PlaneProof.S0008

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationConstants

/-!
# Descending the fixed identities to a number field

A tuple in an arbitrary characteristic-zero field may have transcendental
entries. Its polynomial identities and finitely many required nonvanishings
can first be realized in a number field. This permits the good reduction used
in Lemma 9.1 without an algebraicity assumption on the original constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open MvPolynomial

universe u v

/-- Over any base field, a tuple with a finite list of required inequations
specializes into a finite extension, preserving all its integral equations. -/
theorem exists_finiteExtension_realization {ι : Type u} [Fintype ι]
    (F : Type v) [Field F] (K : Type*) [Field K] [Algebra F K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type (max u v)) (_ : Field L) (_ : Algebra F L) (_ : Module.Finite F L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  classical
  let T := ι ⊕ ↥tests
  let A := MvPolynomial T F
  let vars : ι → A := X ∘ Sum.inl
  let lift := eval₂Hom (Int.castRingHom A) vars
  let f : A →+* K := eval₂Hom (algebraMap F K) (Sum.elim x (fun q => (eval₂Hom (Int.castRingHom K) x q.val)⁻¹))
  have hf (q : MvPolynomial ι ℤ) : f (lift q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
    · exact Subsingleton.elim _ _
    · funext i
      exact eval₂Hom_X' _ _ _
  obtain ⟨P, hP, hle⟩ := Ideal.exists_le_maximal (RingHom.ker f) (RingHom.ker_ne_top _)
  let L := A ⧸ P
  let : Field L := Ideal.Quotient.field P
  have : Algebra.IsIntegral F L := by
    rw [← algebraMap_isIntegral_iff]
    exact comp_C_integral_of_surjective_of_isJacobsonRing (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective
  have : Module.Finite F L := Algebra.finite_iff_isIntegral_and_finiteType.mpr ⟨inferInstance, inferInstance⟩
  let g : A →+* L := Ideal.Quotient.mk P
  let y := g ∘ vars
  have hg (q : MvPolynomial ι ℤ) : g (lift q) = eval₂Hom (Int.castRingHom L) y q := by
    rw [show lift q = eval₂Hom _ vars q from rfl, map_eval₂Hom]
    congr 2
  have desc (a : A) (ha : f a = 0) : g a = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (hle ha)
  refine ⟨L, inferInstance, inferInstance, inferInstance, y, fun q hq => (hg q).symm.trans (desc _ ((hf q).trans hq)), ?_⟩
  intro q hq
  let v : A := X (Sum.inr (⟨q, hq⟩ : ↥tests))
  have h : f (lift q * v - 1) = 0 := by
    rw [map_sub, map_mul, map_one, hf]
    change _ * (eval₂Hom (algebraMap F K) _ (X (Sum.inr (⟨q, hq⟩ : ↥tests)))) - 1 = 0
    rw [eval₂Hom_X']
    exact sub_eq_zero.mpr (mul_inv_cancel₀ (htests q hq))
  have h' := desc _ h
  rw [map_sub, map_mul, map_one, hg, sub_eq_zero] at h'
  exact left_ne_zero_of_mul (h' ▸ one_ne_zero)

/-- Specialization to a number field keeps every integral identity and the
prescribed nonvanishings of an arbitrary characteristic-zero tuple. -/
theorem exists_numberField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : NumberField L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  obtain ⟨L, fL, _, _, y, hy, ht⟩ := exists_finiteExtension_realization ℚ K x tests htests
  exact ⟨L, fL, NumberField.of_module_finite ℚ L, y, hy, ht⟩

/-- In fixed positive characteristic, the tuple of tensor constants can be
realized over one finite field of that characteristic. -/
theorem exists_finiteField_realization {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] (p : ℕ) [CharP K p] (hp : p.Prime) (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (L : Type u) (_ : Field L) (_ : CharP L p) (_ : Finite L) (y : ι → L),
      (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
        eval₂Hom (Int.castRingHom L) y q = 0) ∧
      ∀ q ∈ tests, eval₂Hom (Int.castRingHom L) y q ≠ 0 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  obtain ⟨L, fL, aL, _, y, hy, ht⟩ := exists_finiteExtension_realization (ZMod p) K x tests htests
  have hc : CharP L p := charP_of_injective_algebraMap (algebraMap (ZMod p) L).injective p
  exact ⟨L, fL, hc, Module.finite_of_finite (ZMod p), y, hy, ht⟩

/-- For constants from any characteristic-zero field, both the exclusion
integer and the extension degree bound can be chosen before the prime. -/
theorem exists_fixed_constants_reduction {ι : Type u} [Fintype ι]
    (K : Type*) [Field K] [CharZero K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ (d : ℤ) (k : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ k ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  obtain ⟨L, _, _, y, hy, hytests⟩ := exists_numberField_realization K x tests htests
  obtain ⟨d, hd, hred⟩ := exists_good_reduction L y tests hytests
  refine ⟨d, Module.finrank ℚ L, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, x', hsize, heq, ht⟩ := hred p hp hpd
  exact ⟨E, fE, cE, finE, x', hsize, fun q hq => heq q (hy q hq), ht⟩

end Specialization

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelExtension

/-!
# Extending the scalar field of an image closure

Section 2.1 uses equations with coefficients in the chosen ambient field. At points
whose coordinates belong to the base field, each linear functional on the extension
transforms an extension-field equation into a base-field polynomial equation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {ι K E : Type*} [Field K] [Field E] [Algebra K E]

/-- Taking a linear functional of a polynomial value at ground-field coordinates
is the same as applying the functional to each coefficient before evaluation. -/
private theorem eval_coefficientFunctional (f : E →ₗ[K] K) (p : MvPolynomial ι E)
    (y : ι → K) :
    eval y (∑ d ∈ p.support, monomial d (f (p.coeff d))) =
      f (eval (algebraMap K E ∘ y) p) := by
  classical
  rw [eval_eq (algebraMap K E ∘ y) p]
  simp only [map_sum, eval_monomial, Finsupp.prod, Function.comp_apply]
  apply Finset.sum_congr rfl
  intro d _
  let a := ∏ i ∈ d.support, y i ^ d i
  have ha : algebraMap K E a = ∏ i ∈ d.support, (algebraMap K E (y i)) ^ d i := by
    simp [a]
  rw [← ha, mul_comm (p.coeff d), ← Algebra.smul_def, f.map_smul, smul_eq_mul, mul_comm]

/-- A ground-field point in the polynomial-vanishing closure of a set stays
in the closure after scalar extension. -/
theorem map_mem_imageClosure {S : Set (ι → K)} {T : Set (ι → E)} {x : ι → K}
    (hST : ∀ y ∈ S, algebraMap K E ∘ y ∈ T) (hx : x ∈ imageClosure S) :
    algebraMap K E ∘ x ∈ imageClosure T := by
  intro p hp
  apply (Module.forall_dual_apply_eq_zero_iff K _).mp
  intro f
  rw [← eval_coefficientFunctional]
  apply hx
  intro y hy
  rw [eval_coefficientFunctional, hp _ (hST y hy), map_zero]

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchJacobianDegree

/-! # Clearing the Jacobian determinant on a rational chart

On the finite-parameter locus of Proposition 9.2 write every slice as `numᵢ / den`.
Clearing the derivative matrix gives a polynomial exceptional equation of degree
at most `2 h d` when the numerators and denominator have degree at most `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K L ι σ : Type*} [Field K] [Field L] [Algebra K L]

/-- Partial differentiation does not increase total degree in any characteristic. -/
theorem pderiv_degree (i : σ) (p : MvPolynomial σ K) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le ..).trans ((Finsupp.degree_mono ?_).trans (le_totalDegree ha))
  exact tsub_le_self

variable [Fintype ι] [DecidableEq ι]

/-- Polynomial numerator of the deformed derivative matrix before taking its determinant. -/
noncomputable def jacobianNumerator (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι (MvPolynomial ι K) :=
  Matrix.scalar ι (C t * den^2) + Matrix.of fun i j => den * pderiv j (num i) - num i * pderiv j den

/-- The quotient-rule derivative matrix evaluated at the chart coordinates. -/
noncomputable def rationalJacobianAt (z : ι → L) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) : Matrix ι ι L :=
  Matrix.of fun i j => (aeval z den * aeval z (pderiv j (num i)) -
      aeval z (num i) * aeval z (pderiv j den)) / (aeval z den)^2

omit [Fintype ι] in
private theorem coordinate_derivative (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (p : MvPolynomial ι K) :
    D (aeval z p) = aeval z (pderiv j p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    by_cases hi : i = j
    · subst i
      simp [D.leibniz, hp, hD, smul_eq_mul, mul_comm, add_comm]
    · simp [pderiv_X_of_ne hi, D.leibniz, hp, hD, hi, smul_eq_mul, mul_comm]

omit [Fintype ι] in
/-- The displayed quotient-rule matrix gives the actual coordinate derivations, for
every extension carrying these derivations, including in positive characteristic. -/
theorem derivation_rationalJacobianAt (z : ι → L) (D : Derivation K L L) (j : ι)
    (hD : ∀ i, D (z i) = if i = j then 1 else 0) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (i : ι) :
    D (aeval z (num i) / aeval z den) = rationalJacobianAt z den num i j := by
  rw [D.leibniz_div]
  simp only [smul_eq_mul, coordinate_derivative z D j hD, rationalJacobianAt,
    Matrix.of_apply, div_eq_mul_inv, inv_pow]
  ring

/-- Polynomial total degree of the cleared exceptional determinant in the chart variables. -/
theorem jacobianNumerator_det_degree (t : K) (den : MvPolynomial ι K) (num : ι → MvPolynomial ι K)
    {d : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d) :
    (jacobianNumerator t den num).det.totalDegree ≤ Fintype.card ι * (2*d) := by
  have hdd (j) : (pderiv j den).totalDegree ≤ d := (pderiv_degree j _).trans hd
  have hnd (i j) : (pderiv j (num i)).totalDegree ≤ d := (pderiv_degree j _).trans (hn i)
  have hentry (i j : ι) : (jacobianNumerator t den num i j).totalDegree ≤ 2*d := by
    apply (totalDegree_add ..).trans
    apply max_le
    · by_cases h : i = j
      · subst j
        simp only [Matrix.scalar_apply, Matrix.diagonal_apply_eq]
        apply (totalDegree_mul ..).trans
        rw [totalDegree_C, zero_add]
        exact (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
      · simp [Matrix.scalar, h]
    · apply (totalDegree_sub ..).trans
      rw [two_mul]
      exact max_le ((totalDegree_mul ..).trans (Nat.add_le_add hd (hnd i j)))
        ((totalDegree_mul ..).trans (Nat.add_le_add (hn i) (hdd j)))
  rw [Matrix.det_apply]
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_smul_le ..).trans
  refine (totalDegree_finsetProd ..).trans ?_
  exact (Finset.sum_le_sum (fun i _ => hentry (π i) i)).trans_eq (by simp)

/-- Evaluation of the cleared determinant agrees with the deformed rational Jacobian
up to the stated nonzero denominator power on the finite-parameter locus. -/
theorem aeval_jacobianNumerator_det (z : ι → L) (t : K) (den : MvPolynomial ι K)
    (num : ι → MvPolynomial ι K) (hd : aeval z den ≠ 0) :
    aeval z (jacobianNumerator t den num).det =
      (aeval z den ^ 2) ^ Fintype.card ι *
        (Matrix.scalar ι (algebraMap K L t) + rationalJacobianAt z den num).det := by
  rw [(aeval z).map_det, ← Matrix.det_smul]
  congr 1
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, mul_add, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]
  · simp [jacobianNumerator, rationalJacobianAt, Matrix.scalar, hij, mul_comm]
    rw [mul_comm ((aeval z den)^2), div_mul_cancel₀ _ (pow_ne_zero _ hd)]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchFiberSlices

/-! # Dimension descent by weighted slices

For a positive-dimensional component, the weighted polynomial in the scalar is nonzero
modulo its prime ideal if one of the original coefficients survives. This gives a
cardinality estimate on the scalars that fail to cut that component. Each cut raises
the minimum height of the remaining nonmaximal components by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset Polynomial

variable {E R : Type*} [Field E] [Fintype E] [CommRing R] [Algebra E R]

/-- At most `deg p` scalars from the advice field land in a given prime component when
some coefficient of `p` is outside that prime. -/
theorem card_bad_slice_scalars (p : Polynomial R) (P : Ideal R) [P.IsPrime]
    (hne : ∃ n, p.coeff n ∉ P) :
    ({a : E | p.eval (algebraMap E R a) ∈ P} : Set E).ncard ≤ p.natDegree := by
  classical
  let S := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  let φ := (Ideal.Quotient.mk P).comp (algebraMap E R)
  let T := S.map ⟨φ, φ.injective⟩
  let q := p.map (Ideal.Quotient.mk P)
  have hq : q ≠ 0 := by
    obtain ⟨i, hi⟩ := hne
    intro eq
    apply hi
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    simpa [q] using (congrArg (fun z : Polynomial (R ⧸ P) ↦ z.coeff i) eq)
  have hsub : T.val ⊆ q.roots := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := mem_map.mp (show x ∈ T from hx)
    have hp := (mem_filter.mp ha).2
    apply (Polynomial.mem_roots hq).mpr
    change (p.map (Ideal.Quotient.mk P)).eval ((Ideal.Quotient.mk P) (algebraMap E R a)) = 0
    rw [Polynomial.eval_map_apply, Ideal.Quotient.eq_zero_iff_mem]
    exact hp
  have hcard : S.card ≤ q.natDegree := by
    simpa [T] using Polynomial.card_le_degree_of_subset_roots hsub
  have hset : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑S := by ext; simp [S]
  rw [hset, Set.ncard_coe_finset]
  exact hcard.trans Polynomial.natDegree_map_le

/-- The equations retained after choosing a list of slice scalars. -/
noncomputable def sliceIdeal (p : Polynomial R) : List E → Ideal R
  | [] => ⊥
  | a :: l => sliceIdeal p l ⊔ Ideal.span {p.eval (algebraMap E R a)}

omit [Fintype E] in
/-- Every original fiber point is retained at every stage. -/
theorem sliceIdeal_le_of_coeff_mem (p : Polynomial R) (P : Ideal R)
    (hp : ∀ n, p.coeff n ∈ P) (l : List E) : sliceIdeal p l ≤ P := by
  induction l with
  | nil => exact bot_le
  | cons a l ih =>
    refine sup_le ih (P.span_singleton_le_iff_mem.mpr ?_)
    have hz : p.map (Ideal.Quotient.mk P) = 0 := by
      ext n
      simpa using Ideal.Quotient.eq_zero_iff_mem.mpr (hp n)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [← Polynomial.eval_map_apply, hz, Polynomial.eval_zero]

private theorem exists_good_cut [IsNoetherianRing R] (p : Polynomial R) (I : Ideal R)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hsize : I.minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ a : E, ∀ P ∈ I.minimalPrimes, ¬ P.IsMaximal → p.eval (algebraMap E R a) ∉ P := by
  classical
  let comps := (I.finite_minimalPrimes_of_isNoetherianRing R).toFinset.filter fun P ↦ ¬P.IsMaximal
  let bad (P : Ideal R) := univ.filter fun a : E ↦ p.eval (algebraMap E R a) ∈ P
  have hcomp : comps.card ≤ I.minimalPrimes.ncard := by
    change (Finset.filter _ _).card ≤ _
    exact (Finset.card_filter_le ..).trans (Set.ncard_eq_toFinset_card _ _).symm.le
  have hone (P : Ideal R) (hP : P ∈ comps) : (bad P).card ≤ p.natDegree := by
    have hs : P ∈ I.minimalPrimes ∧ ¬P.IsMaximal := by simpa [comps] using hP
    let := hs.1.isPrime
    have hne : ∃ n, p.coeff n ∉ P := by
      by_contra! hall
      exact hs.2 (hbase P hs.1.isPrime hall)
    have heq : {a : E | p.eval (algebraMap E R a) ∈ P} = ↑(bad P) := by ext; simp [bad]
    simpa only [heq, Set.ncard_coe_finset] using card_bad_slice_scalars (E := E) p P hne
  have hcard : (comps.biUnion bad).card < Fintype.card E := by
    apply lt_of_le_of_lt (card_biUnion_le ..) _
    apply lt_of_le_of_lt (sum_le_sum hone) _
    simpa [Nat.mul_comm] using (Nat.mul_le_mul_right p.natDegree hcomp).trans_lt hsize
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (t := Finset.univ) (by simpa using hcard)
  refine ⟨a, fun P hP hnm hin ↦ ha (mem_biUnion.mpr ⟨P, ?_, ?_⟩)⟩ <;>
    simp [comps, bad, hP, hnm, hin]

/-- Choose `h` slice scalars over the fixed grid. Once the graph chart has dimension `h`,
every prime through the final cut is maximal. The explicit grid test applies only to
partial choices of fewer than `h` scalars. -/
theorem exists_dimension_cut_slices [IsNoetherianRing R] (p : Polynomial R) (h : ℕ)
    (hdim : ringKrullDim R ≤ h)
    (hbase : ∀ P : Ideal R, P.IsPrime → (∀ n, p.coeff n ∈ P) → P.IsMaximal)
    (hgrid : ∀ l : List E, l.length < h →
      (sliceIdeal p l).minimalPrimes.ncard * p.natDegree < Fintype.card E) :
    ∃ l : List E, l.length = h ∧ ∀ P : Ideal R, P.IsPrime → sliceIdeal p l ≤ P → P.IsMaximal := by
  have build (k : ℕ) (hk : k ≤ h) : ∃ l : List E, l.length = k ∧
      ∀ P ∈ (sliceIdeal p l).minimalPrimes, ¬P.IsMaximal → (k : ℕ∞) ≤ P.height := by
    induction k with
    | zero => exact ⟨[], rfl, fun _ _ _ ↦ zero_le⟩
    | succ k ih =>
      obtain ⟨l, hlen, hold⟩ := ih (by omega)
      obtain ⟨a, ha⟩ := exists_good_cut p (sliceIdeal p l) hbase (hgrid l (by omega))
      refine ⟨a :: l, by simp [hlen], fun P hP hnm ↦ ?_⟩
      let := hP.isPrime
      obtain ⟨Q, hQ, hle⟩ := Ideal.exists_minimalPrimes_le (le_sup_left.trans hP.le)
      let := hQ.isPrime
      have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.isPrime.ne_top hle) ▸ hmax)
      have hlt : Q < P := lt_of_le_of_ne hle (fun heq ↦ ha Q hQ hQnm (heq ▸
        hP.le (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton _)))))
      exact (add_le_add_left (hold Q hQ hQnm) 1).trans (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  obtain ⟨l, hl, hs⟩ := build h le_rfl
  refine ⟨l, hl, fun P hP hle ↦ ?_⟩
  let := hP
  obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le hle
  by_contra hnm
  let := hQ.isPrime
  have hQnm : ¬Q.IsMaximal := fun hmax ↦ hnm ((hmax.eq_of_le hP.ne_top hQP) ▸ hmax)
  obtain ⟨M, hM, hPM⟩ := P.exists_le_maximal hP.ne_top
  let := hM
  have hlt : P < M := lt_of_le_of_ne hPM (fun e ↦ hnm (e ▸ hM))
  have hlo : (h : ℕ∞) + 1 ≤ M.height :=
    (add_le_add_left ((hs Q hQ hQnm).trans (Ideal.height_mono hQP)) 1).trans
      (Ideal.height_add_one_le_of_lt_of_isPrime hlt)
  have hhi : M.height ≤ (h : ℕ∞) := WithBot.coe_le_coe.mp (M.height_le_ringKrullDim_of_isPrime.trans hdim)
  exact (ENat.natCast_lt_natCast.mpr (Nat.lt_succ_self h)).not_ge (hlo.trans hhi)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DecisionDeformationIncidence

/-! # Generic finite fibers of an affine map in equal dimensions

For a domain of transcendence degree at most `d`, every coordinate satisfies
a nonzero polynomial over the formal ring in the `d` outputs. Keep one
nonzero coefficient from each such relation. A nonzero function on the domain
also divides the image of a nonzero polynomial in the outputs. Thus a single
choice of output values avoids that function's zero set and gives finite
fibers, even after field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open MvPolynomial

variable {E A : Type*} [Field E] [CommRing A] [IsDomain A] [Algebra E A] {d : ℕ}

omit [IsDomain A] in
private theorem coordinate_relation (g : Fin d → A)
    (dimension : Algebra.trdeg E A ≤ d) (x : A) :
    ∃ p : Polynomial (MvPolynomial (Fin d) E), p ≠ 0 ∧ p.eval₂ (aeval g).toRingHom x = 0 := by
  let v : Fin (d+1) → A := Fin.cons (α := fun _ => A) x g
  have dep : ¬ AlgebraicIndependent E v := by
    intro ind
    have h := ind.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr dimension)
    simp at h
  rw [algebraicIndependent_iff] at dep
  push Not at dep
  obtain ⟨f, hf, hne⟩ := dep
  let e := finSuccEquiv E d
  let ev := (Polynomial.eval₂RingHom (aeval g).toRingHom x).comp e.toRingHom
  have hev : ev = (aeval v).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [ev, e, finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, e, v, finSuccEquiv_X_zero]
      · simp [ev, e, v, finSuccEquiv_X_succ]
  exact ⟨e f, fun h => hne (e.injective (h.trans (map_zero e).symm)),
    (RingHom.congr_fun hev f).trans hf⟩

/-- A nonzero test in the target coordinates whose nonvanishing makes every
geometric fiber finite on the recorded coordinates and disjoint from the zero
set of the given function. -/
theorem generic_finite_fiber_test (g : Fin d → A) (dimension : Algebra.trdeg E A ≤ d)
    {m : ℕ} (coords : Fin m → A) (avoid : A) (hn : avoid ≠ 0) :
    ∃ test : MvPolynomial (Fin d) E, test ≠ 0 ∧ ∀ (L : Type*) [Field L] [Algebra E L]
      (b : Fin d → L), aeval b test ≠ 0 →
      (Set.range fun h : {h : A →ₐ[E] L // ∀ i, h (g i) = b i} =>
        fun j => h.val (coords j)).Finite ∧
      ∀ h : A →ₐ[E] L, (∀ i, h (g i) = b i) → h avoid ≠ 0 := by
  classical
  let φ := aeval (R := E) g
  let := φ.toRingHom.toAlgebra
  have algebraic (x : A) : IsAlgebraic (MvPolynomial (Fin d) E) x := coordinate_relation g dimension x
  obtain ⟨f, hf, a, ha⟩ := (algebraic avoid).exists_nonzero_dvd (mem_nonZeroDivisors_iff_ne_zero.mpr hn)
  choose p hp hroot using fun j => algebraic (coords j)
  have coeff (j : Fin m) : ∃ k, (p j).coeff k ≠ 0 := by
    by_contra! hall
    exact hp j (Polynomial.ext (by simpa using hall))
  choose k hk using coeff
  let test := f * ∏ j, (p j).coeff (k j)
  refine ⟨test, mul_ne_zero hf (Finset.prod_ne_zero_iff.mpr fun j _ => hk j), fun L _ _ b ht => ?_⟩
  let ev := aeval (R := E) b
  have good : ev f ≠ 0 ∧ ∀ j, ev ((p j).coeff (k j)) ≠ 0 := by
    simpa [test, Finset.prod_ne_zero_iff, ev] using ht
  have cmp (h : A →ₐ[E] L) (he : ∀ i, h (g i) = b i) : h.comp φ = ev := by
    ext i
    simpa [φ, ev] using he i
  have nz (j : Fin m) : (p j).map ev.toRingHom ≠ 0 := by
    intro h
    have h0 := congrArg (fun p : Polynomial L => p.coeff (k j)) h
    exact good.2 j (by simpa using h0)
  constructor
  · apply (Set.Finite.pi' fun j => Polynomial.finite_setOfPred_isRoot (nz j)).subset
    rintro _ ⟨⟨h, he⟩, rfl⟩ j
    have root := congrArg h (hroot j)
    change h.toRingHom ((p j).eval₂ φ.toRingHom (coords j)) = h.toRingHom 0 at root
    rw [Polynomial.hom_eval₂, map_zero, show h.toRingHom.comp φ.toRingHom = ev.toRingHom from
      congrArg AlgHom.toRingHom (cmp h he)] at root
    exact (Polynomial.eval_map ..).trans root
  · intro h he hz
    apply good.1
    rw [← cmp h he]
    change h (φ f) = 0
    change φ f = avoid * a at ha
    rw [ha, map_mul, hz, zero_mul]

private theorem eval_along_line {L : Type*} [Field L] [Algebra E L] (u : Fin d → E)
    (t : L) (test : MvPolynomial (Fin (d+1)) E) :
    Polynomial.aeval t (aeval (Fin.cons (α := fun _ => Polynomial E) Polynomial.X
      (fun i => Polynomial.X * Polynomial.C (u i))) test) =
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))) test := by
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (u i))
  let b := Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (u i))
  have comp : (Polynomial.aeval (R := E) t).comp (aeval slopes) = aeval (R := E) b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slopes, b]
    · simpa [slopes, b] using mul_comm (algebraMap E L (u j)) t
  exact DFunLike.congr_fun comp test

/-- Choose a line of ground-field slopes through the origin avoiding the
test at its generic point, over every extension containing a transcendental
value of the line parameter. -/
theorem generic_line_avoids (K : Type*) [Field K] [Infinite K] [Algebra K E]
    {test : MvPolynomial (Fin (d+1)) E} (htest : test ≠ 0) :
    ∃ c : Fin d → K, ∀ (L : Type*) [Field L] [Algebra E L] (t : L),
      Transcendental E t →
      aeval (Fin.cons (α := fun _ => L) t (fun i => t * algebraMap E L (algebraMap K E (c i)))) test ≠ 0 := by
  obtain ⟨a, ha⟩ := Generator.exists_base_nonzero K (p := test * X 0) (mul_ne_zero htest (X_ne_zero _))
  have hn : eval (algebraMap K E ∘ a) test ≠ 0 ∧ algebraMap K E (a 0) ≠ 0 := by simpa using ha
  let c (i : Fin d) := a i.succ / a 0
  let slopes := Fin.cons (α := fun _ => Polynomial E) Polynomial.X
    (fun i => Polynomial.X * Polynomial.C (algebraMap K E (c i)))
  let P := aeval slopes test
  have p_ne : P ≠ 0 := by
    intro hz
    have he := eval_along_line (fun i => algebraMap K E (c i)) (algebraMap K E (a 0)) test
    change Polynomial.aeval (algebraMap K E (a 0)) P = _ at he
    rw [hz, map_zero] at he
    have b : Fin.cons (α := fun _ => E) (algebraMap K E (a 0))
        (fun i => algebraMap K E (a 0) * algebraMap E E (algebraMap K E (c i))) = algebraMap K E ∘ a := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp
      · change algebraMap K E (a 0) * algebraMap K E (a j.succ / a 0) = algebraMap K E (a j.succ)
        rw [map_div₀, mul_div_cancel₀ _ hn.2]
    rw [b] at he
    exact hn.1 he.symm
  refine ⟨c, fun L _ _ t htrans => ?_⟩
  rw [← eval_along_line (fun i => algebraMap K E (c i)) t test]
  exact fun he => p_ne (transcendental_iff_injective.mp htrans (he.trans (map_zero _).symm))

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSliceTable

/-! # Evaluating a weighted branch slice by a shared parse table

Each layer of the arithmetic grammar is materialized as a vector. Products in later
layers refer back to these values, so no parse tree or individual output coefficient
needs to be enumerated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R : Type*} [CommRing R] {k h n : ℕ}

/-- Evaluate one degree layer from the previously stored layers. -/
noncomputable def tableRow (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (d : Fin n) (previous : Vector (Vector R h) d.val) : Vector R h :=
  Vector.ofFn fun state =>
    if d.val = 0 then ∑ i, G.terminal state i * z i
    else ∑ idx : Fin d.val × Fin h × Fin h,
      G.binary d state idx.1 idx.2.1 idx.2.2 *
        previous[idx.1.val][idx.2.1.val] *
        (previous[d.val - 1 - idx.1.val]'(rightDegree_lt d idx.1))[idx.2.2.val]

/-- Materialize the first `m` degree layers in increasing order. -/
noncomputable def tableRows (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R) :
    (m : ℕ) → m ≤ n → Vector (Vector R h) m
  | 0, _ => #v[]
  | m + 1, hm =>
    let previous := tableRows G z m (by omega)
    previous.push (tableRow G z ⟨m, hm⟩ previous)

/-- Every stored scalar is exactly the formal-polynomial evaluation of the indicated state. -/
theorem tableRows_correct (G : ParseGrammar R (Fin k) (Fin h) n) (z : Fin k → R)
    (m : ℕ) (hm : m ≤ n) (l : Fin m) (i : Fin h) :
    (tableRows G z m hm)[l.val][i.val] =
      eval z (G.eval ⟨l.val, l.isLt.trans_le hm⟩ i) := by
  induction m generalizing i with
  | zero => exact l.elim0
  | succ m ih =>
    by_cases hl : l.val < m
    · rw [tableRows, Vector.getElem_push_lt hl]
      exact ih (by omega) ⟨l.val, hl⟩ i
    · obtain ⟨l, hlt⟩ := l
      have hval : l = m := Nat.eq_of_lt_succ_of_not_lt hlt hl
      subst l
      simp only [tableRows, Vector.getElem_push_eq, tableRow, Vector.getElem_ofFn]
      split
      next hz =>
        rw [G.eval_terminal hz]
        simp
      next hz =>
        rw [G.eval_binary hz]
        simp only [Fintype.sum_prod_type, map_sum, map_mul, eval_C]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun u _ ↦
          Finset.sum_congr rfl fun v _ ↦ ?_
        exact congrArg₂ (· * ·) (congrArg (G.binary ⟨m, hm⟩ i j u v * ·)
          (ih (by omega) j u)) (ih (by omega) ⟨m - 1 - j.val, by omega⟩ v)

/-- Computing the weighted output through stored layers agrees with the coefficient sum
of the universal table specialized to the supplied grammar entries. -/
theorem tableRows_weighted (G : ParseGrammar R (Fin k) (Fin h) n)
    (b : ℕ) (a : R) (d : Fin n) (i : Fin h) :
    (tableRows G (fun j ↦ a ^ (b ^ j.val)) n le_rfl)[d.val][i.val] =
      ∑ ν ∈ ((universalGrammar (Fin k) (Fin h) n).eval d i).support,
        G.specializeLabels (((universalGrammar (Fin k) (Fin h) n).eval d i).coeff ν) *
        a ^ digitExponent b ν := by
  rw [tableRows_correct, ← G.specialize_universalGrammar, ← eval₂_eq_eval_map, eval₂_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, Finset.prod_pow_eq_pow_sum]

/-- Per-layer field operations: one multiplication and one addition per terminal, or two
multiplications and one addition per binary term. Each state is evaluated once. -/
def tableRowOps (k h d : ℕ) : ℕ :=
  h * (if d = 0 then 2 * k else 3 * (d * h * h))

/-- The number of field operations for the full stored table is polynomial in its dimensions. -/
theorem tableRows_ops_le (k h n : ℕ) :
    ∑ d : Fin n, tableRowOps k h d.val ≤ n * h * (2 * k + 3 * (n * h * h)) := by
  have per (d : Fin n) : tableRowOps k h d.val ≤ h * (2 * k + 3 * (n * h * h)) := by
    unfold tableRowOps
    gcongr
    split
    · omega
    · apply le_trans _ (Nat.le_add_left _ _)
      gcongr
      exact d.isLt.le
  simpa [mul_assoc] using Finset.sum_le_sum (s := Finset.univ) (fun d _ ↦ per d)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.HittingSetHasseCircuit

/-! # Hasse coefficient extraction on circuits

Interpolation in one scalar variable bounds the circuit size of a Hasse
derivative without dividing by a factorial. This works in every characteristic
over the infinite ambient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial VPVNP
open scoped Classical

variable {K σ : Type*} [Field K]

/-- Summing finitely many circuit outputs costs at most one addition per summand. -/
theorem circuitSize_finsetSum_le {ι : Type*} (S : Finset ι) (f : ι → MvPolynomial σ K)
    (T : ℕ) (h : ∀ i ∈ S, circuitSize (f i) ≤ T) :
    circuitSize (∑ i ∈ S, f i) ≤ S.card * (T+1) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using (circuitSize_C (σ := σ) (0 : K)).le
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, one_mul]
    exact (circuitSize_binOp_le .add (f i) _).trans (by
      have h1 := h i (Finset.mem_insert_self ..)
      have h2 := ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
      omega)

/-- The designated free variable `none` is shifted by a field scalar. -/
noncomputable def shiftZ (a : K) (p : MvPolynomial (Option σ) K) : MvPolynomial (Option σ) K :=
  aeval (fun j => j.elim (X none + C a) (fun i => X (some i))) p

/-- A single additional shared gate implements the scalar shift in the distinguished variable. -/
theorem circuitSize_shiftZ (a : K) (p : MvPolynomial (Option σ) K) :
    circuitSize (shiftZ a p) ≤ 1 + circuitSize p := by
  let P : Program K (Option σ) 1 := Program.snoc .nil .add (.var none) (.const a)
  let r : Option σ → Ref K (Option σ) 1 := fun j => j.elim (.gate 0) (fun i => .var (some i))
  have hr : (fun j => (⟨P, r j⟩ : Circuit K (Option σ) 1).polynomial) =
      fun j => j.elim (X none + C a) (fun i => X (some i)) := by
    funext j
    cases j <;> rfl
  simpa only [shiftZ, hr] using circuitSize_aeval_shared P r p

private theorem eval_shiftZ (a z : K) (y : σ → K) (p : MvPolynomial (Option σ) K) :
    eval (fun j => j.elim z y) (shiftZ a p) = eval (fun j => j.elim (z+a) y) p := by
  rw [shiftZ, eval_substitute]
  congr 2
  funext j
  cases j <;> simp

/-- A Hasse derivative of a polynomial of individual degree below the number of nodes is
a fixed scalar linear combination of translates, including in positive characteristic. -/
theorem hasse_eq_sum_shiftZ [Infinite K] (S : Finset K) (k : ℕ)
    (B : Polynomial (MvPolynomial σ K)) (hdeg : B.natDegree < S.card) :
    (optionEquivLeft K σ).symm (B.hasseDeriv k) =
      ∑ a ∈ S, shiftZ a ((optionEquivLeft K σ).symm B) *
        C ((Lagrange.basis S id a).coeff k) := by
  classical
  apply MvPolynomial.funext
  intro x
  let y : σ → K := x ∘ some
  let z := x none
  have hx : x = fun j => j.elim z y := by funext j; cases j <;> rfl
  rw [hx, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply, ← Polynomial.hasseDeriv_map,
    ← Polynomial.taylor_coeff]
  let T := Polynomial.taylor z (B.map (eval y))
  have hd : T.degree < S.card := by
    refine T.degree_le_natDegree.trans_lt ?_
    exact_mod_cast ((Polynomial.natDegree_taylor ..).trans_le (Polynomial.natDegree_map_le ..)).trans_lt hdeg
  have hI := Lagrange.eq_interpolate (v := id) (s := S) Function.injective_id.injOn hd
  change T.coeff k = _
  conv_lhs => rw [hI, Lagrange.interpolate_apply, Polynomial.finsetSum_coeff]
  simp only [map_sum, map_mul, eval_C, Polynomial.coeff_C_mul]
  apply Finset.sum_congr rfl
  intro a ha
  rw [eval_shiftZ, optionEquivLeft_elim_eval, AlgEquiv.apply_symm_apply]
  simp [T, Polynomial.taylor_apply, Polynomial.eval_comp, add_comm]

/-- With `D+1` scalar nodes and a size-`m` input, extraction costs at most
`(D+1)*(m+3)` binary gates, independently of the characteristic or derivative order. -/
theorem circuitSize_hasse_le [Infinite K] (D k : ℕ) (B : Polynomial (MvPolynomial σ K))
    (hD : B.natDegree ≤ D) :
    circuitSize ((optionEquivLeft K σ).symm (B.hasseDeriv k)) ≤
      (D+1) * (circuitSize ((optionEquivLeft K σ).symm B) + 3) := by
  classical
  obtain ⟨S, hS⟩ := Infinite.exists_subset_card_eq K (D+1)
  rw [hasse_eq_sum_shiftZ S k B (by omega)]
  let m := circuitSize ((optionEquivLeft K σ).symm B)
  refine (circuitSize_finsetSum_le S _ (m+2) ?_).trans_eq ?_
  · intro a _
    apply (circuitSize_binOp_le .mul ..).trans
    simp only [circuitSize_C, add_zero]
    have h := circuitSize_shiftZ a ((optionEquivLeft K σ).symm B)
    omega
  · rw [hS]

end HittingSet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueLaurentJet

/-! # Frobenius coordinates and truncated Taylor evaluation

Grouping all integer exponents modulo q = pᵘ gives a basis of κ((s)) over
its q-th powers. The truncated Taylor evaluation sends s to s + δ and keeps
all q-th powers fixed, for δᵠ = 0. This includes series with poles at s = 0.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries

variable {K : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Laurent uniformizer s. -/
noncomputable def parameter (K : Type*) [Field K] : LaurentSeries K := single 1 1

private theorem parameter_pow (r : ℕ) : parameter K ^ r = single (r : ℤ) 1 := by
  simp [parameter, single_pow]

/-- The q-th roots of the coefficients in a fixed exponent class r modulo q. -/
noncomputable def sectionSeries (r : ℕ) (D : LaurentSeries K) : LaurentSeries K :=
  cartier p u (single (((p ^ u : ℕ) : ℤ) - 1 - r) 1 * D)

/-- Laurent coefficient formula for a Frobenius coordinate. -/
theorem sectionSeries_coeff (r : ℕ) (D : LaurentSeries K) (k : ℤ) :
    (sectionSeries p u r D).coeff k =
      (iterateFrobeniusEquiv K p u).symm (D.coeff ((p ^ u : ℕ) * k + r)) := by
  rw [sectionSeries, cartier_coeff, coeff_single_mul, one_mul]
  congr 2
  ring

private theorem sectionSeries_add (r : ℕ) (D E : LaurentSeries K) :
    sectionSeries p u r (D + E) = sectionSeries p u r D + sectionSeries p u r E := by
  ext k
  simp only [sectionSeries_coeff, coeff_add, map_add]

private theorem sectionSeries_zero (r : ℕ) : sectionSeries p u r (0 : LaurentSeries K) = 0 := by
  ext k
  simp only [sectionSeries_coeff, coeff_zero, map_zero]

omit [ExpChar K p] [PerfectRing K p] in
private theorem section_term_coeff (r : ℕ) (U : LaurentSeries K) (k : ℤ) :
    (parameter K ^ r * U ^ p ^ u).coeff k = (U ^ p ^ u).coeff (k - r) := by
  rw [parameter_pow, coeff_single_mul, one_mul]

omit [PerfectRing K p] in
private theorem section_term_other (r : ℕ) (U : LaurentSeries K) (k : ℤ)
    (hr : r < p ^ u) (hk : k % (p ^ u : ℕ) ≠ r) :
    (parameter K ^ r * U ^ p ^ u).coeff k = 0 := by
  rw [section_term_coeff]
  apply coeff_pow_frobenius_of_not_dvd
  rintro ⟨a, ha⟩
  apply hk
  rw [show k = r + (p ^ u : ℕ) * a by omega, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast hr)]

/-- Unique reconstruction of a Laurent series from all its q Frobenius coordinates. -/
theorem sum_sections (D : LaurentSeries K) :
    ∑ r ∈ Finset.range (p ^ u), parameter K ^ r * sectionSeries p u r D ^ p ^ u = D := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  have hq : 0 < q := by dsimp [q]; exact_mod_cast expChar_pow_pos K p u
  let r := (k % q).toNat
  have hr : (r : ℤ) = k % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq.ne')
  have hr' : r < p ^ u := by
    exact_mod_cast (show (r : ℤ) < ((p ^ u : ℕ) : ℤ) from hr.trans_lt (Int.emod_lt_of_pos _ hq))
  rw [coeff_sum, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr')]
  · rw [section_term_coeff, hr]
    have hkr : q * (k / q) + k % q = k := Int.mul_ediv_add_emod k q
    rw [show k - k % q = q * (k / q) by omega, coeff_pow_frobenius_mul, sectionSeries_coeff,
      hr, hkr]
    exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
  · intro b hb hbr
    apply section_term_other p u b _ k (Finset.mem_range.mp hb)
    rw [← hr]
    exact_mod_cast hbr.symm

private theorem section_coordinate (r i : ℕ) (hr : r < p ^ u) (hi : i < p ^ u)
    (U : LaurentSeries K) :
    sectionSeries p u i (parameter K ^ r * U ^ p ^ u) = if i = r then U else 0 := by
  ext k
  rw [sectionSeries_coeff]
  by_cases h : i = r
  · subst i
    rw [ite_eq_left rfl, section_term_coeff, add_sub_cancel_right, coeff_pow_frobenius_mul]
    exact (iterateFrobeniusEquiv K p u).symm_apply_apply _
  · rw [ite_eq_right h, section_term_other p u r U _ hr, map_zero, coeff_zero]
    rw [add_comm, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (Int.natCast_nonneg _)
      (by exact_mod_cast hi)]
    exact_mod_cast h

/-- The last Frobenius coordinate is exactly the Cartier operator on differentials. -/
theorem section_last (D : LaurentSeries K) :
    sectionSeries p u (p ^ u - 1) D = cartier p u D := by
  ext k
  rw [sectionSeries_coeff, cartier_coeff, Nat.cast_sub (expChar_pow_pos K p u), Nat.cast_one]
  congr 2
  ring


variable {R : Type*} [CommRing R]

/-- Evaluation of the Frobenius expansion at v in a coefficient algebra. -/
noncomputable def jetAdd (f : LaurentSeries K →+* R) (v : R) : LaurentSeries K →+ R where
  toFun D := ∑ r ∈ Finset.range (p ^ u), v ^ r * f (sectionSeries p u r D ^ p ^ u)
  map_zero' := by simp [sectionSeries_zero, zero_pow (expChar_pow_pos K p u).ne']
  map_add' D E := by
    have : ExpChar (LaurentSeries K) p :=
      expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
    simp only [sectionSeries_add, add_pow_expChar_pow, map_add, mul_add, Finset.sum_add_distrib]

private theorem jetAdd_term (f : LaurentSeries K →+* R) (v : R)
    (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  change ∑ i ∈ Finset.range _, _ = _
  rw [Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, mul_zero]

private theorem jetAdd_term_any (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetAdd p u f v (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) := by
  let q := p ^ u
  let a := r / q
  let b := r % q
  have hr : b + q * a = r := Nat.mod_add_div _ _
  have hrem : b < q := Nat.mod_lt _ (expChar_pow_pos K p u)
  have rewriteTerm : parameter K ^ r * U ^ q =
      parameter K ^ b * (parameter K ^ a * U) ^ q := by
    rw [mul_pow, ← pow_mul, ← mul_assoc, ← _root_.pow_add, Nat.mul_comm a q, hr]
  rw [rewriteTerm, jetAdd_term p u f v b hrem, mul_pow, map_mul, ← mul_assoc, ← pow_mul,
    Nat.mul_comm a q, pow_mul, map_pow, ← hv, ← pow_mul, ← _root_.pow_add, hr]

/-- Frobenius coordinates define a ring homomorphism whenever the new parameter has
the same q-th power as the original one. -/
noncomputable def jetHom (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) : LaurentSeries K →+* R where
  __ := jetAdd p u f v
  map_one' := by
    change jetAdd p u f v 1 = 1
    simpa only [pow_zero, one_mul, one_pow, map_one] using
      jetAdd_term p u f v 0 (expChar_pow_pos K p u) 1
  map_mul' D E := by
    change jetAdd p u f v (D * E) = jetAdd p u f v D * jetAdd p u f v E
    let q := p ^ u
    let term (i : ℕ) (U : LaurentSeries K) := parameter K ^ i * U ^ q
    have hterm (i j : ℕ) (U V : LaurentSeries K) :
        jetAdd p u f v (term i U * term j V) =
          jetAdd p u f v (term i U) * jetAdd p u f v (term j V) := by
      change jetAdd p u f v (parameter K ^ i * U ^ q * (parameter K ^ j * V ^ q)) = _
      rw [mul_mul_mul_comm, ← _root_.pow_add, ← mul_pow, jetAdd_term_any p u f v hv]
      change v ^ (i + j) * f ((U * V) ^ q) =
        jetAdd p u f v (parameter K ^ i * U ^ q) * jetAdd p u f v (parameter K ^ j * V ^ q)
      rw [jetAdd_term_any p u f v hv, jetAdd_term_any p u f v hv, _root_.pow_add, mul_pow,
        map_mul, mul_mul_mul_comm]
    conv => lhs; rw [← sum_sections p u D, ← sum_sections p u E]
    conv => rhs; rw [← sum_sections p u D, ← sum_sections p u E]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hterm j i _ _

/-- On a monomial times a q-th power, the jet substitutes v for s and leaves the
q-th power in the coefficient ring. -/
theorem jetHom_term (f : LaurentSeries K →+* R) (v : R)
    (hv : v ^ p ^ u = f (parameter K ^ p ^ u)) (r : ℕ) (U : LaurentSeries K) :
    jetHom p u f v hv (parameter K ^ r * U ^ p ^ u) = v ^ r * f (U ^ p ^ u) :=
  jetAdd_term_any p u f v hv r U

/-- Evaluating s + δ for a nilpotent infinitesimal δ of order at most q. -/
noncomputable def taylorJet [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) : LaurentSeries K →+* R :=
  jetHom p u f (f (parameter K) + δ) <| by rw [add_pow_expChar_pow, hδ, add_zero, map_pow]


/-- Polynomial of degree less than q representing the truncated Taylor expansion. -/
noncomputable def jetPolynomial (D : LaurentSeries K) : Polynomial (LaurentSeries K) :=
  ∑ r ∈ Finset.range (p ^ u),
    Polynomial.C (sectionSeries p u r D ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r

/-- The Taylor representative of a single Frobenius-basis term. -/
theorem jetPolynomial_term (r : ℕ) (hr : r < p ^ u) (U : LaurentSeries K) :
    jetPolynomial p u (parameter K ^ r * U ^ p ^ u) =
      Polynomial.C (U ^ p ^ u) * (Polynomial.X + Polynomial.C (parameter K)) ^ r := by
  rw [jetPolynomial, Finset.sum_eq_single_of_mem r (Finset.mem_range.mpr hr)]
  · rw [section_coordinate p u r r hr hr, ite_eq_left rfl]
  · intro i hi hir
    rw [section_coordinate p u r i hr (Finset.mem_range.mp hi), ite_eq_right hir,
      zero_pow (expChar_pow_pos K p u).ne', map_zero, zero_mul]

/-- Evaluating the representative at a nilpotent element gives the Taylor homomorphism. -/
theorem eval_jetPolynomial [ExpChar R p] (f : LaurentSeries K →+* R) (δ : R)
    (hδ : δ ^ p ^ u = 0) (D : LaurentSeries K) :
    (jetPolynomial p u D).eval₂ f δ = taylorJet p u f δ hδ D := by
  change (jetPolynomial p u D).eval₂ f δ =
    ∑ r ∈ Finset.range (p ^ u), (f (parameter K) + δ) ^ r * f (sectionSeries p u r D ^ p ^ u)
  simp only [jetPolynomial, Polynomial.eval₂_finsetSum, Polynomial.eval₂_mul, Polynomial.eval₂_C,
    Polynomial.eval₂_pow, Polynomial.eval₂_add, Polynomial.eval₂_X]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm, mul_comm]

/-- The coefficient of the last surviving Taylor term, u^(q−1), is the q-th power
of the Laurent coefficient series of the Cartier differential. -/
theorem jetPolynomial_top_coeff (D : LaurentSeries K) :
    (jetPolynomial p u D).coeff (p ^ u - 1) = cartier p u D ^ p ^ u := by
  classical
  have hq := expChar_pow_pos K p u
  rw [jetPolynomial, Polynomial.finsetSum_coeff,
    Finset.sum_eq_single_of_mem (p ^ u - 1) (Finset.mem_range.mpr (by omega))]
  · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, section_last]
    simp
  · intro i hi hne
    have hlt : i < p ^ u - 1 := by have := Finset.mem_range.mp hi; omega
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_add_C_pow, Nat.choose_eq_zero_of_lt hlt]
    simp

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueJetRingLinear

/-! # Discarding higher-order terms in the top coordinate product

In an h-dimensional box of truncation order d+1, every product of h coordinate
equations to the d-th power is determined by their linear terms when their constant
terms vanish. The proof tracks powers of the ideal of variables before quotienting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable {ι B : Type*} [CommRing B] [Fintype ι]

/-- The degree-one part of an equation in the jet coordinates. -/
noncomputable def linearPart (f : MvPolynomial ι B) : MvPolynomial ι B :=
  ∑ i : ι, C (f.coeff (Finsupp.single i 1)) * X i

/-- Evaluating the linear part in the jet ring uses the linear coefficients as its row. -/
theorem mk_linearPart (d : ℕ) (f : MvPolynomial ι B) :
    mk d (linearPart f) = ∑ i, algebraMap B (Carrier ι B d) (f.coeff (Finsupp.single i 1)) *
      coord d i := by
  simp only [linearPart, map_sum, map_mul]
  rfl

private theorem linearPart_coeff (f : MvPolynomial ι B) (j : ι) :
    (linearPart f).coeff (Finsupp.single j 1) = f.coeff (Finsupp.single j 1) := by
  rw [linearPart, coeff_sum, Finset.sum_eq_single j]
  · simp [coeff_C_mul, coeff_X]
  · intro i _ hij
    rw [coeff_C_mul, coeff_X, ite_eq_right, mul_zero]
    intro hs
    have hh := DFunLike.congr_fun hs i
    simp [hij.symm] at hh
  · simp

private theorem linearPart_constant (f : MvPolynomial ι B) : constantCoeff (linearPart f) = 0 := by
  simp [linearPart, map_sum]

omit [Fintype ι] in
private theorem mem_variableIdeal_of_constant_zero (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f ∈ idealOfVars ι B := by
  rw [← pow_one (idealOfVars ι B), mem_pow_idealOfVars_iff']
  intro m hm
  have hz := (Finsupp.degree_eq_zero_iff m).mp (show Finsupp.degree m = 0 by omega)
  simpa only [hz, ← constantCoeff_eq] using hf

private theorem quadratic_error (f : MvPolynomial ι B) (hf : constantCoeff f = 0) :
    f - linearPart f ∈ idealOfVars ι B ^ 2 := by
  rw [mem_pow_idealOfVars_iff']
  intro m hm
  rcases eq_or_ne (Finsupp.degree m) 0 with h0 | hne
  · have hz := (Finsupp.degree_eq_zero_iff m).mp h0
    simp only [hz, ← constantCoeff_eq, map_sub, hf, linearPart_constant, sub_zero]
  · have hone : m.sum (fun _ n => n) = 1 := show Finsupp.degree m = 1 by omega
    obtain ⟨j, rfl⟩ := (Finsupp.sum_eq_one_iff m).mp hone
    rw [coeff_sub, linearPart_coeff, sub_self]

private theorem pow_error {R : Type*} [CommRing R] {I : Ideal R} {a b : R}
    (ha : a ∈ I) (hb : b ∈ I) (hab : a-b ∈ I ^ 2) (d : ℕ) :
    a ^ d - b ^ d ∈ I ^ (d+1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ a, pow_succ b, show a ^ d * a - b ^ d * b =
      (a ^ d - b ^ d) * a + b ^ d * (a - b) by ring]
    apply Ideal.add_mem
    · simpa only [pow_succ] using Ideal.mul_mem_mul ih ha
    · simpa only [← pow_add] using Ideal.mul_mem_mul (Ideal.pow_mem_pow hb d) hab

omit [Fintype ι] in
private theorem product_error {R : Type*} [CommRing R] {I : Ideal R} (d : ℕ)
    (a b : ι → R) (ha : ∀ i, a i ∈ I) (hb : ∀ i, b i ∈ I)
    (hab : ∀ i, a i-b i ∈ I ^ 2) (s : Finset ι) :
    (∏ i ∈ s, a i ^ d) - (∏ i ∈ s, b i ^ d) ∈ I ^ (s.card * d + 1) := by
  have prod_mem (g : ι → R) (hg : ∀ i, g i ∈ I) (t : Finset ι) :
      (∏ i ∈ t, g i ^ d) ∈ I ^ (t.card * d) := by
    induction t using Finset.induction_on with
    | empty => simp
    | insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.card_insert_of_notMem hi, Nat.add_mul, Nat.one_mul,
        Nat.add_comm, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg i) _) ih
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi]
    set A := ∏ j ∈ s, a j ^ d
    set B := ∏ j ∈ s, b j ^ d
    rw [show a i ^ d * A - b i ^ d * B = (a i ^ d - b i ^ d) * A + b i ^ d * (A-B) by ring]
    apply Ideal.add_mem
    · have h := Ideal.mul_mem_mul (pow_error (ha i) (hb i) (hab i) d) (prod_mem a ha s)
      rwa [← pow_add, show (d + 1) + s.card * d = (s.card + 1) * d + 1 by ring] at h
    · have h := Ideal.mul_mem_mul (Ideal.pow_mem_pow (hb i) d) ih
      rwa [← pow_add, show d + (s.card * d + 1) = (s.card + 1) * d + 1 by ring] at h

/-- The product of the full equations to power d agrees in the truncated box with
the product of their degree-one parts. -/
theorem prod_pow_eq_linear (d : ℕ) (g : ι → MvPolynomial ι B)
    (hg : ∀ i, constantCoeff (g i) = 0) :
    ∏ i, mk d (g i) ^ d = ∏ i, mk d (linearPart (g i)) ^ d := by
  have h := product_error d g (fun i => linearPart (g i))
    (fun i => mem_variableIdeal_of_constant_zero (g i) (hg i))
    (fun i => mem_variableIdeal_of_constant_zero _ (linearPart_constant (g i)))
    (fun i => quadratic_error (g i) (hg i)) Finset.univ
  rw [Finset.card_univ] at h
  have hz := high_degree_vanish d h
  rw [map_sub, sub_eq_zero, map_prod, map_prod] at hz
  simpa only [map_pow] using hz

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end
