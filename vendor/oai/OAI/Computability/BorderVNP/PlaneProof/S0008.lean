module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Ideal
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Transvection
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import OAI.Computability.VPVNP.ProjectionClosure
public import Mathlib.Algebra.Polynomial.Bivariate
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.CharP.Basic
public import OAI.Computability.VPVNP.ShiftedCrossing
public import OAI.Computability.VPVNP.StateCount
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchCurveDegreeBound

/-!
# Extension degree from coordinate eliminants

The function field of a branch is generated over the parameter field by its
coordinates. Each coordinate has degree at most the degree of its nonzero
eliminant in the coordinate variable. Taking composita gives a product bound
without any assumption of separability or independence among the coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

variable {σ F L : Type*} [Field F] [Field L] [Algebra F L] [Fintype σ]

/-- A family of nonzero univariate annihilators of field generators proves
finiteness and bounds the extension degree by the product of their degrees. -/
theorem finrank_le_prod_of_annihilators (x : σ → L) (g : σ → Polynomial F)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤) (hne : ∀ i, g i ≠ 0)
    (hroot : ∀ i, aeval (x i) (g i) = 0) :
    FiniteDimensional F L ∧ Module.finrank F L ≤ ∏ i, (g i).natDegree := by
  classical
  have integral (i : σ) : IsIntegral F (x i) :=
    (show IsAlgebraic F (x i) from ⟨g i, hne i, hroot i⟩).isIntegral
  have fin := IntermediateField.finiteDimensional_adjoin (S := Set.range x) (by
    rintro _ ⟨i, rfl⟩
    exact integral i)
  rw [hgen] at fin
  refine ⟨IntermediateField.topEquiv.toLinearEquiv.finiteDimensional, ?_⟩
  have bound (s : Finset σ) :
      Module.finrank F (IntermediateField.adjoin F (x '' (s : Set σ))) ≤ ∏ i ∈ s, (g i).natDegree := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.coe_empty, Set.image_empty, IntermediateField.adjoin_empty,
        IntermediateField.finrank_bot, Finset.prod_empty]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.coe_insert, Set.image_insert_eq, ← Set.singleton_union,
        IntermediateField.adjoin_union]
      refine IntermediateField.finrank_sup_le _ _ |>.trans (Nat.mul_le_mul ?_ ih)
      rw [IntermediateField.adjoin.finrank (integral i)]
      exact natDegree_le_of_dvd (minpoly.dvd F (x i) (hroot i)) (hne i)
  have total := bound Finset.univ
  rwa [Finset.coe_univ, Set.image_univ, hgen, IntermediateField.finrank_top'] at total

/-- For bivariate eliminants over `E[t]`, only their degrees in the outer
coordinate variable enter the extension bound over the rational function field. -/
theorem finrank_le_of_bivariate_eliminants {E : Type*} [Field E]
    [Algebra (FractionRing (Polynomial E)) L] (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (D : ℕ) (hD : ∀ i, (R i).natDegree ≤ D) :
    FiniteDimensional (FractionRing (Polynomial E)) L ∧
      Module.finrank (FractionRing (Polynomial E)) L ≤ D ^ Fintype.card σ := by
  let f := algebraMap (Polynomial E) (FractionRing (Polynomial E))
  have hinj : Function.Injective f := IsFractionRing.injective _ _
  obtain ⟨fin, bound⟩ := finrank_le_prod_of_annihilators x (fun i => (R i).map f) hgen
    (fun i => (Polynomial.map_ne_zero_iff hinj).mpr (hne i)) hroot
  refine ⟨fin, bound.trans ?_⟩
  calc
    ∏ i, ((R i).map f).natDegree ≤ ∏ _ : σ, D := Finset.prod_le_prod fun i _ =>
      (Polynomial.natDegree_map_le).trans (hD i)
    _ = _ := by simp

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueJetRing

/-! # Truncated parameter coordinates

The quotient by the (d+1)-st powers of the individual variables has a well-defined
coefficient of the top monomial, whose exponents all equal d. Its positive-degree
ideal annihilates that monomial. These facts also hold over rings with nilpotents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue.JetRing

open MvPolynomial
open scoped Classical

variable (ι B : Type*) [CommRing B] (d : ℕ)

/-- The ideal truncating every individual coordinate after degree d. -/
noncomputable def truncIdeal : Ideal (MvPolynomial ι B) :=
  Ideal.span (Set.range fun i : ι => (X i : MvPolynomial ι B) ^ (d + 1))

/-- The ring of multivariate jets of degree at most d in each coordinate. -/
abbrev Carrier := MvPolynomial ι B ⧸ truncIdeal ι B d

variable {ι B}

/-- The class of a polynomial in the jet ring. -/
noncomputable abbrev mk := Ideal.Quotient.mk (truncIdeal ι B d)

/-- A nilpotent coordinate of the jet ring. -/
noncomputable def coord (i : ι) : Carrier ι B d := mk d (X i)

/-- The defining nilpotence relation. -/
theorem coord_pow (i : ι) : (coord d i : Carrier ι B d) ^ (d+1) = 0 := by
  rw [coord, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

/-- A polynomial represents zero exactly when every monomial has an exponent
strictly greater than d. -/
theorem mem_truncIdeal (f : MvPolynomial ι B) :
    f ∈ truncIdeal ι B d ↔ ∀ m ∈ f.support, ∃ i, d < m i := by
  have h := @mem_ideal_span_monomial_image ι B _ f (Set.range fun i : ι => Finsupp.single i (d+1))
  have hs : ((fun m : ι →₀ ℕ => monomial m (1 : B)) ''
      Set.range (fun i : ι => Finsupp.single i (d+1))) =
      Set.range (fun i : ι => (X i : MvPolynomial ι B) ^ (d+1)) := by
    ext a
    constructor
    · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
      exact ⟨i, X_pow_eq_monomial⟩
    · rintro ⟨i, rfl⟩
      exact ⟨_, ⟨i, rfl⟩, X_pow_eq_monomial.symm⟩
  rw [hs] at h
  rw [truncIdeal, h]
  simp only [Set.mem_range, exists_exists_eq_and, Finsupp.single_le_iff, Nat.succ_le_iff]

variable [Fintype ι]

/-- Coefficient of the top box monomial, descending from the polynomial ring. -/
noncomputable def top : Carrier ι B d →ₗ[B] B :=
  ((truncIdeal ι B d).restrictScalars B).liftQ
    (lcoeff B (Finsupp.equivFunOnFinite.symm fun _ : ι => d)) fun f hf => by
      change f.coeff _ = 0
      by_contra hn
      obtain ⟨i, hi⟩ := (mem_truncIdeal d f).mp hf _ (mem_support_iff.mpr hn)
      exact lt_irrefl d hi

/-- Coefficient on polynomial representatives. -/
theorem top_mk (f : MvPolynomial ι B) :
    top d (mk d f) = f.coeff (Finsupp.equivFunOnFinite.symm fun _ : ι => d) := rfl

private theorem prod_coord_eq_monomial (b : ι → ℕ) :
    (∏ i, coord d i ^ b i : Carrier ι B d) =
      mk d (monomial (Finsupp.equivFunOnFinite.symm b) 1) := by
  rw [monomial_eq, map_one, one_mul, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [map_pow]
  rfl

/-- The value of the top coefficient functional on every coordinate monomial. -/
theorem top_monomial (b : ι → ℕ) :
    top d (∏ i, coord d i ^ b i : Carrier ι B d) = if b = (fun _ => d) then 1 else 0 := by
  rw [prod_coord_eq_monomial, top_mk, coeff_monomial]
  simp

/-- Every polynomial with only terms of degree greater than the top degree is zero in the jet ring. -/
theorem high_degree_vanish {f : MvPolynomial ι B}
    (hf : f ∈ idealOfVars ι B ^ (Fintype.card ι * d + 1)) : mk d f = 0 := by
  rw [Ideal.Quotient.eq_zero_iff_mem, mem_truncIdeal]
  intro m hm
  by_contra! h
  have hl := (mem_pow_idealOfVars_iff _ f).mp hf m hm
  rw [Finsupp.degree_eq_sum] at hl
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hu
  exact (Nat.not_succ_le_self _) (hl.trans (by simpa using hu))

/-- The top monomial in the jet ring. -/
noncomputable def socle : Carrier ι B d := ∏ i, coord d i ^ d

private theorem socle_rep_mem :
    (∏ i : ι, (X i : MvPolynomial ι B) ^ d) ∈ idealOfVars ι B ^ (Fintype.card ι * d) := by
  rw [prod_X_pow]
  by_cases h : (1 : B) = 0
  · simp [h]
  rw [monomial_mem_pow_idealOfVars_iff _ _ h, Finsupp.degree_eq_sum]
  simp

/-- Only the constant term of a polynomial survives multiplication by the socle. -/
theorem mul_socle (f : MvPolynomial ι B) :
    mk d f * socle (ι := ι) (B := B) d = algebraMap B _ (constantCoeff f) * socle d := by
  have h : f - C (constantCoeff f) ∈ idealOfVars ι B ^ 1 := by
    rw [mem_pow_idealOfVars_iff']
    intro m hm
    have hz : m = 0 := (Finsupp.degree_eq_zero_iff _).mp (by omega)
    simp [hz, constantCoeff_eq]
  have ht := Ideal.mul_mem_mul h (socle_rep_mem (ι := ι) (B := B) d)
  rw [← pow_add, Nat.add_comm 1] at ht
  have hv := high_degree_vanish d ht
  rw [map_mul, map_sub, sub_mul, sub_eq_zero] at hv
  change mk d f * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d) =
    mk d (C (constantCoeff f)) * (∏ i : ι, mk d (X i : MvPolynomial ι B) ^ d)
  simpa only [map_prod, map_pow] using hv

end Residue.JetRing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueSocle

/-!
# Jacobian determinant on truncated parameter jets

In characteristic `p`, a linear coordinate change multiplies the top monomial
in variables killed by `q = p^u` by its determinant to the power `q - 1`.
This is the parameter-coordinate calculation used when extracting a complete
intersection residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Matrix
open scoped Matrix

variable {F R ι : Type*} [Field F] [CommRing R] [Algebra F R]
  [Fintype ι] [DecidableEq ι]

private def linearRows (A : Matrix ι ι F) (x : ι → R) (i : ι) : R :=
  ∑ j, algebraMap F R (A i j) * x j

omit [DecidableEq ι] in
private theorem linearRows_mul (A B : Matrix ι ι F) (x : ι → R) :
    linearRows (A * B) x = linearRows A (linearRows B x) := by
  funext i
  simp only [linearRows, Matrix.mul_apply, map_sum, map_mul, Finset.sum_mul, Finset.mul_sum,
    mul_assoc]
  exact Finset.sum_comm

private theorem nilpotent_shear (d : ℕ) (x y c : R) (hy : y ^ (d + 1) = 0) :
    (x + c * y) ^ d * y ^ d = x ^ d * y ^ d := by
  obtain ⟨b, hb⟩ := sub_dvd_pow_sub_pow (x + c * y) x d
  rw [add_sub_cancel_left] at hb
  rw [← sub_eq_zero, ← sub_mul, hb, show c * y * b * y ^ d = c * b * y ^ (d+1) by ring,
    hy, mul_zero]

/-- The top monomial of the `q`-truncated coordinate ring transforms by `det(A)^(q-1)`.
The target may be any commutative algebra with the specified nilpotent coordinates. -/
theorem socle_determinant (p u : ℕ) [ExpChar R p] (A : Matrix ι ι F)
    (x : ι → R) (hx : ∀ i, x i ^ p ^ u = 0) :
    (∏ i, (∑ j, algebraMap F R (A i j) * x j) ^ (p ^ u - 1)) =
      algebraMap F R (A.det ^ (p ^ u - 1)) * ∏ i, x i ^ (p ^ u - 1) := by
  let d := p ^ u - 1
  have hq : d + 1 = p ^ u := Nat.sub_add_cancel (expChar_pow_pos R p u)
  let P := fun B : Matrix ι ι F ↦ ∀ (y : ι → R), (∀ i, y i ^ p ^ u = 0) →
    (∏ i, (linearRows B y i) ^ d) = algebraMap F R (B.det ^ d) * ∏ i, y i ^ d
  refine Matrix.diagonal_transvection_induction P A ?_ ?_ ?_ x hx
  · intro D _ y _
    have hd (i : ι) : linearRows (diagonal D) y i = algebraMap F R (D i) * y i := by
      simp [linearRows, diagonal_apply, apply_ite, ite_mul]
    simp only [hd, mul_pow, Finset.prod_mul_distrib, Matrix.det_diagonal, map_pow, map_prod,
      Finset.prod_pow]
  · intro t y hy
    have hrow (i : ι) : linearRows t.toMatrix y i =
        if i = t.i then y i + algebraMap F R t.c * y t.j else y i := by
      by_cases hi : i = t.i
      · subst i
        simp [linearRows, TransvectionStruct.toMatrix, transvection, single_apply, one_apply,
          add_mul, Finset.sum_add_distrib]
        rw [Finset.sum_eq_single t.j]
        · simp
        · intro j _ hj
          simp [Ne.symm hj]
        · simp
      · simp [linearRows, TransvectionStruct.toMatrix, transvection, one_apply, hi, Ne.symm hi,
          apply_ite, ite_mul]
    rw [t.det, one_pow, map_one, one_mul]
    let S : Finset ι := Finset.univ.erase t.i
    have hj : t.j ∈ S := Finset.mem_erase.mpr ⟨t.hij.symm, Finset.mem_univ _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ t.i),
      ← Finset.mul_prod_erase _ (fun i ↦ y i ^ d) (Finset.mem_univ t.i), hrow t.i, ite_eq_left rfl]
    have rest : (∏ i ∈ S, (linearRows t.toMatrix y i) ^ d) = ∏ i ∈ S, y i ^ d := by
      apply Finset.prod_congr rfl
      intro i hi
      rw [hrow, ite_eq_right (Finset.mem_erase.mp hi).1]
    rw [rest, ← Finset.mul_prod_erase S (fun i ↦ y i ^ d) hj, ← mul_assoc, ← mul_assoc,
      nilpotent_shear d _ _ _ (hq ▸ hy t.j)]
  · intro A B hA hB y hy
    have hb (i : ι) : linearRows B y i ^ p ^ u = 0 := by
      change iterateFrobenius R p u (∑ j, algebraMap F R (B i j) * y j) = 0
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      change (algebraMap F R (B i j) * y j) ^ p ^ u = 0
      rw [mul_pow, hy j, mul_zero]
    dsimp only [P] at *
    rw [linearRows_mul, hA _ hb, hB _ hy, Matrix.det_mul, mul_pow, map_mul, mul_assoc]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveParameterCoefficients

/-!
# Separating the deformation parameter from the curve equations

The equations in the manuscript are polynomials in `(X,t)`; the eliminant
uses polynomials in `X` over `E[t]`. The change of representation preserves
evaluation and partial derivatives in the parameter coordinates. Both the
coefficient degrees in `t` and the total `X`-degree remain bounded by the
original total degree.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {E σ : Type*} [Field E]

private theorem param_monomial (m : Option σ →₀ ℕ) (a : E) :
    optionEquivRight E σ (monomial m a) =
      monomial m.some (Polynomial.monomial (m none) a) := by
  rw [optionEquivRight_apply, aeval_monomial, Finsupp.prod_option_index]
  · rw [monomial_eq, ← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [Option.elim_none, Option.elim_some, MvPolynomial.algebraMap_apply, Polynomial.algebraMap_eq,
      map_mul, map_pow, mul_assoc]
  · simp
  · intros; rw [pow_add]

private theorem transposed_coeff (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) (n : ℕ) :
    ((optionEquivRight E σ f).coeff m).coeff n = ((optionEquivLeft E σ f).coeff n).coeff m := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial j a =>
    rw [param_monomial, optionEquivLeft_monomial]
    by_cases h : j.some = m <;> by_cases h' : j none = n <;>
      simp [coeff_monomial, Polynomial.coeff_monomial, h, h']
  | add p q hp hq => simp only [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, Polynomial.coeff_add, hp, hq]

/-- A coefficient polynomial in the deformation parameter has degree bounded
by the total degree of the original equation. -/
theorem parameter_coeff_natDegree_le (f : MvPolynomial (Option σ) E) (m : σ →₀ ℕ) :
    ((optionEquivRight E σ f).coeff m).natDegree ≤ f.totalDegree := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro n hn
  have h : (optionEquivLeft E σ f).natDegree < n := by
    rw [natDegree_optionEquivLeft]
    exact (degreeOf_le_totalDegree _ _).trans_lt hn
  rw [transposed_coeff, Polynomial.coeff_eq_zero_of_natDegree_lt h]
  rfl

/-- Viewing the deformation parameter as a scalar cannot increase total
degree in the remaining variables. -/
theorem parameter_totalDegree_le (f : MvPolynomial (Option σ) E) :
    (optionEquivRight E σ f).totalDegree ≤ f.totalDegree := by
  classical
  rw [totalDegree, Finset.sup_le_iff]
  intro m hm
  have h := (mem_support_iff.mp hm : (optionEquivRight E σ f).coeff m ≠ 0)
  let p := (optionEquivRight E σ f).coeff m
  have hn : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr h
  rw [transposed_coeff] at hn
  exact (le_totalDegree (mem_support_iff.mpr hn)).trans (totalDegree_coeff_optionEquivLeft_le E σ f _)

/-- Partial differentiation in a coordinate commutes with moving the
deformation parameter to the coefficient ring. -/
theorem parameter_pderiv (f : MvPolynomial (Option σ) E) (j : σ) :
    pderiv j (optionEquivRight E σ f) = optionEquivRight E σ (pderiv (some j) f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, pderiv_C, map_zero]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, pderiv_mul, pderiv_mul, map_add, map_mul, map_mul, hp]
    congr 2
    cases i with
    | none => simp [pderiv_X]
    | some i =>
      by_cases e : i = j <;> simp [pderiv_X, e]

/-- The two representations agree under every field specialization, including
at values where the chosen chart denominator vanishes. -/
theorem eval_parameter_coefficients {L : Type*} [Field L] (φ : Polynomial E →+* L)
    (x : σ → L) (f : MvPolynomial (Option σ) E) :
    eval₂ φ x (optionEquivRight E σ f) =
      eval₂ (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp only [optionEquivRight_C, eval₂_C, RingHom.comp_apply]
  | add p q hp hq => simp only [map_add, eval₂_add, hp, hq]
  | mul_X p i hp =>
    cases i <;> simp only [map_mul, eval₂_mul, optionEquivRight_X_none,
      optionEquivRight_X_some, eval₂_C, eval₂_X, hp, Option.elim_some, Option.elim_none]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DecisionTests

/-! # Prenex algebraic tests with unrestricted Boolean combinations

Each quantifier block binds one tuple over the entire coefficient field.
An atomic test evaluates a division-free circuit at a point and asks whether
the result is zero. Size counts its distinct inputs, including constants, and
its binary gates. Only the largest individual test size enters the bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- List the inputs read directly by a reference, omitting internal gates. -/
def inputOf {s : ℕ} : Ref K I s → List (I ⊕ K)
  | .var i => [.inl i]
  | .const k => [.inr k]
  | .gate _ => []

/-- All input occurrences in the two operand slots of every binary gate. -/
def programInputs : {s : ℕ} → Program K I s → List (I ⊕ K)
  | _, .nil => []
  | _, .snoc p _ a b => programInputs p ++ inputOf a ++ inputOf b

/-- Binary gates plus distinct scalar and variable input nodes of an atomic test. -/
noncomputable def testSize {s : ℕ} (c : Circuit K I s) : ℕ :=
  s + (programInputs c.program ++ inputOf c.output).toFinset.card

omit [Field K] in
private theorem inputOf_subst {s : ℕ} (r : Ref K I s) (φ : Projection K I J) :
    inputOf (r.subst φ id) = (inputOf r).map (Sum.elim φ Sum.inr) := by
  cases r with
  | var i => cases hi : φ i <;> simp [Ref.subst, inputOf, hi]
  | const | gate => rfl

omit [Field K] in
private theorem programInputs_subst {s : ℕ} (p : Program K I s) (φ : Projection K I J) :
    programInputs (p.subst φ id) = (programInputs p).map (Sum.elim φ Sum.inr) := by
  induction p with
  | nil => rfl
  | snoc p op a b ih => simp [Program.subst, programInputs, ih, inputOf_subst]

omit [Field K] in
/-- Substituting variables or constants can only identify input nodes. -/
theorem testSize_subst_le {s : ℕ} (c : Circuit K I s) (φ : Projection K I J) :
    testSize (c.subst φ id) ≤ testSize c := by
  classical
  simp only [testSize, Circuit.subst, programInputs_subst, inputOf_subst, ← List.map_append,
    Nat.add_le_add_iff_left]
  have hmap (l : List (I ⊕ K)) :
      (l.map (Sum.elim φ Sum.inr)).toFinset = l.toFinset.image (Sum.elim φ Sum.inr) := by
    ext i
    simp
  rw [hmap]
  exact Finset.card_image_le

/-- Finite Boolean combinations of circuit zero tests. No bound is imposed on
the number of occurrences of atomic tests. -/
inductive BooleanTests (K : Type u) (I : Type) where
  | zero {s : ℕ} (c : Circuit K I s)
  | neg (a : BooleanTests K I)
  | conj (a b : BooleanTests K I)
  | disj (a b : BooleanTests K I)

/-- Truth of a Boolean combination at an assignment of its free coordinates. -/
def BooleanTests.Holds : BooleanTests K I → (I → K) → Prop
  | .zero c, x => c.eval id x = 0
  | .neg a, x => ¬ a.Holds x
  | .conj a b, x => a.Holds x ∧ b.Holds x
  | .disj a b, x => a.Holds x ∨ b.Holds x

/-- The largest individual circuit size. -/
noncomputable def BooleanTests.maxTest : BooleanTests K I → ℕ
  | .zero c => testSize c
  | .neg a => a.maxTest
  | .conj a b | .disj a b => max a.maxTest b.maxTest

/-- Substitution of the free variables inside the atomic test circuits. -/
def BooleanTests.pull (φ : Projection K I J) : BooleanTests K I → BooleanTests K J
  | .zero c => .zero (c.subst φ id)
  | .neg a => .neg (a.pull φ)
  | .conj a b => .conj (a.pull φ) (b.pull φ)
  | .disj a b => .disj (a.pull φ) (b.pull φ)

/-- The pulled-back Boolean combination describes the set-theoretic inverse image. -/
theorem BooleanTests.holds_pull (a : BooleanTests K I) (φ : Projection K I J) (x : J → K) :
    (a.pull φ).Holds x ↔ a.Holds (fun i => (φ i).elim x id) := by
  induction a with
  | zero c => simp only [pull, Holds, Circuit.eval_subst, Function.comp_id]
  | neg a ih => exact not_congr ih
  | conj a b ih ih' => exact and_congr ih ih'
  | disj a b ih ih' => exact or_congr ih ih'

omit [Field K] in
/-- A pullback cannot increase the maximum atomic cost. -/
theorem BooleanTests.maxTest_pull_le (a : BooleanTests K I) (φ : Projection K I J) :
    (a.pull φ).maxTest ≤ a.maxTest := by
  induction a with
  | zero c => exact testSize_subst_le c φ
  | neg a ih => exact ih
  | conj a b ih ih' | disj a b ih ih' => exact max_le_max ih ih'

/-- A prenex prefix followed by a finite Boolean combination of tests. -/
inductive Prenex (K : Type u) : Type → Type (max u 1) where
  | body {I : Type} (tests : BooleanTests K I) : Prenex K I
  | ex {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I
  | all {I : Type} (a : ℕ) (next : Prenex K (I ⊕ Fin a)) : Prenex K I

/-- Semantics of a formula with tuple quantification over the full field. -/
def Prenex.Holds : {I : Type} → Prenex K I → (I → K) → Prop
  | _, .body a, x => a.Holds x
  | _, .ex a f, x => ∃ t : Fin a → K, f.Holds (Sum.elim x t)
  | _, .all a f, x => ∀ t : Fin a → K, f.Holds (Sum.elim x t)

/-- Number of tuple quantifiers in the prefix. -/
def Prenex.blocks : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex _ f | _, .all _ f => f.blocks + 1

/-- Total number of bound field variables. -/
def Prenex.boundVars : {I : Type} → Prenex K I → ℕ
  | _, .body _ => 0
  | _, .ex a f | _, .all a f => a + f.boundVars

/-- Maximum size of an individual atomic test in the Boolean matrix. -/
noncomputable def Prenex.maxTest : {I : Type} → Prenex K I → ℕ
  | _, .body a => a.maxTest
  | _, .ex _ f | _, .all _ f => f.maxTest

/-- Complement a formula by dualizing its quantifiers and negating the matrix. -/
def Prenex.dual : {I : Type} → Prenex K I → Prenex K I
  | _, .body a => .body (.neg a)
  | _, .ex a f => .all a f.dual
  | _, .all a f => .ex a f.dual

/-- Dualization complements the defined set. -/
theorem Prenex.holds_dual (f : Prenex K I) (x : I → K) : f.dual.Holds x ↔ ¬ f.Holds x := by
  induction f with
  | body a => rfl
  | ex a f ih => simp only [dual, Holds, ih, not_exists]
  | all a f ih => simp only [dual, Holds, ih, not_forall]

omit [Field K] in
/-- The three resources monitored in Section 15 are preserved by negation. -/
theorem Prenex.resources_dual (f : Prenex K I) :
    f.dual.blocks = f.blocks ∧ f.dual.boundVars = f.boundVars ∧ f.dual.maxTest = f.maxTest := by
  induction f with
  | body => exact ⟨rfl, rfl, rfl⟩
  | ex a f ih | all a f ih => simp [dual, blocks, boundVars, maxTest, ih.1, ih.2.1, ih.2.2]

/-- Pull back only the free coordinates, preserving each tuple of quantified variables. -/
def Prenex.pull : {I J : Type} → Prenex K I → Projection K I J → Prenex K J
  | _, _, .body a, φ => .body (a.pull φ)
  | _, _, .ex a f, φ => .ex a (f.pull φ.withWitness)
  | _, _, .all a f, φ => .all a (f.pull φ.withWitness)

omit [Field K] in
private theorem assignment_withWitness {a : ℕ} (φ : Projection K I J) (x : J → K) (t : Fin a → K) :
    (fun i => (φ.withWitness i).elim (Sum.elim x t) id) =
      Sum.elim (fun i => (φ i).elim x id) t := by
  funext i
  rcases i with i | j
  · cases h : φ i <;> simp [Projection.withWitness, h]
  · rfl

/-- Prenex formulas commute with arbitrary variable-or-scalar pullbacks. -/
theorem Prenex.holds_pull (f : Prenex K I) (φ : Projection K I J) (x : J → K) :
    (f.pull φ).Holds x ↔ f.Holds (fun i => (φ i).elim x id) := by
  induction f generalizing J with
  | body a => exact a.holds_pull φ x
  | ex a f ih => simp only [pull, Holds, ih, assignment_withWitness]
  | all a f ih => simp only [pull, Holds, ih, assignment_withWitness]

omit [Field K] in
/-- Pullback retains the prefix and its variable count and cannot increase atomic cost. -/
theorem Prenex.resources_pull (f : Prenex K I) (φ : Projection K I J) :
    (f.pull φ).blocks = f.blocks ∧ (f.pull φ).boundVars = f.boundVars ∧
      (f.pull φ).maxTest ≤ f.maxTest := by
  induction f generalizing J with
  | body a => exact ⟨rfl, rfl, a.maxTest_pull_le φ⟩
  | ex a f ih | all a f ih =>
    obtain ⟨h₁, h₂, h₃⟩ := ih φ.withWitness
    simp only [pull, blocks, boundVars, maxTest, h₁, h₂, h₃, and_self]

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchPoleBidegree

/-! # Separate degree bounds for determinant eliminants

A matrix entry has bounded degree in the slice value and in the parameter, separately.
Swapping the two polynomial variables reduces both determinant estimates to the same
univariate estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial

/-- Swapping the two variables interchanges the two coefficient indices. -/
theorem swap_coeff_coeff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (i j : ℕ) :
    ((Bivariate.swap p).coeff i).coeff j = (p.coeff j).coeff i := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial m a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb => simpa [map_add, coeff_add] using congrArg₂ (· + ·) ha hb
    | monomial n a =>
      rw [Bivariate.swap_monomial_monomial]
      by_cases hm : m = j <;> by_cases hn : n = i <;> simp [coeff_monomial, hm, hn]

/-- Coefficient degree bounds are outer degree bounds after exchanging the variables. -/
theorem swap_degree_le_iff {K : Type*} [CommSemiring K] (p : Polynomial (Polynomial K)) (d : ℕ) :
    (Bivariate.swap p).natDegree ≤ d ↔ ∀ j, (p.coeff j).natDegree ≤ d := by
  simp only [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h j i hi
    rw [← swap_coeff_coeff, h i hi, coeff_zero]
  · intro h i hi
    ext j
    rw [swap_coeff_coeff, h j i hi, coeff_zero]

/-- The outer degree of a determinant is bounded by the matrix order times the entry bound. -/
theorem natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial K)) (h : ∀ i j, (M i j).natDegree ≤ d) :
    M.det.natDegree ≤ r * d := by
  rw [Matrix.det_apply]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ _
  apply (Polynomial.natDegree_smul_le _ _).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ h (σ i) i)

/-- The parameter degrees of the determinant coefficients have the same bound. -/
theorem coeff_natDegree_det_le {K : Type*} [CommRing K] {r d : ℕ}
    (M : Matrix (Fin r) (Fin r) (Polynomial (Polynomial K)))
    (h : ∀ i j k, ((M i j).coeff k).natDegree ≤ d) (k : ℕ) :
    (M.det.coeff k).natDegree ≤ r * d := by
  apply (swap_degree_le_iff _ _).mp _ k
  rw [show Bivariate.swap M.det = (M.map Bivariate.swap).det from
    Bivariate.swap.toRingHom.map_det M]
  apply natDegree_det_le
  exact fun i j ↦ (swap_degree_le_iff _ _).mpr (h i j)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchPoleRatio

/-! # Equations for the values of a rational function on a finite fiber

To bound poles in §10.2, the elimination pencil for a rational function must discard
all points where the denominator vanishes. The first extra coordinate is its inverse.
The coefficient variable `W` records the value of the function, leaving the parameter
`t` in the ground ring `Polynomial K`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K E I : Type*} [Field K] [Field E] {h : ℕ}

/-- Insert the inverse coordinate at position zero and view coefficients as constant in W. -/
noncomputable def ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K)) :=
  map Polynomial.C (rename Fin.succ p)

/-- Equations for the graph of `A/B` on the part of the fiber where `B` is nonzero. -/
noncomputable def ratioSystem (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) :
    I ⊕ Bool → MvPolynomial (Fin (h+1)) (Polynomial (Polynomial K))
  | .inl i => ratioLift (g i)
  | .inr false => X 0 * ratioLift B - 1
  | .inr true => C Polynomial.X * ratioLift B - ratioLift A

private theorem eval_ratioLift (φ : Polynomial K →+* E) (w : E) (y : Fin (h+1) → E)
    (p : MvPolynomial (Fin h) (Polynomial K)) :
    eval₂ (Polynomial.eval₂RingHom φ w) y (ratioLift p) = eval₂ φ (y ∘ Fin.succ) p := by
  rw [ratioLift, eval₂_map, Polynomial.eval₂RingHom_comp_C, eval₂_rename]

/-- The graph equations admit exactly the ratios at points where the denominator is nonzero. -/
theorem ratioSystem_solution_iff (φ : Polynomial K →+* E) (w : E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K)) :
    (∃ y : Fin (h+1) → E, ∀ i, eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0) ↔
      ∃ x : Fin h → E, (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0 ∧
        w = eval₂ φ x A / eval₂ φ x B := by
  constructor
  · rintro ⟨y, hy⟩
    let x := y ∘ Fin.succ
    have hi : y 0 * eval₂ φ x B = 1 := by
      simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr false)
    have hb : eval₂ φ x B ≠ 0 := fun hz => by simp [hz] at hi
    refine ⟨x, fun i => ?_, hb, (eq_div_iff hb).2 ?_⟩
    · simpa [x, ratioSystem, eval_ratioLift] using hy (.inl i)
    · simpa [x, ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, sub_eq_zero] using hy (.inr true)
  · rintro ⟨x, hg, hb, rfl⟩
    let y := Fin.cons (α := fun _ => E) (eval₂ φ x B)⁻¹ x
    have hxy : y ∘ Fin.succ = x := by ext i; simp [y]
    refine ⟨y, fun i => ?_⟩
    rcases i with i | ( _ | _ )
    · simpa [ratioSystem, eval_ratioLift, hxy] using hg i
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, y, hb]
    · simp [ratioSystem, eval₂_sub, eval₂_mul, eval_ratioLift, hxy, hb]

/-- Only finiteness of the locus where the denominator is nonzero is needed to
control the value image. -/
theorem finite_ratioSystem_parameters_of_domain (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  apply (hfin.image (fun x => eval₂ φ x A / eval₂ φ x B)).subset
  intro w hw
  obtain ⟨x, hx, hB, rfl⟩ := (ratioSystem_solution_iff φ w g A B).mp hw
  exact ⟨x, ⟨hx, hB⟩, rfl⟩

/-- A finite geometric fiber gives finitely many values of the ratio. The denominator
need only be nonzero at the selected point. -/
theorem finite_ratioSystem_parameters (φ : Polynomial K →+* E)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hfin : {x : Fin h → E | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    {w : E | ∃ y : Fin (h+1) → E, ∀ i,
      eval₂ (Polynomial.eval₂RingHom φ w) y (ratioSystem g A B i) = 0}.Finite := by
  exact finite_ratioSystem_parameters_of_domain φ g A B (hfin.subset fun _ h => h.1)

private theorem degree_ratioLift (p : MvPolynomial (Fin h) (Polynomial K)) :
    (ratioLift p).totalDegree ≤ p.totalDegree := by
  refine le_trans ?_ (totalDegree_rename_le Fin.succ p)
  apply Finset.sup_le
  intro m hm
  apply le_totalDegree
  exact support_map_subset Polynomial.C _ hm

/-- Total degree in the fiber coordinates and the inverse coordinate. -/
theorem ratioSystem_totalDegree_le {d : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : B.totalDegree ≤ d) (i : I ⊕ Bool) :
    (ratioSystem g A B i).totalDegree ≤ d+1 := by
  rcases i with i | ( _ | _ )
  · exact (degree_ratioLift _).trans ((hg i).trans (Nat.le_succ d))
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_X, Nat.add_comm]
      exact Nat.add_le_add_right ((degree_ratioLift _).trans hB) _
    · simp
  · apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · apply (totalDegree_mul ..).trans
      rw [totalDegree_C, zero_add]
      exact (degree_ratioLift _).trans (hB.trans (Nat.le_succ d))
    · exact (degree_ratioLift _).trans (hA.trans (Nat.le_succ d))

private theorem coeff_ratioLift (p : MvPolynomial (Fin h) (Polynomial K))
    (m : Fin (h+1) →₀ ℕ) :
    (ratioLift p).coeff m = Polynomial.C ((rename Fin.succ p).coeff m) := by
  rw [ratioLift, coeff_map]

private theorem tdegree_renamed {e : ℕ} (p : MvPolynomial (Fin h) (Polynomial K))
    (hp : ∀ m, (p.coeff m).natDegree ≤ e) (m : Fin (h+1) →₀ ℕ) :
    ((rename Fin.succ p).coeff m).natDegree ≤ e := by
  by_cases hz : (rename Fin.succ p).coeff m = 0
  · simp [hz]
  obtain ⟨u, rfl, _⟩ := coeff_rename_ne_zero Fin.succ p m hz
  rw [coeff_rename_mapDomain _ (Fin.succ_injective h)]
  exact hp u

/-- Every coefficient of the graph equations is at most linear in the value parameter W. -/
theorem ratioSystem_Wdegree_le (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) :
    ((ratioSystem g A B i).coeff m).natDegree ≤ 1 := by
  classical
  rcases i with i | ( _ | _ )
  · simp [ratioSystem, coeff_ratioLift]
  · rw [ratioSystem, coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split <;> simp [coeff_ratioLift]
    · split <;> simp
  · rw [ratioSystem, coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · exact (Polynomial.natDegree_mul_le ..).trans (by simp)
    · simp

/-- Every t-coefficient retains the original t-degree bound, also after introducing W. -/
theorem ratioSystem_tdegree_le {e : ℕ} (g : I → MvPolynomial (Fin h) (Polynomial K))
    (A B : MvPolynomial (Fin h) (Polynomial K)) (hg : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hA : ∀ m, (A.coeff m).natDegree ≤ e) (hB : ∀ m, (B.coeff m).natDegree ≤ e)
    (i : I ⊕ Bool) (m : Fin (h+1) →₀ ℕ) (j : ℕ) :
    (((ratioSystem g A B i).coeff m).coeff j).natDegree ≤ e := by
  classical
  rcases i with i | ( _ | _ )
  · rw [ratioSystem, coeff_ratioLift, Polynomial.coeff_C]
    split
    · exact tdegree_renamed _ (hg i) _
    · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_X_mul', coeff_one]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · rw [coeff_ratioLift, Polynomial.coeff_C]
        split
        · exact tdegree_renamed _ hB _
        · simp
      · simp
    · split
      · rw [Polynomial.coeff_one]
        split <;> simp
      · simp
  · rw [ratioSystem, coeff_sub, Polynomial.coeff_sub, coeff_C_mul, coeff_ratioLift, coeff_ratioLift,
      mul_comm Polynomial.X, Polynomial.coeff_C_mul_X, Polynomial.coeff_C]
    apply (Polynomial.natDegree_sub_le ..).trans (max_le ?_ ?_)
    · split
      · exact tdegree_renamed _ hB _
      · simp
    · split
      · exact tdegree_renamed _ hA _
      · simp

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueJetChange

/-!
# Reparametrizing the top coefficient of a differential jet

At characteristic `p` a jet substitution with zero constant coefficient
transforms the coefficient of degree `p−1` of a differential by the
`p`-th power of the linear coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open Polynomial

variable {K : Type*} [Field K] (p : ℕ) [Fact p.Prime] [CharP K p]

private theorem top_monomial_change (T : K[X]) (hT : T.coeff 0 = 0) (j : ℕ) :
    (T ^ j * T.derivative).coeff (p - 1) =
      if j = p - 1 then (T.coeff 1) ^ p else 0 := by
  have hp := (Fact.out : p.Prime).pos
  have hd : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rcases lt_trichotomy j (p - 1) with hj | rfl | hj
  · rw [ite_eq_right hj.ne]
    have hn : ((j+1 : ℕ) : K) ≠ 0 := by
      intro hj0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos _) (by omega : j+1 < p)
        ((CharP.cast_eq_zero_iff K p _).mp hj0)
    have h := coeff_derivative (T ^ (j+1)) (p-1)
    rw [← Nat.cast_succ, Nat.succ_eq_add_one, hd, CharP.cast_eq_zero K p, mul_zero, derivative_pow, Nat.add_sub_cancel,
      mul_assoc, coeff_C_mul] at h
    exact (mul_eq_zero.mp h).resolve_left hn
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_left rfl, mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
    have hB : (X * B).coeff 1 = B.coeff 0 := by simp
    rw [hB, coeff_zero_eq_eval_zero, eval_mul, eval_pow, ← coeff_zero_eq_eval_zero,
      ← coeff_zero_eq_eval_zero, coeff_derivative, hB]
    simp [← pow_succ, hd]
  · obtain ⟨B, rfl⟩ := X_dvd_iff.mpr hT
    rw [ite_eq_right hj.ne', mul_pow, mul_assoc, coeff_X_pow_mul', ite_eq_right hj.not_ge]

/-- Substituting a local parameter in a differential preserves its top jet coefficient
up to the Frobenius of the Jacobian, even for a nonlinear substitution. -/
theorem top_jet_change (P T : K[X]) (hT : T.coeff 0 = 0) :
    ((P.comp T) * T.derivative).coeff (p - 1) = P.coeff (p-1) * (T.coeff 1)^p := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ => simp [add_mul, hP, hQ]
  | monomial j a =>
    rw [monomial_comp, mul_assoc, coeff_C_mul, top_monomial_change p T hT, coeff_monomial]
    by_cases h : j = p - 1 <;> simp [h]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusion

/-!
# Successively crossing a state wire with fresh equality wires

In §4.2 of *An explicit VNP family requires superpolynomial border circuit
size over every field*, each crossing keeps its orientation and its mode on
the cut. Only the occupation state changes. The two side tables below are
obtained by summing out the old state at each step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP.Crossing

/-- A side receives exactly one terminal from each pair, selected by the
orientation of that crossing. Reversing the two inputs gives the other side. -/
def sideInputs {d q : ℕ} (bits : Fin d → Bool) (x y : Fin d → Fin q) :
    Fin d → Fin q := fun i => if bits i then x i else y i

private def localLeft {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.leftPlus (finProdFinEquiv (j,k)) a i
  else T.rightMinus (finProdFinEquiv (j,k)) a i

private def localRight {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (b : Bool) (a : Fin q) (j : Fin M) (k : Fin t) (i : Fin s) : ℤ :=
  if b then T.rightPlus (finProdFinEquiv (j,k)) a i
  else T.leftMinus (finProdFinEquiv (j,k)) a i

private theorem local_identity {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (x y : Fin q) (i h : Fin s) :
    ∑ b : Bool, ∑ j, ∑ k,
      localLeft T b (if b then x else y) j k i *
      localRight T b (if b then y else x) j k h =
      (if x = y then 1 else 0) * (if i = h then 1 else 0) := by
  have sums (f : Fin (M*t) → ℤ) :
      (∑ j, ∑ k, f (finProdFinEquiv (j,k))) = ∑ u, f u := by
    rw [← Fintype.sum_prod_type']
    exact finProdFinEquiv.sum_comp f
  rw [Fintype.sum_bool]
  simp only [localLeft, localRight, Bool.false_eq_true, ↓reduceIte]
  rw [show (∑ j, ∑ k, T.rightMinus (finProdFinEquiv (j,k)) y i *
    T.leftMinus (finProdFinEquiv (j,k)) x h) =
    ∑ k, T.leftMinus k x h * T.rightMinus k y i by
      simpa only [mul_comm] using sums (fun k => T.rightMinus k y i * T.leftMinus k x h)]
  exact congrArg (fun z => z + _) (sums (fun k => T.leftPlus k x i * T.rightPlus k y h))
    |>.trans (T.identity x y i h)

private theorem weight_contraction {q s M t : ℕ}
    (T : IntegralCrossing q s (M*t) (M*t)) (x y : Fin q) (a e : Fin s → ℤ) :
    ∑ b : Bool, ∑ j, ∑ k,
      (∑ i, a i * localLeft T b (if b then x else y) j k i) *
      (∑ h, e h * localRight T b (if b then y else x) j k h) =
      (if x = y then 1 else 0) * ∑ i, a i * e i := by
  let L b j k i := localLeft T b (if b then x else y) j k i
  let R b j k h := localRight T b (if b then y else x) j k h
  have commute {I J U V W : Type} [Fintype I] [Fintype J] [Fintype U] [Fintype V] [Fintype W]
      (f : I → J → U → V → W → ℤ) :
      (∑ i, ∑ j, ∑ u, ∑ v, ∑ w, f i j u v w) =
      ∑ v, ∑ w, ∑ i, ∑ j, ∑ u, f i j u v w := by
    simpa only [Fintype.sum_prod_type] using
      (Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun (p : I × J × U) (z : V × W) => f p.1 p.2.1 p.2.2 z.1 z.2))
  change (∑ b, ∑ j, ∑ k, (∑ i, a i * L b j k i) * ∑ h, e h * R b j k h) = _
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [commute]
  have aux b j k i h : a i * L b j k i * (e h * R b j k h) =
      (a i * e h) * (L b j k i * R b j k h) := by ring
  simp_rw [aux, ← Finset.mul_sum]
  dsimp only [L,R]
  simp_rw [local_identity]
  by_cases h : x = y <;> simp [h, mul_ite]

/-- Left or right side of an iterated crossing, with all intermediate states
summed internally. The cut exposes one mode per step and one final state. -/
def fusedSide {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (left : Bool) : (d : ℕ) → (Fin d → Bool) → (Fin d → Fin q) →
      (Fin d → Fin M) → Fin (s d) → ℤ
  | 0, _, _, _, _ => 1
  | d+1, b, x, j, k => ∑ i,
      fusedSide steps left d (Fin.tail b) (Fin.tail x) (Fin.tail j) i *
      (if left then localLeft else localRight) (steps d) (b 0) (x 0) (j 0) k i

private theorem sum_cons {A : Type} [Fintype A] {d : ℕ} (f : (Fin (d+1) → A) → ℤ) :
    (∑ w, f w) = ∑ w : Fin d → A, ∑ a, f (Fin.cons a w) := by
  rw [← (Fin.consEquiv (fun _ : Fin (d+1) => A)).sum_comp f, Fintype.sum_prod_type_right]
  rfl

/-- With the vacuum as initial state, the two side tables give an exact
integer decomposition of the product of all equality tensors. There are
`2^d` choices of sides and `M^d * s d` choices of the cut index. -/
theorem fusedSides_identity {q M : ℕ} {s : ℕ → ℕ} (vacuum : s 0 = 1)
    (steps : ∀ d, IntegralCrossing q (s d) (M * s (d+1)) (M * s (d+1)))
    (d : ℕ) (x y : Fin d → Fin q) :
    (∑ b, ∑ j, ∑ k, fusedSide steps true d b (sideInputs b x y) j k *
      fusedSide steps false d b (sideInputs b y x) j k) =
      ∏ i, if x i = y i then 1 else 0 := by
  induction d with
  | zero => simp [fusedSide, vacuum]
  | succ d ih =>
    rw [sum_cons, Fin.prod_univ_succ]
    simp_rw [sum_cons (A := Fin M)]
    have commute (f : Bool → (Fin d → Fin M) → ℤ) :
        (∑ b, ∑ j, f b j) = ∑ j, ∑ b, f b j := Finset.sum_comm
    simp_rw [commute]
    simp only [fusedSide, ↓reduceIte, Bool.false_eq_true, sideInputs,
      Fin.cons_zero, Fin.tail_def, Fin.cons_succ]
    simp_rw [weight_contraction]
    rw [← ih (fun i => x i.succ) (fun i => y i.succ), Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    rw [Finset.mul_sum]
    rfl

/-- The local factor at a single vertex on one side. In the reverse cut the
old left state is paired with the new right terminal. -/
def sideFactor {q s M t : ℕ} (T : IntegralCrossing q s (M*t) (M*t))
    (left b : Bool) (x : Fin q) (j : Fin M) (i : Fin s) (k : Fin t) : ℤ :=
  (if left then localLeft else localRight) T b x j k i

/-- Open the local contraction as a single guess of the intermediate states,
followed by a product of independent single-crossing factors. States are in
order of increasing energy budget. The corresponding terminal indices occur
in reverse order because a new pair is added at the head. -/
theorem fusedSide_paths {q M : ℕ} {s : ℕ → ℕ}
    (steps : ∀ t, IntegralCrossing q (s t) (M * s (t+1)) (M * s (t+1)))
    (left : Bool) (d : ℕ) (b : Fin d → Bool) (x : Fin d → Fin q) (j : Fin d → Fin M)
    (k : Fin (s d)) :
    fusedSide steps left d b x j k =
      ∑ z : (i : Fin d) → Fin (s i.val), ∏ i : Fin d,
        sideFactor (steps i.val) left (b i.rev) (x i.rev) (j i.rev)
          (z i) (Fin.snoc (α := fun i : Fin (d+1) => Fin (s i.val)) z k i.succ) := by
  induction d with
  | zero => simp [fusedSide]
  | succ d ih =>
    rw [fusedSide, ← (Fin.snocEquiv (fun i : Fin (d+1) => Fin (s i.val))).sum_comp,
      Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro old _
    rw [ih, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro z _
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last,
      Fin.rev_last, Fin.succ_last, Fin.rev_castSucc, Fin.tail_def]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (sideFactor (steps i.val) left (b i.rev.succ) (x i.rev.succ)
      (j i.rev.succ) (z i)) (Fin.snoc_castSucc (α := fun t : Fin (d+2) => Fin (s t.val)) k
        (fun t => Fin.snoc (α := fun t : Fin (d+1) => Fin (s t.val)) z old t) i.succ).symm

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionEnergy

/-!
# The least energy budget of a fresh wire

Section 4.2 chooses the first positive `H` with `Q(H) > 2H · 2^m`.
Taking logarithms at this budget and at its predecessor gives the exact
leading constant even though the least budget need not be a smooth function.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter VPVNP.Crossing
open scoped Topology

/-- The manuscript's count uses half-integral energies. -/
abbrev stateCountAt (H : ℕ) : ℕ := cutoffCount (2*H)

/-- Growth constant in the manuscript's original, undoubled energy units. -/
noncomputable def countExponent : ℝ := stateExponent * Real.sqrt 2

/-- Equation (4.1), in base two and the original energy units. -/
theorem stateCountAt_limit :
    Tendsto (fun H : ℕ => Real.logb 2 (stateCountAt H) / Real.sqrt H)
      atTop (𝓝 countExponent) := by
  have hh : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
    tendsto_atTop_mono (fun n => by omega : ∀ n : ℕ, n ≤ 2*n) tendsto_id
  apply ((cutoffCount_limit.comp hh).mul_const (Real.sqrt 2)).congr fun n => ?_
  simp only [Function.comp_apply, Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2)]
  unfold stateCountAt
  field_simp

/-- The constant in the state-count asymptotic is strictly positive. -/
theorem countExponent_pos : 0 < countExponent := mul_pos stateExponent_pos (by positivity)

private theorem logb_over_sqrt :
    Tendsto (fun n : ℕ => Real.logb 2 n / Real.sqrt n) atTop (𝓝 0) := by
  have h := ((isLittleO_log_rpow_atTop (show (0:ℝ) < 1/2 by norm_num)).tendsto_div_nhds_zero.comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2)
  rw [zero_div] at h
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, Real.logb, Real.sqrt_eq_rpow]
  ring

private noncomputable def netBits (H : ℕ) : ℝ :=
  Real.logb 2 (stateCountAt H) - Real.logb 2 (2*(H:ℝ))

private theorem netBits_rate :
    Tendsto (fun H : ℕ => netBits H / Real.sqrt H) atTop (𝓝 countExponent) := by
  have hinv : Tendsto (fun n : ℕ => (1:ℝ) / Real.sqrt n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have lim := stateCountAt_limit.sub (hinv.add logb_over_sqrt)
  simp only [zero_add, sub_zero] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with H hH
  have hpos : (H:ℝ) ≠ 0 := by positivity
  simp only [netBits, Real.logb_mul (by norm_num : (2:ℝ) ≠ 0) hpos, Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2),
    sub_div, add_div]

private theorem log_cost (H m : ℕ) (hH : 0 < H) :
    Real.logb 2 ((2*H*2^m : ℕ) : ℝ) = Real.logb 2 (2*(H:ℝ)) + m := by
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul, Nat.cast_ofNat,
    Real.logb_mul (by positivity) (by positivity), Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]

private theorem budget_iff (H m : ℕ) (hH : 0 < H) :
    2*H*2^m < stateCountAt H ↔ (m:ℝ) < netBits H := by
  rw [netBits, lt_sub_iff_add_lt, add_comm, ← log_cost H m hH]
  have h₁ : (0:ℝ) < ((2*H*2^m:ℕ):ℝ) := by positivity
  have h₂ : (0:ℝ) < (stateCountAt H:ℝ) := by exact_mod_cast cutoffCount_pos _
  constructor
  · intro h
    exact Real.logb_lt_logb (by norm_num) h₁ (by exact_mod_cast h)
  · intro h
    by_contra! h'
    exact h.not_ge (Real.logb_le_logb_of_le (by norm_num) h₂ (by exact_mod_cast h'))

private theorem exists_budget (m : ℕ) :
    ∃ H : ℕ, 0 < H ∧ 2*H*2^m < stateCountAt H := by
  have lim := netBits_rate.pos_mul_atTop countExponent_pos
    (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  obtain ⟨H,hH,h⟩ := ((eventually_gt_atTop (0:ℕ)).and (lim.eventually_gt_atTop (m:ℝ))).exists
  have hs : Real.sqrt (H:ℝ) ≠ 0 := (Real.sqrt_pos.mpr (by exact_mod_cast hH)).ne'
  exact ⟨H,hH,(budget_iff H m hH).2 (by simpa only [div_mul_cancel₀ _ hs, Function.comp_apply] using h)⟩

/-- Least positive energy cutoff allowing a fresh `m`-bit wire to cross. -/
noncomputable def leastEnergy (m : ℕ) : ℕ := Nat.find (exists_budget m)

/-- The selected cutoff admits the integral crossing at every incoming energy. -/
theorem leastEnergy_spec (m : ℕ) :
    0 < leastEnergy m ∧ 2 * leastEnergy m * 2^m < stateCountAt (leastEnergy m) :=
  Nat.find_spec (exists_budget m)

private theorem count_mono : Monotone stateCountAt := by
  intro i j hij
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · apply Finset.range_mono
    omega
  · intros
    positivity

/-- The least budget diverges with the number of bits in the wire. -/
theorem leastEnergy_atTop : Tendsto leastEnergy atTop atTop := by
  apply tendsto_atTop.mpr
  intro b
  filter_upwards [eventually_ge_atTop (stateCountAt b)] with m hm
  by_contra! h
  obtain ⟨hp, hc⟩ := leastEnergy_spec m
  have h1 := count_mono h.le
  have h2 := Nat.lt_two_pow_self (n := m)
  have h3 : 2^m ≤ 2 * leastEnergy m * 2^m := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Adjacent budgets sandwich the wire bits between two copies of the same
state-count asymptotic. Equivalently `H ∼ (m / c)^2`. -/
theorem leastEnergy_sqrt_rate :
    Tendsto (fun m : ℕ => Real.sqrt (leastEnergy m) / m) atTop (𝓝 countExponent⁻¹) := by
  have predTop := (tendsto_sub_atTop_nat 1).comp leastEnergy_atTop
  have hre : Tendsto (fun m : ℕ => (1:ℝ) / (leastEnergy m : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop)
  have hratio : Tendsto (fun m : ℕ =>
      Real.sqrt ((leastEnergy m - 1 : ℕ):ℝ) / Real.sqrt (leastEnergy m)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1:ℝ))).sub hre
    simp only [sub_zero] at h
    have hs := h.sqrt
    rw [Real.sqrt_one] at hs
    apply hs.congr fun n => ?_
    have hn := (leastEnergy_spec n).1
    rw [← Real.sqrt_div (Nat.cast_nonneg _), Nat.cast_sub hn, Nat.cast_one]
    congr 1
    have hn' : (leastEnergy n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hu := netBits_rate.comp leastEnergy_atTop
  have hl := (netBits_rate.comp predTop).mul hratio
  rw [mul_one] at hl
  have sandwich : Tendsto (fun m : ℕ => m / Real.sqrt (leastEnergy m)) atTop (𝓝 countExponent) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    · filter_upwards [leastEnergy_atTop.eventually_ge_atTop 2] with m hm
      have hn : 0 < leastEnergy m - 1 := by omega
      have no := Nat.find_min (exists_budget m) (show leastEnergy m - 1 < leastEnergy m by omega)
      have hle : netBits (leastEnergy m - 1) ≤ m :=
        le_of_not_gt (fun h => no ⟨hn, (budget_iff _ _ hn).2 h⟩)
      simp only [Function.comp_apply]
      have hden := (Real.sqrt_pos.mpr (show (0:ℝ) < ((leastEnergy m - 1:ℕ):ℝ) by exact_mod_cast hn)).ne'
      rw [div_mul_div_cancel₀ hden]
      exact div_le_div_of_nonneg_right hle (Real.sqrt_nonneg _)
    · filter_upwards with m
      obtain ⟨hp,hc⟩ := leastEnergy_spec m
      exact div_le_div_of_nonneg_right ((budget_iff _ _ hp).1 hc).le (Real.sqrt_nonneg _)
  simpa only [inv_div] using sandwich.inv₀ countExponent_pos.ne'

end Crossing

end BorderVNP
end Computability
end OAI

end
