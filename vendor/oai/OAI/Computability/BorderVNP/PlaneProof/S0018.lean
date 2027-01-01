module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import OAI.Computability.VPVNP.PerronRelation
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import Mathlib.RingTheory.NoetherNormalization
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.RingTheory.Valuation.LocalSubring
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.VPVNP.SliceGeometry
public import OAI.Computability.VPVNP.EffectiveNullstellensatz
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.FieldTheory.Perfect
public import Mathlib.Algebra.CharP.Algebra
public import Mathlib.Tactic.Ring
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.PowerSeries.Trunc
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LaurentSeries
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.OfFn

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchIncidenceProducts

/-!
# Remainder coefficients for a tuple of roots

Multiply the reductions of the individual root powers, padding every one
to the same denominator exponent. This leaves one coefficient for each
tuple of remainder indices and works at all points of the graph stratum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {h r k : ℕ} {A : Type*} [CommRing A]

/-- A slot of the power reduction of a monomial on `h` roots and one
additional coordinate `w`. Coordinate zero is the exponent of `w`. -/
noncomputable def monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (l : Fin h → Fin (r+1)) : A :=
  w^(u 0).val * ∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)

/-- These coefficient slots commute with every specialization. -/
theorem map_monomialSlot {S : Type*} [CommRing S] (g : A →+* S) (w G : A)
    (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    g (monomialSlot w G f u l) = monomialSlot (g w) (g G) (g ∘ f) u l := by
  simp [monomialSlot, map_rootPowerRow]

/-- The sum of all evaluated slots is the original monomial multiplied by
one common power `G^(h*k)`, independent of the monomial exponents. -/
theorem sum_monomialSlot (w G : A) (f : Fin (r+1) → A) (u : Fin (h+1) → Fin (k+1))
    (a : Fin h → A) (ha : ∀ i, G * (a i)^(r+1) + ∑ l, f l * (a i)^l.val = 0) :
    (∑ l : Fin h → Fin (r+1), monomialSlot w G f u l * ∏ i, (a i)^(l i).val) =
      G^(h*k) * ∏ j, (Fin.cons (α := fun _ => A) w a j)^(u j).val := by
  have hsingle (i : Fin h) :
      (∑ l, (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l) * (a i)^l.val) =
        G^k * (a i)^(u i.succ).val := by
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [sum_rootPowerRow f G (a i) (ha i), mul_pow, ← mul_assoc, ← pow_add,
      Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)]
  let t (i : Fin h) (l : Fin (r+1)) := G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val l * (a i)^l.val
  have hs (l : Fin h → Fin (r+1)) : monomialSlot w G f u l * ∏ i, (a i)^(l i).val =
      w^(u 0).val * ∏ i, t i (l i) := by
    rw [monomialSlot, mul_assoc, ← Finset.prod_mul_distrib]
  simp only [hs, ← Finset.mul_sum, ← Fintype.prod_sum]
  change w^(u 0).val * (∏ i, ∑ l, t i l) = _
  have ht (i : Fin h) : ∑ l, t i l = G^k * (a i)^(u i.succ).val := hsingle i
  simp only [ht, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [← pow_mul, Nat.mul_comm k h]
  ac_rfl

/-- If the defining graph functions are affine-linear, every coefficient slot
has total degree at most `(h+1)*k` in graph coordinates. -/
theorem degree_monomialSlot {I K : Type*} [Field K] (w G : MvPolynomial I K)
    (f : Fin (r+1) → MvPolynomial I K) (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1)
    (hf : ∀ i, (f i).totalDegree ≤ 1) (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) :
    (monomialSlot w G f u l).totalDegree ≤ (h+1)*k := by
  have hp (p : MvPolynomial I K) (b : ℕ) (hp : p.totalDegree ≤ 1) : (p^b).totalDegree ≤ b := by
    exact (totalDegree_pow p b).trans (by simpa using Nat.mul_le_mul_left b hp)
  have hterm (i : Fin h) :
      (G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ k := by
    have he := (totalDegree_mul ..).trans (Nat.add_le_add (hp G (k-(u i.succ).val) hG)
      (degree_rootPowerRow f G 1 hf hG (u i.succ).val (l i)))
    simpa [Nat.sub_add_cancel (Nat.le_of_lt_succ (u i.succ).isLt)] using he
  have hprod : (∏ i, G^(k-(u i.succ).val) * rootPowerRow f G (u i.succ).val (l i)).totalDegree ≤ ∑ _ : Fin h, k := (totalDegree_finsetProd ..).trans (Finset.sum_le_sum fun i _ => hterm i)
  have he := (totalDegree_mul ..).trans (Nat.add_le_add ((hp _ _ hw).trans (Nat.le_of_lt_succ (u 0).isLt)) hprod)
  simpa [monomialSlot, Nat.succ_mul, Nat.add_comm] using he

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchDegreeRational

/-! # Bounded relations for rational parameter functions

In §9.2 the coordinates of the deformed map and its exceptional locus are rational
in the affine parameters with a common denominator. Adjoining one independent scale
makes their numerators and denominator a polynomial cone. Perron's degree bound for
this cone descends to the rational functions by choosing a nonzero scalar slice on
which the relation is still a nonzero polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Infinite K] [Field L] [Algebra K L] {m d : ℕ}

/-- A rational parametrization in `m` variables with `m+1` output coordinates satisfies
a nonzero relation of singly exponential degree. The parameters may be evaluated in any
extension field where the common denominator is nonzero. -/
theorem rational_perron_relation (x : Fin m → L) (g : Fin (m+1) → L)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, g i * aeval x den = aeval x (num i)) :
    ∃ P : MvPolynomial (Fin (m+1)) K, P ≠ 0 ∧
      P.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧ aeval g P = 0 := by
  classical
  let scale (p : MvPolynomial (Fin m) K) : MvPolynomial (Fin (m+1)) K :=
    X 0 * rename Fin.succ p
  let cone : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K := Fin.cons (scale den) (scale ∘ num)
  have hdeg (p : MvPolynomial (Fin m) K) (hp : p.totalDegree ≤ d) : (scale p).totalDegree ≤ d+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le Fin.succ p).trans hp) 1
  obtain ⟨W, hW, hWd, hWzero⟩ := perron_relation cone
    (fun i => Fin.cases (hdeg den hd) (fun j => hdeg (num j) (hn j)) i)
  have hpoint : ∃ y : Fin ((m+1)+1) → K, eval y (W * X 0) ≠ 0 := by
    by_contra! h
    exact mul_ne_zero hW (X_ne_zero 0) (MvPolynomial.funext fun y => by simpa using h y)
  obtain ⟨y, hy⟩ := hpoint
  rw [map_mul, eval_X, mul_ne_zero_iff] at hy
  let k := y 0
  let slice : Fin ((m+1)+1) → MvPolynomial (Fin (m+1)) K :=
    Fin.cons (C k) (fun i => C k * X i)
  let P := aeval slice W
  have hval : aeval (fun i : Fin (m+1) => y i.succ / k) P = eval y W := by
    let ev := aeval (R := K) (fun i : Fin (m+1) => y i.succ / k)
    have he : (fun i => ev (slice i)) = y := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [ev, slice, k]
      · simp [ev, slice, k, mul_comm (y 0), hy.2]
    change ev (aeval slice W) = _
    rw [← AlgHom.comp_apply, comp_aeval, he, aeval_eq_eval]
  have hP : P ≠ 0 := by
    intro h
    exact hy.1 (by rwa [h, map_zero, eq_comm] at hval)
  have hPd : P.totalDegree ≤ W.totalDegree := by
    have hs (i) : (slice i).totalDegree ≤ 1 := by
      refine Fin.cases (by simp [slice]) (fun j => ?_) i
      exact (totalDegree_mul ..).trans (by simp)
    simpa only [P, mul_one, one_mul] using substitute_degree slice hs W
  let k' := algebraMap K L k
  let arg : Fin (m+1) → L := Fin.cons (k' / aeval x den) x
  have hscale (p : MvPolynomial (Fin m) K) :
      aeval arg (scale p) = k' / aeval x den * aeval x p := by
    simp only [scale, map_mul, aeval_X, aeval_rename]
    rfl
  have hs (i : Fin ((m+1)+1)) : aeval g (slice i) = aeval arg (cone i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [slice, cone, hscale, k', hden]
    · simp only [slice, cone, Fin.cons_succ, map_mul, aeval_C, aeval_X, Function.comp_apply,
        hscale, ← hfrac]
      field_simp [hden]
      exact mul_comm _ _
  refine ⟨P, hP, hPd.trans hWd, ?_⟩
  change aeval g (aeval slice W) = 0
  rw [← AlgHom.comp_apply, comp_aeval, funext hs, ← comp_aeval, AlgHom.comp_apply, hWzero, map_zero]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveAffineDimension

/-!
# Dimension at the retained point of a deformation

The local dimension at any closed point of an integral affine variety over
a field equals the dimension of the whole variety. This promotes the local
horizontal component in Proposition 9.2 to an affine curve.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

set_option synthInstance.maxHeartbeats 180000 in
/-- Every closed point of affine space in dimension `n` has height `n`. -/
theorem affineSpace_point_height {K : Type*} [Field K] (n : ℕ)
    (m : Ideal (MvPolynomial (Fin n) K)) [m.IsMaximal] : m.height = n := by
  induction n with
  | zero =>
    have h := Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsPrime.ne_top' (I := m))
    simpa using h
  | succ n ih =>
    let e := (MvPolynomial.finSuccEquiv K n).toRingEquiv
    let Q := m.map e
    have : Q.IsMaximal := Ideal.map_isMaximal_of_equiv e
    let p := Q.under (MvPolynomial (Fin n) K)
    have : p.IsMaximal := Polynomial.isMaximal_comap_C_of_isJacobsonRing Q
    have hm : Q.height = m.height := e.height_map m
    rw [← hm, Polynomial.height_eq_height_add_one p Q, ih p, Nat.cast_succ]

/-- An integral Noether normalization gives both the dimension and the
height of each closed point of the affine domain. -/
theorem dimension_of_normalization {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal]
    (n : ℕ) (g : MvPolynomial (Fin n) K →ₐ[K] A)
    (hinj : Function.Injective g) (hint : g.toRingHom.IsIntegral) :
    (m.height : WithBot ℕ∞) = ringKrullDim A ∧ ringKrullDim A = n := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  let R := MvPolynomial (Fin n) K
  let : Algebra R A := g.toRingHom.toAlgebra
  have : FaithfulSMul R A := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R A := ⟨hint⟩
  have : IsIntegrallyClosed R := inferInstanceAs (IsIntegrallyClosed (MvPolynomial (Fin n) K))
  let p := m.under R
  have : p.IsMaximal := Ideal.isMaximal_under_of_isIntegral_of_isMaximal m
  have hheight : (n : ℕ∞) ≤ m.height := by
    rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown p m, affineSpace_point_height n p]
    exact le_self_add
  have hdim : ringKrullDim A ≤ ringKrullDim R := by
    apply Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R A))
    intro P Q hPQ
    exact Ideal.IsIntegral.under_lt_under (R := R) (I := P.asIdeal) (J := Q.asIdeal) hPQ
  have hR : ringKrullDim R = n := by simp [R]
  rw [hR] at hdim
  have low : (n : WithBot ℕ∞) ≤ m.height := by exact_mod_cast hheight
  have high : (m.height : WithBot ℕ∞) ≤ ringKrullDim A :=
    Ideal.height_le_ringKrullDim_of_ne_top Ideal.IsPrime.ne_top'
  exact ⟨le_antisymm high (hdim.trans low), le_antisymm hdim (low.trans high)⟩

/-- Closed points of an affine domain all have the full Krull dimension.
Noether normalization gives a finite polynomial subring; going down lifts
the full chain at the contracted closed point. -/
theorem affineDomain_point_height {K A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] [Algebra.FiniteType K A] (m : Ideal A) [m.IsMaximal] :
    (m.height : WithBot ℕ∞) = ringKrullDim A := by
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K A
  exact (dimension_of_normalization m n g hinj hint).1

/-- A finite isolated special fiber and the expected local dimension give an
affine curve through the retained point, with a dominant parameter. -/
theorem exists_affine_curve {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] (eqns : Finset A) (t : A) (m : Ideal A) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set A) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set A)).minimalPrimes, P < m ∧ ringKrullDim (A ⧸ P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk P t)) := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  obtain ⟨P, hP, hPm, htP, hheight⟩ := exists_horizontal_component eqns t m isolated dimension
  have : P.IsPrime := hP.isPrime
  let pt := m.map (Ideal.Quotient.mk P)
  have : pt.IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le
    Ideal.Quotient.mk_surjective (by simpa using hPm.le)
  refine ⟨P, hP, hPm, ?_, parameter_dominant _ (mt Ideal.Quotient.eq_zero_iff_mem.mp htP)
    pt Ideal.IsPrime.ne_top' ?_⟩
  · rw [← affineDomain_point_height (K := K) pt]
    change (m.map (Ideal.Quotient.mk P)).height = (1 : WithBot ℕ∞)
    rw [hheight, WithBot.coe_one]
  · apply Ideal.mem_map_of_mem
    have le : Ideal.span ({t} : Set A) ≤ m := le_sup_right.trans isolated.le
    exact le (Ideal.subset_span (Set.mem_singleton t))

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurvePlace

/-!
# Simultaneous specialization of all output coefficients

For a polynomial table over an infinite field, membership in its affine image
closure is equivalent to simultaneous specialization in one valuation ring of
the field of rational functions in the parameters. The valuation is allowed to
have arbitrary rank. Section 9.2 additionally needs a one-dimensional branch
of bounded degree for the residue algorithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A point satisfying all relations on a subring of a field has a valuation
ring in that field taking its vanishing ideal into the maximal ideal. -/
theorem valuationRing_of_kernel_le {R K L : Type*} [CommRing R] [Field K] [Field L]
    (f : R →+* L) (g : R →+* K) (h : RingHom.ker f ≤ RingHom.ker g) :
    ∃ V : ValuationSubring L, f.range ≤ V.toSubring ∧
      ∀ r : R, g r = 0 → f r ∈ V.nonunits := by
  let specialization : f.range →+* K :=
    (Ideal.Quotient.lift (RingHom.ker f) g (fun r hr => h hr)).comp
      f.quotientKerEquivRange.symm.toRingHom
  have apply_specialization (r : R) : specialization (f.rangeRestrict r) = g r := by
    change (Ideal.Quotient.lift (RingHom.ker f) g (fun _ hr => h hr))
      (f.quotientKerEquivRange.symm (f.rangeRestrict r)) = g r
    have he : f.quotientKerEquivRange (Ideal.Quotient.mk (RingHom.ker f) r) = f.rangeRestrict r :=
      rfl
    rw [← he, RingEquiv.symm_apply_apply]
    rfl
  obtain ⟨V, hV, hm⟩ := Ideal.image_subset_nonunits_valuationSubring
    (RingHom.ker specialization) (RingHom.ker_ne_top specialization)
  refine ⟨V, hV, fun r hr => hm ⟨f.rangeRestrict r, ?_, rfl⟩⟩
  exact (apply_specialization r).trans hr

/-- Generic parameters in their rational function field. -/
abbrev ParameterField (σ K : Type*) [Field K] := FractionRing (MvPolynomial σ K)

/-- Inclusion of the polynomial table entries into the parameter field. -/
noncomputable def genericTable {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K) :
    MvPolynomial ι K →+* ParameterField σ K :=
  (algebraMap _ _).comp (eval₂Hom C Y)

private theorem eval_table {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (a : σ → K) (q : MvPolynomial ι K) :
    eval a (eval₂Hom C Y q) = eval (fun i => eval a (Y i)) q := by
  change eval a (eval₂ C Y q) = _
  rw [eval_eval₂]
  have h : (eval a).comp C = RingHom.id K := by ext; simp
  rw [h, eval₂_id]

/-- The valuative characterization of polynomial image closure. All polynomials
in the outputs are regular at the same place, with the residue given by their
evaluation at the prescribed coefficient vector. -/
theorem mem_imageClosure_iff_valuation {σ ι K : Type*} [Field K] [Infinite K]
    (Y : ι → MvPolynomial σ K) (c : ι → K) :
    c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i))) ↔
      ∃ V : ValuationSubring (ParameterField σ K), (genericTable Y).range ≤ V.toSubring ∧
        ∀ q : MvPolynomial ι K,
          genericTable Y q - genericTable Y (C (eval c q)) ∈ V.nonunits := by
  let inc := algebraMap (MvPolynomial σ K) (ParameterField σ K)
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  constructor
  · intro hc
    have hker : RingHom.ker (genericTable Y) ≤ RingHom.ker (eval c) := by
      intro q hq
      change eval c q = 0
      apply hc q
      rintro _ ⟨a, rfl⟩
      rw [← eval_table]
      change inc (eval₂Hom C Y q) = 0 at hq
      have h : eval₂Hom C Y q = 0 := hi (hq.trans (map_zero inc).symm)
      rw [h, map_zero]
    obtain ⟨V, hV, hres⟩ := valuationRing_of_kernel_le (genericTable Y) (eval c) hker
    refine ⟨V, hV, fun q => ?_⟩
    rw [← map_sub]
    exact hres (q - C (eval c q)) (by simp)
  · rintro ⟨V, _, hres⟩ q hq
    have hz : eval₂Hom C Y q = 0 := MvPolynomial.funext fun a => by
      rw [map_zero, eval_table]
      exact hq _ ⟨a, rfl⟩
    by_contra h
    let u := C (eval c q)⁻¹ * q
    have hu : eval c u = 1 := by simp [u, h]
    have hgu : genericTable Y u = 0 := by
      change inc (eval₂Hom C Y (C (eval c q)⁻¹ * q)) = 0
      rw [map_mul, hz, mul_zero, map_zero]
    have hm := hres u
    rw [hu, map_one, hgu, zero_sub] at hm
    have h1 : (1 : ParameterField σ K) ∈ V.nonunits := by simpa using V.nonunits.neg_mem hm
    simp [ValuationSubring.mem_nonunits_iff] at h1

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchDegreeExtraction

/-! # Extracting a bounded separating equation from a monic relation

Expand the relation in the extra graph parameter and take the coefficient indexed by its
monic degree. At the target every scaled difference vanishes, so this coefficient is one.
At the parameter image the whole relation vanishes, so the coefficient is identically zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K : Type*} [Field K] [Fintype I] {h m : ℕ}

private theorem split_rename (p : MvPolynomial (Fin h) K) :
    finSuccEquiv K h (rename Fin.succ p) = Polynomial.C p := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [finSuccEquiv_apply]
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp [hp, finSuccEquiv_X_succ]

omit [Fintype I] in
private theorem split_realization (Y : I → MvPolynomial (Fin h) K) (p : MvPolynomial (Option I) K) :
    (optionEquivLeft K I p).map (aeval Y).toRingHom =
      finSuccEquiv K h (liftParametrization Y p) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [liftParametrization, finSuccEquiv_apply]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp]
    congr 1
    cases i <;> simp [liftParametrization, finSuccEquiv_X_zero, split_rename]

private noncomputable def targetMap (c : I → K) : MvPolynomial (Option I) K →+* Polynomial K :=
  (Polynomial.mapRingHom (eval c)).comp (optionEquivLeft K I).toRingHom

omit [Fintype I] in
private theorem target_coordinates (c : I → K) (i : I ⊕ I) :
    targetMap c (differenceCoordinates c i) = Polynomial.C (Sum.elim c (fun _ => 0) i) := by
  cases i <;> simp [targetMap, differenceCoordinates, Polynomial.coe_mapRingHom]

private theorem target_sum (c : I → K) (a : I ⊕ I → K) :
    targetMap c (∑ i, a i • differenceCoordinates c i) =
      Polynomial.C (∑ i, a i * Sum.elim c (fun _ => 0) i) := by
  simp only [smul_eq_C_mul, map_sum, map_mul, target_coordinates]
  apply Finset.sum_congr rfl
  intro i _
  simp [targetMap, Polynomial.coe_mapRingHom]

omit [Fintype I] in
private theorem target_relation (c : I → K) (Q : Fin m → MvPolynomial (Option I) K)
    (b : Fin m → K) (hb : ∀ i, targetMap c (Q i) = Polynomial.C (b i))
    (p : MvPolynomial (Fin (m+1)) K) :
    targetMap c (aeval (Fin.cons (X none) Q) p) = (finSuccEquiv K m p).map (eval b) := by
  induction p using MvPolynomial.induction_on with
  | C k => simp [targetMap, finSuccEquiv_apply, Polynomial.coe_mapRingHom]
  | add p q hp hq => simp only [map_add, Polynomial.map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, Polynomial.map_mul, hp, aeval_X]
    congr 1
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [targetMap, finSuccEquiv_X_zero, Polynomial.coe_mapRingHom]
    · simpa [finSuccEquiv_X_succ] using hb k

/-- A monic relation in linear combinations of the realized graph coordinates gives a
separating equation of at most twice its total degree, taking value exactly one at the target. -/
theorem extract_separator (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (Q : Fin m → MvPolynomial (Fin (h+1)) K) (U : MvPolynomial (Fin (m+1)) K)
    (hQ : ∀ i, Q i ∈ Submodule.span K (Set.range (realizedDifferences Y c)))
    (hmon : (finSuccEquiv K m U).Monic) (hz : aeval (Fin.cons (X 0) Q) U = 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2*U.totalDegree ∧ aeval Y f = 0 ∧ eval c f = 1 := by
  classical
  choose a ha using fun i => (Submodule.mem_span_range_iff_exists_fun K).mp (hQ i)
  let Q' (j : Fin m) := ∑ i, a j i • differenceCoordinates c i
  let S : Fin (m+1) → MvPolynomial (Option I) K := Fin.cons (X none) Q'
  let P := aeval S U
  let k := (finSuccEquiv K m U).natDegree
  have hQ' (j) : liftParametrization Y (Q' j) = Q j := by
    simpa only [Q', map_sum, map_smul, realizedDifferences, Function.comp_apply] using ha j
  have hS : (fun i => liftParametrization Y (S i)) = Fin.cons (X 0) Q := by
    funext i
    refine Fin.cases ?_ (fun j => hQ' j) i
    simp [S, liftParametrization]
  have hP : liftParametrization Y P = 0 := by
    change liftParametrization Y (aeval S U) = 0
    rw [← AlgHom.comp_apply, comp_aeval, hS, hz]
  let b (j : Fin m) := ∑ i, a j i * Sum.elim c (fun _ => 0) i
  have hb (j) : targetMap c (Q' j) = Polynomial.C (b j) := target_sum c (a j)
  have hPdeg : P.totalDegree ≤ 2*U.totalDegree := by
    apply substitute_degree
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [S]
    · exact totalDegree_finsetSum_le fun u _ =>
        (totalDegree_smul_le ..).trans (differenceCoordinates_degree c u)
  refine ⟨(optionEquivLeft K I P).coeff k, (totalDegree_coeff_optionEquivLeft_le K I P k).trans hPdeg,
    ?_, ?_⟩
  · have h := congrArg (fun p => Polynomial.coeff p k) (split_realization Y P)
    rw [hP, map_zero, Polynomial.coeff_zero, Polynomial.coeff_map] at h
    exact h
  · have h := congrArg (fun p => Polynomial.coeff p k) (target_relation c Q' b hb U)
    change ((optionEquivLeft K I P).map (eval c)).coeff k =
      ((finSuccEquiv K m U).map (eval b)).coeff k at h
    simpa [Polynomial.coeff_map, k, hmon.coeff_natDegree] using h

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchFiberPins

/-! # Small-field hyperplanes cutting a fiber over its algebraic closure

The equations of a fiber chart may have arbitrary geometric coefficients. Only the
additional hyperplane constants have to be in the small field of advice. A one-parameter
Macaulay pencil over the geometric field controls each partially pinned projection,
uniformly in the number of equations. We apply the effective weak Nullstellensatz in
that field before restricting the available constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate VPVNP.SliceGeometry

/-- Number of exceptional constants to avoid when pinning a single coordinate in dimension
`t`. The degree cutoff `d ≥ 3` can be a singly exponential bound. -/
def fiberPinBound (t d : ℕ) : ℕ :=
  projectionBound t ((2 * d) ^ (4 * (t + 2))) d

/-- Geometric equations of bounded degree can be cut to a nonempty finite set using
coordinate hyperplanes with constants in any sufficiently large subfield. -/
theorem finite_fiber_by_subfield_pins {K E I : Type*} [Field K] [Fintype K] [Field E]
    [IsAlgClosed E] [Algebra K E] [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) (hK : fiberPinBound t d < Fintype.card K) :
    ∃ (s : Finset (Fin t)) (a : Fin t → K),
      let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
      V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  let W := {y : Fin t → E | ∀ j, eval y (F j) = 0}
  let H := (2 * d) ^ (4 * (t + 2))
  have hbound : 2 * Fintype.card (BoundedMonomial t (H + d)) ≤ fiberPinBound t d :=
    Nat.mul_le_mul_left _ (card_boundedMonomial_le t (H + d))
  apply exists_finite_pinned_slice W hsol _ (by unfold fiberPinBound projectionBound; positivity) hK
  intro s a i
  let A : Fin t → E := fun j ↦ algebraMap K E (a j)
  have hpin : pinnedPoints W s a =
      pinnedPoints {y : Fin t → E | ∀ j, aeval y (F j) = 0} s A := by
    ext x
    simp only [pinnedPoints, W, A, aeval_eq_eval, Algebra.algebraMap_self, RingHom.id_apply]
  let G := geometricPinnedEquations (E := E) F s A
  let M := coordinatePencil G i H (H + d)
  let N := augmentedCoordinatePencil G i H (H + d)
  have he : coordinateImage (pinnedPoints W s a) i =
      {c | (M.map (Polynomial.eval c)).rank < (N.map (Polynomial.eval c)).rank} := by
    rw [hpin]
    exact Set.ext fun c ↦ mem_pinnedCoordinateImage_iff_rank_lt F s A i c hF (by omega)
      (effective_weakCertificateBound E _ hd)
  rw [he]
  exact (boundedOrCobounded_rank_lt M N (coordinatePencil_degree_le G i H (H + d))
    (augmentedCoordinatePencil_degree_le G i H (H + d))).imp
    (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩) (fun ⟨hf, hc⟩ ↦ ⟨hf, hc.trans hbound⟩)

/-- Both the grid-side requirement and the finite-slice point count have polynomially
many bits when `d` has polynomially many bits. This bound does not involve the number
of coordinates of the original coefficient vector. -/
theorem fiberPinBound_pow_le {t d L : ℕ} (hd : d ≤ 2 ^ L) :
    fiberPinBound t d ^ t ≤ 2 ^ ((((L + 1) * (4 * (t + 2)) + 2) * t + 1) * t) := by
  apply projectionBound_pow_le
  let m := 4 * (t + 2)
  have hm : 1 ≤ m := by dsimp [m]; omega
  have h₂ : 2 * d ≤ 2 ^ (L + 1) := by simpa [pow_succ', Nat.mul_comm] using Nat.mul_le_mul_left 2 hd
  have hpow : (2 * d) ^ m ≤ 2 ^ ((L + 1) * m) := by
    rw [pow_mul 2 (L + 1) m]
    exact Nat.pow_le_pow_left h₂ _
  have hbase : d ≤ 2 ^ ((L + 1) * m) := hd.trans (Nat.pow_le_pow_right (by decide)
    (by nlinarith only [hm]))
  change (2 * d) ^ m + d + 1 ≤ 2 ^ ((L + 1) * m + 2)
  rw [pow_add]
  have hp := Nat.two_pow_pos ((L + 1) * m)
  omega

/-- Choose the subfield for all coordinate cuts inside the prescribed algebraic closure. -/
theorem exists_small_fiber_pins (E₀ E : Type*) [Field E₀] [Fintype E₀] [Field E]
    [IsAlgClosed E] [Algebra E₀ E] {I : Type*} [Fintype I] {t d : ℕ} (hd : 3 ≤ d)
    (F : I → MvPolynomial (Fin t) E) (hF : ∀ j, (F j).totalDegree ≤ d)
    (hsol : ∃ x : Fin t → E, ∀ j, eval x (F j) = 0) :
    ∃ K : IntermediateField E₀ E, Finite K ∧
      Nat.card K ≤ Fintype.card E₀ * max (fiberPinBound t d) 1 ∧
      ∃ (s : Finset (Fin t)) (a : Fin t → K),
        let V := pinnedPoints {y : Fin t → E | ∀ j, eval y (F j) = 0} s a
        V.Nonempty ∧ V.Finite ∧ V.ncard ≤ fiberPinBound t d ^ t := by
  obtain ⟨K, hfin, hcard, hupper⟩ := exists_gridExtension E₀ E (fiberPinBound t d)
  let := Fintype.ofFinite K
  exact ⟨K, hfin, hupper, finite_fiber_by_subfield_pins hd F hF hsol
    (by simpa only [Nat.card_eq_fintype_card] using hcard)⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueOutputSpecialization

/-!
# Specializing entire contractions at the branch

Equation (11.1) substitutes one regular output for each coefficient query.
Any polynomial in those outputs has nonnegative order and its constant
coefficient is the value of that same polynomial on the boundary. The
parameter coordinates used to produce the outputs may have arbitrary poles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries MvPolynomial
open scoped PowerSeries

variable {κ k σ ι : Type*} [Field κ] [CommRing k]

/-- A regular Laurent series is the image of the power series formed from its
nonnegative coefficients. -/
theorem of_nonnegative_coeffs {D : LaurentSeries κ} (h : 0 ≤ D.order) :
    ofPowerSeries ℤ κ (PowerSeries.mk fun i => D.coeff i) = D := by
  ext i
  change ((PowerSeries.mk fun n : ℕ => D.coeff n : PowerSeries κ) : LaurentSeries κ).coeff i = _
  rw [PowerSeries.coeff_coe]
  by_cases hi : i < 0
  · rw [ite_eq_left hi, coeff_eq_zero_of_lt_order (hi.trans_le h)]
  · rw [ite_eq_right hi, PowerSeries.coeff_mk]
    congr 1
    omega

/-- Laurent series coming from power series have nonnegative order, including zero. -/
theorem ofPowerSeries_nonnegative (f : PowerSeries κ) : 0 ≤ (ofPowerSeries ℤ κ f).order := by
  by_cases hf : ofPowerSeries ℤ κ f = 0
  · simp [hf]
  · apply (le_order_iff_forall hf).mpr
    intro i hi
    exact (PowerSeries.coeff_coe f i).trans (ite_eq_left hi)

/-- Simultaneous specialization for any formal polynomial in the regular table
outputs, including every pin-indexed contraction in Section 11. -/
theorem output_specializes (ψ : k →+* κ) (Y : ι → LaurentSeries κ) (c : ι → k)
    (hy : ∀ i, 0 ≤ (Y i).order) (hc : ∀ i, (Y i).coeff 0 = ψ (c i))
    (P : MvPolynomial ι k) :
    let A := eval₂Hom (HahnSeries.C.comp ψ) Y P
    0 ≤ A.order ∧ A.coeff 0 = ψ (eval c P) := by
  let v (i : ι) : PowerSeries κ := PowerSeries.mk fun n => (Y i).coeff n
  let F := eval₂Hom (PowerSeries.C.comp ψ) v P
  have hF : ofPowerSeries ℤ κ F = eval₂Hom (HahnSeries.C.comp ψ) Y P := by
    dsimp only [F]
    rw [map_eval₂Hom]
    congr 2
    · exact RingHom.ext fun a => ofPowerSeries_C (Γ := ℤ) (ψ a)
    · exact funext fun i => of_nonnegative_coeffs (hy i)
  rw [← hF]
  refine ⟨ofPowerSeries_nonnegative F, ?_⟩
  rw [show ((ofPowerSeries ℤ κ) F).coeff 0 = PowerSeries.constantCoeff F from
    (ofPowerSeries_apply_coeff F 0).trans (PowerSeries.coeff_zero_eq_constantCoeff_apply F)]
  dsimp only [F]
  rw [map_eval₂Hom]
  have hmap : (PowerSeries.constantCoeff : PowerSeries κ →+* κ).comp (PowerSeries.C.comp ψ) = ψ := by
    ext a
    simp
  have hval : (fun i => PowerSeries.constantCoeff (v i)) = ψ ∘ c := by
    funext i
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_mk]
    exact hc i
  rw [hmap, hval]
  exact (map_eval₂Hom (RingHom.id k) c ψ P).symm

/-- Specialization after formal substitution over an extension of the prime field.
This form takes the parameter polynomial whose degree enters the pin bound. -/
theorem substituted_output_specializes {E : Type*} [CommRing E] (p : ℕ)
    (ψ : ZMod p →+* κ) (φ : E →+* LaurentSeries κ) (base : ZMod p →+* E)
    (x : σ → LaurentSeries κ) (Y : ι → MvPolynomial σ E) (c : ι → ZMod p)
    (hy : ∀ i, 0 ≤ (eval₂Hom φ x (Y i)).order)
    (hc : ∀ i, (eval₂Hom φ x (Y i)).coeff 0 = ψ (c i)) (P : MvPolynomial ι (ZMod p)) :
    let A := eval₂Hom (MvPolynomial.C.comp base) Y P
    0 ≤ (eval₂Hom φ x A).order ∧ (eval₂Hom φ x A).coeff 0 = ψ (eval c P) := by
  have hb : (eval₂Hom φ x).comp (MvPolynomial.C.comp base) = HahnSeries.C.comp ψ :=
    RingHom.ext_zmod _ _
  have h := map_eval₂Hom (MvPolynomial.C.comp base) Y (eval₂Hom φ x) P
  rw [hb] at h
  dsimp only
  rw [h]
  exact output_specializes ψ _ c hy hc P

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueAmbientCartier

/-!
# Cartier on the Laurent polynomial parameter space

The ambient coefficient extractor of §10.1 is additive and moves a Frobenius power out
of a product. Composing extractions adds their iteration counts. These identities apply
before restriction to the curve and retain the signed exponent of the parameter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped Classical

variable {K σ : Type*} [Field K] (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The ambient `Λ_q` of (10.2) for `q = p^u`. -/
noncomputable def ambientCartier (f : Laurent σ K) : Laurent σ K :=
  extract (p ^ u) (expChar_pow_pos K p u) (iterateFrobeniusEquiv K p u).symm.toRingHom f

/-- The output coefficient is the inverse Frobenius of the coefficient at the shifted index. -/
theorem ambientCartier_coeff (f : Laurent σ K) (d : Exponent σ) :
    (ambientCartier p u f).coeff d =
    (iterateFrobeniusEquiv K p u).symm (f.coeff (sourceIndex (p ^ u) d)) := rfl

/-- Extraction respects addition, including cancellation of Laurent monomials. -/
theorem ambientCartier_add (f g : Laurent σ K) :
    ambientCartier p u (f + g) = ambientCartier p u f + ambientCartier p u g := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

/-- Extracting from zero returns zero. -/
theorem ambientCartier_zero : ambientCartier p u (0 : Laurent σ K) = 0 := by
  ext d
  simp only [ambientCartier_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Two successive ambient extractions give the extraction at the product of their powers. -/
theorem ambientCartier_comp (v : ℕ) (f : Laurent σ K) :
    ambientCartier p u (ambientCartier p v f) = ambientCartier p (u + v) f := by
  ext d
  simp only [ambientCartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  funext i
  simp only [sourceIndex, pow_add, Nat.cast_mul]
  ring

private theorem sourceIndex_sub (q : ℕ) (d e : Exponent σ) :
    sourceIndex q (-e + d) = -(q • e) + sourceIndex q d := by
  funext i
  change (q : ℤ) * (-e i + d i) + q - 1 = -(q • e i) + ((q : ℤ) * d i + q - 1)
  rw [nsmul_eq_mul]
  ring

/-- A `q`-th power can be pulled through the ambient Cartier operator. -/
theorem ambientCartier_pow_mul (D f : Laurent σ K) :
    ambientCartier p u (D ^ p ^ u * f) = D * ambientCartier p u f := by
  let : ExpChar (Laurent σ K) p := expChar_of_injective_ringHom
    (f := AddMonoidAlgebra.singleZeroRingHom) (RingHom.injective _) p
  induction D using AddMonoidAlgebra.induction_linear with
  | zero => simp [zero_pow (expChar_pow_pos K p u).ne', ambientCartier_zero]
  | add D G hD hG => rw [add_pow_expChar_pow, add_mul, ambientCartier_add, hD, hG, add_mul]
  | single e b =>
    ext d
    rw [ambientCartier_coeff, AddMonoidAlgebra.single_pow, AddMonoidAlgebra.coeff_single_mul_apply,
      AddMonoidAlgebra.coeff_single_mul_apply, ambientCartier_coeff, sourceIndex_sub, map_mul]
    exact congrArg (· * _) ((iterateFrobeniusEquiv K p u).symm_apply_apply b)

/-- On a monomial with exponents between `0` and `q−1`, the extractor reads just the
top corner of the box. -/
theorem ambientCartier_reduced_single (r : Option σ → ℕ) (hr : ∀ i, r i < p ^ u) :
    ambientCartier p u (AddMonoidAlgebra.single (fun i => (r i : ℤ)) (1 : K)) =
      if r = (fun _ => p ^ u - 1) then 1 else 0 := by
  classical
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : (0 : ℤ) < q := by exact_mod_cast hq
  have hit (d : Exponent σ) :
      (fun i => (r i : ℤ)) = sourceIndex q d ↔ r = (fun _ => q - 1) ∧ d = 0 := by
    constructor
    · intro h
      have hd (i : Option σ) : d i = 0 := by
        have h' := congrFun h i
        change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
        have hupper : (r i : ℤ) < q := by exact_mod_cast hr i
        rcases lt_trichotomy (d i) 0 with hh | hh | hh
        · have := mul_le_mul_of_nonneg_left (show d i ≤ -1 by omega) hq'.le
          linarith [Int.natCast_nonneg (r i)]
        · exact hh
        · have := mul_le_mul_of_nonneg_left (show 1 ≤ d i by omega) hq'.le
          linarith
      refine ⟨?_, funext hd⟩
      funext i
      have h' := congrFun h i
      change (r i : ℤ) = (q : ℤ) * d i + q - 1 at h'
      rw [hd, mul_zero, zero_add] at h'
      omega
    · rintro ⟨rfl, rfl⟩
      funext i
      change ((q - 1 : ℕ) : ℤ) = (q : ℤ) * 0 + q - 1
      rw [Nat.cast_sub (by omega), Nat.cast_one, mul_zero, zero_add]
  ext d
  rw [ambientCartier_coeff, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  change (iterateFrobeniusEquiv K p u).symm (if _ = sourceIndex q d then 1 else 0) =
    (if r = (fun _ => q - 1) then (1 : Laurent σ K) else 0).coeff d
  rw [hit d]
  by_cases ht : r = (fun _ => q - 1)
  · by_cases hd : d = 0
    · simp [ht, hd]
    · simp [ht, hd, AddMonoidAlgebra.one_def]
  · simp [ht]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueUniformizer

/-! # The uniformizer expansion of a complete branch

Evaluating a power series modulo each power of the maximal ideal only reads
a finite truncation. The compatible evaluations assemble in the complete
ring. Successively subtracting the lift of each residue and dividing by the
uniformizer proves that every element has such an expansion.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries

variable {R k : Type*} [CommRing R] [CommRing k]
  (I : Ideal R) (σ : k →+* R) (s : R)

private theorem eval_congr (hs : s ∈ I) {n : ℕ} {a b : Polynomial k}
    (h : ∀ i < n, a.coeff i = b.coeff i) :
    Ideal.Quotient.mk (I ^ n) (a.eval₂ σ s) = Ideal.Quotient.mk (I ^ n) (b.eval₂ σ s) := by
  obtain ⟨c, hc⟩ : (Polynomial.X : Polynomial k) ^ n ∣ a - b :=
    Polynomial.X_pow_dvd_iff.mpr fun i hi => by rw [Polynomial.coeff_sub, h i hi, sub_self]
  apply Ideal.Quotient.eq.mpr
  rw [← Polynomial.eval₂_sub, hc, Polynomial.eval₂_mul, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  exact (I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n)

private noncomputable def residueTrunc (hs : s ∈ I) (n : ℕ) : k⟦X⟧ →+* R ⧸ I ^ n where
  toFun f := Ideal.Quotient.mk (I ^ n) ((PowerSeries.trunc n f).eval₂ σ s)
  map_zero' := by simp
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk _), ← Polynomial.eval₂_one σ s]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi, PowerSeries.coeff_one, Polynomial.coeff_one]
  map_add' f g := by simp
  map_mul' f g := by
    rw [← map_mul, ← Polynomial.eval₂_mul]
    apply eval_congr I σ s hs
    intro i hi
    rw [PowerSeries.coeff_trunc, ite_eq_left hi]
    simpa only [← Polynomial.coe_mul, Polynomial.coeff_coe] using
      PowerSeries.coeff_mul_eq_coeff_trunc_mul_trunc f g hi

private theorem compatibleTrunc (hs : s ∈ I) {m n : ℕ} (hmn : m ≤ n) :
    (Ideal.Quotient.factorPow I hmn).comp (residueTrunc I σ s hs n) =
      residueTrunc I σ s hs m := by
  ext f
  change Ideal.Quotient.mk (I ^ m) ((PowerSeries.trunc n f).eval₂ σ s) = _
  apply eval_congr I σ s hs
  intro i hi
  simp [PowerSeries.coeff_trunc, hi, hi.trans_le hmn]

/-- Evaluate a series by evaluating its compatible truncations in the adically complete ring. -/
noncomputable def uniformizerEval [IsAdicComplete I R] (hs : s ∈ I) : k⟦X⟧ →+* R :=
  IsAdicComplete.liftRingHom I (residueTrunc I σ s hs) (compatibleTrunc I σ s hs)

/-- Reduction modulo a power of the uniformizer reads the corresponding finite polynomial. -/
theorem uniformizerEval_mod [IsAdicComplete I R] (hs : s ∈ I) (n : ℕ) (f : k⟦X⟧) :
    Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs f) =
      Ideal.Quotient.mk (I ^ n) ((f.trunc n).eval₂ σ s) :=
  IsAdicComplete.mk_liftRingHom I _ _ n f

/-- Uniformizer evaluation extends ordinary evaluation of polynomials. -/
theorem uniformizerEval_polynomial [IsAdicComplete I R] (hs : s ∈ I) (f : Polynomial k) :
    uniformizerEval I σ s hs (f : k⟦X⟧) = f.eval₂ σ s := by
  apply (IsHausdorff.eq_iff_smodEq (I := I)).mpr
  intro n
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I σ s hs (f : k⟦X⟧)) =
      Ideal.Quotient.mk (I ^ n) (f.eval₂ σ s) := by
    rw [uniformizerEval_mod]
    apply eval_congr I σ s hs
    intro i hi
    simp [PowerSeries.coeff_trunc, hi]
  simpa using! h

/-- The series variable evaluates to the prescribed uniformizer. -/
theorem uniformizerEval_X [IsAdicComplete I R] (hs : s ∈ I) :
    uniformizerEval I σ s hs PowerSeries.X = s := by
  simpa using uniformizerEval_polynomial I σ s hs (Polynomial.X : Polynomial k)

section CoefficientField

variable (rep : (R ⧸ I) →+* R) (hrep : ∀ a, Ideal.Quotient.mk I (rep a) = a)

include hrep

private theorem existsTail (hsI : I = Ideal.span {s}) (x : R) :
    ∃ y, x = rep (Ideal.Quotient.mk I x) + s * y := by
  have hx : x - rep (Ideal.Quotient.mk I x) ∈ I := Ideal.Quotient.eq.mp (hrep _).symm
  have hd : s ∣ x - rep (Ideal.Quotient.mk I x) :=
    Ideal.mem_span_singleton.mp (Eq.mp (congrArg (fun J : Ideal R => _ ∈ J) hsI) hx)
  obtain ⟨y, hy⟩ := hd
  exact ⟨y, by rw [← hy]; abel⟩

private noncomputable def tail (hsI : I = Ideal.span {s}) (x : R) : R :=
  (existsTail I s rep hrep hsI x).choose

private theorem tail_step (hsI : I = Ideal.span {s}) (x : R) :
    x = rep (Ideal.Quotient.mk I x) + s * tail I s rep hrep hsI x :=
  (existsTail I s rep hrep hsI x).choose_spec

/-- Reading a residue and dividing the remainder by the uniformizer yields every coefficient. -/
theorem uniformizerEval_surjective [IsAdicComplete I R] (hs : s ∈ I)
    (hsI : I = Ideal.span {s}) : Function.Surjective (uniformizerEval I rep s hs) := by
  intro x
  let peel := tail I s rep hrep hsI
  let f : (R ⧸ I)⟦X⟧ := PowerSeries.mk fun i => Ideal.Quotient.mk I (peel^[i] x)
  have expand (n : ℕ) : x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        x = (f.trunc n).eval₂ rep s + s ^ n * peel^[n] x := ih
        _ = (f.trunc n).eval₂ rep s + s ^ n *
              (rep (Ideal.Quotient.mk I (peel^[n] x)) + s * peel (peel^[n] x)) :=
          congrArg (fun z => (f.trunc n).eval₂ rep s + s ^ n * z) (tail_step I s rep hrep hsI _)
        _ = _ := by simp [PowerSeries.trunc_succ, f, Function.iterate_succ_apply', pow_succ]; ring
  refine ⟨f, (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun n => ?_⟩
  have h : Ideal.Quotient.mk (I ^ n) (uniformizerEval I rep s hs f) = Ideal.Quotient.mk (I ^ n) x := by
    rw [uniformizerEval_mod]
    apply Ideal.Quotient.eq.mpr
    have hx : (f.trunc n).eval₂ rep s - x = -(s ^ n * peel^[n] x) := by
      linear_combination -(expand n)
    rw [hx]
    exact (I ^ n).neg_mem ((I ^ n).mul_mem_right _ (Ideal.pow_mem_pow hs n))
  simpa using! h

/-- In a domain with nonzero uniformizer, the first nonzero coefficient survives evaluation. -/
theorem uniformizerEval_injective [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) : Function.Injective (uniformizerEval I rep s hs) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro f hf
  by_contra h
  have hx := congrArg (uniformizerEval I rep s hs) (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
  rw [map_mul, map_pow, uniformizerEval_X, hf] at hx
  have hz := (mul_eq_zero.mp hx).resolve_left (pow_ne_zero _ hs0)
  have h0 := uniformizerEval_mod I rep s hs 1 (PowerSeries.divXPowOrder f)
  simp only [hz, map_zero, PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h0
  have hm := Ideal.Quotient.eq_zero_iff_mem.mp h0.symm
  rw [pow_one] at hm
  have hr := Ideal.Quotient.eq_zero_iff_mem.mpr hm
  rw [hrep] at hr
  apply h
  apply PowerSeries.constantCoeff_divXPowOrder_eq_zero_iff.mp
  simpa only [PowerSeries.coeff_zero_eq_constantCoeff_apply] using hr

/-- A complete equal-characteristic ring with principal maximal ideal has the
power series presentation used for the completed branch. -/
noncomputable def uniformizerSeriesEquiv [IsAdicComplete I R] [IsDomain R] (hs : s ∈ I)
    (hs0 : s ≠ 0) (hsI : I = Ideal.span {s}) : (R ⧸ I)⟦X⟧ ≃+* R :=
  RingEquiv.ofBijective (uniformizerEval I rep s hs)
    ⟨uniformizerEval_injective I s rep hrep hs hs0, uniformizerEval_surjective I s rep hrep hs hsI⟩

end CoefficientField

section Branch

open IsLocalRing

variable [IsDomain R] [IsDiscreteValuationRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
  [CharP (ResidueField R) p] [Fintype (ResidueField R)] [IsAdicComplete (maximalIdeal R) R]

/-- A choice of uniformizer identifies the complete valuation ring of the
branch with power series over its residue field. -/
noncomputable def completedBranchSeries (π : R) (hπ : Irreducible π) :
    (ResidueField R)⟦X⟧ ≃+* R := by
  letI : CharP (R ⧸ maximalIdeal R) p := inferInstanceAs (CharP (ResidueField R) p)
  letI : PerfectRing (R ⧸ maximalIdeal R) p := inferInstanceAs (PerfectRing (ResidueField R) p)
  exact uniformizerSeriesEquiv (maximalIdeal R) π (coefficientSection (maximalIdeal R) p)
    (reduction_coefficientSection (maximalIdeal R) p) hπ.not_isUnit hπ.ne_zero hπ.maximalIdeal_eq

/-- The fraction field of the completed branch is the Laurent series field κ((s)). -/
noncomputable def completedBranchLaurent (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) : LaurentSeries (ResidueField R) ≃+* L :=
  IsFractionRing.ringEquivOfRingEquiv (completedBranchSeries p π hπ)

/-- The Laurent variable corresponds to the selected uniformizer. -/
theorem completedBranchLaurent_uniformizer (L : Type*) [Field L] [Algebra R L] [IsFractionRing R L]
    (π : R) (hπ : Irreducible π) :
    completedBranchLaurent p L π hπ (algebraMap _ _ (PowerSeries.X : (ResidueField R)⟦X⟧)) =
      algebraMap R L π := by
  change IsFractionRing.ringEquivOfRingEquiv _ _ = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap]
  apply congrArg (algebraMap R L)
  exact uniformizerEval_X (maximalIdeal R) _ _ _

end Branch

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellWord

/-! # Little-endian addresses for sparse profile rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem word_sum (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = ∑ i, (bank (addr i)).toNat * 2^i.val := by
  induction n with
  | zero => simp [word]
  | succ n ih =>
    rw [List.ofFn_succ, word, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ', Finset.mul_sum]
    congr 1
    · cases bank (addr 0) <;> rfl
    · apply Finset.sum_congr rfl
      intro i _
      ac_rfl

/-- The sparse reader and the crossing code assign exactly the same
little-endian index, including the empty word. -/
theorem word_ofFn (bank : ℕ → Bool) {n : ℕ} (addr : Fin n → ℕ) :
    word bank (List.ofFn addr) = (finFunctionFinEquiv (fun i => finTwoEquiv.symm (bank (addr i)))).val := by
  rw [word_sum, finFunctionFinEquiv_apply]
  apply Finset.sum_congr rfl
  intro i _
  cases bank (addr i) <;> rfl

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseSemantics

/-! # Semantics of a compact directory at a cell

The cell reads every required Boolean entry and counts the selected gadget positions
before any scalar is evaluated. A missing box or row rejects its assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The two ends of every repeated interval carry the same bit. -/
def equalValid (bank : ℕ → Bool) (copies lanes : ℕ) (src dst : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (src.atBit i k) = bank (dst.atBit i k)

/-- Unary zero pins give every padding bit one possible assignment. -/
def zeroValid (bank : ℕ → Bool) (copies lanes : ℕ) (p : Port) : Prop :=
  ∀ i < copies, ∀ k < lanes, bank (p.atBit i k) = false

/-- A successful local read may toggle the sign and may count one gadget position.
A false Boolean row, an absent truth-table row, or an incorrectly reported unary use
rejects the entire assignment. -/
def Factor.observe (f : Factor) (bank : ℕ → Bool) (offset copy : ℕ) : Option (Bool × Option ℕ) :=
  match f with
  | .truth wires rows =>
    if rows[word bank (wires.map (offset + ·))]? = some true then some (false, none) else none
  | .sign wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun b => (b, none))
  | .gadget wires rows => rows[word bank (wires.map (offset + ·))]?.map (fun g => (false, some g))
  | .unary wire reportedUse =>
    if bank (offset + wire) = bank (reportedUse.atBit copy 0) then some (false, none) else none

/-- A factor occurrence in a particular copy of a private site description. -/
structure Occurrence where
  /-- The one-copy table whose row is read. -/
  factor : Factor
  /-- The first private bit of this box copy. -/
  offset : ℕ
  /-- Original copy number for the corresponding outer use bits. -/
  copy : ℕ
  deriving DecidableEq

/-- Expand the box metadata privately in record, copy, and factor order. -/
def Directory.occurrences (D : Directory) : List Occurrence :=
  D.records.flatMap fun r => match r with
  | .box id base copies stride => (List.range copies).flatMap fun i =>
      (D.boxes.getD id []).map (fun f => ⟨f, base + i * stride, i⟩)
  | _ => []

/-- Public rows constrain bit slots and certify that private directory references exist. -/
def Record.Valid (boxes : List (List Factor)) (bank : ℕ → Bool) : Record → Prop
  | .equal copies lanes src dst => equalValid bank copies lanes src dst
  | .zero copies lanes p => zeroValid bank copies lanes p
  | .box id _ _ _ => id < boxes.length
  | .profile copies s w hist routes => profileValid bank copies s w hist routes

/-- Read the list of sign and gadget observations, rejecting on the first absent row. -/
def Directory.observations (D : Directory) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  D.occurrences.mapM fun occ => occ.factor.observe bank occ.offset occ.copy

/-- Each gadget position is checked against its proposed count, including positions
whose actual scalar in the finite field is zero. -/
def countsValid (bank : ℕ → Bool) (reported : List (List ℕ)) (obs : List (Bool × Option ℕ)) : Prop :=
  let ids := obs.filterMap Prod.snd
  (∀ a ∈ ids, a < reported.length) ∧
    ∀ a : Fin reported.length, ids.count a.val = word bank reported[a]

/-- Signed weight for one assignment of all ports and private wires. -/
noncomputable def Directory.weight (D : Directory) (bank : ℕ → Bool) : Int := by
  classical
  exact match D.observations bank with
  | none => 0
  | some obs => if (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs then
      if (obs.map Prod.fst).foldl Bool.xor false then -1 else 1 else 0

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedIntervalsPools

/-!
# Consecutive pools and matched prefixes

There is one prefix and one remainder in each pool. The final tail receives
a separate label. Membership is specified by half-open integer intervals,
including when some intervals have zero width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open scoped Classical

variable {D : ℕ}

/-- Prefix and residue labels in the direction pools, with a final unpooled tail. -/
abbrev Band (D : ℕ) := Option (Fin D × Bool)

private def start (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then 0 else take z.1

private def stop (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) :=
  z.1.val * p + if z.2 then take z.1 else p

private def inside (p : ℕ) (take : Fin D → ℕ) (z : Fin D × Bool) (k : ℕ) : Prop :=
  start p take z ≤ k ∧ k < stop p take z

/-- Label the global ordinal by its pool and whether it lies in that pool's matched prefix. -/
noncomputable def poolLabel (p : ℕ) (take : Fin D → ℕ) (k : ℕ) : Band D :=
  if h : ∃ z, inside p take z k then some h.choose else none

private theorem bounds {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) : z.1.val * p ≤ k ∧ k < (z.1.val + 1) * p := by
  rcases z with ⟨i,b⟩
  cases b <;> simp [inside, start, stop, Nat.add_mul] at hz ⊢ <;> grind

private theorem unique {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) {z y : Fin D × Bool}
    {k : ℕ} (hz : inside p take z k) (hy : inside p take y k) : z = y := by
  have ha := bounds h hz
  have hb := bounds h hy
  have hj : z.1 = y.1 := by
    apply Fin.ext
    rcases lt_trichotomy z.1.val y.1.val with hlt | he | hlt
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans hb.1)) ha.2)
    · exact he
    · exact False.elim ((not_lt_of_ge ((Nat.mul_le_mul_right p (Nat.succ_le_of_lt hlt)).trans ha.1)) hb.2)
  rcases z with ⟨i,b⟩
  rcases y with ⟨j,c⟩
  change i = j at hj
  subst j
  cases b <;> cases c <;> simp_all [inside, start, stop] <;> omega

private theorem label_iff {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (z : Fin D × Bool)
    (k : ℕ) : poolLabel p take k = some z ↔ inside p take z k := by
  unfold poolLabel
  split
  next he =>
    simp only [Option.some.injEq]
    constructor
    · intro hz; rw [← hz]; exact he.choose_spec
    · exact fun hz => unique h he.choose_spec hz
  next he =>
    exact iff_of_false (by simp) (fun hz => he ⟨z,hz⟩)

/-- The prefix of direction `i` consists of precisely its first `take i` pooled bits. -/
theorem poolLabel_prefix {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,true) ↔ i.val * p ≤ k ∧ k < i.val * p + take i := by
  simpa [inside, start, stop] using label_iff h (i,true) k

/-- Every part of a pool after its matched prefix belongs to its residual band. -/
theorem poolLabel_residual {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (i : Fin D)
    (k : ℕ) : poolLabel p take k = some (i,false) ↔ i.val * p + take i ≤ k ∧
      k < (i.val + 1) * p := by
  simpa [inside, start, stop, Nat.add_mul] using label_iff h (i,false) k

/-- The tail begins just after the last direction pool. -/
theorem poolLabel_tail {p : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p) (k : ℕ) :
    poolLabel p take k = none ↔ D * p ≤ k := by
  constructor
  · intro hnone
    by_contra! hlt
    have hp : 0 < p := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hlt
    let i : Fin D := ⟨k / p, (Nat.div_lt_iff_lt_mul hp).mpr hlt⟩
    have hlo : i.val * p ≤ k := Nat.div_mul_le_self k p
    have hhi : k < (i.val + 1) * p := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self _)
    by_cases hm : k < i.val * p + take i
    · have := (poolLabel_prefix h i k).mpr ⟨hlo,hm⟩
      simp_all
    · have := (poolLabel_residual h i k).mpr ⟨Nat.le_of_not_gt hm,hhi⟩
      simp_all
  · intro hk
    unfold poolLabel
    rw [dite_eq_right]
    rintro ⟨z,hz⟩
    exact (Nat.not_lt_of_ge ((Nat.mul_le_mul_right p z.1.isLt).trans hk)) (bounds h hz).2

/-- A prefix's ordinal starts at zero and covers its common width exactly once. -/
noncomputable def prefixOrder {p n : ℕ} {take : Fin D → ℕ} (h : ∀ i, take i ≤ p)
    (hn : D * p ≤ n) (i : Fin D) :
    {k : Fin n // poolLabel p take k.val = some (i,true)} ≃ Fin (take i) where
  toFun k := ⟨k.val.val - i.val * p, by
    have := (poolLabel_prefix h i k.val.val).mp k.property
    omega⟩
  invFun u := ⟨⟨i.val * p + u.val, by
    have he := (Nat.mul_le_mul_right p i.isLt).trans hn
    rw [Nat.succ_mul] at he
    exact (Nat.add_lt_add_left (u.isLt.trans_le (h i)) _).trans_le he⟩, (poolLabel_prefix h i _).mpr ⟨Nat.le_add_right _ _, Nat.add_lt_add_left u.isLt _⟩⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    exact Nat.add_sub_of_le ((poolLabel_prefix h i _).mp k.property).1
  right_inv u := by apply Fin.ext; exact Nat.add_sub_cancel_left _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end
