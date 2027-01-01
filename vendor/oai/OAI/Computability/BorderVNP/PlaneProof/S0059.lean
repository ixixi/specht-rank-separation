module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0020
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import OAI.Computability.BorderVNP.PlaneProof.S0049
public import Mathlib.Algebra.MvPolynomial.Funext
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0031
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.BorderVNP.PlaneProof.S0021

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingGadgetReduction

/-!
# Joint reduction of the shortening and auxiliary gadget tables

The diagonal uses one residue field for both the shortening and the cube
identities. A single tuple of their local entries ensures that every
integral relation involving any of those entries is preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.PaidIdentity

open MvPolynomial
open scoped Classical
variable {D m : ℕ} {K : Type*} [Field K] {ι : Type} [Fintype ι]

/-- Transport the shortening when it occupies a block of a larger tuple whose
integral relations survive specialization. -/
noncomputable def specializeWith {L : Type*} [Field L] (e : PaidIdentity K D m)
    (aux : ι → K) (y : e.Entry ⊕ ι → L)
    (h : ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
      eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
      eval₂Hom (Int.castRingHom L) y q = 0) : PaidIdentity L D m := by
  apply e.specialize (y ∘ Sum.inl)
  intro q hq
  have haux := h (rename (Sum.inl : e.Entry → e.Entry ⊕ ι) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using haux

/-- For a fixed prime characteristic all fixed auxiliary constants and the
actual shortening are realized together over a single finite field. -/
theorem finiteFieldWith (e : PaidIdentity K D m) (aux : ι → K)
    (p : ℕ) [Fact p.Prime] [CharP K p] :
    ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
      Nonempty (PaidIdentity E D m) ∧ ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
        eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
          eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨E, _, _, _, y, hy, _⟩ := Specialization.exists_finiteField_realization K p (Fact.out : p.Prime)
    (Sum.elim e.entry aux) ∅ (by simp)
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, ⟨e.specializeWith aux y hy⟩, hy⟩

/-- Outside a single finite set of rational primes, the shortening and all
fixed auxiliary gadgets admit a common good reduction of bounded extension degree. -/
theorem goodReductionWith [CharZero K] (e : PaidIdentity K D m) (aux : ι → K) :
    ∃ (d : ℤ) (B : ℕ), d ≠ 0 ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ∣ d →
      ∃ (E : Type) (_ : Field E) (_ : CharP E p) (_ : Finite E) (y : e.Entry ⊕ ι → E),
        Nat.card E ≤ p ^ B ∧ Nonempty (PaidIdentity E D m) ∧
          ∀ q : MvPolynomial (e.Entry ⊕ ι) ℤ,
            eval₂Hom (Int.castRingHom K) (Sum.elim e.entry aux) q = 0 →
              eval₂Hom (Int.castRingHom E) y q = 0 := by
  obtain ⟨d, B, hd, h⟩ := Specialization.exists_fixed_constants_reduction K (Sum.elim e.entry aux)
    ∅ (by simp)
  refine ⟨d, B, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, _, _, _, y, hcard, hy, _⟩ := h p hp hpd
  exact ⟨E, inferInstance, inferInstance, inferInstance, y, hcard, ⟨e.specializeWith aux y hy⟩, hy⟩

end Crossing.PaidIdentity

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchChartIndependent

/-! # The independent variables of a projective graph chart

The parameter ratios on the chart indexed by `k` contain one redundant coordinate,
equal to one. Replace the `k`th affine coordinate by the zeroth ratio, giving exactly
`h` independent coordinates. Their generic substitution preserves every nonzero
polynomial, which lets the Jacobian equation be used on the actual graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {m : ℕ} {K I : Type*} [Field K]

/-- Order the nonconstant coordinates on the chart where homogeneous coordinate `k` is one. -/
def chartIndex (k : Option (Fin m)) (j : Fin m) : Option (Fin m) :=
  if k = some j then none else some j

/-- Evaluation of any rational relation at a point off its common denominator. -/
theorem specialize_rational_relation (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) p = 0) (z : Fin m → K) (hz : eval z den ≠ 0) :
    eval (fun i => eval z (num i) / eval z den) p = 0 := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  let n := p.totalDegree
  let F := clearedSubstitution den num n p
  have hinc := IsFractionRing.injective (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hden : inc den ≠ 0 := (map_ne_zero_iff inc hinc).mpr hd
  have hF : F = 0 := by
    apply hinc
    change inc F = inc 0
    rw [map_zero, ← eval_affineParameter]
    rw [eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
      (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hden) p le_rfl,
      hp, zero_mul]
  have he := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
    (fun i => div_mul_cancel₀ _ hz) p le_rfl
  change eval z F = eval _ p * (eval z den)^n at he
  rw [hF, map_zero] at he
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ hz)

/-- The affine chart coordinates preserve formal polynomial nonvanishing under
the generic parameter substitution. -/
theorem generic_chart_nonzero [Infinite K] (k : Option (Fin m))
    (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    aeval (fun j => homogeneousParameters (Fin m) K (chartIndex k j) /
      homogeneousParameters (Fin m) K k) p ≠ 0 := by
  cases k with
  | none =>
    simp only [chartIndex, reduceCtorEq, ite_false, homogeneousParameters, Option.elim_some,
      Option.elim_none, div_one]
    change aeval (affineParameter m K) p ≠ 0
    rw [eval_affineParameter]
    exact (map_ne_zero_iff (algebraMap _ (ParameterField (Fin m) K)) (IsFractionRing.injective _ _)).mpr hp
  | some k =>
    have hpoint : ∃ z : Fin m → K, eval z (p * X k) ≠ 0 := by
      by_contra! h
      exact mul_ne_zero hp (X_ne_zero k) (MvPolynomial.funext fun z => by simpa using h z)
    obtain ⟨z, hz⟩ := hpoint
    rw [map_mul, eval_X, mul_ne_zero_iff] at hz
    let num (j : Fin m) : MvPolynomial (Fin m) K := if k = j then 1 else X j
    let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
    have hnum (j) : inc (num j) = homogeneousParameters (Fin m) K (chartIndex (some k) j) := by
      by_cases hj : k = j <;> simp [inc, num, chartIndex, homogeneousParameters, hj]
    intro he
    have he' : aeval (fun j => inc (num j) / inc (X k)) p = 0 := by
      simp_rw [hnum]
      exact he
    have hden : eval (chart k z) (X k) ≠ 0 := by simp [chart, hz.2]
    have h := specialize_rational_relation (X k) num (X_ne_zero k) p he' (chart k z) hden
    have eq (j) : eval (chart k z) (num j) / eval (chart k z) (X k) = chart k (chart k z) j := by
      by_cases hj : k = j
      · subst j
        simp [num, chart]
      · simp [num, chart, hj, Ne.symm hj]
    simp_rw [eq] at h
    rw [chart_involutive k z hz.2] at h
    exact hz.1 h

/-- A nonzero exceptional polynomial in the independent chart coordinates is
nonzero in the coordinate algebra of the whole projective graph. -/
theorem graphChart_rename_ne_zero [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (p : MvPolynomial (Fin m) K) (hp : p ≠ 0) :
    graphChartMap Y k (rename (Sum.inl ∘ chartIndex k) p) ≠ 0 := by
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) (rename (Sum.inl ∘ chartIndex k) p) ≠ 0
  rw [aeval_rename]
  exact generic_chart_nonzero k p hp

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveGraphPlace

/-!
# The residue point on the sliced graph

A point of the graph fiber defines a character on the chart's coordinate
ring, even at a parameter at infinity. It gives a point over zero on every
component through it. A generic finite-parameter solution of a nonsingular
square system on this component then realizes the simultaneous residues of
the prescribed outputs in one discrete valuation ring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {σ ι K : Type*} [Field K]
variable (Y : ι → MvPolynomial σ K) (k : Option σ)

/-- A point of the graph zero locus gives a character of the actual chart algebra. -/
theorem graph_point_character (z : Option σ → K) (c : ι → K)
    (h : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))) :
    ∃ point : ChartRing Y k →ₐ[K] K,
      (∀ j, point (chartRatio Y k j) = z j) ∧ (∀ i, point (chartOutput Y k i) = c i) := by
  let f := graphChartAlgHom Y k
  let e := Ideal.quotientKerEquivRange f
  let a := aeval (R := K) (Sum.elim z c)
  have vanishes : ∀ p ∈ RingHom.ker f, a p = 0 := by
    intro p hp
    apply h p
    rwa [← graphChartAlgHom_toRingHom]
  let v := (Ideal.Quotient.liftₐ (RingHom.ker f) a vanishes).comp e.symm.toAlgHom
  have ev (p : MvPolynomial (Option σ ⊕ ι) K) : v (f.rangeRestrict p) = a p := by
    have eq : e (Ideal.Quotient.mk _ p) = f.rangeRestrict p := rfl
    rw [← eq]
    change (Ideal.Quotient.liftₐ _ a vanishes) (e.symm (e _)) = _
    rw [AlgEquiv.symm_apply_apply]
    rfl
  exact ⟨v, fun j => (ev (X (.inl j))).trans (aeval_X _ _),
    fun i => (ev (X (.inr i))).trans (aeval_X _ _)⟩

/-- A component through the retained special-fiber point has the induced
character, with its parameter specializing to zero. -/
theorem special_point_on_component {S : Type*} [CommRing S] [Algebra K S]
    (v : S →ₐ[K] K) (P : Ideal (Polynomial S))
    (hP : P ≤ RingHom.ker (Polynomial.aevalTower v 0)) :
    ∃ point : ComponentRing (A := Polynomial S) P →ₐ[K] K,
      point (Ideal.Quotient.mk P Polynomial.X) = 0 ∧
        ∀ r : S, point (Ideal.Quotient.mk P (Polynomial.C r)) = v r := by
  let p := Polynomial.aevalTower v 0
  refine ⟨Ideal.Quotient.liftₐ P p (fun _ h => hP h), ?_, fun r => ?_⟩
  · exact Polynomial.aevalTower_X v 0
  · exact Polynomial.aevalTower_C v 0 r

/-- The generic parameters of a component of the deformed graph realize the
boundary values of the original output table. This conclusion allows arbitrary
poles in the individual parameters. -/
theorem chart_place_realizes_outputs {A L : Type*} [CommRing A]
    [Field L] [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L]
    [IsFractionRing A L] [Algebra (Polynomial K) A] [Algebra (Polynomial K) L]
    [IsScalarTower (Polynomial K) A L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Fintype σ] [DecidableEq σ] (hk : homogeneousParameters σ K k ≠ 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (ht : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (φ : ChartRing Y k →ₐ[K] L) (hφ : ∀ r, φ r = algebraMap A L (π (Polynomial.C r)))
    (hd : φ (chartRatio Y k none) ≠ 0) (point : A →ₐ[K] K) (c : ι → K)
    (h0 : point (π Polynomial.X) = 0)
    (houtput : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i)
    (g : σ → MvPolynomial σ (FractionRing (Polynomial K)))
    (hroot : ∀ i, aeval (chartParameters Y k φ) (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval (chartParameters Y k φ) (pderiv j (g i))).det ≠ 0) :
    ∃ (V : ValuationSubring L), IsDiscreteValuationRing V ∧
      (∀ p : Polynomial K, algebraMap (Polynomial K) L p ∈ V) ∧
      algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits ∧
      ∀ i, aeval (chartParameters Y k φ) (Y i) ∈ V ∧
        aeval (chartParameters Y k φ) (Y i) - algebraMap K L (c i) ∈ V.nonunits := by
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd
    (E := FractionRing (Polynomial K))
    ⟨algebraMap (Polynomial K) (FractionRing (Polynomial K)) Polynomial.X, by
      rw [ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
        ← IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]⟩
  obtain ⟨V, reg, hdis, hz, hres⟩ := place_at_special_point point (ht ▸ h0)
    g _ hgen hroot hjac
  have hregular (p : Polynomial K) : algebraMap (Polynomial K) L p ∈ V := by
    rw [IsScalarTower.algebraMap_apply (Polynomial K) A L]
    exact reg _
  refine ⟨V, hdis, hregular, hz, fun i => ?_⟩
  let a := π (Polynomial.C (chartOutput Y k i))
  have ey : aeval (chartParameters Y k φ) (Y i) = algebraMap A L a :=
    (chartOutput_specializes Y k φ hd i).symm.trans (hφ _)
  rw [ey]
  refine ⟨reg a, ?_⟩
  rw [← houtput i, IsScalarTower.algebraMap_apply K A L]
  have e := hres a
  rw [← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff] at e
  exact V.coe_mem_nonunits_iff.mpr e

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveComponentField

/-!
# The rational parameter field on a prime component

For the quotient domain `A` of the deformation component, evaluate the
parameter polynomial at the image of `t`, then pass to `Frac(A)`. Dominance
makes this map injective and gives the embedding of `K(t)` into the same
fraction field. The towers below let the graph, point and valuation-ring maps
all act on this one field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Decision

/-- The scalar towers on the component and its fraction field, including the
identity of the deformation parameter in the component ring. -/
theorem component_scalar_towers (K : Type*) {A : Type*} [Field K] [CommRing A] [IsDomain A]
    [Algebra K A] (a : A) (ha : Function.Injective (Polynomial.aeval (R := K) a)) :
    letI := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
    letI := (parameterFractionMap K a ha).toAlgebra
    IsScalarTower (Polynomial K) A (FractionRing A) ∧
      IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (FractionRing (Polynomial K)) (FractionRing A) ∧
      IsScalarTower K (Polynomial K) A ∧ a = algebraMap (Polynomial K) A Polynomial.X := by
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (parameterFractionMap K a ha).toAlgebra
  have hA : IsScalarTower (Polynomial K) A (FractionRing A) := inferInstance
  have hT : IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) (FractionRing A) :=
    .of_algebraMap_eq fun p => (parameterFractionMap_polynomial K a ha p).symm
  have hKA : IsScalarTower K (Polynomial K) A := .of_algebraMap_eq fun z => (Polynomial.aeval_C a z).symm
  have : IsScalarTower K (Polynomial K) (FractionRing A) :=
    IsScalarTower.to₁₂₄ K (Polynomial K) A (FractionRing A)
  exact ⟨hA, hT, IsScalarTower.to₁₃₄ K (Polynomial K) _ _, hKA, (Polynomial.aeval_X a).symm⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellBoxStaging

/-!
# Sparse copies of a local row into a fixed-stride bank

The incident cable lanes of a site can have different copy strides. A
single sparse equality record per fixed one-copy lane gathers them into
rows of a common stride. All temporary bits are forced, so staging neither
changes the path multiplicity nor replicates a box description per copy.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse

/-- The location of one lane in each consecutive staged row. -/
def stagePort {d : ℕ} (base : ℕ) (k : Fin d) : Port := ⟨base + k.val, d, 1⟩

/-- Copy the lane into every occurrence with one strided equality record. -/
def stageRecords {d : ℕ} (copies base : ℕ) (src : Fin d → Port) : List Record :=
  List.ofFn fun k => .equal copies 1 (src k) (stagePort base k)

/-- The public record count is the fixed one-copy lane count. -/
theorem stageRecords_length {d : ℕ} (copies base : ℕ) (src : Fin d → Port) :
    (stageRecords copies base src).length = d := by simp [stageRecords]

private theorem stagePort_addr {d : ℕ} (base i : ℕ) (k : Fin d) :
    (stagePort base k).atBit i 0 = base + (i*d+k.val) := by
  change base + k.val + i*d + 0*1 = _
  omega

/-- Checking the actual sparse equality records is precisely the assertion
that every staged bit equals its source. -/
theorem stageRecords_valid_iff {d copies : ℕ} (base : ℕ) (src : Fin d → Port)
    (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ stageRecords copies base src, r.Valid boxes bank) ↔
      ∀ (i : Fin copies) (k : Fin d), bank (base + (i.val*d+k.val)) = bank ((src k).atBit i.val 0) := by
  constructor
  · intro h i k
    have hv := h (.equal copies 1 (src k) (stagePort base k)) (List.mem_ofFn.mpr ⟨k,rfl⟩)
    simpa only [stagePort_addr] using (hv i.val i.isLt 0 (by decide)).symm
  · intro h r hr
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hr
    intro i hi l hl
    have hzero : l = 0 := by omega
    subst l
    simpa only [stagePort_addr] using (h ⟨i,hi⟩ k).symm

/-- Adjoin the unique canonical row-major staging bank after the old cell storage. -/
def stageBank {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port) (t : ℕ) : Bool :=
  if t < base then old t else
    packedBank (copies := copies) (fun i k => old ((src k).atBit i.val 0)) (t-base)

/-- The appended bank respects every strided lane equality and preserves the old prefix. -/
theorem stageBank_valid {d copies : ℕ} (old : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (boxes : List (List Factor)) :
    (∀ t < base, stageBank (copies := copies) old base src t = old t) ∧
    ∀ r ∈ stageRecords copies base src, r.Valid boxes (stageBank (copies := copies) old base src) := by
  refine ⟨fun t ht => by simp [stageBank, ht], (stageRecords_valid_iff ..).mpr ?_⟩
  intro i k
  simp [stageBank, hsrc i k, packedBank_read]

/-- The new assignment is uniquely determined throughout the allocated
prefix and all `copies * d` appended bits. -/
theorem stageBank_unique {d copies : ℕ} (old bank : ℕ → Bool) (base : ℕ) (src : Fin d → Port)
    (hsrc : ∀ (i : Fin copies) (k : Fin d), (src k).atBit i.val 0 < base)
    (hold : ∀ t < base, bank t = old t) (boxes : List (List Factor))
    (hvalid : ∀ r ∈ stageRecords copies base src, r.Valid boxes bank) :
    ∀ t < base + copies*d, bank t = stageBank (copies := copies) old base src t := by
  intro t ht
  by_cases h : t < base
  · simp [stageBank, h, hold t h]
  · let u : Fin (copies*d) := ⟨t-base, by omega⟩
    obtain ⟨⟨i,k⟩, hik⟩ := finProdFinEquiv.surjective u
    have hi : i.val*d+k.val = t-base := by
      simpa [u, Nat.add_comm, Nat.mul_comm] using congrArg Fin.val hik
    have he : t = base + (i.val*d+k.val) := by omega
    have hv := (stageRecords_valid_iff base src boxes bank).mp hvalid i k
    rw [he, hv, hold _ (hsrc i k)]
    simp [stageBank, packedBank_read]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellProfile

/-!
# Reading a profile selector in a private cell

The sparse address map reads consecutive copies and lanes at their declared
strides. Its little-endian label and prefix count agree with the physical
selector decoder and occurrence ordinal for every bank assignment, including
an empty selector when the alphabet has one term.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
variable {A j b : ℕ}

private theorem lanes_eq_ofFn (s : Port) (i width : ℕ) :
    s.lanes i width = List.ofFn (fun l : Fin width => s.atBit i l.val) := by
  apply List.ext_getElem
  · simp [Port.lanes]
  · intro n hn hm
    simp [Port.lanes]

/-- The physical selector obtained by reading each advertised cell-bank port. -/
def selector (bank : ℕ → Bool) (s : Port) :
    Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun i l => finTwoEquiv.symm (bank (s.atBit i l))

/-- The sparse label is the unsigned index of the same physical selector code. -/
theorem label_selector (bank : ℕ → Bool) (s : Port) (i : Fin j) :
    label bank s (Nat.clog 2 A) i =
      (finFunctionFinEquiv (selector (A := A) (j := j) bank s i)).val := by
  rw [label, lanes_eq_ofFn, word_ofFn]
  rfl

/-- Decoding a physical word is equivalent to equality of all its sparse numeric labels. -/
theorem decode_selector_iff (bank : ℕ → Bool) (s : Port) (w : Fin j → Fin A) :
    decode (selector bank s) = some w ↔
      ∀ i : Fin j, label bank s (Nat.clog 2 A) i = (w i).val := by
  rw [decode_eq_some_iff]
  constructor
  · intro h i
    rw [label_selector, congrFun h i]
    simp [encode]
  · intro h
    funext i
    apply finFunctionFinEquiv.injective
    apply Fin.ext
    simpa only [encode, Equiv.apply_symm_apply, Fin.val_castLE, label_selector] using h i

/-- The ordinal computed by scanning the record equals the physical prefix
histogram on every prefix of a decoded word. -/
theorem earlier_eq_prefixCount (bank : ℕ → Bool) (s : Port) {w : Fin j → Fin A}
    (hw : decode (selector bank s) = some w) (a : Fin A) {n : ℕ} (hn : n ≤ j) :
    earlier bank s (Nat.clog 2 A) a.val n = prefixCount w n a := by
  induction n with
  | zero => simp [earlier, prefixCount_zero]
  | succ n ih =>
    let i : Fin j := ⟨n, hn⟩
    have he := (decode_selector_iff bank s w).mp hw i
    have hr := prefixCount_step w i a
    change prefixCount w (n + 1) a = _ at hr
    rw [hr, ← ih (by omega)]
    simp only [earlier, List.range_succ, List.map_append, List.map_singleton, List.count_append]
    rw [show label bank s (Nat.clog 2 A) n = (w i).val from he]
    simp [List.count_cons, Fin.ext_iff]

/-- The sparse header accepts exactly the physical words with the advertised histogram. -/
theorem header_iff (bank : ℕ → Bool) (s : Port) (p : Fin A → ℕ) :
    ((∀ i < j, label bank s (Nat.clog 2 A) i < A) ∧
      ∀ a : Fin A, earlier bank s (Nat.clog 2 A) a.val j = p a) ↔
    ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  constructor
  · rintro ⟨hlabel, hhist⟩
    let w (i : Fin j) : Fin A := ⟨label bank s (Nat.clog 2 A) i, hlabel i i.isLt⟩
    have hw := (decode_selector_iff bank s w).mpr (fun _ => rfl)
    refine ⟨w, hw, funext fun a => ?_⟩
    rw [← prefixCount_end w a, ← earlier_eq_prefixCount bank s hw a le_rfl]
    exact hhist a
  · rintro ⟨w, hw, hp⟩
    refine ⟨fun i hi => ?_, fun a => ?_⟩
    · rw [show label bank s (Nat.clog 2 A) i = (w ⟨i, hi⟩).val from
        (decode_selector_iff bank s w).mp hw ⟨i, hi⟩]
      exact (w ⟨i, hi⟩).isLt
    · rw [earlier_eq_prefixCount bank s hw a le_rfl, prefixCount_end, hp]

/-- Feeders in the cell's assignment bank, ordered by each term's occurrences. -/
def feeders (p : Fin A → ℕ) (bank : ℕ → Bool) (ports : Fin A → Port) :
    ∀ a, Fin (p a) → Fin b → Bool := fun a i l => bank ((ports a).atBit i l)

/-- The bundle of original external copy slots read from the cell bank. -/
def external (bank : ℕ → Bool) (original : Port) : Fin (j * b) → Bool :=
  blocks.symm fun i l => bank (original.atBit i l)

/-- One sparse ordinal-routing rule per term, using the same source bundle. -/
def routes (A b : ℕ) (original : Port) (compact : Fin A → Port) : List Route :=
  List.ofFn fun a => ⟨a.val, b, original, compact a⟩

/-- After decoding the header, all sparse lane comparisons are exactly the
physical terminal's one-copy block comparisons. -/
private theorem routes_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    {w : Fin j → Fin A} {p : Fin A → ℕ} (hd : decode (selector bank s) = some w)
    (hp : histogram w = p) :
    (∀ r ∈ routes A b original compact, r.term < A ∧
      ∀ i < j, label bank s (Nat.clog 2 A) i = r.term →
        ∀ l < r.lanes, bank (r.original.atBit i l) =
          bank (r.compact.atBit (earlier bank s (Nat.clog 2 A) r.term i) l)) ↔
    ∀ a i, feeders (b := b) p bank compact a i =
      blocks (external (j := j) bank original) (slots w a hp i) := by
  simp only [routes, List.forall_mem_ofFn_iff, Fin.isLt, true_and, external, Equiv.apply_symm_apply]
  constructor
  · intro h a i
    let k := (slots w a hp i).val
    have hsel : w k = a := (Finset.mem_filter.mp (slots w a hp i).property).2
    have hlabel : label bank s (Nat.clog 2 A) k = a.val :=
      ((decode_selector_iff bank s w).mp hd k).trans (congrArg Fin.val hsel)
    have hord : earlier bank s (Nat.clog 2 A) a.val k = i.val := by
      rw [earlier_eq_prefixCount bank s hd a k.isLt.le]
      exact prefixCount_slot w hp a i
    funext l
    simpa only [hord, feeders] using (h a k k.isLt hlabel l l.isLt).symm
  · intro h a n hn hl l hlt
    let k : Fin j := ⟨n, hn⟩
    have hsel : w k = a := Fin.ext (((decode_selector_iff bank s w).mp hd k).symm.trans hl)
    let v : positions w a := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ k, hsel⟩⟩
    let i := (slots w a hp).symm v
    have hk : (slots w a hp i).val = k := congrArg Subtype.val ((slots w a hp).apply_symm_apply v)
    have hord : earlier bank s (Nat.clog 2 A) a.val n = i.val := by
      rw [earlier_eq_prefixCount bank s hd a hn.le]
      change prefixCount w k.val a = i.val
      rw [← hk]
      exact prefixCount_slot w hp a i
    rw [hord]
    simpa only [feeders, hk] using (congrFun (h a i) (⟨l, hlt⟩ : Fin b)).symm

/-- Reading a row of the explicit public histogram gives its actual multiplicity. -/
theorem histRow_iff (f : ℕ → ℕ) (p : Fin A → ℕ) :
    (∀ a : Fin (List.ofFn p).length, f a.val = (List.ofFn p)[a.val]) ↔
      ∀ a : Fin A, f a.val = p a := by
  constructor
  · intro h a
    let a' : Fin (List.ofFn p).length := ⟨a.val, by simp⟩
    simpa [a'] using h a'
  · intro h a
    let a' : Fin A := ⟨a.val, by simpa using a.isLt⟩
    simpa [a'] using h a'

/-- The sparse terminal record has precisely the acceptance predicate of
the physical terminal table for the explicit selector, feeder and input ports. -/
theorem terminal_record_iff (bank : ℕ → Bool) (s original : Port) (compact : Fin A → Port)
    (j b : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact) ↔
      terminalTest p (selector bank s) (feeders p bank compact) (external (j := j) (b := b) bank original) := by
  simp only [profileValid, List.length_ofFn]
  have hhrow := histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p
  constructor
  · rintro ⟨hl, hh, hr⟩
    obtain ⟨w, hd, hp⟩ := (header_iff bank s p).mp ⟨hl, hhrow.mp hh⟩
    exact ⟨w, hp, hd, (routes_iff bank s original compact hd hp).mp hr⟩
  · rintro ⟨w, hp, hd, hr⟩
    have h := (header_iff bank s p).mpr ⟨w, hd, hp⟩
    exact ⟨h.1, hhrow.mpr h.2, (routes_iff bank s original compact hd hp).mpr hr⟩

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchPoleRatioEliminant

/-! # A bounded eliminant for a rational function on a finite parameter fiber

Apply the Macaulay minor to the equations obtained by adjoining the inverse of
the denominator. The bidegree bound is uniform in the number of fiber equations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem defined_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | (∀ i, eval₂ φ x (g i) = 0) ∧ eval₂ φ x B ≠ 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  obtain ⟨Q, hQ, hW, ht, he⟩ := generic_fiber_eliminant φ (ratioSystem g A B) (by omega : 3 ≤ d+1)
    (ratioSystem_totalDegree_le g A B hg hA hB) (ratioSystem_Wdegree_le g A B)
    (ratioSystem_tdegree_le g A B hgt hAt hBt) (finite_ratioSystem_parameters_of_domain φ g A B hfin)
  refine ⟨Q, hQ, hW, ht, fun x hx hden => ?_⟩
  obtain ⟨y, hy⟩ := (ratioSystem_solution_iff φ _ g A B).2 ⟨x, hx, hden, rfl⟩
  exact he _ y hy

/-- A nonzero bivariate equation for every defined value of the rational function on the
fiber over `φ`, with separate bounds in the value variable and the base parameter. -/
theorem finite_fiber_ratio_eliminant {K L I : Type*} [Field K] [Field L] [IsAlgClosed L]
    [Fintype I] {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : I → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hfin : {x : Fin h → L | ∀ i, eval₂ φ x (g i) = 0}.Finite) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  exact defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
    (hfin.subset fun _ h => h.1)

/-- A bounded eliminant when every point where the ratio is defined is a simple root.
Singular components of the cleared equations can have arbitrary dimension. -/
theorem nonsingular_fiber_ratio_eliminant {K L : Type*} [Field K] [Field L] [IsAlgClosed L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
      (Matrix.of fun i j => eval₂ φ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  apply defined_fiber_ratio_eliminant φ g A B hd hg hA hB hgt hAt hBt
  apply (finite_nonsingular_roots (fun i => map φ (g i))).subset
  intro x hx
  refine ⟨fun i => ?_, ?_⟩
  · simpa only [← eval₂_eq_eval_map] using hx.1 i
  · simpa only [pderiv_map, ← eval₂_eq_eval_map] using hsimple x hx.1 hx.2

/-- The equation produced over the geometric fiber holds in the arithmetic function
field itself, by injectivity of its embedding in the algebraic closure. -/
theorem nonsingular_fiber_ratio_eliminant_over_field {K L : Type*} [Field K] [Field L]
    {h d e : ℕ} (φ : Polynomial K →+* L)
    (g : Fin h → MvPolynomial (Fin h) (Polynomial K)) (A B : MvPolynomial (Fin h) (Polynomial K))
    (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d) (hA : A.totalDegree ≤ d)
    (hB : B.totalDegree ≤ d) (hgt : ∀ i m, ((g i).coeff m).natDegree ≤ e)
    (hAt : ∀ m, (A.coeff m).natDegree ≤ e) (hBt : ∀ m, (B.coeff m).natDegree ≤ e)
    (hsimple : let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
      ∀ x : Fin h → AlgebraicClosure L, (∀ i, eval₂ ψ x (g i) = 0) → eval₂ ψ x B ≠ 0 →
        (Matrix.of fun i j => eval₂ ψ x (pderiv j (g i))).det ≠ 0) :
    ∃ Q : Polynomial (Polynomial K), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ j, (Q.coeff j).natDegree ≤ eliminantWidth (h+1) (d+1) * e) ∧
      ∀ x : Fin h → L, (∀ i, eval₂ φ x (g i) = 0) → eval₂ φ x B ≠ 0 →
        Q.eval₂ φ (eval₂ φ x A / eval₂ φ x B) = 0 := by
  let incl := algebraMap L (AlgebraicClosure L)
  obtain ⟨Q, hQ, hW, ht, hr⟩ := nonsingular_fiber_ratio_eliminant (incl.comp φ)
    g A B hd hg hA hB hgt hAt hBt hsimple
  refine ⟨Q, hQ, hW, ht, fun x hx hb => incl.injective ?_⟩
  have he (p : MvPolynomial (Fin h) (Polynomial K)) :
      eval₂ (incl.comp φ) (incl ∘ x) p = incl (eval₂ φ x p) :=
    (eval₂_comp_left incl φ x p).symm
  have hr' := hr (incl ∘ x) (fun i => (he _).trans ((congrArg incl (hx i)).trans (map_zero _)))
    (by rw [he]; exact (map_ne_zero_iff _ incl.injective).2 hb)
  rwa [Polynomial.hom_eval₂, map_div₀, ← he, ← he, map_zero]

/-- A polynomial exponent bounds the value-degree cutoff when the input degree has
at most `b+1` bits. The extra variable is the inverse of the denominator. -/
theorem ratioEliminant_width_le {h d b : ℕ} (hd : d ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) ≤ 2 ^ (((b+2) * (4*(h+3)) + 2) * (h+1)) := by
  let k := 4 * (h+3)
  have h₁ : d+1 ≤ 2 ^ (b+1) := by rw [pow_succ]; have := Nat.two_pow_pos b; omega
  have h₂ : 2*(d+1) ≤ 2 ^ (b+2) := by rw [pow_succ' 2 (b+1)]; omega
  have hm : (2*(d+1))^k ≤ 2 ^ ((b+2)*k) := by
    rw [pow_mul 2 (b+2) k]
    exact Nat.pow_le_pow_left h₂ _
  have hn : d+1 ≤ 2 ^ ((b+2)*k) := by
    have hpos : 1 ≤ k := by dsimp [k]; omega
    exact h₁.trans (Nat.pow_le_pow_right (by decide) (by nlinarith only [hpos]))
  have hbase : (2*(d+1))^k + (d+1) + 1 ≤ 2 ^ ((b+2)*k + 2) := by
    rw [pow_add]
    have := Nat.two_pow_pos ((b+2)*k)
    omega
  rw [pow_mul]
  exact Nat.pow_le_pow_left hbase _

/-- The parameter-degree cutoff also has polynomial bit length, including the input
parameter degree factor in the Macaulay determinant. -/
theorem ratioEliminant_parameterDegree_le {h d e b : ℕ} (hd : d ≤ 2 ^ b) (he : e ≤ 2 ^ b) :
    eliminantWidth (h+1) (d+1) * e ≤ 2 ^ ((((b+2) * (4*(h+3)) + 2) * (h+1)) + b) := by
  rw [pow_add]
  exact Nat.mul_le_mul (ratioEliminant_width_le hd) he

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueCartierIteration

/-!
# Iteration of the branch change-of-coordinates formula

Lemma 10.2 can be verified first for the characteristic power. At each successive
iteration, the pullout identity on the ambient chart adds the missing equation
powers. This gives exactly the exponent `p^u − 1` in every equation of the chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox
open scoped LaurentSeries BigOperators

variable {σ ι E K : Type*} [Field E] [Field K]

/-- Two successive extractions on a branch have the product Frobenius power. -/
theorem branchCartier_comp (p u v : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p u (cartier p v D) = cartier p (u + v) D := by
  ext i
  simp only [cartier_coeff, iterateFrobeniusEquiv_symm_add_apply]
  congr 3
  simp only [pow_add, Nat.cast_mul]
  ring

/-- At the zeroth Frobenius iterate the Laurent polynomial coefficient operator is the identity. -/
theorem ambientCartier_iter_zero (p : ℕ) [ExpChar E p] [PerfectRing E p] (f : Laurent σ E) :
    ambientCartier p 0 f = f := by
  ext e
  rw [ambientCartier_coeff]
  apply (iterateFrobeniusEquiv E p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  congr 1
  funext i
  simp [sourceIndex]

/-- At the zeroth Frobenius iterate the Laurent series coefficient operator is the identity. -/
theorem branchCartier_iter_zero (p : ℕ) [ExpChar K p] [PerfectRing K p] (D : LaurentSeries K) :
    cartier p 0 D = D := by
  ext i
  rw [cartier_coeff]
  apply (iterateFrobeniusEquiv K p 0).injective
  rw [RingEquiv.apply_symm_apply, iterateFrobeniusEquiv_def, pow_zero, pow_one]
  simp

private theorem equationProduct_eq_pow [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) :
    equationProduct q g = (toLaurent (∏ i, g i)) ^ (q - 1) := by
  rw [equationProduct, Finset.prod_pow, map_pow]

/-- The two weights before two ambient extractions give precisely the equation product
for their combined exponent. -/
theorem ambientCartier_equations_comp [Fintype ι] (p u v : ℕ)
    [ExpChar E p] [PerfectRing E p] (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E) :
    ambientCartier p u (ambientCartier p v (f * equationProduct (p ^ v) g) *
      equationProduct (p ^ u) g) =
    ambientCartier p (u + v) (f * equationProduct (p ^ (u + v)) g) := by
  simp only [equationProduct_eq_pow]
  let G := toLaurent (∏ i, g i)
  let a := p ^ u - 1
  let b := p ^ v - 1
  change ambientCartier p u (ambientCartier p v (f * G^b) * G^a) =
    ambientCartier p (u + v) (f * G ^ (p ^ (u + v) - 1))
  have hexp : a * p ^ v + b = p ^ (u + v) - 1 := by
    have hu := expChar_pow_pos E p u
    have hv := expChar_pow_pos E p v
    have ha : a + 1 = p ^ u := Nat.sub_add_cancel hu
    have hb : b + 1 = p ^ v := Nat.sub_add_cancel hv
    rw [pow_add, ← ha, add_mul, one_mul]
    omega
  rw [mul_comm _ (G ^ a), ← ambientCartier_pow_mul, ambientCartier_comp, ← pow_mul, ← hexp,
    pow_add]
  ring_nf

/-- The characteristic-power case of (10.2) implies all positive iterates, for the same
branch differential, chart equations and coefficient embedding. -/
theorem branch_formula_iterate [Fintype σ] [Fintype ι] (p : ℕ)
    [ExpChar E p] [PerfectRing E p] [ExpChar K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) (f : Mixed σ E) : ∃ z : Mixed σ E,
      mixedToLaurent z = ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  induction u with
  | zero => exact ⟨f, by simp [equationProduct_eq_pow, ambientCartier_iter_zero],
      by rw [branchCartier_iter_zero]⟩
  | succ u ih =>
    obtain ⟨z, hpoly, hbranch⟩ := ih
    obtain ⟨w, hpol', hbranch'⟩ := step z
    refine ⟨w, ?_, ?_⟩
    · rw [hpol', hpoly, ambientCartier_equations_comp, Nat.add_comm 1 u]
    · rw [Nat.add_comm u 1, ← branchCartier_comp, hbranch, hbranch']

/-- The iterated formula supplies the change-of-coordinates input to the actual matrix pins. -/
theorem pin_compatibility_iterate [Fintype σ] [Fintype ι] (p : ℕ) [Fact p.Prime]
    [CharP E p] [PerfectRing E p] [CharP K p] [PerfectRing K p]
    (g : ι → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries K)
    (x : σ → LaurentSeries K) (t : (LaurentSeries K)ˣ) (η₀ : LaurentSeries K)
    (step : ∀ f : Mixed σ E, ∃ z : Mixed σ E,
      mixedToLaurent z =
        ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀)
    (u : ℕ) : ResiduePins.CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom := by
  intro f
  obtain ⟨z, hpoly, hbranch⟩ := branch_formula_iterate p g φ x t η₀ step u f
  change ResiduePins.evaluate φ x t (ambientCartier p u
    (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ = _
  rw [← hpoly, ResiduePins.evaluate_embed, hbranch]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueApproximationParameter

/-! # Passing from `E(t)(x)` to the mixed residue test

The curve equations construct the root field over the fraction field of
`E[t]`. The mixed test uses the same field generated over `E` by `t` and the
root coordinates. This file verifies that passage and uses the actual
vanishing of `t` in the discrete valuation ring to produce the test.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing
open scoped Polynomial

variable {E K ι : Type*} [Field E] [Field K] [Algebra E K] [Algebra E[X] K]
  [IsScalarTower E E[X] K] [Algebra (FractionRing E[X]) K] [IsScalarTower E[X] (FractionRing E[X]) K]

/-- Generators over the rational function field together with its parameter generate over `E`. -/
theorem parameter_adjoin_eq_top (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤) :
    IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x)) = ⊤ := by
  let A := IntermediateField.adjoin E (insert (algebraMap E[X] K Polynomial.X) (Set.range x))
  have ht : algebraMap E[X] K Polynomial.X ∈ A := IntermediateField.subset_adjoin _ _ (by simp)
  have hpoly (g : E[X]) : algebraMap E[X] K g ∈ A := by
    induction g using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add]; exact A.add_mem ha hb
    | monomial n a =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
      exact A.mul_mem (by rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]; exact A.algebraMap_mem a)
        (A.toSubring.pow_mem ht n)
  have hrat (w : FractionRing E[X]) : algebraMap _ K w ∈ A := by
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective E[X] w
    rw [map_div₀, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]
    exact A.div_mem (hpoly _) (hpoly _)
  let A' : IntermediateField (FractionRing E[X]) K := { A.toSubfield with algebraMap_mem' := hrat }
  have htop : ⊤ ≤ A' := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin E _ (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
  exact top_unique fun z _ => htop (show z ∈ (⊤ : IntermediateField (FractionRing E[X]) K) from trivial)

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Algebra O K] [IsFractionRing O K]

attribute [local instance] branchPrimeAlgebra

/-- Trace-one mixed Laurent test for the parameter used by the actual algebraic root equations. -/
theorem parameter_trace_one_mixed [Fintype ι] (x : ι → K)
    (hgen : IntermediateField.adjoin (FractionRing E[X]) (Set.range x) = ⊤)
    (t : Kˣ) (ht : (t : K) = algebraMap E[X] K Polynomial.X)
    (u : O) (hu : algebraMap O K u = (t : K)) (hz : residue O u = 0)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : Mixed ι E, tracedRes p (mixedEval (ρ.comp (algebraMap E K)) (ρ ∘ x)
      (Units.map ρ.toMonoidHom t) f * η) = 1 := by
  apply exists_trace_one_mixed p π hπ x t _ _ η hη
  · rw [ht]; exact parameter_adjoin_eq_top x hgen
  · rw [← hu]
    exact branchLaurentExpansion_pos p π hπ K u (fun h => t.ne_zero (hu.symm.trans (h ▸ map_zero _))) hz

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionWitnesses

/-!
# Product of the local signed crossing verifiers

A global witness contains one path for each crossing. Adjacent verifiers
read the same occupation mask. Their signed weights multiply, and the sum
over their private choices gives the product of the local table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.Crossing MvPolynomial

/-- Local verifier for each factor in the orientation and side in question. -/
abbrev Checkers {m d : ℕ} (w : WireStates (leastEnergy m) (2^m)) (left : Bool)
    (b : Fin d → Bool) := ∀ i : Fin d, Checker w (i.val * leastEnergy m) (!(b i.rev))
      (if b i.rev then left else !left)

/-- The ordinal of a checked occupancy mask under the include-or-exclude ranking. -/
noncomputable def maskIndex (E : ℕ) : StateIndex.ValidMask E ≃ Fin (stateCountAt E) :=
  (StateIndex.validMaskEquiv E).trans (StateIndex.energyStateEquiv E)

variable {m d p : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- One occupation mask at each energy boundary, including the last state on the cut. -/
abbrev States (d H : ℕ) := (i : Fin (d+1)) → StateIndex.ValidMask (i.val * H)

/-- All private local guesses, kept in separate bit blocks. -/
abbrev LocalGuesses (f : Checkers w left b) := (i : Fin d) → Fin (f i).guesses → Bool

/-- Query bits for a single stage of the chain. -/
noncomputable def stageQuery (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) : Query (2^m) (leastEnergy m) (i.val * leastEnergy m) → Bool :=
  queryBits (x i.rev) (j i.rev) (StateIndex.validMaskEquiv _ (v i.castSucc))
    (nextState rankedStates i.val (leastEnergy m) (maskIndex _ (v i.succ)))

/-- Signed Boolean outputs of one local path, with shared occupancy inputs. -/
noncomputable def stageFlags (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m))
    (a : LocalGuesses f) (i : Fin d) : Bool → Bool :=
  (f i).frame.eval (Sum.elim (stageQuery i x j v) (a i))

/-- The signed value of the whole witness is the product of the local signed values. -/
noncomputable def pathSign (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) (a : LocalGuesses f) : ℤ :=
  ∏ i, signValue (stageFlags f x j v a i)

private theorem sum_paths (f : Checkers w left b) (x : Fin d → Fin (2^m))
    (j : Fin d → Fin (2*leastEnergy m)) (v : States d (leastEnergy m)) :
    ∑ a : LocalGuesses f, pathSign f x j v a =
      chainWeight w left b x j (fun i => maskIndex _ (v i)) := by
  rw [chainWeight]
  simp only [pathSign, stageFlags]
  rw [← Fintype.prod_sum (fun (i : Fin d) (a : Fin (f i).guesses → Bool) =>
    signValue ((f i).frame.eval (Sum.elim (stageQuery i x j v) a)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [sideFactor_numbered]
  simp only [stageQuery, Checker.correct, rankedStates, maskIndex,
    Fin.val_castSucc, Fin.val_succ, Equiv.trans_apply, Equiv.symm_apply_apply]

/-- The fused side polynomial is the weighted sum of the explicitly indexed
terminal words, mode labels, admissible masks and local Boolean witnesses. -/
theorem polynomial_signed_paths (R : Type*) [CommRing R] (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m) :
    sidePolynomial (binarySideTensor R w addr left b) =
    ∑ x : Fin d → Fin (2^m), ∑ j : Fin d → Fin (2*leastEnergy m),
      ∑ v : States d (leastEnergy m), ∑ a : LocalGuesses f,
        (pathSign f x j v a : MvPolynomial _ R) *
          sideMonomial R x (binaryBridge addr (j,maskIndex _ (v (Fin.last d)))) := by
  rw [binarySide_polynomial]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro j _
  let e := Equiv.piCongrRight (fun i : Fin (d+1) => maskIndex (i.val * leastEnergy m))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_mul, ← Int.cast_sum, sum_paths]
  rfl

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end
