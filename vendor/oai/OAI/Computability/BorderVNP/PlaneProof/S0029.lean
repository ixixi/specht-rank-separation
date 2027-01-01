module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Group.Circle
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchBadLocus

/-! # An effective hypersurface avoiding the bad generic fibers in §9.2

The rational map ψ and a nonzero regular function δ on its graph satisfy a bounded
relation. Remove all powers of the distinguished variable corresponding to δ. Its
constant coefficient is a nonzero polynomial on the target and its pullback is an
explicit multiple of δ in the graph algebra. This applies both to the chart boundary
and to the cleared Jacobian numerator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K L : Type*} [Field K] [Field L] [Algebra K L] {m d : ℕ}

private theorem eval_split (g : Fin m → L) (δ : L) (W : MvPolynomial (Fin (m+1)) K) :
    Polynomial.eval₂ (aeval g).toRingHom δ (finSuccEquiv K m W) = aeval (Fin.cons δ g) W := by
  have he : (Polynomial.eval₂RingHom (aeval g).toRingHom δ).comp (finSuccEquiv K m).toRingHom =
      (aeval (Fin.cons δ g)).toRingHom := by
    apply ringHom_ext
    · intro k
      simp [finSuccEquiv_apply]
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simp [finSuccEquiv_X_zero]
      · simp [finSuccEquiv_X_succ]
  exact DFunLike.congr_fun he W

/-- From a relation in a nonzero graph function and a target map, extract a nonzero
equation cutting out the image of the zero locus of that function. The multiplier is a
polynomial in the graph function and target coordinates, so the identity specializes at
every graph point. -/
theorem bad_locus_of_relation (g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (W : MvPolynomial (Fin (m+1)) K) (hW : W ≠ 0) (hz : aeval (Fin.cons δ g) W = 0) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ W.totalDegree ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  let split := finSuccEquiv K m
  let P := split W
  have hP : P ≠ 0 := (map_ne_zero_iff split split.injective).mpr hW
  obtain ⟨Q, he, hQ⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd P hP 0
  simp only [map_zero, sub_zero] at he hQ
  have hf : Q.coeff 0 ≠ 0 := fun h => hQ (Polynomial.X_dvd_iff.mpr h)
  let ev := Polynomial.eval₂RingHom (aeval (R := K) g).toRingHom δ
  have hX : ev Polynomial.X = δ := Polynomial.eval₂_X _ _
  have hC (p) : ev (Polynomial.C p) = aeval g p := Polynomial.eval₂_C _ _
  have heval (V : MvPolynomial (Fin (m+1)) K) : ev (split V) = aeval (Fin.cons δ g) V :=
    eval_split g δ V
  have hzP : ev P = 0 := (heval W).trans hz
  have hzQ : ev Q = 0 := by
    rw [he, map_mul, map_pow, hX] at hzP
    exact (mul_eq_zero.mp hzP).resolve_left (pow_ne_zero _ hδ)
  have hdvd : split.symm Q ∣ W := by
    have hp : Q ∣ P := by rw [he]; exact dvd_mul_left Q _
    simpa [P] using map_dvd split.symm hp
  have hc : (split (split.symm Q)).coeff 0 ≠ 0 := by simpa using hf
  have hdeg := totalDegree_coeff_finSuccEquiv_add_le (split.symm Q) 0 hc
  change ((split (split.symm Q)).coeff 0).totalDegree + 0 ≤ _ at hdeg
  rw [split.apply_symm_apply, Nat.add_zero] at hdeg
  refine ⟨Q.coeff 0, hf, hdeg.trans (totalDegree_le_of_dvd_of_isDomain hdvd hW),
    split.symm (-Q.divX), ?_⟩
  have h := congrArg ev (Polynomial.X_mul_divX_add Q)
  rw [map_add, map_mul, hzQ, hX, hC] at h
  rw [← heval, split.apply_symm_apply, map_neg, mul_neg]
  exact eq_neg_of_add_eq_zero_right h

/-- A degree-bounded nonzero polynomial excludes all images of the exceptional set `δ = 0`
for an `m`-parameter rational map to `m` coordinates. -/
theorem rational_bad_locus [Infinite K] (x g : Fin m → L) (δ : L) (hδ : δ ≠ 0)
    (den : MvPolynomial (Fin m) K) (num : Fin (m+1) → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hfrac : ∀ i, (Fin.cons δ g : Fin (m+1) → L) i * aeval x den = aeval x (num i)) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧
      f.totalDegree ≤ perronSimplexBound (m+1) (d+1) ∧
      ∃ q : MvPolynomial (Fin (m+1)) K, aeval g f = δ * aeval (Fin.cons δ g) q := by
  obtain ⟨W, hW, hWd, hz⟩ := rational_perron_relation x (Fin.cons δ g) den num hden hd hn hfrac
  obtain ⟨f, hf, hfd, hq⟩ := bad_locus_of_relation g δ hδ W hW hz
  exact ⟨f, hf, hfd.trans hWd, hq⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchGraph

/-!
# A finite parameter chart above each boundary value

Proposition 9.2 closes the graph of the coefficient map in projective parameter space
times affine output space. The valuative description yields its nonempty fiber over a
boundary value directly. Choose a largest homogeneous parameter in the valuation and
divide all homogeneous coordinates by it. The resulting chart entries and all outputs
lie in the same valuation ring. The residue point gives a proper ideal of the graph,
and the Nullstellensatz supplies a point of this fiber over the original closed field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogeneous coordinates of the generic point of parameter space. -/
noncomputable def homogeneousParameters (σ K : Type*) [Field K] :
    Option σ → ParameterField σ K :=
  fun j => j.elim 1 (fun i => algebraMap _ _ (X i : MvPolynomial σ K))

/-- The chart of the graph is defined by all relations on the ratios of homogeneous
parameters and the generic coefficient outputs. One chart coordinate is identically one. -/
noncomputable def graphChartMap {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →+* ParameterField σ K :=
  eval₂Hom ((genericTable Y).comp C)
    (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
      (fun i => genericTable Y (X i)))

/-- A valuation chooses a standard projective chart in which all parameters are regular. -/
theorem exists_chart_in_valuation {σ L : Type*} [Finite σ] [Field L] (V : ValuationSubring L)
    (u : Option σ → L) (hu : u none = 1) :
    ∃ k, u k ≠ 0 ∧ ∀ j, u j / u k ∈ V := by
  classical
  let := Fintype.ofFinite σ
  obtain ⟨k, _, hk⟩ := Finset.univ.exists_max_image (V.valuation ∘ u) Finset.univ_nonempty
  have h : 1 ≤ V.valuation (u k) := by simpa [hu] using hk none (Finset.mem_univ _)
  have hp : 0 < V.valuation (u k) := zero_lt_one.trans_le h
  refine ⟨k, fun hz => ?_, fun j => ?_⟩
  · simp [hz] at hp
  · rw [← V.valuation_le_one_iff, map_div₀, div_le_one₀ hp]
    exact hk j (Finset.mem_univ _)

/-- Above a boundary output there is a point on the closed graph in some standard
projective chart. The point solves every relation on that chart, has its chosen
chart coordinate equal to one, and has precisely the prescribed output coordinates. -/
theorem exists_graphChart_point {σ ι K : Type*} [Field K] [IsAlgClosed K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (c : ι → K)
    (hc : c ∈ imageClosure (Set.range (fun a : σ → K => fun i => eval a (Y i)))) :
    ∃ (k : Option σ) (z : Option σ → K), homogeneousParameters σ K k ≠ 0 ∧ z k = 1 ∧
      Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) := by
  classical
  obtain ⟨V, hV, hm⟩ := (mem_imageClosure_iff_valuation Y c).mp hc
  let u := homogeneousParameters σ K
  obtain ⟨k, hk, hu⟩ := exists_chart_in_valuation V u rfl
  let f := genericTable Y
  let scalar : K →+* V := (f.comp C).codRestrict V.toSubring fun a => hV ⟨C a, rfl⟩
  let zy : Option σ ⊕ ι → V :=
    Sum.elim (fun j => ⟨u j / u k, hu j⟩) (fun i => ⟨f (X i), hV ⟨X i, rfl⟩⟩)
  let lift := eval₂Hom scalar zy
  have hh : V.subtype.comp lift = graphChartMap Y k := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_C]
      rfl
    · intro a
      simp only [RingHom.comp_apply, lift, graphChartMap, eval₂Hom_X']
      cases a <;> rfl
  let res := (IsLocalRing.residue V).comp lift
  obtain ⟨M, hM, hRM⟩ := (RingHom.ker res).exists_le_maximal (RingHom.ker_ne_top res)
  obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hM
  have hex (P : MvPolynomial (Option σ ⊕ ι) K) (hP : res P = 0) : aeval x P = 0 := by
    apply (mem_vanishingIdeal_singleton_iff x P).mp
    rw [← hx]
    exact hRM hP
  have kernel (P : MvPolynomial (Option σ ⊕ ι) K) (hP : graphChartMap Y k P = 0) :
      res P = 0 := by
    have hz : lift P = 0 := Subtype.ext (by change (V.subtype.comp lift) P = 0; rwa [hh])
    simp [res, hz]
  have hfirst : x (.inl k) = 1 := by
    have h := hex (X (.inl k) - 1) (kernel _ (by
      rw [map_sub, map_one]; unfold graphChartMap; rw [eval₂Hom_X'];
      exact sub_eq_zero.mpr (div_self hk)))
    simpa [sub_eq_zero] using h
  have hy (i : ι) : x (.inr i) = c i := by
    have h := hex (X (.inr i) - C (c i)) (by
      change IsLocalRing.residue V (lift _) = 0
      rw [IsLocalRing.residue_eq_zero_iff]
      apply V.coe_mem_nonunits_iff.mp
      change V.subtype.comp lift _ ∈ V.nonunits
      rw [hh]
      rw [map_sub]; unfold graphChartMap; rw [eval₂Hom_X', eval₂Hom_C]
      simpa only [eval_X, Sum.elim_inr, RingHom.comp_apply] using hm (X i))
    simpa [sub_eq_zero] using h
  refine ⟨k, x ∘ Sum.inl, hk, hfirst, ?_⟩
  have hxzc : Sum.elim (x ∘ Sum.inl) c = x := by
    funext j
    cases j with
    | inl i => rfl
    | inr i => exact (hy i).symm
  rw [hxzc]
  exact fun P hP => hex P (kernel P hP)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchDegree

/-! # Effective separating equations for polynomial images

Lemma 9.1 uses a singly exponential degree cutoff independent of the number of output
coordinates. We obtain such a cutoff by polynomial graph normalization and Perron's
monomial count. The argument applies to parameter maps over every infinite field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

/-- A point distinguished from a polynomial image by any formal relation is distinguished
by a relation of singly exponential degree in the number of parameters. -/
theorem bounded_separating_relation {I K : Type*} [Field K] [Infinite K] [Fintype I]
    {h d : ℕ} (Y : I → MvPolynomial (Fin h) K) (c : I → K) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    ∃ f : MvPolynomial I K, f.totalDegree ≤ 2 * perronSimplexBound (h+1) (d+1) ∧
      aeval Y f = 0 ∧ eval c f = 1 := by
  obtain ⟨Q, U, hQ, hU, hmon, hz⟩ := monic_relation_in_span (realizedDifferences Y c)
    (X 0) (parameter_mem_graph Y c q hq hc) (by simp) (realizedDifferences_degree Y hd c) (by omega)
  obtain ⟨f, hdeg, hf, hfc⟩ := extract_separator Y c Q U hQ hmon hz
  exact ⟨f, hdeg.trans (Nat.mul_le_mul_left 2 hU), hf, hfc⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueAmbientJet

/-!
# Top coefficients of truncated parameter jets

A linear functional reading the top monomial in a box of truncated variables also
reads the same coefficient after translation of polynomials of degree less than
the truncation order in each coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped BigOperators
open ResidueBox

variable {ι σ K B A : Type*}

/-- Translation by constants preserves the coefficient of the top box monomial on reduced
representatives. The hypothesis describes the values of the coefficient functional on the
monomial basis. -/
theorem jet_top_translate [Fintype ι] [CommRing B] [CommRing A] [Algebra B A]
    (n : ℕ) (top : A →ₗ[B] B) (v : ι → B) (ε : ι → A)
    (hbasis : ∀ b : ι → ℕ, (∀ i, b i ≤ n) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => n) then 1 else 0)
    (r : ι → ℕ) (hr : ∀ i, r i ≤ n) :
    top (∏ i, (algebraMap B A (v i) + ε i) ^ r i) = if r = (fun _ => n) then 1 else 0 := by
  classical
  let s := Fintype.piFinset fun i => Finset.range (r i + 1)
  let c (b : ι → ℕ) := ∏ i, (v i ^ (r i - b i)) * (r i).choose (b i)
  have expand : (∏ i, (algebraMap B A (v i) + ε i) ^ r i) =
      ∑ b ∈ s, algebraMap B A (c b) * ∏ i, ε i ^ b i := by
    simp only [add_comm (algebraMap B A _), add_pow, Finset.prod_univ_sum, s]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [c]
    rw [map_prod, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    rw [map_mul, map_natCast, map_pow]
    ring
  rw [expand, map_sum]
  have term (b : ι → ℕ) (hb : b ∈ s) :
      top (algebraMap B A (c b) * ∏ i, ε i ^ b i) =
        c b * (if b = (fun _ => n) then 1 else 0) := by
    rw [← Algebra.smul_def, map_smul, smul_eq_mul, hbasis]
    intro i
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
    exact Nat.le_trans (by omega) (hr i)
  by_cases h : r = (fun _ => n)
  · subst r
    rw [ite_eq_left rfl, Finset.sum_eq_single_of_mem (fun _ : ι => n)
      (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
    · rw [term _ (Fintype.mem_piFinset.mpr (fun _ => Finset.mem_range.mpr (Nat.lt_succ_self _)))]
      simp [c]
    · intro b hb hn
      simp [term b hb, hn]
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro b hb
    have hbn : b ≠ (fun _ => n) := by
      intro he
      apply h
      funext i
      have hi := Finset.mem_range.mp (Fintype.mem_piFinset.mp hb i)
      rw [congrFun he i] at hi
      exact le_antisymm (hr i) (by omega)
    simp [term b hb, hbn]

/-- The chart algebra polynomial in the parameter variables and Laurent in the base parameter. -/
abbrev Mixed (σ K : Type*) [CommSemiring K] := AddMonoidAlgebra K ((σ → ℕ) × ℤ)

/-- The exponent embedding distinguishes the invertible parameter from the polynomial variables. -/
def mixedIndex : ((σ → ℕ) × ℤ) →+ Exponent σ where
  toFun e := fun i => i.elim e.2 (fun k => (e.1 k : ℤ))
  map_zero' := by funext i; cases i <;> simp
  map_add' x y := by funext i; cases i <;> simp

/-- Embedding of the mixed chart algebra in the full algebra of signed exponent vectors. -/
noncomputable def mixedToLaurent [CommSemiring K] : Mixed σ K →+* Laurent σ K :=
  AddMonoidAlgebra.mapDomainRingHom K mixedIndex

/-- Distinct mixed Laurent polynomials remain distinct in the full Laurent algebra. -/
theorem mixedToLaurent_injective [CommSemiring K] :
    Function.Injective (mixedToLaurent (K := K) (σ := σ)) := by
  apply AddMonoidAlgebra.mapDomain_injective
  intro x y h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- The embedding preserves individual chart monomials and coefficients. -/
theorem mixedToLaurent_single [CommSemiring K] (e : (σ → ℕ) × ℤ) (c : K) :
    mixedToLaurent (AddMonoidAlgebra.single e c) = AddMonoidAlgebra.single (mixedIndex e) c :=
  AddMonoidAlgebra.mapDomain_single

/-- The value of a monomial, with integer powers at the unit parameter. -/
def mixedMonomial [Fintype σ] [CommRing B] (v : σ → B) (t : Bˣ) :
    Multiplicative ((σ → ℕ) × ℤ) →* B where
  toFun e := (↑(t ^ e.toAdd.2) : B) * ∏ i, v i ^ e.toAdd.1 i
  map_one' := by simp
  map_mul' e d := by
    change (↑(t ^ (e.toAdd.2 + d.toAdd.2)) : B) * ∏ i, v i ^ (e.toAdd.1 i + d.toAdd.1 i) = _
    simp only [zpow_add, Units.val_mul, pow_add, Finset.prod_mul_distrib]
    ring

/-- Evaluation on the affine chart, permitting the polynomial variables to vanish. -/
noncomputable def mixedEval [Fintype σ] [CommRing K] [CommRing B]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) : Mixed σ K →+* B :=
  AddMonoidAlgebra.liftNCRingHom φ (mixedMonomial v t) (fun _ _ => Commute.all _ _)

/-- Formula for evaluation on a single chart monomial. -/
theorem mixedEval_single [Fintype σ] [CommRing K] [CommRing B] (φ : K →+* B)
    (v : σ → B) (t : Bˣ) (e : (σ → ℕ) × ℤ) (c : K) :
    mixedEval φ v t (AddMonoidAlgebra.single e c) = φ c * ((↑(t ^ e.2) : B) * ∏ i, v i ^ e.1 i) :=
  AddMonoidAlgebra.liftNCRingHom_single ..

/-- Evaluation commutes with a homomorphism of the target rings, including on negative
powers of the base parameter. -/
theorem mixedEval_map [Fintype σ] [CommRing K] [CommRing B] [CommRing A]
    (φ : K →+* B) (ψ : B →+* A) (v : σ → B) (t : Bˣ) (f : Mixed σ K) :
    ψ (mixedEval φ v t f) =
      mixedEval (ψ.comp φ) (fun i => ψ (v i)) (Units.map ψ.toMonoidHom t) f := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg]
  | single e c =>
    rw [mixedEval_single, mixedEval_single, map_mul, map_mul, map_prod]
    simp only [map_pow, RingHom.comp_apply]
    have ht := congrArg Units.val (map_zpow (Units.map ψ.toMonoidHom) t e.2)
    rw [← ht]
    rfl

private theorem mixedEval_jet_pow [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar A p] (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ)
    (ε : Option σ → A) (hτ : (τ : A) = algebraMap B A (t : B) + ε none)
    (hε : ∀ i, ε i ^ p ^ u = 0) (f : Mixed σ K) :
    (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) ^ p ^ u =
      algebraMap B A ((mixedEval φ v t f) ^ p ^ u) := by
  let T := iterateFrobenius A p u
  rw [map_pow (algebraMap B A)]
  change T (mixedEval _ _ _ _) = T (algebraMap B A (mixedEval φ v t f))
  rw [mixedEval_map, mixedEval_map φ (algebraMap B A), mixedEval_map]
  congr 2
  · funext i
    change (algebraMap B A (v i) + ε (some i)) ^ p ^ u = (algebraMap B A (v i)) ^ p ^ u
    rw [add_pow_expChar_pow, hε, add_zero]
  · apply Units.ext
    change (τ : A) ^ p ^ u = (algebraMap B A (t : B)) ^ p ^ u
    rw [hτ, add_pow_expChar_pow, hε, add_zero]

/-- The ambient top coefficient after jet evaluation is the Frobenius power of the
point evaluation of `Λ_q f`. The ordinary chart coordinates may vanish, and the base
parameter may have negative exponents. The nilpotents and the functional can belong
to any truncated algebra satisfying the monomial basis identities. -/
theorem ambient_top_jet [Fintype σ] [Field K] [CommRing B] [CommRing A] [Algebra B A]
    (p u : ℕ) [ExpChar K p] [PerfectRing K p] [ExpChar B p] [ExpChar A p]
    (φ : K →+* B) (v : σ → B) (t : Bˣ) (τ : Aˣ) (ε : Option σ → A)
    (hτ : (τ : A) = algebraMap B A (t : B) + ε none) (hε : ∀ i, ε i ^ p ^ u = 0)
    (top : A →ₗ[B] B) (hbasis : ∀ b : Option σ → ℕ, (∀ i, b i ≤ p ^ u - 1) →
      top (∏ i, ε i ^ b i) = if b = (fun _ => p ^ u - 1) then 1 else 0) (f : Mixed σ K) :
    ∃ g : Mixed σ K, mixedToLaurent g = ambientCartier p u (mixedToLaurent f) ∧
      top (mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ f) =
        (mixedEval φ v t g) ^ p ^ u := by
  classical
  let q := p ^ u
  have hq : 0 < q := expChar_pow_pos K p u
  let jet := mixedEval ((algebraMap B A).comp φ) (fun i => algebraMap B A (v i) + ε (some i)) τ
  let point := mixedEval φ v t
  change ∃ g : Mixed σ K, _ ∧ top (jet f) = (point g) ^ q
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, by simp [ambientCartier_zero], by simp [zero_pow hq.ne']⟩
  | add f h hf hh =>
    obtain ⟨g, hg, ht⟩ := hf
    obtain ⟨k, hk, hu⟩ := hh
    exact ⟨g + k, by rw [map_add, map_add, ambientCartier_add, hg, hk],
      by rw [map_add, map_add, ht, hu, map_add, add_pow_expChar_pow (p := p)]⟩
  | single e c =>
    let d : (σ → ℕ) × ℤ := (fun i => e.1 i / q, e.2 / q)
    let r : Option σ → ℕ := fun i => i.elim (e.2 % q).toNat (fun k => e.1 k % q)
    let m : (σ → ℕ) × ℤ := (fun i => r (some i), r none)
    let D : Mixed σ K := AddMonoidAlgebra.single d ((iterateFrobeniusEquiv K p u).symm c)
    let M : Mixed σ K := AddMonoidAlgebra.single m 1
    have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
    have hrt : (r none : ℤ) = e.2 % q := Int.toNat_of_nonneg (Int.emod_nonneg _ hq'.ne')
    have hr (i : Option σ) : r i < q := by
      cases i with
      | none =>
        exact_mod_cast hrt.trans_lt (Int.emod_lt_of_pos _ hq')
      | some k => exact Nat.mod_lt _ hq
    have hfact : D ^ q * M = AddMonoidAlgebra.single e c := by
      rw [show D = AddMonoidAlgebra.single d _ by rfl, AddMonoidAlgebra.single_pow,
        show M = AddMonoidAlgebra.single m _ by rfl, AddMonoidAlgebra.single_mul_single, mul_one]
      congr 1
      · apply Prod.ext
        · funext i
          change q • (e.1 i / q) + e.1 i % q = e.1 i
          rw [nsmul_eq_mul, add_comm]
          exact Nat.mod_add_div (e.1 i) q
        · change q • (e.2 / (q : ℤ)) + (r none : ℤ) = e.2
          rw [nsmul_eq_mul, hrt, Int.mul_ediv_add_emod]
      · exact (iterateFrobeniusEquiv K p u).apply_symm_apply _
    have hindex : mixedIndex m = fun i => (r i : ℤ) := by funext i; cases i <;> rfl
    have hM : ambientCartier p u (mixedToLaurent M) =
        if r = (fun _ => q - 1) then 1 else 0 := by
      change ambientCartier p u (mixedToLaurent (AddMonoidAlgebra.single m 1)) = _
      rw [mixedToLaurent_single, hindex]
      rw [ambientCartier_reduced_single p u r hr]
      dsimp only [q]
      split_ifs <;> rfl
    have htop : top (jet M) = if r = (fun _ => q - 1) then 1 else 0 := by
      have heval : jet M =
          ∏ i : Option σ, (algebraMap B A (i.elim (t : B) v) + ε i) ^ r i := by
        rw [Fintype.prod_option, show jet M = _ from mixedEval_single _ _ _ m (1 : K)]
        simp only [map_one, one_mul]
        change (↑(τ ^ (r none : ℤ)) : A) * _ = (algebraMap B A (t : B) + ε none) ^ r none * _
        rw [zpow_natCast, Units.val_pow_eq_pow_val, hτ]
        rfl
      rw [heval, jet_top_translate _ top _ ε hbasis r (fun i => Nat.le_sub_one_of_lt (hr i))]
    rw [← hfact, map_mul, map_pow, ambientCartier_pow_mul, hM, map_mul, map_pow,
      mixedEval_jet_pow p u φ v t τ ε hτ hε D, ← Algebra.smul_def, map_smul, htop, smul_eq_mul]
    by_cases h : r = (fun _ => q - 1)
    · exact ⟨D, by simp [h], by simp [h, point, q]⟩
    · exact ⟨0, by simp [h], by simp [h, zero_pow hq.ne']⟩

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueCompletion

/-! # Laurent expansion of functions on a discrete branch

Given the discrete valuation ring of a branch, pass to its actual adic completion.
The residue field is preserved by completion. Its coefficient section and the
uniformizer expansion identify the completed ring with power series. This yields
an embedding of the original function field in Laurent series over the original
residue field, taking every regular function to a series with the given residue.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open scoped PowerSeries
open IsLocalRing

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]

/-- Completion in powers of the maximal ideal of the branch. -/
abbrev BranchCompletion (O : Type*) [CommRing O] [IsLocalRing O] :=
  AdicCompletion (maximalIdeal O) O

/-- Embedding the branch valuation ring in its completion is injective. -/
theorem toBranchCompletion_injective : Function.Injective (algebraMap O (BranchCompletion O)) := by
  have := IsHausdorff.of_isDomain (maximalIdeal O) (maximalIdeal.isMaximal O).ne_top
  exact AdicCompletion.of_injective _ _

private theorem trunc_residue {R k : Type*} [CommRing R] [CommRing k] (I : Ideal R)
    [IsAdicComplete I R] (rep : k →+* R) (s : R) (hs : s ∈ I) (f : k⟦X⟧) :
    Ideal.Quotient.mk I (uniformizerEval I rep s hs f) =
      Ideal.Quotient.mk I (rep (PowerSeries.coeff 0 f)) := by
  have h := uniformizerEval_mod I rep s hs 1 f
  simp only [PowerSeries.trunc_one_left, Polynomial.eval₂_C] at h
  have hm := Ideal.Quotient.eq.mp h
  rw [pow_one] at hm
  exact Ideal.Quotient.eq.mpr hm

variable (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p]
  [Finite (ResidueField O)] (π : O) (hπ : Irreducible π)

include p hπ

/-- Completion preserves the residue field and sends the series variable to the uniformizer. -/
theorem exists_completionSeries :
    ∃ e : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O,
      e PowerSeries.X = algebraMap O _ π ∧
      ∀ f, residue (BranchCompletion O) (e f) =
        ResidueField.map (algebraMap O _) (PowerSeries.coeff 0 f) := by
  let A := BranchCompletion O
  let I := maximalIdeal A
  let emb := algebraMap O A
  let r : ResidueField O ≃+* ResidueField A :=
    RingEquiv.ofBijective (ResidueField.map emb) (AdicCompletion.residueField_map_bijective O)
  let : CharP A p := charP_of_injective_ringHom (f := emb) toBranchCompletion_injective p
  let : CharP (ResidueField A) p := charP_of_injective_ringHom r.injective p
  let : Finite (ResidueField A) := Finite.of_surjective r r.surjective
  let : CharP (A ⧸ I) p := inferInstanceAs (CharP (ResidueField A) p)
  let : PerfectRing (A ⧸ I) p := inferInstanceAs (PerfectRing (ResidueField A) p)
  let rep := coefficientSection I p
  have hr := reduction_coefficientSection I p
  have gen : I = Ideal.span {emb π} := by
    calc
      I = (maximalIdeal O).map emb := AdicCompletion.maximalIdeal_eq_map
      _ = (Ideal.span {π}).map emb := congrArg (Ideal.map emb) hπ.maximalIdeal_eq
      _ = _ := by rw [Ideal.map_span, Set.image_singleton]
  have hs : emb π ∈ I := gen ▸ Ideal.mem_span_singleton_self _
  let F := uniformizerEval I rep (emb π) hs
  have inj : Function.Injective F := by
    let := Ideal.Quotient.field I
    apply (injective_iff_map_eq_zero _).mpr
    intro f hf
    by_contra h
    have he := congrArg F (PowerSeries.X_pow_order_mul_divXPowOrder (f := f))
    have hX : F PowerSeries.X = emb π := uniformizerEval_X _ _ _ _
    rw [map_mul, map_pow, hX, hf] at he
    have hzero := ((PowerSeries.isUnit_divided_by_X_pow_order h).map F).mul_left_eq_zero.mp he
    rw [← map_pow, ← map_zero emb] at hzero
    exact pow_ne_zero _ hπ.ne_zero (toBranchCompletion_injective hzero)
  let e := RingEquiv.ofBijective F ⟨inj, uniformizerEval_surjective I _ rep hr hs gen⟩
  let ρ := RingEquiv.ofBijective (PowerSeries.map r.toRingHom)
    ⟨PowerSeries.map_injective _ r.injective, PowerSeries.map_surjective _ r.surjective⟩
  refine ⟨ρ.trans e, ?_, ?_⟩
  · change F (PowerSeries.map r.toRingHom PowerSeries.X) = emb π
    rw [PowerSeries.map_X]
    exact uniformizerEval_X _ _ _ _
  · intro f
    change Ideal.Quotient.mk I (F (PowerSeries.map r.toRingHom f)) = r (PowerSeries.coeff 0 f)
    exact (trunc_residue I rep _ hs _).trans (hr _)

/-- Power-series presentation of the actual completion of the valuation ring. -/
noncomputable def completionSeries : (ResidueField O)⟦X⟧ ≃+* BranchCompletion O :=
  (exists_completionSeries p π hπ).choose

/-- Taylor expansion of a regular element, obtained from its image in the completion. -/
noncomputable def branchExpansion : O →+* (ResidueField O)⟦X⟧ :=
  (completionSeries p π hπ).symm.toRingHom.comp (algebraMap O _)

/-- No regular function disappears in its expansion. -/
theorem branchExpansion_injective : Function.Injective (branchExpansion p π hπ) :=
  (completionSeries p π hπ).symm.injective.comp toBranchCompletion_injective

/-- The constant term of a regular function's expansion is its residue. -/
theorem coeff_zero_branchExpansion (x : O) :
    PowerSeries.coeff 0 (branchExpansion p π hπ x) = residue O x := by
  apply (ResidueField.map (algebraMap O (BranchCompletion O))).injective
  rw [← (exists_completionSeries p π hπ).choose_spec.2, ResidueField.map_residue]
  change residue _ ((completionSeries p π hπ) ((completionSeries p π hπ).symm _)) = _
  rw [RingEquiv.apply_symm_apply]

/-- The chosen uniformizer expands as the series variable. -/
theorem branchExpansion_uniformizer : branchExpansion p π hπ π = PowerSeries.X :=
  (completionSeries p π hπ).injective <|
    ((completionSeries p π hπ).apply_symm_apply _).trans (exists_completionSeries p π hπ).choose_spec.1.symm

/-- Laurent expansion of an arbitrary rational function on the branch. -/
noncomputable def branchLaurentExpansion (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    K →+* LaurentSeries (ResidueField O) := IsFractionRing.map (branchExpansion_injective p π hπ)

/-- On the valuation ring the Laurent expansion agrees with its power-series expansion. -/
theorem branchLaurentExpansion_regular (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (x : O) : branchLaurentExpansion p π hπ K (algebraMap O K x) =
      algebraMap _ _ (branchExpansion p π hπ x) :=
  IsLocalization.map_eq (M := nonZeroDivisors O) (T := nonZeroDivisors (ResidueField O)⟦X⟧)
    (g := branchExpansion p π hπ)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ (branchExpansion_injective p π hπ)) x

/-- The original function-field uniformizer expands as the monomial `s`. -/
theorem branchLaurentExpansion_uniformizer (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K] :
    branchLaurentExpansion p π hπ K (algebraMap O K π) = HahnSeries.single (1 : ℤ) 1 := by
  rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
  exact HahnSeries.ofPowerSeries_X

/-- A nonzero function vanishing at the point has strictly positive order
in the Laurent expansion at the chosen uniformizer. -/
theorem branchLaurentExpansion_pos (K : Type*) [Field K] [Algebra O K] [IsFractionRing O K]
    (r : O) (hr : r ≠ 0) (hz : residue O r = 0) :
    0 < (branchLaurentExpansion p π hπ K (algebraMap O K r)).order := by
  let f := branchExpansion p π hπ r
  have hzero : PowerSeries.coeff 0 f = 0 := (coeff_zero_branchExpansion p π hπ r).trans hz
  have hf : f ≠ 0 := (map_ne_zero_iff _ (branchExpansion_injective p π hπ)).mpr hr
  rw [branchLaurentExpansion_regular]
  change 0 < (HahnSeries.ofPowerSeries ℤ _ f).order
  let y := HahnSeries.ofPowerSeries ℤ _ f
  have hy : y ≠ 0 := (map_ne_zero_iff _ HahnSeries.ofPowerSeries_injective).mpr hf
  by_contra! hn
  have hcoeff : y.coeff y.order ≠ 0 := HahnSeries.coeff_order_eq_zero.not.mpr hy
  rcases lt_or_eq_of_le hn with hlt | heq
  · exact hcoeff ((PowerSeries.coeff_coe f y.order).trans (ite_eq_left hlt))
  · rw [heq] at hcoeff
    exact hcoeff ((LaurentSeries.coeff_coe_powerSeries f 0).trans hzero)

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellSlabs

/-! # Compact bit intervals in sparse public row order

The used rows of a cell may have arbitrary public IDs and widths, including zero.
The consecutive intervals in increasing ID order fill a vector of exactly the
sum of their widths. This makes guessing that vector equivalent to guessing
each live wire once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellSlabs

open scoped Classical BigOperators

variable {A : Type*} [Fintype A] (row : A ↪ ℕ) (width : A → ℕ)

/-- Bit address at which a row starts in its owning cell's slab. -/
noncomputable def start (a : A) : ℕ := ∑ t, if row t < row a then width t else 0

private theorem end_eq (a : A) :
    start row width a + width a = ∑ t, if row t ≤ row a then width t else 0 := by
  rw [start, ← show (∑ t : A, if t = a then width t else 0) = width a by simp, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : t = a
  · subst t
    simp
  · have hn := row.injective.ne h
    rcases lt_or_gt_of_ne hn with hlt | hgt <;> simp [*,lt_asymm,le_of_lt,not_le_of_gt]

/-- The closed upper endpoint of every row fits, even when the row is empty. -/
theorem end_le_capacity (a : A) : start row width a + width a ≤ ∑ t, width t := by
  rw [end_eq]
  exact Finset.sum_le_sum fun t _ => by split <;> simp

private theorem end_le_start {a b : A} (h : row a < row b) :
    start row width a + width a ≤ start row width b := by
  rw [end_eq, start]
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : row t ≤ row a
  · simp [ht,ht.trans_lt h]
  · simp [ht]

/-- Row-major interval packing is bijective on all and only the live bits. -/
noncomputable def ordinal : (Σ a, Fin (width a)) ≃ Fin (∑ t, width t) :=
  let f (x : Σ a, Fin (width a)) : Fin (∑ t, width t) :=
    ⟨start row width x.1 + x.2.val,
      (Nat.add_lt_add_left x.2.isLt _).trans_le (end_le_capacity row width x.1)⟩
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).2 ⟨by
    rintro ⟨a,i⟩ ⟨b,j⟩ eqn
    have he : start row width a + i.val = start row width b + j.val := congrArg Fin.val eqn
    rcases lt_trichotomy (row a) (row b) with h | h | h
    · have := end_le_start row width h
      have := i.isLt
      omega
    · obtain rfl := row.injective h
      obtain rfl := Fin.ext (Nat.add_left_cancel he)
      rfl
    · have := end_le_start row width h
      have := j.isLt
      omega, by simp⟩)

/-- Packed addresses retain the lane order within every cable or site. -/
theorem ordinal_val (a : A) (i : Fin (width a)) :
    (ordinal row width ⟨a,i⟩).val = start row width a + i.val := rfl

/-- Read a compact vector as the tuple of words stored in its physical rows. -/
noncomputable def words : (Fin (∑ t, width t) → Bool) ≃ (∀ t, Fin (width t) → Bool) :=
  ((Equiv.arrowCongr (ordinal row width).symm (Equiv.refl Bool)).trans (Equiv.piCurry (fun _ _ => Bool)))

/-- Reads use precisely the publicly determined base and the lane ordinal. -/
theorem words_apply (x : Fin (∑ t, width t) → Bool) (a : A) (i : Fin (width a)) :
    words row width x a i = x (ordinal row width ⟨a,i⟩) := rfl

end Packing.CellSlabs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCorrespondenceHaar

/-!
# Haar stationarity of the finite Hecke correspondence

For a Borel tile with boundary choices, the normalized quotient Haar measure is
the image of ambient Haar restricted to the tile. The integral comparison uses
the two explicit domains for the subgroup conjugated by `z`; it does not
require measure preservation of any individual branch on the base quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Finset Set
open scoped ENNReal Pointwise

variable {G : Type*} [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (Γ : Subgroup G) (μ : Measure G) [μ.IsMulLeftInvariant]

private theorem integral_expanded (S : Subgroup Γ) [Fintype (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (f : G → ℝ≥0∞) :
    ∫⁻ x in expandedTile Γ S D, f x ∂μ =
      ∑ i : Cosets S, ∫⁻ x in D, f ((i.out : G) * x) ∂μ := by
  rw [expandedTile, lintegral_iUnion (fun i : Cosets S => hD.const_smul (i.out : G))
    (disjoint_expandedTile Γ S hd), tsum_fintype]
  apply sum_congr rfl
  intro i _
  exact ((measurePreserving_smul (i.out : G) μ).setLIntegral_comp_emb
    (measurableEmbedding_const_smul _) f D).symm

variable (z : G) [Countable Γ] [Fintype (Cosets (intersection Γ z))]
    [Fintype (Cosets (intersection Γ z⁻¹))]

private theorem integral_correspondence {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (f : G → ℝ≥0∞) (hf : ∀ (a : Γ) x, f ((a : G) * x) = f x) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (step Γ z i * x) ∂μ =
      (Fintype.card (Cosets (intersection Γ z⁻¹)) : ℝ≥0∞) * ∫⁻ x in D, f x ∂μ := by
  let E := expandedTile Γ (intersection Γ z) D
  let E' := expandedTile Γ (intersection Γ z⁻¹) D
  have hi := integral_expanded Γ μ (intersection Γ z) hD hd (fun x => f (z * x))
  have ht : ∫⁻ x in E, f (z * x) ∂μ = ∫⁻ x in z • E, f x ∂μ :=
    (measurePreserving_smul z μ).setLIntegral_comp_emb (measurableEmbedding_const_smul _) f E
  have he : ∫⁻ x in z • E, f x ∂μ = ∫⁻ x in E', f x ∂μ :=
    (fundamental_translatedTile Γ z hD hd μ).setLIntegral_eq
      (fundamental_expandedTile Γ _ hD hd μ) f (fun a x => hf a.val x)
  have hj := integral_expanded Γ μ (intersection Γ z⁻¹) hD hd f
  simpa [step, mul_assoc, hf, E, E', nsmul_eq_mul] using hi.symm.trans (ht.trans (he.trans hj))

/-- Conjugate subgroups in the Hecke correspondence have equal indices in the lattice.
Here the ambient Haar measure is scaled to assign mass one to the base tile. -/
theorem card_intersection_inv {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) :
    Fintype.card (Cosets (intersection Γ z)) = Fintype.card (Cosets (intersection Γ z⁻¹)) := by
  have h := integral_correspondence Γ μ z hD hd (fun _ => 1) (fun _ _ => rfl)
  simpa [hn] using h

/-- Integrating the unnormalized Hecke sum over a fundamental domain multiplies the
integral of a nonnegative observable by the covering index. -/
theorem stationary_branch_integrals {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) (f : Cosets Γ → ℝ≥0∞) :
    ∑ i : Cosets (intersection Γ z), ∫⁻ x in D, f (branch Γ z x i) ∂μ =
      (Fintype.card (Cosets (intersection Γ z)) : ℝ≥0∞) * ∫⁻ x in D, f (coset Γ x) ∂μ := by
  simp_rw [branch_step]
  rw [card_intersection_inv Γ μ z hD hd hn]
  apply integral_correspondence Γ μ z hD hd (fun x => f (coset Γ x))
  intro a x
  apply congrArg f
  apply Quotient.sound
  apply QuotientGroup.rightRel_apply.mpr
  simp

/-- The Haar measure on the frame quotient obtained from a fundamental tile. -/
noncomputable def tileHaar (D : Set G) : Measure (Cosets Γ) :=
  (μ.restrict D).map (coset Γ)

/-- The finite branch images of a tile, counted with multiplicity, give exactly
the index times the quotient Haar measure. -/
theorem sum_map_branches {D : Set G} (hD : MeasurableSet D)
    (hd : ExactTile Γ D) (hn : μ D = 1) :
    ∑ i : Cosets (intersection Γ z), (μ.restrict D).map (fun x => branch Γ z x i) =
      Fintype.card (Cosets (intersection Γ z)) • tileHaar Γ μ D := by
  ext A hA
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hb (i : Cosets (intersection Γ z)) : Measurable (fun x => branch Γ z x i) := by
    simp_rw [branch_step]
    exact hc.comp (measurable_const_mul _)
  have hm := stationary_branch_integrals Γ μ z hD hd hn (A.indicator (fun _ => 1))
  have measure_preimage (g : G → Cosets Γ) (hg : Measurable g) :
      (∫⁻ x in D, A.indicator (fun _ => (1 : ℝ≥0∞)) (g x) ∂μ) =
        μ.restrict D (g ⁻¹' A) := by
    have eqfn : (fun x => A.indicator (fun _ => (1 : ℝ≥0∞)) (g x)) =
        (g ⁻¹' A).indicator (fun _ => 1) := by
      ext x
      by_cases h : g x ∈ A <;> simp [Set.indicator, h]
    rw [eqfn, lintegral_indicator (hA.preimage hg)]
    simp
  rw [measure_preimage (coset Γ) hc] at hm
  simp_rw [measure_preimage (fun x => branch Γ z x _) (hb _)] at hm
  simpa [Measure.finsetSum_apply, Measure.map_apply, hb, hc, hA, tileHaar, Measure.smul_apply,
    nsmul_eq_mul] using hm

/-- Haar stationarity for the actual normalized real Hecke operator. -/
theorem integral_average {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D)
    (hn : μ D = 1) (f : Cosets Γ → ℝ) (hf : Measurable f)
    (hi : Integrable f (tileHaar Γ μ D)) :
    ∫ x, average Γ z f x ∂(tileHaar Γ μ D) = ∫ x, f x ∂(tileHaar Γ μ D) := by
  let I := Cosets (intersection Γ z)
  let ψ (i : I) (x : G) := branch Γ z x i
  let ν (i : I) := (μ.restrict D).map (ψ i)
  let m := tileHaar Γ μ D
  have hc : Measurable (coset Γ) := measurable_quotient_mk' (s := QuotientGroup.rightRel Γ)
  have hψ (i : I) : Measurable (ψ i) := by
    simp only [ψ, branch_step]
    exact hc.comp (measurable_const_mul _)
  have hmeas : Measurable (average Γ z f) := by
    apply measurable_from_quotient.mpr
    change Measurable (fun x => (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x))
    exact measurable_const.mul (Finset.measurable_fun_sum _ (fun i _ => hf.comp (hψ i)))
  have hsum : ∑ i, ν i = (Fintype.card I : ℝ≥0∞) • m := by
    rw [Nat.cast_smul_eq_nsmul]
    exact sum_map_branches Γ μ z hD hd hn
  have hiν (i : I) : Integrable f (ν i) := by
    have h := hi.smul_measure (ENNReal.natCast_ne_top (Fintype.card I))
    change Integrable f ((Fintype.card I : ℝ≥0∞) • m) at h
    rw [← hsum, integrable_finsetSum_measure] at h
    exact h i (mem_univ i)
  have hind : Nonempty I := ⟨coset (intersection Γ z) 1⟩
  have hnI : (Fintype.card I : ℝ) ≠ 0 := by positivity
  change ∫ x, average Γ z f x ∂((μ.restrict D).map (coset Γ)) = ∫ x, f x ∂m
  rw [integral_map hc.aemeasurable hmeas.aestronglyMeasurable]
  change ∫ x in D, (Fintype.card I : ℝ)⁻¹ * ∑ i, f (ψ i x) ∂μ = _
  rw [integral_const_mul, integral_finsetSum (f := fun i x => f (ψ i x)) univ (fun i _ => (hiν i).comp_measurable (hψ i))]
  have hmap (i : I) : ∫ x in D, f (ψ i x) ∂μ = ∫ x, f x ∂(ν i) :=
    (integral_map (hψ i).aemeasurable (hiν i).aestronglyMeasurable).symm
  simp_rw [hmap]
  rw [← integral_finsetSum_measure (fun i _ => hiν i), hsum, integral_smul_measure]
  simp [hnI]

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochIdeal

/-!
# Ideal direction counts from independent Haar frames

Uniformly permute the speeds, then sample an independent Haar angle in every
surface factor. A sign change is a rotation by half a turn and preserves Haar
measure, and reordering an independent product of identical angular laws
preserves its law. Hence every signed coordinate permutation preserves the
ideal direction law, even if some speeds vanish.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal Classical

noncomputable section

/-- Haar probability for the component angle. -/
noncomputable def angularHaar : Measure Circle :=
  Measure.haarMeasure (⟨⟨univ, isCompact_univ⟩, by simp⟩ : TopologicalSpace.PositiveCompacts Circle)

instance : IsProbabilityMeasure angularHaar :=
  ⟨Measure.haarMeasure_self (K₀ := ⟨⟨univ, isCompact_univ⟩, by simp⟩)⟩

instance : Measure.IsMulLeftInvariant angularHaar := by unfold angularHaar; infer_instance

variable {I : Type*} [Fintype I]

private noncomputable def angles (I : Type*) [Fintype I] := Measure.pi (fun _ : I => angularHaar)

private def rotateAngles (e : Equiv.Perm I) (s : I → Bool) (a : I → Circle) (i : I) : Circle :=
  (if s i then -1 else 1) * a (e i)

private theorem preserving_rotateAngles (e : Equiv.Perm I) (s : I → Bool) :
    MeasurePreserving (rotateAngles e s) (angles I) (angles I) := by
  have hperm : MeasurePreserving (fun (a : I → Circle) i => a (e i)) (angles I) (angles I) := by
    convert measurePreserving_piCongrLeft (α := fun _ : I => Circle)
      (fun _ : I => angularHaar) e.symm using 1
    · funext a i
      simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply]
    all_goals rfl
  have hrot : MeasurePreserving (fun (a : I → Circle) i => (if s i then -1 else 1) * a i)
      (angles I) (angles I) :=
    measurePreserving_pi (fun _ : I => angularHaar) (fun _ : I => angularHaar)
      (fun i => measurePreserving_mul_left angularHaar (if s i then -1 else 1))
  exact hrot.comp hperm

/-- Tangent vector in a chosen permutation of the speeds and component angles. -/
def fromAngles (speed : I → ℝ) (f : Equiv.Perm I) (a : I → Circle) :
    PiLp 2 fun _ : I => ℂ := WithLp.toLp 2 fun i => speed (f i) • (a i : ℂ)

omit [Fintype I] in
private theorem measurable_fromAngles (speed : I → ℝ) (f : Equiv.Perm I) :
    Measurable (fromAngles speed f) :=
  (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.mpr fun i => by
    exact (measurable_const_smul (speed (f i))).comp
      (Circle.measurable_coe.comp (measurable_pi_apply (X := fun _ : I => Circle) i)))

omit [Fintype I] in
private theorem factorPerm_fromAngles (speed : I → ℝ) (e f : Equiv.Perm I) (s : I → Bool)
    (a : I → Circle) :
    factorPerm e s (fromAngles speed f a) =
      fromAngles speed (e.trans f) (rotateAngles e s a) := by
  ext1 i
  cases hs : s i
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]
  · change (if s i then -_ else _) = speed (f (e i)) • ((rotateAngles e s a i : Circle) : ℂ)
    simp [rotateAngles, hs, fromAngles]

/-- The mixture over all speed orderings of independent Haar component angles. -/
noncomputable def idealDirectionLaw (speed : I → ℝ) : Measure (PiLp 2 fun _ : I => ℂ) :=
  (Fintype.card (Equiv.Perm I) : ℝ≥0∞)⁻¹ •
    ∑ f : Equiv.Perm I, (angles I).map (fromAngles speed f)

instance (speed : I → ℝ) : IsProbabilityMeasure (idealDirectionLaw speed) := by
  classical
  constructor
  have hun (f : Equiv.Perm I) : ((angles I).map (fromAngles speed f)) univ = 1 := by
    rw [Measure.map_apply (measurable_fromAngles _ _) MeasurableSet.univ, preimage_univ]
    dsimp [angles]; simp
  simp [idealDirectionLaw, Measure.finsetSum_apply, hun]
  exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)

/-- The signed factor group preserves the manuscript's actual ideal law. -/
instance (speed : I → ℝ) : SMulInvariantMeasure (signedFactorGroup I) _
    (idealDirectionLaw speed) := by
  classical
  constructor
  intro g S hS
  obtain ⟨e, sign, hg⟩ := g.property
  change idealDirectionLaw speed (g.val ⁻¹' S) = _
  rw [hg]
  have hp := (factorPerm_isometry e sign).continuous.measurable
  have hterm (f : Equiv.Perm I) :
      ((angles I).map (fromAngles speed f)) ((factorPerm e sign) ⁻¹' S) =
        ((angles I).map (fromAngles speed (e.trans f))) S := by
    rw [Measure.map_apply (measurable_fromAngles _ _) (hS.preimage hp),
      Measure.map_apply (measurable_fromAngles _ _) hS]
    have he : (fromAngles speed f) ⁻¹' ((factorPerm e sign) ⁻¹' S) =
        (rotateAngles e sign) ⁻¹' (fromAngles speed (e.trans f) ⁻¹' S) := by
      ext a
      change (factorPerm e sign (fromAngles speed f a) ∈ S) ↔ _
      rw [factorPerm_fromAngles]
      rfl
    rw [he]
    exact (preserving_rotateAngles e sign).measure_preimage (hS.preimage (measurable_fromAngles _ _)).nullMeasurableSet
  simp only [idealDirectionLaw, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul,
    hterm]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight e) (fun f => (angles I).map (fromAngles speed f) S)

/-- The mean ideal bin counts are invariant for each of the crossing
permutations, for the actual Haar-angle mixture. -/
theorem ideal_bin_invariant (speed : I → ℝ)
    (bins : DirectionBins (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ))
    (g : signedFactorGroup I) (b : bins.Address) :
    idealDirectionLaw speed (bins.code ⁻¹' {bins.perm g b}) =
      idealDirectionLaw speed (bins.code ⁻¹' {b}) :=
  bins.ideal_mass _ g b

end

end Epoch

end BorderVNP
end Computability
end OAI

end
