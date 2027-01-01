module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import OAI.Computability.VPVNP.SliceGeometryPencil
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import Mathlib.Algebra.Ring.GeomSum
public import Mathlib.Algebra.MvPolynomial.Eval
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import OAI.Computability.VPVNP.VerifierMachineNetwork

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DecisionRecipe

/-! # The affine recipes of Section 15

A recipe starts from affine space, takes products, chooses irreducible
components of cuts by equations, and takes closures of rational images.
Circuit systems share gates across their outputs. All geometric operations
are on affine points with the Zariski image closure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open VPVNP MvPolynomial
open scoped Classical

universe u
variable {K : Type u} [Field K] {I J : Type}

/-- A family of polynomial outputs computed by one shared straight-line program. -/
structure System (K : Type u) (I O : Type) where
  /-- Number of binary gates. -/
  gates : ℕ
  /-- The program shared by every equation or map coordinate. -/
  program : Program K I gates
  /-- The reference read by each output. -/
  output : O → Ref K I gates

/-- Evaluate all outputs of a circuit system at a point. -/
def System.values {O : Type} (s : System K I O) (x : I → K) (j : O) : K :=
  (Circuit.mk s.program (s.output j)).eval id x

/-- Charge binary gates once, distinct inputs once, and each requested output. -/
noncomputable def System.size {O : Type} [Fintype O] (s : System K I O) : ℕ :=
  s.gates + ((programInputs s.program).toFinset ∪
    Finset.univ.biUnion (fun j => (inputOf (s.output j)).toFinset)).card + Fintype.card O

/-- A polynomial vanishes at every point of a set. -/
def VanishesOn (V : Set (I → K)) (p : MvPolynomial I K) : Prop := ∀ x ∈ V, eval x p = 0

/-- Affine irreducibility, using primality of the vanishing ideal. -/
def Irreducible (V : Set (I → K)) : Prop :=
  V.Nonempty ∧ ∀ p q : MvPolynomial I K, VanishesOn V (p * q) → VanishesOn V p ∨ VanishesOn V q

/-- The polynomial definition agrees with primality of the actual vanishing ideal. -/
theorem irreducible_iff_prime (V : Set (I → K)) :
    Irreducible V ↔ (vanishingIdeal K V).IsPrime := by
  constructor
  · rintro ⟨⟨x, hx⟩, hp⟩
    refine ⟨?_, fun {p q} => hp p q⟩
    intro h
    have h1 : (1 : MvPolynomial I K) ∈ vanishingIdeal K V := h ▸ Submodule.mem_top
    exact one_ne_zero (by simpa using h1 x hx : (1 : K) = 0)
  · intro h
    refine ⟨?_, fun _ _ => h.mem_or_mem⟩
    by_contra! he
    rw [he, vanishingIdeal_empty] at h
    exact h.ne_top rfl

/-- Components are maximal nonempty irreducible closed subsets of the given cut. -/
def IsComponent (C V : Set (I → K)) : Prop :=
  C ⊆ V ∧ imageClosure C = C ∧ Irreducible C ∧
    ∀ D, D ⊆ V → imageClosure D = D → Irreducible D → C ⊆ D → D ⊆ C

/-- A polynomial numerator and denominator for every output, sharing one circuit. -/
abbrev RationalSystem (K : Type u) (I J : Type) := System K I (J ⊕ J)

/-- Common regular domain of a rational map. -/
def rationalDomain (f : RationalSystem K I J) : Set (I → K) :=
  {x | ∀ j, f.values x (.inr j) ≠ 0}

/-- Affine output coordinates on the regular domain. -/
def rationalValue (f : RationalSystem K I J) (x : I → K) (j : J) : K :=
  f.values x (.inl j) / f.values x (.inr j)

/-- A recipe with its precise affine output set and charged construction-tree size.
Free choice of a component appears only at an equation-cut node. -/
inductive Recipe (K : Type u) [Field K] : (I : Type) → Set (I → K) → ℕ → Prop
  | affine (I : Type) [Fintype I] : Recipe K I Set.univ (1 + Fintype.card I)
  | product {I J : Type} [Fintype I] [Fintype J] {V : Set (I → K)} {W : Set (J → K)} {v w : ℕ}
      (left : Recipe K I V v) (right : Recipe K J W w) :
      Recipe K (I ⊕ J) {z | z ∘ Sum.inl ∈ V ∧ z ∘ Sum.inr ∈ W}
        (v + w + 1 + Fintype.card (I ⊕ J))
  | cut {I O : Type} [Fintype I] [Fintype O] {V C : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (eqns : System K I O)
      (component : IsComponent C (V ∩ {x | ∀ j, eqns.values x j = 0})) :
      Recipe K I C (v + 1 + Fintype.card I + eqns.size)
  | image {I J : Type} [Fintype J] {V : Set (I → K)} {v : ℕ}
      (parent : Recipe K I V v) (f : RationalSystem K I J)
      (regular : (V ∩ rationalDomain f).Nonempty) :
      Recipe K J (imageClosure (rationalValue f '' (V ∩ rationalDomain f)))
        (v + 1 + Fintype.card J + f.size)

/-- Each output coordinate of a polynomial map is a formal polynomial in the input coordinates. -/
def polynomialImage (f : J → MvPolynomial I K) : Set (J → K) :=
  Set.range (fun (x : I → K) j => eval x (f j))

/-- Polynomially parametrized sets over an infinite field have irreducible image closure. -/
theorem irreducible_polynomialImage [Infinite K] (f : J → MvPolynomial I K) :
    Irreducible (imageClosure (polynomialImage f)) := by
  have pull (p : MvPolynomial J K) (x : I → K) :
      eval x (eval₂Hom C f p) = eval (fun j => eval x (f j)) p := by
    change eval x (eval₂ C f p) = _
    rw [eval_eval₂, show (eval x).comp C = RingHom.id K by ext; simp, eval₂_id]
  refine ⟨⟨_, subset_imageClosure _ ⟨(fun _ : I => (0 : K)), rfl⟩⟩, ?_⟩
  intro p q hpq
  have hz : eval₂Hom C f (p * q) = 0 := by
    apply MvPolynomial.funext
    intro x
    rw [pull, map_zero]
    exact hpq _ (subset_imageClosure _ ⟨x, rfl⟩)
  rw [map_mul, mul_eq_zero] at hz
  have lift (r : MvPolynomial J K) (hr : eval₂Hom C f r = 0) :
      VanishesOn (imageClosure (polynomialImage f)) r := by
    intro y hy
    apply hy
    rintro _ ⟨x, rfl⟩
    rw [← pull, hr, map_zero]
  exact hz.imp (lift p) (lift q)

/-- The product criterion forces an irreducible set into a single member of
any finite closed cover. No bound on the cardinality of the cover is needed. -/
theorem subset_member_of_finite_closed_cover {V : Set (I → K)} (hirr : Irreducible V)
    (cover : Finset (Set (I → K))) (hclosed : ∀ W ∈ cover, imageClosure W = W)
    (hcover : V ⊆ ⋃₀ (cover : Set (Set (I → K)))) :
    ∃ W ∈ cover, V ⊆ W := by
  classical
  by_contra! hn
  have sep (W : Set (I → K)) (hW : W ∈ cover) :
      ∃ p : MvPolynomial I K, VanishesOn W p ∧ ¬ VanishesOn V p := by
    obtain ⟨x, hx, hxW⟩ := Set.not_subset.mp (hn W hW)
    rw [← hclosed W hW] at hxW
    change ¬ ∀ q : MvPolynomial I K, VanishesOn W q → eval x q = 0 at hxW
    push Not at hxW
    obtain ⟨p, hp, hx'⟩ := hxW
    exact ⟨p, hp, fun h => hx' (h _ hx)⟩
  choose p hp hbad using sep
  let factors (w : cover) := p w.val w.property
  have allzero : VanishesOn V (∏ w : cover, factors w) := by
    intro x hx
    obtain ⟨W, hW, hxW⟩ := hcover hx
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨W, hW⟩ : cover)) (hp W hW x hxW)
  have prime := (irreducible_iff_prime V).mp hirr
  change (∏ w : cover, factors w) ∈ vanishingIdeal K V at allzero
  obtain ⟨w, _, hw⟩ := prime.prod_mem_iff.mp allzero
  exact hbad w.val w.property hw

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeneratorGeneric

/-!
# Generic truth of Boolean combinations under polynomial maps

For an infinite scalar field, a truth set contains a dense Zariski open set precisely when
it contains the nonvanishing locus of a nonzero polynomial. If the image of a polynomial
map escapes every proper closed set in a finite collection, all their membership tests have
the same generic values before and after substitution. This is the finite-union step of
Corollary 15.6 and places no bound on the number of tests.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial Set

/-- Zariski topology on the actual affine points, induced from the prime spectrum. -/
noncomputable abbrev affineTopology (ι K : Type*) [Field K] : TopologicalSpace (ι → K) :=
  TopologicalSpace.induced (pointToPoint (k := K) (K := K)) inferInstance

variable {ι κ K : Type*} [Field K]

/-- Use the affine Zariski topology for the point-set statements in this module. -/
noncomputable local instance pointTopologyGeneric : TopologicalSpace (ι → K) := affineTopology ι K

/-- The coefficient-identity closure used for border circuits is affine topological closure. -/
theorem affine_closure (S : Set (ι → K)) : closure S = imageClosure S := by
  ext x
  rw [closure_induced (f := pointToPoint (k := K) (K := K)), ← PrimeSpectrum.zeroLocus_vanishingIdeal_eq_closure,
    vanishingIdeal_pointToPoint]
  change (∀ q ∈ vanishingIdeal K S, q ∈ vanishingIdeal K {x}) ↔ _
  simp only [mem_vanishingIdeal_iff, forall_mem_singleton]
  rfl

/-- A property holding throughout a dense open subset of affine space. -/
def Generic (S : Set (ι → K)) : Prop := ∃ U : Set (ι → K), IsOpen U ∧ Dense U ∧ U ⊆ S

/-- The basic open set where `p` is nonzero. -/
def principalOpen (p : MvPolynomial ι K) : Set (ι → K) := {x | eval x p ≠ 0}

private theorem principalOpen_isOpen (p : MvPolynomial ι K) : IsOpen (principalOpen p) := by
  apply isClosed_compl_iff.mp
  rw [← closure_subset_iff_isClosed, affine_closure]
  intro x hx
  exact fun hn => hn (hx p (fun _ hy => not_ne_iff.mp hy))

/-- The nonvanishing locus of any nonzero polynomial is Zariski dense. -/
theorem principalOpen_dense [Infinite K] {p : MvPolynomial ι K} (hp : p ≠ 0) :
    Dense (principalOpen p) := by
  rw [dense_iff_closure_eq, affine_closure, eq_univ_iff_forall]
  intro x q hq
  have hprod : q * p = 0 := MvPolynomial.funext fun y => by
    by_cases h : eval y p = 0
    · simp [h]
    · simp [hq y h]
  simp [(mul_eq_zero.mp hprod).resolve_right hp]

/-- Every nonempty affine open contains a nonempty principal open. -/
theorem principalOpen_inside {U : Set (ι → K)} (hu : IsOpen U) (hne : U.Nonempty) :
    ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ U := by
  obtain ⟨x, hx⟩ := hne
  have hcx : x ∉ imageClosure Uᶜ := by
    rwa [← affine_closure, hu.isClosed_compl.closure_eq, notMem_compl_iff]
  change ¬ ∀ p : MvPolynomial ι K, (∀ y ∈ Uᶜ, eval y p = 0) → eval x p = 0 at hcx
  push Not at hcx
  obtain ⟨p, hpu, hpx⟩ := hcx
  refine ⟨p, fun e => hpx (e ▸ map_zero _), fun y hy => ?_⟩
  by_contra hyn
  exact hy (hpu y hyn)

/-- Over an infinite field, a generic property holds on a nonempty principal open, and conversely. -/
theorem generic_iff [Infinite K] (S : Set (ι → K)) :
    Generic S ↔ ∃ p : MvPolynomial ι K, p ≠ 0 ∧ principalOpen p ⊆ S := by
  constructor
  · rintro ⟨U, hu, hd, hus⟩
    obtain ⟨p, hp, hpu⟩ := principalOpen_inside hu hd.nonempty
    exact ⟨p, hp, hpu.trans hus⟩
  · rintro ⟨p, hp, hsub⟩
    exact ⟨_, principalOpen_isOpen p, principalOpen_dense hp, hsub⟩

private theorem generic_congr_on [Infinite K] {S T U : Set (ι → K)}
    (hu : Generic U) (h : ∀ x ∈ U, (x ∈ S ↔ x ∈ T)) : Generic S ↔ Generic T := by
  obtain ⟨p, hp, hpu⟩ := (generic_iff U).mp hu
  have forward (A B : Set (ι → K)) (e : ∀ x ∈ U, x ∈ A → x ∈ B) :
      Generic A → Generic B := by
    intro ha
    obtain ⟨q, hq, hqa⟩ := (generic_iff A).mp ha
    refine (generic_iff B).mpr ⟨p * q, mul_ne_zero hp hq, fun x hx => ?_⟩
    change eval x (p * q) ≠ 0 at hx
    rw [map_mul, mul_ne_zero_iff] at hx
    exact e x (hpu hx.1) (hqa hx.2)
  exact ⟨forward S T fun x hx => (h x hx).mp, forward T S fun x hx => (h x hx).mpr⟩

/-- A proper algebraic set missed by one image point has a polynomial equation whose
pullback along the map is a nonzero polynomial. -/
theorem exists_pulled_equation {Z : Set (ι → K)} (hz : IsClosed Z)
    (G : ι → MvPolynomial κ K) (hes : ¬ range (fun t i => eval t (G i)) ⊆ Z) :
    ∃ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) ∧ eval₂ C G p ≠ 0 := by
  rw [Set.not_subset] at hes
  obtain ⟨_, ⟨t, rfl⟩, ht⟩ := hes
  rw [← hz.closure_eq, affine_closure] at ht
  change ¬ ∀ p : MvPolynomial ι K, (∀ x ∈ Z, eval x p = 0) → eval _ p = 0 at ht
  push Not at ht
  obtain ⟨p, hp, hpt⟩ := ht
  refine ⟨p, hp, fun e => hpt ?_⟩
  have pull : eval t (eval₂ C G p) = eval (fun i => eval t (G i)) p := by
    rw [eval_eval₂]
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id]
  rw [← pull, e, map_zero]

private theorem generic_constant {α : Type*} (c : Prop) : Generic {_x : α → K | c} ↔ c := by
  constructor
  · rintro ⟨U, _, hd, hU⟩
    obtain ⟨x, hx⟩ := hd.nonempty
    exact hU hx
  · intro hc
    exact ⟨univ, isOpen_univ, dense_univ, fun _ _ => hc⟩

/-- Every finite Boolean combination of closed-set tests preserves its generic truth value
under a polynomial map escaping each proper test set. The Boolean truth table is arbitrary. -/
theorem generic_boolean_pullback [Infinite K] {j : Type*} [Fintype j] (Z : j → Set (ι → K))
    (closed : ∀ i, IsClosed (Z i)) (G : ι → MvPolynomial κ K)
    (escapes : ∀ i, Z i ≠ univ → ¬ range (fun t k => eval t (G k)) ⊆ Z i)
    (test : (j → Prop) → Prop) :
    Generic {x | test (fun i => x ∈ Z i)} ↔
      Generic {t | test (fun i => (fun k => eval t (G k)) ∈ Z i)} := by
  classical
  have hchoose (i : j) : ∃ p : MvPolynomial ι K, eval₂ C G p ≠ 0 ∧
      (Z i ≠ univ → ∀ x ∈ Z i, eval x p = 0) := by
    by_cases hi : Z i = univ
    · exact ⟨1, by simp, fun h => (h hi).elim⟩
    obtain ⟨p, hp, hG⟩ := exists_pulled_equation (closed i) G (escapes i hi)
    exact ⟨p, hG, fun _ => hp⟩
  choose p hGp hz using hchoose
  let q := ∏ i, p i
  have hGq : eval₂ C G q ≠ 0 := by
    change eval₂Hom C G (∏ i, p i) ≠ 0
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hGp i
  have hq : q ≠ 0 := fun e => hGq (e ▸ map_zero (eval₂Hom C G))
  have value (x : ι → K) (hx : eval x q ≠ 0) :
      (fun i => x ∈ Z i) = (fun i => Z i = univ) := by
    change eval x (∏ i, p i) ≠ 0 at hx
    rw [map_prod, Finset.prod_ne_zero_iff] at hx
    funext i
    apply propext
    exact ⟨fun hi => by_contra fun h => hx i (Finset.mem_univ i) (hz i h x hi), fun h => h ▸ mem_univ x⟩
  let c := test (fun i => Z i = univ)
  trans c
  · rw [← generic_constant (K := K) (α := ι) c]
    apply generic_congr_on (U := principalOpen q)
      ((generic_iff _).mpr ⟨q, hq, subset_rfl⟩)
    intro x hx
    change test (fun i => x ∈ Z i) ↔ c
    rw [value x hx]
  · symm
    rw [← generic_constant (K := K) (α := κ) c]
    apply generic_congr_on (U := principalOpen (eval₂ C G q))
      ((generic_iff _).mpr ⟨_, hGq, subset_rfl⟩)
    intro t ht
    change eval t (eval₂ C G q) ≠ 0 at ht
    rw [eval_eval₂] at ht
    have : (eval t).comp C = RingHom.id K := by ext; simp
    rw [this, eval₂_id] at ht
    change test (fun i => (fun k => eval t (G k)) ∈ Z i) ↔ c
    rw [value _ ht]

end Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchPoleMinor

/-! # A bounded polynomial vanishing on finite rank jumps

The maximal minors of an augmented Macaulay matrix need not be recorded. We only use
one of them to find a maximal-rank specialization away from the finite zero fiber.
A minor of the original matrix at that specialization then vanishes at every point of
the fiber and has explicit bidegree bounds in the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Polynomial VPVNP.Crossing VPVNP.RankQuery

private theorem exists_full_minor {K I J : Type*} [Field K] [Fintype I] [Fintype J]
    (M : Matrix I J K) : ∃ (rows : Fin M.rank → I) (cols : Fin M.rank → J),
      (M.submatrix rows cols).det ≠ 0 := by
  classical
  let e := (Fintype.equivFin I).symm
  let f := (Fintype.equivFin J).symm
  let A := M.submatrix e f
  have hr : A.rank = M.rank := Matrix.rank_submatrix _ _ _
  obtain ⟨U, hu, _⟩ := exists_isolatedBasis K A.row (hr.symm.trans A.rank_eq_finrank_span_row)
  obtain ⟨V, hv, _⟩ := exists_isolatedBasis K A.col (hr.symm.trans A.rank_eq_finrank_span_cols)
  exact ⟨e ∘ Set.powersetCard.ofFinEmbEquiv.symm U, f ∘ Set.powersetCard.ofFinEmbEquiv.symm V,
    (compound_ne_zero_iff A hr U V).mpr ⟨hu, hv⟩⟩

private theorem rank_ge_of_minor {K I J : Type*} [Field K] [Fintype J]
    (M : Matrix I J K) {r : ℕ} (rows : Fin r → I) (cols : Fin r → J)
    (hn : (M.submatrix rows cols).det ≠ 0) : r ≤ M.rank := by
  have he := M.rank_submatrix_le rows cols
  rwa [Matrix.rank_of_det_ne_zero hn, Fintype.card_fin] at he

private theorem exists_max_rank_away {K I J : Type*} [Field K] [Infinite K] [Fintype I] [Fintype J]
    (M : Matrix I J (Polynomial K)) (S : Set K) (hS : S.Finite) :
    ∃ a ∉ S, ∀ b, (M.map (Polynomial.eval b)).rank ≤ (M.map (Polynomial.eval a)).rank := by
  classical
  let ρ (a : K) := (M.map (Polynomial.eval a)).rank
  have hb : BddAbove (Set.range ρ) :=
    ⟨Fintype.card J, fun _ ⟨a, ha⟩ ↦ ha ▸ (M.map (Polynomial.eval a)).rank_le_card_width⟩
  obtain ⟨a₀, ha₀⟩ := Nat.sSup_mem (Set.range_nonempty ρ) hb
  have hmax (b : K) : ρ b ≤ ρ a₀ := ha₀ ▸ le_csSup hb (Set.mem_range_self b)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor (M.map (Polynomial.eval a₀))
  let D := (M.submatrix rows cols).det
  have he (a : K) : D.eval a = ((M.map (Polynomial.eval a)).submatrix rows cols).det :=
    (Polynomial.evalRingHom a).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval_zero]
  have hfin := hS.union (Polynomial.finite_setOfPred_isRoot hD)
  obtain ⟨a, ha⟩ := hfin.exists_notMem
  have has : a ∉ S := fun h ↦ ha (Or.inl h)
  have hd : D.eval a ≠ 0 := fun h ↦ ha (Or.inr h)
  refine ⟨a, has, fun b ↦ (hmax b).trans ?_⟩
  exact rank_ge_of_minor _ rows cols ((he a) ▸ hd)

/-- A finite strict rank-jump locus over the generic coefficient field is annihilated by
a nonzero determinant in the original parameter and value indeterminates. -/
theorem rank_jump_eliminant {K L I I' J : Type*} [Field K] [Field L] [Infinite L]
    [Fintype I] [Fintype I'] [Fintype J] (φ : Polynomial K →+* L)
    (M : Matrix I J (Polynomial (Polynomial K))) (N : Matrix I' J (Polynomial (Polynomial K)))
    {e : ℕ} (hw : ∀ i j, (M i j).natDegree ≤ 1)
    (ht : ∀ i j k, ((M i j).coeff k).natDegree ≤ e)
    (hfin : {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
      (N.map (Polynomial.eval₂RingHom φ a)).rank}.Finite) :
    ∃ D : Polynomial (Polynomial K), D ≠ 0 ∧ D.natDegree ≤ Fintype.card J ∧
      (∀ k, (D.coeff k).natDegree ≤ Fintype.card J * e) ∧
      ∀ a : L, (M.map (Polynomial.eval₂RingHom φ a)).rank <
        (N.map (Polynomial.eval₂RingHom φ a)).rank → D.eval₂ φ a = 0 := by
  classical
  let S := {a : L | (M.map (Polynomial.eval₂RingHom φ a)).rank <
    (N.map (Polynomial.eval₂RingHom φ a)).rank}
  let N' := N.map (Polynomial.map φ)
  have hN (a : L) : N'.map (Polynomial.eval a) = N.map (Polynomial.eval₂RingHom φ a) := by
    ext i j
    exact Polynomial.eval_map φ a
  obtain ⟨a, ha, hmax⟩ := exists_max_rank_away N' S hfin
  simp_rw [hN] at hmax
  let A := M.map (Polynomial.eval₂RingHom φ a)
  obtain ⟨rows, cols, hn⟩ := exists_full_minor A
  let T := M.submatrix rows cols
  let D := T.det
  have he (w : L) : D.eval₂ φ w =
      ((M.map (Polynomial.eval₂RingHom φ w)).submatrix rows cols).det :=
    (Polynomial.eval₂RingHom φ w).map_det _
  have hD : D ≠ 0 := by
    intro hz
    apply hn
    rw [← he, hz, Polynomial.eval₂_zero]
  refine ⟨D, hD, ?_, ?_, ?_⟩
  · exact (natDegree_det_le T (fun i j ↦ hw (rows i) (cols j))).trans
      (by simpa using A.rank_le_card_width)
  · exact fun k ↦ (coeff_natDegree_det_le T (fun i j ↦ ht (rows i) (cols j)) k).trans
      (Nat.mul_le_mul_right _ A.rank_le_card_width)
  · intro w hw'
    by_contra hn'
    have hle := rank_ge_of_minor (M.map (Polynomial.eval₂RingHom φ w)) rows cols ((he w) ▸ hn')
    exact ha (lt_of_le_of_lt hle (hw'.trans_le (hmax w)))

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueApproximation

/-! # Laurent-polynomial approximation at the finite branch

Section 10.2 replaces a rational function in the parameters by a polynomial
in the parameters, `t`, and `t⁻¹`, preserving a prescribed residue. We can
clear an arbitrary denominator directly. If `ord(t) = e` and `ord(b) = v`,
then `b^e t^(-v)` has order zero. Its leading coefficient lies in a finite
field, so a fixed positive power has leading coefficient one. A finite
geometric sum now approximates `b⁻¹` to any prescribed precision.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries

variable {κ : Type*} [Field κ]

private theorem order_inv {x : LaurentSeries κ} (hx : x ≠ 0) : x⁻¹.order = -x.order := by
  have h := order_mul hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, order_one] at h
  omega

private theorem order_zpow {x : LaurentSeries κ} (hx : x ≠ 0) (n : ℤ) :
    (x ^ n).order = n * x.order := by
  cases n with
  | ofNat n => simp [order_pow]
  | negSucc n => rw [zpow_negSucc, order_inv (pow_ne_zero _ hx), order_pow, Int.negSucc_eq]; simp; ring

private theorem leading_pow (x : LaurentSeries κ) (n : ℕ) :
    (x ^ n).leadingCoeff = x.leadingCoeff ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, leadingCoeff_mul, ih, pow_succ]

private theorem zpow_mem {S : Subring (LaurentSeries κ)} {t : LaurentSeries κ}
    (ht : t ∈ S) (hti : t⁻¹ ∈ S) (n : ℤ) : t ^ n ∈ S := by
  cases n with
  | ofNat n => exact S.pow_mem ht n
  | negSucc n => rw [zpow_negSucc, ← inv_pow]; exact S.pow_mem hti _

/-- Every nonzero denominator times a Laurent-polynomial multiplier can be
made congruent to one in the residue field. -/
theorem exists_normalized_denominator [Fintype κ] (S : Subring (LaurentSeries κ))
    {t b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (hb : b ∈ S) (hb0 : b ≠ 0) : ∃ c ∈ S, 0 < (1 - b * c).orderTop := by
  have ht0 : t ≠ 0 := by rintro rfl; simp at hv
  let j := t.order.toNat - 1
  let k := Fintype.card κ - 2
  have hj : (j + 1 : ℕ) = t.order.toNat := by dsimp [j]; omega
  have hk : k + 1 = Fintype.card κ - 1 := by
    dsimp [k]; have := Fintype.one_lt_card (α := κ); omega
  let v := b ^ j * t ^ (-b.order)
  let u := b * v
  have hm : v ∈ S := S.mul_mem (S.pow_mem hb _) (zpow_mem ht hti _)
  have hu : u ∈ S := S.mul_mem hb hm
  have hv0 : v ≠ 0 := mul_ne_zero (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0)
  have hu0 : u ≠ 0 := mul_ne_zero hb0 hv0
  have horder : u.order = 0 := by
    change (b * (b ^ j * t ^ (-b.order))).order = 0
    rw [order_mul hb0 hv0, order_mul (pow_ne_zero _ hb0) (zpow_ne_zero _ ht0), order_pow,
      order_zpow ht0, nsmul_eq_mul]
    have hcast : (j : ℤ) + 1 = t.order := by omega
    rw [← hcast]; ring
  refine ⟨v * u ^ k, S.mul_mem hm (S.pow_mem hu _), ?_⟩
  have he : b * (v * u ^ k) = u ^ (k + 1) := by rw [← mul_assoc, pow_succ']
  rw [he, ← neg_sub, orderTop_neg, orderTop_self_sub_one_pos_iff,
    ← order_eq_orderTop_of_ne_zero (pow_ne_zero _ hu0), order_pow, horder, nsmul_zero,
    leading_pow, hk]
  exact ⟨rfl, FiniteField.pow_card_sub_one_eq_one _ (leadingCoeff_eq_zero.not.mpr hu0)⟩

/-- Approximate a quotient by an element of the Laurent-polynomial ring at
an arbitrary prescribed order, allowing the difference to be exactly zero. -/
theorem approximate_quotient [Fintype κ] (S : Subring (LaurentSeries κ))
    {t a b : LaurentSeries κ} (ht : t ∈ S) (hti : t⁻¹ ∈ S) (hv : 0 < t.order)
    (ha : a ∈ S) (hb : b ∈ S) (N : ℤ) : ∃ f ∈ S, (N : WithTop ℤ) ≤ (a / b - f).orderTop := by
  by_cases hx : a / b = 0
  · exact ⟨0, S.zero_mem, by simp [hx]⟩
  have hb0 : b ≠ 0 := by rintro rfl; simp at hx
  obtain ⟨c, hc, hres⟩ := exists_normalized_denominator S ht hti hv hb hb0
  let d := 1 - b * c
  let n := (N - (a / b).order).toNat + 1
  let G := ∑ i ∈ Finset.range n, d ^ i
  have hd : d ∈ S := S.sub_mem S.one_mem (S.mul_mem hb hc)
  have hg : G ∈ S := S.sum_mem fun i _ => S.pow_mem hd i
  refine ⟨a * c * G, S.mul_mem (S.mul_mem ha hc) hg, ?_⟩
  have hg' : G * (b * c) = 1 - d ^ n := by simpa [G, d] using geom_sum_mul_neg d n
  have he : a / b - a * c * G = a / b * d ^ n := by
    field_simp [hb0]; linear_combination -a * hg'
  rw [he]
  by_cases hd0 : d = 0
  · simp [hd0, n]
  · have hdpos : 0 < d.order := by
      change 0 < d.orderTop at hres
      rwa [← order_eq_orderTop_of_ne_zero hd0, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hres
    rw [← order_eq_orderTop_of_ne_zero (mul_ne_zero hx (pow_ne_zero _ hd0)), WithTop.coe_le_coe,
      order_mul hx (pow_ne_zero _ hd0), order_pow, nsmul_eq_mul]
    have hn : N - (a / b).order ≤ (n : ℤ) := by dsimp [n]; omega
    exact (by nlinarith [(show 0 ≤ (n : ℤ) by positivity),
      mul_nonneg (show 0 ≤ (n : ℤ) by positivity) (show 0 ≤ d.order - 1 by omega)])

/-- Evaluation of the two named Laurent variables, `t` and `t⁻¹`, alongside the
coordinate functions of the chosen branch. -/
noncomputable def branchCoordinates {ι : Type*} (x : ι → LaurentSeries κ) (t : LaurentSeries κ) :
    ι ⊕ Bool → LaurentSeries κ := Sum.elim x (fun b => if b then t else t⁻¹)

/-- Rational functions in the coordinates can be replaced by explicit polynomials
in `x`, `t` and `t⁻¹` without changing their residue against a given differential. -/
theorem exists_residue_polynomial [Fintype κ] {E ι : Type*} [Field E] [Algebra E (LaurentSeries κ)]
    (x : ι → LaurentSeries κ) {t z : LaurentSeries κ} (ht : 0 < t.order)
    (hz : z ∈ IntermediateField.adjoin E (Set.range (branchCoordinates x t))) (η : LaurentSeries κ) :
    ∃ f : MvPolynomial (ι ⊕ Bool) E,
      res (MvPolynomial.aeval (branchCoordinates x t) f * η) = res (z * η) := by
  let y := branchCoordinates x t
  let A := Algebra.adjoin E (Set.range y)
  obtain ⟨a, ha, b, hb, rfl⟩ := IntermediateField.mem_adjoin_iff_div.mp hz
  have h1 : t ∈ A := Algebra.subset_adjoin ⟨Sum.inr true, rfl⟩
  have h2 : t⁻¹ ∈ A := Algebra.subset_adjoin ⟨Sum.inr false, rfl⟩
  obtain ⟨v, hmem, hv⟩ := approximate_quotient A.toSubring h1 h2 ht ha hb (-η.order)
  obtain ⟨f, hf⟩ : ∃ f : MvPolynomial (ι ⊕ Bool) E, MvPolynomial.aeval y f = v := by
    have hv' : v ∈ (MvPolynomial.aeval (R := E) y).range := by
      rw [MvPolynomial.aeval_range]; exact hmem
    exact hv'
  refine ⟨f, ?_⟩
  change res (MvPolynomial.aeval y f * η) = _
  rw [hf]
  by_cases he : η = 0
  · simp [he]
  by_cases h : a / b - v = 0
  · rw [sub_eq_zero.mp h]
  have hval : -η.order ≤ (a / b - v).order := by
    rwa [← order_eq_orderTop_of_ne_zero h, WithTop.coe_le_coe] at hv
  have hdiff : res ((a / b - v) * η) = 0 :=
    coeff_eq_zero_of_lt_order (by rw [order_mul h he]; omega)
  symm
  simpa only [res, sub_mul, coeff_sub, sub_eq_zero] using hdiff

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionRate

/-!
# The width of the fused cut

The ceiling in the number of base-`2^m` ports accounts for the entire cut,
including the sequence of mode labels and the occupation state at energy
`D H`. The proof bounds the mode overhead while allowing the number of
directions to grow with the wire width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- Number of base-`2^m` ports used for the padded cut index on PDF page 12. -/
noncomputable def bridgePorts (m d : ℕ) : ℕ :=
  ⌈((d : ℝ) * Real.logb 2 (2 * (leastEnergy m : ℝ)) +
    Real.logb 2 (stateCountAt (d * leastEnergy m))) / m⌉₊

private theorem mode_overhead :
    Tendsto (fun m : ℕ => Real.logb 2 (2 * (leastEnergy m:ℝ)) / Real.sqrt m) atTop (𝓝 0) := by
  have ht : Tendsto (fun m : ℕ => (leastEnergy m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_iff (R := ℝ)).mpr leastEnergy_atTop
  have hp := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/4)).tendsto_div_nhds_zero.comp ht
  have hpl := hp.div_const (Real.log 2)
  rw [zero_div] at hpl
  have hroot (x : ℝ) (hx : 0 ≤ x) : Real.sqrt (Real.sqrt x) = x^(1/4:ℝ) := by
    rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
    norm_num
  have hu : Tendsto (fun m : ℕ => 1 / Real.sqrt (Real.sqrt (leastEnergy m))) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp ht))
  have hv := leastEnergy_sqrt_rate.sqrt
  have hz := (hu.add hpl).mul hv
  simp only [zero_add, zero_mul] at hz
  apply hz.congr fun m => ?_
  have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
  have hhs : Real.sqrt (Real.sqrt (leastEnergy m:ℝ)) ≠ 0 :=
    (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hH)).ne'
  simp only [Function.comp_apply, Real.sqrt_div (Real.sqrt_nonneg _),
    Real.logb, Real.log_mul (by norm_num : (2:ℝ) ≠ 0) hH.ne']
  rw [← hroot _ hH.le]
  field_simp

/-- The encoded cut has asymptotically one square root of the direction
count in ports. This also allows any diverging number of directions
eventually bounded by the bit width. -/
theorem bridgePorts_limit {D : ℕ → ℕ} (hD : Tendsto D atTop atTop)
    (hsub : ∀ᶠ m : ℕ in atTop, D m ≤ m) :
    Tendsto (fun m : ℕ => (bridgePorts m (D m) : ℝ) / Real.sqrt (D m)) atTop (𝓝 1) := by
  have hprod := hD.atTop_mul_atTop leastEnergy_atTop
  have hcount := (stateCountAt_limit.comp hprod).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hcount
  have hstate : Tendsto (fun m : ℕ =>
      Real.logb 2 (stateCountAt (D m * leastEnergy m)) / m / Real.sqrt (D m)) atTop (𝓝 1) := by
    apply hcount.congr'
    filter_upwards [hD.eventually_gt_atTop 0] with m hd
    have hH : (0:ℝ) < leastEnergy m := by exact_mod_cast (leastEnergy_spec m).1
    have hs := (Real.sqrt_pos.mpr hH).ne'
    simp only [Function.comp_apply, Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg _)]
    field_simp
  have hmode : Tendsto (fun m : ℕ =>
      D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) / m / Real.sqrt (D m)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ mode_overhead
    · filter_upwards with m
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      positivity [Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1]
    · filter_upwards [hsub, hD.eventually_gt_atTop 0] with m hm hd
      have hd' : 0 < (D m : ℝ) := by exact_mod_cast hd
      have hm' : 0 < (m:ℝ) := by exact_mod_cast (hd.trans_le hm)
      have hle := Real.sqrt_le_sqrt (show (D m:ℝ) ≤ m by exact_mod_cast hm)
      have h1 : 1 ≤ 2 * (leastEnergy m : ℝ) := by exact_mod_cast
        (show 1 ≤ 2 * leastEnergy m by have := (leastEnergy_spec m).1; omega)
      have hl := Real.logb_nonneg (by norm_num : (1:ℝ) < 2) h1
      have hs := Real.sqrt_pos.mpr hd'
      have hmpos := Real.sqrt_pos.mpr hm'
      rw [div_le_div_iff₀ hs hmpos, div_mul_eq_mul_div, div_le_iff₀ hm']
      have h := mul_le_mul_of_nonneg_right hle (mul_nonneg (mul_nonneg hs.le hmpos.le) hl)
      nlinarith only [h,
        Real.sq_sqrt hd'.le, Real.sq_sqrt hm'.le,
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt m)
          (Real.sq_sqrt hd'.le),
        congrArg (fun x => x * Real.logb 2 (2*(leastEnergy m:ℝ)) * Real.sqrt (D m))
          (Real.sq_sqrt hm'.le)]
  let raw (m : ℕ) := (D m * Real.logb 2 (2 * (leastEnergy m:ℝ)) +
    Real.logb 2 (stateCountAt (D m * leastEnergy m))) / m
  have hraw : Tendsto (fun m => raw m / Real.sqrt (D m)) atTop (𝓝 1) := by
    simpa only [raw, add_div, zero_add] using hmode.add hstate
  have hinv : Tendsto (fun m : ℕ => 1 / Real.sqrt (D m)) atTop (𝓝 (0:ℝ)) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hD))
  have hupper := hraw.add hinv
  rw [add_zero] at hupper
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hraw hupper
  · filter_upwards with m
    exact div_le_div_of_nonneg_right (Nat.le_ceil (raw m)) (Real.sqrt_nonneg _)
  · filter_upwards [hraw.eventually_const_lt (by norm_num : (0:ℝ) < 1)] with m hm
    change _ ≤ raw m / _ + 1 / _
    rw [← add_div]
    have hp : 0 ≤ raw m := by
      by_contra! h
      exact hm.not_ge (div_nonpos_of_nonpos_of_nonneg h.le (Real.sqrt_nonneg _))
    exact div_le_div_of_nonneg_right (Nat.ceil_lt_add_one hp).le (Real.sqrt_nonneg _)

/-- The fused cut at `D = ⌊c₀ √m⌋` meets the numerical hypothesis used to
move a junction in §4.4. -/
theorem bridgePorts_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, (bridgePorts m (directions c₀ m):ℝ) ≤
      21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  filter_upwards [(bridgePorts_limit hd hm).eventually_lt_const (by norm_num : (1:ℝ) < 21/20),
    hd.eventually_gt_atTop 0] with m h hpos
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hpos))).mp h).le

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingStateIndex

/-!
# Indexing the shared occupation state

Section 4.2 numbers the subsets of odd mode weights below a budget. The numbering puts subsets
which omit the largest available mode first. Both directions use the include-or-exclude counts
computed by dynamic programming. `row` stores its counts in an array-backed `Vector`. A call
at `k` modes and budget `b` constructs `k + 1` rows of `b + 1` cells. Each cell needs at most
`k + 1` bits. Ranking or unranking makes at most one such call at each available mode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits
open VPVNP.Crossing (cutoffCount)

/-- The include-or-exclude specification. -/
private def completions : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, b => completions k b + if 2 * k + 1 ≤ b then completions k (b - (2 * k + 1)) else 0

/-- Counts at all residual budgets up to `B`, after processing modes below `k`. -/
def row (B : ℕ) : ℕ → Vector ℕ (B + 1)
  | 0 => Vector.replicate (B + 1) 1
  | k + 1 =>
    let prev := row B k
    Vector.ofFn fun b => prev[b.val] + if 2 * k + 1 ≤ b.val then
      prev[b.val - (2 * k + 1)]'(by omega) else 0

private theorem row_eq (B k : ℕ) (b : Fin (B + 1)) : (row B k)[b.val] = completions k b.val := by
  induction k generalizing b with
  | zero => simp [row, completions]
  | succ k ih =>
    rw [row, Vector.getElem_ofFn, completions, ih b]
    split_ifs with hb
    · exact congrArg (completions k b.val + ·) (ih ⟨_, by omega⟩)
    · rfl

/-- Number of subsets available at one residual budget, computed by tabulating rows. -/
def count (k b : ℕ) : ℕ := (row b k)[b]

private theorem count_eq (k b : ℕ) : count k b = completions k b := row_eq b k ⟨b, by omega⟩

private theorem count_zero (b : ℕ) : count 0 b = 1 := by rw [count_eq]; rfl

private theorem count_succ (k b : ℕ) : count (k + 1) b = count k b +
    if 2 * k + 1 ≤ b then count k (b - (2 * k + 1)) else 0 := by
  simp only [count_eq, completions]

/-- The count in a cell fits in at most `k + 1` binary digits. -/
theorem count_bound (k b : ℕ) : count k b ≤ 2 ^ k := by
  induction k generalizing b with
  | zero => rw [count_zero, pow_zero]
  | succ k ih =>
    rw [count_succ, pow_succ, Nat.mul_two]
    apply Nat.add_le_add (ih _) _
    split_ifs <;> first | exact ih _ | exact Nat.zero_le _

/-- Rank of a subset among the admissible subsets of the first `k` modes. -/
def rank : ℕ → ℕ → Finset ℕ → ℕ
  | 0, _, _ => 0
  | k + 1, b, S =>
    if k ∈ S then count k b + rank k (b - (2 * k + 1)) (S.erase k) else rank k b S

/-- Decode a rank by testing each mode against the size of the branch which omits it. -/
def unrank : ℕ → ℕ → ℕ → Finset ℕ
  | 0, _, _ => ∅
  | k + 1, b, r =>
    let skip := count k b
    if r < skip then unrank k b r else insert k (unrank k (b - (2 * k + 1)) (r - skip))

private def Admissible (k b : ℕ) (S : Finset ℕ) := S ⊆ Finset.range k ∧ doubledEnergy S ≤ b

private theorem pivot_absent {k b : ℕ} {S : Finset ℕ} (h : Admissible k b S) : k ∉ S :=
  fun hmem => Nat.lt_irrefl _ (Finset.mem_range.mp (h.1 hmem))

private theorem admissible_insert {k b : ℕ} {S : Finset ℕ}
    (hb : 2 * k + 1 ≤ b) (h : Admissible k (b - (2 * k + 1)) S) : Admissible (k+1) b (insert k S) := by
  constructor
  · rw [Finset.range_add_one]
    exact Finset.insert_subset_insert _ h.1
  · have he : doubledEnergy (insert k S) = 2*k+1 + doubledEnergy S :=
      Finset.sum_insert (pivot_absent h)
    have := h.2
    omega

private theorem admissible_erase {k b : ℕ} {S : Finset ℕ} (h : Admissible (k+1) b S) (hk : k ∈ S) :
    2 * k + 1 ≤ b ∧ Admissible k (b - (2 * k + 1)) (S.erase k) := by
  have he : doubledEnergy (S.erase k) + (2 * k + 1) = doubledEnergy S := S.sum_erase_add _ hk
  have := h.2
  refine ⟨by omega, ?_, by omega⟩
  intro i hi
  obtain ⟨hi', hiS⟩ := Finset.mem_erase.mp hi
  have := Finset.mem_range.mp (h.1 hiS)
  exact Finset.mem_range.mpr (by omega)

private theorem unrank_spec (k b r : ℕ) (hr : r < count k b) :
    Admissible k b (unrank k b r) ∧ rank k b (unrank k b r) = r := by
  induction k generalizing b r with
  | zero =>
    rw [count_zero] at hr
    simp [Admissible, unrank, rank, doubledEnergy, show r = 0 by omega]
  | succ k ih =>
    rw [unrank]
    by_cases hskip : r < count k b
    · rw [ite_eq_left hskip]
      obtain ⟨h, he⟩ := ih b r hskip
      exact ⟨⟨h.1.trans (Finset.range_mono (by omega)), h.2⟩, by rw [rank, ite_eq_right (pivot_absent h), he]⟩
    · rw [ite_eq_right hskip]
      rw [count_succ] at hr
      have hb : 2 * k + 1 ≤ b := by
        by_contra h
        rw [ite_eq_right h] at hr
        omega
      rw [ite_eq_left hb] at hr
      obtain ⟨h, he⟩ := ih (b - (2 * k + 1)) (r - count k b) (by omega)
      refine ⟨admissible_insert hb h, ?_⟩
      rw [rank, ite_eq_left (Finset.mem_insert_self _ _), Finset.erase_insert (pivot_absent h), he]
      omega

private theorem rank_spec (k b : ℕ) (S : Finset ℕ) (h : Admissible k b S) :
    rank k b S < count k b ∧ unrank k b (rank k b S) = S := by
  induction k generalizing b S with
  | zero =>
    have hS : S = ∅ := Finset.subset_empty.mp h.1
    simp [rank, unrank, count_zero, hS]
  | succ k ih =>
    rw [rank, count_succ]
    by_cases hk : k ∈ S
    · rw [ite_eq_left hk]
      obtain ⟨hb, h'⟩ := admissible_erase h hk
      obtain ⟨hlt, he⟩ := ih _ _ h'
      rw [ite_eq_left hb]
      exact ⟨by omega, by simp [unrank, he, Finset.insert_erase hk]⟩
    · rw [ite_eq_right hk]
      have hs := h.1
      rw [Finset.range_add_one, Finset.subset_insert_iff_of_notMem hk] at hs
      obtain ⟨hlt, he⟩ := ih b S ⟨hs, h.2⟩
      exact ⟨by omega, by simp [unrank, hlt, he]⟩

private theorem state_admissible {E : ℕ} (S : EnergyState E) : Admissible E (2*E) S.val :=
  ⟨Finset.mem_powerset.mp (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property,
    mem_fullCutoff.mp S.property⟩

private def stateEquiv (E : ℕ) : EnergyState E ≃ Fin (count E (2*E)) where
  toFun S := ⟨rank E (2*E) S.val, (rank_spec _ _ _ (state_admissible S)).1⟩
  invFun r := ⟨unrank E (2*E) r.val, mem_fullCutoff.mpr (unrank_spec _ _ _ r.isLt).1.2⟩
  left_inv S := Subtype.ext (rank_spec _ _ _ (state_admissible S)).2
  right_inv r := Fin.ext (unrank_spec _ _ _ r.isLt).2

/-- The dynamic-programming count agrees with the number `Q(E)` in the crossing. -/
theorem count_eq_cutoff (E : ℕ) : count E (2*E) = cutoffCount (2*E) := by
  simpa only [Fintype.card_fin, energyState_card] using (Fintype.card_congr (stateEquiv E)).symm

/-- Executable rank/unrank equivalence for the final shared state wire. -/
def energyStateEquiv (E : ℕ) : EnergyState E ≃ Fin (cutoffCount (2*E)) :=
  (stateEquiv E).trans (finCongr (count_eq_cutoff E))

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionVerifierAPI

/-!
# Local input format for the signed crossing verifier

The two signed output flags contribute their difference. The query ports
consist of a one-hot terminal index, a one-hot padded mode, and occupation
masks of the old and new states. Only the private block is summed locally.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP.VerifierNetwork

/-- The physical query bits of one crossing table. -/
abbrev Query (q H E : ℕ) := Fin q ⊕ Fin (2*H) ⊕ Fin E ⊕ Fin (E+H)

/-- One-hot terminal/mode indicators and the masks on the adjacent state cuts. -/
def queryBits {q H E : ℕ} (x : Fin q) (j : Fin (2*H)) (old : EnergyState E)
    (next : EnergyState (E+H)) : Query q H E → Bool :=
  Sum.elim (fun t => decide (t=x)) (Sum.elim (fun r => decide (r=j))
    (Sum.elim (fun i => decide (i.val ∈ old.val)) (fun i => decide (i.val ∈ next.val))))

/-- Positive paths count once and negative paths count with the opposite sign. -/
def signValue (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- A verified local signed crossing circuit, including zeroes on all unused mode codes. -/
structure Checker {q H : ℕ} (w : WireStates H q) (E : ℕ) (reverse left : Bool) where
  /-- Number of private witness bits for the local path. -/
  guesses : ℕ
  /-- Two signed output flags on query and private witness bits. -/
  frame : Frame (Query q H E ⊕ Fin guesses) Bool
  /-- The path sum computes the padded integer coefficient of the specified orientation. -/
  correct : ∀ (x : Fin q) (j : Fin (2*H)) (old : EnergyState E) (next : EnergyState (E+H)),
    (∑ a : Fin guesses → Bool, signValue (frame.eval (Sum.elim (queryBits x j old next) a))) =
    if h : j.val < w.weight then w.factors E reverse left (⟨j.val,h⟩,next) x old else 0

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFrameCNF

/-! # Weighted CNF transcripts for multi-output crossing verifiers

A single gate table computes both the acceptance test and the output flags. For each
weighted occurrence a fresh copy bit is linked to its output reference. This permits
distinct projection weights even for repeated references. The unique transcript of
an accepted input contributes exactly its product of flagged variables and scalars.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FrameCNF

open VPVNP HardnessCNF TranscriptCNF MvPolynomial VerifierNetwork
open scoped Classical

variable {σ τ : Type*} [Fintype σ] [Fintype τ] {g : ℕ}

private abbrev Slots (σ τ : Type*) (g : ℕ) := Bool ⊕ σ ⊕ Fin g ⊕ τ
private abbrev width (σ τ : Type*) [Fintype σ] [Fintype τ] (g : ℕ) := Fintype.card (Slots σ τ g)
private noncomputable abbrev slots := Fintype.equivFin (Slots σ τ g)
private noncomputable abbrev cSlot (b : Bool) : Fin (width σ τ g) := slots (.inl b)
private noncomputable abbrev iSlot (j : σ) : Fin (width σ τ g) := slots (.inr (.inl j))
private noncomputable abbrev gSlot (j : Fin g) : Fin (width σ τ g) := slots (.inr (.inr (.inl j)))
private noncomputable abbrev oSlot (j : τ) : Fin (width σ τ g) := slots (.inr (.inr (.inr j)))
private noncomputable abbrev addr (r : Ref Bool σ g) : Fin (width σ τ g) :=
  address cSlot iSlot gSlot r

private noncomputable def formula (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) : CNF (width σ τ g) :=
  [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] ++
    programClauses cSlot iSlot p gSlot ++
    meetCNF (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true))

private noncomputable def copyWeights {R V : Type*} [One R] (w : Projection R τ V) :
    Projection R (Fin (width σ τ g)) V := fun i => match slots.symm i with
  | .inr (.inr (.inr j)) => w j
  | _ => .inr 1

private noncomputable def fill (p : BooleanTranscript.Program σ g) (out : τ → Ref Bool σ g)
    (x : σ → Bool) : Fin (width σ τ g) → Bool := fun i => match slots.symm i with
  | .inl b => b
  | .inr (.inl j) => x j
  | .inr (.inr (.inl j)) => p.run x j
  | .inr (.inr (.inr j)) => (out j).read id x (p.run x)

private theorem satisfied (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) (z : Fin (width σ τ g) → Bool) :
    Satisfies (formula p ok out) z ↔
      z = fill p out (z ∘ iSlot) ∧ ok.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) = true := by
  have core : Satisfies (formula p ok out) z ↔
      ((z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true) ∧
        Satisfies (programClauses cSlot iSlot p gSlot) z) ∧
        ∀ j, z (oSlot j) = z (addr (out j)) := by
    have pins : Satisfies [[(cSlot false, false)], [(cSlot true, true)], [(addr ok, true)]] z ↔
        z (cSlot false) = false ∧ z (cSlot true) = true ∧ z (addr ok) = true := by
      simp [Satisfies]
    have link (j : τ) : Satisfies (matchClauses (oSlot j)
        (fun _ : Unit => addr (out j)) (fun _ => true)) z ↔ z (oSlot j) = z (addr (out j)) := by
      rw [satisfies_matchClauses]
      simp only [forall_const]
      exact Bool.eq_iff_iff.symm
    simp only [formula, satisfies_append, pins, satisfies_meetCNF, link]
  rw [core]
  constructor
  · rintro ⟨⟨⟨hc0, hc1, hok⟩, hgate⟩, hout⟩
    have hc : ∀ b, z (cSlot b) = b := by intro b; cases b <;> assumption
    have hg := (satisfies_programClauses cSlot iSlot p gSlot z hc).mp hgate
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨?_, (readAddr ok).symm.trans hok⟩
    funext i
    obtain ⟨j, rfl⟩ := slots.surjective i
    rcases j with b | x | v | o
    · simpa only [fill, Equiv.symm_apply_apply] using hc b
    · simp [fill]
    · simpa only [fill, Equiv.symm_apply_apply, Function.comp_apply] using congrFun hg v
    · simpa only [fill, Equiv.symm_apply_apply] using (hout o).trans (readAddr _)
  · rintro ⟨hz, hok⟩
    have val (j : Slots σ τ g) := congrFun hz (slots j)
    have hc (b : Bool) : z (cSlot b) = b := by simpa [fill] using val (.inl b)
    have hg : z ∘ gSlot = p.run (z ∘ iSlot) := by
      funext i
      simpa [fill, Function.comp_def] using val (.inr (.inr (.inl i)))
    have readAddr (r : Ref Bool σ g) : z (addr r) = r.read id (z ∘ iSlot) (p.run (z ∘ iSlot)) := by
      rw [addr, address_read _ _ _ _ hc, hg]
    refine ⟨⟨⟨hc false, hc true, (readAddr ok).trans hok⟩,
      (satisfies_programClauses cSlot iSlot p gSlot z hc).mpr hg⟩, fun j => ?_⟩
    rw [readAddr]
    simpa [fill] using val (.inr (.inr (.inr j)))

private theorem product_fill {R V : Type*} [CommRing R] (p : BooleanTranscript.Program σ g)
    (out : τ → Ref Bool σ g) (w : Projection R τ V) (x : σ → Bool) :
    (∏ i, if fill p out x i then (copyWeights w i).elim X C else 1) =
      ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 := by
  rw [← slots.prod_comp]
  simp [fill, copyWeights, Slots, Fintype.prod_sum_type]

private theorem weighted (p : BooleanTranscript.Program σ g) (ok : Ref Bool σ g)
    (out : τ → Ref Bool σ g) {R V : Type*} [CommRing R] (w : Projection R τ V) :
    weightedCNF (formula p ok out) (fun i => (copyWeights w i).elim X C) =
      ∑ x : σ → Bool, if ok.read id x (p.run x) then
        ∏ j, if (out j).read id x (p.run x) then (w j).elim X C else 1 else 0 := by
  classical
  have inputs (x : σ → Bool) : fill p out x ∘ iSlot = x := by funext j; simp [fill]
  have hinj : Function.Injective (fill p out) := by
    intro x y he
    simpa only [inputs] using congrArg (fun z => z ∘ iSlot) he
  rw [weightedCNF, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (fill p out))),
    Finset.sum_image hinj.injOn]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [satisfied, inputs]
    simp [product_fill]
  · intro z _ hmiss
    have h : ¬ Satisfies (formula p ok out) z := by
      intro hz
      exact hmiss (Finset.mem_image.mpr ⟨z ∘ iSlot, Finset.mem_univ _, ((satisfied ..).mp hz).1.symm⟩)
    simp [h]

private theorem same_cast_program {σ : Type*} {n m : ℕ} (h : n=m)
    (p : BooleanTranscript.Program σ n) (r s : Ref Bool σ n) :
    ((h ▸ (⟨p,r⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) =
    ((h ▸ (⟨p,s⟩ : BooleanTranscript.Circuit σ n) : BooleanTranscript.Circuit σ m).program) := by
  cases h
  rfl

private theorem common_program {O : Type*} [Fintype O] (f : Frame σ O) (i j : O) :
    (f.circuit i).program = (f.circuit j).program := by
  unfold Frame.circuit CookCircuit.toTranscriptWith
  apply same_cast_program

/-- Weighted flags on one shared Boolean frame have a parsimonious weighted CNF
with linear width and literal count. Input references and output references can repeat. -/
theorem exists_weightedCNF {O R V : Type*} [Fintype O] [CommRing R] (f : Frame σ O)
    (accept : O) (outputs : τ → O) (w : Projection R τ V) :
    ∃ k ≤ 2 + Fintype.card σ + 4 * f.size + Fintype.card τ,
      ∃ c : CNF k, literalCount c ≤ 3 + 28 * f.size + 4 * Fintype.card τ ∧
      ∃ a : Projection R (Fin k) V,
        weightedCNF c (fun i => (a i).elim X C) =
          ∑ x : σ → Bool, if f.eval x accept then
            ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  let p := (f.circuit accept).program
  let ok := (f.circuit accept).output
  let out (j : τ) : Ref Bool σ (f.circuitSize accept) := (f.circuit (outputs j)).output
  have hsize := f.circuitSize_le accept
  refine ⟨width σ τ (f.circuitSize accept), ?_, formula p ok out, ?_, copyWeights w, ?_⟩
  · simp only [width, Slots, Fintype.card_sum, Fintype.card_bool, Fintype.card_fin]
    omega
  · have hg := literalCount_programClauses_le cSlot iSlot p (gSlot (τ := τ))
    have hl := literalCount_meetCNF_const
      (fun j => matchClauses (oSlot j) (fun _ : Unit => addr (out j)) (fun _ => true)) 4
      (fun _ => by simp [literalCount_matchClauses])
    unfold formula
    rw [literalCount_append, literalCount_append, hl]
    have hpin : literalCount [[(cSlot false, false)], [(cSlot true, true)],
        [(addr (τ := τ) ok, true)]] = 3 := rfl
    rw [hpin]
    omega
  · rw [weighted]
    have hok (x : σ → Bool) : ok.read id x (p.run x) = f.eval x accept :=
      f.circuit_eval accept x
    have hout (j : τ) (x : σ → Bool) : (out j).read id x (p.run x) = f.eval x (outputs j) := by
      rw [show p = (f.circuit (outputs j)).program from common_program f _ _]
      exact f.circuit_eval (outputs j) x
    simp only [hok, hout]

end Crossing.FrameCNF

end BorderVNP
end Computability
end OAI

end
