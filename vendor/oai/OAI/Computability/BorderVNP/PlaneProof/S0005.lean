module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import OAI.Computability.VPVNP.LinearNormalization
public import OAI.Computability.VPVNP.MonicGraphRelation
public import OAI.Computability.VPVNP.PerronRelation
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Size
public import OAI.Computability.VPVNP.CertificateReduction
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.RingTheory.Teichmuller
public import Mathlib.FieldTheory.Finite.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierCountRanks

/-!
# Positions of the end markers in a sorted list of parameter uses

A marker is sorted after all uses of its own label. Its zero-based position
is the number of earlier markers plus the number of uses at labels through
this label. Thus adjacent marker positions recover the entire histogram,
even for an empty run. Lower sort-key fields may carry guessed marker
positions: the check against the actual output position forces those guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

variable {U P : Type*} [Fintype U] [Fintype P] {k L : ℕ}

/-- Original unsorted rows consist of uses, one end marker per key, and padding. -/
abbrev Rows (U : Type*) (k : ℕ) (P : Type*) := U ⊕ (Fin k ⊕ P)

/-- Uses precede their marker; all padding lies at the end. -/
def key (label : U → Fin k) : Rows U k P → ℕ
  | .inl u => 2 * (label u).val
  | .inr (.inl i) => 2 * i.val + 1
  | .inr (.inr _) => 2 * k

/-- Number of uses of a given parameter label. -/
def useCount (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u = i)).card

/-- The required position of a given end marker. -/
def markerRank (label : U → Fin k) (i : Fin k) : ℕ :=
  (Finset.univ.filter (fun u => label u ≤ i)).card + i.val

private theorem filter_lt {n : ℕ} (j : Fin n) :
    Finset.univ.filter (fun i => i < j) = Finset.Iio j := by
  ext i
  simp

/-- A sorted bijection of all the records places each marker at its prescribed
rank. There is no choice of order within an equal run that can alter this rank. -/
theorem marker_rank_eq (label : U → Fin k) (order : Fin L ≃ Rows U k P)
    (hm : Monotone (fun j => key label (order j))) (i : Fin k) :
    (order.symm (.inr (.inl i))).val = markerRank label i := by
  classical
  let m := order.symm (.inr (.inl i))
  have atMarker : key label (order m) = 2 * i.val + 1 := by simp [m, key]
  have only {z : Rows U k P} (hz : key label z = 2 * i.val + 1) : z = .inr (.inl i) := by
    rcases z with u | j | p
    · simp only [key] at hz; omega
    · simp only [key] at hz
      have : j = i := Fin.ext (by omega)
      simp [this]
    · simp only [key] at hz; omega
  have comp (j : Fin L) : j < m ↔ key label (order j) < 2 * i.val + 1 := by
    constructor
    · intro h
      have hle := (hm h.le).trans (le_of_eq atMarker)
      apply lt_of_le_of_ne hle
      intro he
      exact h.ne (order.injective ((only he).trans (order.apply_symm_apply _).symm))
    · intro h
      by_contra! hj
      exact (not_lt_of_ge ((le_of_eq atMarker.symm).trans (hm hj))) h
  have left : (Finset.Iio m).card =
      ∑ j : Fin L, if key label (order j) < 2 * i.val + 1 then 1 else 0 := by
    simp_rw [← comp]
    simp [filter_lt]
  rw [Fin.card_Iio] at left
  change m.val = _
  rw [left, order.sum_comp (fun z => if key label z < 2 * i.val + 1 then 1 else 0),
    Fintype.sum_sum_type, Fintype.sum_sum_type]
  have uses (u : U) : 2 * (label u).val < 2 * i.val + 1 ↔ label u ≤ i := by
    change _ ↔ (label u).val ≤ i.val
    omega
  have markers (j : Fin k) : 2 * j.val + 1 < 2 * i.val + 1 ↔ j < i := by
    change _ ↔ j.val < i.val
    omega
  have pad : ¬ (2 * k < 2 * i.val + 1) := by omega
  simp [key, uses, markers, pad, markerRank, filter_lt]

/-- The first marker has no preceding marker; its position is the first count. -/
theorem markerRank_zero {k : ℕ} (label : U → Fin (k + 1)) :
    markerRank label 0 = useCount label 0 := by
  simp [markerRank, useCount]

/-- Adjacent end markers have one position of their own between the two cumulative counts. -/
theorem markerRank_succ {k : ℕ} (label : U → Fin (k + 1)) (i : Fin k) :
    markerRank label i.succ = markerRank label i.castSucc + 1 + useCount label i.succ := by
  classical
  let s := Finset.univ.filter (fun u => label u ≤ i.castSucc)
  let t := Finset.univ.filter (fun u => label u = i.succ)
  have hset : Finset.univ.filter (fun u => label u ≤ i.succ) = s ∪ t := by
    ext u
    simp only [s, t, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    change (label u).val ≤ i.val + 1 ↔ (label u).val ≤ i.val ∨ label u = i.succ
    rw [Fin.ext_iff]
    simp only [Fin.val_succ]
    omega
  have disj : Disjoint s t := by
    refine Finset.disjoint_left.mpr fun u hu ht => ?_
    have hle : label u ≤ i.castSucc := (Finset.mem_filter.mp hu).2
    have he : label u = i.succ := (Finset.mem_filter.mp ht).2
    rw [he] at hle
    exact Fin.castSucc_lt_succ.not_ge hle
  simp only [markerRank, useCount, hset, Finset.card_union_of_disjoint disj, Fin.val_succ, Fin.val_castSucc]
  change s.card + t.card + (i.val + 1) = s.card + i.val + 1 + t.card
  omega

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchGrid

/-! # Grids for the choices in Proposition 9.2

The coefficients of the excluded hypersurface can lie in a larger field than the grid.
In particular, the last hypersurface in the slicing construction has rational-function
coefficients while the grid consists of constants.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset MvPolynomial

/-- A nonzero polynomial has a nonzero value on a grid of side greater than its degree. -/
theorem exists_grid_eval_ne_zero {R : Type*} [CommRing R] [IsDomain R] {h : ℕ}
    {P : MvPolynomial (Fin h) R} (hP : P ≠ 0) (S : Finset R) (hS : P.totalDegree < S.card) :
    ∃ x : Fin h → R, (∀ i, x i ∈ S) ∧ eval x P ≠ 0 := by
  classical
  by_contra! hvan
  have hfilter : (Fintype.piFinset fun _ : Fin h ↦ S).filter (fun x ↦ eval x P = 0) =
      Fintype.piFinset fun _ : Fin h ↦ S := by
    apply filter_true_of_mem
    intro x hx
    exact hvan x (Fintype.mem_piFinset.mp hx)
  have hz := schwartz_zippel_totalDegree hP S
  rw [hfilter, Fintype.card_piFinset] at hz
  have hc : (0 : ℚ≥0) < S.card := by exact_mod_cast Nat.zero_lt_of_lt hS
  have hn : (S.card : ℚ≥0) ^ h ≠ 0 := pow_ne_zero _ hc.ne'
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, Nat.cast_pow,
    div_self hn] at hz
  have := (le_div_iff₀ hc).mp hz
  norm_cast at this
  omega

/-- One constant tuple avoids all the specified hypersurfaces simultaneously, including
hypersurfaces with coefficients in an extension of the finite field of constants. -/
theorem exists_constants_avoiding {E R : Type*} [Field E] [Fintype E] [Field R]
    (ι : E →+* R) {h k : ℕ} (P : Fin k → MvPolynomial (Fin h) R) (hne : ∀ j, P j ≠ 0)
    (hsize : (∑ j, (P j).totalDegree) < Fintype.card E) :
    ∃ x : Fin h → E, ∀ j, eval (ι ∘ x) (P j) ≠ 0 := by
  classical
  let S := Finset.univ.map ⟨ι, ι.injective⟩
  let Q := ∏ j, P j
  have hQ : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ ↦ hne j
  have hdeg : Q.totalDegree < S.card := by
    apply lt_of_le_of_lt (MvPolynomial.totalDegree_finsetProd ..)
    simpa [S] using hsize
  obtain ⟨y, hy, hyQ⟩ := exists_grid_eval_ne_zero hQ S hdeg
  have hy' : ∀ i, ∃ a : E, ι a = y i := by
    intro i
    simpa [S] using hy i
  choose x hx using hy'
  refine ⟨x, fun j ↦ ?_⟩
  have he : ι ∘ x = y := funext hx
  rw [he]
  rw [show Q = ∏ j, P j from rfl, map_prod, Finset.prod_ne_zero_iff] at hyQ
  exact hyQ j (mem_univ j)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchIncidencePowers

/-!
# Division of powers by a weighted slice polynomial

For a root `a` of `G t^(r+1) + ∑ fᵢ tⁱ`, reduce the powers of `G a` to
linear combinations of `1,a,…,a^r`. This construction needs neither division
nor an inverse of `G` and consequently commutes with every specialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {r : ℕ} {A : Type*} [CommRing A]

/-- Coefficient vector of the scaled remainder of the `j`th power of a root. -/
noncomputable def rootPowerRow (f : Fin (r+1) → A) (G : A) : ℕ → Fin (r+1) → A
  | 0 => Fin.cons 1 (fun _ => 0)
  | j+1 => fun i =>
    Fin.cons (α := fun _ => A) 0 (fun k => G * rootPowerRow f G j k.castSucc) i -
      rootPowerRow f G j (Fin.last r) * f i

/-- Evaluation of one reduced power at a root. -/
theorem sum_rootPowerRow (f : Fin (r+1) → A) (G a : A)
    (ha : G * a^(r+1) + ∑ i, f i * a^i.val = 0) (j : ℕ) :
    ∑ i, rootPowerRow f G j i * a^i.val = (G*a)^j := by
  induction j with
  | zero => simp [rootPowerRow, Fin.sum_univ_succ]
  | succ j ih =>
    let v := rootPowerRow f G j
    have hs : (∑ i : Fin (r+1), (Fin.cons (α := fun _ => A) 0 (fun k => G * v k.castSucc) i) * a^i.val) =
        (G*a) * ∑ k : Fin r, v k.castSucc * a^k.val := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      simp only [Fin.cons_zero, zero_mul, zero_add, Fin.cons_succ, Fin.val_succ, pow_succ]
      exact Finset.sum_congr rfl fun _ _ => by ring
    simp only [rootPowerRow, sub_mul, Finset.sum_sub_distrib]
    change _ - ∑ i, v (Fin.last r) * f i * a^i.val = _
    rw [hs]
    have hl : ∑ i, v (Fin.last r) * f i * a^i.val = v (Fin.last r) * ∑ i, f i * a^i.val := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => mul_assoc ..
    rw [hl, eq_neg_of_add_eq_zero_left ((add_comm ..).trans ha), mul_neg, sub_neg_eq_add]
    rw [pow_succ' (G*a), ← ih, Fin.sum_univ_castSucc]
    change _ = G*a * ((∑ k : Fin r, v k.castSucc * a^k.val) + v (Fin.last r)*a^r)
    ring

/-- Remainder coefficients commute with specialization of the input coefficients. -/
theorem map_rootPowerRow {S : Type*} [CommRing S] (g : A →+* S)
    (f : Fin (r+1) → A) (G : A) (j : ℕ) (i : Fin (r+1)) :
    g (rootPowerRow f G j i) = rootPowerRow (g ∘ f) (g G) j i := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    refine Fin.cases ?_ (fun k => ?_) i <;> simp [rootPowerRow, ih]

/-- A `j`th remainder coefficient has total degree at most `j*d` when
each input coefficient has degree at most `d`. -/
theorem degree_rootPowerRow {σ K : Type*} [Field K] (f : Fin (r+1) → MvPolynomial σ K)
    (G : MvPolynomial σ K) (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) (hG : G.totalDegree ≤ d)
    (j : ℕ) (i : Fin (r+1)) : (rootPowerRow f G j i).totalDegree ≤ j*d := by
  induction j generalizing i with
  | zero => exact Fin.cases (by simp [rootPowerRow]) (fun k => by simp [rootPowerRow]) i
  | succ j ih =>
    rw [rootPowerRow, Nat.succ_mul]
    apply (totalDegree_sub ..).trans (max_le ?_ ?_)
    · refine Fin.cases (by simp) (fun k => ?_) i
      simpa only [Fin.cons_succ, Nat.add_comm (j*d) d] using
        (totalDegree_mul G _).trans (Nat.add_le_add hG (ih k.castSucc))
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (ih _) (hf _))

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchDegreeGraph

/-! # The graph algebra for separating a point from a parametrized image

For outputs `Y` and a point `c`, use the output coordinates together with the
parameter-scaled differences `t * (Yᵢ - cᵢ)`. A separating polynomial of any degree
puts `t` in the algebra generated by these functions. This is the qualitative
input to the effective normalization step of §9.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra

variable {I K : Type*} [Field K] {h : ℕ}

/-- Coordinates on the formal graph in one extra scalar parameter. -/
noncomputable def differenceCoordinates (c : I → K) : I ⊕ I → MvPolynomial (Option I) K :=
  Sum.elim (fun i => X (some i)) (fun i => X none * (X (some i) - C (c i)))

/-- Evaluate the formal output variables at the parametrization, preserving the extra
variable as coordinate zero. -/
noncomputable def liftParametrization (Y : I → MvPolynomial (Fin h) K) :
    MvPolynomial (Option I) K →ₐ[K] MvPolynomial (Fin (h+1)) K :=
  aeval (fun o => o.elim (X 0) (fun i => rename Fin.succ (Y i)))

/-- Realized graph coordinates in the `h + 1` parameters. -/
noncomputable def realizedDifferences (Y : I → MvPolynomial (Fin h) K) (c : I → K) :
    I ⊕ I → MvPolynomial (Fin (h+1)) K := liftParametrization Y ∘ differenceCoordinates c

private theorem lifted_substitute (Y : I → MvPolynomial (Fin h) K) (q : MvPolynomial I K) :
    aeval (fun i => rename Fin.succ (Y i)) q = rename Fin.succ (aeval Y q) := by
  rw [← comp_aeval]; rfl

/-- An equation nonzero at the target expresses the new parameter in the graph algebra. -/
theorem parameter_mem_graph (Y : I → MvPolynomial (Fin h) K) (c : I → K)
    (q : MvPolynomial I K) (hq : aeval Y q = 0) (hc : eval c q ≠ 0) :
    X (0 : Fin (h+1)) ∈ adjoin K (Set.range (realizedDifferences Y c)) := by
  let S := adjoin K (Set.range (realizedDifferences Y c))
  let y (i) := rename Fin.succ (Y i)
  have hy (i) : y i ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inl i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have hd (i) : X 0 * (y i - C (c i)) ∈ S := by
    have h := subset_adjoin (R := K) (Set.mem_range_self (f := realizedDifferences Y c) (.inr i))
    simpa [realizedDifferences, liftParametrization, differenceCoordinates, y, S] using h
  have ht (p : MvPolynomial I K) : X 0 * (aeval y p - C (eval c p)) ∈ S := by
    induction p using MvPolynomial.induction_on with
    | C x => simp
    | add p q hp hq =>
      simp only [map_add, add_sub_add_comm, mul_add]
      exact S.add_mem hp hq
    | mul_X p i hp =>
      simp only [map_mul, aeval_X, eval_X]
      convert! S.add_mem (S.mul_mem hp (hy i)) (S.mul_mem (S.algebraMap_mem (eval c p)) (hd i))
        using 1
      change _ = _ + C (eval c p) * _
      ring
  have h0 : aeval y q = 0 := by rw [lifted_substitute, hq, map_zero]
  have he := S.mul_mem (S.algebraMap_mem (-(eval c q)⁻¹)) (ht q)
  rw [h0, zero_sub, mul_neg] at he
  change C (-(eval c q)⁻¹) * -(X 0 * C (eval c q)) ∈ S at he
  simpa [mul_left_comm, ← map_mul, hc] using he

/-- The formal graph functions have degree at most two in the parameter and outputs. -/
theorem differenceCoordinates_degree (c : I → K) (i : I ⊕ I) :
    (differenceCoordinates c i).totalDegree ≤ 2 := by
  cases i with
  | inl i => simp [differenceCoordinates]
  | inr i =>
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X]
    have hd := totalDegree_sub_C_le (X (some i) : MvPolynomial (Option I) K) (c i)
    rw [totalDegree_X] at hd
    omega

/-- The realized coordinates have degree at most `d + 1` in the parameters. -/
theorem realizedDifferences_degree {d : ℕ} (Y : I → MvPolynomial (Fin h) K)
    (hY : ∀ i, (Y i).totalDegree ≤ d) (c : I → K) (i : I ⊕ I) :
    (realizedDifferences Y c i).totalDegree ≤ d+1 := by
  cases i with
  | inl i =>
    simpa only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inl,
      liftParametrization, aeval_X, Option.elim_some] using
      ((totalDegree_rename_le Fin.succ (Y i)).trans ((hY i).trans (Nat.le_succ d)))
  | inr i =>
    simp only [realizedDifferences, Function.comp_apply, differenceCoordinates, Sum.elim_inr,
      liftParametrization, map_mul, map_sub, aeval_X, aeval_C, algebraMap_eq, Option.elim_some,
      Option.elim_none]
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    apply Nat.add_le_add_right
    apply (totalDegree_sub ..).trans
    simpa using (totalDegree_rename_le Fin.succ (Y i)).trans (hY i)

/-- Substituting polynomials of degree at most `b` multiplies total degree by at most `b`. -/
theorem substitute_degree {V W : Type*} {b : ℕ} (f : V → MvPolynomial W K)
    (hf : ∀ i, (f i).totalDegree ≤ b) (q : MvPolynomial V K) :
    (aeval f q).totalDegree ≤ b*q.totalDegree := by
  classical
  conv_lhs => rw [q.as_sum, map_sum]
  apply totalDegree_finsetSum_le
  intro a ha
  rw [aeval_monomial, algebraMap_eq]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  calc
    _ ≤ ∑ i ∈ a.support, (f i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * b := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hf i))
    _ ≤ b*q.totalDegree := by
      rw [← Finset.sum_mul, Nat.mul_comm b]
      exact Nat.mul_le_mul_right _ (le_totalDegree ha)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveDimension

/-!
# A horizontal component through an isolated special-fiber point

At the isolated point of (9.1), the local height exceeds the number of
deformation equations. A minimal prime of the equations below that point
is horizontal, and the point has height exactly one on this component.
This is the local Krull dimension argument in the proof of Proposition 9.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- The component through an isolated special-fiber point has a nonvanishing
parameter and local dimension one, provided the ambient local dimension is
larger than the number of equations. -/
theorem exists_horizontal_component {R : Type*} [CommRing R] [IsNoetherianRing R]
    (eqns : Finset R) (t : R) (m : Ideal R)
    (isolated : m ∈ (Ideal.span (eqns : Set R) ⊔ Ideal.span {t}).minimalPrimes)
    (dimension : (eqns.card : ℕ∞) < m.height) :
    ∃ P ∈ (Ideal.span (eqns : Set R)).minimalPrimes, P < m ∧ t ∉ P ∧
      (m.map (Ideal.Quotient.mk P)).height = 1 := by
  let I := Ideal.span (eqns : Set R)
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le (I := I)
    (le_sup_left.trans isolated.le)
  have : P.IsPrime := hP.isPrime
  have hlt : P < m := lt_of_le_of_ne hPm (fun e => by
    have bound := Ideal.height_le_card_of_mem_minimalPrimes_span_finset hP
    exact dimension.not_ge (e ▸ bound))
  have htP : t ∉ P := fun ht => hlt.not_ge (isolated.2
    ⟨hP.isPrime, sup_le hP.le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht))⟩ hPm)
  have hiso : m ∈ (P ⊔ Ideal.span {t}).minimalPrimes := by
    refine ⟨⟨isolated.isPrime, sup_le hPm (le_sup_right.trans isolated.le)⟩, ?_⟩
    intro Q hQ hQm
    exact isolated.2 ⟨hQ.1, (sup_le_sup_right hP.le _).trans hQ.2⟩ hQm
  have hne : m.map (Ideal.Quotient.mk P) ≠ ⊥ := by
    rw [ne_eq, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
    exact hlt.not_ge
  refine ⟨P, hP, hlt, htP, le_antisymm (Ideal.map_height_le_one_of_mem_minimalPrimes hiso) ?_⟩
  exact Order.one_le_iff_ne_zero.mpr (mt Ideal.height_eq_zero_iff_eq_bot.mp hne)

/-- A nonzero parameter vanishing at a point of an integral component gives a
dominant map from the component to the affine line over the ground field. -/
theorem parameter_dominant {K A : Type*} [Field K] [CommRing A] [IsDomain A] [Algebra K A]
    (t : A) (ht : t ≠ 0) (point : Ideal A) (proper : point ≠ ⊤) (at_zero : t ∈ point) :
    Function.Injective (Polynomial.aeval (R := K) t) :=
  transcendental_iff_injective.mp fun h =>
    proper (point.eq_top_of_isUnit_mem at_zero (h.isIntegral.isUnit ht))

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchDegreeNormalization

/-! # Bounded monic relations inside polynomially parametrized algebras

For the coefficient specialization in §9.1 the number of output coordinates can be
exponential. The degree estimate must depend on the number of parameters. We normalize
the subalgebra generated by the given coordinates after adjoining an independent subset
of the parameter variables. Setting those independent variables to zero recovers a
relation using only the original coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Algebra VPVNP.RadicalCertificate

variable {K I : Type*} [Field K] [Infinite K] [Fintype I] {m D : ℕ}

private theorem normalized_relation
    (S : Subalgebra K (MvPolynomial (Fin m) K)) [Algebra.IsAlgebraic S (MvPolynomial (Fin m) K)]
    (v : I → S) (hv : adjoin K (Set.range v) = ⊤)
    (hd : ∀ i, (v i).val.totalDegree ≤ D) (T : S) (hT : T.val.totalDegree ≤ D) :
    ∃ (Q : Fin m → S) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range v)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let v' := v ∘ (Fintype.equivFin I).symm
  have hr : Set.range v' = Set.range v := (Fintype.equivFin I).symm.surjective.range_comp v
  have hi (a : S) : IsIntegral (adjoin K (Set.range v')) a := by
    let z : adjoin K (Set.range v') := ⟨a, by rw [hr, hv]; trivial⟩
    exact isIntegral_algebraMap (x := z)
  obtain ⟨r, Q, hspan, hQ, hInt⟩ := VPVNP.LinearNormalization.exists_of_integral_adjoin v' hi
  have : Algebra.IsIntegral (adjoin K (Set.range Q)) S := ⟨hInt⟩
  have hb : IsTranscendenceBasis K Q :=
    (algebraicIndependent_iff_injective_aeval.mpr hQ).isTranscendenceBasis_iff_isAlgebraic.mpr
      ⟨fun a => (hInt a).isAlgebraic⟩
  have hdim := (hb.algebraMap_comp (A := MvPolynomial (Fin m) K)).cardinalMk_eq
    (IsTranscendenceBasis.mvPolynomial (Fin m) K)
  have : r = m := by simpa using hdim
  subst r
  rw [hr] at hspan
  have hdeg (j) : (Q j).val.totalDegree ≤ D := by
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hspan j)
    rw [← ha]
    change (S.val (∑ i, a i • v i)).totalDegree ≤ D
    simp only [map_sum, map_smul]
    exact totalDegree_finsetSum_le fun i _ => (totalDegree_smul_le ..).trans (hd i)
  let x : Fin (m+1) → S := Fin.cons T Q
  obtain ⟨W, hW, hWd, hWz⟩ := perron_relation (S.val ∘ x)
    (fun i => Fin.cases hT hdeg i)
  have hz : aeval x W = 0 := by
    apply Subtype.val_injective (p := (· ∈ S))
    change S.val ((aeval x) W) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    exact hWz
  have hiT : IsIntegral (aeval Q : MvPolynomial (Fin m) K →ₐ[K] S).range T := by
    rw [← adjoin_range_eq_range_aeval]
    exact hInt T
  obtain ⟨U, hmon, heq, _, hle⟩ := monic_relation_of_relation Q T hQ hiT W hW hz
  exact ⟨Q, U, hspan, hle.trans hWd, hmon, heq⟩

omit [Infinite K] in
private theorem map_relation {V A A' : Type*} [CommRing A] [CommRing A'] [Algebra K A]
    [Algebra K A'] (f : A →ₐ[K] A') (x : V → A) (q : MvPolynomial V K) (hq : aeval x q = 0) :
    aeval (f ∘ x) q = 0 := by
  change aeval (fun i => f (x i)) q = 0
  rw [← comp_aeval, AlgHom.comp_apply, hq, map_zero]

set_option maxHeartbeats 1000000 in
/-- An element of a polynomially parametrized algebra satisfies a monic relation in
linear combinations of its generators. The total degree is bounded in terms of parameter
count and generator degree, independently of the number of generators. -/
theorem monic_relation_in_span (g : I → MvPolynomial (Fin m) K)
    (T : MvPolynomial (Fin m) K) (hT : T ∈ adjoin K (Set.range g))
    (hTd : T.totalDegree ≤ D) (hd : ∀ i, (g i).totalDegree ≤ D) (hD : 1 ≤ D) :
    ∃ (Q : Fin m → MvPolynomial (Fin m) K) (U : MvPolynomial (Fin (m+1)) K),
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      U.totalDegree ≤ perronSimplexBound m D ∧ (finSuccEquiv K m U).Monic ∧
      aeval (Fin.cons T Q) U = 0 := by
  classical
  let A := MvPolynomial (Fin m) K
  let B := adjoin K (Set.range g)
  let allX : Set A := Set.range X
  have hxTop : adjoin B allX = ⊤ := by
    apply top_unique
    intro a _
    induction a using MvPolynomial.induction_on with
    | C k => exact (adjoin B allX).algebraMap_mem (algebraMap K B k)
    | add p q hp hq => exact (adjoin B allX).add_mem (hp trivial) (hq trivial)
    | mul_X p i hp => exact (adjoin B allX).mul_mem (hp trivial) (subset_adjoin ⟨i, rfl⟩)
  have : Algebra.IsAlgebraic (adjoin B allX) A := ⟨fun x => by
    let z : adjoin B allX := ⟨x, by rw [hxTop]; trivial⟩
    exact isAlgebraic_algebraMap (A := A) z⟩
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_subset (R := B) allX
  let j : s → A := Subtype.val
  let : Fintype s := ((Set.finite_range (X : Fin m → A)).subset hs).fintype
  let S' := adjoin B (Set.range j)
  let S := S'.restrictScalars K
  have : Algebra.IsAlgebraic S A := hb.isAlgebraic
  let lifted (i : I) : S := algebraMap B S' ⟨g i, subset_adjoin ⟨i, rfl⟩⟩
  let ind (a : s) : S := ⟨j a, subset_adjoin ⟨a, rfl⟩⟩
  let v : I ⊕ s → S := Sum.elim lifted ind
  have hr : Set.range (S.val ∘ v) = Set.range g ∪ Set.range j := by
    ext x
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl ⟨i, rfl⟩
      · exact Or.inr ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hv : adjoin K (Set.range v) = ⊤ := by
    apply Subalgebra.map_injective (f := S.val) Subtype.val_injective
    rw [AlgHom.map_adjoin, ← Set.range_comp, hr, adjoin_union_eq_adjoin_adjoin, Algebra.map_top,
      Subalgebra.range_val]
  let t : S := algebraMap B S' ⟨T, hT⟩
  obtain ⟨Q, U, hQ, hUd, hmon, hz⟩ := normalized_relation S v hv
    (fun i => by
      cases i with
      | inl k => exact hd k
      | inr a =>
        obtain ⟨k, hk⟩ := hs a.property
        change (j a).totalDegree ≤ D
        rw [← show X k = j a from hk, totalDegree_X]
        exact hD) t hTd
  let retractB : S' →ₐ[B] B := (aeval (fun _ : s => (0 : B))).comp hb.1.repr
  let retract : S →ₐ[K] A := B.val.comp (retractB.restrictScalars K)
  have hfix (x : B) : retract (algebraMap B S' x) = (x : A) :=
    congrArg B.val (retractB.commutes x)
  have hkill (a : s) : retract (ind a) = 0 := by
    have ha : hb.1.repr (ind a) = X a := by
      apply hb.1
      exact (hb.1.aeval_repr (ind a)).trans (aeval_X (R := B) (Subtype.val : s → A) a).symm
    change B.val (aeval (fun _ : s => (0 : B)) (hb.1.repr (ind a))) = 0
    rw [ha, aeval_X, map_zero]
  refine ⟨retract ∘ Q, U, fun k => ?_, hUd, hmon, ?_⟩
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp (hQ k)
    change retract (Q k) ∈ _
    rw [← ha, map_sum]
    apply Submodule.sum_mem
    intro i _
    rw [map_smul]
    apply Submodule.smul_mem
    cases i with
    | inl k =>
      rw [show retract (v (.inl k)) = g k from hfix _]
      exact Submodule.subset_span ⟨k, rfl⟩
    | inr a => rw [show retract (v (.inr a)) = 0 from hkill a]; exact Submodule.zero_mem _
  · have he : retract ∘ Fin.cons t Q = Fin.cons T (retract ∘ Q) := by
      funext i
      exact Fin.cases (hfix _) (fun _ => rfl) i
    rw [← he]
    exact map_relation retract _ U hz

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSlice

/-! # The weighted slices of Proposition 9.2

The coefficient of the digit exponent records an original output equation, and the
higher powers record the affine hyperplanes. The dense output coordinates need not be
supplied to the evaluator: one evaluation of the table and one stored offset suffice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Finset

/-- Exponent of the output coordinate with multiindex `ν` in base `b`. -/
def digitExponent {k : ℕ} (b : ℕ) (ν : Fin k → ℕ) : ℕ := Nat.ofDigits b (List.ofFn ν)

/-- The digit encoding is the exponent produced by Kronecker substitution. -/
theorem digitExponent_eq_sum {k b : ℕ} (ν : Fin k → ℕ) :
    digitExponent b ν = ∑ i, b ^ i.val * ν i := by
  induction k with
  | zero => simp [digitExponent]
  | succ k ih =>
    rw [digitExponent, List.ofFn_succ, Nat.ofDigits_cons, Fin.sum_univ_succ]
    rw [← digitExponent, ih, Finset.mul_sum]
    simp [pow_succ', mul_assoc]

/-- Each digit string of length `k` gives an exponent below `b^k`. -/
theorem digitExponent_lt {k b : ℕ} (hb : 1 < b) {ν : Fin k → ℕ} (hν : ∀ i, ν i < b) :
    digitExponent b ν < b ^ k := by
  have hd : ∀ v ∈ List.ofFn ν, v < b := by simpa using hν
  simpa [digitExponent] using Nat.ofDigits_lt_base_pow_length hb hd

/-- Distinct bounded multiindices have distinct slice exponents, also with leading zero digits. -/
theorem digitExponent_inj {k b : ℕ} (hb : 1 < b) {ν μ : Fin k → ℕ}
    (hν : ∀ i, ν i < b) (hμ : ∀ i, μ i < b) (he : digitExponent b ν = digitExponent b μ) :
    ν = μ :=
  List.ofFn_inj.mp <| Nat.ofDigits_inj_of_len_eq hb (by simp)
    (by simpa using hν) (by simpa using hμ) he

/-- One-variable slice through the output residuals `p` and affine constraints `ℓ`. -/
noncomputable def slicePolynomial {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ)
    (p : MvPolynomial (Fin k) R) (ℓ : Fin s → R) : Polynomial R :=
  (∑ ν ∈ p.support, Polynomial.monomial (digitExponent b ν) (p.coeff ν)) +
    ∑ j, Polynomial.monomial (b ^ k + (j.val + 1)) (ℓ j)

private theorem support_lt {R : Type*} [CommRing R] {k b : ℕ}
    {p : MvPolynomial (Fin k) R} (hd : p.totalDegree < b) {ν : Fin k →₀ ℕ}
    (hν : ν ∈ p.support) (i : Fin k) : ν i < b :=
  ((MvPolynomial.monomial_le_degreeOf i hν).trans (MvPolynomial.degreeOf_le_totalDegree p i)).trans_lt hd

/-- Reading the coefficient at a bounded output exponent recovers the output equation. -/
theorem coeff_slice_output {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    {ν : Fin k →₀ ℕ} (hν : ν ∈ p.support) :
    (slicePolynomial b p ℓ).coeff (digitExponent b ν) = p.coeff ν := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have h₁ : ∀ j : Fin s, b ^ k + (j.val + 1) ≠ digitExponent b ν := by
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  simp only [ite_eq_right (h₁ _), sum_const_zero, add_zero]
  rw [Finset.sum_eq_single_of_mem ν hν]
  · simp
  · intro μ hμ hne
    exact ite_eq_right (fun he ↦ hne (DFunLike.coe_injective
      (digitExponent_inj hb (support_lt hd hμ) (support_lt hd hν) he)))

/-- The disjoint high exponents recover each original affine constraint. -/
theorem coeff_slice_hyperplane {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) (j : Fin s) :
    (slicePolynomial b p ℓ).coeff (b ^ k + (j.val + 1)) = ℓ j := by
  classical
  simp only [slicePolynomial, Polynomial.coeff_add, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  have hzero : ∀ ν ∈ p.support, digitExponent b ν ≠ b ^ k + (j.val + 1) := by
    intro ν hν
    have := digitExponent_lt hb (support_lt hd hν)
    omega
  rw [Finset.sum_eq_zero (fun ν hν ↦ ite_eq_right (hzero ν hν)), zero_add]
  simp [← Fin.ext_iff]

/-- Nonzero original equations at a point give a nonzero exclusion polynomial in the slice scalar. -/
theorem slicePolynomial_ne_zero {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R)
    (hne : p ≠ 0 ∨ ∃ j, ℓ j ≠ 0) : slicePolynomial b p ℓ ≠ 0 := by
  intro he
  rcases hne with hp | ⟨j, hj⟩
  · obtain ⟨ν, hν⟩ := MvPolynomial.support_nonempty.mpr hp
    have h := coeff_slice_output hb p hd ℓ hν
    rw [he, Polynomial.coeff_zero] at h
    exact (MvPolynomial.mem_support_iff.mp hν) h.symm
  · have h := coeff_slice_hyperplane hb p hd ℓ j
    rw [he, Polynomial.coeff_zero] at h
    exact hj h.symm

/-- The univariate bad-locus polynomial has degree at most `b^k+s`. -/
theorem natDegree_slicePolynomial_le {R : Type*} [CommRing R] {k s b : ℕ} (hb : 1 < b)
    (p : MvPolynomial (Fin k) R) (hd : p.totalDegree < b) (ℓ : Fin s → R) :
    (slicePolynomial b p ℓ).natDegree ≤ b ^ k + s := by
  apply (Polynomial.natDegree_add_le ..).trans (max_le ?_ ?_)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro ν hν
    exact (Polynomial.natDegree_monomial_le _).trans <|
      (digitExponent_lt hb (support_lt hd hν)).le.trans (Nat.le_add_right ..)
  · apply Polynomial.natDegree_sum_le_of_forall_le
    intro j _
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.add_le_add_left j.isLt _)

/-- The weighted coordinate sum is one evaluation of the multivariate polynomial. -/
theorem eval_at_digit_powers {R : Type*} [CommRing R] {k : ℕ} (b : ℕ)
    (a : R) (p : MvPolynomial (Fin k) R) :
    MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) p =
      ∑ ν ∈ p.support, p.coeff ν * a ^ digitExponent b ν := by
  rw [MvPolynomial.eval_eq']
  simp only [digitExponent_eq_sum, ← pow_mul, prod_pow_eq_pow_sum]

/-- Using one offset in the advice, the weighted output residuals are evaluated by a single
homogeneous-table evaluation, plus the affine corrections. -/
theorem eval_slice_with_offset {R : Type*} [CommRing R] {k s : ℕ} (b : ℕ) (a : R)
    (table prescribed : MvPolynomial (Fin k) R) (ℓ : Fin s → R) :
    (slicePolynomial b (table - prescribed) ℓ).eval a =
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) table -
      MvPolynomial.eval (fun i : Fin k ↦ a ^ (b ^ i.val)) prescribed +
      ∑ j, ℓ j * a ^ (b ^ k + (j.val + 1)) := by
  rw [slicePolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_monomial]
  rw [← eval_at_digit_powers, map_sub]

/-- For the manuscript's `2n` variables, every exponent below `B` fits in `2n²` bits. -/
theorem size_exponent_le {n e : ℕ} (he : e < (n + 1) ^ (2 * n)) :
    e.size ≤ 2 * n * n := by
  rw [Nat.size_le]
  apply he.trans_le
  calc
    _ ≤ (2 ^ n) ^ (2 * n) := Nat.pow_le_pow_left n.lt_two_pow_self _
    _ = _ := by rw [← pow_mul, mul_comm n (2 * n)]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecialization

/-!
# Preserving a rational row relation in small prime characteristic

The coefficient matrix in Lemma 9.1 of *An explicit VNP family requires
superpolynomial border circuit size over every field* has many more columns
than rows. A maximal minor of the original matrix preserves the rank on
reduction. Since adjoining the target row did not increase the rational rank,
it cannot increase the rank modulo the chosen prime either.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open Set VPVNP VPVNP.CertificateReduction VPVNP.Crossing VPVNP.RankQuery

private theorem cast_augment {n m : ℕ} (R : Type*) [CommRing R]
    (M : Matrix (Fin n) (Fin m) ℤ) (v : Fin m → ℤ) :
    castMatrix R (augment M v) = augment (castMatrix R M) (fun j => (v j : R)) := by
  ext i j
  refine Fin.cases ?_ (fun i => ?_) i <;> rfl

/-- Any prime preserving a maximal minor of the coefficient matrix preserves
membership of the target in its row span. -/
theorem rowSpan_of_not_dvd_minor {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row))
    (I : powersetCard (Fin n) (castMatrix ℚ M).rank)
    (J : powersetCard (Fin m) (castMatrix ℚ M).rank)
    (p : ℕ) [Fact p.Prime] (hp : ¬ (p : ℤ) ∣ compound _ M I J) :
    (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  have hr : (castMatrix ℚ (augment M v)).rank ≤ (castMatrix ℚ M).rank := by
    rw [cast_augment, ← not_lt, rank_lt_augment_iff]
    exact not_not_intro hv
  have hn : compound _ (castMatrix (ZMod p) M) I J ≠ 0 := by
    rw [cast_compound]
    exact fun h => hp ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h)
  have hle : (castMatrix ℚ M).rank ≤ (castMatrix (ZMod p) M).rank :=
    le_of_not_gt (fun hlt => hn (compound_eq_zero_of_rank_lt _ hlt I J))
  by_contra h
  have hlt := (rank_lt_augment_iff _ _).mpr h
  rw [← cast_augment] at hlt
  exact hlt.not_ge ((rank_mod_le_rat (augment M v) p).trans (hr.trans hle))

private theorem prime_size {a b e q p : ℕ} (hq : q ≤ 2 ^ a)
    (hp : p ≤ 2 * ((a+b)*q + e + 2)^2) :
    p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) := by
  have hbase : (a+b)*q + e + 2 ≤ 2 ^ (a + Nat.clog 2 (a+b+e+2)) := calc
    (a+b)*q + e + 2 ≤ (a+b)*2^a + (e+2)*2^a := by
      have h := Nat.mul_le_mul_left (a+b) hq
      have h' := Nat.le_mul_of_pos_right (e+2) (by positivity : 0 < 2^a)
      omega
    _ = (a+b+e+2)*2^a := by ring
    _ ≤ 2 ^ Nat.clog 2 (a+b+e+2) * 2^a :=
      Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide) _)
    _ = _ := by rw [← pow_add, Nat.add_comm]
  refine hp.trans ((Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left hbase 2)).trans ?_)
  rw [← pow_mul, Nat.mul_comm (a + _), pow_succ, Nat.mul_comm]

private theorem good_prime_fin {n m : ℕ} (M : Matrix (Fin n) (Fin m) ℤ)
    (v : Fin m → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : n ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (castMatrix ℚ M).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧
      (fun j => (v j : ZMod p)) ∈ Submodule.span (ZMod p) (range (castMatrix (ZMod p) M).row) := by
  let N := castMatrix ℚ M
  let q := N.rank
  have hq : q ≤ 2 ^ a := (by simpa [q] using N.rank_le_card_height : q ≤ n).trans hn
  obtain ⟨I, hI, _⟩ := exists_isolatedBasis ℚ N.row N.rank_eq_finrank_span_row
  obtain ⟨J, hJ, _⟩ := exists_isolatedBasis ℚ N.col N.rank_eq_finrank_span_cols
  have hIJ := (compound_ne_zero_iff N rfl I J).mpr ⟨hI, hJ⟩
  let D := compound q M I J
  have hD : D ≠ 0 := by
    intro h
    apply hIJ
    rw [cast_compound]
    change (D : ℚ) = 0
    rw [h, Int.cast_zero]
  have hsize : D.natAbs ≤ 2 ^ ((a+b)*q) := calc
    D.natAbs ≤ q.factorial * (2 ^ b)^q := natAbs_compound_le M _ hM I J
    _ ≤ (2 ^ a)^q * (2 ^ b)^q :=
      Nat.mul_le_mul_right _ (q.factorial_le_pow.trans (Nat.pow_le_pow_left hq q))
    _ = 2 ^ ((a+b)*q) := by rw [← mul_pow, ← pow_add, pow_mul]
  have hprod : (D * exclusion).natAbs ≤ 2 ^ ((a+b)*q + e) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_le_mul hsize he
  obtain ⟨p, hp, hbound, havoid⟩ :=
    exists_small_prime_not_dvd_int (mul_ne_zero hD hex) hprod
  let : Fact p.Prime := ⟨hp⟩
  exact ⟨p, hp, prime_size hq hbound, fun h => havoid (dvd_mul_of_dvd_right h _),
    rowSpan_of_not_dvd_minor M v hv I J p (fun h => havoid (dvd_mul_of_dvd_left h _))⟩

private theorem rowSpan_reindex {K I J I' J' : Type*} [Field K]
    (M : Matrix I J K) (v : J → K) (rows : I' ≃ I) (cols : J' ≃ J) :
    v ∘ cols ∈ Submodule.span K (range (M.submatrix rows cols).row) ↔
      v ∈ Submodule.span K (range M.row) := by
  let E := LinearEquiv.funCongrLeft K K cols
  change E v ∈ Submodule.span K (range ((E ∘ M.row) ∘ rows)) ↔ _
  rw [rows.surjective.range_comp, range_comp]
  change E v ∈ Submodule.span K (E.toLinearMap '' range M.row) ↔ _
  rw [← Submodule.map_span]
  constructor
  · rintro ⟨w, hw, he⟩
    exact E.injective he ▸ hw
  · exact fun hv => ⟨v, hv, rfl⟩

/-- Row relations survive scalar extension along any ring homomorphism. -/
theorem rowSpan_map {I J R S : Type*} [Fintype I] [CommRing R] [CommRing S]
    (M : Matrix I J R) (v : J → R) (f : R →+* S)
    (hv : v ∈ Submodule.span R (range M.row)) :
    f ∘ v ∈ Submodule.span S (range (M.map f).row) := by
  rw [← range_vecMulLinear] at hv ⊢
  obtain ⟨w, rfl⟩ := hv
  refine ⟨f ∘ w, ?_⟩
  funext j
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

/-- With at most `2^a` rows, `b` bits per entry and a fixed exclusion integer
of absolute value at most `2^e`, one prime of the displayed size preserves
the target row relation over every field of that characteristic. -/
theorem exists_bounded_rowSpan_prime {I J : Type*} [Fintype I] [Fintype J]
    (M : Matrix I J ℤ) (v : J → ℤ) (exclusion : ℤ) (a b e : ℕ)
    (hn : Fintype.card I ≤ 2 ^ a) (hM : ∀ i j, (M i j).natAbs ≤ 2 ^ b)
    (hex : exclusion ≠ 0) (he : exclusion.natAbs ≤ 2 ^ e)
    (hv : (fun j => (v j : ℚ)) ∈ Submodule.span ℚ (range (M.map (Int.castRingHom ℚ)).row)) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ (2*(a + Nat.clog 2 (a+b+e+2)) + 1) ∧
      ¬ (p : ℤ) ∣ exclusion ∧ ∀ (K : Type*) [Field K] [CharP K p],
      (fun j => (v j : K)) ∈ Submodule.span K (range (M.map (Int.castRingHom K)).row) := by
  classical
  let rows := (Fintype.equivFin I).symm
  let cols := (Fintype.equivFin J).symm
  obtain ⟨p, hp, hsize, hnot, hm⟩ := good_prime_fin (M.submatrix rows cols) (v ∘ cols)
    exclusion a b e hn (fun i j => hM _ _) hex he
    ((rowSpan_reindex (M.map (Int.castRingHom ℚ)) (fun j => (v j : ℚ)) rows cols).mpr hv)
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _
  let : Fact p.Prime := ⟨hp⟩
  have h := (rowSpan_reindex (M.map (Int.castRingHom (ZMod p))) (fun j => (v j : ZMod p))
    rows cols).mp hm
  have hh := rowSpan_map _ _ (ZMod.castHom (dvd_refl p) K) h
  simpa only [Function.comp_def, map_intCast, Int.coe_castRingHom,
    Matrix.map, Matrix.of_apply] using hh

end Specialization

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueLaurent

/-! # Cartier extraction at a branch

Section 10 of *An explicit VNP family requires superpolynomial border circuit size
over every field* works in a completion κ((s)). We represent a differential
η = f(s) ds by its Laurent coefficient series f(s).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries
open scoped LaurentSeries PowerSeries

variable {K : Type*} [Field K]

private theorem frobenius_shift (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) :
    D ^ p ^ u =
      single ((p ^ u : ℕ) * D.order : ℤ) 1 *
      ofPowerSeries ℤ K (PowerSeries.map (iterateFrobenius K p u)
        (PowerSeries.expand (p ^ u) (expChar_pow_pos K p u).ne' D.powerSeriesPart)) := by
  rw [PowerSeries.map_iterateFrobenius_expand p (expChar_pos K p).ne', map_pow,
    ← one_pow (p ^ u) (M := K), ← nsmul_eq_mul, ← single_pow, ← mul_pow]
  congr 1
  exact D.single_order_mul_powerSeriesPart.symm

/-- Frobenius raises the coefficient to the same power and multiplies its index by that power. -/
theorem coeff_pow_frobenius_mul (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ) :
    (D ^ p ^ u).coeff ((p ^ u : ℕ) * i) = D.coeff i ^ p ^ u := by
  let q := p ^ u
  have hq := expChar_pow_pos K p u
  have hq' : 0 < (q : ℤ) := by exact_mod_cast hq
  by_cases h : i < D.order
  · rw [coeff_eq_zero_of_lt_order h, zero_pow hq.ne', coeff_eq_zero_of_lt_order]
    rw [order_pow, nsmul_eq_mul]
    exact mul_lt_mul_of_pos_left h hq'
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i = D.order + k := ⟨(i - D.order).toNat, by omega⟩
    rw [hk, frobenius_shift p u D, coeff_single_mul, one_mul,
      show ((p ^ u : ℕ) : ℤ) * (D.order + k) - (p ^ u : ℕ) * D.order =
        (↑((p ^ u) * k) : ℤ) by push_cast; ring, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_mul, LaurentSeries.powerSeriesPart_coeff]
    rfl

/-- All other Laurent coefficients of a Frobenius power vanish. -/
theorem coeff_pow_frobenius_of_not_dvd (p u : ℕ) [ExpChar K p] (D : LaurentSeries K) (i : ℤ)
    (hi : ¬ ((p ^ u : ℕ) : ℤ) ∣ i) : (D ^ p ^ u).coeff i = 0 := by
  by_cases h : i < ((p ^ u : ℕ) : ℤ) * D.order
  · apply coeff_eq_zero_of_lt_order
    simpa [order_pow, nsmul_eq_mul] using h
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, i - ((p ^ u : ℕ) : ℤ) * D.order = k :=
      ⟨(i - ((p ^ u : ℕ) : ℤ) * D.order).toNat, by omega⟩
    have hd : ¬ p ^ u ∣ k := by
      intro hd
      apply hi
      rw [← sub_add_cancel i (((p ^ u : ℕ) : ℤ) * D.order), hk]
      exact dvd_add (Int.natCast_dvd_natCast.mpr hd) (dvd_mul_right _ _)
    rw [frobenius_shift p u D, coeff_single_mul, one_mul, hk, ofPowerSeries_apply_coeff,
      PowerSeries.coeff_map, PowerSeries.coeff_expand_of_not_dvd _ _ _ hd, map_zero]



variable (p u : ℕ) [ExpChar K p] [PerfectRing K p]

/-- The Cartier operator on the coefficients of differentials in κ((s)) ds, for q = pᵘ. -/
noncomputable def cartier (η : LaurentSeries K) : LaurentSeries K :=
  ofSuppBddBelow (fun i : ℤ => (iterateFrobeniusEquiv K p u).symm
    (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1))) <| by
    refine ⟨min 0 η.order - 1, fun i hi => ?_⟩
    contrapose! hi
    rw [Function.notMem_support, coeff_eq_zero_of_lt_order, map_zero]
    have hq : (1 : ℤ) ≤ ((p ^ u : ℕ) : ℤ) := by exact_mod_cast expChar_pow_pos K p u
    have hi' : i + 1 ≤ 0 := by omega
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hq) hi', min_le_right 0 η.order]

/-- The coefficient of sⁱ in the extracted differential. -/
theorem cartier_coeff (η : LaurentSeries K) (i : ℤ) :
    (cartier p u η).coeff i = (iterateFrobeniusEquiv K p u).symm
      (η.coeff ((p ^ u : ℕ) * i + (p ^ u : ℕ) - 1)) := rfl

/-- Residue of the differential η(s) ds at the chosen uniformizer. -/
def res (η : LaurentSeries K) : K := η.coeff (-1)

/-- Cartier extracts the inverse Frobenius of the residue. -/
theorem res_cartier (η : LaurentSeries K) :
    res (cartier p u η) = (iterateFrobeniusEquiv K p u).symm (res η) := by
  simp [res, cartier_coeff]

/-- Multiplication by a q-th power before Cartier becomes ordinary multiplication after it. -/
theorem cartier_pow_mul (D η : LaurentSeries K) :
    cartier p u (D ^ p ^ u * η) = D * cartier p u η := by
  ext k
  let q : ℤ := (p ^ u : ℕ)
  let j : ℤ := q * k + q - 1
  have hq : q ≠ 0 := by dsimp [q]; exact_mod_cast (expChar_pow_pos K p u).ne'
  let e := iterateFrobeniusEquiv K p u
  apply e.injective
  change e (e.symm ((D ^ p ^ u * η).coeff j)) = e ((D * cartier p u η).coeff k)
  rw [e.apply_symm_apply, coeff_mul, coeff_mul, map_sum]
  symm
  have indexEq {a b : ℤ} (hab : a + b = k) :
      j - q * a = q * b + q - 1 := by dsimp [j]; rw [← hab]; ring
  have leftDiv {a : ℤ} (h : (D ^ p ^ u).coeff a ≠ 0) : q ∣ a :=
    by_contra fun hn => h (coeff_pow_frobenius_of_not_dvd p u D a hn)
  apply Finset.sum_nbij' (fun ab : ℤ × ℤ => (q * ab.1, j - q * ab.1))
    (fun ab : ℤ × ℤ => (ab.1 / q, k - ab.1 / q))
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, hk⟩ := hab
    rw [coeff_pow_frobenius_mul, indexEq hk]
    exact ⟨pow_ne_zero _ ha, fun hz => hb (by rw [cartier_coeff, hz, map_zero]), by
      dsimp [j]; rw [← hk]; ring⟩
  · rintro ⟨a, b⟩ hab
    simp only [Finset.mem_antidiagonal, mem_support] at hab ⊢
    obtain ⟨ha, hb, h⟩ := hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ha)
    have hkb : q * (k - a / q) + q - 1 = b := by
      dsimp [j] at h
      rw [mul_sub, hqa]
      omega
    refine ⟨?_, ?_, by omega⟩
    · rw [← hqa, coeff_pow_frobenius_mul] at ha
      exact fun hz => ha (by rw [hz, zero_pow (expChar_pow_pos K p u).ne'])
    · rw [cartier_coeff, hkb]
      simpa only [map_zero] using e.symm.injective.ne hb
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    simp only [Int.mul_ediv_cancel_left _ hq, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, _, h⟩ := Finset.mem_antidiagonal.mp hab
    have hqa := Int.mul_ediv_cancel_of_dvd (leftDiv ((mem_support _ _).mp ha))
    simp only [hqa, Prod.mk.injEq, true_and]
    omega
  · rintro ⟨a, b⟩ hab
    have hk := (Finset.mem_antidiagonal.mp hab).2.2
    rw [map_mul, coeff_pow_frobenius_mul, indexEq hk, cartier_coeff]
    change D.coeff a ^ p ^ u * e (e.symm _) = _
    rw [e.apply_symm_apply]

omit [PerfectRing K p] in
/-- If A is regular, its nonconstant part vanishes to positive order. Raising it to
q cancels every pole of the test of order at most q, even when the monomials
which sum to A individually have poles. -/
theorem res_pow_mul_of_regular (A η : LaurentSeries K) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    res (A ^ p ^ u * η) = A.coeff 0 ^ p ^ u * res η := by
  have : ExpChar (LaurentSeries K) p :=
    expChar_of_injective_ringHom (f := HahnSeries.C) HahnSeries.C_injective p
  let z := A.coeff 0
  let d := A - C z
  have hq := expChar_pow_pos K p u
  have cancel : res (d ^ p ^ u * η) = 0 := by
    by_cases hd : d = 0
    · simp [hd, res, zero_pow hq.ne']
    by_cases he : η = 0
    · simp [he, res]
    have hpos : 1 ≤ d.order := by
      apply (le_order_iff_forall hd).mpr
      intro j hj
      change (A - C z).coeff j = 0
      rw [coeff_sub, C_apply]
      rcases eq_or_lt_of_le (show j ≤ 0 by omega) with rfl | hj'
      · simp [z]
      · rw [coeff_eq_zero_of_lt_order (hj'.trans_le hA), coeff_single_of_ne hj'.ne, sub_zero]
    apply coeff_eq_zero_of_lt_order
    rw [order_mul (pow_ne_zero _ hd) he, order_pow, nsmul_eq_mul]
    have hmul := mul_le_mul_of_nonneg_left hpos
      (show 0 ≤ ((p ^ u : ℕ) : ℤ) from Int.natCast_nonneg _)
    linarith
  have hr := sub_pow_expChar_pow (p := p) A (C z) u
  change (d ^ p ^ u * η).coeff (-1) = 0 at cancel
  rw [show d ^ p ^ u = A ^ p ^ u - C (z ^ p ^ u) by simpa [d] using hr,
    sub_mul, coeff_sub, C_apply, coeff_single_mul] at cancel
  simpa only [res, sub_zero, z] using sub_eq_zero.mp cancel

/-- Absolute trace of the Laurent residue, the functional used for the pins. -/
noncomputable def tracedRes [Algebra (ZMod p) K] (η : LaurentSeries K) : ZMod p :=
  Algebra.trace (ZMod p) K (res η)

/-- Absolute trace is invariant under the inverse coefficient Frobenius. -/
theorem tracedRes_cartier [Algebra (ZMod p) K] (η : LaurentSeries K) :
    tracedRes p (cartier p u η) = tracedRes p η := by
  rw [tracedRes, res_cartier, tracedRes]
  let e := (iterateFrobeniusEquiv K p u).symm
  have he : ∀ x : ZMod p, e (algebraMap (ZMod p) K x) = algebraMap (ZMod p) K x :=
    DFunLike.congr_fun (RingHom.ext_zmod (e.toRingHom.comp (algebraMap _ _)) (algebraMap _ _))
  exact Algebra.trace_eq_of_algEquiv (AlgEquiv.ofRingEquiv he) (res η)

/-- In the prime field the complete regular sum acts on every traced residue test
by its special value. This is the scalar equality behind (10.1). -/
theorem tracedRes_mul_cartier_of_regular [Algebra (ZMod p) K] (A η : LaurentSeries K)
    (z : ZMod p) (hz : A.coeff 0 = algebraMap (ZMod p) K z) (hA : 0 ≤ A.order)
    (hη : -((p ^ u : ℕ) : ℤ) ≤ η.order) :
    tracedRes p (A * cartier p u η) = z * tracedRes p η := by
  rw [← cartier_pow_mul, tracedRes_cartier, tracedRes, res_pow_mul_of_regular p u A η hA hη, hz]
  have hpow : (algebraMap (ZMod p) K z) ^ p ^ u = algebraMap (ZMod p) K z :=
    DFunLike.congr_fun (RingHom.ext_zmod
      ((iterateFrobenius K p u).comp (algebraMap (ZMod p) K)) (algebraMap (ZMod p) K)) z
  rw [hpow, ← Algebra.smul_def, map_smul, smul_eq_mul, tracedRes]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueCoefficientField

/-! # The coefficient field of a completed branch

Section 10.1 works in equal positive characteristic with a finite residue
field. The inverse Frobenius lifts in the residue field define compatible
lifts through every power of the maximal ideal. Their limit is a ring
section of reduction, which lifts precisely the roots of `T ^ |κ| - T`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

variable {R : Type*} [CommRing R] (I : Ideal R) (p : ℕ) [Fact p.Prime]
  [CharP R p] [CharP (R ⧸ I) p] [IsAdicComplete I R]

private noncomputable def perfectionReduction : Perfection R p ≃+* Perfection (R ⧸ I) p :=
  RingEquiv.ofBijective (Perfection.map p (Ideal.Quotient.mk I))
    (Perfection.quotientMulEquiv p I).bijective

/-- Coherent Frobenius lifts in the complete ring give the coefficient-field section. -/
noncomputable def coefficientSection [PerfectRing (R ⧸ I) p] : (R ⧸ I) →+* R :=
  (Perfection.coeff R p 0).comp <| (perfectionReduction I p).symm.toRingHom.comp
    (Perfection.lift p _ _ (RingHom.id (R ⧸ I)))

/-- Reduction of a coefficient representative returns the prescribed residue. -/
theorem reduction_coefficientSection [PerfectRing (R ⧸ I) p] (a : R ⧸ I) :
    Ideal.Quotient.mk I (coefficientSection I p a) = a := by
  let x := Perfection.lift p (R ⧸ I) (R ⧸ I) (RingHom.id _) a
  exact congrArg (Perfection.coeff (R ⧸ I) p 0) ((perfectionReduction I p).apply_symm_apply x)

/-- In the finite residue field case these representatives are roots of the
same polynomial `T ^ |κ| - T` upstairs. -/
theorem coefficientSection_pow_card [I.IsMaximal] [Fintype (R ⧸ I)] (a : R ⧸ I) :
    coefficientSection I p a ^ Fintype.card (R ⧸ I) = coefficientSection I p a := by
  let := Ideal.Quotient.field I
  rw [← map_pow]
  exact congrArg (coefficientSection I p) (FiniteField.pow_card a)

end Residue

end BorderVNP
end Computability
end OAI

end
