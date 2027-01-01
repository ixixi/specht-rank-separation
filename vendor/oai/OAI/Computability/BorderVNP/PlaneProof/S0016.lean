module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Finset.Sum
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Tactic
public import Mathlib.Data.List.MinMax
public import Mathlib.Tactic.Ring
public import Mathlib.MeasureTheory.Group.FundamentalDomain
public import Mathlib.MeasureTheory.Group.Measure

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingRebundle

/-!
# Combining the external bit strings of a parallel network

At each terminal, a local table reads the combined external port and forwards each block to
its original site. Every feeder has length zero when the copies share the terminal placement.
The sum over its words introduces no multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators

variable {D t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
variable (N : Network D (Fin t × P) (fun ip => bits ip.2))

/-- Add one terminal site per port and one internal feeder from it to each old port.
The reference copy supplies the terminal's position in the unit ball. -/
def rebundle (base : Fin t) : Network D P (fun p => t * bits p) where
  Site := N.Site ⊕ P
  Edge := N.Edge ⊕ (Fin t × P)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (Sum.inl ∘ N.src) (Sum.inr ∘ Prod.snd)
  dst := Sum.elim (Sum.inl ∘ N.dst) (Sum.inl ∘ N.attach)
  width := Sum.elim N.width (fun ip => bits ip.2)
  attach := Sum.inr
  position := Sum.elim N.position (fun p => N.position (N.attach (base, p)))
  in_ball := by rintro (v | p); exact N.in_ball v; exact N.in_ball (N.attach (base, p))

/-- The input to each of the old ports is its contiguous slice of the terminal word. -/
def portSlices (x : Ports (fun p => t * bits p)) : Ports (fun ip : Fin t × P => bits ip.2) :=
  fun ip k => x ip.2 (finProdFinEquiv (ip.1, k))

/-- The original sites read their old external input from their new feeders. Each new terminal
checks that all its feeder words agree with the respective slices of its external word. -/
noncomputable def rebundleTables {K : Type*} [Zero K] [One K] (base : Fin t)
    (table : N.Tables K) : (N.rebundle base).Tables K := by
  classical
  intro v
  cases v with
  | inl v =>
    exact fun e _ => table v
      (fun f => e ⟨Sum.inl f.val, f.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p => e ⟨Sum.inr p.val, Or.inr (congrArg Sum.inl p.property)⟩)
  | inr p =>
    exact fun e x => if ∀ i : Fin t, e ⟨Sum.inr (i, p), Or.inl rfl⟩ =
        fun k => x ⟨p, rfl⟩ (finProdFinEquiv (i, k)) then 1 else 0

/-- The rebundled network is attached to the same terminals. -/
theorem rebundle_placedAt (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).PlacedAt place :=
  fun p => hp (base, p)

/-- Feeder cables have coincident endpoints and contribute zero total length. -/
theorem rebundle_cost (base : Fin t) {place : P → EuclideanSpace ℝ (Fin D)}
    (hp : N.PlacedAt (fun ip => place ip.2)) : (N.rebundle base).cost = N.cost := by
  classical
  rw [cost]
  change (∑ e : N.Edge ⊕ (Fin t × P), _) = N.cost
  rw [Fintype.sum_sum_type]
  have h (ip) : N.position (N.attach ip) = place ip.2 := hp ip
  simp [rebundle, h, cost]

private def assignmentEquiv (base : Fin t) :
    (N.rebundle base).Assignment ≃ N.Assignment × Ports (fun ip : Fin t × P => bits ip.2) :=
  Equiv.sumPiEquivProdPi (fun e => Fin ((N.rebundle base).width e) → Bool)

private theorem rebundle_product {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) (a : N.Assignment) (z : Ports (fun ip : Fin t × P => bits ip.2)) :
    (∏ v, (N.rebundle base).read (N.rebundleTables base table)
      ((assignmentEquiv N base).symm (a, z)) x v) =
      if z = portSlices x then ∏ v, N.read table a z v else 0 := by
  classical
  change (∏ v : N.Site ⊕ P, _) = _
  erw [Fintype.prod_sum_type]
  have hin (v : N.Site) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inl v) = N.read table a z v := rfl
  have hout (p : P) :
      (N.rebundle base).read (N.rebundleTables base table)
        ((N.assignmentEquiv base).symm (a, z)) x (.inr p) =
          if ∀ i : Fin t, z (i, p) = portSlices x (i, p) then (1 : K) else 0 := by
    unfold read rebundleTables
    dsimp only
    split <;> split <;> first | rfl | contradiction
  simp_rw [hin, hout]
  rw [Fintype.prod_boole]
  have h : (∀ p, ∀ i : Fin t, z (i, p) = portSlices x (i, p)) ↔ z = portSlices x :=
    ⟨fun hall => funext (fun ip => hall ip.2 ip.1), fun he _ _ => congrFun he _⟩
  by_cases he : z = portSlices x
  · simp [he]
  · simp [he, h.not.mpr he]

/-- Summing all feeder assignments forces the unique assignment of terminal slices,
so the contraction computes exactly the original tensor on those slices. -/
theorem rebundle_value {K : Type*} [CommSemiring K] (base : Fin t) (table : N.Tables K)
    (x : Ports (fun p => t * bits p)) :
    (N.rebundle base).value (N.rebundleTables base table) x = N.value table (portSlices x) := by
  classical
  unfold value
  rw [← (assignmentEquiv N base).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [rebundle_product]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingLayout

/-!
# A shortening layout for each balanced summand

The side containing the selected junction is a subset of the disjoint union of the
terminal and bridge indices. The wire length below counts both antipodes separately,
the crossing bridges incident to the moved junction, and the rank cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

/-- Terminal on the first side of a crossing with the prescribed orientation. Its
partner on the opposite side is the negative vector. -/
noncomputable def crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    EuclideanSpace ℝ (Fin D) :=
  if negative i then -EuclideanSpace.single i 1 else EuclideanSpace.single i 1

private theorem norm_crossingTerminal (negative : Fin D → Bool) (i : Fin D) :
    ‖crossingTerminal negative i‖ = 1 := by
  exact (orthonormal_signed_terminals (Function.Embedding.refl (Fin D)) negative).1 i

/-- Wire cost for a junction displaced to `z`. All other junctions are at the origin. -/
noncomputable def layoutCost (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (z : EuclideanSpace ℝ (Fin D)) (m rankWidth : ℝ) : ℝ :=
  m * ((∑ i, dist (-crossingTerminal negative i) 0) +
    (∑ i ∈ I.toLeftᶜ, dist (crossingTerminal negative i) 0) +
    ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z) +
    m * (∑ _ ∈ I.toRight, dist z 0) + rankWidth * dist z 0

private theorem layout_favorable_side (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (hD : 0 < D) {m rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : 1/10 * Real.sqrt D ≤ Real.sqrt I.toLeft.card - I.toRight.card)
    (hrank : rankWidth ≤ 3/100 * m * Real.sqrt D) :
    ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative I z m rankWidth ≤ 2 * D * m - m/500 := by
  let e := I.toLeft.orderIsoOfFin rfl
  let axis := e.toEquiv.toEmbedding.trans (Function.Embedding.subtype _)
  let u (i : Fin I.toLeft.card) := crossingTerminal negative (axis i)
  have hu : Orthonormal ℝ u := orthonormal_signed_terminals axis (negative ∘ axis)
  have hsD : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hs : 0 < I.toLeft.card := by
    by_contra! hn
    rw [show I.toLeft.card = 0 by omega, Nat.cast_zero, Real.sqrt_zero] at hgap
    have : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hD)
    linarith [Nat.cast_nonneg (α := ℝ) I.toRight.card]
  let t : ℝ := 1 / (25 * Real.sqrt D)
  let z := t • junctionDirection u
  refine ⟨z, ?_, ?_⟩
  · have hd : 1 ≤ Real.sqrt D := by
      exact (Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ D by exact_mod_cast hD))
    rw [show z = t • junctionDirection u from rfl, norm_smul, norm_junctionDirection u hu hs,
      Real.norm_eq_abs, abs_of_nonneg (by dsimp [t]; positivity), mul_one]
    exact (div_le_one (by positivity : 0 < 25 * Real.sqrt D)).mpr (by linarith)
  have hsave := displacedCost_le u hu hs hsD (b := I.toRight.card) hm (show Real.sqrt D / 10 ≤ _ by linarith) hrank
  have hsum : ∑ i ∈ I.toLeft, dist (crossingTerminal negative i) z = ∑ i, dist (u i) z := by
    rw [← Finset.sum_coe_sort]
    exact (e.toEquiv.sum_comp fun i ↦ dist (crossingTerminal negative i) z).symm
  have hc : ((I.toLeftᶜ.card : ℕ) : ℝ) = (D : ℝ) - I.toLeft.card := by
    simp [Finset.card_compl, Nat.cast_sub hsD]
  calc
    _ = displacedCost D u m I.toRight.card rankWidth t := by
      unfold layoutCost displacedCost
      rw [hsum]
      simp only [dist_zero_right, norm_neg, norm_crossingTerminal, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, hc]
      change _ = (2 * D - I.toLeft.card) * m + m * (∑ i, dist (u i) z) + _ * ‖z‖
      ring
    _ ≤ _ := hsave

/-- For every balanced group cut in a crossing summand, one of the two groups can be
moved so that the complete layout saves `m/500` in wire length. Its rank cable
uses the integer number of bits needed to encode `R` possible states. -/
theorem balanced_layout_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ S : Finset (Fin D ⊕ Fin p), (S = I ∨ S = Iᶜ) ∧
      ∃ z : EuclideanSpace ℝ (Fin D), ‖z‖ ≤ 1 ∧ layoutCost negative S z m (Nat.clog 2 R) ≤
        2 * D * m - m/500 := by
  have hs : I.toLeft.card ≤ D := by simpa using I.toLeft.card_le_univ
  have hb : I.toRight.card ≤ p := by simpa using I.toRight.card_le_univ
  have hnum := balanced_cut_side hD hp hs hb
    (I.card_toLeft_add_card_toRight ▸ hlo) (I.card_toLeft_add_card_toRight ▸ hhi)
  have hwidth := rankBits_le hlarge hrank
  rcases hnum with h | h
  · exact ⟨I, Or.inl rfl, layout_favorable_side negative I (by omega) (Nat.cast_nonneg m) h hwidth⟩
  · have hl : Iᶜ.toLeft = I.toLeftᶜ := by ext i; simp
    have hr : Iᶜ.toRight = I.toRightᶜ := by ext i; simp
    rw [← show Iᶜ.toLeft.card = D - I.toLeft.card by simp [hl, Finset.card_compl],
      ← show Iᶜ.toRight.card = p - I.toRight.card by simp [hr, Finset.card_compl]] at h
    exact ⟨Iᶜ, Or.inr rfl, layout_favorable_side negative Iᶜ (by omega) (Nat.cast_nonneg m) h hwidth⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallies

/-!
# Private monomial tallies for the border diagonal

Every surviving assignment in Section 11 reads the bit at each unary power
slot and selects an entry at each fixed gadget occurrence. The subtotals
and the resulting residue-matrix argument can be reconstructed without
evaluating any parameter on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

variable {Param Team : Type*} [Fintype Team] [Fintype Param] {b : ℕ}

/-- Exponent contributed by the binary power slots of a single substituted
batch. A power slot with its input set to zero contributes zero. -/
noncomputable def batchExponent (bits : Param → Fin b → Bool) : Param →₀ ℕ :=
  ∑ p, Finsupp.single p (∑ j : Fin b, if bits p j then 2 ^ j.val else 0)

private theorem sum_powers_two (b : ℕ) : (∑ j : Fin b, 2 ^ j.val) + 1 = 2 ^ b := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    omega

/-- Even unconstrained unary choices in one batch contribute at most the
number of parameters times the largest binary value. -/
theorem batchExponent_degree_le (bits : Param → Fin b → Bool) :
    (batchExponent bits).degree ≤ Fintype.card Param * (2 ^ b - 1) := by
  classical
  rw [batchExponent, map_sum]
  simp only [Finsupp.degree_single]
  calc
    _ ≤ ∑ _p : Param, ∑ j : Fin b, 2 ^ j.val := by
      gcongr with p hp j hj
      split <;> simp
    _ = Fintype.card Param * (2 ^ b - 1) := by
      have hs := sum_powers_two b
      have e : (∑ j : Fin b, 2 ^ j.val) = 2 ^ b - 1 := by omega
      simp [e]

/-- The total degree bound `R h (2^b − 1)` for a fully assigned term,
including any Boolean assignment admitted after shortening. -/
theorem exponent_degree_le (bits : Team → Param → Fin b → Bool) :
    (∑ t, batchExponent (bits t)).degree ≤
      Fintype.card Team * Fintype.card Param * (2 ^ b - 1) := by
  rw [map_sum]
  calc
    _ ≤ ∑ _t : Team, Fintype.card Param * (2 ^ b - 1) :=
      Finset.sum_le_sum fun t _ => batchExponent_degree_le (bits t)
    _ = _ := by simp [mul_assoc]

/-- The product of the unary weights is the monomial specified by the team
tallies. This identity takes place in the formal parameter ring. -/
theorem unary_weights_eq_monomial {E : Type*} [CommSemiring E]
    (bits : Team → Param → Fin b → Bool) :
    (∏ t, ∏ p, ∏ j : Fin b,
      if bits t p j then (X p : MvPolynomial Param E) ^ (2 ^ j.val) else 1) =
      monomial (∑ t, batchExponent (bits t)) 1 := by
  rw [monomial_sum_one]
  refine Finset.prod_congr rfl fun t _ => ?_
  rw [batchExponent, monomial_sum_one]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [← X_pow_eq_monomial, ← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  split <;> simp_all

variable {Gadget E : Type*} [Fintype Gadget] [CommSemiring E]

/-- Reconstruct the product of gadget values from the per-team count arrays.
The expression uses the convention `a^0 = 1` also at a zero entry. -/
theorem gadget_weights_eq_tally (values : Gadget → E) (δ : Team → Gadget → ℕ) :
    (∏ t, ∏ g, values g ^ δ t g) = ∏ g, values g ^ (∑ t, δ t g) := by
  rw [Finset.prod_comm]
  simp_rw [Finset.prod_pow_eq_pow_sum]

/-- Every consistent assignment supplies exactly one broadcast of its
subtotals, including the binary use bit of every weighted unary slot. -/
theorem unique_tally_broadcast {Path Broadcast : Type*} [Fintype Path] [Fintype Broadcast]
    [DecidableEq Broadcast] (compute : Path → Broadcast) (weight : Path → Broadcast → E) :
    (∑ e, ∑ d, if compute e = d then weight e d else 0) =
      ∑ e, weight e (compute e) := by
  simp

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivision

/-!
# Subdividing ordinary wires and pinning padding in Proposition 7.2

Each hop of a chosen route has its own internal cable index. An equality table at each
intermediate position compares the words on the two adjacent hops. The new zero-padded
cables have unary zero pins at both endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Ordered interior positions on every chosen route, including routes with no interior site. -/
structure WireRoutes (N : Network D P bits) where
  /-- Number of inserted equality sites on each internal edge. -/
  interior : N.Edge → ℕ
  /-- Location of each equality site in the specified unit ball. -/
  place : (e : N.Edge) → Fin (interior e) → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}

variable (N : Network D P bits) (routes : WireRoutes N)

/-- Distinct hops of the same original wire have distinct shared indices. -/
def subdivide : Network D P bits where
  Site := N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e))
  Edge := (e : N.Edge) × Fin (routes.interior e + 1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src j := Fin.cases (.inl (N.src j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  dst j := Fin.lastCases (.inl (N.dst j.1)) (fun i ↦ .inr ⟨j.1, i⟩) j.2
  width j := N.width j.1
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun j ↦ (routes.place j.1 j.2).val)
  in_ball := by rintro (v | j); exact N.in_ball v; exact (routes.place j.1 j.2).property

/-- Extend an ordinary wire assignment by copying its word to every hop. -/
def hopLift (a : N.Assignment) : (N.subdivide routes).Assignment := fun j ↦ a j.1

/-- The first hop recovers the original wire's word. -/
def firstHop (z : (N.subdivide routes).Assignment) : N.Assignment := fun e ↦ z ⟨e, 0⟩

/-- Adjacent hop words agree at every inserted equality site. -/
def HopsAgree (z : (N.subdivide routes).Assignment) : Prop :=
  ∀ j : (e : N.Edge) × Fin (routes.interior e), z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩

/-- The local comparisons determine every hop from the first one. -/
theorem hopsAgree_iff (z : (N.subdivide routes).Assignment) :
    N.HopsAgree routes z ↔ z = N.hopLift routes (N.firstHop routes z) := by
  constructor
  · intro hz
    funext j
    rcases j with ⟨e, i⟩
    change z ⟨e, i⟩ = z ⟨e, 0⟩
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih => exact (hz ⟨e, i⟩).symm.trans ih
  · intro hz j
    have h₁ := congrFun hz ⟨j.1, j.2.castSucc⟩
    have h₂ := congrFun hz ⟨j.1, j.2.succ⟩
    exact h₁.trans h₂.symm

/-- There is exactly one hop assignment above every original wire assignment. -/
theorem unique_hop_extension (a : N.Assignment) :
    ∃! z, N.HopsAgree routes z ∧ N.firstHop routes z = a := by
  refine ⟨N.hopLift routes a, ⟨fun _ ↦ rfl, rfl⟩, ?_⟩
  intro z hz
  exact ((N.hopsAgree_iff routes z).mp hz.1).trans (congrArg (N.hopLift routes) hz.2)

/-- Old sites read from their incident endpoint hop. Each inserted site is a binary equality
factor on consecutive hop words. A loop can read its source hop. -/
noncomputable def subdivideTables {K : Type*} [Zero K] [One K] (table : N.Tables K) :
    (N.subdivide routes).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    apply table v
    · intro e
      if h : N.src e.val = v then
        exact a ⟨⟨e.val, 0⟩, Or.inl (congrArg Sum.inl h)⟩
      else
        have hd := e.property.resolve_left h
        exact a ⟨⟨e.val, Fin.last _⟩, Or.inr (by simp [subdivide, hd])⟩
    · exact fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩
  | inr j =>
    exact if a ⟨⟨j.1, j.2.castSucc⟩, Or.inr (by simp [subdivide])⟩ =
      a ⟨⟨j.1, j.2.succ⟩, Or.inl (by simp [subdivide])⟩ then 1 else 0

variable {K : Type*} [CommSemiring K]

private theorem lifted_read (table : N.Tables K) (a : N.Assignment) (x : Ports bits) (v : N.Site) :
    (N.subdivide routes).read (N.subdivideTables routes table) (N.hopLift routes a) x (.inl v) =
      N.read table a x v := by
  change table v _ _ = table v _ _
  congr 1
  funext e
  by_cases he : N.src e.val = v <;> simp [he, hopLift]

private theorem hop_product (table : N.Tables K) (z : (N.subdivide routes).Assignment) (x : Ports bits) :
    (∏ v, (N.subdivide routes).read (N.subdivideTables routes table) z x v) =
      if N.HopsAgree routes z then ∏ v, N.read table (N.firstHop routes z) x v else 0 := by
  change (∏ v : N.Site ⊕ ((e : N.Edge) × Fin (routes.interior e)), _) = _
  erw [Fintype.prod_sum_type]
  change _ * (∏ j : (e : N.Edge) × Fin (routes.interior e),
    if z ⟨j.1, j.2.castSucc⟩ = z ⟨j.1, j.2.succ⟩ then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  by_cases hz : N.HopsAgree routes z
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_left hz, mul_one]
    apply Finset.prod_congr rfl
    intro v _
    conv_lhs => rw [(N.hopsAgree_iff routes z).mp hz]
    exact lifted_read N routes table _ x v
  · unfold HopsAgree at hz ⊢
    simp only [ite_eq_right hz, mul_zero]

/-- The routed network computes exactly the original tensor on every external port assignment,
over any commutative semiring, including a polynomial ring in the private entries. -/
theorem value_subdivide (table : N.Tables K) (x : Ports bits) :
    (N.subdivide routes).value (N.subdivideTables routes table) x = N.value table x := by
  classical
  unfold value
  simp_rw [hop_product]
  rw [← Finset.sum_filter]
  have himg : Finset.univ.filter (N.HopsAgree routes) = Finset.univ.image (N.hopLift routes) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      exact ⟨N.firstHop routes z, ((N.hopsAgree_iff routes z).mp hz).symm⟩
    · rintro ⟨a, rfl⟩
      exact fun _ ↦ rfl
  have inj : Function.Injective (N.hopLift routes) :=
    fun _ _ he ↦ congrArg (N.firstHop routes) he
  rw [himg, Finset.sum_image inj.injOn]
  rfl

/-- Add the unused portions of directed cables. Every added word has two unary endpoint
factors at the requested locations, which may coincide with any other site positions. -/
def padCables {Q : Type} [Fintype Q] (extra : Q → ℕ)
    (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1}) : Network D P bits where
  Site := N.Site ⊕ (Q × Bool)
  Edge := N.Edge ⊕ Q
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (.inl ∘ N.src) (fun q ↦ .inr (q, false))
  dst := Sum.elim (.inl ∘ N.dst) (fun q ↦ .inr (q, true))
  width := Sum.elim N.width extra
  attach p := .inl (N.attach p)
  position := Sum.elim N.position (fun p ↦ (place p.1 p.2).val)
  in_ball := by rintro (v | p); exact N.in_ball v; exact (place p.1 p.2).property

variable {Q : Type} [Fintype Q] (extra : Q → ℕ)
  (place : Q → Bool → {z : EuclideanSpace ℝ (Fin D) // ‖z‖ ≤ 1})

/-- The original tables use their original words. A pad at either endpoint contributes one
precisely when the whole extra word is zero. -/
noncomputable def padTables (table : N.Tables K) : (N.padCables extra place).Tables K := by
  classical
  intro v a x
  cases v with
  | inl v =>
    exact table v (fun e ↦ a ⟨.inl e.val, e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩)
      (fun p ↦ x ⟨p.val, congrArg Sum.inl p.property⟩)
  | inr p =>
    have incident : (N.padCables extra place).src (.inr p.1) = .inr p ∨
        (N.padCables extra place).dst (.inr p.1) = .inr p := by
      rcases p with ⟨p, b⟩; cases b; exact Or.inl rfl; exact Or.inr rfl
    exact if a ⟨.inr p.1, incident⟩ = fun _ ↦ false then 1 else 0

private def padAssignments : (N.padCables extra place).Assignment ≃ N.Assignment × Ports extra :=
  Equiv.sumPiEquivProdPi _

private theorem pad_product (table : N.Tables K) (a : N.Assignment) (pad : Ports extra)
    (x : Ports bits) : (∏ v, (N.padCables extra place).read (N.padTables extra place table)
      ((padAssignments N extra place).symm (a, pad)) x v) =
    if pad = (fun _ _ ↦ false) then ∏ v, N.read table a x v else 0 := by
  change (∏ v : N.Site ⊕ (Q × Bool), _) = _
  erw [Fintype.prod_sum_type]
  change (∏ v, N.read table a x v) * (∏ p : Q × Bool,
    if pad p.1 = fun _ ↦ false then (1 : K) else 0) = _
  rw [Fintype.prod_boole]
  have hc : (∀ p : Q × Bool, pad p.1 = fun _ ↦ false) ↔ pad = fun _ _ ↦ false :=
    ⟨fun h ↦ funext fun q ↦ h (q, false), fun h p ↦ congrFun h p.1⟩
  by_cases h : pad = fun _ _ ↦ false
  · simp only [ite_eq_left (hc.mpr h), ite_eq_left h, mul_one]
  · simp only [ite_eq_right (h ∘ hc.mp), ite_eq_right h, mul_zero]

/-- Both zero pins force exactly one possible word on each padding cable. Summing those
words preserves the network value even in positive characteristic. -/
theorem value_padCables (table : N.Tables K) (x : Ports bits) :
    (N.padCables extra place).value (N.padTables extra place table) x = N.value table x := by
  classical
  unfold value
  rw [← (padAssignments N extra place).symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [pad_product]
  simp

/-- The complete layout with separate hop words, adjacent equality tests and zero padding
computes the original contraction on the same external input. -/
theorem value_routed_padded (table : N.Tables K) (x : Ports bits) :
    ((N.subdivide routes).padCables extra place).value
      ((N.subdivide routes).padTables extra place (N.subdivideTables routes table)) x =
      N.value table x :=
  (value_padCables ..).trans (N.value_subdivide routes table x)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochProduct

/-!
# Local crossings in products of hyperbolic planes

The metric is the square root of the sum of squared hyperbolic component
distances. The product chart does not increase any wire cost. At scale
`s` the distance from the image of a terminal to its specified unit-speed
geodesic is at most `η * s` for all directions simultaneously. These facts
let a single sufficiently small radius work for all the direction bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The product of upper half-planes in the paper's Riemannian product metric. -/
abbrev HyperbolicHost (I : Type*) := PiLp 2 fun _ : I => UpperHalfPlane

/-- Spatial tangent coordinates in the product host. -/
noncomputable def productChart (v : PiLp 2 fun _ : I => ℂ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentChart (v i)

/-- Squared product distance is the sum of the squared hyperbolic factor distances. -/
theorem host_dist_sq (v w : HyperbolicHost I) :
    dist v w ^ 2 = ∑ i, dist (v i) (w i) ^ 2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two]
  rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- The product chart contracts the lengths of all wires, including internal
control and selector cables of the fixed gadget. -/
theorem productChart_dist_le (v w : PiLp 2 fun _ : I => ℂ) :
    dist (productChart v) (productChart w) ≤ dist v w := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg, host_dist_sq, PiLp.dist_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ dist_nonneg (dist_tangentChart_le (v i) (w i)) 2

/-- The angular direction of a complex vector, with a fixed unit representative at zero. -/
noncomputable def unitDirection (z : ℂ) : ℂ :=
  if z = 0 then 1 else ‖z‖⁻¹ • z

/-- Every angular representative is a unit vector. -/
theorem unitDirection_norm (z : ℂ) : ‖unitDirection z‖ = 1 := by
  by_cases hz : z = 0
  · simp [unitDirection, hz]
  · simp [unitDirection, hz]

/-- Restoring the component speed recovers the original tangent vector. -/
theorem norm_smul_unitDirection (z : ℂ) : ‖z‖ • unitDirection z = z := by
  by_cases hz : z = 0
  · simp [hz]
  · simp [unitDirection, hz]

/-- Follow a straight geodesic in each factor at its component speed. -/
noncomputable def productLine (v : PiLp 2 fun _ : I => ℂ) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => tangentLine (unitDirection (v i)) (t * ‖v i‖)

/-- Product geodesic distance is exactly elapsed parameter times tangent speed. -/
theorem dist_productLine (v : PiLp 2 fun _ : I => ℂ) (r s : ℝ) :
    dist (productLine v r) (productLine v s) = |r - s| * ‖v‖ := by
  apply (sq_eq_sq₀ dist_nonneg (mul_nonneg (abs_nonneg _) (norm_nonneg _))).mp
  rw [host_dist_sq, mul_pow, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [show dist (productLine v r i) (productLine v s i) =
      |r * ‖v i‖ - s * ‖v i‖| from dist_tangentLine _ (unitDirection_norm _) _ _,
    ← sub_mul, abs_mul, abs_of_nonneg (norm_nonneg _), mul_pow]

/-- Uniform terminal hooks for arbitrary unit tangent directions in the full
product, including directions with vanishing components. -/
theorem uniform_product_hooks {η : ℝ} (hη : 0 < η) :
    ∃ h > 0, ∀ s ∈ Set.Icc (0 : ℝ) h, ∀ v : PiLp 2 (fun _ : I => ℂ), ‖v‖ ≤ 1 →
      dist (productChart (s • v)) (productLine v s) ≤ η * s := by
  obtain ⟨h, hh, hhook⟩ := uniform_tangent_hooks hη
  refine ⟨h, hh, ?_⟩
  intro s hs v hv
  have hηs := mul_nonneg hη.le hs.1
  rw [← sq_le_sq₀ dist_nonneg hηs, host_dist_sq]
  calc
    _ ≤ ∑ i, ((η*s) * ‖v i‖)^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply pow_le_pow_left₀ dist_nonneg
      have hi := (PiLp.norm_apply_le v i).trans hv
      have hrad : s * ‖v i‖ ∈ Set.Icc (0 : ℝ) h :=
        ⟨mul_nonneg hs.1 (norm_nonneg _), (mul_le_of_le_one_right hs.1 hi).trans hs.2⟩
      have hpt : (s * ‖v i‖) • unitDirection (v i) = s • v i := by
        rw [mul_smul, norm_smul_unitDirection]
      change dist (tangentChart (s • v i)) (tangentLine (unitDirection (v i)) (s * ‖v i‖)) ≤ _
      simpa only [hpt, ← mul_assoc] using
        hhook _ hrad _ (unitDirection_norm (v i))
    _ = (η*s)^2 * ‖v‖^2 := by simp_rw [mul_pow, ← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2]
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left
                  (pow_le_pow_left₀ (norm_nonneg _) hv 2) (sq_nonneg (η*s))

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzLayers

/-!
# Leading residues in the quaternion congruence tower

The first congruence coefficient is additive under multiplication. Seventh powers
preserve it while raising depth, and the leading coefficient of a group commutator is
the additive bracket of the two coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- The principal congruence expansion with specified leading coefficient and depth. -/
def atDepth (d : ℕ) (x : Order) : Order := 1 + (7 : ℤ)^d • x

/-- An integral quaternion representing a residue modulo seven. -/
def SevenEq (x y : Order) : Prop := ∃ t : Order, x = y + (7 : ℤ) • t

/-- A depth-`d` element of norm one with first coefficient equal to `v` modulo seven. -/
def Realized (d : ℕ) (v : Order) : Prop :=
  ∃ x : Order, norm (atDepth d x) = 1 ∧ SevenEq x v

/-- Products at fixed depth add their leading coefficients. -/
theorem depth_mul (d : ℕ) (x y : Order) :
    atDepth d x * atDepth d y = atDepth d (x + y + (7 : ℤ)^d • (x * y)) := by
  simp only [atDepth, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm]
  abel

/-- Scalar conjugation of the principal congruence expansion. -/
theorem star_atDepth (d : ℕ) (x : Order) : star (atDepth d x) = atDepth d (star x) := by
  change star (1 + (7 : ℤ)^d • x) = 1 + (7 : ℤ)^d • star x
  rw [star_add, star_one]
  congr 1
  exact map_zsmul (starAddEquiv : Order ≃+ Order) _ _

/-- Conjugation is an inverse on integral norm-one quaternions. -/
theorem mul_star_eq_one (x : Order) (h : norm x = 1) : x * star x = 1 := by
  rw [QuaternionAlgebra.mul_star_eq_coe]
  change (QuaternionAlgebra.coe _ : Order) = QuaternionAlgebra.coe (1 : ℤ)
  congr 1
  rcases x with ⟨a,b,c,d⟩
  simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm] at *
  linarith

/-- Sevenfold powering raises depth by one with the same leading coefficient. -/
theorem depth_seventh (d : ℕ) (x : Order) :
    ∃ y : Order, (atDepth (d+1) x)^7 = atDepth (d+2) y ∧ SevenEq y x := by
  let s : ℤ := 7^d
  let t : Order :=
    (3*s) • x^2 + (35*s^2) • x^3 + (245*s^3) • x^4 +
    (1029*s^4) • x^5 + (2401*s^5) • x^6 + (2401*s^6) • x^7
  refine ⟨x + (7 : ℤ) • t, ?_, t, rfl⟩
  have expand (z : Order) : (1+z)^7 = 1 + (7 : ℤ) • z + (21 : ℤ) • z^2 +
      (35 : ℤ) • z^3 + (35 : ℤ) • z^4 + (21 : ℤ) • z^5 + (7 : ℤ) • z^6 + z^7 := by
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    noncomm_ring
  simp only [atDepth, expand, smul_pow, smul_smul, t, smul_add, pow_succ' (7:ℤ)]
  simp only [s]
  simp only [add_assoc]
  repeat' apply congrArg₂ (HAdd.hAdd : Order → Order → Order)
  all_goals first | rfl | (apply congrArg (fun z : ℤ => z • _); ring)

/-- The bracket is the leading coefficient of the quaternion group commutator. -/
theorem depth_commutator (d e : ℕ) (x y : Order)
    (hx : norm (atDepth (d+1) x) = 1) (hy : norm (atDepth (e+1) y) = 1) :
    ∃ z : Order,
      atDepth (d+1) x * atDepth (e+1) y * star (atDepth (d+1) x) * star (atDepth (e+1) y) =
        atDepth (d+e+2) z ∧ SevenEq z (x*y - y*x) := by
  let a := atDepth (d+1) x
  let b := atDepth (e+1) y
  let v := x*y - y*x
  have ha : a * star a = 1 := mul_star_eq_one _ hx
  have hb : b * star b = 1 := mul_star_eq_one _ hy
  have diff : a*b - b*a = (7:ℤ)^(d+e+2) • v := by
    have pow_eq : (7:ℤ)^(d+e+2) = (7:ℤ)^(d+1) * 7^(e+1) := by
      rw [← pow_add]; congr 1; omega
    simp only [a,b,v,atDepth, pow_eq, add_mul, mul_add, one_mul, mul_one, smul_mul_assoc,
      mul_smul_comm, smul_add, smul_smul, smul_sub]
    rw [mul_comm ((7:ℤ)^(e+1)) ((7:ℤ)^(d+1))]
    abel
  refine ⟨v * (star a * star b), ?_, ?_⟩
  · change a*b*star a*star b = 1 + (7:ℤ)^(d+e+2) • (v * (star a * star b))
    rw [← smul_mul_assoc, ← diff, sub_mul]
    have cancel : (b*a) * (star a * star b) = 1 := by
      calc
        _ = b * (a * star a) * star b := by noncomm_ring
        _ = 1 := by rw [ha, mul_one, hb]
    rw [cancel, mul_assoc (a*b), add_sub_cancel]
  · let u := (7 : ℤ)^d • star x
    let w := (7 : ℤ)^e • star y
    have astar : star a = 1 + (7 : ℤ) • u := by
      change star (atDepth (d+1) x) = _
      rw [star_atDepth]
      simp only [atDepth,u,smul_smul,pow_succ']
    have bstar : star b = 1 + (7 : ℤ) • w := by
      change star (atDepth (e+1) y) = _
      rw [star_atDepth]
      simp only [atDepth,w,smul_smul,pow_succ']
    refine ⟨v * (w + u + (7 : ℤ) • (u*w)), ?_⟩
    rw [astar,bstar]
    simp only [v, add_mul, mul_add, one_mul, mul_one, smul_add, smul_mul_assoc, mul_smul_comm,
      sub_mul, smul_sub]
    abel

/-- Equality of leading residues is transitive. -/
theorem SevenEq.trans {x y z : Order} (hxy : SevenEq x y) (hyz : SevenEq y z) : SevenEq x z := by
  obtain ⟨u, rfl⟩ := hxy
  obtain ⟨v, rfl⟩ := hyz
  exact ⟨v + u, by rw [smul_add, add_assoc]⟩

/-- Multiplication of two residues respects their representatives. -/
theorem SevenEq.mul {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x*y) (x'*y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u*y' + x'*w + (7 : ℤ) • (u*w), by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
    abel⟩

/-- Subtraction of residues respects representatives. -/
theorem SevenEq.sub {x x' y y' : Order} (hx : SevenEq x x') (hy : SevenEq y y') :
    SevenEq (x-y) (x'-y') := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨w, rfl⟩ := hy
  exact ⟨u-w, by rw [smul_sub]; abel⟩

/-- Powers preserve norm one. -/
theorem norm_pow (x : Order) (k : ℕ) : norm (x^k) = norm x ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ k hk => rw [pow_succ, norm_mul, hk, pow_succ]

/-- Quaternion conjugation preserves norm. -/
theorem norm_star (x : Order) : norm (star x) = norm x := by
  rcases x with ⟨a,b,c,d⟩
  simp [norm]

/-- Realizability depends only on the specified residue. -/
theorem Realized.congr {d : ℕ} {x y : Order} (hx : Realized d x) (hxy : SevenEq x y) :
    Realized d y := by
  obtain ⟨u, hu, h⟩ := hx
  exact ⟨u,hu,h.trans hxy⟩

/-- The norm-one layer is closed under addition of first coefficients. -/
theorem Realized.add {d : ℕ} {x y : Order} (hx : Realized (d+1) x) (hy : Realized (d+1) y) :
    Realized (d+1) (x+y) := by
  obtain ⟨a,ha,⟨u,hu⟩⟩ := hx
  obtain ⟨b,hb,⟨w,hw⟩⟩ := hy
  refine ⟨a + b + (7 : ℤ)^(d+1) • (a*b), ?_, ?_⟩
  · rw [← depth_mul (d+1) a b, norm_mul, ha, hb, one_mul]
  · refine ⟨u + w + (7 : ℤ)^d • (a*b), ?_⟩
    rw [hu,hw,pow_succ',smul_add,smul_add,smul_smul]
    abel

/-- Integer multiplicities generated by repetition in a positive-depth layer. -/
theorem Realized.nsmul {d : ℕ} {x : Order} (hx : Realized (d+1) x) (n : ℕ) :
    Realized (d+1) (n • x) := by
  induction n with
  | zero =>
    rw [zero_smul]
    exact ⟨0, by simp only [atDepth, smul_zero, add_zero]; rfl, 0, by simp⟩
  | succ n h => simpa only [succ_nsmul] using h.add hx

/-- Every realizable residue lifts unchanged one level further. -/
theorem Realized.raise {d : ℕ} {v : Order} (h : Realized (d+1) v) : Realized (d+2) v := by
  obtain ⟨x,hx,hv⟩ := h
  obtain ⟨y, he, hr⟩ := depth_seventh d x
  exact ⟨y,by rw [← he,norm_pow,hx,one_pow],hr.trans hv⟩

/-- Taking a commutator realizes the bracket in the sum of the two depths. -/
theorem Realized.bracket {d e : ℕ} {v w : Order}
    (hv : Realized (d+1) v) (hw : Realized (e+1) w) :
    Realized (d+e+2) (v*w - w*v) := by
  obtain ⟨x,hx,hv⟩ := hv
  obtain ⟨y,hy,hw⟩ := hw
  obtain ⟨z,he,hr⟩ := depth_commutator d e x y hx hy
  exact ⟨z,by rw [← he]; simp only [norm_mul,norm_star,hx,hy,one_mul],
    hr.trans ((hv.mul hw).sub (hw.mul hv))⟩

private theorem basisI_one : Realized 1 basisI := by
  have h : Realized 1 ((3 : ℕ) • basisI) :=
    ⟨⟨14,10,0,0⟩,rfl,⟨2,1,0,0⟩,rfl⟩
  exact (h.nsmul 5).congr ⟨⟨0,2,0,0⟩,rfl⟩

private theorem basisJ_one : Realized 1 basisJ := by
  have h : Realized 1 ((5 : ℕ) • basisJ) :=
    ⟨⟨2688,0,1552,0⟩,rfl,⟨384,0,221,0⟩,rfl⟩
  exact (h.nsmul 3).congr ⟨⟨0,0,2,0⟩,rfl⟩

/-- Starting at depth two, each of the three imaginary basis coefficients occurs. -/
theorem basis_realized (d : ℕ) :
    Realized (d+2) basisI ∧ Realized (d+2) basisJ ∧ Realized (d+2) basisK := by
  induction d with
  | zero =>
    have h := (basisI_one.bracket basisJ_one).nsmul 4
    exact ⟨basisI_one.raise,basisJ_one.raise,h.congr ⟨⟨0,0,0,1⟩,rfl⟩⟩
  | succ d h => exact ⟨h.1.raise,h.2.1.raise,h.2.2.raise⟩

/-- Every triple of mod-seven imaginary coordinates occurs at every depth at least two. -/
theorem imaginary_realized (d : ℕ) (a b c : Fin 7) :
    Realized (d+2) (a.val • basisI + b.val • basisJ + c.val • basisK) := by
  obtain ⟨hi,hj,hk⟩ := basis_realized d
  exact ((hi.nsmul a.val).add (hj.nsmul b.val)).add (hk.nsmul c.val)

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCorrespondenceWords

/-!
# Finite rational motions from the Cesàro averages

Expand the Hecke correspondence of §5.2 into words of each length
strictly smaller than the averaging length. Distinct samples can give the
same group element. Each sample has a specified rational weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset

variable {G I : Type*} [Group G]

/-- A word acts first by its first listed motion and last by its last listed motion. -/
def motion (step : I → G) : (n : ℕ) → (Fin n → I) → G
  | 0, _ => 1
  | n+1, w => motion step n (Fin.tail w) * step (w 0)

/-- All words remain in the subgroup containing their steps. -/
theorem motion_mem (U : Subgroup G) (step : I → G) (h : ∀ i, step i ∈ U)
    (n : ℕ) (w : Fin n → I) : motion step n w ∈ U := by
  induction n with
  | zero => exact U.one_mem
  | succ n ih => exact U.mul_mem (ih _) (h _)

variable (Γ : Subgroup G) (z : G)

/-- A representative motion for each of the Hecke branches. -/
noncomputable def step (i : Cosets (intersection Γ z)) : G := z * (i.out : G)

/-- Evaluating a branch by the motion selected for its index. -/
theorem branch_step (x : G) (i : Cosets (intersection Γ z)) :
    branch Γ z x i = coset Γ (step Γ z i * x) := by
  rw [← Quotient.out_eq i] at ⊢
  change coset Γ (z * i.out * x) = _
  rw [Quotient.out_eq]
  rfl

variable [Fintype (Cosets (intersection Γ z))]

/-- The j-fold Hecke iterate on a frame is the uniform average over all words of length j. -/
theorem iterate_words (f : Cosets Γ → ℝ) (j : ℕ) (x : G) :
    (average Γ z)^[j] f (coset Γ x) =
      ((Fintype.card (Cosets (intersection Γ z)) : ℝ)⁻¹)^j *
        ∑ w : Fin j → Cosets (intersection Γ z), f (coset Γ (motion (step Γ z) j w * x)) := by
  induction j generalizing x with
  | zero => simp [motion]
  | succ j ih =>
    let I := Cosets (intersection Γ z)
    rw [Function.iterate_succ_apply', average_coset]
    simp_rw [branch_step, ih, ← mul_sum]
    rw [← mul_assoc, pow_succ']
    congr 1
    let e := Fin.consEquiv (n := j) (fun _ => I)
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
    apply sum_congr rfl
    rintro ⟨a, w⟩ _
    simp [motion, e, Fin.consEquiv, mul_assoc]

/-- The finite sample space for a Cesàro average of positive length. -/
abbrev Samples (I : Type*) (n : ℕ) := (j : Fin (n+1)) × (Fin j.val → I)

/-- Exact rational weight of one sample: choose the length uniformly and then each letter uniformly. -/
def weight (I : Type*) [Fintype I] (n : ℕ) (s : Samples I n) : ℚ :=
  ((n : ℚ) + 1)⁻¹ * ((Fintype.card I : ℚ)⁻¹)^s.1.val

/-- These rational weights are positive. -/
theorem weight_pos [Fintype I] [Nonempty I] (n : ℕ) (s : Samples I n) :
    0 < weight I n s := by unfold weight; positivity

/-- The rational sample weights sum to one. -/
theorem sum_weight [Fintype I] [Nonempty I] (n : ℕ) :
    ∑ s : Samples I n, weight I n s = 1 := by
  rw [Fintype.sum_sigma]
  have hc : (Fintype.card I : ℚ) ≠ 0 := by positivity
  simp [weight, mul_comm, inv_pow, hc, ne_of_gt (by positivity : 0 < (n : ℚ) + 1)]

/-- The rational distribution acts on all frames by the same table of group elements. -/
theorem cesaro_words (f : Cosets Γ → ℝ) (n : ℕ) (x : G) :
    ((n : ℝ)+1)⁻¹ * ∑ j : Fin (n+1), (average Γ z)^[j.val] f (coset Γ x) =
      ∑ s : Samples (Cosets (intersection Γ z)) n,
        (weight _ n s : ℝ) * f (coset Γ (motion (step Γ z) s.1.val s.2 * x)) := by
  simp_rw [iterate_words, Fintype.sum_sigma, weight, Rat.cast_mul, Rat.cast_inv, Rat.cast_add,
    Rat.cast_pow, Rat.cast_natCast, Rat.cast_one, mul_sum, mul_assoc]
  push_cast
  rfl

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckSelection

/-!
# Choosing deck digits by the exact squared-deviation score

For one finite candidate motion on p. 21, the centered norm is independent
of the subsequent deck translation. Only correlations between the previously
selected arrays and the translated candidate contribute to the varying term.
This module computes the exact conditional expected increment from residue
histograms and proves that a deterministic minimum on each list of children
preserves the parent's bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverDeck

open Finset

variable {G H J B : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
  [DecidableEq H] [Fintype B]

/-- The increment of the squared deviation when the next pack is moved by
translation `h`. Its mean at a relative bin `b` is uniform in the tile. -/
def increment (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) : ℚ :=
  ∑ b, ∑ x,
    ((candidate b (h * x) - mean b)^2 +
      2 * prior b x * (candidate b (h * x) - mean b))

/-- The part of the increment invariant under the deck translation. -/
def offset (prior candidate : B → G → ℚ) (mean : B → ℚ) : ℚ :=
  ∑ b, ∑ x, ((candidate b x - mean b)^2 - 2 * prior b x * mean b)

omit [Fintype H] in
private theorem increment_expand (prior candidate : B → G → ℚ) (mean : B → ℚ) (h : G) :
    increment prior candidate mean h = offset prior candidate mean +
      2 * ∑ b, ∑ x, candidate b (h * x) * prior b x := by
  simp only [increment, offset, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  have hinv :
      (∑ x, (candidate b (h * x) - mean b)^2) = ∑ x, (candidate b x - mean b)^2 :=
    Equiv.sum_comp (Equiv.mulLeft h) (fun x => (candidate b x - mean b)^2)
  calc
    _ = (∑ x, (candidate b (h * x) - mean b)^2) -
        (∑ x, 2 * prior b x * mean b) +
        ∑ x, 2 * (candidate b (h * x) * prior b x) := by
      rw [← sum_sub_distrib, ← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [hinv, ← sum_sub_distrib, ← sum_add_distrib]

/-- The rational score evaluated for a residue, using two histograms for each
relative bin and a common kernel denominator. -/
def conditionalScore (π : G →* H) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : H) : ℚ :=
  offset prior candidate mean + 2 *
    ∑ b, (∑ v, histogram π (candidate b) (c * v) * histogram π (prior b) v) /
      (fiber π 1).card

/-- The computed score is the actual conditional expected increase of the
squared deviation used to choose motions in §6. -/
theorem conditionalScore_eq (π : G →* H) (hπ : Function.Surjective π)
    (prior candidate : B → G → ℚ) (mean : B → ℚ) (c : H) :
    conditionalScore π prior candidate mean c =
      residueMean π (increment prior candidate mean) c := by
  unfold conditionalScore
  simp_rw [← residueMean_correlation π hπ]
  simp_rw [residueMean, histogram, increment_expand]
  rw [sum_add_distrib, sum_const, ← mul_sum, sum_comm]
  have hk : (fiber π c).card ≠ 0 := by
    obtain ⟨x, hx⟩ := hπ c
    exact card_ne_zero.mpr ⟨x, by simp [fiber, hx]⟩
  have hn : ((fiber π c).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  rw [nsmul_eq_mul, add_div, mul_div_cancel_left₀ _ hn, mul_div_assoc]
  simp only [div_eq_mul_inv, sum_mul]

/-- Choose the first minimum from an ordered list of children. -/
def chooseResidue (score : H → ℚ) (children : List H) : Option H :=
  children.argmin score

/-- The deterministic choice computed from the histograms is a child and its
expected squared-deviation increment is no greater than at the previous level. -/
theorem chooseResidue_le_parent [DecidableEq J] (π : G →* H) (hπ : Function.Surjective π)
    (ρ : H → J) (hρ : Function.Surjective ρ) (prior candidate : B → G → ℚ) (mean : B → ℚ)
    (c : J) (children : List H) (hchildren : ∀ v, v ∈ children ↔ ρ v = c) :
    ∃ v, chooseResidue (conditionalScore π prior candidate mean) children = some v ∧
      ρ v = c ∧ residueMean π (increment prior candidate mean) v ≤
        residueMean (ρ ∘ π) (increment prior candidate mean) c := by
  obtain ⟨w, hw, _, hwle⟩ :=
    exists_minimizing_child (⇑π) hπ ρ hρ (increment prior candidate mean) c
  have hw' : w ∈ children := (hchildren w).2 (mem_filter.mp hw).2
  cases hh : children.argmin (conditionalScore π prior candidate mean) with
  | none =>
    exact False.elim (List.not_mem_nil (List.argmin_eq_none.mp hh ▸ hw'))
  | some v =>
    refine ⟨v, hh, (hchildren v).mp (List.argmin_mem hh), ?_⟩
    have hle := List.le_of_mem_argmin hw' hh
    rw [conditionalScore_eq π hπ, conditionalScore_eq π hπ] at hle
    exact hle.trans hwle

end CoverDeck

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCorrespondenceDomain

/-!
# Fundamental domains for the two finite covering maps

Given a tile with boundary representatives already assigned as in §5.1, taking
one translated copy for each right coset gives a fundamental domain for the
smaller group. Conjugation gives the second domain in the Hecke correspondence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Set MeasureTheory
open scoped Pointwise ENNReal

variable {G : Type*} [Group G] (Γ : Subgroup G)

/-- Boundary ties are resolved so that every orbit meets the chosen domain exactly once. -/
def ExactTile (D : Set G) : Prop := ∀ x : G, ∃! a : Γ, (a : G) * x ∈ D

/-- The domain for a subgroup is assembled from translates indexed by its right cosets. -/
noncomputable def expandedTile (S : Subgroup Γ) (D : Set G) : Set G :=
  ⋃ i : Cosets S, (i.out : G) • D

private theorem mem_expanded (S : Subgroup Γ) (D : Set G) (x : G) :
    x ∈ expandedTile Γ S D ↔ ∃ i : Cosets S, (i.out : G)⁻¹ * x ∈ D := by
  simp [expandedTile, Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul]

/-- The translates making up the expanded domain are disjoint as sets. -/
theorem disjoint_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) :
    Pairwise (fun i j : Cosets S => Disjoint ((i.out : G) • D) ((j.out : G) • D)) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  intro x hi hj
  rw [Set.mem_smul_set_iff_inv_smul_mem] at hi hj
  have e : i.out⁻¹ = j.out⁻¹ := (hd x).unique hi hj
  exact hij (Quotient.out_injective (inv_inj.mp e))

/-- The expanded domain has a unique representative for the action of the smaller group. -/
theorem exact_expandedTile (S : Subgroup Γ) {D : Set G} (hd : ExactTile Γ D) (x : G) :
    ∃! h : S, ((h : Γ) : G) * x ∈ expandedTile Γ S D := by
  obtain ⟨a, ha, hu⟩ := hd x
  let i := coset S a⁻¹
  have hi : i.out * a ∈ S := by
    have e : coset S a⁻¹ = coset S i.out := (Quotient.out_eq i).symm
    simpa using QuotientGroup.rightRel_apply.mp (Quotient.exact e)
  let h : S := ⟨i.out * a, hi⟩
  refine ⟨h, (mem_expanded Γ S D _).mpr ⟨i, ?_⟩, ?_⟩
  · change (i.out : G)⁻¹ * (((i.out : G) * a) * x) ∈ D
    simpa [mul_assoc] using ha
  · intro k hk
    obtain ⟨j, hj⟩ := (mem_expanded Γ S D _).mp hk
    have he : j.out⁻¹ * (k : Γ) = a := hu _ (by simpa [mul_assoc] using hj)
    have hkj : (k : Γ) = j.out * a := by rw [← he]; simp
    have hji : j = i := by
      rw [← Quotient.out_eq j]
      apply Eq.symm
      apply Quotient.sound
      apply QuotientGroup.rightRel_apply.mpr
      simp [← hkj]
    apply Subtype.ext
    simpa [h, hji] using hkj

variable [MeasurableSpace G] [MeasurableMul₂ G]

/-- The expanded domain is Borel whenever the chosen tile is Borel. -/
theorem measurableSet_expandedTile (S : Subgroup Γ) [Countable (Cosets S)]
    {D : Set G} (hD : MeasurableSet D) : MeasurableSet (expandedTile Γ S D) :=
  MeasurableSet.iUnion fun _ => hD.const_smul _

/-- The expanded domain is a measure-theoretic fundamental domain. -/
theorem fundamental_expandedTile (S : Subgroup Γ) [Countable (Cosets S)] {D : Set G}
    (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain S (expandedTile Γ S D) μ :=
  IsFundamentalDomain.mk' (measurableSet_expandedTile Γ S hD).nullMeasurableSet
    (exact_expandedTile Γ S hd)

/-- Conjugation identifies the two intersection subgroups. -/
def conjugateIndex (z : G) : intersection Γ z ≃* intersection Γ z⁻¹ where
  toFun h := ⟨⟨z * ((h : Γ) : G) * z⁻¹, h.property⟩, by
    change z⁻¹ * (z * ((h : Γ) : G) * z⁻¹) * z⁻¹⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  invFun h := ⟨⟨z⁻¹ * ((h : Γ) : G) * z, by
    have hp := h.property
    change z⁻¹ * ((h : Γ) : G) * z⁻¹⁻¹ ∈ Γ at hp
    rwa [inv_inv] at hp⟩, by
    change z * (z⁻¹ * ((h : Γ) : G) * z) * z⁻¹ ∈ Γ
    simp [mul_assoc]⟩
  left_inv h := by ext; change z⁻¹ * (z * _ * z⁻¹) * z = _; simp [mul_assoc]
  right_inv h := by ext; change z * (z⁻¹ * _ * z) * z⁻¹ = _; simp [mul_assoc]
  map_mul' a b := by ext; change z * (_ * _) * z⁻¹ = (z * _ * z⁻¹) * (z * _ * z⁻¹); simp [mul_assoc]

/-- Translating the domain by `z` turns a domain for `H` into one for `z H z⁻¹`. -/
theorem fundamental_translatedTile (z : G) [Countable (Cosets (intersection Γ z))]
    {D : Set G} (hD : MeasurableSet D) (hd : ExactTile Γ D) (μ : Measure G) :
    IsFundamentalDomain (intersection Γ z⁻¹) (z • expandedTile Γ (intersection Γ z) D) μ := by
  apply IsFundamentalDomain.mk' ((measurableSet_expandedTile Γ _ hD).const_smul z).nullMeasurableSet
  intro x
  obtain ⟨a, ha, hu⟩ := exact_expandedTile Γ (intersection Γ z) hd (z⁻¹ * x)
  let e := conjugateIndex Γ z
  have he (b : intersection Γ z) :
      e b • x ∈ z • expandedTile Γ (intersection Γ z) D ↔
        ((b : Γ) : G) * (z⁻¹ * x) ∈ expandedTile Γ (intersection Γ z) D := by
    rw [Set.mem_smul_set_iff_inv_smul_mem]
    change z⁻¹ * ((z * _ * z⁻¹) * x) ∈ _ ↔ _
    simp [mul_assoc]
  refine ⟨e a, (he a).mpr ha, ?_⟩
  intro b hb
  obtain ⟨b, rfl⟩ := e.surjective b
  exact congrArg e (hu b ((he b).mp hb))

end Hecke

end BorderVNP
end Computability
end OAI

end
