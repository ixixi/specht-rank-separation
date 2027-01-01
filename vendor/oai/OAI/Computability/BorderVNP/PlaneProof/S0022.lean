module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import OAI.Computability.VPVNP.VerifierMachineNetwork
public import OAI.Computability.VPVNP.BitSlotIndex
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.VPVNP.BalancedCircuit
public import OAI.Computability.VPVNP.Classes
public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Algebra.FreeMonoid.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.GroupTheory.Perm.Sign
public import OAI.Computability.BorderVNP.PlaneProof.S0010

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingSignedLookup

/-!
# Boolean circuits for integer multiplicities on fermion paths

A local choice of a derivative and a mode specifies a binomial coefficient with a sign.
Its magnitude can be large even when the set of coefficient addresses is polynomial.
We compare a guessed binary integer against the selected magnitude, using a formula of
linear size in its bit width for each address. Summing the two signed outputs over the
guesses recovers the integer exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Lookup

open VPVNP.VerifierNetwork (Frame)
open VPVNP.Compression (bitWordFinEquiv)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Most-significant-bit-first numbering of a Boolean guess. -/
def number (b : ℕ) : (Fin b → Bool) ≃ Fin (2^b) :=
  ((Equiv.refl (Fin b)).arrowCongr finTwoEquiv.symm).trans (bitWordFinEquiv b)

private theorem number_succ (b : ℕ) (x : Fin (b+1) → Bool) :
    (number (b+1) x).val = (number b (Fin.tail x)).val + 2^b * (x 0).toNat := by
  have h (y : Bool) : (finTwoEquiv.symm y).val = y.toNat := by cases y <;> rfl
  exact (VPVNP.Compression.bitWordFinEquiv_val b (fun i => finTwoEquiv.symm (x i))).trans
    (congrArg (fun d => (number b (Fin.tail x)).val + 2^b*d) (h (x 0)))

/-- Compare the given guess wires with a fixed natural-number threshold. -/
def less {σ : Type*} : (b : ℕ) → (Fin b → σ) → ℕ → Expr σ
  | 0, _, n => .const (decide (0 < n))
  | b+1, g, n =>
    if n ≤ 2^b then .and (.not (.input (g 0))) (less b (Fin.tail g) n)
    else .or (.not (.input (g 0))) (less b (Fin.tail g) (n - 2^b))

/-- Semantic correctness of the binary comparison, including the top cutoff `2^b`. -/
theorem less_eval {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) (x : σ → Bool) :
    (less b g n).eval x = decide ((number b (x ∘ g)).val < n) := by
  induction b generalizing n with
  | zero => rfl
  | succ b ih =>
    rw [less, number_succ]
    have ht : (number b (x ∘ Fin.tail g)).val < 2^b := (number b _).isLt
    change _ = decide ((number b (x ∘ Fin.tail g)).val + 2^b * (x (g 0)).toNat < n)
    split_ifs with hn <;> cases hx : x (g 0) <;>
      simp only [Expr.eval, hx, ih, Bool.not_true, Bool.not_false, Bool.true_and, Bool.false_and,
        Bool.true_or, Bool.false_or, Bool.toNat_false, Bool.toNat_true, Nat.mul_zero, Nat.mul_one,
        Nat.add_zero] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega

/-- The comparator uses at most three expression nodes per guessed bit. -/
theorem less_size {σ : Type*} (b : ℕ) (g : Fin b → σ) (n : ℕ) : (less b g n).size ≤ 3*b + 1 := by
  induction b generalizing n with
  | zero => simp [less, Expr.size]
  | succ b ih =>
    rw [less]
    have hn := ih (Fin.tail g) n
    have hs := ih (Fin.tail g) (n-2^b)
    split_ifs <;> simp only [Expr.size] <;> omega

variable {I σ : Type*} [Fintype I]

private def hasSign (v : ℤ) (neg : Bool) : Prop := if neg then v < 0 else 0 < v

private instance (v : ℤ) (neg : Bool) : Decidable (hasSign v neg) := by unfold hasSign; infer_instance

/-- Positive or negative accepting output of an integer table with one selected address. -/
noncomputable def entry (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) : Expr σ :=
  Expr.disjoin (Finset.univ.toList.map fun i =>
    if hasSign (z i) neg then .and (sel i) (less b g (z i).natAbs) else .const false)

/-- The chosen integer contributes its requested sign exactly below its magnitude. -/
theorem entry_eval [DecidableEq I] (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ)
    (x : σ → Bool) (i : I) (hx : ∀ j, (sel j).eval x = decide (i = j)) (neg : Bool) :
    (entry z sel b g neg).eval x = decide ((if neg then z i < 0 else 0 < z i) ∧
      (number b (x ∘ g)).val < (z i).natAbs) := by
  change _ = decide (hasSign (z i) neg ∧ (number b (x ∘ g)).val < (z i).natAbs)
  apply Bool.eq_iff_iff.mpr
  simp only [entry, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList, Finset.mem_univ,
    true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j, rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, hx, less_eval, Bool.and_eq_true] at hj
      obtain ⟨hj, hm⟩ := hj
      obtain rfl := of_decide_eq_true hj
      exact ⟨h, of_decide_eq_true hm⟩
    · contradiction
  · rintro ⟨hz, hn⟩
    refine ⟨_, ⟨i, rfl⟩, ?_⟩
    rw [ite_eq_left hz, Expr.eval, hx, less_eval]
    simp [hn]

/-- The table circuit has polynomial size in its address count, selector size and bit width. -/
theorem entry_size (z : I → ℤ) (sel : I → Expr σ) (b : ℕ) (g : Fin b → σ) (neg : Bool) (a : ℕ)
    (hs : ∀ i, (sel i).size ≤ a) :
    (entry z sel b g neg).size ≤ Fintype.card I * (a + 3*b + 3) + 1 := by
  unfold entry
  apply (Expr.size_disjoin_le _ (a+3*b+2) ?_).trans
  · simp [Nat.add_assoc]
  · intro e he
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp he
    split_ifs <;> simp only [Expr.size] <;> have := hs i <;> have := less_size b g (z i).natAbs <;> omega

/-- The standalone lookup gate block with Boolean outputs for each sign. -/
noncomputable def frame (z : I → ℤ) (b : ℕ) : Frame (I ⊕ Fin b) Bool :=
  (Frame.initial id).step (entry z (fun i => .input (.inl i)) b Sum.inr)

/-- Number of gates of the signed lookup block. -/
theorem frame_size (z : I → ℤ) (b : ℕ) : (frame z b).size ≤ 2 * (Fintype.card I * (1+3*b+3) + 1) := by
  simpa only [frame, Frame.initial_size, Nat.zero_add, Fintype.card_bool] using
    Frame.step_size_le (Frame.initial id) (entry z (fun i => Expr.input (Sum.inl i)) b Sum.inr) _
      (fun neg => entry_size z _ b _ neg 1 (fun _ => le_rfl))

private theorem sign_difference (v : ℤ) (r : ℕ) :
    ((decide (0 < v ∧ r < v.natAbs)).toNat : ℤ) - (decide (v < 0 ∧ r < v.natAbs)).toNat =
      signedGuess v r := by
  by_cases hr : r < v.natAbs
  · rcases lt_trichotomy v 0 with hv | rfl | hv
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_neg_one_of_neg]
    · simp [signedGuess]
    · simp [hr, hv, hv.not_gt, signedGuess, Int.sign_eq_one_of_pos]
  · simp [hr, signedGuess]

/-- Recover the exact integer entry by summing signed acceptances over all bit assignments. -/
theorem frame_sum [DecidableEq I] (z : I → ℤ) (b : ℕ) (i : I) (hb : (z i).natAbs ≤ 2^b) :
    ∑ x : Fin b → Bool,
      ((((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) false).toNat : ℤ) -
        ((frame z b).eval (Sum.elim (fun j => decide (i = j)) x) true).toNat) = z i := by
  have he (x : Fin b → Bool) (neg : Bool) := entry_eval z (fun j => Expr.input (Sum.inl j)) b
    Sum.inr (Sum.elim (fun j => decide (i = j)) x) i (fun _ => rfl) neg
  change _ = z i
  calc
    _ = ∑ x : Fin b → Bool, signedGuess (z i) (number b x).val := by
      apply Finset.sum_congr rfl
      intro x _
      simp only [frame, Frame.step_eval]
      have hi : (Frame.initial (id : I ⊕ Fin b → I ⊕ Fin b)).eval (Sum.elim (fun j => decide (i = j)) x) =
          Sum.elim (fun j => decide (i = j)) x := funext (fun j => Frame.initial_eval _ _ j)
      rw [hi, he x false, he x true]
      exact sign_difference (z i) (number b x).val
    _ = ∑ k : Fin (2^b), signedGuess (z i) k.val := (number b).sum_comp (fun k => signedGuess (z i) k.val)
    _ = z i := by rw [Fin.sum_univ_eq_sum_range, sum_signedGuess hb]

end Crossing.Signed.Lookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingDualPaths

/-!
# Signed paths for the dual fermion field

Appendix A replaces the factor indexed by `m` with the signed Pascal combination of all
orders at most `m`. This is the exterior action of the Pascal involution defining the
integral dual state. Evaluating its normally ordered creation factors on the vacuum gives
a finite path expansion with at most `L` choices and quadratic bit length per path weight.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- The ordered list of signed Pascal creation factors for the selected state. -/
def dualWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m => (fun k => pascalCoefficient m k, fun _ => 0)

private theorem finite_pascal {L m : ℕ} (hm : m < L) :
    finiteVector ℤ L (fun k => pascalCoefficient m k) = Fock.pascal ℤ (Finsupp.single m 1) := by
  ext j
  by_cases hj : j < L
  · exact (finiteVector_apply ℤ L _ ⟨j, hj⟩).trans (Fock.pascal_single_apply ℤ m j).symm
  · rw [Fock.pascal_single_eq_zero_of_lt ℤ (by omega)]
    simp only [finiteVector, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.single_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [ite_eq_right (show (i : ℕ) ≠ j by have := i.isLt; omega), smul_zero]

private theorem dual_vacuum {L : ℕ} (A : Index L) :
    Fock.pascalExteriorInverse ℤ (Fock.basis ℤ A.val) =
      Fock.normalList ℤ (plainList ℤ L (dualWord A)) (Fock.basis ℤ ∅) := by
  rw [Fock.pascalExteriorInverse_eq, Fock.basis_eq_sorted_prod ℤ A.val, map_list_prod,
    Fock.basis_empty, Fock.normalList_one]
  simp only [dualWord, plainList, List.map_map, Function.comp_def]
  apply congrArg List.prod
  apply List.map_congr_left
  intro m hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  rw [finite_pascal hmL]
  exact ExteriorAlgebra.map_apply_ι _ _

/-- The chosen derivative orders, including their exterior permutation signs, compute
exactly the coordinate used by the dual family in the integral crossing. -/
theorem dualState_paths {L : ℕ} (A J : Index L) :
    dualState ℤ L A.val J = ∑ p : ModePath L (dualWord A).length, modeWeight (dualWord A) p J.val ∅ := by
  unfold dualState
  rw [dual_vacuum A, sum_modeWeight]

/-- Each dual path contains at most `L` mode choices. -/
theorem dualWord_length_le {L : ℕ} (A : Index L) : (dualWord A).length ≤ L := by
  simpa [dualWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- Each signed multiplicity is representable with `L² + 1` bits. -/
theorem dualWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (dualWord A).length) (J : Index L) :
    (modeWeight (dualWord A) p J.val ∅).natAbs ≤ 2 ^ (L * L) := by
  apply (modeWeight_bound _ L ?_ p J.val ∅).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (dualWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) ((Finset.mem_sort _).mp hm))
  simp only [pascalCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_natCast, Int.natAbs_zero, Nat.zero_le, and_true]
  exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) hmL.le)

end Crossing.Signed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSplit

/-!
# Balanced cut factorizations at the border

For each balanced subset of the parties, §4.3 uses two local tables coupled by one
rank index. Equation (4.3) puts the target in the Zariski closure of the *sums* of
these contractions. Selecting the set-multilinear coefficients is a polynomial map
on the degree component, so the balanced expansion of actual circuits passes to this
closure even when the tables themselves have no limits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial VPVNP

variable {I J K : Type*} [Fintype I] [DecidableEq I] [Fintype J] [Field K]

/-- The attainable coefficient arrays obtained by summing one contraction on each balanced
party cut. The rank wire is padded to the same `r` labels on every cut. -/
def balancedCutSums (I J K : Type*) [Fintype I] [DecidableEq I] [Field K]
    (r : ℕ) : Set ((I → J) → K) :=
  {A | ∃ F : (S : Finset I) → CutFactors S (Fin r) J K,
    ∀ a : I → J, A a = ∑ S : Finset I with
      Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
        (F S).matrix (fun i ↦ a i.val) (fun i ↦ a i.val)}

/-- Padded rank wires retain the specified rank bound on every flattening. -/
theorem mem_balancedCutSums_rank {r : ℕ} {A : (I → J) → K}
    (h : A ∈ balancedCutSums I J K r) :
    ∃ M : (S : Finset I) → Matrix (S → J) (↥(Sᶜ : Finset I) → J) K,
      (∀ a : I → J, A a = ∑ S : Finset I with
        Fintype.card I ≤ 3 * S.card ∧ 3 * S.card ≤ 2 * Fintype.card I,
          M S (fun i ↦ a i.val) (fun i ↦ a i.val)) ∧ ∀ S, (M S).rank ≤ r := by
  obtain ⟨F, hF⟩ := h
  exact ⟨fun S => (F S).matrix, hF, fun S => by simpa using (F S).rank_le⟩

private noncomputable def pad {B : Type*} [Fintype B] (r : ℕ)
    {S : Finset I} (F : CutFactors S B J K) : CutFactors S (Fin r) J K :=
  ⟨.of fun x z => if hz : z.val < Fintype.card B then
      F.left x ((Fintype.equivFin B).symm ⟨z, hz⟩) else 0,
   .of fun z y => if hz : z.val < Fintype.card B then
      F.right ((Fintype.equivFin B).symm ⟨z, hz⟩) y else 0⟩

omit [Fintype J] in
private theorem pad_matrix {B : Type*} [Fintype B] {r : ℕ} (h : Fintype.card B ≤ r)
    {S : Finset I} (F : CutFactors S B J K) : (pad r F).matrix = F.matrix := by
  classical
  ext x y
  let e : B ↪ Fin r := (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb h)
  let f (i : Fin r) := (pad r F).left x i * (pad r F).right i y
  change ∑ i, f i = ∑ b, F.left x b * F.right b y
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      have hout : ¬ i.val < Fintype.card B := by
        intro hin
        apply hi
        apply Finset.mem_map.mpr
        refine ⟨(Fintype.equivFin B).symm ⟨i, hin⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        simp [e]
      simp [f, pad, hout]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro b _
      simp [f, e, pad, (Fintype.equivFin B b).isLt]

/-- Exact circuits contribute arrays of the factored form in (4.3). The number of graded
states gives the explicit common bound on all rank wires. -/
theorem circuit_mem_balancedCutSums {s r : ℕ} (c : Circuit K (I × J) s)
    (hI : 3 ≤ Fintype.card I)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => c.polynomial.coeff (partyExponent Finset.univ a)) ∈
      balancedCutSums I J K r := by
  classical
  obtain ⟨F, hF, hzero⟩ := c.exists_balanced_cutFactors hI
  have h := (Circuit.card_balancedStates_le I J s).trans hr
  refine ⟨fun S => pad r (F S), fun a => ?_⟩
  simp_rw [pad_matrix h]
  rw [hF]
  symm
  apply Finset.sum_subset (Finset.filter_subset ..)
  intro S hS hnot
  rw [hzero S (fun hbal => hnot (Finset.mem_filter.mpr ⟨hS, hbal⟩))]
  rfl

/-- Selecting the set-multilinear coefficients in a degree-component approximation gives
the closure of balanced, rank-bounded contractions, over the very same ambient field. -/
theorem geometricApprox_balancedCutSums {s r : ℕ} {p : MvPolynomial (I × J) K}
    (hI : 3 ≤ Fintype.card I)
    (h : geometricApprox (Fintype.card I) s p)
    (hr : Fintype.card I * (Fintype.card I * Fintype.card J + s + 1) ≤ r) :
    (fun a : I → J => p.coeff (partyExponent Finset.univ a)) ∈
      imageClosure (balancedCutSums I J K r) := by
  classical
  let idx (a : I → J) : DegreeMonomial (I × J) (Fintype.card I) :=
    ⟨partyExponent Finset.univ a, by simp⟩
  have hmap := imageClosure_polynomial h (fun a => X (idx a))
  simp only [eval_X] at hmap
  apply imageClosure_mono _ hmap
  rintro A ⟨v, ⟨m, hm, c, rfl⟩, rfl⟩
  apply circuit_mem_balancedCutSums c hI
  exact le_trans (Nat.mul_le_mul_left _ (by omega)) hr

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingClosure

/-!
# Simultaneous border approximations in a crossing

In §4.4 each first side has its own set of attainable splits. Fixing all other
tables specializes a polynomial equation to a polynomial in one side. Successively
using the closures for these independent inputs therefore gives a point in the
closure of the joint attainable sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {I K : Type*} {κ : I → Type*} [Field K]

/-- A product of independently attainable table sets, with all entries regarded as one
affine coordinate vector. -/
def jointTables (S : ∀ i, Set (κ i → K)) : Set ((i : I) × κ i → K) :=
  {a | ∀ i, (fun j => a ⟨i, j⟩) ∈ S i}

/-- Specializing all but one table preserves polynomiality in the remaining entries. -/
private theorem polynomial_slice [DecidableEq I] (q : MvPolynomial ((i : I) × κ i) K)
    (y : ∀ i, κ i → K) (i : I) :
    ∃ r : MvPolynomial (κ i) K, ∀ z : κ i → K,
      eval z r = eval (Sigma.uncurry (Function.update y i z)) q := by
  let block : ∀ j, κ j → MvPolynomial (κ i) K :=
    Function.update (fun j k => C (y j k)) i X
  refine ⟨eval₂ C (Sigma.uncurry block) q, fun z => ?_⟩
  rw [← eval_assoc]
  apply congrArg (fun v => eval v q)
  funext ⟨j, k⟩
  by_cases hj : j = i
  · subst j
    simp [block, Sigma.uncurry]
  · simp [block, Sigma.uncurry, hj]

variable [Fintype I]

/-- For a finite collection of independent inputs, closing each set of tables separately
gives exactly the Zariski closure of the jointly attainable table vectors. -/
theorem imageClosure_jointTables (S : ∀ i, Set (κ i → K)) :
    imageClosure (jointTables S) = jointTables (fun i => imageClosure (S i)) := by
  classical
  ext a
  constructor
  · intro ha i
    have h := imageClosure_polynomial ha (fun k : κ i => X (R := K) ⟨i, k⟩)
    simp only [eval_X] at h
    apply imageClosure_mono _ h
    rintro _ ⟨y, hy, rfl⟩
    exact hy i
  · intro ha q hq
    have aux (s : Finset I) (y : ∀ i, κ i → K) (hc : ∀ i ∈ s, y i ∈ imageClosure (S i))
        (he : ∀ i ∉ s, y i ∈ S i) : eval (Sigma.uncurry y) q = 0 := by
      induction s using Finset.induction_on generalizing y with
      | empty => exact hq _ (fun i => he i (Finset.notMem_empty i))
      | @insert i s hi ih =>
        obtain ⟨r, hr⟩ := polynomial_slice q y i
        have hzero := hc i (Finset.mem_insert_self ..) r (fun z hz => by
          rw [hr]
          apply ih
          · intro j hj
            have hji : j ≠ i := fun e => hi (e ▸ hj)
            simpa only [Function.update_of_ne hji] using hc j (Finset.mem_insert_of_mem hj)
          · intro j hj
            by_cases hji : j = i
            · subst j
              simpa only [Function.update_self] using hz
            · simpa only [Function.update_of_ne hji] using he j (by simp [hji, hj]))
        simpa only [hr, Function.update_eq_self] using hzero
    exact aux Finset.univ (fun i j => a ⟨i, j⟩) (fun i _ => ha i) (by simp)

/-- A polynomial contraction of independently approximated sides lies in the closure of
the contractions obtained by choosing actual parameters on every side. -/
theorem imageClosure_joint_contraction {O : Type*} {P : I → Type*}
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (Q : O → MvPolynomial ((i : I) × κ i) K) :
    (fun o => eval (Sigma.uncurry a) (Q o)) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => eval (Sigma.uncurry fun i => side i (p i)) (Q o)) := by
  have h : Sigma.uncurry a ∈ imageClosure (jointTables (fun i => Set.range (side i))) := by
    rw [imageClosure_jointTables]
    exact ha
  apply imageClosure_mono _ (imageClosure_polynomial h Q)
  rintro _ ⟨y, hy, rfl⟩
  choose p hp using hy
  refine ⟨p, ?_⟩
  have he : (Sigma.uncurry fun i => side i (p i)) = y := by
    funext ⟨i, j⟩
    exact congrFun (hp i) j
  exact congrArg (fun z o => eval z (Q o)) he

/-- Contract each approximated first-side table against a fixed opposite-side table and sum
over orientations. This is the linear contraction used in the last paragraph of §4.4. -/
theorem imageClosure_sum_contractions {O : Type*} {P : I → Type*} [∀ i, Fintype (κ i)]
    (side : ∀ i, P i → κ i → K) (a : ∀ i, κ i → K)
    (ha : ∀ i, a i ∈ imageClosure (Set.range (side i)))
    (weights : ∀ i, O → κ i → K) :
    (fun o => ∑ i, ∑ j, weights i o j * a i j) ∈ imageClosure
      (Set.range fun p : ∀ i, P i => fun o => ∑ i, ∑ j, weights i o j * side i (p i) j) := by
  let Q (o : O) : MvPolynomial ((i : I) × κ i) K :=
    ∑ i, ∑ j, C (weights i o j) * X ⟨i, j⟩
  have eqv (v : ∀ i, κ i → K) (o : O) :
      eval (Sigma.uncurry v) (Q o) = ∑ i, ∑ j, weights i o j * v i j := by
    simp only [Q, map_sum, map_mul, eval_C, eval_X, Sigma.uncurry]
  simpa only [eqv] using imageClosure_joint_contraction side a ha Q

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSplitRate

/-!
# Size of a balanced cut after homogeneous projection

The first homogeneous extraction in §4.3 uses at most `2 (n+1)² s` gates. Selecting
the set-multilinear coefficients gives cut width at most `ℓ(ℓq+2(n+1)²s+1)`. The
polynomial overhead is absorbed in the difference between the exponents in (4.2) and
(4.3). Reserving one input position for each of the `ℓq` one-hot bits ensures that
both `ℓ` and `q` are at most `n` when they are positive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Explicit number of labels sufficient for one rank wire after taking degree `n`
and projecting to a form with `ℓ` parties and `q` alternatives per party. -/
def splitWidth (n ℓ q s : ℕ) : ℕ := ℓ * (ℓ * q + 2 * (n+1)^2 * s + 1)

private theorem splitWidth_le {n ℓ q s : ℕ} {B : ℝ} (hn : 4 ≤ n) (hℓ : ℓ ≤ n) (hq : q ≤ n)
    (hs : s ≤ B) (hB : 1 ≤ B) : (splitWidth n ℓ q s : ℝ) ≤ (n : ℝ)^5 * B := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hℓ' : (ℓ : ℝ) ≤ n := by exact_mod_cast hℓ
  have hq' : (q : ℝ) ≤ n := by exact_mod_cast hq
  have hsq : ((n : ℝ)+1)^2 ≤ ((n : ℝ)*2)^2 := by gcongr; linarith
  have hsmall : 1 ≤ (n : ℝ)^2 * B := one_le_mul_of_one_le_of_one_le (by nlinarith) hB
  have hwidth : (ℓ : ℝ) * q ≤ (n : ℝ)^2 * B :=
    (mul_le_mul hℓ' hq' (Nat.cast_nonneg _) (Nat.cast_nonneg _)).trans
      (by rw [← sq]; exact le_mul_of_one_le_right (sq_nonneg _) hB)
  have hcomponent : 2 * ((n : ℝ)+1)^2 * s ≤ 8 * (n : ℝ)^2 * B := by
    calc
      _ ≤ 2 * ((n : ℝ)*2)^2 * B := by gcongr
      _ = _ := by ring
  rw [splitWidth]
  push_cast
  calc
    _ ≤ (n : ℝ) * (10 * ((n : ℝ)^2 * B)) := by
      apply mul_le_mul hℓ' _ (by positivity) (Nat.cast_nonneg _)
      linarith
    _ ≤ (n : ℝ) * ((n : ℝ)^2 * ((n : ℝ)^2 * B)) := by
      gcongr
      nlinarith
    _ = _ := by ring

private theorem log_overhead {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, 500 * Real.logb 2 n ≤
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) := by
  let A := Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ)
  have hA : 0 < A := by dsimp [A]; positivity
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hpow := (tendsto_rpow_atTop (show (0 : ℝ) < 1/4 by norm_num)).comp hl
  filter_upwards [width_sqrt_directions h₀ h₁, hl.eventually_gt_atTop 0,
    hpow.eventually_ge_atTop (500 / A)] with n hw hlpos hp
  let x := Real.logb 2 n
  have hfactor : 500 ≤ A * x ^ (1/4 : ℝ) := by
    rw [mul_comm]
    exact (div_le_iff₀ hA).mp hp
  calc
    500 * x ≤ (A * x ^ (1/4 : ℝ)) * x := mul_le_mul_of_nonneg_right hfactor hlpos.le
    _ = A * x ^ (5/4 : ℝ) := by
      rw [show (5/4 : ℝ) = 1/4 + 1 by norm_num, Real.rpow_add hlpos, Real.rpow_one, mul_assoc]
    _ ≤ _ := hw.1

/-- With `c₂ = 1/100` in (4.2), the common rank width is bounded by
`2 ^ (0.02 m √D)` for all sufficiently large lengths, simultaneously for every side. -/
theorem eventually_splitWidth_le {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop, ∀ ℓ q s : ℕ, ℓ ≤ n → q ≤ n →
      let W := (width c₁ n : ℝ) * Real.sqrt (directions c₀ (width c₁ n))
      (s : ℝ) ≤ (2 : ℝ) ^ (W/100) → (splitWidth n ℓ q s : ℝ) ≤ (2 : ℝ) ^ (W/50) := by
  filter_upwards [log_overhead h₀ h₁, eventually_ge_atTop (4 : ℕ)] with n hlog hn
  intro ℓ q s hℓ hq W hs
  have hB : (1 : ℝ) ≤ 2 ^ (W/100) := Real.one_le_rpow (by norm_num) (by dsimp [W]; positivity)
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hx : (n : ℝ)^5 = (2 : ℝ)^(5 * Real.logb 2 n) := by
    rw [mul_comm (5 : ℝ), Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      Real.rpow_logb (by norm_num) (by norm_num) hpos]
    norm_num
  calc
    _ ≤ (n : ℝ)^5 * 2 ^ (W/100) := splitWidth_le hn hℓ hq hs hB
    _ ≤ (2 : ℝ)^(W/100) * 2 ^ (W/100) := by
      rw [hx]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
      dsimp [W]
      linarith only [hlog]
    _ = _ := by rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]; congr 1; ring

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelSpecializationMap

/-!
# Linear operations on degree components

A fixed linear operation on formal polynomials induces a polynomial map on the coefficient
space of forms of a given degree. This lets us pass from a construction on actual circuits
to a statement on their image closures, in the order required in §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K σ τ : Type*} [Field K] [Finite σ]

/-- Expand the exact homogeneous component in the basis of degree-`d` monomials. -/
theorem homogeneousComponent_eq_sum_basis (d : ℕ) (p : MvPolynomial σ K) :
    let _ := Fintype.ofFinite (DegreeMonomial σ d)
    homogeneousComponent d p =
      ∑ i : DegreeMonomial σ d, coeffVector d p i • monomial i.val (1 : K) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  ext m
  rw [coeff_homogeneousComponent, coeff_sum]
  by_cases hm : m.degree = d
  · simp only [hm, ite_true]
    symm
    trans (coeffVector d p (⟨m, hm⟩ : DegreeMonomial σ d) • monomial m (1 : K)).coeff m
    · apply Finset.sum_eq_single (⟨m, hm⟩ : DegreeMonomial σ d)
      · intro i _ h
        have hi : i.val ≠ m := fun e => h (Subtype.ext e)
        simp [smul_monomial, coeff_monomial, hi]
      · exact fun h => (h (@Finset.mem_univ (DegreeMonomial σ d) (Fintype.ofFinite _) ⟨m, hm⟩)).elim
    · simp [coeffVector, smul_monomial, coeff_monomial]
  · simp only [hm, ite_false]
    symm
    apply Finset.sum_eq_zero
    intro i _
    have hi : i.val ≠ m := fun e => hm (e ▸ i.property)
    simp [smul_monomial, coeff_monomial, hi]

/-- Polynomial giving a target coefficient after a fixed linear operation on homogeneous
degree-`d` inputs. -/
noncomputable def componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (j : DegreeMonomial τ e) : MvPolynomial (DegreeMonomial σ d) K := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  exact ∑ i : DegreeMonomial σ d, X i * C ((f (monomial i.val 1)).coeff j.val)

/-- Evaluating the coordinate polynomials applies the linear operation to the extracted form. -/
theorem eval_componentCoordinate (d e : ℕ) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (p : MvPolynomial σ K) :
    (fun j => eval (coeffVector d p) (componentCoordinate d e f j)) =
      coeffVector e (f (homogeneousComponent d p)) := by
  classical
  let _ := Fintype.ofFinite (DegreeMonomial σ d)
  funext j
  rw [homogeneousComponent_eq_sum_basis]
  simp [coeffVector, componentCoordinate, map_sum]

/-- To transport an approximation, it suffices to implement the linear operation on actual
degree-`d` circuit outputs and realize their target coefficients with the new gate budget. -/
theorem geometricApprox_componentMap {d e s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (f : MvPolynomial σ K →ₗ[K] MvPolynomial τ K)
    (hf : ∀ m ≤ s, ∀ c : VPVNP.Circuit K σ m,
      coeffVector e (f (homogeneousComponent d c.polynomial)) ∈ circuitImage K τ e t) :
    geometricApprox e t (f (homogeneousComponent d p)) := by
  unfold geometricApprox
  rw [← eval_componentCoordinate]
  refine imageClosure_mono ?_ (imageClosure_polynomial h (componentCoordinate d e f))
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  change (fun j => eval (coeffVector d c.polynomial) (componentCoordinate d e f j)) ∈ _
  rw [eval_componentCoordinate]
  exact hf m hm c

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelOrdinary

/-!
# Full coefficient closure and the ordinary border class

The degree of a formal output is at most two to the number of binary gates. Thus at each
size the ordinary closure can be taken in the finite space of all coefficients through
that degree, with higher coefficients zero. Projecting this closure to any one degree
gives the weaker approximation condition of §2.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial VPVNP

variable {σ K : Type*} [Field K]

private theorem read_degree_bound {m : ℕ} (r : Ref K σ m)
    (w : Fin m → MvPolynomial σ K) (hw : ∀ i, (w i).totalDegree ≤ 2 ^ m) :
    (r.read C X w).totalDegree ≤ 2 ^ m := by
  cases r with
  | var i => simpa only [Ref.read, totalDegree_X] using Nat.one_le_pow m 2 (by decide)
  | const a => simp [Ref.read]
  | gate j => exact hw j

private theorem gate_degree_bound {m : ℕ} (P : Program K σ m) (i : Fin m) :
    (P.run C X i).totalDegree ≤ 2 ^ m := by
  induction P with
  | nil => exact Fin.elim0 i
  | @snoc n P op l r ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Program.run, Fin.lastCases_last, pow_succ]
      have hl := read_degree_bound l (P.run C X) ih
      have hr := read_degree_bound r (P.run C X) ih
      cases op with
      | add => exact (totalDegree_add ..).trans ((max_le hl hr).trans (by omega))
      | sub => exact (totalDegree_sub ..).trans ((max_le hl hr).trans (by omega))
      | mul => exact (totalDegree_mul ..).trans (by omega)
    · simp only [Program.run, Fin.lastCases_castSucc, pow_succ]
      exact (ih j).trans (by omega)

/-- The total degree of a circuit output is bounded in terms of its number of arithmetic
gates alone, including size-zero outputs. -/
theorem circuit_degree_bound {m : ℕ} (c : Circuit K σ m) : c.polynomial.totalDegree ≤ 2 ^ m :=
  read_degree_bound c.output _ (gate_degree_bound c.program)

/-- All coefficient vectors, with every degree retained, at a given gate bound. -/
def fullCircuitImage (K σ : Type*) [Field K] (s : ℕ) : Set ((σ →₀ ℕ) → K) :=
  {v | ∃ m ≤ s, ∃ c : Circuit K σ m, c.polynomial.coeff = v}

/-- Every high-degree coordinate vanishes on the full size-bounded image. -/
theorem fullCircuitImage_zero_above {s : ℕ} {v : (σ →₀ ℕ) → K} (hv : v ∈ fullCircuitImage K σ s)
    {i : σ →₀ ℕ} (hi : 2 ^ s < i.degree) : v i = 0 := by
  obtain ⟨m, hm, c, rfl⟩ := hv
  by_contra h
  exact hi.not_ge ((le_totalDegree (mem_support_iff.mpr h)).trans
    ((circuit_degree_bound c).trans (Nat.pow_le_pow_right (by decide) hm)))

/-- The ordinary geometric border predicate over the given ambient field. -/
def geometricFullApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  (fun i => p.coeff i) ∈ imageClosure (fullCircuitImage K σ s)

/-- The coordinate subspace containing all full outputs at a fixed size is finite
dimensional when the variable type is finite. -/
abbrev BoundedMonomial (σ : Type*) (D : ℕ) := {m : σ →₀ ℕ // m.degree ≤ D}

instance {σ : Type*} [Finite σ] (D : ℕ) : Finite (BoundedMonomial σ D) :=
  Finsupp.finite_of_degree_le D

/-- Full border approximation is equivalent to taking a finite coefficient closure through
degree `2 ^ s` and imposing vanishing of every higher coefficient of the target. -/
theorem geometricFullApprox_iff_cutoff (s : ℕ) (p : MvPolynomial σ K) :
    geometricFullApprox s p ↔
      (∀ i : σ →₀ ℕ, 2 ^ s < i.degree → p.coeff i = 0) ∧
      (fun i : BoundedMonomial σ (2 ^ s) => p.coeff i.val) ∈
        imageClosure ((fun (v : (σ →₀ ℕ) → K) (i : BoundedMonomial σ (2 ^ s)) => v i.val) ''
          fullCircuitImage K σ s) := by
  classical
  constructor
  · intro h
    constructor
    · intro i hi
      simpa only [eval_X] using h (X i) fun v hv => by
        simpa only [eval_X] using fullCircuitImage_zero_above hv hi
    · simpa only [eval_X] using imageClosure_polynomial h
        (fun i : BoundedMonomial σ (2 ^ s) => X i.val)
  · rintro ⟨hvan, hbounded⟩
    let extend (i : σ →₀ ℕ) : MvPolynomial (BoundedMonomial σ (2 ^ s)) K :=
      if hi : i.degree ≤ 2 ^ s then X ⟨i, hi⟩ else 0
    have recover (v : (σ →₀ ℕ) → K) (hv : ∀ i, 2 ^ s < i.degree → v i = 0) :
        (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) = v := by
      funext i
      by_cases hi : i.degree ≤ 2 ^ s
      · simp only [extend, dite_eq_left hi, eval_X]
      · simp [extend, hi, hv i (Nat.lt_of_not_ge hi)]
    rw [geometricFullApprox, ← recover p.coeff hvan]
    refine imageClosure_mono ?_ (imageClosure_polynomial hbounded extend)
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change (fun i => eval (fun j : BoundedMonomial σ (2 ^ s) => v j.val) (extend i)) ∈ _
    rw [recover v fun _ hi => fullCircuitImage_zero_above hv hi]
    exact hv

/-- Ordinary border approximation takes the closure of the entire output over the
algebraic closure of the scalar field. -/
def OrdinaryApprox (s : ℕ) (p : MvPolynomial σ K) : Prop :=
  geometricFullApprox s (map (algebraMap K (AlgebraicClosure K)) p)

/-- Projecting the entire output to degree `d` is a coordinate selection. -/
theorem geometricApprox_of_full {s : ℕ} {p : MvPolynomial σ K} (h : geometricFullApprox s p)
    (d : ℕ) : geometricApprox d s p := by
  have hc := imageClosure_polynomial h (fun i : DegreeMonomial σ d => (X i.val))
  simp only [eval_X] at hc
  apply imageClosure_mono _ hc
  rintro _ ⟨_, ⟨m, hm, c, rfl⟩, rfl⟩
  exact ⟨m, hm, c, rfl⟩

/-- Full approximation over the algebraic closure implies the component approximation
with the same gate bound. -/
theorem borderApprox_of_ordinary {s : ℕ} {p : MvPolynomial σ K} (h : OrdinaryApprox s p)
    (d : ℕ) : BorderApprox d s p := geometricApprox_of_full h d

/-- The usual nonuniform border VP class, with polynomially bounded variable count, degree,
and full-output geometric circuit size. -/
def IsBorderVP {X : ℕ → Type} [∀ n, Fintype (X n)] (p : Family K X) : Prop :=
  PFamily p ∧ ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n, OrdinaryApprox (s n) (p n)

/-- A superpolynomial degree-component border lower bound excludes the usual border VP
class, even when a different degree is selected at each family index. -/
theorem not_isBorderVP_of_eventual_size {X : ℕ → Type} [∀ n, Fintype (X n)] {p : Family K X}
    {d : ℕ → ℕ} (h : EventuallySuperpolynomial (fun n => borderSize (d n) (p n))) :
    ¬ IsBorderVP p := by
  rintro ⟨_, s, ⟨A, b, N, hs⟩, hp⟩
  apply h.not_polynomially_bounded
  exact ⟨A, b, N, fun n hn =>
    (borderSize_le_iff.mpr (borderApprox_of_ordinary (hp n) _)).trans (hs n hn)⟩

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileWidths

/-! # Selector-width bounds for public profile records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- The binary selector has at most one lane per explicitly supplied histogram entry. -/
def Record.ProfileWidthOK : Record → Prop
  | .profile _ _ w hist _ => w ≤ hist.length
  | _ => True

/-- Bound the number of selector-lane descriptors by the stored number of terms. -/
def Record.clipProfile : Record → Record
  | .profile c p w hist rs => .profile c p (min hist.length w) hist rs
  | r => r

/-- Width clipping fixes every admissible source record. -/
theorem Record.clipProfile_eq (r : Record) (hr : r.ProfileWidthOK) : r.clipProfile = r := by
  cases r with
  | profile c p w hist rs => simp [clipProfile, Nat.min_eq_right (show w ≤ hist.length from hr)]
  | zero | equal | box => rfl

/-- All selector widths in the directory can be recovered in unary from its stored histograms. -/
def Directory.ProfileWidths (D : Directory) : Prop := ∀ r ∈ D.records, r.ProfileWidthOK

/-- Directory whose public profile records have their widths clipped to the number of terms. -/
def Directory.clipProfiles (D : Directory) : Directory := {D with records := D.records.map Record.clipProfile}

/-- The complete native emitter produces the original public guard sequence on admissible data. -/
theorem Directory.clipProfiles_eq (D : Directory) (hd : D.ProfileWidths) : D.clipProfiles = D := by
  have hr : D.records.map Record.clipProfile = D.records := by
    simpa using List.map_congr_left (g := id) (fun r h => r.clipProfile_eq (hd r h))
  unfold clipProfiles
  rw [hr]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySitePrefix

/-! # Real record prefix after the public stable site sort

The final key is used only for padding. In particular the last actual site
keeps every record, even when that site denotes an inactive physical cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

variable {A : Type*} {sites : ℕ}

/-- Physical sort key, reserving one site strictly beyond all real site names. -/
def rowKey (raw : List (Fin sites × A)) (i : ℕ) : ℕ :=
  if h : i < raw.length then raw[i].1.val else sites

private def placedSite : Option (Fin sites × A) → Fin (sites+1)
  | some z => z.1.castSucc
  | none => Fin.last sites

private theorem placed_key (raw : List (Fin sites × A)) (i : ℕ) :
    (placedSite raw[i]?).val = rowKey raw i := by
  by_cases h : i < raw.length
  · simp [rowKey,h,placedSite]
  · simp [rowKey,h,placedSite]

private theorem padded_list {X : Type*} (raw : List X) {M : ℕ} (fit : raw.length ≤ M) :
    List.ofFn (fun i : Fin M => raw[i.val]?) = raw.map some ++ List.replicate (M-raw.length) none := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    rw [List.getElem_ofFn]
    by_cases h : i < raw.length
    · simp [List.getElem_append_left (by simpa using h : i < (raw.map some).length),
        List.getElem?_eq_getElem h]
    · simp [List.getElem_append_right (by simpa using Nat.le_of_not_lt h : (raw.map some).length ≤ i),
        List.getElem?_eq_none (by omega : raw.length ≤ i)]

private theorem real_rows (t : Fin sites) (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = t.castSucc))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = (raw.filterMap (fun z => if z.1=t then some z.2 else none)).map some := by
  induction raw with
  | nil => simp [placedSite,Ne.symm (Fin.castSucc_ne_last t)]
  | cons z zs ih =>
    by_cases h : z.1 = t <;> simp_all [placedSite]

private theorem padding_rows (raw : List (Fin sites × A)) (pads : ℕ) :
    (((raw.map some ++ List.replicate pads none).filter (fun x => decide (placedSite x = Fin.last sites))).map
      (fun x : Option (Fin sites × A) => x.map Prod.snd)) = List.replicate pads none := by
  induction raw with
  | nil => simp [placedSite]
  | cons z zs ih =>
    have hz : placedSite (some z) ≠ Fin.last sites := Fin.castSucc_ne_last _
    simpa only [List.map_cons,List.cons_append,List.filter_cons,decide_eq_false hz,
      Bool.false_eq_true,↓reduceIte] using ih

private theorem take_indices {X : Type*} {M k : ℕ} (fit : k ≤ M) (f : Fin M → X) :
    (List.ofFn f).take k = List.ofFn (fun i : Fin k => f (Fin.castLE fit i)) := by
  apply List.ext_getElem
  · simp [fit]
  · intro i hi hj; simp

/-- The real output prefix of a full padded sorting network is the site-major
concatenation of the chronological per-site records. The theorem covers
empty lists, empty sites, and repeated words at the same site. -/
theorem sorted_prefix (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    List.ofFn (fun j : Fin raw.length => raw[(π (Fin.castLE fit j)).val]?.map Prod.snd) =
      ((List.finRange sites).flatMap
        (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).map some := by
  let f := fun i : Fin M => raw[i.val]?
  let proj := fun x : Option (Fin sites × A) => x.map Prod.snd
  let g := fun t : Fin sites => raw.filterMap (fun z => if z.1=t then some z.2 else none)
  have hs : Monotone fun i => 2*(placedSite (f (π i))).val*M+(π i).val := by
    simpa only [f,placed_key] using sorted
  have full := congrArg (List.map proj) (sorted_payloads placedSite f π hs)
  have expanded : List.ofFn (fun i : Fin M => proj (f (π i))) =
      ((List.finRange sites).flatMap g).map some ++ List.replicate (M-raw.length) none := by
    simpa only [f,proj,List.map_ofFn,Function.comp_def,padded_list raw fit,
      List.finRange_succ_last,List.flatMap_append,List.flatMap_map,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.map_append,List.map_flatMap,real_rows,padding_rows,g] using full
  have hlen := congrArg List.length expanded
  simp only [List.length_ofFn,List.length_append,List.length_replicate] at hlen
  have hsize : (((List.finRange sites).flatMap g).map some).length = raw.length := by omega
  rw [← take_indices fit (fun i : Fin M => proj (f (π i))),expanded]
  change (((List.finRange sites).flatMap g).map some ++ _).take raw.length = _
  rw [← hsize,List.take_append_of_le_length (le_refl _),List.take_length]

/-- Exactly the original number of real payloads is emitted by the stable sort. -/
theorem sorted_prefix_length (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val) :
    ((List.finRange sites).flatMap
      (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))).length = raw.length := by
  have eq := congrArg List.length (sorted_prefix raw fit π sorted)
  simpa only [List.length_ofFn,List.length_map] using eq.symm

/-- The row at every real output slot names an actual input row. Its payload
is precisely the word fetched at this ordinal of the site-major stream. -/
theorem sorted_prefix_get (raw : List (Fin sites × A)) {M : ℕ} (fit : raw.length ≤ M)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*rowKey raw (π i).val*M+(π i).val)
    (j : Fin raw.length) :
    let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
    ∃ h : (π (Fin.castLE fit j)).val < raw.length,
      out[j.val]? = some (raw[(π (Fin.castLE fit j)).val]'h).2 := by
  let out := (List.finRange sites).flatMap (fun t => raw.filterMap (fun z => if z.1=t then some z.2 else none))
  have ho : j.val < out.length := (sorted_prefix_length raw fit π sorted).symm ▸ j.isLt
  let read := fun i : Fin raw.length => raw[(π (Fin.castLE fit i)).val]?.map Prod.snd
  have eq : List.ofFn read = out.map some := sorted_prefix raw fit π sorted
  have hget := congrArg (fun l : List (Option A) => l[j.val]?) eq
  have hj : j.val < (List.ofFn read).length := by simp
  have hmap : j.val < (out.map some).length := by simpa using ho
  rw [List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hmap,List.getElem_ofFn,List.getElem_map] at hget
  have hval : raw[(π (Fin.castLE fit j)).val]?.map Prod.snd = some out[j.val] :=
    Option.some.inj hget
  have real : (π (Fin.castLE fit j)).val < raw.length := by
    by_contra! h
    rw [List.getElem?_eq_none h] at hval
    contradiction
  refine ⟨real,?_⟩
  rw [List.getElem?_eq_getElem real] at hval
  exact (List.getElem?_eq_getElem ho).trans hval.symm

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.OrderedModel

/-!
# Ordered circuits and degree-component approximation

The free associative algebra has a basis indexed by words. Section 13 uses ordered binary
multiplication, with arbitrary reuse of previous gates. Approximation in degree `d` uses only
the coordinates of the words of length `d`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

/-- Noncommutative polynomials in the alphabet `σ`, with their word basis. -/
abbrev WordPoly (K σ : Type*) [CommRing K] := MonoidAlgebra K (FreeMonoid σ)

/-- The word with the given letters in the order of their positions. -/
def word {σ : Type*} {d : ℕ} (a : Fin d → σ) : FreeMonoid σ :=
  FreeMonoid.ofList (List.ofFn a)

/-- The degree-`d` word coefficients. -/
def coefficients {K σ : Type*} [CommRing K] (d : ℕ) (p : WordPoly K σ) :
    (Fin d → σ) → K := fun a => p.coeff (word a)

/-- Interpretation of a shared circuit in the word algebra. -/
noncomputable def output {K σ : Type*} [CommRing K] {s : ℕ} (c : VPVNP.Circuit K σ s) :
    WordPoly K σ :=
  c.eval (MonoidAlgebra.single 1) (fun a => MonoidAlgebra.single (FreeMonoid.of a) 1)

/-- The projected image of all ordered circuit shapes at a fixed binary gate bound. -/
def degreeImage (K σ : Type*) [Field K] (d s : ℕ) : Set ((Fin d → σ) → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coefficients d (output c) = v}

/-- Geometric border approximation over the algebraic closure of the coefficient field. -/
def approximates {F σ : Type*} [Field F] (d s : ℕ) (p : WordPoly F σ) : Prop :=
  (fun a => algebraMap F (AlgebraicClosure F) (coefficients d p a)) ∈
    imageClosure (degreeImage (AlgebraicClosure F) σ d s)

/-- Any word polynomial is computed by a finite shared ordered circuit. -/
theorem exists_output {K σ : Type*} [CommRing K] (p : WordPoly K σ) :
    ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = p := by
  let P (f : WordPoly K σ) := ∃ n, ∃ c : VPVNP.Circuit K σ n, output c = f
  have combine (op : VPVNP.BinOp) {f g : WordPoly K σ} (hf : P f) (hg : P g) :
      P (op.apply f g) := by
    obtain ⟨_, c, rfl⟩ := hf
    obtain ⟨_, e, rfl⟩ := hg
    exact ⟨_, VPVNP.Circuit.combine op c e, VPVNP.Circuit.eval_combine ..⟩
  have constant (r : K) : P (MonoidAlgebra.single 1 r) :=
    ⟨0, VPVNP.Circuit.constant r, rfl⟩
  refine MonoidAlgebra.induction_on (motive := P) p ?_ (fun _ _ => combine .add) ?_
  · intro w
    induction w using FreeMonoid.recOn with
    | one => exact constant 1
    | of_mul a w ih =>
      rw [map_mul]
      exact combine .mul ⟨0, VPVNP.Circuit.variable a, rfl⟩ ih
  · intro r f hf
    rw [Algebra.smul_def]
    exact combine .mul (constant r) hf

/-- Every word polynomial has some finite border approximation in any specified degree. -/
theorem exists_approximation {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) :
    ∃ s, approximates d s p := by
  obtain ⟨m, c, hc⟩ := exists_output
    (MonoidAlgebra.mapRingHom (FreeMonoid σ) (algebraMap F (AlgebraicClosure F)) p)
  refine ⟨m, subset_imageClosure _ ⟨m, le_rfl, c, ?_⟩⟩
  rw [hc]
  funext a
  exact MonoidAlgebra.coeff_mapRingHom ..

/-- Least gate count for approximating the specified length of words. -/
noncomputable def borderSize {F σ : Type*} [Field F] (d : ℕ) (p : WordPoly F σ) : ℕ := by
  classical
  exact Nat.find (exists_approximation d p)

/-- The minimum is equivalent to the projected image-closure definition. -/
theorem borderSize_le_iff {F σ : Type*} [Field F] {d s : ℕ} {p : WordPoly F σ} :
    borderSize d p ≤ s ↔ approximates d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  refine ⟨?_, fun h => ⟨_, le_rfl, h⟩⟩
  rintro ⟨t, ht, h⟩
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans ht, c, hc⟩

/-- The permutation word in increasing row order, with its sign in the determinant case. -/
noncomputable def rowPolynomial (F : Type*) [CommRing F] (n : ℕ) (signed : Bool) :
    WordPoly F (Fin n × Fin n) :=
  ∑ π : Equiv.Perm (Fin n), MonoidAlgebra.single (word fun i => (i, π i))
    (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)

/-- Substitution of arbitrary, possibly noncommuting, elements for the letters. -/
noncomputable def substitute {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]
    (v : σ → A) : WordPoly K σ →ₐ[K] A :=
  MonoidAlgebra.lift K A (FreeMonoid σ) (FreeMonoid.lift v)

/-- After substitution the matrix entries in each term are still multiplied in row order. -/
theorem substitute_rowPolynomial {F A : Type*} [CommRing F] [Ring A] [Algebra F A]
    (n : ℕ) (signed : Bool) (v : Fin n × Fin n → A) :
    substitute v (rowPolynomial F n signed) =
      ∑ π : Equiv.Perm (Fin n), (if signed then (((Equiv.Perm.sign π : ℤˣ) : ℤ) : F) else 1)
        • (List.ofFn fun i => v (i, π i)).prod := by
  simp only [rowPolynomial, map_sum, substitute, MonoidAlgebra.lift_single, word,
    FreeMonoid.lift_ofList, List.map_ofFn, Function.comp_def]

end Ordered

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransferIntegerUniform

/-!
# Common source matrix orders in every characteristic

The two identities over the integers and the dyadic integers from §12
specialize in a commutative diagram of polynomial substitutions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP VPVNP.HardnessCNF MvPolynomial

universe u

/-- For an integer weighted CNF family, the orders of the Hamiltonian-cycle and
permanent source matrices can both be fixed before specifying the field. -/
theorem uniform_matrix_projections_of_weightedCNF {V : ℕ → Type*}
    (p : ∀ n, MvPolynomial (V n) ℤ) {K : ℕ → ℕ} (φ : ∀ n, CNF (K n))
    (w : ∀ n, Projection ℤ (Fin (K n)) (V n))
    (hk : PolynomiallyBounded K) (hl : PolynomiallyBounded fun n => literalCount (φ n))
    (he : ∀ n, weightedCNF (φ n) (fun i => (w n i).elim X C) = p n) :
    ∃ jHC jPer : ℕ → ℕ, PolynomiallyBounded jHC ∧ PolynomiallyBounded jPer ∧
      (∀ n, 2 ≤ jHC n ∧ 2 ≤ jPer n) ∧
      (∀ n (F : Type u) [Field F], ∃ ρ : Projection F (Fin (jHC n) × Fin (jHC n)) (V n),
        ρ.hom (hamiltonianCyclePolynomial F (jHC n)) = map (Int.castRingHom F) (p n)) ∧
      (∀ n (F : Type u) [Field F] (q : ℕ) [CharP F q], q ≠ 2 →
        ∃ ρ : Projection F (Fin (jPer n) × Fin (jPer n)) (V n),
          ρ.hom (permanentPolynomial F (jPer n)) = map (Int.castRingHom F) (p n)) := by
  obtain ⟨r, t, hr, ht, hg⟩ := integral_graph_projections φ w hk hl
  refine ⟨r, t, hr, ht, fun n => ⟨(hg n).1, (hg n).2.1⟩, ?_, ?_⟩
  · intro n F _
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.1
    let f := Int.castRingHom F
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_hamiltonianCyclePolynomial] using
        congrArg (map f) (hψ.trans (he n))⟩
  · intro n F _ q _ hq
    obtain ⟨ψ, hψ⟩ := (hg n).2.2.2
    let f := dyadicToField F q hq
    have h : f.comp (Int.castRingHom DyadicIntegers) = Int.castRingHom F := Subsingleton.elim ..
    exact ⟨castProjection f ψ, by
      simpa only [map_projection_hom, map_permanentPolynomial, he, map_map, h] using
        congrArg (map f) hψ⟩

end BorderVNP
end Computability
end OAI

end
