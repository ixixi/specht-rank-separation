module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0028
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.Data.Fin.Tuple.Sort
public import OAI.Computability.VPVNP.LogBounds
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import Mathlib.RingTheory.Valuation.ValuationSubring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchCheckPacked

/-! # Executable packed parse-block validation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {m g n : ℕ}

/-- Decode each fixed-width record and reject the entire block on a range or padding failure. -/
def unpackRows (m g n : ℕ) : List Fields → Option (List (GrammarLabel (Fin m × Bool) (Fin g) n))
  | [] => some []
  | a :: as => match unpack m g n a, unpackRows m g n as with
    | some r, some rs => some (r :: rs)
    | _, _ => none

/-- A decoded block recovers exactly the raw records, including every unused field. -/
theorem unpackRows_eq_some_iff {raw : List Fields}
    {rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)} :
    unpackRows m g n raw = some rs ↔ raw = rs.map pack := by
  induction raw generalizing rs with
  | nil => cases rs <;> simp [unpackRows]
  | cons a as ih =>
    cases h : unpack m g n a with
    | none =>
      cases rs with
      | nil => simp [unpackRows, h]
      | cons t ts =>
        have ne : a ≠ pack t := fun he => by rw [he, unpack_pack] at h; contradiction
        simp [unpackRows, h, ne]
    | some t =>
      have ha := (unpack_eq_some_iff.mp h).symm
      cases ht : unpackRows m g n as with
      | none =>
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          have ne : as ≠ vs.map pack := fun he => by rw [ih.mpr he] at ht; contradiction
          simp [unpackRows, h, ht, ne]
      | some ts =>
        have he := (ih.mp ht).symm
        cases rs with
        | nil => simp [unpackRows, h, ht]
        | cons v vs =>
          simp only [unpackRows, h, ht, List.map_cons,
            Option.some.injEq, List.cons.injEq]
          constructor
          · rintro ⟨rfl, rfl⟩
            exact ⟨ha.symm, he.symm⟩
          · rintro ⟨hav, has⟩
            exact ⟨Option.some.inj (h.symm.trans (unpack_eq_some_iff.mpr hav)),
              Option.some.inj (ht.symm.trans (ih.mpr has))⟩

/-- Validate a guessed block, with all field, interval, address and root checks. -/
def checkPacked (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) : Bool :=
  (unpackRows m g n raw).any (check d h)

/-- Acceptance is exactly the existence of a valid parse block with these raw records. -/
theorem checkPacked_iff (m : ℕ) (d : Fin n) (h : Fin g) (raw : List Fields) :
    checkPacked m d h raw = true ↔
      ∃ rs : List (GrammarLabel (Fin m × Bool) (Fin g) n), raw = rs.map pack ∧ Valid d h rs := by
  rw [checkPacked, Option.any_eq_true]
  simp only [unpackRows_eq_some_iff, check_iff_valid]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierCountWords

/-! # Binary sort keys for use rows and end markers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open ParseBatchSort VPVNP.VerifierNetwork

/-- The standard numerical enumeration of fixed-width, most-significant-first words. -/
noncomputable def numberWords (w : ℕ) : (Fin w → Bool) ≃ Fin (2^w) :=
  Equiv.ofBijective (fun v => ⟨value v, value_lt v⟩) <|
    (Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun _ _ e => value_injective w (congrArg Fin.val e), by simp⟩

@[simp] theorem value_encode {w : ℕ} (i : Fin (2^w)) :
    value ((numberWords w).symm i) = i.val :=
  congrArg Fin.val ((numberWords w).apply_symm_apply i)

private def cat {T : Type*} {w : ℕ} : {a : ℕ} → (Fin a → T) → (Fin w → T) → Fin (w+a) → T
  | 0, _, tail => tail
  | _+1, head, tail => Fin.cons (head 0) (cat (fun i => head i.succ) tail)

private theorem value_cat {a w : ℕ} (v : Fin a → Bool) (t : Fin w → Bool) :
    value (cat v t) = value v * 2^w + value t := by
  induction a with
  | zero => simp [value, cat]
  | succ a ih =>
    simp only [value, cat, Fin.cons_zero, Fin.cons_succ]
    change (v 0).toNat * 2^(w+a) + value (cat (fun i => v i.succ) t) = _
    rw [ih, pow_add]; ring

private def suffix {w : ℕ} : (a : ℕ) → Fin w → Fin (w+a)
  | 0, i => i
  | a+1, i => (suffix a i).succ

private theorem cat_suffix {T : Type*} {a w : ℕ} (v : Fin a → T) (t : Fin w → T) (j : Fin w) :
    cat v t (suffix a j) = t j := by
  induction a with
  | zero => rfl
  | succ a ih => simpa [cat, suffix] using ih (fun i => v i.succ)

private theorem cat_map {T E : Type*} (f : T → E) {a w : ℕ} (v : Fin a → T) (t : Fin w → T) :
    f ∘ cat v t = cat (f ∘ v) (f ∘ t) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    simpa [cat, Function.comp_def] using congrFun (ih (fun i => v i.succ)) j

/-- Padding tag, parameter label, end-marker tag, and claimed sorted position. -/
def word {T : Type*} {a b : ℕ} (pad : T) (label : Fin a → T) (endTag : T) (pos : Fin b → T) :
    Fin ((b+1+a)+1) → T := Fin.cons pad (cat label (Fin.cons endTag pos))

/-- The end marker bit sits just after the label. -/
def tagPin (a b : ℕ) : Fin ((b+1+a)+1) := (suffix a (0 : Fin (b+1))).succ

/-- Payload bits carry the candidate position within the complete sorted array. -/
def positionPin (a b : ℕ) (j : Fin b) : Fin ((b+1+a)+1) := (suffix a j.succ).succ

@[simp] theorem word_tag {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T) (v : Fin b → T) :
    word p l m v (tagPin a b) = m := by simp [word, tagPin, cat_suffix]

@[simp] theorem word_position {T : Type*} {a b : ℕ} (p : T) (l : Fin a → T) (m : T)
    (v : Fin b → T) (j : Fin b) : word p l m v (positionPin a b j) = v j := by
  simp [word, positionPin, cat_suffix]

/-- Reading a symbolic record through a pin assignment reads each of its fields. -/
theorem word_map {T E : Type*} (f : T → E) {a b : ℕ} (p : T) (l : Fin a → T)
    (m : T) (v : Fin b → T) : f ∘ word p l m v = word (f p) (f ∘ l) (f m) (f ∘ v) := by
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  have e := cat_map f l (Fin.cons m v)
  rw [Fin.comp_cons] at e
  exact congrFun e j

/-- Discarding the position field leaves the lexicographic label and row kind. -/
theorem word_key {a b : ℕ} (p : Bool) (l : Fin a → Bool) (m : Bool) (v : Fin b → Bool) :
    value (word p l m v) / 2^b = 2*(p.toNat * 2^a + value l) + m.toNat := by
  have h : value (word p l m v) =
      value v + (2*(p.toNat * 2^a + value l) + m.toNat) * 2^b := by
    simp only [word, value, Fin.cons_zero, Fin.cons_succ, value_cat, pow_add, pow_one]
    ring
  rw [h, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the physical rows reindexes the complete binary words by a permutation. -/
theorem phases_order {σ : Type*} [Fintype σ] {b w : ℕ} (f : Frame σ (Pins b w))
    (x : σ → Bool) : ∃ π : Equiv.Perm (Fin (2^b)), ∀ i j,
      (phases b le_rfl f).eval x (i,j) = f.eval x (π i,j) := by
  let raw (i : Fin (2^b)) := value (fun j => f.eval x (i,j))
  let sorted (i : Fin (2^b)) := value (fun j => (phases b le_rfl f).eval x (i,j))
  let π := Tuple.sort raw
  have hp : (List.ofFn sorted).Perm (List.ofFn raw) := by
    simpa only [List.map_ofFn, Function.comp_def, sorted, raw] using (phases_perm f x).map value
  have hmono : Monotone (raw ∘ π) := Tuple.monotone_sort _
  have eq : sorted = raw ∘ π := List.ofFn_injective <|
    (hp.trans (π.ofFn_comp_perm raw).symm).eq_of_pairwise'
      (phases_monotone f x).sortedLE_ofFn.pairwise hmono.sortedLE_ofFn.pairwise
  exact ⟨π, fun i j => congrFun (value_injective w (congrFun eq i)) j⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierCountArithmetic

/-!
# Binary arithmetic for counts between sorted markers

Each key supplies a guessed zero-based marker rank and a count. The first rank must equal
its count. For subsequent keys the rank increases by one marker plus the new count.
Both operands are zero-extended before addition. Even their maximum sum with carry one
fits in the extended width, so the checks use natural-number equality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open BorderVNP.ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k b : ℕ}

/-- Key, count-selector (false for rank), and MSB-first bit position. -/
abbrev ArithmeticPin (k b : ℕ) := Fin k × Bool × Fin b

/-- Read a rank or a count from the physical input pins. -/
def pinValue (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) : ℕ :=
  value fun j => z (i, count, j)

/-- Previous key, with zero used at the left boundary. -/
def previousKey (i : Fin k) : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩

/-- Natural-number consistency of all guessed ranks and counts. -/
def RankEquations (rank count : Fin k → ℕ) : Prop :=
  ∀ i, rank i = if i.val = 0 then count i else rank (previousKey i) + 1 + count i

/-- On a nonempty key range the equations split into the first rank and the successive ranks. -/
theorem rankEquations_succ_iff (rank count : Fin (k + 1) → ℕ) :
    RankEquations rank count ↔
      rank 0 = count 0 ∧ ∀ j : Fin k, rank j.succ = rank j.castSucc + 1 + count j.succ := by
  have hp (j : Fin k) : previousKey j.succ = j.castSucc := Fin.ext (by simp [previousKey])
  constructor
  · intro h
    exact ⟨by simpa using h 0, fun j => by simpa [hp] using h j.succ⟩
  · rintro ⟨h₀, hs⟩ i
    exact Fin.cases (by simpa using h₀) (fun j => by simpa [hp] using hs j) i

private def extendedWord (i : Fin k) (count : Bool) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  Fin.cons (.const false) (fun j => .input (i, count, j))

private theorem extendedWord_value (z : ArithmeticPin k b → Bool) (i : Fin k) (count : Bool) :
    wordValue z (extendedWord i count) = pinValue z i count := by
  simp only [wordValue, extendedWord, value, Fin.cons_zero, Fin.cons_succ, StatementCircuit.Expr.eval,
    Bool.toNat_false, zero_mul, zero_add, pinValue]

private theorem extendedWord_size (i : Fin k) (count : Bool) (j : Fin (b + 1)) :
    (extendedWord i count j).size ≤ 1 :=
  Fin.cases (by rfl) (fun _ => by rfl) j

private def expected (i : Fin k) : Fin (b + 1) → Expr (ArithmeticPin k b) :=
  if i.val = 0 then extendedWord i true
  else sumWord true (extendedWord (previousKey i) false) (extendedWord i true)

private theorem expected_value (z : ArithmeticPin k b → Bool) (i : Fin k) :
    wordValue z (expected i) =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  unfold expected
  split
  · exact extendedWord_value z i true
  · have ha := value_lt fun j : Fin b => z (previousKey i, false, j)
    have hb := value_lt fun j : Fin b => z (i, true, j)
    change pinValue z (previousKey i) false < 2 ^ b at ha
    change pinValue z i true < 2 ^ b at hb
    have hs := sumWord_value_carry z true (extendedWord (previousKey i) false) (extendedWord i true)
    rw [extendedWord_value, extendedWord_value, Bool.toNat_true, pow_succ] at hs
    cases hc : (carryWord true (extendedWord (previousKey i) false) (extendedWord i true)).eval z <;>
      simp only [hc, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add] at hs <;> omega

private theorem expected_size (i : Fin k) (j : Fin (b + 1)) :
    (expected i j).size ≤ 16 * (b + 1) + 22 := by
  unfold expected
  split
  · exact (extendedWord_size i true j).trans (by omega)
  · exact sumWord_size_le true _ _ 1 (extendedWord_size (previousKey i) false)
      (extendedWord_size i true) j

private def checkKey (i : Fin k) : Expr (ArithmeticPin k b) :=
  .and (wordLE (extendedWord i false) (expected i)) (wordLE (expected i) (extendedWord i false))

private theorem checkKey_eval (z : ArithmeticPin k b → Bool) (i : Fin k) :
    (checkKey i).eval z = true ↔ pinValue z i false =
      if i.val = 0 then pinValue z i true else pinValue z (previousKey i) false + 1 + pinValue z i true := by
  simp only [checkKey, StatementCircuit.Expr.eval, Bool.and_eq_true, wordLE_eval, decide_eq_true_eq,
    extendedWord_value, expected_value]
  exact le_antisymm_iff.symm

private theorem checkKey_size (i : Fin k) :
    (checkKey (b := b) i).size ≤ 1280 * (b + 1) ^ 2 := by
  let D := 16 * (b + 1) + 22
  have hd : 1 ≤ D := by dsimp [D]; omega
  have hr (j : Fin (b + 1)) : (extendedWord i false j).size ≤ D :=
    (extendedWord_size i false j).trans hd
  have h₁ := wordLE_size (extendedWord i false) (expected i) hd hr (expected_size i)
  have h₂ := wordLE_size (expected i) (extendedWord i false) hd (expected_size i) hr
  change _ + _ + 1 ≤ _
  apply (Nat.add_le_add_right (Nat.add_le_add h₁ h₂) 1).trans
  dsimp only [D]
  ring_nf
  omega

private def allKeys (k b : ℕ) : Expr (ArithmeticPin k b) :=
  .not (StatementCircuit.Expr.disjoin (List.ofFn fun i : Fin k => .not (checkKey i)))

private theorem allKeys_eval (z : ArithmeticPin k b → Bool) :
    (allKeys k b).eval z = true ↔ RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  rw [allKeys, StatementCircuit.Expr.eval, Bool.not_eq_true', Bool.eq_false_iff]
  change ¬ (_ = true) ↔ _
  rw [StatementCircuit.Expr.eval_disjoin_true]
  simp [List.mem_ofFn, StatementCircuit.Expr.eval, RankEquations, ← checkKey_eval]

private theorem allKeys_size (k b : ℕ) : (allKeys k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  have h := StatementCircuit.Expr.size_disjoin_le (List.ofFn fun i : Fin k =>
    StatementCircuit.Expr.not (checkKey (b := b) i)) (1280 * (b + 1) ^ 2 + 1) (by
      rintro e he
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp he
      exact Nat.add_le_add_right (checkKey_size i) 1)
  simp only [List.length_ofFn] at h
  change _ + 1 ≤ _
  apply (Nat.add_le_add_right h 1).trans
  ring_nf
  omega

/-- Physical verification of the entire binary histogram, with one designated output. -/
noncomputable def countArithmeticFrame (k b : ℕ) : Frame (ArithmeticPin k b) Unit :=
  (Frame.initial id).step fun _ => allKeys k b

/-- The physical output accepts exactly the nonwrapping rank equations. -/
theorem countArithmeticFrame_eval (z : ArithmeticPin k b → Bool) :
    (countArithmeticFrame k b).eval z () = true ↔
      RankEquations (fun i => pinValue z i false) (fun i => pinValue z i true) := by
  have h : (Frame.initial (id : ArithmeticPin k b → ArithmeticPin k b)).eval z = z :=
    funext fun j => Frame.initial_eval id z j
  simpa only [countArithmeticFrame, Frame.step_eval, h] using allKeys_eval z

/-- The gate count is linear in the number of keys and quadratic in the guessed bit width. -/
theorem countArithmeticFrame_size (k b : ℕ) :
    (countArithmeticFrame k b).size ≤ 1300 * (k + 1) * (b + 1) ^ 2 := by
  simpa only [countArithmeticFrame, Frame.initial_size, Fintype.card_unit, one_mul, zero_add] using
    Frame.step_size_le (Frame.initial id) (fun _ : Unit => allKeys k b) _ (fun _ => allKeys_size k b)

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchIncidenceCount

/-!
# Counting coefficients in a finite incidence algebra

To choose the weighted slices in §9.2, record one remainder exponent below
`r` for each of `h` roots. Each of these slots is a polynomial in the `h`
graph parameters. Monomials in the `h` roots and one graph coordinate form
a strictly larger vector space at the degree used below.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial BranchSpecialization

/-- Side radius of the box of source monomials in the dimension argument. -/
def radius (h r d : ℕ) := (max r 1 * ((h+1)*d+1))^h

/-- The extra source coordinate forces a strict dimension deficit even after
counting all `r^h` incidence slots. -/
theorem card_slots_lt (h r d : ℕ) :
    Fintype.card ((Fin h → Fin r) × BoundedMonomial (Fin h) ((h+1)*radius h r d*d)) <
      Fintype.card (Fin (h+1) → Fin (radius h r d+1)) := by
  let k := radius h r d
  have hcard : Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) ≤ ((h+1)*k*d+1)^h := by
    simpa using card_boundedMonomial_le (Fin h) ((h+1)*k*d)
  have hr : r ≤ max r 1 := le_max_left ..
  have hterm : (h+1)*k*d+1 ≤ ((h+1)*d+1)*(k+1) := by nlinarith
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]
  change r^h * Fintype.card (BoundedMonomial (Fin h) ((h+1)*k*d)) < (k+1)^(h+1)
  calc
    _ ≤ (max r 1)^h * (((h+1)*d+1)*(k+1))^h :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hr _) (hcard.trans (Nat.pow_le_pow_left hterm _))
    _ = k * (k+1)^h := by rw [mul_pow, ← mul_assoc, ← mul_pow]; rfl
    _ < (k+1)^(h+1) := by rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)

/-- A linear dependence for a table of polynomials, simultaneously in all
remainder slots. The weights are scalars in the ground field. -/
theorem exists_slot_relation {K : Type*} [Field K] (h r d : ℕ)
    (table : (Fin (h+1) → Fin (radius h r d+1)) →
      (Fin h → Fin r) → MvPolynomial (Fin h) K)
    (hdeg : ∀ i j, (table i j).totalDegree ≤ (h+1)*radius h r d*d) :
    ∃ c : (Fin (h+1) → Fin (radius h r d+1)) → K, (∃ i, c i ≠ 0) ∧
      ∀ j, ∑ i, c i • table i j = 0 := by
  classical
  let b := (h+1)*radius h r d*d
  let vector (i) (j : (Fin h → Fin r) × BoundedMonomial (Fin h) b) := (table i j.1).coeff j.2.val
  have hdep : ¬ LinearIndependent K vector := by
    intro hi
    exact (card_slots_lt h r d).not_ge (by simpa only [Module.finrank_pi] using hi.fintype_card_le_finrank)
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  refine ⟨c, ⟨i₀, hi₀⟩, ?_⟩
  intro j
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree ≤ b
  · simpa [vector, coeff_sum, coeff_smul, Finset.sum_apply] using congrFun hc (j, ⟨a, ha⟩)
  · have hzero (i) : (table i j).coeff a = 0 := by
      by_contra hne
      exact ha ((le_totalDegree (mem_support_iff.mpr hne)).trans (hdeg i j))
    simp [hzero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchRationalSubstitution

/-! # Common denominators and graph specialization in §9.2

A degree-`e` polynomial in rational chart coordinates with common denominator `u`
has numerator of degree at most `e d` over `u^e`, when all coordinate numerators and
`u` have degree at most `d`. The resulting bad-locus equation specializes to the
whole graph chart, including points where `u` vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I σ K : Type*} [Field K]

/-- The numerator after substituting chart coordinates with one common denominator
and clearing to a prescribed total degree. -/
noncomputable def clearedSubstitution (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) : MvPolynomial σ K :=
  ∑ a ∈ p.support, C (p.coeff a) * (a.prod fun i j => num i ^ j) * den ^ (e-a.degree)

/-- Uniform total-degree bound for a cleared chart numerator. -/
theorem clearedSubstitution_degree (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    {d e : ℕ} (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    (clearedSubstitution den num e p).totalDegree ≤ e*d := by
  classical
  apply totalDegree_finsetSum_le
  intro a ha
  apply (totalDegree_mul ..).trans
  have hnum : (a.prod fun i j => num i ^ j).totalDegree ≤ a.degree * d := calc
    _ ≤ ∑ i ∈ a.support, (num i ^ a i).totalDegree := totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ a.support, a i * d := Finset.sum_le_sum fun i _ =>
      (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ (hn i))
    _ = a.degree * d := (Finset.sum_mul ..).symm
  have hden := (totalDegree_pow den (e-a.degree)).trans (Nat.mul_le_mul_left _ hd)
  have hm := (totalDegree_mul (C (p.coeff a)) _).trans (by simpa using hnum)
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  exact (Nat.add_le_add hm hden).trans_eq (by rw [← Nat.add_mul, Nat.add_sub_of_le he])

/-- The cleared numerator evaluates to the original expression multiplied by the
specified denominator power. This identity needs no division. -/
theorem eval_clearedSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : σ → L) (g : I → L) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (hg : ∀ i, g i * aeval x den = aeval x (num i)) {e : ℕ}
    (p : MvPolynomial I K) (hp : p.totalDegree ≤ e) :
    aeval x (clearedSubstitution den num e p) = aeval g p * (aeval x den)^e := by
  classical
  conv_rhs => lhs; rw [p.as_sum, map_sum]
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, aeval_C, aeval_monomial, Finsupp.prod,
    map_prod, ← hg, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  change _ * (_ * (aeval x den)^a.degree) * (aeval x den)^(e-a.degree) = _ * _ * (aeval x den)^e
  have he : a.degree ≤ e := (le_totalDegree ha).trans hp
  rw [mul_assoc, mul_assoc, ← pow_add, Nat.add_sub_of_le he, mul_assoc]

/-- If a chart function vanishes, the corresponding target value lies on one nonzero
hypersurface of bounded degree. This holds on every point of the graph, since the identity
obtained over its generic parameter field belongs to the graph's defining kernel. -/
theorem rational_chart_bad_locus {L : Type*} [Infinite K] [Field L] [Algebra K L] {m d e : ℕ}
    (x : Fin m → L) (g : I → L) (den : MvPolynomial (Fin m) K) (num : I → MvPolynomial (Fin m) K)
    (hden : aeval x den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval x den = aeval x (num i))
    (δ : MvPolynomial I K) (ψ : Fin m → MvPolynomial I K) (hδ : aeval g δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ i, (ψ i).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*d+1) ∧
      ∃ q : MvPolynomial I K, aeval g (aeval ψ f - δ*q) = 0 := by
  let v : Fin (m+1) → MvPolynomial I K := Fin.cons δ ψ
  let N := fun i => clearedSubstitution den num e (v i)
  have hv (i) : (v i).totalDegree ≤ e := Fin.cases hδd hψd i
  have hn' (i) : (N i).totalDegree ≤ e*d := clearedSubstitution_degree den num hd hn _ (hv i)
  have hnD : (den^e).totalDegree ≤ e*d := (totalDegree_pow ..).trans (Nat.mul_le_mul_left _ hd)
  let p := fun i => aeval g (ψ i)
  have hfrac (i : Fin (m+1)) :
      (Fin.cons (aeval g δ) p : Fin (m+1) → L) i * aeval x (den^e) = aeval x (N i) := by
    rw [map_pow, eval_clearedSubstitution x g den num hg _ (hv i)]
    congr 1
    exact Fin.cases rfl (fun _ => rfl) i
  obtain ⟨f, hf, hfd, q, hq⟩ := rational_bad_locus x p (aeval g δ) hδ (den^e) N
    (by rw [map_pow]; exact pow_ne_zero _ hden) hnD hn' hfrac
  refine ⟨f, hf, hfd, aeval v q, ?_⟩
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval g) (aeval ψ),
    ← AlgHom.comp_apply (aeval g) (aeval v), comp_aeval, comp_aeval]
  have he : (fun i => aeval g (v i)) = Fin.cons (aeval g δ) p := by
    funext i
    exact Fin.cases rfl (fun _ => rfl) i
  rw [he]
  exact hq

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveGraphDimension

/-!
# The dimension of the projective parameter charts

The closed graph chart has the same rational function field as the original
parameter space. Dividing each homogeneous ratio by the zeroth ratio recovers
the original independent variables. Noether normalization then determines the
dimension of the graph chart and the height at each point of its deformation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- The graph chart parametrization over its scalar field. -/
noncomputable def graphChartAlgHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : MvPolynomial (Option σ ⊕ ι) K →ₐ[K] ParameterField σ K :=
  aeval (Sum.elim (fun j => homogeneousParameters σ K j / homogeneousParameters σ K k)
    (fun i => genericTable Y (X i)))

/-- The coordinate algebra map agrees with the chart equations used for the graph fiber. -/
theorem graphChartAlgHom_toRingHom {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) : (graphChartAlgHom Y k).toRingHom = graphChartMap Y k := by
  apply MvPolynomial.ringHom_ext
  · intro a
    change aeval _ (C a) = eval₂Hom _ _ (C a)
    rw [aeval_C, eval₂Hom_C, RingHom.comp_apply]
    change algebraMap K (ParameterField σ K) a = algebraMap _ _ (eval₂Hom C Y (C a))
    rw [eval₂Hom_C, IsScalarTower.algebraMap_apply K (MvPolynomial σ K) (ParameterField σ K)]
    rfl
  · intro i
    change aeval _ (X i) = eval₂Hom _ _ (X i)
    rw [aeval_X, eval₂Hom_X']

/-- The rational function field of the graph chart is the full parameter field. -/
theorem chart_fraction_field {σ ι K : Type*} [Field K] (Y : ι → MvPolynomial σ K)
    (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    IsFractionRing (graphChartAlgHom Y k).range (ParameterField σ K) := by
  let S := (graphChartAlgHom Y k).range
  let T := IntermediateField.adjoin K (S : Set (ParameterField σ K))
  let u := homogeneousParameters σ K
  have hratio (j : Option σ) : u j / u k ∈ T :=
    IntermediateField.subset_adjoin K _ ⟨X (.inl j), aeval_X _ _⟩
  have hX (i : σ) : algebraMap (MvPolynomial σ K) (ParameterField σ K) (X i) ∈ T := by
    have h := T.div_mem (hratio (some i)) (hratio none)
    change u (some i) / u k / (1 / u k) ∈ T at h
    rw [div_div_div_cancel_right₀ hk, div_one] at h
    exact h
  have hpoly (p : MvPolynomial σ K) : algebraMap _ (ParameterField σ K) p ∈ T := by
    induction p using MvPolynomial.induction_on with
    | C a => exact T.algebraMap_mem a
    | add p q hp hq => simpa only [map_add] using T.add_mem hp hq
    | mul_X p i hp => simpa only [map_mul] using T.mul_mem hp (hX i)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨p, q, _, he⟩ := IsFractionRing.div_surjective (MvPolynomial σ K) z
  have h : z ∈ T := he ▸ T.div_mem (hpoly p) (hpoly q)
  obtain ⟨x, hx, y, hy, eq⟩ := IntermediateField.mem_adjoin_iff_div.mp h
  rw [Algebra.adjoin_eq] at hx hy
  exact ⟨⟨x, hx⟩, ⟨y, hy⟩, eq⟩

/-- Each graph chart on a nonzero homogeneous parameter has dimension exactly
the number of independent parameters, regardless of the output dimension. -/
theorem chart_dimension {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0) :
    ringKrullDim (graphChartAlgHom Y k).range = Nat.card σ := by
  classical
  let S := (graphChartAlgHom Y k).range
  have : Algebra.FiniteType K S := .of_surjective (graphChartAlgHom Y k).rangeRestrict
    (graphChartAlgHom Y k).rangeRestrict_surjective
  obtain ⟨n, g, hinj, hint⟩ := exists_integral_inj_algHom_of_fg K S
  let R := MvPolynomial (Fin n) K
  let : Algebra R S := g.toRingHom.toAlgebra
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have : Algebra.IsIntegral R S := ⟨hint⟩
  have : IsScalarTower K R S := IsScalarTower.of_algebraMap_eq fun x => (g.commutes x).symm
  let L := ParameterField σ K
  have : IsFractionRing S L := chart_fraction_field Y k hk
  have : Algebra.IsAlgebraic S L := IsLocalization.isAlgebraic L (nonZeroDivisors S)
  have : Algebra.IsAlgebraic (MvPolynomial σ K) L :=
    IsLocalization.isAlgebraic L (nonZeroDivisors (MvPolynomial σ K))
  let := Fintype.ofFinite σ
  have hA : IsTranscendenceBasis K (algebraMap R S ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial (Fin n) K).algebraMap_comp
  have hB : IsTranscendenceBasis K (algebraMap S L ∘ algebraMap R S ∘ X) := hA.algebraMap_comp
  have hC : IsTranscendenceBasis K (algebraMap (MvPolynomial σ K) L ∘ X) :=
    (IsTranscendenceBasis.mvPolynomial σ K).algebraMap_comp
  have hcard := hB.lift_cardinalMk_eq hC
  have he : n = Nat.card σ := by simpa using hcard
  obtain ⟨m, hm, _⟩ := (⊥ : Ideal S).exists_le_maximal bot_ne_top
  exact (dimension_of_normalization m n g hinj hint).2.trans (congrArg _ he)

/-- The dimension requirement in the local height argument for (9.1) holds at
every closed point of the graph chart times the parameter line. -/
theorem chart_deformation_height {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal] :
    Ideal.height (R := Polynomial (graphChartAlgHom Y k).range) m = (Nat.card σ : ℕ∞) + 1 := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range :=
    .of_surjective (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : IsNoetherianRing (graphChartAlgHom Y k).range := Algebra.FiniteType.isNoetherianRing K _
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  have h := affineDomain_point_height (K := K) (A := Polynomial (graphChartAlgHom Y k).range) m
  rw [Polynomial.ringKrullDim_of_isNoetherianRing, chart_dimension Y k hk] at h
  exact_mod_cast h

/-- Coordinate ring of a prime component of an affine scheme. -/
abbrev ComponentRing {A : Type*} [CommRing A] (P : Ideal A) := A ⧸ P

/-- The deformed slices have a horizontal affine curve through the retained
isolated point on the actual graph chart. -/
theorem exists_chart_curve {σ ι K : Type*} [Field K] [Finite σ] [Finite ι]
    (Y : ι → MvPolynomial σ K) (k : Option σ) (hk : homogeneousParameters σ K k ≠ 0)
    (eqns : Finset (Polynomial (graphChartAlgHom Y k).range)) (count : eqns.card ≤ Nat.card σ)
    (m : Ideal (Polynomial (graphChartAlgHom Y k).range)) [m.IsMaximal]
    (isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes) :
    ∃ (P : Ideal (Polynomial (graphChartAlgHom Y k).range)),
      P ∈ (Ideal.span (eqns : Set _)).minimalPrimes ∧ P < m ∧
      ringKrullDim (ComponentRing (A := Polynomial (graphChartAlgHom Y k).range) P) = 1 ∧
      Function.Injective (Polynomial.aeval (R := K) (Ideal.Quotient.mk (R := Polynomial (graphChartAlgHom Y k).range) P Polynomial.X)) := by
  have : Algebra.FiniteType K (graphChartAlgHom Y k).range := .of_surjective
    (graphChartAlgHom Y k).rangeRestrict (graphChartAlgHom Y k).rangeRestrict_surjective
  have : Algebra.FiniteType K (Polynomial (graphChartAlgHom Y k).range) :=
    Algebra.FiniteType.trans (S := (graphChartAlgHom Y k).range) inferInstance inferInstance
  apply exists_affine_curve (K := K) (A := Polynomial (graphChartAlgHom Y k).range)
    eqns Polynomial.X m isolated
  rw [chart_deformation_height Y k hk]
  exact_mod_cast (Nat.lt_succ_of_le count)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCone

/-!
# Clearing a common denominator in a rational image

Adjoining one homogeneous coordinate turns a rational chart parametrization into a
polynomial parametrization of its affine cone. The equations used below involve only
one extra parameter, independently of the number of outputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- Homogenize an equation to its total degree in a new coordinate. -/
noncomputable def coneEquation {ι K : Type*} [Field K] (p : MvPolynomial ι K) :
    MvPolynomial (Option ι) K :=
  ∑ m ∈ p.support, X none ^ (p.totalDegree - m.sum (fun _ e => e)) *
    rename some (monomial m (p.coeff m))

/-- Homogenization recovers the equation on the affine chart over any extension field. -/
theorem eval_coneEquation {ι K L : Type*} [Field K] [Field L] (f : K →+* L)
    (p : MvPolynomial ι K) (a : L) (b : ι → L) (ha : a ≠ 0) :
    eval₂ f (fun j : Option ι => j.elim a b) (coneEquation p) =
      a ^ p.totalDegree * eval₂ f (fun i => b i / a) p := by
  classical
  conv_rhs => rhs; rw [p.as_sum]
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Option.elim, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, div_pow, Finset.prod_div_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  rw [← Nat.sub_add_cancel hm', pow_add]
  field_simp
  rw [Nat.add_sub_cancel]
  ring

/-- Scaling every homogeneous coordinate scales the value by the power of the
total degree, including at scale zero. -/
theorem eval_coneEquation_scale {ι K L : Type*} [Field K] [CommRing L] (f : K →+* L)
    (p : MvPolynomial ι K) (t : L) (x : Option ι → L) :
    eval₂ f (fun j => t * x j) (coneEquation p) =
      t ^ p.totalDegree * eval₂ f x (coneEquation p) := by
  classical
  simp only [coneEquation, eval₂_sum, eval₂_mul, eval₂_pow, eval₂_X, eval₂_rename,
    eval₂_monomial, Function.comp_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  simp only [Finsupp.prod, Finsupp.sum, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  have hm' := le_totalDegree hm
  change ∑ i ∈ m.support, m i ≤ p.totalDegree at hm'
  have e := congrArg (t ^ ·) (Nat.sub_add_cancel hm')
  rw [pow_add] at e
  rw [← e]
  ring

/-- Substituting polynomials of degree at most one cannot increase total degree. -/
theorem totalDegree_affine_substitution {ι κ K : Type*} [Field K]
    (p : MvPolynomial ι K) (u : ι → MvPolynomial κ K) (hu : ∀ i, (u i).totalDegree ≤ 1) :
    (aeval u p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => arg 1; rw [p.as_sum]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro m hm
  rw [aeval_monomial, algebraMap_eq, Finsupp.prod]
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C, zero_add]
  refine (totalDegree_finsetProd ..).trans ?_
  refine (Finset.sum_le_sum (fun i (_ : i ∈ m.support) => (totalDegree_pow ..).trans
    ((Nat.mul_le_mul_left (m i) (hu i)).trans_eq (Nat.mul_one _)))).trans ?_
  exact le_totalDegree hm

/-- A polynomial map from the affine cone with parameters `(s,x)`, sending these
parameters to `(s b(x), s a₁(x), …)`. -/
noncomputable def coneTable {ι K : Type*} [Field K] {h : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) : Option ι → MvPolynomial (Fin (h+1)) K :=
  fun i => X 0 * rename Fin.succ (i.elim b a)

/-- The cone chart has only one more parameter and its coordinate degrees rise by at most one. -/
theorem coneTable_degree {ι K : Type*} [Field K] {h d : ℕ} (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b.totalDegree ≤ d) (ha : ∀ i, (a i).totalDegree ≤ d)
    (i : Option ι) : (coneTable b a i).totalDegree ≤ d + 1 := by
  have hi : (i.elim b a).totalDegree ≤ d := by cases i <;> simp [*, Option.elim]
  exact (totalDegree_mul ..).trans (by
    rw [totalDegree_X]; have := (totalDegree_rename_le Fin.succ _).trans hi; omega)

/-- Substitution into the cone table followed by evaluation at `(s,x)` evaluates the
homogeneous output variables at their indicated values. -/
theorem eval_coneTable {ι K L : Type*} [Field K] [Field L] {h : ℕ} (f : K →+* L)
    (b : MvPolynomial (Fin h) K) (a : ι → MvPolynomial (Fin h) K)
    (p : MvPolynomial (Option ι) K) (s : L) (x : Fin h → L) :
    eval₂ f (Fin.cons s x) (aeval (coneTable b a) p) =
      eval₂ f (fun j => s * eval₂ f x (j.elim b a)) p := by
  have hom : (eval₂Hom f (Fin.cons s x)).comp (aeval (coneTable b a)).toRingHom =
      eval₂Hom f (fun j => s * eval₂ f x (j.elim b a)) := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp [RingHom.comp_apply]
    · intro j
      simp [RingHom.comp_apply, coneTable, eval₂_rename]
  exact RingHom.congr_fun hom p

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationBoundedClosure

/-!
# Specializing bounded-degree equations at a prime of controlled size

Lemma 9.1 uses one prime for every relation over the algebraic closure of the
residue field. The bound below depends on the parameter dimension and the degree
and height bounds of the coordinate map. It also avoids any prescribed nonzero
integer whose prime divisors are forbidden by the tensor identities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial
open scoped Matrix

/-- A bound on the binary exponent of the chosen prime. Here `h` is the number of
parameters, `d` bounds the coordinate degrees, `D` is the tested relation degree,
`b` bounds the binary logarithms of coefficient norms, and `e` bounds the
binary logarithm of the exclusion integer. -/
def primeExponent (h d D b e : ℕ) : ℕ :=
  let a := Nat.clog 2 (d * D + 1) * h
  2 * (a + Nat.clog 2 (a + b * D + e + 2)) + 1

/-- A characteristic-zero image-closure inclusion gives, at one prime avoiding the
exclusion, every relation up to the specified degree over every infinite field of that
characteristic. The target coordinate count does not enter the bound for the prime. -/
theorem exists_prime_preserving_bounded_equations {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d D b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d D b e ∧
      ¬ (p : ℤ) ∣ z ∧ ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
      ∀ q : MvPolynomial ι K, q.totalDegree ≤ D →
        (∀ y ∈ polynomialImage (fun i => map (Int.castRingHom K) (Y i)), eval y q = 0) →
        eval (Int.castRingHom K ∘ c) q = 0 := by
  let f : ℚ →+* E := Rat.castHom E
  have hf : f.comp (Int.castRingHom ℚ) = Int.castRingHom E := Subsingleton.elim _ _
  have hq (i : ι) : (map (Int.castRingHom ℚ) (Y i)).totalDegree ≤ d :=
    (Finset.sup_mono (support_map_subset _ _)).trans (hd i)
  have he : f ∘ (Int.castRingHom ℚ ∘ c) = Int.castRingHom E ∘ c := by
    funext i
    exact DFunLike.congr_fun hf (c i)
  have hrow := rowExpression_of_mem_imageClosure_extension f D
    (fun i => map (Int.castRingHom ℚ) (Y i)) hq (Int.castRingHom ℚ ∘ c)
    (by simpa only [he, map_map, hf] using hc)
  rw [relationMatrix_map, pointRow_map] at hrow
  have hspan : ((Int.castRingHom ℚ) ∘ pointRow c D) ∈ Submodule.span ℚ
      (Set.range ((relationMatrix Y d D).map (Int.castRingHom ℚ)).row) := by
    rw [← range_vecMulLinear]
    exact hrow
  obtain ⟨p, hp, hbound, hnot, hK⟩ :=
    Specialization.exists_bounded_rowSpan_prime (relationMatrix Y d D) (pointRow c D) z
      (Nat.clog 2 (d * D + 1) * Fintype.card σ) (b * D) e
      (relationMatrix_row_bound σ d D) (relationMatrix_entry_bound Y d D b hb) hz hzbound hspan
  refine ⟨p, hp, hbound, hnot, ?_⟩
  intro K _ _ _ q hdegree hvan
  have hr := hK K
  rw [← range_vecMulLinear] at hr
  apply vanishes_of_rowExpression (d := d) _ _ _ q hdegree hvan
  rw [relationMatrix_map, pointRow_map]
  exact hr

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinsEval

/-!
# Branch evaluation of the finite test space

The coordinate functions may vanish on the branch. Only the parameter has an inverse.
Restriction from the full Laurent exponent array to the mixed chart therefore discards
terms with a negative polynomial-coordinate exponent. Every Laurent array used in the
pins lies in the chart, where evaluation is multiplicative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox
open scoped BigOperators Classical

variable {σ E A : Type*} [CommSemiring E]

/-- The Laurent coefficient array is polynomial in all the non-parameter coordinates. -/
def chartSupported (f : Laurent σ E) : Prop := ∀ d ∈ f.coeff.support, ∀ i, 0 ≤ d (some i)

private theorem mixedIndex_injective : Function.Injective (mixedIndex (σ := σ)) := by
  intro e d h
  apply Prod.ext
  · funext i
    exact Int.ofNat_inj.mp (congrFun h (some i))
  · exact congrFun h none

/-- Retain exactly the coefficients indexed by the mixed chart monomials. -/
noncomputable def restrictChart : Laurent σ E →+ Mixed σ E :=
  AddMonoidAlgebra.comapDomainAddMonoidHom mixedIndex mixedIndex_injective

/-- Restriction is a left inverse to the embedding of the mixed chart. -/
theorem restrictChart_embed (f : Mixed σ E) : restrictChart (mixedToLaurent f) = f := by
  apply AddMonoidAlgebra.coeff_injective
  exact Finsupp.comapDomain_mapDomain mixedIndex mixedIndex_injective f.coeff

/-- Reembedding a chart-supported coefficient array recovers all of it. -/
theorem embed_restrictChart (f : Laurent σ E) (hf : chartSupported f) :
    mixedToLaurent (restrictChart f) = f := by
  apply AddMonoidAlgebra.mapDomain_comapDomain (hf := mixedIndex_injective)
  intro d hd
  refine ⟨(fun i => (d (some i)).toNat, d none), ?_⟩
  funext i
  cases i with
  | none => rfl
  | some i => exact Int.toNat_of_nonneg (hf d hd i)

/-- A single monomial with nonnegative polynomial coordinates belongs to the chart. -/
theorem chartSupported_single (d : Exponent σ) (a : E) (hd : ∀ i, 0 ≤ d (some i)) :
    chartSupported (AddMonoidAlgebra.single d a) := by
  intro e he
  have : e = d := Finset.mem_singleton.mp (Finsupp.support_single_subset he)
  rwa [this]

/-- The embedded chart has no negative exponents in its polynomial coordinates. -/
theorem chartSupported_embed (f : Mixed σ E) : chartSupported (mixedToLaurent f) := by
  intro d hd
  change d ∈ (f.coeff.mapDomain mixedIndex).support at hd
  obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hd)
  exact fun i => Int.natCast_nonneg (e.1 i)

variable [Fintype σ]

/-- The additive extension of mixed-chart evaluation to signed exponent arrays. -/
noncomputable def evaluate {F : Type*} [CommRing F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) : Laurent σ F →+ A :=
  (mixedEval φ x t).toAddMonoidHom.comp restrictChart

/-- Evaluation of an embedded chart polynomial is its ordinary mixed evaluation. -/
theorem evaluate_embed {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f : Mixed σ F) :
    evaluate φ x t (mixedToLaurent f) = mixedEval φ x t f := by
  change mixedEval φ x t (restrictChart (mixedToLaurent f)) = _
  rw [restrictChart_embed]

/-- The monomial value of the basis test, allowing a negative time exponent. -/
theorem evaluate_test {k F β : Type*} [Field k] [Field F] [Algebra k F] [CommRing A]
    (φ : F →+* A) (x : σ → A) (t : Aˣ) (B : Module.Basis β k F)
    {H : ℕ} (i : Index β σ H) :
    evaluate φ x t (test B i) = φ (B i.1) *
      ((↑(t ^ i.2.val none) : A) * ∏ s, x s ^ (i.2.val (some s)).toNat) := by
  let d : (σ → ℕ) × ℤ := (fun s => (i.2.val (some s)).toNat, i.2.val none)
  have hd : mixedIndex d = i.2.val := by
    funext j
    cases j with
    | none => rfl
    | some s => exact Int.toNat_of_nonneg (i.2.property.2 s).1
  change evaluate φ x t (AddMonoidAlgebra.single i.2.val (B i.1)) = _
  rw [← hd, ← mixedToLaurent_single, evaluate_embed, mixedEval_single]
  rfl

/-- The extended evaluation is multiplicative on the actual chart. -/
theorem evaluate_mul {F : Type*} [CommRing F] [CommRing A] (φ : F →+* A)
    (x : σ → A) (t : Aˣ) (f g : Laurent σ F) (hf : chartSupported f) (hg : chartSupported g) :
    evaluate φ x t (f * g) = evaluate φ x t f * evaluate φ x t g := by
  conv_lhs => rw [← embed_restrictChart f hf, ← embed_restrictChart g hg, ← map_mul]
  rw [evaluate_embed, map_mul]
  rfl

omit [Fintype σ] in
/-- The output of the box test extraction has nonnegative polynomial coordinates. -/
theorem chartSupported_extracted_test {ι F : Type*} [Fintype ι] [CommSemiring F]
    (L q : ℕ) (hq : 2 ≤ q) (g : ι → MvPolynomial (Option σ) F) (root : F →+* F)
    (b : F) (e : Exponent σ) (he : InBox (radius L (∑ i, (g i).totalDegree)) e) :
    chartSupported (extract q (by omega) root (AddMonoidAlgebra.single e b * equationProduct q g)) := by
  intro d hd i
  have hrow : d ∈ (rowPolynomial q (by omega) g root 1 b e 0).coeff.support := by
    change d ∈ ((1 : Laurent σ F) * extract q (by omega) root
      (AddMonoidAlgebra.single e b * equationProduct q g)).coeff.support
    simpa only [one_mul] using hd
  exact ((row_supported hq g root 1 b e 0 he rfl (fun _ => ⟨le_rfl, Int.natCast_nonneg _⟩)
    hrow).2 i).1

end ResiduePins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueOutputAtPlace

/-!
# Reading prime-field boundary coordinates in the completed place

A regular coordinate which differs from a prime-field scalar by a nonunit at
the selected place has exactly that scalar as its Laurent constant coefficient.
This converts the output condition of Proposition 9.2 to the hypotheses of
the polynomial specialization and pin lemmas.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open IsLocalRing HahnSeries MvPolynomial

variable {K : Type*} [Field K] (V : ValuationSubring K) [IsDiscreteValuationRing V]
  (p : ℕ) [Fact p.Prime] [CharP V p] [CharP (ResidueField V) p]
  [Finite (ResidueField V)] [Algebra (ZMod p) K] [Algebra (ZMod p) (ResidueField V)]
  (s : V) (hs : Irreducible s)

/-- Regularity and value of a coefficient on the branch, expressed directly in
the Laurent completion used by the pin tests. -/
theorem completed_prime_output {y : K} (z : ZMod p) (hy : y ∈ V)
    (hz : y - algebraMap (ZMod p) K z ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    0 ≤ (ρ y).order ∧ (ρ y).coeff 0 = algebraMap (ZMod p) (ResidueField V) z := by
  let φ : ZMod p →+* V := ZMod.castHom (by rfl) V
  have hK : V.subtype.comp φ = algebraMap (ZMod p) K := RingHom.ext_zmod _ _
  have hκ : (residue V).comp φ = algebraMap (ZMod p) (ResidueField V) := RingHom.ext_zmod _ _
  let b : V := ⟨y, hy⟩
  have hb : b - φ z ∈ maximalIdeal V := by
    apply V.coe_mem_nonunits_iff.mp
    change y - (V.subtype.comp φ) z ∈ V.nonunits
    rwa [hK]
  have hres := (residue_eq_zero_iff _).mpr hb
  rw [map_sub, sub_eq_zero] at hres
  have he : branchLaurentExpansion p s hs K y =
      ofPowerSeries ℤ (ResidueField V) (branchExpansion p s hs b) :=
    branchLaurentExpansion_regular p s hs K b
  dsimp only
  rw [he]
  refine ⟨ofPowerSeries_nonnegative _, ?_⟩
  have hcoeff := ofPowerSeries_apply_coeff (Γ := ℤ) (branchExpansion p s hs b) 0
  rw [coeff_zero_branchExpansion, hres] at hcoeff
  exact hcoeff.trans (RingHom.congr_fun hκ z)

/-- The same completion evaluates the integer parse table, including coefficients
with repeated variables. -/
theorem completed_table_outputs {σ ι : Type*} (x : σ → K)
    (Y : ι → MvPolynomial σ ℤ) (c : ι → ZMod p)
    (hy : ∀ i, eval₂ (Int.castRingHom K) x (Y i) ∈ V)
    (hc : ∀ i, eval₂ (Int.castRingHom K) x (Y i) - algebraMap (ZMod p) K (c i) ∈ V.nonunits) :
    let ρ := branchLaurentExpansion p s hs K
    ∀ i, let y := eval₂ (Int.castRingHom (LaurentSeries (ResidueField V))) (ρ ∘ x) (Y i)
         0 ≤ y.order ∧ y.coeff 0 = algebraMap (ZMod p) (ResidueField V) (c i) := by
  intro ρ i
  have h := completed_prime_output V p s hs (c i) (hy i) (hc i)
  change 0 ≤ (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).order ∧
    (ρ ((eval₂Hom (Int.castRingHom K) x) (Y i))).coeff 0 = _ at h
  rw [map_eval₂Hom, Subsingleton.elim (ρ.comp (Int.castRingHom K)) (Int.castRingHom _)] at h
  exact h

end Residue

end BorderVNP
end Computability
end OAI

end
