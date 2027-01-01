module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.Data.Nat.Log
public import OAI.Computability.BorderVNP.PlaneProof.S0001
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordsPacked

/-! # Fixed-width fields for the guessed preorder records of Lemma 2.3 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two tag bits and six unsigned words suffice for a parse record. The variable of a
terminal is a bit position paired with its selected Boolean value. -/
structure Fields where
  /-- True for a binary production, false for a terminal. -/
  binary : Bool
  /-- Grammar state of this node. -/
  parent : ℕ
  /-- Number of leaves in the subtree minus one. -/
  layer : ℕ
  /-- Number of leaves in the left subtree minus one, used only in a production. -/
  split : ℕ
  /-- State of the left child. -/
  left : ℕ
  /-- State of the right child. -/
  right : ℕ
  /-- Query position used only by a terminal. -/
  pos : ℕ
  /-- Requested bit at the query position. -/
  bit : Bool
  deriving DecidableEq

variable {m g n : ℕ}

/-- Canonical word fields for a table label, setting every unused field to zero. -/
def pack : GrammarLabel (Fin m × Bool) (Fin g) n → Fields
  | .inl (h, v, b) => ⟨false, h.val, 0, 0, 0, 0, v.val, b⟩
  | .inr ⟨d, h, k, i, j⟩ => ⟨true, h.val, d.val, k.val, i.val, j.val, 0, false⟩

/-- Decode a guessed record, rejecting out-of-range fields and nonzero padding. -/
def unpack (m g n : ℕ) (a : Fields) : Option (GrammarLabel (Fin m × Bool) (Fin g) n) :=
  if hh : a.parent < g then
    if a.binary then
      if h : a.layer < n ∧ a.split < a.layer ∧ a.left < g ∧ a.right < g ∧
          a.pos = 0 ∧ a.bit = false then
        some (.inr ⟨⟨a.layer, h.1⟩, ⟨a.parent, hh⟩, ⟨a.split, h.2.1⟩,
          ⟨a.left, h.2.2.1⟩, ⟨a.right, h.2.2.2.1⟩⟩)
      else none
    else
      if h : a.pos < m ∧ a.layer = 0 ∧ a.split = 0 ∧ a.left = 0 ∧ a.right = 0 then
        some (.inl (⟨a.parent, hh⟩, ⟨a.pos, h.1⟩, a.bit))
      else none
  else none

/-- Every table label survives its range and padding checks. -/
theorem unpack_pack (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    unpack m g n (pack t) = some t := by
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩ <;> simp [pack, unpack]

/-- Every accepted encoding is canonical, including fields that its record type does not use. -/
theorem pack_of_unpack {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    (ha : unpack m g n a = some t) : pack t = a := by
  cases a with
  | mk tag h d b i j v bit =>
    cases tag <;> simp only [unpack, Bool.false_eq_true, ↓reduceIte] at ha
    all_goals
      split at ha <;> try contradiction
      split at ha <;> try contradiction
      have he := Option.some.inj ha
      subst t
      simp_all [pack]

/-- The range-check accepts a record exactly when its words are those of the decoded label. -/
theorem unpack_eq_some_iff {a : Fields} {t : GrammarLabel (Fin m × Bool) (Fin g) n} :
    unpack m g n a = some t ↔ a = pack t :=
  ⟨fun h => (pack_of_unpack h).symm, fun h => h ▸ unpack_pack t⟩

/-- A common bit width for every numerical field of a preorder record. -/
def recordWidth (m g n : ℕ) : ℕ := Nat.clog 2 (max m (max g n) + 1)

/-- All six words of an accepted record fit in the advertised width. The two remaining
fields are single Boolean bits. -/
theorem fields_fit (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    let a := pack t
    let B := 2 ^ recordWidth m g n
    a.parent < B ∧ a.layer < B ∧ a.split < B ∧ a.left < B ∧ a.right < B ∧ a.pos < B := by
  have bound : max m (max g n) < 2 ^ recordWidth m g n :=
    Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  rcases t with ⟨h, v, b⟩ | ⟨d, h, k, i, j⟩
  · simp only [pack]
    have := h.isLt; have := v.isLt; omega
  · simp only [pack]
    have := h.isLt; have := d.isLt; have := k.isLt; have := i.isLt; have := j.isLt
    omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWordArithmetic

/-! # Binary address arithmetic for parse-table records

Words are most significant bit first. The carry expression for any one position reads
each lower position with constant overhead, even when the Boolean expressions are
compiled as trees. An overflowing sum or difference is computed modulo the word size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {w : ℕ}

/-- Unsigned numerical interpretation of a word of Boolean formulas. -/
def wordValue (z : σ → Bool) (a : Fin w → Expr σ) : ℕ := value (fun i => (a i).eval z)

private def xorBit (a b : Expr σ) : Expr σ := .and (.or a b) (.not (.and a b))

private def nextCarry (a b c : Expr σ) : Expr σ :=
  .or (.and a b) (.and (.or a b) c)

private theorem bitSum (z : σ → Bool) (a b c : Expr σ) :
    2 * ((nextCarry a b c).eval z).toNat + ((xorBit (xorBit a b) c).eval z).toNat =
      (a.eval z).toNat + (b.eval z).toNat + (c.eval z).toNat := by
  cases ha : a.eval z <;> cases hb : b.eval z <;> cases hc : c.eval z <;>
    simp [nextCarry, xorBit, StatementCircuit.Expr.eval, ha, hb, hc]

/-- Carry out of a pair of words with a specified initial carry. -/
def carryWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Expr σ
  | 0, _, _ => .const cin
  | _+1, a, b => nextCarry (a 0) (b 0) (carryWord cin (fun i => a i.succ) (fun i => b i.succ))

/-- The low bits of a sum with a specified carry into the least significant bit. -/
def sumWord (cin : Bool) : {w : ℕ} → (Fin w → Expr σ) → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _, _ => fun i => i.elim0
  | _+1, a, b =>
    let atail := fun i => a i.succ
    let btail := fun i => b i.succ
    Fin.cons (xorBit (xorBit (a 0) (b 0)) (carryWord cin atail btail))
      (sumWord cin atail btail)

/-- Including the carry bit gives the exact sum of the two input values. -/
theorem sumWord_value_carry (z : σ → Bool) (cin : Bool) (a b : Fin w → Expr σ) :
    ((carryWord cin a b).eval z).toNat * 2^w + wordValue z (sumWord cin a b) =
      wordValue z a + wordValue z b + cin.toNat := by
  induction w with
  | zero => simp [carryWord, wordValue, value, StatementCircuit.Expr.eval]
  | succ w ih =>
    let atail := fun (i : Fin w) => a i.succ
    let btail := fun (i : Fin w) => b i.succ
    let c := carryWord cin atail btail
    have ht := ih atail btail
    change ((nextCarry (a 0) (b 0) c).eval z).toNat * 2^(w+1) +
      (((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat * 2^w +
        wordValue z (sumWord cin atail btail)) =
      ((a 0).eval z).toNat * 2^w + wordValue z atail +
        (((b 0).eval z).toNat * 2^w + wordValue z btail) + cin.toNat
    calc
      _ = (2 * ((nextCarry (a 0) (b 0) c).eval z).toNat +
        ((xorBit (xorBit (a 0) (b 0)) c).eval z).toNat) * 2^w +
          wordValue z (sumWord cin atail btail) := by rw [pow_succ]; ring
      _ = ((a 0).eval z).toNat * 2^w + ((b 0).eval z).toNat * 2^w +
          ((c.eval z).toNat * 2^w + wordValue z (sumWord cin atail btail)) := by
        rw [bitSum]
        ring
      _ = _ := by dsimp only [c]; rw [ht]; ring

/-- Addition of two unsigned binary records. -/
def addWord (a b : Fin w → Expr σ) : Fin w → Expr σ := sumWord false a b

/-- The value of a sum when it fits in the record width. -/
theorem addWord_value (z : σ → Bool) (a b : Fin w → Expr σ)
    (h : wordValue z a + wordValue z b < 2^w) :
    wordValue z (addWord a b) = wordValue z a + wordValue z b := by
  have hsum := sumWord_value_carry z false a b
  cases hc : (carryWord false a b).eval z <;> simp [hc, addWord] at hsum ⊢ <;> omega

/-- Unsigned subtraction in two's complement, including the final carry into the low bit. -/
def subWord (a b : Fin w → Expr σ) : Fin w → Expr σ :=
  sumWord true a (fun i => .not (b i))

private theorem complement_value (z : σ → Bool) (a : Fin w → Expr σ) :
    wordValue z (fun i => StatementCircuit.Expr.not (a i)) + wordValue z a + 1 = 2^w := by
  induction w with
  | zero => simp [wordValue, value]
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    cases h : (a 0).eval z <;>
      simp only [wordValue, value, StatementCircuit.Expr.eval, h, Bool.not_true, Bool.not_false,
        Bool.toNat_true, Bool.toNat_false, one_mul, zero_mul, zero_add, pow_succ] at ht ⊢ <;> omega

/-- Exact value of subtraction for a non-underflowing pair of unsigned operands. -/
theorem subWord_value (z : σ → Bool) (a b : Fin w → Expr σ) (h : wordValue z b ≤ wordValue z a) :
    wordValue z (subWord a b) = wordValue z a - wordValue z b := by
  let neg := fun i => StatementCircuit.Expr.not (b i)
  have hc := complement_value z b
  have hs := sumWord_value_carry z true a neg
  have hl := value_lt (fun i => ((sumWord true a neg) i).eval z)
  change wordValue z (sumWord true a neg) < 2^w at hl
  change wordValue z neg + wordValue z b + 1 = 2^w at hc
  change wordValue z (sumWord true a neg) = _
  cases he : (carryWord true a neg).eval z <;> simp only [he, Bool.toNat_false, Bool.toNat_true,
    zero_mul, one_mul, zero_add] at hs <;> omega

/-- Increment an unsigned record using one carry into an all-zero second operand. -/
def incWord (a : Fin w → Expr σ) : Fin w → Expr σ := sumWord true a (fun _ => .const false)

private theorem zero_value (z : σ → Bool) : wordValue z (fun _ : Fin w => .const false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simpa [wordValue, value, StatementCircuit.Expr.eval] using ih

/-- Increment computes successor whenever the result fits. -/
theorem incWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : wordValue z a + 1 < 2^w) :
    wordValue z (incWord a) = wordValue z a + 1 := by
  have hs := sumWord_value_carry z true a (fun _ => .const false)
  rw [zero_value] at hs
  cases he : (carryWord true a (fun _ => .const false)).eval z <;>
    simp only [he, Bool.toNat_false, Bool.toNat_true, zero_mul, one_mul, zero_add, add_zero] at hs
  all_goals dsimp only [incWord]; omega

private def firstBit : {w : ℕ} → (Fin w → Expr σ) → Expr σ
  | 0, _ => .const false
  | _+1, a => a 0

/-- Shift left by one. This is just rewiring followed by a zero in the low position. -/
def doubleWord : {w : ℕ} → (Fin w → Expr σ) → Fin w → Expr σ
  | 0, _ => fun i => i.elim0
  | _+1, a =>
    let tail := fun i => a i.succ
    Fin.cons (firstBit tail) (doubleWord tail)

private theorem double_value_carry (z : σ → Bool) (a : Fin w → Expr σ) :
    ((firstBit a).eval z).toNat * 2^w + wordValue z (doubleWord a) = 2 * wordValue z a := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have ht := ih (fun i => a i.succ)
    change ((a 0).eval z).toNat * 2^(w+1) + (((firstBit (fun i => a i.succ)).eval z).toNat * 2^w +
      wordValue z (doubleWord fun i => a i.succ)) =
      2 * (((a 0).eval z).toNat * 2^w + wordValue z (fun i => a i.succ))
    rw [ht, pow_succ]
    ring

/-- Doubling is exact when its high bit stays within the word. -/
theorem doubleWord_value (z : σ → Bool) (a : Fin w → Expr σ) (h : 2 * wordValue z a < 2^w) :
    wordValue z (doubleWord a) = 2 * wordValue z a := by
  have hd := double_value_carry z a
  cases he : (firstBit a).eval z <;> simp [he] at hd <;> omega

/-- The carry grows linearly with the word width when each input bit has bounded cost. -/
theorem carryWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) :
    (carryWord cin a b).size ≤ 1 + (4*D+4)*w := by
  induction w with
  | zero => simp [carryWord, StatementCircuit.Expr.size]
  | succ w ih =>
    have ht := ih (fun i => a i.succ) (fun i => b i.succ) (fun i => ha i.succ) (fun i => hb i.succ)
    have := ha 0
    have := hb 0
    simp only [carryWord, nextCarry, StatementCircuit.Expr.size, Nat.mul_succ]
    omega

/-- Each output bit has linear expression cost in the width. -/
theorem sumWord_size_le (cin : Bool) (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (sumWord cin a b i).size ≤ (8*D+8)*w + 8*D + 14 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · have ht := carryWord_size_le cin (fun i => a i.succ) (fun i => b i.succ) D
        (fun i => ha i.succ) (fun i => hb i.succ)
      have := ha 0
      have := hb 0
      simp only [sumWord, Fin.cons_zero, xorBit, StatementCircuit.Expr.size, Nat.mul_succ]
      nlinarith
    · have ht := ih (fun i => a i.succ) (fun i => b i.succ)
        (fun i => ha i.succ) (fun i => hb i.succ) j
      simp only [sumWord, Fin.cons_succ, Nat.mul_succ]
      omega

/-- Subtraction's complement costs one extra NOT per input-bit occurrence. -/
theorem subWord_size_le (a b : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (hb : ∀ i, (b i).size ≤ D) (i : Fin w) :
    (subWord a b i).size ≤ (8*(D+1)+8)*w + 8*(D+1) + 14 :=
  sumWord_size_le true a (fun j => .not (b j)) (D+1) (fun j => (ha j).trans (Nat.le_succ _))
    (fun j => Nat.succ_le_succ (hb j)) i

/-- Shifting only selects existing input bits or a single zero constant. -/
theorem doubleWord_size_le (a : Fin w → Expr σ) (D : ℕ)
    (ha : ∀ i, (a i).size ≤ D) (i : Fin w) : (doubleWord a i).size ≤ max D 1 := by
  induction w with
  | zero => exact i.elim0
  | succ w ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp only [doubleWord, Fin.cons_zero]
      cases w with
      | zero => exact Nat.le_max_right _ _
      | succ w => exact (ha (Fin.succ 0)).trans (Nat.le_max_left _ _)
    · simpa only [doubleWord, Fin.cons_succ] using ih (fun i => a i.succ) (fun i => ha i.succ) j

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteOutput

/-!
# The finite-field universal path tensor of §2.2

Fix a numbering of a finite field. Its output code marks exactly one of the first
`card F` work-tape cells at and to the right of the halting head. A binary one marks
a cell. Blanks and binary zeros leave it unmarked. Invalid codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FPath

open VPVNP.UniversalMachine

variable (F : Type*) [Field F] [Fintype F]

/-- The fixed field code places a one in the numbered position of the element. -/
noncomputable def code (a : F) (i : Fin (Fintype.card F)) : Bool :=
  decide (i = Fintype.equivFin F a)

omit [Field F] in
/-- Distinct field elements receive distinct output words. -/
theorem code_injective : Function.Injective (code F) := by
  intro a b h
  have he := congrFun h (Fintype.equivFin F a)
  simpa [code] using he

/-- Decode a valid field output, assigning zero to every malformed word. -/
noncomputable def decodeWord (bits : Fin (Fintype.card F) → Bool) : F := by
  classical
  exact if h : ∃ a, code F a = bits then h.choose else 0

/-- Every field element is available as a path output. -/
theorem decodeWord_code (a : F) : decodeWord F (code F a) = a := by
  classical
  unfold decodeWord
  split
  next h => exact code_injective F h.choose_spec
  next h => exact (h ⟨a, rfl⟩).elim

/-- Read the field output only on an accepting halt. -/
noncomputable def output {e : ℕ} (c : Config e) : F :=
  if c.state.val = 1 then
    decodeWord F fun i => decide ((c.secondTape.right₀.nth i.val).val = 2)
  else 0

/-- Run a decoded literal program with exactly one padding bit per clock tick. -/
noncomputable def witness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : F :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => output F ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The universal field-valued tensor, with addition in the output field. -/
noncomputable def U {n : ℕ} (x : Fin n → Bool) : F :=
  ∑ w, witness F x w

/-- The number of padded words of weight `v`, before reduction in the field. -/
noncomputable def count {n : ℕ} (x : Fin n → Bool) (v : F) : ℕ := by
  classical
  exact (Finset.univ.filter (fun w => witness F x w = v)).card

/-- Grouping paths by their field output recovers the universal tensor value. -/
theorem U_eq_count_smul {n : ℕ} (x : Fin n → Bool) :
    U F x = ∑ v : F, count F x v • v := by
  classical
  unfold U count
  rw [← Finset.sum_fiberwise_of_maps_to
    (show ∀ w ∈ Finset.univ, witness F x w ∈ (Finset.univ : Finset F)
      from fun _ _ => Finset.mem_univ _) (fun w => witness F x w)]
  apply Finset.sum_congr rfl
  intro v _
  rw [← Finset.sum_const]
  exact Finset.sum_congr rfl fun w hw => (Finset.mem_filter.mp hw).2

/-- Recursive field sum over the leaves of the actual bounded binary path tree. -/
noncomputable def paths (p : Program) : ℕ → Config p.extra → F
  | 0, c => output F c
  | t + 1, c =>
    if c.state.val = 1 then output F c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => paths p t (advance c a)
      | .two a b => paths p t (advance c a) + paths p t (advance c b)

private theorem paths_halt (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 1) :
    paths F p t c = output F c := by cases t <;> simp [paths, h]

private theorem paths_reject (p : Program) (t : ℕ) (c : Config p.extra) (h : c.state.val = 0) :
    paths F p t c = 0 := by cases t <;> simp [paths, output, h]

private theorem paths_step (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p (t + 1) c = paths F p t (choiceStep p c false) + paths F p t (choiceStep p c true) := by
  have hbad := paths_reject F p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [paths, choiceStep, ha, hbad, paths_halt F p t c ha]
  by_cases hr : c.state.val = 0
  · simp [paths, choiceStep, hr, paths_reject F p t c hr]
  cases h : branches p c <;> simp [paths, choiceStep, ha, hr, h, hbad]

/-- Early halts contribute exactly once to the field sum, with unused choice bits zero. -/
theorem paths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    paths F p t c = ∑ w : Fin t → Bool, output F ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [paths]
  | succ t ih =>
    rw [paths_step, ih, ih, ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- The witness definition is the finite-field sum over the decoded machine's paths. -/
theorem U_eq_paths {n : ℕ} (x : Fin n → Bool) :
    U F x = (decode (List.ofFn x)).elim 0 (fun p => paths F p (n ^ 100) (initial p (List.ofFn x))) := by
  cases h : decode (List.ofFn x) <;> simp [U, witness, h, paths_eq_sum]

end FPath

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingParallel

/-!
# Parallel products of placed networks

The indexed disjoint union of networks contracts to their ordinary tensor
product on separate external ports. Its length is the sum of the lengths of
the constituents. Multiplication by a scalar changes only one local table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators
variable {D : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- Disjoint union of the sites, cables and external slots of the factors. -/
def parallel (N : I → Network D P bits) : Network D (I × P) (fun ip => bits ip.2) where
  Site := Σ i, (N i).Site
  Edge := Σ i, (N i).Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := ⟨e.1, (N e.1).src e.2⟩
  dst e := ⟨e.1, (N e.1).dst e.2⟩
  width e := (N e.1).width e.2
  attach ip := ⟨ip.1, (N ip.1).attach ip.2⟩
  position v := (N v.1).position v.2
  in_ball v := (N v.1).in_ball v.2

/-- Each constituent reads its own tagged cables and ports in the union. -/
def parallelTables (N : I → Network D P bits) (T : ∀ i, (N i).Tables K) :
    (parallel N).Tables K := fun v a x =>
  T v.1 v.2 (fun e => a ⟨⟨v.1, e.val⟩, e.property.imp
    (congrArg (Sigma.mk v.1)) (congrArg (Sigma.mk v.1))⟩)
    (fun p => x ⟨(v.1, p.val), congrArg (Sigma.mk v.1) p.property⟩)

/-- Independent tensor contraction is multiplication on disjoint external slots. -/
theorem parallel_value (N : I → Network D P bits) (T : ∀ i, (N i).Tables K)
    (x : Ports (fun ip : I × P => bits ip.2)) :
    (parallel N).value (parallelTables N T) x = ∏ i, (N i).value (T i) (fun p => x (i,p)) := by
  classical
  let e : (parallel N).Assignment ≃ (∀ i, (N i).Assignment) := Equiv.piCurry fun i (b : (N i).Edge) => Fin ((N i).width b) → Bool
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv e
  intro a
  apply Fintype.prod_sigma

/-- Length is additive under independent parallel use of the cables. -/
theorem parallel_cost (N : I → Network D P bits) : (parallel N).cost = ∑ i, (N i).cost :=
  Fintype.sum_sigma _

/-- Parallel factors retain the locations of their external slots. -/
theorem parallel_placedAt (N : I → Network D P bits) {p : P → EuclideanSpace ℝ (Fin D)}
    (hp : ∀ i, (N i).PlacedAt p) : (parallel N).PlacedAt (fun ip => p ip.2) := fun ip =>
  hp ip.1 ip.2

/-- Put the scalar at one local site without changing any cable. -/
noncomputable def scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K) :
    N.Tables K := by
  classical
  exact fun u a x => (if u = v then c else 1) * T u a x

/-- Scaling a single local table multiplies the whole tensor by that scalar. -/
theorem value_scaleTable (N : Network D P bits) (v : N.Site) (c : K) (T : N.Tables K)
    (x : Ports bits) : N.value (N.scaleTable v c T) x = c * N.value T x := by
  classical
  simp only [value, read, scaleTable, Finset.prod_mul_distrib, Finset.mul_sum]
  simp

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkSew

/-!
# Replacing subnetworks with arbitrary exterior factors

The cables between a subnetwork and its exterior become ordinary shared edges
when the two are sewn together. Every external index of the subnetwork is summed
once, even if several ports are attached at the same site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {I : Type} [Fintype I] {free : P → ℕ} {join : I → ℕ}

/-- Attach a network with ports `I` to the corresponding ports in an exterior
network. Every join gets its own shared cable, retaining both attachment sites. -/
def sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    Network D P free where
  Site := O.Site ⊕ G.Site
  Edge := I ⊕ (O.Edge ⊕ G.Edge)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Sum.elim (fun i => .inl (O.attach (.inr i))) <|
    Sum.elim (fun e => .inl (O.src e)) (fun e => .inr (G.src e))
  dst := Sum.elim (fun i => .inr (G.attach i)) <|
    Sum.elim (fun e => .inl (O.dst e)) (fun e => .inr (G.dst e))
  width := Sum.elim join (Sum.elim O.width G.width)
  attach p := .inl (O.attach (.inl p))
  position := Sum.elim O.position G.position
  in_ball := by rintro (v | v); exact O.in_ball v; exact G.in_ball v

/-- Combine the free indices of the exterior with the common joined indices. -/
def joinedPorts (x : Ports free) (s : Ports join) : Ports (Sum.elim free join)
  | .inl p => x p
  | .inr i => s i

variable {R : Type*} [CommSemiring R]

/-- Transport each local table to the sewn network by reading a joined port
from the shared cable at the appropriate endpoint. -/
def sewTables (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) : (O.sew G).Tables R := by
  intro v a x
  cases v with
  | inl v =>
    apply outer v
    · intro e
      exact a ⟨.inr (.inl e.val), e.property.imp (congrArg Sum.inl) (congrArg Sum.inl)⟩
    · rintro ⟨p | i, hp⟩
      · exact x ⟨p, congrArg Sum.inl hp⟩
      · exact a ⟨.inl i, Or.inl (congrArg Sum.inl hp)⟩
  | inr v =>
    apply inner v
    · intro e
      exact a ⟨.inr (.inr e.val), e.property.imp (congrArg Sum.inr) (congrArg Sum.inr)⟩
    · intro i
      exact a ⟨.inl i.val, Or.inr (congrArg Sum.inr i.property)⟩

private def assignSplit (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).Assignment ≃ Ports join × (O.Assignment × G.Assignment) :=
  (Equiv.sumPiEquivProdPi _).trans <| Equiv.prodCongr (Equiv.refl _) (Equiv.sumPiEquivProdPi _)

/-- The contraction of the actual glued network factors into the two
subcontractions conditional on a single assignment to all joined ports. -/
theorem value_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join)
    (outer : O.Tables R) (inner : G.Tables R) (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ s : Ports join, O.value outer (joinedPorts x s) * G.value inner s := by
  classical
  let block := fun (z : Ports join × (O.Assignment × G.Assignment)) =>
    (∏ v, O.read outer z.2.1 (joinedPorts x z.1) v) * ∏ v, G.read inner z.2.2 z.1 v
  calc
    _ = ∑ z, block z := by
      apply Fintype.sum_equiv (assignSplit O G) _ _
      intro a
      change (∏ v : O.Site ⊕ G.Site, (O.sew G).read (O.sewTables G outer inner) a x v) = _
      refine (Fintype.prod_sum_type (fun v : O.Site ⊕ G.Site =>
        (O.sew G).read (O.sewTables G outer inner) a x v)).trans ?_
      congr 1
      · apply Finset.prod_congr rfl
        intro v _
        apply congrArg (outer v _)
        funext p
        rcases p with ⟨p | i, h⟩ <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro s _
      rw [Fintype.sum_prod_type]
      simp only [block, Network.value, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]

/-- Substituting a finite sum of profile tensors under arbitrary external
connections is exact on every remaining free input. -/
theorem value_sew_sum {J : Type*} [Fintype J]
    (O : Network D (P ⊕ I) (Sum.elim free join)) (outer : O.Tables R)
    (G : Network D I join) (inner : G.Tables R)
    (profile : J → Network D I join) (table : ∀ j, (profile j).Tables R)
    (hid : ∀ s, G.value inner s = ∑ j, (profile j).value (table j) s)
    (x : Ports free) :
    (O.sew G).value (O.sewTables G outer inner) x =
      ∑ j, (O.sew (profile j)).value (O.sewTables (profile j) outer (table j)) x := by
  classical
  simp only [value_sew, hid, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Cable cost is additive under attachment, including the widths and
distances of the hooks at the matching ports. -/
theorem cost_sew (O : Network D (P ⊕ I) (Sum.elim free join)) (G : Network D I join) :
    (O.sew G).cost = (∑ i, (join i : ℝ) *
      dist (O.position (O.attach (.inr i))) (G.position (G.attach i))) + (O.cost + G.cost) := by
  unfold Network.cost
  change (∑ e : I ⊕ (O.Edge ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  rfl

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCells

/-! # Contracting site boxes on a public grid

Proposition 7.2 retains every connection inside one cell in its private box. The only cable
records visible at other cells are the original edges joining distinct cells. This construction
realizes that operation for arbitrary bit widths and over any commutative semiring.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell)
variable (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Cross-cell cables have both of their ends in the public directory. -/
abbrev CrossingEdge := {e : N.Edge // cell (N.src e) ≠ cell (N.dst e)}

/-- A private cable lives in exactly one local box. -/
abbrev InsideEdge (c : Cell) := {e : N.Edge // cell (N.src e) = c ∧ cell (N.dst e) = c}

/-- Replace the fine sites by their cells, leaving just cross-cell cables exposed. -/
abbrev cellNetwork : Network D P bits where
  Site := Cell
  Edge := N.CrossingEdge cell
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := cell (N.src e.val)
  dst e := cell (N.dst e.val)
  width e := N.width e.val
  attach p := cell (N.attach p)
  position c := (position c).val
  in_ball c := (position c).property

/-- The bit assignments private to a particular cell. -/
abbrev InsideAssignment (c : Cell) := ∀ e : N.InsideEdge cell c, Fin (N.width e.val) → Bool

omit [Fintype Cell] [DecidableEq Cell] in
private theorem bothEnds {v : N.Site} {e : N.Edge} (c : Cell) (hv : cell v = c)
    (he : N.src e = v ∨ N.dst e = v) (same : cell (N.src e) = cell (N.dst e)) :
    cell (N.src e) = c ∧ cell (N.dst e) = c := by
  cases he with
  | inl h => exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  | inr h => exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

variable {R : Type*} [CommSemiring R]

/-- Inside a cell, sum all its private cable words once and read all exposed words at their
public endpoints. Only the tables of the fine vertices lying in this cell are used. -/
noncomputable def cellTables (table : N.Tables R) : (N.cellNetwork cell position).Tables R :=
  fun c boundary x =>
    ∑ localBits : N.InsideAssignment cell c,
    ∏ v : {v : N.Site // cell v = c},
      table v.val (fun e =>
        if same : cell (N.src e.val) = cell (N.dst e.val) then
          localBits ⟨e.val, N.bothEnds cell c v.property e.property same⟩
        else
          boundary ⟨⟨e.val, same⟩, by
            rcases e.property with h | h
            · exact Or.inl ((congrArg cell h).trans v.property)
            · exact Or.inr ((congrArg cell h).trans v.property)⟩)
        (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

/-- Assignments on the wires that remain exposed in the cell network. -/
abbrev CrossingAssignment := ∀ e : N.CrossingEdge cell, Fin (N.width e.val) → Bool

/-- Splitting all cable assignments into the public cables and the private cables of each
cell is a bijection, including loops and zero-width cables. -/
noncomputable def cellAssignmentEquiv :
    N.Assignment ≃ N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c) where
  toFun a := (fun e => a e.val, fun _ e => a e.val)
  invFun pair e :=
    if h : cell (N.src e) = cell (N.dst e) then pair.2 _ ⟨e, rfl, h.symm⟩ else pair.1 ⟨e,h⟩
  left_inv a := by
    funext e
    dsimp only
    split <;> rfl
  right_inv pair := by
    apply Prod.ext
    · funext e; simp only [dite_eq_right e.property]
    · funext c e
      have he := e.property.1.trans e.property.2.symm
      dsimp only
      rw [dite_eq_left he]
      obtain ⟨e, hsrc, hdst⟩ := e
      subst c
      rfl

private theorem univ_same {α : Type*} (f g : Fintype α) :
    @Finset.univ α f = @Finset.univ α g := congrArg (@Finset.univ α) (Subsingleton.elim f g)

omit [Fintype Cell] [DecidableEq Cell] in
private theorem read_private_eq (localBits : ∀ c, N.InsideAssignment cell c)
    (edge : N.Edge) {c d : Cell} (h : c = d)
    (hc : cell (N.src edge) = c ∧ cell (N.dst edge) = c)
    (hd : cell (N.src edge) = d ∧ cell (N.dst edge) = d) :
    localBits c ⟨edge, hc⟩ = localBits d ⟨edge, hd⟩ := by subst d; rfl

set_option maxHeartbeats 1000000 in
/-- Grouping the actual local tensors by cells leaves the entire contraction equal for each
setting of its external ports, including when the entries are polynomials in parameters. -/
theorem value_cellNetwork (table : N.Tables R) (x : Ports bits) :
    (N.cellNetwork cell position).value (N.cellTables cell position table) x = N.value table x := by
  classical
  symm
  let e := N.cellAssignmentEquiv cell
  let block (pair : N.CrossingAssignment cell × (∀ c, N.InsideAssignment cell c)) :=
    ∏ c : Cell, ∏ v : {v : N.Site // cell v = c}, N.read table (e.symm pair) x v.val
  calc
    _ = ∑ pair, block pair := by
      apply Fintype.sum_equiv e
      intro a
      simp only [block, Equiv.symm_apply_apply]
      exact (Fintype.prod_fiberwise cell (fun v => N.read table a x v)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      unfold value
      apply Finset.sum_congr
      · exact univ_same _ _
      intro boundary _
      dsimp only [read, cellTables]
      rw [Fintype.prod_sum]
      apply Finset.sum_congr
      · exact univ_same _ _
      intro localBits _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro c _
      apply Finset.prod_congr
      · exact univ_same _ _
      intro v _
      apply congrArg (fun s => table v.val s (fun p => x p.val))
      funext j
      by_cases hj : cell (N.src j.val) = cell (N.dst j.val)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_left hj, dite_eq_left hj]
        exact N.read_private_eq cell localBits j.val (N.bothEnds cell c v.property j.property hj).1
          ⟨rfl, hj.symm⟩ (N.bothEnds cell c v.property j.property hj)
      · dsimp only [e, cellAssignmentEquiv, Equiv.coe_fn_symm_mk]
        rw [dite_eq_right hj, dite_eq_right hj]

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingProfileNetwork

/-!
# The fixed profile network

A selector cable runs from the origin to every terminal. Each terminal
sends the selected external blocks to the banks on zero-length cables.
The remaining cables are copies of the term cables, scaled by the term's
histogram entry. Sites, edge endpoints and positions are independent of
the word length and histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A D j : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- Split a concatenation of equally long bit strings into its consecutive blocks. -/
def blocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Bool) where
  toFun x i q := x (finProdFinEquiv (i, q))
  invFun y k := y (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
  left_inv x := by funext k; exact congrArg x (finProdFinEquiv.apply_symm_apply k)
  right_inv y := by funext i q; simp

/-- Unpack a whole word of binary selectors into `j` fixed-width codes. -/
def spokeBlocks {b n : ℕ} : (Fin (n * b) → Bool) ≃ (Fin n → Fin b → Fin 2) where
  toFun x i q := finTwoEquiv.symm (blocks x i q)
  invFun y := blocks.symm (fun i q => finTwoEquiv (y i q))
  left_inv x := by simp
  right_inv y := by simp

/-- External input for the `i`-th copy. -/
def externalBlock (x : Ports (fun p => j * bits p)) (i : Fin j) : Ports bits :=
  fun u => blocks (x u) i

variable (N : Fin A → Network D P bits)
variable (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)

/-- Physical layout of the histogram network. Only cable widths and the
external bundle size depend on the number of copies and histogram. -/
def network (j : ℕ) (p : Fin A → ℕ) : Network D P (fun u => j * bits u) where
  Site := Unit ⊕ P ⊕ (Σ a, (N a).Site)
  Edge := P ⊕ ((Fin A × P) ⊕ (Σ a, (N a).Edge))
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src
    | .inl _ => .inl ()
    | .inr (.inl (_, u)) => .inr (.inl u)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).src e⟩)
  dst
    | .inl u => .inr (.inl u)
    | .inr (.inl (a, u)) => .inr (.inr ⟨a, (N a).attach u⟩)
    | .inr (.inr ⟨a, e⟩) => .inr (.inr ⟨a, (N a).dst e⟩)
  width
    | .inl _ => j * Nat.clog 2 A
    | .inr (.inl (a, u)) => p a * bits u
    | .inr (.inr ⟨a, e⟩) => p a * (N a).width e
  attach u := .inr (.inl u)
  position
    | .inl () => 0
    | .inr (.inl u) => place u
    | .inr (.inr ⟨a, v⟩) => (N a).position v
  in_ball
    | .inl () => by simp
    | .inr (.inl u) => hball u
    | .inr (.inr ⟨a, v⟩) => (N a).in_ball v

/-- All external ports occupy their prescribed locations. -/
theorem network_placedAt (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).PlacedAt place := fun _ => rfl

/-- Exact cost of the physical profile network, including the selector
spokes. The feeder cables have zero length. -/
theorem network_cost (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).cost =
      (j * Nat.clog 2 A : ℝ) * (∑ u, ‖place u‖) + ∑ a, (p a : ℝ) * (N a).cost := by
  classical
  have hplace (a : Fin A) (u : P) : (N a).position ((N a).attach u) = place u := hp a u
  unfold Network.cost
  dsimp (config := { instances := true }) only [network]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_prod_type]
  dsimp only
  simp [hplace, Nat.cast_mul, ← Finset.mul_sum, mul_assoc]

/-- Cost bound using the paper's per-term cap and the unit-ball placement
of the terminals. -/
theorem network_cost_le (hp : ∀ a, (N a).PlacedAt place) (j : ℕ) (p : Fin A → ℕ)
    (htotal : ∑ a, p a = j) (c : ℝ) (hc : ∀ a, (N a).cost ≤ c) :
    (network N place hball j p).cost ≤ j * (c + Fintype.card P * Nat.clog 2 A) := by
  rw [network_cost N place hball hp]
  have hnorm : ∑ u, ‖place u‖ ≤ (Fintype.card P : ℝ) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (fun u _ => hball u)
  have hbank : ∑ a, (p a : ℝ) * (N a).cost ≤ (j : ℝ) * c := by
    calc
      _ ≤ ∑ a, (p a : ℝ) * c := by gcongr with a; exact hc a
      _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, htotal]
  have hsel := mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ (j : ℝ) * Nat.clog 2 A)
  linarith only [hsel, hbank]

/-- Classify every assignment of the layout into selector spokes, feeders
at the terminals, and copies of the original internal cable assignments. -/
def assignmentEquiv (j : ℕ) (p : Fin A → ℕ) :
    (network N place hball j p).Assignment ≃
      ((P → Fin j → Fin (Nat.clog 2 A) → Fin 2) ×
        (∀ a, Fin (p a) → Ports bits) × (∀ a, Fin (p a) → (N a).Assignment)) where
  toFun y := (fun u => spokeBlocks (y (.inl u)),
    (fun a i u => blocks (y (.inr (.inl (a, u)))) i,
     fun a i e => blocks (y (.inr (.inr ⟨a, e⟩))) i))
  invFun z
    | .inl u => spokeBlocks.symm (z.1 u)
    | .inr (.inl (a, u)) => blocks.symm (fun i => z.2.1 a i u)
    | .inr (.inr ⟨a, e⟩) => blocks.symm (fun i => z.2.2 a i e)
  left_inv y := by
    funext e
    rcases e with u | ⟨a, u⟩ | ⟨a, e⟩
    · exact spokeBlocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
    · exact blocks.symm_apply_apply _
  right_inv := by
    rintro ⟨s, f, z⟩
    simp

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSpan

/-!
# Tensor powers at a point in a Zariski closure

Lemma 3.3 expresses a power of a limiting tensor as an exact linear combination of
powers of attainable tensors. The bound on the number of terms counts multisets of
coordinates. It requires neither a division by a factorial nor an infinite base field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open MvPolynomial
open scoped BigOperators

variable {ι K : Type*} [Field K]

/-- The coordinates of the ordered tensor power of a vector in a product basis. -/
def coordinatePower (t : ℕ) (x : ι → K) (w : Fin t → ι) : K :=
  ∏ i, x (w i)

/-- Each coordinate of the tensor-power map is a monomial. -/
theorem coordinatePower_eval (t : ℕ) (x : ι → K) (w : Fin t → ι) :
    eval x (∏ i, (X (w i) : MvPolynomial ι K)) = coordinatePower t x w := by
  simp [coordinatePower]

variable [Fintype ι]

/-- A linear functional on a finite coordinate space is represented by a linear polynomial. -/
private theorem polynomial_of_linear (f : (ι → K) →ₗ[K] K) :
    ∃ q : MvPolynomial ι K, ∀ x : ι → K, eval x q = f x := by
  classical
  refine ⟨∑ i, X i * C (f (Pi.single i 1)), fun x => ?_⟩
  simp only [map_sum, map_mul, eval_X, eval_C]
  conv_rhs => rw [← Finset.univ_sum_single x, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← smul_eq_mul, ← map_smul, ← Pi.single_smul']
  simp

/-- Linear equations cut out the span of any subset of a finite coordinate space. -/
theorem imageClosure_subset_span (S : Set (ι → K)) :
    imageClosure S ⊆ (Submodule.span K S : Set (ι → K)) := by
  intro x hx
  by_contra h
  obtain ⟨f, hfx, hS⟩ := Submodule.exists_le_ker_of_notMem h
  obtain ⟨q, hq⟩ := polynomial_of_linear f
  exact hfx ((hq x).symm.trans (hx q fun y hy =>
    (hq y).trans (hS (Submodule.subset_span hy))))

/-- All powers of a point in the closure lie in the span of actual powers, even in
positive characteristic. -/
theorem coordinatePower_mem_span {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    coordinatePower t x ∈ Submodule.span K (coordinatePower t '' S) := by
  classical
  apply imageClosure_subset_span
  simpa only [coordinatePower_eval] using
    imageClosure_polynomial hx (fun w : Fin t → ι => ∏ i, X (w i))

/-- The dimension of the span of actual powers is bounded by the number of degree-`t`
monomials in the ambient coordinates. -/
theorem finrank_powerSpan_le (S : Set (ι → K)) (t : ℕ) :
    Module.finrank K (Submodule.span K (coordinatePower t '' S)) ≤
      (Fintype.card ι + t - 1).choose t := by
  classical
  let wordMultiset (w : Fin t → ι) : Sym ι t := ⟨List.ofFn w, by simp⟩
  let lift := LinearMap.funLeft K K wordMultiset
  have h : Submodule.span K (coordinatePower t '' S) ≤ LinearMap.range lift := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x, _, rfl⟩
    refine ⟨fun m : Sym ι t => (m.val.map x).prod, ?_⟩
    funext w
    change ((↑(List.ofFn w) : Multiset ι).map x).prod = ∏ i, x (w i)
    simp [Function.comp_def, Fin.prod_ofFn]
  calc
    _ ≤ Module.finrank K (LinearMap.range lift) := Submodule.finrank_mono h
    _ ≤ Module.finrank K (Sym ι t → K) := lift.finrank_range_le
    _ = _ := (Module.finrank_pi K).trans (Sym.card_sym_eq_choose t)

/-- Choose a basis from the attainable powers, and express the limiting power in that basis. -/
theorem coordinatePower_interpolate {S : Set (ι → K)} {x : ι → K}
    (hx : x ∈ imageClosure S) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ a : Fin b → ι → K, ∃ c : Fin b → K,
      (∀ i, a i ∈ S) ∧ coordinatePower t x = ∑ i, c i • coordinatePower t (a i) := by
  classical
  obtain ⟨f, hf, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq K (coordinatePower t '' S)
  choose a ha he using hf
  have h := coordinatePower_mem_span hx t
  rw [← hspan, Submodule.mem_span_range_iff_exists_fun K] at h
  obtain ⟨c, hc⟩ := h
  refine ⟨_, finrank_powerSpan_le S t, a, c, ha, ?_⟩
  simpa only [he] using hc.symm

/-- Expanding the attainable sums in Lemma 3.3 gives at most
`choose(v + t - 1, t) * L ^ t` ordinary product terms. Each outer index selects
an actual parameter assignment and each inner word selects its `t` network factors. -/
theorem interpolate_network_sums {α : Type*} {L : ℕ} (term : α → Fin L → ι → K)
    {x : ι → K} (hx : x ∈ imageClosure (Set.range fun p => ∑ i, term p i)) (t : ℕ) :
    ∃ b ≤ (Fintype.card ι + t - 1).choose t, ∃ p : Fin b → α, ∃ c : Fin b → K,
      ∀ w : Fin t → ι, coordinatePower t x w =
        ∑ i, ∑ word : Fin t → Fin L, c i * ∏ j, term (p i) (word j) (w j) := by
  classical
  obtain ⟨b, hb, a, c, ha, hsum⟩ := coordinatePower_interpolate hx t
  choose p hp using ha
  refine ⟨b, hb, p, c, fun w => ?_⟩
  have hw := congrFun hsum w
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coordinatePower, ← hp] at hw
  simpa only [coordinatePower, Finset.sum_apply, Fintype.prod_sum, Finset.mul_sum] using hw

end Crossing

end BorderVNP
end Computability
end OAI

end
