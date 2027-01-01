module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic
public import OAI.Computability.VPVNP.CircuitComposition
public import OAI.Computability.VPVNP.ParseHistogram
public import OAI.Computability.VPVNP.VerifierMachineNetwork
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Finset.Sort
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.Ideal.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Localization.Away.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.BranchGridExtension

/-! # A common finite field for branch choices

The fixed points of an iterated Frobenius give an extension inside the specified
algebraically closed field. Its cardinality can be chosen between the forbidden
degree and that degree times the ground-field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable (E₀ K : Type*) [Field E₀] [Fintype E₀] [Field K] [Algebra E₀ K]

/-- The field of constants in the algebraic closure fixed by the indicated Frobenius power. -/
noncomputable def gridExtension (m : ℕ) : IntermediateField E₀ K where
  __ := ((FiniteField.frobeniusAlgHom E₀ K ^ m).toRingHom).eqLocusField (RingHom.id K)
  algebraMap_mem' x := (FiniteField.frobeniusAlgHom E₀ K ^ m).commutes x

/-- Membership in the grid extension is tested by a single Frobenius equation. -/
theorem mem_gridExtension {m : ℕ} (x : K) :
    x ∈ gridExtension E₀ K m ↔ x ^ (Fintype.card E₀ ^ m) = x := by
  change (FiniteField.frobeniusAlgHom E₀ K ^ m) x = x ↔ _
  rw [AlgHom.coe_pow, FiniteField.coe_frobeniusAlgHom, pow_iterate]

/-- There are exactly `|E₀|^m` elements in the fixed field for `m > 0`. -/
theorem card_gridExtension [IsAlgClosed K] {m : ℕ} (hm : m ≠ 0) :
    Nat.card (gridExtension E₀ K m) = Fintype.card E₀ ^ m := by
  classical
  let g := (Polynomial.X ^ (Fintype.card E₀ ^ m) - Polynomial.X : Polynomial E₀)
  have hne : g ≠ 0 := FiniteField.X_pow_card_pow_sub_X_ne_zero E₀ hm Fintype.one_lt_card
  obtain ⟨p, hp, k, _, hcard⟩ := FiniteField.card' E₀
  let := hp
  have hdiv : p ∣ Fintype.card E₀ ^ m := by
    rw [hcard, ← pow_mul]
    exact dvd_pow_self _ (Nat.mul_ne_zero k.pos.ne' hm)
  have hroots : Fintype.card (g.rootSet K) = Fintype.card E₀ ^ m := by
    rw [Polynomial.card_rootSet_eq_natDegree (galois_poly_separable p _ hdiv)
      (IsAlgClosed.splits _)]
    exact FiniteField.X_pow_card_pow_sub_X_natDegree_eq E₀ hm Fintype.one_lt_card
  have hset : (↑(gridExtension E₀ K m) : Set K) = g.rootSet K := by
    ext x
    rw [SetLike.mem_coe, mem_gridExtension, Polynomial.mem_rootSet_of_ne hne]
    simp [g, sub_eq_zero]
  calc
    Nat.card (gridExtension E₀ K m) = Nat.card (g.rootSet K) := by
      change Nat.card (↑(gridExtension E₀ K m) : Set K) = _
      rw [hset]
    _ = _ := (Nat.card_eq_fintype_card).trans hroots

/-- A finite extension inside the ambient closure whose size exceeds the degree budget.
Its size increases by at most one factor of `|E₀|` beyond that budget. -/
theorem exists_gridExtension [IsAlgClosed K] (D : ℕ) :
    ∃ E : IntermediateField E₀ K, Finite E ∧
      D < Nat.card E ∧ Nat.card E ≤ Fintype.card E₀ * max D 1 := by
  let q := Fintype.card E₀
  let m := Nat.log q D + 1
  let E := gridExtension E₀ K m
  have hc : Nat.card E = q ^ m := card_gridExtension E₀ K (Nat.succ_ne_zero _)
  have hd : D < q ^ m := Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  refine ⟨E, (Nat.card_pos_iff.mp (hc ▸ Nat.zero_lt_of_lt hd)).2, hc ▸ hd, ?_⟩
  rw [hc, show m = Nat.log q D + 1 from rfl, pow_succ', ← show Fintype.card E₀ = q from rfl]
  gcongr
  rcases D with _ | d
  · simp
  · exact (Nat.pow_log_le_self q (Nat.succ_ne_zero _)).trans (le_max_left ..)

/-- A singly exponential degree bound needs only its bit length plus the ground-field
bit length to encode each chosen constant. -/
theorem size_grid_card_le {D e q : ℕ} (h : e ≤ q * max D 1) :
    e.size ≤ q.size + (max D 1).size := by
  apply Nat.size_le.mpr
  rw [pow_add]
  exact h.trans_lt <| Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self q)
    (Nat.lt_size_self (max D 1)).le (Nat.two_pow_pos _)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelInterpretedGate

/-! # Retaining shared operands in arbitrary target rings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Interpreted

open VPVNP

variable {R σ A : Type*} [Ring A] {n m : ℕ} (s : R → A) (x : σ → A)

/-- A value in the target ring is available as an input, scalar, or gate output. -/
def HasWire (p : Program R σ n) (f : A) : Prop :=
  ∃ r : Ref R σ n, r.read s x (p.run s x) = f

/-- Every operand of the first program can be reused in the second. -/
def Preserves (p : Program R σ n) (q : Program R σ m) : Prop :=
  ∀ f, HasWire s x p f → HasWire s x q f

/-- Scalars are free circuit inputs. -/
theorem hasWire_const (p : Program R σ n) (a : R) : HasWire s x p (s a) :=
  ⟨.const a, rfl⟩

/-- Variables are free circuit inputs. -/
theorem hasWire_var (p : Program R σ n) (a : σ) : HasWire s x p (x a) :=
  ⟨.var a, rfl⟩

/-- Appending a binary operation retains all old operands and produces its result. -/
theorem append_binary (p : Program R σ n) (op : BinOp) {a b : A}
    (ha : HasWire s x p a) (hb : HasWire s x p b) :
    ∃ q : Program R σ (n+1), Preserves s x p q ∧ HasWire s x q (op.apply a b) := by
  obtain ⟨u, rfl⟩ := ha
  obtain ⟨v, rfl⟩ := hb
  refine ⟨p.snoc op u v, ?_, .gate (Fin.last _), ?_⟩
  · rintro _ ⟨r, rfl⟩
    refine ⟨r.reindex Fin.castSucc, ?_⟩
    cases r <;> simp [Ref.reindex, Ref.read, Program.run]
  · simp [Ref.read, Program.run]

/-- Produce a finite sequence of operands at bounded cost per operand. Every operand is
available for all subsequent steps. -/
theorem extend_fin (p : Program R σ n) (k t : ℕ) (f : ℕ → A)
    (step : ∀ {m} (q : Program R σ m), Preserves s x p q → ∀ i < k,
      ∃ l ≤ m+t, ∃ r : Program R σ l, Preserves s x q r ∧ HasWire s x r (f i)) :
    ∃ l ≤ n+k*t, ∃ r : Program R σ l, Preserves s x p r ∧ ∀ i < k, HasWire s x r (f i) := by
  induction k with
  | zero => exact ⟨n, by simp, p, fun _ h => h, by simp⟩
  | succ k ih =>
    obtain ⟨l, hl, q, hpq, hq⟩ := ih (fun r h i hi => step r h i (by omega))
    obtain ⟨l', hl', r, hqr, hr⟩ := step q hpq k (by omega)
    refine ⟨l', ?_, r, fun g h => hqr g (hpq g h), ?_⟩
    · rw [Nat.succ_mul]
      omega
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with h | rfl
      · exact hqr _ (hq i h)
      · exact hr

/-- Accumulating a sum of products costs two gates per term and retains the input wires. -/
theorem append_sum_products {ι : Type*} (p : Program R σ n) (T : Finset ι)
    (hz : HasWire s x p 0) (a b : ι → A) (ha : ∀ i ∈ T, HasWire s x p (a i))
    (hb : ∀ i ∈ T, HasWire s x p (b i)) :
    ∃ l ≤ n + 2 * T.card, ∃ q : Program R σ l, Preserves s x p q ∧
      HasWire s x q (∑ i ∈ T, a i * b i) := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    exact ⟨n, by simp, p, fun _ h => h, by simpa using hz⟩
  | @insert i T hi ih =>
    obtain ⟨l, hl, q, hpq, hsum⟩ := ih
      (fun j hj => ha j (Finset.mem_insert_of_mem hj))
      (fun j hj => hb j (Finset.mem_insert_of_mem hj))
    obtain ⟨r, hqr, hmul⟩ := append_binary s x q .mul
      (hpq _ (ha i (Finset.mem_insert_self ..))) (hpq _ (hb i (Finset.mem_insert_self ..)))
    obtain ⟨r', hrr', hplus⟩ := append_binary s x r .add hmul (hqr _ hsum)
    refine ⟨l + 1 + 1, ?_, r', fun f hf => hrr' f (hqr f (hpq f hf)), ?_⟩
    · rw [Finset.card_insert_of_notMem hi]
      omega
    · rw [Finset.sum_insert hi]
      exact hplus

end Interpreted

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecords

/-!
# Preorder records for a coefficient query

The table requests of Lemma 2.3 serve directly as the node records. A terminal record
stores its state and variable, while a production record stores its layer, state, split
and two child states. The finite types check the ranges. The tagged alternatives carry
only the fields they use, so there is a unique representation for each record.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n : ℕ}

/-- The layer of a record is one less than its number of terminal descendants. -/
def depth : GrammarLabel V H n → ℕ
  | .inl _ => 0
  | .inr ⟨d, _⟩ => d.val

/-- The grammar state required at this node. -/
def state : GrammarLabel V H n → H
  | .inl (h, _) => h
  | .inr ⟨_, h, _⟩ => h

/-- A terminal contributes its query variable, and an internal production contributes none. -/
def terminal : GrammarLabel V H n → Option V
  | .inl (_, v) => some v
  | .inr _ => none

/-- Encode an ordered parse in preorder, retaining every table label exactly once. -/
def encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) : List (GrammarLabel V H n) :=
  match d, p with
  | ⟨0, _⟩, .leaf v => [.inl (h, v)]
  | ⟨k+1, hk⟩, .node b i j l r =>
    .inr ⟨⟨k+1, hk⟩, h, b, i, j⟩ ::
      (encode (leftDegree ⟨k+1, hk⟩ b) i l ++ encode (rightDegree ⟨k+1, hk⟩ b) j r)
termination_by d.val
decreasing_by all_goals first | exact leftDegree_lt _ _ | exact rightDegree_lt _ _

/-- The layer-`k` block contains exactly `2k+1` records, including its root. -/
theorem encode_length (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).length = 2*d.val+1 := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.length_cons, List.length_append, ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l,
          ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        dsimp [leftDegree, rightDegree]
        have := b.isLt
        omega

/-- The terminal fields in the block, read with their multiplicities, are the ordered
terminal word of the tree. -/
theorem encode_filterMap_terminal (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    (encode d h p).filterMap terminal = p.leaves := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, List.filterMap_cons_none (by rfl), List.filterMap_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r]
        rfl

/-- The parameter exponents are exactly the counts of the corresponding records. -/
theorem encode_histogram (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    ((encode d h p).map (fun r => Finsupp.single r 1)).sum = histogram d h p := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode, histogram]; simp
    | succ k =>
      cases p with
      | node b i j l r =>
        rw [encode, histogram, List.map_cons, List.map_append, List.sum_cons, List.sum_append,
          ih _ (leftDegree_lt ⟨k+1,hk⟩ b) i l, ih _ (rightDegree_lt ⟨k+1,hk⟩ b) j r, add_assoc]

/-- A bounded-address read checks the layer and state of one record. -/
def RootAt (rs : List (GrammarLabel V H n)) (u k : ℕ) (h : H) : Prop :=
  ∃ r, rs[u]? = some r ∧ depth r = k ∧ state r = h

/-- A local check requires the entire declared interval to fit and the two child addresses
to carry their prescribed layer and state. A terminal has no child requests. -/
def Local (rs : List (GrammarLabel V H n)) (u : ℕ) (r : GrammarLabel V H n) : Prop :=
  u + 2*depth r < rs.length ∧ match r with
  | .inl _ => True
  | .inr ⟨d, _, b, i, j⟩ =>
      RootAt rs (u+1) b.val i ∧ RootAt rs (u+2*(b.val+1)) (d.val-1-b.val) j

/-- These simultaneous per-record checks constitute the preorder block verifier. -/
def Valid (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Prop :=
  rs.length = 2*d.val+1 ∧ RootAt rs 0 d.val h ∧ ∀ u r, rs[u]? = some r → Local rs u r

/-- The preorder block starts with the requested state and degree. -/
theorem encode_root (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    RootAt (encode d h p) 0 d.val h := by
  obtain ⟨k, hk⟩ := d
  cases k with
  | zero => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩
  | succ k => cases p; rw [encode]; exact ⟨_, rfl, rfl, rfl⟩

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchSortCompare

/-!
# Boolean comparators for the batched parse table

A record is compared by reading its bits most significant first. The code of
a tuple of fields is their concatenation in sort-key order. The first unequal
bit decides the order, including the tag and request-number tie breakers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork

/-- Numeric value of a fixed-width binary record with most significant bit first. -/
def value : {w : ℕ} → (Fin w → Bool) → ℕ
  | 0, _ => 0
  | w + 1, x => (x 0).toNat * 2 ^ w + value (fun i => x i.succ)

/-- All fixed-width records fit in the corresponding range of natural numbers. -/
theorem value_lt {w : ℕ} (x : Fin w → Bool) : value x < 2 ^ w := by
  induction w with
  | zero => simp [value]
  | succ w ih =>
    have h := ih (fun i => x i.succ)
    cases hx : x 0 <;> simp only [value, hx, Bool.toNat_false, Bool.toNat_true,
      zero_mul, one_mul, zero_add, pow_succ] <;> omega

/-- Numeric sorting retains all bits, including fields used to break equal-key ties. -/
theorem value_injective (w : ℕ) : Function.Injective (@value w) := by
  induction w with
  | zero => exact fun _ _ _ => Subsingleton.elim ..
  | succ w ih =>
    intro x y h
    have hx := value_lt (fun i : Fin w => x i.succ)
    have hy := value_lt (fun i : Fin w => y i.succ)
    have hheads : x 0 = y 0 := by
      cases h₀ : x 0 <;> cases h₁ : y 0 <;> simp_all [value]
      omega
    have ht : (fun i : Fin w => x i.succ) = (fun i : Fin w => y i.succ) := by
      apply ih
      simpa only [value, hheads, Nat.add_right_inj] using h
    funext i
    exact Fin.cases hheads (fun j => congrFun ht j) i

private def sameBit {ι : Type*} (a b : Expr ι) : Expr ι :=
  .or (.and a b) (.and (.not a) (.not b))

/-- Boolean expression comparing the two complete records. The recursive comparison
occurs only once in each bit's expression. -/
def leExpr {ι : Type*} : {w : ℕ} → (Fin w → ι) → (Fin w → ι) → Expr ι
  | 0, _, _ => .const true
  | _ + 1, x, y =>
    let a : Expr ι := .input (x 0)
    let b : Expr ι := .input (y 0)
    .or (.and (.not a) b) (.and (sameBit a b) (leExpr (fun i => x i.succ) (fun i => y i.succ)))

/-- Comparison costs a linear number of AND/OR/NOT expression nodes. -/
theorem leExpr_size {ι : Type*} {w : ℕ} (x y : Fin w → ι) :
    (leExpr x y).size = 15 * w + 1 := by
  induction w with
  | zero => rfl
  | succ w ih =>
    simp only [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.size,
      ih, Nat.mul_succ]
    omega

/-- Evaluating the comparison gives the exact numerical order of the bit records. -/
theorem leExpr_eval {ι : Type*} {w : ℕ} (x y : Fin w → ι) (z : ι → Bool) :
    (leExpr x y).eval z = decide (value (z ∘ x) ≤ value (z ∘ y)) := by
  induction w with
  | zero => rfl
  | succ w ih =>
    have hx := value_lt (fun i : Fin w => z (x i.succ))
    have hy := value_lt (fun i : Fin w => z (y i.succ))
    cases ax : z (x 0) <;> cases ay : z (y 0) <;>
      simp [leExpr, sameBit, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval,
        ax, ay, ih, value, Function.comp_def] <;> omega

/-- Multiplexer over expressions. -/
def mux {ι : Type*} (flag yes no : Expr ι) : Expr ι :=
  .or (.and flag yes) (.and (.not flag) no)

/-- The two alternative fields of a multiplexer are selected by the comparator's decision. -/
theorem mux_eval {ι : Type*} (flag yes no : Expr ι) (x : ι → Bool) :
    (mux flag yes no).eval x = if flag.eval x then yes.eval x else no.eval x := by
  cases h : flag.eval x <;>
    simp [mux, BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit.Expr.eval, h]

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryFrameEncoding

/-! # A single shared Boolean gate table for a geometry frame

The named outputs of a frame consist of words and a validity flag. The Cook–Levin
compiler emits its AND/NOT table from the frame's gate list. Selecting another
output changes only a reference. Primary inputs may be identified or pinned to
either Boolean constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryFrameEncoding

open VPVNP VerifierNetwork

variable {σ τ : Type*} {o w : ℕ}

/-- Output words, indexed by word and bit, together with the validity flag. -/
abbrev Outputs (o w : ℕ) := (Fin o × Fin w) ⊕ Unit

/-- One AND/NOT program and references to all outputs of its geometry frame. -/
structure Table (σ : Type*) (o w : ℕ) where
  /-- Number of shared AND/NOT gates. -/
  size : ℕ
  /-- Ordered program containing the gates. -/
  program : BooleanTranscript.Program σ size
  /-- Reference to the validity flag. -/
  valid : Ref Bool σ size
  /-- References to the bits of all output words, in frame order. -/
  bit : Fin o → Fin w → Ref Bool σ size

/-- The scalar circuit used by the RAM's gate-table reader. -/
def Table.circuit (t : Table σ o w) : BooleanTranscript.Circuit σ t.size :=
  ⟨t.program, t.valid⟩

variable [Fintype σ]

private noncomputable def selected (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) : BooleanTranscript.Circuit τ (f.circuitSize i) :=
  CookCircuit.toTranscriptWith (f.core.toCircuit (Fintype.equivFin _ i))
    (pins ∘ (Fintype.equivFin σ).symm)

private theorem selected_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i : Outputs o w) (x : τ → Bool) :
    (selected f pins i).eval x = f.eval (fun j => (pins j).elim x id) i :=
  CookCircuit.toTranscriptWith_eval _ _ _

private theorem cast_program {k l : ℕ} (h : k = l)
    (p : BooleanTranscript.Program τ k) (r s : Ref Bool τ k) :
    ((h ▸ (⟨p, r⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) =
    ((h ▸ (⟨p, s⟩ : BooleanTranscript.Circuit τ k) : BooleanTranscript.Circuit τ l).program) := by
  cases h
  rfl

private theorem selected_program (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool)
    (i j : Outputs o w) : (selected f pins i).program = (selected f pins j).program := by
  unfold selected CookCircuit.toTranscriptWith
  apply cast_program

/-- Compile the gate list once and select all live outputs. The same primary input
can occur at several pins, and a pin can instead be a fixed constant. -/
noncomputable def compile (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) : Table τ o w where
  size := f.circuitSize (.inr ())
  program := (selected f pins (.inr ())).program
  valid := (selected f pins (.inr ())).output
  bit i j := (selected f pins (.inl (i, j))).output

/-- Translating all outputs together costs at most four gates per source gate. -/
theorem size_le (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) :
    (compile f pins).size ≤ 4 * f.size := f.circuitSize_le _

/-- The selected validity reference evaluates to the flag of the original frame. -/
theorem valid_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (x : τ → Bool) :
    (compile f pins).valid.read id x ((compile f pins).program.run x) =
      f.eval (fun j => (pins j).elim x id) (.inr ()) := selected_eval f pins _ x

/-- Every bit reference reads its corresponding frame output from the same run. -/
theorem bit_eval (f : Frame σ (Outputs o w)) (pins : σ → τ ⊕ Bool) (i : Fin o) (j : Fin w)
    (x : τ → Bool) :
    ((compile f pins).bit i j).read id x ((compile f pins).program.run x) =
      f.eval (fun a => (pins a).elim x id) (.inl (i, j)) := by
  change (selected f pins (.inl (i, j))).output.read id x
      ((selected f pins (.inr ())).program.run x) = _
  rw [selected_program f pins (.inr ()) (.inl (i, j))]
  exact selected_eval f pins _ x

end GeometryFrameEncoding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingNetwork

/-!
# Placed bit-cable networks with external ports

Each cable carries a word of a fixed integral width. Both endpoint tables
read the same word, and the contraction sums once over all cable words.
A vertex table can read only its incident cables and its own external ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators

/-- A finite network layout in a Euclidean unit ball. Each external port is a bit bundle. -/
structure Network (D : ℕ) (P : Type*) (bits : P → ℕ) where
  /-- Local tensor sites. -/
  Site : Type
  /-- Internal cables. -/
  Edge : Type
  finiteSite : Fintype Site
  finiteEdge : Fintype Edge
  /-- Initial endpoint of an internal cable. -/
  src : Edge → Site
  /-- Final endpoint of an internal cable. -/
  dst : Edge → Site
  /-- Integral width of each internal cable. -/
  width : Edge → ℕ
  /-- Site at which an external port is attached. -/
  attach : P → Site
  /-- Euclidean position of each site. -/
  position : Site → EuclideanSpace ℝ (Fin D)
  in_ball : ∀ v, ‖position v‖ ≤ 1

attribute [instance] Network.finiteSite Network.finiteEdge

variable {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- The bit strings on all external ports. -/
abbrev Ports (bits : P → ℕ) := ∀ p, Fin (bits p) → Bool

/-- The internal indices of a contraction, shared by the two endpoints. -/
abbrev Network.Assignment (N : Network D P bits) := ∀ e : N.Edge, Fin (N.width e) → Bool

/-- Exactly the internal and external indices visible to each local tensor. -/
abbrev Network.Tables (N : Network D P bits) (K : Type*) :=
  ∀ v : N.Site,
    (∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool) →
    (∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) → K

/-- Restrict a whole assignment to the local table at a site. -/
def Network.read {K : Type*} (N : Network D P bits) (table : N.Tables K)
    (a : N.Assignment) (x : Ports bits) (v : N.Site) : K :=
  table v (fun e => a e.val) (fun p => x p.val)

/-- The tensor computed on the external ports by summing all internal words. -/
noncomputable def Network.value {K : Type*} [CommSemiring K] (N : Network D P bits)
    (table : N.Tables K) (x : Ports bits) : K := by
  classical
  exact ∑ a : N.Assignment, ∏ v : N.Site, N.read table a x v

/-- Total width-weighted Euclidean length of the internal cables. -/
noncomputable def Network.cost (N : Network D P bits) : ℝ :=
  ∑ e : N.Edge, (N.width e : ℝ) * dist (N.position (N.src e)) (N.position (N.dst e))

/-- Fixed placements of the external ports may coincide. -/
def Network.PlacedAt (N : Network D P bits) (place : P → EuclideanSpace ℝ (Fin D)) : Prop :=
  ∀ p, N.position (N.attach p) = place p

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSelectorProfile

/-!
# Histogram wiring for a sum of network tensors

For a fixed histogram, each term has its own bank of copies. Within that
bank both ends of each cable use the increasing order of occurrences.
A binary selector specifies the word once and is copied on every spoke
from the origin. This section verifies the contraction of this wiring
in Definition 3.1 and Lemma 3.3 of the border-circuit manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile

variable {A j : ℕ} {P : Type*}

/-- Copies assigned to the selected term. -/
def positions (w : Fin j → Fin A) (a : Fin A) : Finset (Fin j) :=
  Finset.univ.filter fun i => w i = a

/-- Multiplicity of each term in the selector word. -/
def histogram (w : Fin j → Fin A) (a : Fin A) : ℕ := (positions w a).card

/-- The external slots for term `a`, indexed in increasing occurrence order.
All internal ports of this term use the same ordinal indices. -/
def slots (w : Fin j → Fin A) (a : Fin A) {p : Fin A → ℕ} (h : histogram w = p) :
    Fin (p a) ≃o positions w a :=
  (positions w a).orderIsoOfFin (congrFun h a)

/-- The total width of any family of term cables is an integral linear
function of the specified histogram. -/
theorem cableWidth (w : Fin j → Fin A) {p : Fin A → ℕ} (h : histogram w = p)
    (width : Fin A → ℕ) :
    ∑ i, width (w i) = ∑ a, p a * width a := by
  subst p
  simpa [histogram, positions, nsmul_eq_mul] using
    (Finset.sum_fiberwise' Finset.univ w width).symm

/-- A fixed-width selector code using ordinary binary digits. -/
def encode (a : Fin A) : Fin (Nat.clog 2 A) → Fin 2 :=
  finFunctionFinEquiv.symm (a.castLE (Nat.le_pow_clog (by decide : 1 < 2) A))

/-- Reject a word if any block decodes to an unused term number. -/
def decode (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) : Option (Fin j → Fin A) :=
  if h : ∀ i, (finFunctionFinEquiv (s i)).val < A then
    some (fun i => ⟨_, h i⟩)
  else none

/-- Each word has a unique valid fixed-width bit encoding. -/
theorem decode_eq_some_iff (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    decode s = some w ↔ s = fun i => encode (w i) := by
  constructor
  · intro hs
    unfold decode at hs
    split at hs
    next h =>
      have heq := Option.some.inj hs
      funext i
      apply finFunctionFinEquiv.injective
      apply Fin.ext
      simpa [encode] using congrArg Fin.val (congrFun heq i)
    next => contradiction
  · rintro rfl
    simp [decode, encode]

/-- Broadcast the same valid bit word from the origin to every terminal. -/
def broadcast (w : Fin j → Fin A) : P → Fin j → Fin (Nat.clog 2 A) → Fin 2 :=
  fun _ i => encode (w i)

/-- The origin checks equality of the selector spokes and decodes one of them. -/
def readSpokes [Fintype P] (first : P) (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    Option (Fin j → Fin A) :=
  if ∀ u, s u = s first then decode (s first) else none

/-- The origin accepts precisely one assignment of selector bits per word. -/
theorem readSpokes_eq_some_iff [Fintype P] (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) (w : Fin j → Fin A) :
    readSpokes first s = some w ↔ s = broadcast w := by
  constructor
  · intro h
    unfold readSpokes at h
    split at h
    next hs => exact funext fun u => (hs u).trans ((decode_eq_some_iff _ _).mp h)
    next => contradiction
  · rintro rfl
    rw [readSpokes, ite_eq_left (show ∀ u, broadcast w u = broadcast w first from fun _ => rfl)]
    exact (decode_eq_some_iff _ _).mpr rfl

open scoped Classical in
/-- Contraction over all binary spokes sums each word once, even when
some field-valued local weights cancel. Unused codes contribute zero. -/
theorem sum_readSpokes [Fintype P] {R : Type*} [AddCommMonoid R] (first : P)
    (weight : (Fin j → Fin A) → R) :
    (∑ s, (readSpokes first s).elim 0 weight) = ∑ w, weight w := by
  classical
  have heq (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
      (readSpokes first s).elim 0 weight =
        ∑ w : Fin j → Fin A, if s = broadcast w then weight w else 0 := by
    cases h : readSpokes first s with
    | none =>
      have hn (w : Fin j → Fin A) : s ≠ broadcast w := fun hs =>
        (by simpa [h] using (readSpokes_eq_some_iff first s w).2 hs)
      simp [hn]
    | some w =>
      have htest (u : Fin j → Fin A) : s = broadcast u ↔ w = u := by
        rw [← readSpokes_eq_some_iff first, h, Option.some.injEq]
      simp [htest]
  simp_rw [heq]
  rw [Finset.sum_comm]
  simp

variable {X R : Type*} [CommSemiring R]

/-- With a fixed histogram each bank contracts its own internal assignments
using the external slots selected by the ordered occurrences. -/
def bankContraction {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) : R :=
  if h : histogram w = p then
    ∑ z : ∀ a, Fin (p a) → I a, ∏ a, ∏ i, table a (x (slots w a h i)) (z a i)
  else 0

/-- The contraction equals the ordinary product of the `j` selected
network tensors on their original external slots. -/
theorem bankContraction_eq {I : Fin A → Type*} [∀ a, Fintype (I a)] (p : Fin A → ℕ)
    (x : Fin j → X) (table : ∀ a, X → I a → R) (w : Fin j → Fin A) :
    bankContraction p x table w =
      if histogram w = p then ∏ i, ∑ z, table (w i) (x i) z else 0 := by
  classical
  unfold bankContraction
  split
  next h =>
    rw [← Fintype.prod_sum (fun (a : Fin A) (z : Fin (p a) → I a) =>
      ∏ i, table a (x (slots w a h i)) (z i))]
    calc
      _ = ∏ a, ∏ i, ∑ z, table a (x (slots w a h i)) z := by
        apply Finset.prod_congr rfl
        intro a _
        exact (Fintype.prod_sum _).symm
      _ = ∏ a, ∏ i ∈ (positions w a), ∑ z, table (w i) (x i) z := by
        apply Finset.prod_congr rfl
        intro a _
        rw [← Finset.prod_coe_sort (positions w a) (fun i => ∑ z, table (w i) (x i) z)]
        apply Fintype.prod_equiv (slots w a h).toEquiv
        intro i
        have hw : w (slots w a h i) = a := (Finset.mem_filter.mp (slots w a h i).property).2
        exact congrArg (fun b => ∑ z, table b (x (slots w a h i)) z) hw.symm
      _ = _ := Finset.prod_fiberwise Finset.univ w _
  next => rfl

open scoped Classical in
/-- The histogram network, including all binary selector spokes and the
ordinal banks of internal assignments, realizes the profile tensor of
Definition 3.1 with no multiplicity factors. -/
theorem profileContraction [Fintype P] {I : Fin A → Type*} [∀ a, Fintype (I a)]
    (first : P) (p : Fin A → ℕ) (x : Fin j → X) (table : ∀ a, X → I a → R) :
    (∑ s, (readSpokes first s).elim 0 (bankContraction p x table)) =
      ∑ w : Fin j → Fin A with histogram w = p, ∏ i, ∑ z, table (w i) (x i) z := by
  rw [sum_readSpokes]
  simp_rw [bankContraction_eq]
  rw [Finset.sum_filter]

end Crossing.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSelector

/-!
# Selector costs for the shortening from a border identity

In Lemma 3.3 the same fixed-width selector is sent from the center to each
of the `2 * D` terminals. A polynomial number of basis tensors, followed by
expansion of each tensor into at most `L ^ t` words, contributes only a
vanishing overhead per copy beyond the cost `2 * D * log₂ L`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter
open scoped Topology

/-- The stars-and-bars bound for degree-`t` basis terms is polynomial in `t`
for fixed positive coordinate dimension. -/
theorem basisCount_le_polynomial (t v : ℕ) (hv : 0 < v) :
    (t + v - 1).choose (v - 1) ≤ (t + 1) ^ v := by
  calc
    _ ≤ (t + v - 1 + 1 - (v - 1)) ^ (v - 1) := Nat.choose_le_sub_pow _ _
    _ = (t + 1) ^ (v - 1) := by congr 1; omega
    _ ≤ (t + 1) ^ v := Nat.pow_le_pow_right (by omega) (by omega)

/-- The equivalent degree-first count supplied by the span of tensor powers. -/
theorem powersCount_le_polynomial (v t : ℕ) (hv : 0 < v) :
    (v + t - 1).choose t ≤ (t + 1) ^ v := by
  rw [← Nat.choose_symm (show t ≤ v + t - 1 by omega),
    show v + t - 1 - t = v - 1 by omega, Nat.add_comm v t]
  exact basisCount_le_polynomial t v hv

/-- Number of selector bits for the expanded words, including the final
rounding to an integral cable width. -/
theorem selectorWidth_le (t v L : ℕ) (hL : 0 < L) :
    (Nat.clog 2 ((t + 1) ^ v * L ^ t) : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
  let A := (t + 1) ^ v * L ^ t
  have hA : 1 ≤ A := Nat.one_le_iff_ne_zero.mpr (by dsimp [A]; positivity)
  have hceil := (Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ))
    (show 1 ≤ (A : ℝ) by exact_mod_cast hA))).le
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.natCeil_logb_natCast] at hceil
  simpa [A, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Real.logb_mul
    (by positivity : (((t : ℝ) + 1) ^ v) ≠ 0) (by positivity : ((L : ℝ) ^ t) ≠ 0),
    Real.logb_pow] using hceil

/-- Per-copy logarithmic and rounding overhead tends to zero even with a
selector running separately to every terminal. -/
theorem selectorOverhead_tendsto (D v : ℕ) :
    Tendsto (fun t : ℕ => (2 * D * (v * Real.logb 2 ((t : ℝ) + 1) + 1)) / t)
      atTop (𝓝 0) := by
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t / t) atTop (𝓝 0) :=
    Real.isLittleO_logb_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hinv : Tendsto (fun t : ℕ => (t : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hshift := (Real.tendsto_logb_nat_add_one_sub_logb (b := 2)).mul hinv
  have hshifted : Tendsto (fun t : ℕ => Real.logb 2 ((t : ℝ) + 1) / t) atTop (𝓝 0) := by
    convert hshift.add hlog using 1
    · ext t
      ring
    · norm_num
  convert ((hshifted.const_mul (v : ℝ)).add hinv).const_mul (2 * (D : ℝ)) using 1
  · ext t
    ring
  · simp

/-- Inequality (3.1) pays for the data cables and all selector cables at
every sufficiently large tensor power, for any number of terms up to the
polynomial-times-exponential expansion bound. -/
theorem eventually_selector_strict_saving (D m L v : ℕ) (w : ℝ) (hL : 0 < L)
    (hsave : w + 2 * D * Real.logb 2 L < 2 * D * m) :
    ∀ᶠ t : ℕ in atTop, ∀ A ≤ (t + 1) ^ v * L ^ t,
      (t : ℝ) * w + 2 * D * (Nat.clog 2 A : ℝ) < t * (2 * D * m) := by
  have hgap : 0 < 2 * (D : ℝ) * m - (w + 2 * D * Real.logb 2 L) := sub_pos.mpr hsave
  filter_upwards [(selectorOverhead_tendsto D v).eventually_lt_const hgap,
    eventually_gt_atTop (0 : ℕ)] with t hbudget ht
  intro A hA
  have hwidth : (Nat.clog 2 A : ℝ) ≤
      v * Real.logb 2 (t + 1) + t * Real.logb 2 L + 1 := by
    apply le_trans _ (selectorWidth_le t v L hL)
    exact_mod_cast Nat.clog_mono_right 2 hA
  have hdata := mul_le_mul_of_nonneg_left hwidth (by positivity : 0 ≤ 2 * (D : ℝ))
  have hbudget' := (div_lt_iff₀ (Nat.cast_pos.mpr ht : 0 < (t : ℝ))).mp hbudget
  linarith only [hdata, hbudget']

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingGeometry

/-!
# Displacing a junction on one side of a crossing

Section 4.4 moves a junction in the direction of the sum of its signed, orthogonal
terminals. The unchanged wires have unit length. Each bridge leaving the moved
junction, including the cut rank, now has length equal to the displacement.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped RealInnerProductSpace

variable {s D : ℕ} {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Picking either antipode on each of a set of distinct coordinate axes gives orthonormal terminals. -/
theorem orthonormal_signed_terminals (axis : Fin s ↪ Fin D) (negative : Fin s → Bool) :
    Orthonormal ℝ fun i ↦ if negative i then -EuclideanSpace.single (axis i) (1 : ℝ)
      else EuclideanSpace.single (axis i) (1 : ℝ) := by
  have hbase : Orthonormal ℝ (fun i : Fin D ↦ EuclideanSpace.single i (1 : ℝ)) :=
    EuclideanSpace.orthonormal_single
  apply (hbase.comp axis axis.injective).orthonormal_of_forall_eq_or_eq_neg
  intro i
  cases negative i <;> simp

/-- Unit direction from the origin toward the selected terminals. -/
noncomputable def junctionDirection (u : Fin s → E) : E :=
  (Real.sqrt s)⁻¹ • ∑ i, u i

private theorem terminal_inner_sum (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, ∑ j, u j⟫ = 1 := by
  simpa only [one_smul] using hu.inner_right_fintype (fun _ ↦ (1 : ℝ)) i

/-- Each selected terminal has the same projection onto the displacement direction. -/
theorem terminal_inner_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (i : Fin s) :
    ⟪u i, junctionDirection u⟫ = (Real.sqrt s)⁻¹ := by
  rw [junctionDirection, real_inner_smul_right, terminal_inner_sum u hu, mul_one]

/-- The orthonormality of the chosen terminals normalizes their sum by the square root of their count. -/
theorem norm_junctionDirection (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s) :
    ‖junctionDirection u‖ = 1 := by
  have hsq : ‖∑ i, u i‖ ^ 2 = (s : ℝ) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    simp [terminal_inner_sum u hu]
  have hnorm : ‖∑ i, u i‖ = Real.sqrt s :=
    (sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      (hsq.trans (Real.sq_sqrt (Nat.cast_nonneg s)).symm)
  have hroot : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  rw [junctionDirection, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hroot), hnorm,
    inv_mul_cancel₀ hroot.ne']

/-- Squared length of the wire from a terminal to the displaced junction. -/
theorem terminal_dist_displaced_sq (u : Fin s → E) (hu : Orthonormal ℝ u) (t : ℝ) (i : Fin s) :
    dist (u i) (t • junctionDirection u) ^ 2 = 1 - 2 * t / Real.sqrt s + t ^ 2 := by
  have hs : 0 < s := Fin.pos i
  rw [dist_eq_norm, norm_sub_sq_real, hu.1, real_inner_smul_right, terminal_inner_junctionDirection u hu,
    norm_smul, norm_junctionDirection u hu hs, mul_one, Real.norm_eq_abs, sq_abs]
  ring

/-- Total wire length after the selected junction moves. The first term counts the unchanged
terminal wires. The last term counts the moved bridges and the single rank index. -/
noncomputable def displacedCost (D : ℕ) (u : Fin s → E) (m b rankWidth t : ℝ) : ℝ :=
  ((2 * (D : ℝ) - s) * m) + m * ∑ i, dist (u i) (t • junctionDirection u) +
    (m * b + rankWidth) * dist (t • junctionDirection u) 0

/-- With the favorable choice of side from (4.4), moving its junction by
`0.04 / √D` saves at least `0.002 m` even after the rounded rank width is charged. -/
theorem displacedCost_le (u : Fin s → E) (hu : Orthonormal ℝ u) (hs : 0 < s)
    (hsD : s ≤ D) {m b rankWidth : ℝ} (hm : 0 ≤ m)
    (hgap : Real.sqrt D / 10 ≤ Real.sqrt s - b)
    (hrank : rankWidth ≤ 3 / 100 * m * Real.sqrt D) :
    displacedCost D u m b rankWidth (1 / (25 * Real.sqrt D)) ≤ 2 * D * m - m / 500 := by
  let t : ℝ := 1 / (25 * Real.sqrt D)
  have hD : 0 < Real.sqrt D := Real.sqrt_pos.mpr (by exact_mod_cast hs.trans_le hsD)
  have hS : 0 < Real.sqrt s := Real.sqrt_pos.mpr (by exact_mod_cast hs)
  have ht : 0 < t := by dsimp [t]; positivity
  have hunit : t * Real.sqrt D = 1 / 25 := by dsimp [t]; field_simp
  have hsqrt : (s : ℝ) / Real.sqrt s = Real.sqrt s :=
    (div_eq_iff hS.ne').mpr (by rw [← sq, Real.sq_sqrt (Nat.cast_nonneg s)])
  have hsq : t ^ 2 * (D : ℝ) = (1 / 25 : ℝ) ^ 2 := by
    rw [← Real.sq_sqrt (Nat.cast_nonneg D), ← mul_pow, hunit]
  have hlen (i : Fin s) : dist (u i) (t • junctionDirection u) ≤
      1 - t / Real.sqrt s + t ^ 2 / 2 := by
    have he := terminal_dist_displaced_sq u hu t i
    rw [mul_div_assoc] at he
    nlinarith only [he, sq_nonneg (dist (u i) (t • junctionDirection u) - 1)]
  have htotal : ∑ i, dist (u i) (t • junctionDirection u) ≤
      (s : ℝ) * (1 - t / Real.sqrt s + t ^ 2 / 2) := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using Finset.sum_le_sum (fun (i : Fin s) (_ : i ∈ Finset.univ) ↦ hlen i)
  have hquad : t ^ 2 * (s : ℝ) ≤ (1 / 25 : ℝ) ^ 2 :=
    (mul_le_mul_of_nonneg_left (by exact_mod_cast hsD) (sq_nonneg t)).trans_eq hsq
  have hcost : (m * b + rankWidth) * t ≤ m * (Real.sqrt s - 7 / 100 * Real.sqrt D) * t := by
    apply mul_le_mul_of_nonneg_right _ ht.le
    nlinarith only [hrank, mul_le_mul_of_nonneg_left hgap hm]
  have hmain : (s : ℝ) * (t / Real.sqrt s) = t * Real.sqrt s := by
    calc
      _ = t * ((s : ℝ) / Real.sqrt s) := by ring
      _ = _ := by rw [hsqrt]
  rw [displacedCost, show 1 / (25 * Real.sqrt D) = t from rfl, dist_zero_right, norm_smul,
    Real.norm_eq_abs, abs_of_pos ht, norm_junctionDirection u hu hs, mul_one]
  nlinarith only [mul_le_mul_of_nonneg_left htotal hm, hcost,
    mul_le_mul_of_nonneg_left hquad hm, congrArg (m * ·) hmain, congrArg (m * ·) hunit]

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingBudget

/-!
# Balanced cuts and the selector cost

In Section 4.4 the first crossing tensor has (D) terminal indices and (p)
bridge indices. A balanced cut splits these into two groups. Once (D ≥ 441),
the bound (p ≤ 1.05 √D) ensures that one group can pay for its bridge wires
after the junction moves. The final estimate also pays for broadcasting the
choice of a summand to all (2D) terminals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

private theorem bridge_le_twentieth {D p : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) : (p : ℝ) ≤ D / 20 := by
  have h : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  nlinarith only [hp, mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (D : ℝ)),
    Real.mul_self_sqrt (Nat.cast_nonneg D)]

/-- Both groups in a balanced cut contain between thirty and seventy percent of the terminals. -/
theorem balanced_terminal_range {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    3 / 10 * (D : ℝ) ≤ s ∧ (s : ℝ) ≤ 7 / 10 * D := by
  have hlo' : (D : ℝ) + p ≤ 3 * (s + (b : ℝ)) := by exact_mod_cast hlo
  have hhi' : 3 * ((s : ℝ) + b) ≤ 2 * ((D : ℝ) + p) := by exact_mod_cast hhi
  have hb' : (b : ℝ) ≤ p := by exact_mod_cast hb
  have h := bridge_le_twentieth hD hp
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) b]

private theorem balanced_sqrt_sum {D s r : ℝ} (hD : 0 < D) (h : s + r = D)
    (hs : 3 / 10 * D ≤ s) (hr : 3 / 10 * D ≤ r) :
    13 / 10 * Real.sqrt D < Real.sqrt s + Real.sqrt r := by
  have hs₀ : 0 ≤ s := by linarith
  have hr₀ : 0 ≤ r := by linarith
  have hprod : 2 / 5 * D ≤ Real.sqrt s * Real.sqrt r := by
    rw [← Real.sqrt_mul hs₀]
    apply Real.le_sqrt_of_sq_le
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr hr),
      congrArg (D * ·) h, sq_nonneg D]
  apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
  nlinarith only [hD, h, hprod, Real.sq_sqrt hD.le, Real.sq_sqrt hs₀, Real.sq_sqrt hr₀]

/-- Either a balanced group or its complement satisfies the displacement margin (4.4). -/
theorem balanced_cut_side {D p s b : ℕ} (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D) (hs : s ≤ D) (hb : b ≤ p)
    (hlo : D + p ≤ 3 * (s + b)) (hhi : 3 * (s + b) ≤ 2 * (D + p)) :
    1 / 10 * Real.sqrt D ≤ Real.sqrt s - b ∨
      1 / 10 * Real.sqrt D ≤ Real.sqrt (D - s : ℕ) - (p - b : ℕ) := by
  obtain ⟨hlo', hhi'⟩ := balanced_terminal_range hD hp hb hlo hhi
  rw [Nat.cast_sub hs, Nat.cast_sub hb]
  have hd : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have h := balanced_sqrt_sum hd (show (s : ℝ) + (D - s) = D by ring) hlo' (by linarith)
  by_cases hside : 1 / 10 * Real.sqrt D ≤ Real.sqrt s - b
  · exact Or.inl hside
  · right
    linarith [Real.sqrt_nonneg (D : ℝ)]

/-- Rounding the rank index in (4.3) to an integral bit width costs at most one bit. -/
theorem rankBits_le {R m D : ℕ} (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    (Nat.clog 2 R : ℝ) ≤ 3 / 100 * m * Real.sqrt D := by
  rcases R with _ | R
  · simp
    positivity
  have hpos : 0 < ((R + 1 : ℕ) : ℝ) := by positivity
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hpos hrank
  rw [Real.logb_rpow (by norm_num) (by norm_num)] at hlog
  rw [← Real.natCeil_logb_natCast]
  have hr : 0 ≤ Real.logb 2 ((R + 1 : ℕ) : ℝ) :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le R))
  have hc := Nat.ceil_lt_add_one hr
  linarith

/-- The term word broadcast in (3.1) costs less than the displacement saves. The
bound on the number of terms counts both the crossing choices and the balanced cuts. -/
theorem strict_selector_budget {m D p L : ℕ} {c₀ w : ℝ} (hm : 0 < m) (hD : 441 ≤ D)
    (hp : (p : ℝ) ≤ 21 / 20 * Real.sqrt D)
    (hc : 6 * c₀ ^ 2 < 1 / 500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m)
    (hL : L ≤ 2 ^ (D + (D + p))) (hLpos : 0 < L)
    (hw : w ≤ 2 * D * m - m / 500) :
    w + 2 * D * Real.logb 2 L < 2 * D * m := by
  have hpm : p ≤ D := by
    have h : (p : ℝ) ≤ D := by linarith [bridge_le_twentieth hD hp, Nat.cast_nonneg (α := ℝ) D]
    exact_mod_cast h
  have hpow : (L : ℝ) ≤ (2 : ℝ) ^ (3 * D) := by
    exact_mod_cast hL.trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show D + (D + p) ≤ 3 * D by omega))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (show (0 : ℝ) < L by exact_mod_cast hLpos) hpow
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hlog
  push_cast at hlog
  have hsq := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) D) hdir 2
  rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)] at hsq
  have hbudget := mul_lt_mul_of_pos_right hc (show (0 : ℝ) < m by exact_mod_cast hm)
  nlinarith only [hw, hbudget, hsq, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) D)]

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationNumberField

/-!
# Good reduction of the fixed tensor constants

For a fixed tuple in a number field and a finite list of polynomial
nonvanishings, one integer clears denominators of the tuple and of the
reciprocals of the nonvanishings. At every prime away from this integer,
reducing the localized ring of integers preserves every polynomial identity
and every specified nonvanishing. The residue field has degree at most that
of the original number field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Specialization

open NumberField MvPolynomial
open scoped NumberField

universe u

/-- A prime of the ring of integers over `p` supplies a finite residue
field of cardinality at most `p^[K:ℚ]`. -/
theorem exists_residue_field (K : Type u) [Field K] [NumberField K]
    (p : ℕ) (hp : p.Prime) :
    ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E),
      Nat.card E ≤ p ^ Module.finrank ℚ K ∧ Nonempty (𝓞 K →+* E) := by
  have hz := Nat.prime_iff_prime_int.mp hp
  have : (Ideal.span {(p : ℤ)}).IsMaximal :=
    ((Ideal.span_singleton_prime hz.ne_zero).mpr hz).isMaximal (by simpa using hz.ne_zero)
  obtain ⟨P, hmax, hP⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 K)
    (Ideal.span {(p : ℤ)}) (by
      rw [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective ℤ (𝓞 K))]
      exact bot_le)
  let E := 𝓞 K ⧸ P
  let : Field E := Ideal.Quotient.field P
  have hmem : (p : 𝓞 K) ∈ P := by
    have h : (p : ℤ) ∈ P.under ℤ := hP ▸ Ideal.mem_span_singleton_self (p : ℤ)
    simpa only [Ideal.under, Ideal.mem_comap, map_natCast] using h
  have hzero : (p : E) = 0 := by
    simpa only [map_natCast] using (Ideal.Quotient.eq_zero_iff_mem.mpr hmem)
  refine ⟨E, inferInstance, (CharP.charP_iff_prime_eq_zero hp).mpr hzero, inferInstance, ?_,
    ⟨Ideal.Quotient.mk P⟩⟩
  have hdiv := Ideal.absNorm_dvd_absNorm_of_le ((Ideal.span_singleton_le_iff_mem _).mpr hmem)
  rw [Ideal.absNorm_span_natCast, RingOfIntegers.rank] at hdiv
  simpa [Ideal.absNorm_apply, Submodule.cardQuot_apply, E] using
    Nat.le_of_dvd (pow_pos hp.pos _) hdiv

/-- Integral polynomial evaluations commute with reduction of their arguments. -/
private theorem map_eval_int {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → R) (q : MvPolynomial ι ℤ) :
    f (eval₂Hom (Int.castRingHom R) x q) = eval₂Hom (Int.castRingHom S) (f ∘ x) q := by
  rw [map_eval₂Hom]
  congr 2
  exact Subsingleton.elim _ _

private theorem localize_constants {K : Type u} [Field K] [NumberField K] (s : Finset K) :
    ∃ (d : ℤ) (_ : d ≠ 0)
      (emb : Localization.Away (d : 𝓞 K) →+* K), Function.Injective emb ∧
        ∀ x ∈ s, x ∈ Set.range emb := by
  obtain ⟨d, hd, hds⟩ := exists_integral_multiples ℤ ℚ s
  let L := Localization.Away (d : 𝓞 K)
  let j := algebraMap (𝓞 K) K
  have hunit : IsUnit (j (d : 𝓞 K)) := by
    rw [map_intCast]
    exact isUnit_iff_ne_zero.mpr (Int.cast_ne_zero.mpr hd)
  let emb : L →+* K := IsLocalization.Away.lift _ hunit
  have hbase (z : 𝓞 K) : emb (algebraMap (𝓞 K) L z) = j z := IsLocalization.Away.lift_eq _ _ _
  have hinj : Function.Injective emb := by
    apply (IsLocalization.injective_iff_map_algebraMap_eq (Submonoid.powers (d : 𝓞 K)) emb).mpr
    intro x y
    constructor
    · exact congrArg emb
    · intro h
      rw [hbase, hbase] at h
      exact congrArg (algebraMap (𝓞 K) L) (Subtype.val_injective h)
  refine ⟨d, hd, emb, hinj, ?_⟩
  intro x hx
  let z : 𝓞 K := ⟨d • x, hds x hx⟩
  let inv : L := IsLocalization.Away.invSelf (d : 𝓞 K)
  have he : (d : K) * emb inv = 1 := by
    have h := congrArg emb (IsLocalization.Away.mul_invSelf (S := L) (d : 𝓞 K))
    simpa only [map_mul, hbase, map_intCast, map_one] using h
  refine ⟨algebraMap (𝓞 K) L z * inv, ?_⟩
  rw [map_mul, hbase]
  change (d • x) * emb inv = x
  rw [zsmul_eq_mul, mul_comm (d : K) x, mul_assoc, he, mul_one]

/-- Lemma 9.1 for fixed number-field constants. Outside the divisors of one
nonzero integer there is a common reduction of the tuple preserving all its
integral polynomial relations and the prescribed finite list of nonvanishings. -/
theorem exists_good_reduction {ι : Type*} [Fintype ι]
    (K : Type u) [Field K] [NumberField K] (x : ι → K)
    (tests : Finset (MvPolynomial ι ℤ))
    (htests : ∀ q ∈ tests, eval₂Hom (Int.castRingHom K) x q ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ ∀ p : ℕ, p.Prime → (¬ (p : ℤ) ∣ d) →
      ∃ (E : Type u) (_ : Field E) (_ : CharP E p) (_ : Finite E) (x' : ι → E),
        Nat.card E ≤ p ^ Module.finrank ℚ K ∧
        (∀ q : MvPolynomial ι ℤ, eval₂Hom (Int.castRingHom K) x q = 0 →
          eval₂Hom (Int.castRingHom E) x' q = 0) ∧
        ∀ q ∈ tests, eval₂Hom (Int.castRingHom E) x' q ≠ 0 := by
  classical
  let invTest := fun q => (eval₂Hom (Int.castRingHom K) x q)⁻¹
  let s := Finset.univ.image x ∪ tests.image invTest
  obtain ⟨d, hd, emb, hinj, hrange⟩ := localize_constants s
  let L := Localization.Away (d : 𝓞 K)
  choose y hy using fun i => hrange (x i) (Finset.mem_union_left _ (Finset.mem_image_of_mem x (Finset.mem_univ i)))
  have htuple : emb ∘ y = x := funext hy
  have hval (q : MvPolynomial ι ℤ) :
      emb (eval₂Hom (Int.castRingHom L) y q) = eval₂Hom (Int.castRingHom K) x q := by
    rw [map_eval_int, htuple]
  refine ⟨d, hd, ?_⟩
  intro p hp hpd
  obtain ⟨E, fE, cE, finE, hcard, ⟨g⟩⟩ := exists_residue_field K p hp
  have hg : IsUnit (g (d : 𝓞 K)) := by
    rw [map_intCast, isUnit_iff_ne_zero]
    exact fun h => hpd ((CharP.intCast_eq_zero_iff E p d).mp h)
  let red : L →+* E := IsLocalization.Away.lift _ hg
  refine ⟨E, fE, cE, finE, red ∘ y, hcard, ?_, ?_⟩
  · intro q hq
    have hz : eval₂Hom (Int.castRingHom L) y q = 0 := hinj ((hval q).trans (hq.trans (map_zero emb).symm))
    rw [← map_eval_int, hz, map_zero]
  · intro q hq
    obtain ⟨w, hw⟩ := hrange (invTest q) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hq))
    have hunit : eval₂Hom (Int.castRingHom L) y q * w = 1 := by
      apply hinj
      rw [map_mul, map_one, hval, hw]
      exact mul_inv_cancel₀ (htests q hq)
    have h := congrArg red hunit
    rw [map_mul, map_one, map_eval_int] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)

end Specialization

end BorderVNP
end Computability
end OAI

end
