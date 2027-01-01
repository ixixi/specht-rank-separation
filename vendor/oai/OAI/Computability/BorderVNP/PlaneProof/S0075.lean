module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import Mathlib.Tactic.Linarith
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.Algebra.BigOperators.Fin
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0040
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.VPVNP.RAMSerialization
public import OAI.Computability.BorderVNP.PlaneProof.S0069
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0031
public import Mathlib.Data.Nat.Size

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellTermCost

/-! # Costs of Boolean tests in a private cell program

The private interpreter pays for the unary representation of every read offset.
Temporary stack positions are included in the read bound. Boolean syntax is
compiled linearly without expanding an already-emitted subterm twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Number of nodes in a local Boolean expression. -/
def Term.nodes : Term → ℕ
  | .lit _ | .wire _ | .paramBit .. => 1
  | .not a => a.nodes+1
  | .and a b | .or a b => a.nodes+b.nodes+1

/-- Every named wire read by the expression lies at most at address `A`. -/
def Term.Bounded (e : List ℕ) (A : ℕ) : Term → Prop
  | .lit _ | .paramBit .. => True
  | .wire x => x.eval e ≤ A
  | .not a => a.Bounded e A
  | .and a b | .or a b => a.Bounded e A ∧ b.Bounded e A

/-- Length of the fully expanded private instruction stream in binary symbols. -/
def work (s : Stmt) (e : List ℕ) := (stream (s.expand e)).length

@[simp] theorem work_seq (a b : Stmt) (e : List ℕ) : work (.seq a b) e = work a e + work b e := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_fixed (o : Op) (e : List ℕ) : work (.fixed o) e = o.bits.length := by
  simp [work,Stmt.expand,stream]

@[simp] theorem work_flip (e : List ℕ) : work flip e = 8 := rfl

private theorem stream_flatMap {α : Type*} (l : List α) (f : α → List Op) :
    (stream (l.flatMap f)).length = (l.map fun i => (stream (f i)).length).sum := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [stream] at ih ⊢; omega

/-- Public sequence concatenation adds the lengths of the emitted binary programs. -/
theorem work_sequence (l : List Stmt) (e : List ℕ) :
    work (sequence l) e = (l.map fun s => work s e).sum := by
  simp [work,expand_sequence,stream_flatMap]

/-- The cost of a private lexical loop is the sum over its concrete iterations. -/
theorem work_loop (bound : NatExpr) (s : Stmt) (e : List ℕ) :
    work (.loop bound s) e = ((List.range (bound.eval e)).map (fun i => work s (i::e))).sum := by
  simp [work,Stmt.expand,stream_flatMap]

/-- Uniform per-element cost implies a linear bound on the summed loop work. -/
theorem sum_map_le {α : Type*} (l : List α) (f : α → ℕ) (B : ℕ) (h : ∀ i ∈ l, f i ≤ B) :
    (l.map f).sum ≤ l.length * B := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h₁ := h x List.mem_cons_self
    have h₂ := ih (fun a ha => h _ (.tail _ ha))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]; omega

/-- Bound a compiled loop by its number of iterations times a uniform body bound. -/
theorem work_loop_le (bound : NatExpr) (s : Stmt) (e : List ℕ) (B : ℕ)
    (h : ∀ i < bound.eval e, work s (i::e) ≤ B) : work (.loop bound s) e ≤ bound.eval e * B := by
  rw [work_loop]
  simpa using sum_map_le (List.range (bound.eval e)) _ B (fun i hi => h _ (List.mem_range.mp hi))

/-- Every emitted wire read is at the true offset including all pushed scratch
values. The private binary program has the following uniform length bound. -/
theorem Term.work_emit_le (t : Term) (e : List ℕ) (A d : ℕ) (h : t.Bounded e A) :
    work (t.emit d) e ≤ t.nodes * (A+d+t.nodes+20) := by
  induction t generalizing d with
  | lit b => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | paramBit a i => simp [emit,work,Stmt.expand,stream,Op.bits,nodes]
  | wire a =>
    change a.eval e ≤ A at h
    simp [emit,work,Stmt.expand,stream,Op.bits,NatExpr.eval,nodes]; omega
  | not a ih =>
    rw [emit,work_seq,work_flip]
    have ha := ih d h
    simp only [nodes]; nlinarith
  | and a b ha hb | or a b ha hb =>
    have h₁ := ha d h.1
    have h₂ := hb (d+1) h.2
    simp only [emit,work_sequence,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      work_fixed,work_flip,nodes]
    change _ ≤ (a.nodes+b.nodes+1)*(A+d+(a.nodes+b.nodes+1)+20)
    simp [Op.bits]
    nlinarith

/-- In a guard, all expression operands are private instructions; the final test adds
five binary symbols and does not move an external cable. -/
theorem Term.work_guard_le (t : Term) (e : List ℕ) {A N : ℕ} (hA : t.Bounded e A) (hN : t.nodes ≤ N) :
    work t.guard e ≤ N*(A+N+20)+5 := by
  rw [guard,work_seq,work_fixed]
  have h := t.work_emit_le e A 0 hA
  have hh := Nat.mul_le_mul hN (show A+0+t.nodes+20 ≤ A+N+20 by omega)
  change _ + 5 ≤ _
  omega

/-- A conjunction or disjunction of independently bounded tests has the same
address bound as its constituent tests. -/
theorem Term.bounded_any (ts : List Term) (e : List ℕ) (A : ℕ)
    (h : ∀ t ∈ ts, t.Bounded e A) : (Term.any ts).Bounded e A := by
  induction ts with
  | nil => trivial
  | cons t ts ih => exact ⟨h _ List.mem_cons_self, ih (fun j hj => h _ (.tail _ hj))⟩

/-- Node count for a disjunction with its terminal false leaf. -/
theorem Term.nodes_any (ts : List Term) : (Term.any ts).nodes = (ts.map Term.nodes).sum + ts.length + 1 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [Term.any,Term.nodes] at ih ⊢; omega

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseChecks

/-! # Compiling sparse equality ranges and zero pins into private instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Symbolic bit address of a copy and lane inside a bounded generator loop. -/
def Port.expr (p : Port) (i k : NatExpr) : NatExpr :=
  .add (.add (.lit p.base) (.mul i (.lit p.copyStride))) (.mul k (.lit p.laneStride))

@[simp] theorem Port.eval_expr (p : Port) (i k : NatExpr) (e : List ℕ) :
    (p.expr i k).eval e = p.atBit (i.eval e) (k.eval e) := rfl

/-- A deterministic compiler fragment checks a Boolean property and preserves the
value bank and accumulated sign for every following instruction stream. -/
def Checks (s : Stmt) (e : List ℕ) (test : (ℕ → Bool) → Bool) : Prop :=
  ∀ (ops : List Op) (f : Flags) (v : List Bool),
    value (s.expand e ++ ops) f v = value ops ⟨f.ok && test (lookup v), f.minus⟩ v

/-- A single expression guard checks precisely its truth value. -/
theorem term_checks (a : Term) (e : List ℕ) : Checks a.guard e (fun bank => a.eval e bank) :=
  a.value_guard e

private theorem flat_checks {α : Type*} (rows : List α) (emit : α → List Op)
    (test : α → (ℕ → Bool) → Bool)
    (h : ∀ i ∈ rows, ∀ ops (f : Flags) v, value (emit i ++ ops) f v =
      value ops ⟨f.ok && test i (lookup v), f.minus⟩ v) (ops : List Op) (f : Flags) (v : List Bool) :
    value (rows.flatMap emit ++ ops) f v =
      value ops ⟨f.ok && rows.all (fun i => test i (lookup v)), f.minus⟩ v := by
  induction rows generalizing f with
  | nil => simp
  | cons i is ih =>
    simp only [List.flatMap_cons, List.append_assoc, List.all_cons]
    rw [h i (by simp)]
    rw [ih (fun x hx => h x (by simp [hx]))]
    simp [Bool.and_assoc]

/-- Repeating a guard over an interval checks all copies in their original order. -/
theorem loop_checks (b : NatExpr) (s : Stmt) (e : List ℕ) (test : ℕ → (ℕ → Bool) → Bool)
    (h : ∀ i < b.eval e, Checks s (i :: e) (test i)) :
    Checks (.loop b s) e (fun bank => (List.range (b.eval e)).all fun i => test i bank) :=
  fun ops f v => flat_checks (List.range (b.eval e)) (fun i => s.expand (i :: e)) test
    (fun i hi => h i (List.mem_range.mp hi)) ops f v

/-- Concatenating a list of guard fragments conjoins their checks. -/
theorem sequence_checks {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (test : α → (ℕ → Bool) → Bool) (h : ∀ x ∈ xs, Checks (s x) e (test x)) :
    Checks (sequence (xs.map s)) e (fun bank => xs.all fun x => test x bank) := by
  intro ops f v
  rw [expand_sequence, List.flatMap_map]
  exact flat_checks xs _ test h ops f v

/-- One generator row handles every copy and lane of a zero-pinned range. -/
def zeroRow (copies lanes : ℕ) (p : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes) ((Term.wire (p.expr (.index 1) (.index 0))).not.guard))

/-- One generator row joins two repeated ranges lane for lane. -/
def equalRow (copies lanes : ℕ) (p q : Port) : Stmt :=
  .loop (.lit copies) (.loop (.lit lanes)
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))).guard)

/-- Acceptance of the emitted zero-pinning instructions is equivalent to the
pointwise condition on all designated addresses. -/
theorem zeroRow_correct (copies lanes : ℕ) (p : Port) (e : List ℕ) :
    Checks (zeroRow copies lanes p) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  apply term_checks

/-- Compiled equality rows test all designated bit equalities and leave every wire intact. -/
theorem equalRow_correct (copies lanes : ℕ) (p q : Port) (e : List ℕ) :
    Checks (equalRow copies lanes p q) e
      (fun bank => (List.range copies).all fun i => (List.range lanes).all fun k =>
        decide (bank (p.atBit i k) = bank (q.atBit i k))) := by
  apply loop_checks
  intro i _
  apply loop_checks
  intro k _
  simpa only [Term.eval_equal, Term.eval, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
    List.getD_cons_succ] using term_checks
    ((Term.wire (p.expr (.index 1) (.index 0))).equal (.wire (q.expr (.index 1) (.index 0)))) (k :: i :: e)

/-- The Boolean zero test is the semantic zero-pin record. -/
theorem zero_checks_iff (copies lanes : ℕ) (p : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k => !(bank (p.atBit i k))) =
      true ↔ zeroValid bank copies lanes p := by simp [zeroValid]

/-- The Boolean wire-pairing test is the semantic interval equality. -/
theorem equal_checks_iff (copies lanes : ℕ) (p q : Port) (bank : ℕ → Bool) :
    ((List.range copies).all fun i => (List.range lanes).all fun k =>
      decide (bank (p.atBit i k) = bank (q.atBit i k))) = true ↔ equalValid bank copies lanes p q := by
  simp [equalValid]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGuessBlock

/-! # Guessing and discharging finite private flag blocks

Guesses push bits in temporal order. Enumerating the resulting stacks instead
of the temporal words is a bijection. After checking a block the deterministic
discard code removes its slots without changing the sign or guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro

/-- A block of actual binary guess instructions sums once over every physical
top-of-stack vector, in the order in which offsets subsequently address it. -/
theorem value_guessBlock (n : ℕ) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (List.replicate n .guess ++ ops) f bank =
      ∑ x : Fin n → Bool, value ops f (List.ofFn x ++ bank) := by
  induction n generalizing ops with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', List.append_assoc, ih,
      ← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    simp [value, Fin.consEquiv, Finset.sum_add_distrib, add_comm]

/-- Failed acceptance remains zero through arbitrary guesses and later tests. -/
theorem value_failed (ops : List Op) (minus : Bool) (v : List Bool) :
    value ops ⟨false, minus⟩ v = 0 := by
  induction ops generalizing minus v with
  | nil => rfl
  | cons op ops ih =>
    cases op <;> simp [value, Op.effect, ih]

/-- One three-instruction fragment discards a top slot by replacing it with
the constant truth value and consuming that truth value as a successful guard. -/
def discardBlock (n : ℕ) : List Op :=
  (List.replicate n [.literal false, .nand, .guard]).flatten

/-- Discarding a block restores the untouched data and preserves both flags. -/
theorem value_discardBlock (pushed bank : List Bool) (ops : List Op) (f : Flags) :
    value (discardBlock pushed.length ++ ops) f (pushed ++ bank) = value ops f bank := by
  induction pushed with
  | nil => rfl
  | cons b xs ih =>
    change value (([.literal false, .nand, .guard] ++ discardBlock xs.length) ++ ops) f
      (b :: xs ++ bank) = _
    rw [List.append_assoc]
    cases b <;> cases f with | mk ok minus => cases ok <;> exact ih

end CellMacro

namespace CellSparse

/-- Stack lookup agrees with a finite vector at every address in the freshly
guessed prefix. The remaining stack may have arbitrary contents. -/
theorem lookup_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : Fin n) :
    lookup (List.ofFn x ++ tail) i.val = x i := by
  simp [lookup, List.head?_drop, List.getElem?_append_left, i.isLt]

/-- An offset past the guessed prefix reads the untouched continuation bank,
including the zero extension past its end. -/
theorem lookup_after_prefix {n : ℕ} (x : Fin n → Bool) (tail : List Bool) (i : ℕ) :
    lookup (List.ofFn x ++ tail) (n + i) = lookup tail i := by
  simp [lookup, List.drop_append, List.drop_eq_nil_of_le]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactOutcomes

/-!
# Exact finite outcomes of a clocked private tape call

Each terminating choice sequence occurs once, including a rejecting halt with
weight zero. The two slots of a binary instruction have different first bits
even when they run the same command.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape
open scoped BigOperators

variable {Q : Type*} {d : ℕ}

private def prepend (b : Bool) :
    (List Bool × TeamRAM.Sign) ↪ List Bool × TeamRAM.Sign where
  toFun x := (b :: x.1, x.2)
  inj' := by rintro ⟨xs, s⟩ ⟨ys, t⟩ h; simpa using h

private theorem prefix_disjoint (s t : Finset (List Bool × TeamRAM.Sign)) :
    Disjoint (s.map (prepend false)) (t.map (prepend true)) := by
  apply Finset.disjoint_left.mpr
  rintro _ hs ht
  obtain ⟨⟨xs, a⟩, _, rfl⟩ := Finset.mem_map.mp hs
  obtain ⟨⟨ys, b⟩, _, he⟩ := Finset.mem_map.mp ht
  change (true :: ys, b) = (false :: xs, a) at he
  simp at he

private theorem mem_prefix (b c : Bool) (xs : List Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) :
    (c :: xs, v) ∈ s.map (prepend b) ↔ b = c ∧ (xs, v) ∈ s := by
  constructor
  · intro h
    obtain ⟨⟨ys, u⟩, hm, he⟩ := Finset.mem_map.mp h
    change (b :: ys, u) = (c :: xs, v) at he
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ : (b = c ∧ ys = xs) ∧ u = v := by simpa using he
    exact ⟨rfl, hm⟩
  · rintro ⟨rfl, hm⟩
    exact Finset.mem_map.mpr ⟨(xs, v), hm, rfl⟩

private theorem nil_not_mem_prefix (b : Bool) (v : TeamRAM.Sign)
    (s : Finset (List Bool × TeamRAM.Sign)) : ([], v) ∉ s.map (prepend b) := by
  intro h
  obtain ⟨⟨xs, u⟩, _, he⟩ := Finset.mem_map.mp h
  change (b :: xs, u) = ([], v) at he
  simp at he

/-- The consumed choice strings and their terminal signs within the native clock. -/
def outcomes (P : Table Q d) : ℕ → Q → (Fin d → Track) → Finset (List Bool × TeamRAM.Sign)
  | 0, _, _ => ∅
  | f + 1, q, t => match P q (heads t) with
    | .halt accept neg => {([], sign (if accept then some neg else none))}
    | .one c => outcomes P f c.next (c.apply t)
    | .two l r => (outcomes P f l.next (l.apply t)).map (prepend false) ∪
        (outcomes P f r.next (r.apply t)).map (prepend true)

/-- A choice string and sign occur precisely when replay consumes that string and
returns the indicated sign. -/
theorem mem_outcomes_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (bits : List Bool) (v : TeamRAM.Sign) :
    (bits, v) ∈ outcomes P fuel q t ↔
      (evaluate P fuel q t bits).map (fun x => sign x.1) = some v := by
  induction fuel generalizing q t bits with
  | zero => simp [outcomes, evaluate]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s => cases bits <;> simp [outcomes, evaluate, op, eq_comm]
    | one c => simpa [outcomes, evaluate, op] using ih c.next (c.apply t) bits
    | two l r =>
      cases bits with
      | nil =>
        simp only [outcomes, evaluate, op, Finset.mem_union, nil_not_mem_prefix]
        simp
      | cons b bits =>
        simp only [outcomes, evaluate, op, Finset.mem_union, mem_prefix]
        cases b <;> simp [ih]

/-- The finite sum of the signed terminal weights is the native tape's path sum. -/
theorem sum_outcomes (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track) :
    ∑ x ∈ outcomes P fuel q t, x.2.value = TeamPrivateTape.paths P fuel q t := by
  induction fuel generalizing q t with
  | zero => simp [outcomes, TeamPrivateTape.paths]
  | succ f ih =>
    cases op : P q (heads t) with
    | halt a s =>
      cases a <;> cases s <;>
        simp [outcomes, TeamPrivateTape.paths, op, sign, TeamRAM.Sign.value, TeamTape.haltWeight]
    | one c => simpa [outcomes, TeamPrivateTape.paths, op] using ih c.next (c.apply t)
    | two l r =>
      simp only [outcomes, TeamPrivateTape.paths, op]
      rw [Finset.sum_union (prefix_disjoint _ _), Finset.sum_map, Finset.sum_map]
      exact congrArg₂ Int.add (ih _ _) (ih _ _)

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPaddingBalance

/-! # Translating balanced bit loads to the public interval capacities

The finite bit indicators in Lemma 8.2 count the exact live integer width
in the corresponding interval, including the bin with equal labels.
Rounding to the paper's next multiple of the fixed cube block width gives
a common capacity for every bin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {E C L : Type*} {m : ℕ}

/-- Public ordered pair of labels of a numbered cable. -/
def cablePair (ord : E ≃ Fin m) (src dst : E → C) (label : C → L) (i : Fin m) : L × L :=
  (label (src (ord.symm i)), label (dst (ord.symm i)))

/-- The balancing scan counts precisely the occupied interval positions. -/
theorem load_eq_balancing [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) (u v : L) :
    (load (cablePair ord src dst label) (width ∘ ord.symm) (u,v) : ℝ) =
      Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v) label := by
  let f (e : E) : ℝ := if label (src e) = u ∧ label (dst e) = v then 1 else 0
  have hh (b : Balancing.Bits width) :
      Balancing.hit (Balancing.cable (fun b : Balancing.Bits width => src b.1)
        (fun b : Balancing.Bits width => dst b.1) u v b) label = f b.1 := by
    simp [Balancing.hit, Balancing.cable, f, (distinct b.1).symm]
  rw [Balancing.load]
  simp only [hh]
  rw [Balancing.sum_bits width f]
  unfold load
  rw [Nat.cast_sum]
  apply Fintype.sum_equiv ord.symm
  intro i
  by_cases h : label (src (ord.symm i)) = u ∧ label (dst (ord.symm i)) = v <;>
    simp [binWidth, cablePair, f, h]

/-- Number of consecutive blocks in each ordered pair as in §8.2. -/
noncomputable def blocksFor (W : ℝ) (bc Z : ℕ) : ℕ := ⌈4*W/(bc*Z^2 : ℕ)⌉₊

/-- Rounding the public upper bound on the count provides the exact common
physical capacity needed by the interval embedding. -/
theorem load_le_blocks [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    (ord : E ≃ Fin m) (src dst : E → C) (width : E → ℕ) (label : C → L)
    (distinct : ∀ e, src e ≠ dst e) {W : ℝ} (hW : 0 ≤ W) {bc Z : ℕ}
    (hb : 0 < bc) (hZ : 0 < Z)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      label ≤ 4*W/(Z : ℝ)^2) (p : L × L) :
    load (cablePair ord src dst label) (width ∘ ord.symm) p ≤ blocksFor W bc Z * bc := by
  rcases p with ⟨u,v⟩
  have hcap : 4*W/(Z:ℝ)^2 ≤ (pairWidth W bc Z : ℝ) :=
    (div_le_iff₀ (by positivity)).mpr (pairWidth_bounds hW hb hZ).1
  have h := (load_eq_balancing ord src dst width label distinct u v).le.trans ((balanced u v).trans hcap)
  rw [pairWidth, Nat.mul_comm bc] at h
  exact_mod_cast h

/-- The load bound survives decoding integer label codes into their product
alphabet. Distinctness is required of the cells, not of their assigned labels. -/
theorem balanced_decode [Fintype E] [Fintype C] [DecidableEq C] [DecidableEq L]
    {A : Type*} [DecidableEq A] (decode : A ≃ L) (src dst : E → C) (width : E → ℕ)
    (code : C → A) (distinct : ∀ e, src e ≠ dst e) (bound : ℝ)
    (balanced : ∀ u v, Balancing.load (Balancing.cable
      (fun b : Balancing.Bits width => src b.1) (fun b : Balancing.Bits width => dst b.1) u v)
      code ≤ bound) (u v : L) :
    Balancing.load (Balancing.cable (fun b : Balancing.Bits width => src b.1)
      (fun b : Balancing.Bits width => dst b.1) u v) (decode ∘ code) ≤ bound := by
  have ord := Fintype.equivFin E
  rw [← load_eq_balancing ord _ _ _ _ distinct]
  have h := balanced (decode.symm u) (decode.symm v)
  rw [← load_eq_balancing ord _ _ _ _ distinct] at h
  simpa only [load, binWidth, cablePair, Function.comp_apply, Prod.mk.injEq,
    ← Equiv.eq_symm_apply] using h

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCubeNetwork

/-!
# Realizing the cube identity as tagged physical bit networks

For one packet of §8.2, the two external words of an antipodal pair
are attached to their respective cube vertices. Every supplied edge
has one shared bit word, even when several incident half-edge indices
occur in the local matrix notation. The labels name individual matrix
positions and therefore retain the multiplicities required in §11.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Crossing VPVNP.WireTensor VPVNP.MotifBase VPVNP.RAMSerialization
open Diagonal.CellEntries MvPolynomial
open scoped BigOperators Classical

variable {n b h K s D : ℕ}

/-- External ends of the antipodal pairs in an individual packet. -/
abbrev Ends (n : ℕ) := Vertex n × Bool

/-- In a selected term the only internal cables are the cube edges. Width zero
still has one possible word and contributes no communication cost. -/
def packetNetwork (D b s : ℕ) (u : Selector n K h) :
    Network D (Ends n) (fun _ => h*b) where
  Site := Vertex (n+1)
  Edge := Edge (n+1)
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := Prod.fst
  dst := head
  width := payload (onEdge s) u.2
  attach := fun p => if p.2 then stop p.1 else start p.1
  position := fun _ => 0
  in_ball := by simp

private def demandInput (x : Ports (fun _ : Ends n => h*b)) (v : Vertex (n+1)) :
    DemandBasis n b h v :=
  ⟨fun e _ => (wordBits _).symm (x (e,false)), fun e _ => (wordBits _).symm (x (e,true))⟩

/-- Read the matrix entry identified by the external antipodal words and
the local incident cube cables. -/
def packetTables {A : Type*} (label : TableEntry n b h K s → A) (D : ℕ)
    (u : Selector n K h) : (packetNetwork D b s u).Tables A := fun v y x =>
  label ⟨u, v,
    ⟨fun e hv => (wordBits _).symm (x ⟨(e,false), hv.symm⟩),
      fun e hv => (wordBits _).symm (x ⟨(e,true), hv.symm⟩)⟩,
    ⟨fun e hv => (wordBits _).symm (y ⟨e, Or.inl hv.symm⟩),
      fun e hv => (wordBits _).symm (y ⟨e, Or.inr hv.symm⟩)⟩⟩

variable {E : Type*} [CommRing E]

/-- The tensor contraction for a selected term is exactly the indicated
local linear map on the supply tensor. This reindexes the actual bit-word
assignments using the integer basis `Fin (2^width)`. -/
theorem packet_value (table : TableEntry n b h K s → E) (D : ℕ) (u : Selector n K h)
    (x : Ports (fun _ : Ends n => h*b)) :
    (packetNetwork D b s u).value (packetTables table D u) x =
      ∑ z : (e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e),
        ∏ v, table ⟨u,v,demandInput x v,edgeAssignment Prod.fst head z v⟩ := by
  let code : (packetNetwork D b s u).Assignment ≃
      (∀ e, Fin (2 ^ payload (onEdge s) u.2 e)) :=
    Equiv.piCongrRight fun _ => (wordBits _).symm
  exact Fintype.sum_equiv code _ _ fun _ => rfl

/-- A single packet, after ordinary summation over its selectors, realizes
exactly its antipodal equality checks. -/
theorem packet_sum (table : TableEntry n b h K s → E) (ht : ValidTables table) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u, (packetNetwork D b s u).value (packetTables table D u) x) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  simp_rw [packet_value]
  refine (ht.read (demandInput x)).trans ?_
  simp only [demandInput, Equiv.apply_eq_iff_eq]

/-- Label every selected position with one gadget-count event. Interpreting
the tagged contraction yields the cube identity over the formal parameter
ring, without evaluating the parameter variables. -/
theorem packet_sum_tagged {Param Gadget : Type*} (pos : TableEntry n b h K s → Gadget)
    (values : Gadget → E) (ht : ValidTables (values ∘ pos)) (D : ℕ)
    (x : Ports (fun _ : Ends n => h*b)) :
    (∑ u : Selector n K h, ∑ z : (packetNetwork D b s u).Assignment,
      interpret values (assignmentEntry (packetNetwork D b s u)
        (packetTables (fun i => gadget (Param := Param) (pos i)) D u) z x)) =
      ∏ e : Vertex n, if x (e,false) = x (e,true) then 1 else 0 := by
  have h := congrArg (C : E →+* MvPolynomial Param E) (packet_sum (values ∘ pos) ht D x)
  simpa only [Network.value, Network.read, assignmentEntry, packetTables, map_sum, map_prod,
    interpret_gadget, apply_ite C, map_one, map_zero, Function.comp_apply] using h

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchTargetBaseChange

/-! # Applying generic-target avoidance to the deformation component

A point of the graph over the original constants satisfies the extended graph relations
over the parameter field. This lets the single chosen constant target enforce chart
regularity and Jacobian nonsingularity on the actual generic deformation fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra K L]
  [Algebra T L] [IsScalarTower K T L] {m : ℕ}

private noncomputable def paramHomogeneous (j : Option (Fin m)) : MvPolynomial (Fin m) K :=
  j.elim 1 X

private noncomputable def graphNums (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → MvPolynomial (Fin m) K :=
  Sum.elim paramHomogeneous (fun i => Y i * paramHomogeneous k)

private theorem generic_graph_eq (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
    graphChartMap Y k p = aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (graphNums Y k i) /
      algebraMap _ _ (paramHomogeneous (K := K) k)) p := by
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have eq (j : Option (Fin m)) : inc (paramHomogeneous j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [paramHomogeneous, homogeneousParameters, inc]
  have hn : inc (paramHomogeneous k) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases k <;> simp [paramHomogeneous]
  rw [← graphChartAlgHom_toRingHom]
  change aeval (graphValues Y k) p = _
  congr 2
  funext j
  cases j with
  | inl j => exact (congrArg₂ (· / ·) (eq j) (eq k)).symm
  | inr i =>
    change inc (eval₂Hom C Y (X i)) = inc (Y i * paramHomogeneous k) / inc (paramHomogeneous k)
    rw [eval₂Hom_X', map_mul, mul_div_cancel_right₀ _ hn]

/-- A point over any common extension satisfying the base graph equations satisfies
the graph equations after extension of constants. -/
theorem graphChart_kernel_baseChange [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom) :
    RingHom.ker (graphChartMap (fun i => map (algebraMap K T) (Y i)) k) ≤
      RingHom.ker (aeval (R := T) z).toRingHom := by
  intro p hp
  let inc := algebraMap K T
  have hd (j : Option (Fin m)) : map inc (paramHomogeneous j) = paramHomogeneous j := by
    cases j <;> simp [paramHomogeneous]
  have hn (j) : graphNums (fun i => map inc (Y i)) k j = map inc (graphNums Y k j) := by
    cases j <;> simp [graphNums, hd]
  refine rational_kernel_baseChange (paramHomogeneous k) (graphNums Y k)
    (by cases k <;> simp [paramHomogeneous]) z ?_ p ?_
  · intro q hq
    apply hz
    change graphChartMap Y k q = 0
    rwa [generic_graph_eq]
  · change graphChartMap (fun i => map inc (Y i)) k p = 0 at hp
    rw [generic_graph_eq] at hp
    simp_rw [hn] at hp
    rw [hd]
    exact hp

/-- Good target values force both chart regularity and generic Jacobian nonsingularity
on points of the original constant-field graph. -/
theorem good_displacement_on_base_graph [Infinite K] (Y : I → MvPolynomial (Fin m) K)
    (k : Option (Fin m)) (t : T) (den : MvPolynomial (Fin m) T)
    (num : Fin m → MvPolynomial (Fin m) T) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L)
    (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval (R := K) z).toRingHom)
    (v : Fin m → T) (hv : eval v f ≠ 0) (hψ : ∀ i, aeval z (ψ i) = algebraMap T L (v i)) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  apply good_displacement_regular _ k t den num ψ f q he z (graphChart_kernel_baseChange Y k z hz)
  rw [funext hψ]
  have eq (p : MvPolynomial (Fin m) T) :
      aeval (fun i => algebraMap T L (v i)) p = algebraMap T L (eval v p) := by
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p i hp => simp [hp]
  rw [eq]
  exact (map_ne_zero_iff _ (algebraMap T L).injective).mpr hv

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBox

/-! # Sparse records for the repeated paid-term tensor

Every junction of a fixed paid term has one private directory entry. The local
public list stages each incident lane with one strided equality and invokes the
directory entry at all occurrences with a single box record. The reported
positions are addresses of the actual table entries of the shortening identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open Crossing Crossing.CellBox CellSparse
open scoped Classical

variable {D m j : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Canonical enumeration of the distinct local addresses, including zero-valued rows. -/
noncomputable def entryID (t : e.Entry) : Fin (Fintype.card e.Entry) := Fintype.equivFin e.Entry t

/-- Tag an actual table read with its position in the full gadget directory. -/
def ids (position : e.Entry → ℕ) (a : Fin e.count) : (e.net a).Tables ℕ :=
  fun v z x => position ⟨a,v,z,x⟩

variable (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

/-- The number of one-copy lanes at this site. -/
noncomputable abbrev arity := ∑ r, widths (e.net a) v r

/-- One-copy private factor with a fixed position ID for every possible bit row. -/
noncomputable def tableFactor : Factor :=
  factor (e.net a) (ids e position a) v (laneOrder (e.net a) v) Fin.val

/-- All public rows of one repeated internal site, followed by its one private box invocation. -/
noncomputable def siteDirectory (copies : ℕ) : Directory :=
  let d := arity e a v
  let b := copies*d
  ⟨[[tableFactor e position a v]],
    stageRecords copies b (src (widths (e.net a) v) copies) ++ [.box 0 b copies d], []⟩

/-- A fixed number of records, independently of the histogram count. -/
theorem recordCount (copies : ℕ) :
    (siteDirectory e position a v copies).records.length = arity e a v + 1 := by
  simp [siteDirectory,stageRecords_length]

private theorem records_valid_iff (copies : ℕ) (bank : ℕ → Bool) :
    (∀ r ∈ (siteDirectory e position a v copies).records,
      r.Valid (siteDirectory e position a v copies).boxes bank) ↔
    ∀ r ∈ stageRecords copies (copies*arity e a v) (src (widths (e.net a) v) copies),
      r.Valid (siteDirectory e position a v copies).boxes bank := by
  simp only [siteDirectory,List.mem_append,List.mem_singleton]
  constructor
  · exact fun h r hr => h r (Or.inl hr)
  · intro h r hr
    rcases hr with hr | rfl
    · exact h r hr
    · simp [Record.Valid]

private theorem terminalBound (u : Fin D × Bool) : ‖antipodalPosition u‖ ≤ 1 := by
  obtain ⟨i,b⟩ := u
  cases b <;> simp [antipodalPosition]

/-- Actual incident bits at this site in the physical paid profile's cable assignment. -/
noncomputable def data (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    Fin (p a) → Fin (arity e a v) → Bool :=
  fun i k => bankLanes e.net antipodalPosition terminalBound p y a v i
    ((laneOrder (e.net a) v).symm k)

/-- The two consecutive regions of the canonical assignment, one cable-major and one copy-major. -/
noncomputable def siteBank (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) : ℕ → Bool :=
  let w := widths (e.net a) v
  stageBank (copies := p a) (inputBank w (data e a v p y)) (p a*arity e a v) (src w (p a))

/-- The physical incident data have exactly one extension across the two allocated regions. -/
theorem valid_unique (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    let dir := siteDirectory e position a v (p a)
    let w := widths (e.net a) v
    (∀ r ∈ dir.records, r.Valid dir.boxes (siteBank e a v p y)) ∧
    ∀ bank, (∀ (i : Fin (p a)) (k : Fin (arity e a v)),
        bank ((src w (p a) k).atBit i.val 0) = data e a v p y i k) →
      (∀ r ∈ dir.records, r.Valid dir.boxes bank) →
      ∀ t < (p a*arity e a v) + (p a*arity e a v), bank t = siteBank e a v p y t := by
  dsimp only
  let w := widths (e.net a) v
  let old := inputBank w (data e a v p y)
  let base := p a * arity e a v
  let dir := siteDirectory e position a v (p a)
  have hs := stageBank_valid old base (src w (p a)) (fun i k => src_lt w i k) dir.boxes
  refine ⟨(records_valid_iff e position a v (p a) _).2 hs.2, fun bank hbits hrows => ?_⟩
  apply stageBank_unique old bank base (src w (p a)) (fun i k => src_lt w i k) _ dir.boxes
  · exact (records_valid_iff e position a v (p a) _).1 hrows
  · intro t ht
    obtain ⟨i,k,rfl⟩ := src_cover w ht
    exact (hbits i k).trans (inputBank_read w _ i k).symm

private theorem visits (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences =
      List.ofFn (fun i : Fin copies => (⟨tableFactor e position a v,
        copies * arity e a v + i.val * arity e a v,i.val⟩ : Occurrence)) := by
  simp only [Directory.occurrences, siteDirectory, List.flatMap_append]
  rw [show (stageRecords copies (copies * arity e a v) (src (widths (e.net a) v) copies)).flatMap _ =
      ([] : List Occurrence) from List.flatMap_eq_nil_iff.mpr (fun r hr => by
        obtain ⟨k,rfl⟩ := List.mem_ofFn.mp hr
        rfl)]
  simp only [List.nil_append,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.getD_cons_zero,
    List.map_cons,List.map_nil]
  rw [← List.map_eq_flatMap]
  apply List.ext_getElem <;> simp

/-- The selected actual table address for one occurrence of the internal site. -/
noncomputable def selectedEntry (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment)
    (i : Fin (p a)) : e.Entry :=
  let lanes := bankLanes e.net antipodalPosition terminalBound p y a v i
  ⟨a,v,(fun u l => lanes (.inl ⟨u,l⟩)),(fun u l => lanes (.inr ⟨u,l⟩))⟩

/-- All observations of the staged directory are exactly the selected shortening-table IDs. -/
theorem observations (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) :
    (siteDirectory e position a v (p a)).observations (siteBank e a v p y) =
      some (List.ofFn fun i => (false,some (position (selectedEntry e a v p y i)))) := by
  rw [Directory.observations,visits,List.ofFn_eq_map,List.mapM_map,List.ofFn_eq_map]
  let result (i : Fin (p a)) := (false,some (position (selectedEntry e a v p y i)))
  have h (i : Fin (p a)) : (tableFactor e position a v).observe (siteBank e a v p y)
        (p a * arity e a v + i.val * arity e a v) i.val = some (result i) := by
    rw [tableFactor,observe_factor]
    apply congrArg (fun z => some (false,some (localRow (e.net a) (ids e position a) v z)))
    funext l
    change stageBank (copies := p a) _ _ _
      (p a * arity e a v + i.val * arity e a v + ((laneOrder (e.net a) v) l).val) = _
    rw [Nat.add_assoc]
    simp only [stageBank, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left, packedBank_read,inputBank_read,data,Equiv.symm_apply_apply]
  change (List.finRange (p a)).mapM (fun i => (tableFactor e position a v).observe
    (siteBank e a v p y) (p a * arity e a v + i.val * arity e a v) i.val) = some _
  rw [funext h]
  exact List.mapM_pure (m := Option) (f := result)

/-- Evaluating those entry IDs gives the exact field-valued physical junction table. -/
theorem profile_read (p : Fin e.count → ℕ) (y : (e.profile j p).Assignment) (first : Fin D × Bool)
    (x : Ports (fun _ : Fin D × Bool => j*m)) :
    (e.profile j p).read (e.profileTables j p first) y x (.inr (.inr ⟨a,v⟩)) =
      ∏ i : Fin (p a), e.entry (selectedEntry e a v p y i) := rfl

/-- Per-site allocated bit count and privately expanded box visits, with no replication
of one-copy metadata. -/
theorem expandedCount (copies : ℕ) :
    (siteDirectory e position a v copies).occurrences.length +
      ((copies*arity e a v) + (copies*arity e a v)) = copies * (1 + 2*arity e a v) := by
  rw [visits,List.length_ofFn]
  ring

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellProfileBank

/-!
# Concrete assignment banks for physical profile sites

For the local comparison a bank can be laid out as a finite collection of
fixed-stride rows. Each row stores its blocks consecutively. Padding has the
unique default value false. This realizes the sparse records for every actual
assignment, including zero-width bundles and terms of multiplicity zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {R : Type*} [Fintype R]

/-- Rectangular slices addressed by sparse ports. -/
structure BankLayout (R : Type*) where
  /-- Number of blocks on each slice. -/
  copies : R → ℕ
  /-- Number of bits in each block. -/
  lanes : R → ℕ

/-- A fixed row stride containing every slice of the bank. -/
def BankLayout.stride (L : BankLayout R) := ∑ r, L.copies r * L.lanes r

/-- Explicit strided port for one slice. -/
noncomputable def BankLayout.port (L : BankLayout R) (r : R) : Port :=
  ⟨(Fintype.equivFin R r).val * L.stride, L.lanes r, 1⟩

/-- The physical block data stored at the addresses in a layout. -/
abbrev BankLayout.Data (L : BankLayout R) := ∀ r, Fin (L.copies r) → Fin (L.lanes r) → Bool

private theorem fits (L : BankLayout R) (r : R) : L.copies r * L.lanes r ≤ L.stride :=
  Finset.single_le_sum (fun i _ => Nat.zero_le (L.copies i * L.lanes i)) (Finset.mem_univ r)

private noncomputable def bitIndex (L : BankLayout R)
    (z : Σ r, Fin (L.copies r) × Fin (L.lanes r)) : Fin (Fintype.card R * L.stride) :=
  finProdFinEquiv (Fintype.equivFin R z.1, (finProdFinEquiv z.2).castLE (fits L z.1))

private theorem bitIndex_injective (L : BankLayout R) : Function.Injective (bitIndex L) := by
  rintro ⟨r, a⟩ ⟨s, b⟩ h
  have he := finProdFinEquiv.injective h
  have hrs : r = s := (Fintype.equivFin R).injective (congrArg Prod.fst he)
  subst s
  have hab : a = b := finProdFinEquiv.injective (Fin.ext (congrArg (fun z => z.2.val) he))
  subst b
  rfl

private theorem bitIndex_val (L : BankLayout R) (r : R) (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    (bitIndex L ⟨r, (i, k)⟩).val = (L.port r).atBit i k := by
  change k.val + L.lanes r * i.val + L.stride * (Fintype.equivFin R r).val =
    (Fintype.equivFin R r).val * L.stride + i.val * L.lanes r + k.val * 1
  ring

/-- Every active sparse address is in the allocated finite row bank. -/
theorem BankLayout.atBit_lt (L : BankLayout R) (r : R) (i : Fin (L.copies r))
    (k : Fin (L.lanes r)) : (L.port r).atBit i k < Fintype.card R * L.stride := by
  rw [← bitIndex_val L r i k]
  exact (bitIndex L ⟨r, (i,k)⟩).isLt

/-- Store all the slices and fill every unused bank address with zero. -/
noncomputable def BankLayout.bank (L : BankLayout R) (y : L.Data) : ℕ → Bool :=
  Function.extend (fun z => (bitIndex L z).val) (fun z => y z.1 z.2.1 z.2.2) (fun _ => false)

/-- Reading any lane at its sparse address returns the corresponding physical bit. -/
theorem BankLayout.bank_atBit (L : BankLayout R) (y : L.Data) (r : R)
    (i : Fin (L.copies r)) (k : Fin (L.lanes r)) :
    L.bank y ((L.port r).atBit i k) = y r i k := by
  rw [← bitIndex_val L r i k]
  exact (Fin.val_injective.comp (bitIndex_injective L)).extend_apply _ _ ⟨r, (i,k)⟩

variable {A j b : ℕ}

/-- Terminal rows for the selector, original input, and each compact feeder, respectively. -/
def terminalLayout (j b : ℕ) (p : Fin A → ℕ) : BankLayout (Unit ⊕ Unit ⊕ Fin A) where
  copies := Sum.elim (fun _ => j) (Sum.elim (fun _ => j) p)
  lanes := Sum.elim (fun _ => Nat.clog 2 A) (fun _ => b)

/-- With a genuine histogram the allocated row stride is linear in multiplicity.
It includes the selector, all original slots, and all compact term slots. -/
theorem terminalStride (j b : ℕ) (p : Fin A → ℕ) (hp : ∑ a, p a = j) :
    (terminalLayout j b p).stride = j * (Nat.clog 2 A + 2 * b) := by
  unfold BankLayout.stride
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_unique]
  change j * Nat.clog 2 A + (j * b + ∑ a, p a * b) = _
  rw [← Finset.sum_mul, hp]
  ring

/-- A terminal's three kinds of physical bit bundles in its sparse layout. -/
def terminalData (p : Fin A → ℕ) (s : Fin j → Fin (Nat.clog 2 A) → Fin 2)
    (f : ∀ a, Fin (p a) → Fin b → Bool) (x : Fin (j*b) → Bool) : (terminalLayout j b p).Data
  | .inl () => fun i k => finTwoEquiv (s i k)
  | .inr (.inl ()) => blocks x
  | .inr (.inr a) => f a

/-- The terminal descriptor expressed entirely in this layout's bit addresses. -/
noncomputable def canonicalTerminalRecord (j b : ℕ) (p : Fin A → ℕ) : Record :=
  let L := terminalLayout j b p
  terminalRecord j b p (L.port (.inl ())) (L.port (.inr (.inl ()))) (fun a => L.port (.inr (.inr a)))

/-- The canonical terminal bank realizes the physical predicate with no address-agreement premise. -/
theorem canonical_terminal_iff (boxes : List (List Factor)) (p : Fin A → ℕ)
    (s : Fin j → Fin (Nat.clog 2 A) → Fin 2) (f : ∀ a, Fin (p a) → Fin b → Bool)
    (x : Fin (j*b) → Bool) :
    (canonicalTerminalRecord j b p).Valid boxes ((terminalLayout j b p).bank (terminalData p s f x)) ↔
      terminalTest p s f x := by
  let L := terminalLayout j b p
  let y := terminalData p s f x
  have hs : selector (A := A) (j := j) (L.bank y) (L.port (.inl ())) = s := by
    funext i k
    exact congrArg finTwoEquiv.symm (L.bank_atBit y (.inl ()) i k) |>.trans (finTwoEquiv.symm_apply_apply _)
  have hf : feeders (b := b) p (L.bank y) (fun a => L.port (.inr (.inr a))) = f := by
    funext a i k
    exact L.bank_atBit y (.inr (.inr a)) i k
  have hx : external (j := j) (b := b) (L.bank y) (L.port (.inr (.inl ()))) = x := by
    apply blocks.injective
    funext i k
    rw [external, Equiv.apply_symm_apply]
    exact L.bank_atBit y (.inr (.inl ())) i k
  change profileValid (L.bank y) j _ _ _ _ ↔ _
  rw [terminal_record_iff, hs, hf, hx]

variable {P : Type} [Fintype P]

/-- The origin has one row of selector blocks per spoke. -/
def originLayout (P : Type) (j A : ℕ) : BankLayout P where
  copies := fun _ => j
  lanes := fun _ => Nat.clog 2 A

/-- Only the fixed number of terminal selector bundles enters the origin stride. -/
theorem originStride (j A : ℕ) : (originLayout P j A).stride =
    Fintype.card P * (j * Nat.clog 2 A) := by
  simp [originLayout, BankLayout.stride]

/-- The canonical origin bank realizes the physical predicate for every spoke assignment. -/
theorem canonical_origin_iff (boxes : List (List Factor)) (p : Fin A → ℕ) (first : P)
    (s : P → Fin j → Fin (Nat.clog 2 A) → Fin 2) :
    (∀ r ∈ originRecords j p first (originLayout P j A).port,
      r.Valid boxes ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k)))) ↔
      originTest first p s := by
  rw [origin_records_iff]
  have hs : (fun u => selector (j := j) (A := A)
      ((originLayout P j A).bank (fun u i k => finTwoEquiv (s u i k))) ((originLayout P j A).port u)) = s := by
    funext u i k
    exact congrArg finTwoEquiv.symm ((originLayout P j A).bank_atBit _ u i k) |>.trans
      (finTwoEquiv.symm_apply_apply _)
  rw [hs]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveBoxPole

/-! # Pole and bit bounds for the box tests of §10.2

Expand each ratio of a box monomial by the chart Jacobian at the actual DVR.
Its bounded eliminant controls the order even when a coordinate has a pole.
The finite-field basis scalar and the derivative of the regular deformation
parameter then give the same bound for the differential used in the pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open Residue ResidueBox ResiduePins Residue.JetRing Module

/-- Expansion of the evaluated chart Jacobian determinant agrees with evaluating
that same determinant in the completion. -/
theorem map_chartJacobian_det {E K L σ : Type*} [Field E] [Field K] [Field L]
    [Fintype σ] [DecidableEq σ] (φ : E →+* K) (ρ : K →+* L) (t : K) (x : σ → K)
    (g : σ → MvPolynomial (Option σ) E) :
    ρ (chartJacobian φ (fun i => i.elim t x) g).det =
      (chartJacobian (ρ.comp φ) (fun i => i.elim (ρ t) (ρ ∘ x)) g).det := by
  rw [ρ.map_det]
  congr 1
  ext i j
  change ρ (MvPolynomial.eval₂Hom φ _ _) = MvPolynomial.eval₂Hom _ _ _
  rw [MvPolynomial.map_eval₂Hom]
  congr 2
  funext k
  cases k <;> rfl

set_option maxHeartbeats 1000000 in
/-- The pole bound for every concrete differential `b x^α t^j dt/J`
in the finite residue-pin basis, including negative time powers. -/
theorem box_test_pole_bound {E L σ β : Type*} [Field E] [Finite E] [Field L]
    [Algebra E L] [Algebra (Polynomial E) L] [Algebra (FractionRing (Polynomial E)) L]
    [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) L] [Fintype σ] [DecidableEq σ]
    (V : ValuationSubring L) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
    [CharP V p] [CharP (IsLocalRing.ResidueField V) p] [Finite (IsLocalRing.ResidueField V)]
    [Algebra (ZMod p) E] (s : V) (hs : Irreducible s) (t : Lˣ)
    (ht : (t : L) = algebraMap (Polynomial E) L Polynomial.X) (h0 : (t : L) ∈ V.nonunits)
    (x : σ → L) (R : σ → Polynomial (Polynomial E))
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (hne : ∀ i, R i ≠ 0) (hroot : ∀ i,
      Polynomial.aeval (x i) ((R i).map (algebraMap (Polynomial E) (FractionRing (Polynomial E)))) = 0)
    (C : ℕ) (hC : ∀ i, (R i).natDegree ≤ C) (g : σ → MvPolynomial (Option σ) E)
    (H D : ℕ) (B : Basis β (ZMod p) E)
    (hQ : ∀ e : {a : Exponent σ // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D) ∧
      Q.eval₂ (algebraMap (Polynomial E) L)
        ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) /
          (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det) = 0) :
    let ρ := branchLaurentExpansion p s hs L
    let φ := ρ.comp (algebraMap E L)
    let τ := Units.map ρ.toMonoidHom t
    let J := (chartJacobian φ (fun i => i.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det
    ∀ i : Index β σ H, -((D * C ^ Fintype.card σ : ℕ) : ℤ) ≤
      (evaluate φ (ρ ∘ x) τ (test B i) * (LaurentSeries.derivative (IsLocalRing.ResidueField V) (τ : LaurentSeries _) / J)).order := by
  let ρ := branchLaurentExpansion p s hs L
  let τ := Units.map ρ.toMonoidHom t
  let φ := ρ.comp (algebraMap E L)
  let J := (chartJacobian (algebraMap E L) (fun i => i.elim (t : L) x) g).det
  have fin := (finrank_le_of_bivariate_eliminants x R hgen hne hroot C hC).1
  have ht₀ := ht ▸ h0
  have hτ : 0 < (ρ (t : L)).order := by
    rw [ht]
    exact (completed_order_le_degree V p s hs ht₀).1
  dsimp only
  intro i
  obtain ⟨Q, hneQ, hD, hw⟩ := hQ i.2
  let w := (t : L) ^ (i.2.val none) * (∏ k, x k ^ (i.2.val (some k)).toNat) / J
  have hp := completed_eliminant_pole_bound V p s hs ht₀ x R hgen hne hroot C hC Q hneQ D hD w hw
  have h := order_bound_of_test_differential φ (B i.1) (ρ (t : L)) (ρ w) hτ _ hp
  rw [evaluate_test]
  change _ ≤ (φ (B i.1) * (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) *
    (LaurentSeries.derivative (IsLocalRing.ResidueField V) (ρ (t : L)) / (chartJacobian φ _ g).det)).order
  have hJ : ρ J = (chartJacobian φ (fun j => j.elim (τ : LaurentSeries _) (ρ ∘ x)) g).det :=
    map_chartJacobian_det (algebraMap E L) ρ (t : L) x g
  rw [← hJ]
  have he : ρ w = (↑(τ ^ i.2.val none) * ∏ k, ρ (x k) ^ (i.2.val (some k)).toNat) / ρ J := by
    simp only [w, map_div₀, map_mul, map_zpow₀, map_prod, map_pow, Units.val_zpow_eq_zpow_val]
    rfl
  rw [he] at h
  simpa only [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm, J] using h

/-- The first extraction power used by the residue matrices takes at most the
sum of the bit bounds for the field, the parameter degree and all coordinate degrees. -/
theorem pin_power_bit_bound {q k D C h a b c : ℕ} (hk : k ≤ 2 ^ a) (hD : D ≤ 2 ^ b)
    (hC : C ≤ 2 ^ c) (hq : q ≤ k * max (D * C ^ h) 1) :
    Nat.clog 2 q ≤ a + b + c * h := by
  apply Nat.clog_le_of_le_pow
  rw [Nat.add_assoc, pow_add, pow_add, pow_mul]
  refine hq.trans (Nat.mul_le_mul hk (max_le ?_ ?_))
  · exact Nat.mul_le_mul hD (Nat.pow_le_pow_left hC _)
  · exact Nat.one_le_iff_ne_zero.mpr (by positivity)

end Branch

end BorderVNP
end Computability
end OAI

end
