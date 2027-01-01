module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0068
public import OAI.Computability.BorderVNP.PlaneProof.S0059
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0089

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellProfileGenerator

/-!
# The compiled private profile checker

The loops use original copy order, candidate count order, and lane order. Original
data wires start after the auxiliary prefix, and rank flags select the precise
destination copy. The program stores each copy-loop body once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Profile

open Prefix
open scoped Classical

/-- Conjunctive compiled test for a proposition about an immutable value bank. -/
def Tests (s : Stmt) (e : List ℕ) (P : (ℕ → Bool) → Prop) : Prop :=
  Checks s e fun bank => decide (P bank)

private theorem tests_congr {s : Stmt} {e : List ℕ} {p q : (ℕ → Bool) → Prop}
    (h : Tests s e p) (he : ∀ b, p b ↔ q b) : Tests s e q :=
  checks_congr h (fun bank => by simp only [he bank])

private theorem tests_term (a : Term) (e : List ℕ) (P : (ℕ → Bool) → Prop)
    (h : ∀ b, a.eval e b = true ↔ P b) : Tests a.guard e P :=
  checks_congr (term_checks a e) (fun b => Bool.eq_iff_iff.mpr (by rw [decide_eq_true_eq]; exact h b))

private theorem tests_loop (n : ℕ) (s : Stmt) (e : List ℕ) (P : ℕ → (ℕ → Bool) → Prop)
    (h : ∀ i < n, Tests s (i::e) (P i)) :
    Tests (.loop (.lit n) s) e (fun b => ∀ i < n, P i b) :=
  checks_congr (loop_checks (.lit n) s e (fun i b => decide (P i b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq,NatExpr.eval]))

private theorem tests_seq {a b : Stmt} {e : List ℕ} {P Q : (ℕ → Bool) → Prop}
    (h : Tests a e P) (j : Tests b e Q) : Tests (.seq a b) e (fun v => P v ∧ Q v) :=
  checks_congr (seq_checks h j) fun v => by simp

private theorem tests_list {α : Type*} (xs : List α) (s : α → Stmt) (e : List ℕ)
    (P : α → (ℕ → Bool) → Prop) (h : ∀ x ∈ xs, Tests (s x) e (P x)) :
    Tests (sequence (xs.map s)) e (fun b => ∀ x ∈ xs, P x b) :=
  checks_congr (sequence_checks xs s e (fun x b => decide (P x b)) h)
    (fun b => Bool.eq_iff_iff.mpr (by simp only [List.all_eq_true,decide_eq_true_eq]))

/-- Data-bank lookup after the separately guessed auxiliary prefix. -/
def data (off : ℕ) (b : ℕ → Bool) : ℕ → Bool := fun j => b (off+j)

/-- Physical address expression for one original port after the auxiliary prefix. -/
def portExpr (off : ℕ) (p : Port) (i k : NatExpr) := NatExpr.add (.lit off) (p.expr i k)

/-- The selector match test reads its little-endian lanes and checks even the high
bits of the constant term code. -/
def selectTerm (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) : Term :=
  wordIs ((List.range w).map fun k => portExpr off p i (.lit k)) t

private theorem word_shift (bank : ℕ → Bool) (off : ℕ) (js : List ℕ) :
    word bank (js.map (off+·)) = word (data off bank) js := by
  induction js with
  | nil => rfl
  | cons j js ih => cases h : bank (off+j) <;> simp [word,data,ih,h]

/-- Interpreting the match predicate is equality to the true selector label. -/
theorem selectTerm_correct (off : ℕ) (p : Port) (w t : ℕ) (i : NatExpr) (e : List ℕ) (b : ℕ → Bool) :
    (selectTerm off p w t i).eval e b = true ↔ label (data off b) p w (i.eval e) = t := by
  rw [selectTerm,wordIs_correct,label,← word_shift]
  simp [Port.lanes,List.map_map,Function.comp_def,portExpr,NatExpr.eval]

/-- Every copy's selector must name one of the actual terms. -/
def rangeGen (off copies : ℕ) (s : Port) (w terms : ℕ) : Stmt :=
  .loop (.lit copies) ((Term.any ((List.range terms).map fun t => selectTerm off s w t (.index 0))).guard)

private theorem rangeGen_checks (off copies : ℕ) (s : Port) (w terms : ℕ) (e : List ℕ) :
    Tests (rangeGen off copies s w terms) e (fun b => ∀ i < copies, label (data off b) s w i < terms) := by
  apply tests_loop
  intro i _
  apply tests_term
  intro b
  simp only [Term.eval_any, List.any_eq_true, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_,⟨t,ht,rfl⟩, hm⟩
    have he := (selectTerm_correct ..).mp hm
    change label (data off b) s w i = t at he
    omega
  · intro h
    refine ⟨_, ⟨label (data off b) s w i,h,rfl⟩, (selectTerm_correct ..).mpr rfl⟩

/-- Generate one auxiliary prefix table and check its final count. An advertised
count beyond the table cap fails immediately. -/
def termGen (base off copies : ℕ) (s : Port) (w t advertised : ℕ) : Stmt :=
  let origin := termBase base copies t
  .seq (generator origin copies copies (selectTerm off s w t))
    ((if advertised ≤ copies then flagTerm origin copies (.lit copies) (.lit advertised) else .lit false).guard)

private theorem termGen_checks (base off copies : ℕ) (s : Port) (w t advertised : ℕ) (e : List ℕ) :
    Tests (termGen base off copies s w t advertised) e
      (fun b => CountCheck (data off b) copies s w t advertised (bankFlags b base copies)) := by
  apply tests_seq
  · apply generator_checks
    intro bank i
    apply Bool.eq_iff_iff.mpr
    rw [selectTerm_correct, selects, decide_eq_true_eq]
    rfl
  · apply tests_term
    intro b
    by_cases h : advertised ≤ copies <;> simp [h,Term.eval,flagTerm,address,bankFlags,NatExpr.eval]

/-- The one-lane comparison conditional on the selector and its active rank. -/
def laneTest (base off copies : ℕ) (s : Port) (w : ℕ) (r : Route) : Term :=
  let i := NatExpr.index 2
  let k := NatExpr.index 1
  let lane := NatExpr.index 0
  let enabled := (selectTerm off s w r.term i).and (flagTerm (termBase base copies r.term) copies i k)
  enabled.implies ((Term.wire (portExpr off r.original i lane)).equal (.wire (portExpr off r.compact k lane)))

/-- One route record checks each occupied rank/copy pair using the forced flag
at the strictly earlier prefix. Lane comparisons are separate instructions. -/
def routeGen (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) : Stmt :=
  .seq ((Term.lit (decide (r.term < terms))).guard) (.loop (.lit copies)
    (.loop (.lit (copies+1)) (.loop (.lit r.lanes) (laneTest base off copies s w r).guard)))

private theorem implies_eval (a b : Term) (e : List ℕ) (v : ℕ → Bool) :
    (a.implies b).eval e v = true ↔ (a.eval e v = true → b.eval e v = true) := by
  cases ha : a.eval e v <;> simp [Term.implies,Term.eval,ha]

private theorem routeGen_checks (base off copies : ℕ) (s : Port) (w terms : ℕ) (r : Route) (e : List ℕ) :
    Tests (routeGen base off copies s w terms r) e
      (fun b => RouteCheck (data off b) copies s w terms (bankFlags b base copies) r) := by
  apply tests_seq
  · apply tests_term; intro b; simp [Term.eval]
  · apply tests_congr (tests_loop copies _ e (fun i b => ∀ k < copies+1, ∀ l < r.lanes,
      label (data off b) s w i = r.term → bankFlags b base copies r.term i k = true →
        data off b (r.original.atBit i l) = data off b (r.compact.atBit k l)) ?_)
    · intro b; simp only [Nat.lt_succ_iff]
    · intro i _
      apply tests_loop
      intro k _
      apply tests_loop
      intro l _
      apply tests_term
      intro b
      simp only [laneTest,implies_eval,Term.eval, Bool.and_eq_true, selectTerm_correct, Term.eval_equal,
        decide_eq_true_eq, eval_flagTerm, portExpr, Port.eval_expr, NatExpr.eval, List.getD_cons_zero,
        List.getD_cons_succ, bankFlags, data, and_imp]

/-- Full compact descriptor for the private profile tests. -/
def profileGen (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ) (routes : List Route) : Stmt :=
  .seq (rangeGen off copies s w hist.length) (.seq
    (sequence (hist.zipIdx.map fun p => termGen base off copies s w p.2 p.1))
    (sequence (routes.map (routeGen base off copies s w hist.length))))

/-- The compact generator checks all and only the profile constraints, including
the uniquely forced private count flags, and preserves the bank for its continuation. -/
theorem profileGen_checks (base off copies : ℕ) (s : Port) (w : ℕ) (hist : List ℕ)
    (routes : List Route) (e : List ℕ) :
    Tests (profileGen base off copies s w hist routes) e
      (fun b => Accept (data off b) copies s w hist routes (bankFlags b base copies)) := by
  apply tests_seq (rangeGen_checks off copies s w hist.length e)
  apply tests_seq
  · apply tests_congr (tests_list hist.zipIdx (fun p => termGen base off copies s w p.2 p.1) e
      (fun p b => CountCheck (data off b) copies s w p.2 p.1 (bankFlags b base copies))
      (fun p _ => termGen_checks base off copies s w p.2 p.1 e))
    intro b
    constructor
    · intro h t
      exact h (hist[t],t.val) (List.mem_zipIdx_iff_getElem?.mpr (by simp))
    · rintro h ⟨v,i⟩ hm
      obtain ⟨hi,he⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp hm)
      change hist[i] = v at he
      change CountCheck (data off b) copies s w i v (bankFlags b base copies)
      rw [← he]
      exact h ⟨i,hi⟩
  · apply tests_list
    intro r _
    exact routeGen_checks base off copies s w hist.length r e

end CellSparse.Profile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrefixCost

/-! # Explicit private clock bounds for one-hot prefix tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse
open CellMacro (stream)

@[simp] theorem Term.nodes_weaken (t : Term) : t.weaken.nodes = t.nodes := by
  induction t <;> simp [weaken,nodes, *]

@[simp] theorem Term.bounded_weaken (t : Term) (e : List ℕ) (k A : ℕ) :
    t.weaken.Bounded (k::e) A ↔ t.Bounded e A := by
  induction t <;> simp [weaken,Bounded, *]

@[simp] theorem Term.nodes_equal (a b : Term) : (a.equal b).nodes = 2*a.nodes+2*b.nodes+5 := by
  simp [equal,nodes]; omega

@[simp] theorem Term.bounded_equal (a b : Term) (e : List ℕ) (A : ℕ) :
    (a.equal b).Bounded e A ↔ a.Bounded e A ∧ b.Bounded e A := by
  simp [equal,Bounded]

/-- Uniform cost of one expression guard in a private program. -/
def guardCost (A N : ℕ) := N*(A+N+20)+5

namespace Prefix

@[simp] theorem nodes_flagTerm (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).nodes = 1 := rfl

@[simp] theorem bounded_flagTerm (base cap : ℕ) (i k : NatExpr) (e : List ℕ) (A : ℕ) :
    (flagTerm base cap i k).Bounded e A ↔ address base cap (i.eval e) (k.eval e) ≤ A := Iff.rfl

/-- Initialize a complete row in one guard per candidate. -/
theorem initGen_work_le (base cap A N : ℕ) (e : List ℕ) (hN : 2 ≤ N)
    (hA : ∀ k ≤ cap, address base cap 0 k ≤ A) :
    work (initGen base cap) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  change (stream (if k=0 then _ else _)).length ≤ _
  split
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp; omega
  · apply Term.work_guard_le
    · exact hA k (by omega)
    · simp [Term.nodes]; omega

/-- Each count candidate of a single symbolic row costs one local expression
guard. The bound charges the true address of every selected flag. -/
theorem stepGen_work_le (base cap A N : ℕ) (i : NatExpr) (m : Term) (e : List ℕ)
    (hm : m.Bounded e A) (hn : 4*m.nodes+19 ≤ N)
    (ha : ∀ k ≤ cap, address base cap (i.eval e) k ≤ A ∧ address base cap (i.eval e+1) k ≤ A) :
    work (stepGen base cap i m) e ≤ (cap+1)*guardCost A N := by
  apply work_loop_le
  intro k hk
  change k < cap+1 at hk
  have h₁ := (ha k (by omega)).1
  have h₂ := (ha k (by omega)).2
  have h₃ := (ha (k-1) (by omega)).1
  change (stream (if k=0 then _ else _)).length ≤ _
  split <;> apply Term.work_guard_le
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega
  · simp [rowTest,Term.Bounded,Term.bounded_weaken,hm,h₁,h₂,h₃,NatExpr.eval]
  · simp [rowTest,Term.nodes]; omega

/-- A complete prefix table requires exactly one guard per rectangular candidate
slot, with the same upper bound for initialization and each transition. -/
theorem generator_work_le (base copies cap A N : ℕ) (m : NatExpr → Term) (e : List ℕ)
    (hm : ∀ i < copies, (m (.index 0)).Bounded (i::e) A) (hn : 4*(m (.index 0)).nodes+19 ≤ N)
    (ha : ∀ i ≤ copies, ∀ k ≤ cap, address base cap i k ≤ A) :
    work (generator base copies cap m) e ≤ (copies+1)*(cap+1)*guardCost A N := by
  rw [generator, work_seq]
  have h₀ := initGen_work_le base cap A N e (by omega) (ha 0 (Nat.zero_le _))
  have hs := work_loop_le (.lit copies) (stepGen base cap (.index 0) (m (.index 0))) e
    ((cap+1)*guardCost A N) (fun i hi => stepGen_work_le base cap A N _ _ _ (hm i hi) hn
      (fun k hk => ⟨ha i hi.le k hk, ha (i+1) hi k hk⟩))
  change _ ≤ copies*((cap+1)*guardCost A N) at hs
  rw [Nat.succ_mul, Nat.add_mul, Nat.mul_assoc]
  omega

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalTally

/-! # Team-owned parameter and gadget tallies for an actual cube path

A weighted host site can hold several original parameter occurrences. All
of them are read from the separated end words. The chosen cube entries add
only scalar multiplicities, at the team owning their concrete product-alphabet
label. Reconstructing the team tallies recovers the polynomial weight of
each passing path, including paths with a zero-valued selected table entry.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 768

variable {n d blocks b h K s D B : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Team Param Gadget E : Type*} [Fintype Team] [Fintype Param] [Fintype Gadget] [Field E]
variable {N : Network D P bits} {cell : N.Site → Cell}
variable (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (tags : N.Tables (Entry Param Gadget))
variable (x : Ports bits) (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Independent original host-site cable words read on the path. -/
noncomputable def pathEdges (a : Path N cell n d blocks b h K s) : PowerSites.LocalEdges N :=
  fun v i => siteWord N cell v i a.1 (fun dir bit => readEnd a.2.1 a.2.2.1 dir (slot bit))

/-- The chosen scalar event at one packet and one cube vertex. -/
noncomputable def pathExtra (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : Entry Param Gadget :=
  (packetNetwork D b s (a.2.2.2.1 pv.1)).read
    (packetTables (fun g => gadget (Param := Param) (pos pv.1 g)) D (a.2.2.2.1 pv.1))
    (a.2.2.2.2 pv.1) (a.2.2.1 pv.1) pv.2

omit [Fintype Cell] [DecidableEq Cell] [Fintype Param] [Fintype Gadget] in
private theorem pathExtra_scalar (a : Path N cell n d blocks b h K s)
    (pv : Packet n d blocks × Vertex (n+1)) : (counters (pathExtra (Param := Param) pos a pv)).1 = 0 := rfl

omit [Fintype Param] [Fintype Gadget] in
/-- A passing path has exactly the product of its original cell factors
and the individual selected cube-position tags. -/
theorem pathTag_eq_product (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    pathTag N cell slot tags x pos a =
      (∏ v, tags v (pathEdges slot a v) (fun p => x p.val)) * ∏ pv, pathExtra pos a pv := by
  have eq : ∏ pv, pathExtra (Param := Param) pos a pv =
      ∏ i, assignmentEntry (packetNetwork D b s (a.2.2.2.1 i))
        (packetTables (fun g => gadget (Param := Param) (pos i g)) D (a.2.2.2.1 i))
        (a.2.2.2.2 i) (a.2.2.1 i) := Fintype.prod_prod_type _
  rw [eq]
  unfold pathTag globalEntry host at hpass ⊢
  split_ifs at hpass ⊢
  · exact congrArg (· * _) (Fintype.prod_fiberwise cell (fun v => tags v (pathEdges slot a v) (fun p => x p.val)))
  · simp at hpass

/-- Ownership of the actual physical factors for the chosen minimizing
coordinate. Both an original cell site and a cube vertex route by their
symbol in that coordinate. -/
def pathOwner (label : Cell → Label (n+1) d) (team : Fin d → Team)
    (a : Path N cell n d blocks b h K s) : N.Site ⊕ (Packet n d blocks × Vertex (n+1)) → Team :=
  let i := chosen b s a.2.2.2.1
  Sum.elim (fun v => team (label (cell v) i)) (fun pv => team (vertexLabel pv.1 pv.2 i))

variable (words : PowerWords Team Param Gadget B N tags)
variable (label : Cell → Label (n+1) d) (team : Fin d → Team)

/-- Distributed tallies, using precisely one slot for each original weighted
occurrence, even when several occur in the same packed host box. -/
noncomputable def pathTally (a : Path N cell n d blocks b h K s) : Tally Team Param Gadget B :=
  words.localTally (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a) (pathOwner label team a)

/-- Each passing path's polynomial is the monomial reconstructed from its
team-owned multiplicities and original binary power choices. -/
theorem interpret_path_tally (values : Gadget → E) (a : Path N cell n d blocks b h K s)
    (hpass : pathTag N cell slot tags x pos a ≠ 0) :
    interpret values (pathTag N cell slot tags x pos a) =
      monomial (pathTally slot tags x pos words label team a).exponents
        ((pathTally slot tags x pos words label team a).coefficient values) := by
  have eq := pathTag_eq_product slot tags x pos a hpass
  rw [eq]
  exact words.interpret_local_product (pathEdges slot a) (fun _ p => x p.val) (pathExtra pos a)
    (pathOwner label team a) values (pathExtra_scalar pos a) (eq ▸ hpass)

/-- The actual polynomial contraction as the passing, team-tallied path sum. -/
theorem value_eq_tallied_paths (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ Finset.univ.filter (fun a => pathTag N cell slot tags x pos a ≠ 0),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  rw [value_eq_physical_paths N cell slot tags x pos values ht, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases hz : pathTag N cell slot tags x pos a = 0
  · simp [hz]
  · rw [ite_eq_left hz]
    exact interpret_path_tally slot tags x pos words label team values a hz

private theorem filters_same {A : Type*} (p : A → Prop) (d e : DecidablePred p) (i j : Fintype A) :
    @Finset.filter A p d (@Finset.univ A i) = @Finset.filter A p e (@Finset.univ A j) := by
  cases Subsingleton.elim d e
  cases Subsingleton.elim i j
  rfl

/-- The same expansion with the caller's enumeration of physical paths.
Enumerations arising from explicit public row orders and from abstract finite
networks agree on the finite set of accepted paths. -/
theorem value_eq_enumerated_tallies (values : Gadget → E) (ht : ∀ i, ValidTables (values ∘ pos i))
    (paths : Fintype (Path N cell n d blocks b h K s))
    (test : DecidablePred (fun a => pathTag N cell slot tags x pos a ≠ 0)) :
    N.value (fun v r p => interpret values (tags v r p)) x =
      ∑ a ∈ @Finset.filter _ (fun a => pathTag N cell slot tags x pos a ≠ 0) test (@Finset.univ _ paths),
        monomial (pathTally slot tags x pos words label team a).exponents
          ((pathTally slot tags x pos words label team a).coefficient values) := by
  refine (value_eq_tallied_paths slot tags x pos words label team values ht).trans ?_
  exact Finset.sum_congr (filters_same _ _ _ _ _) fun _ _ => rfl

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAffineDescent

/-! # The equations over the finite advice field

The construction of the cleared rows commutes with scalar extension, so the curve
equations over the constant closure descend to the common finite advice field. The
equations in the affine variables and deformation parameter have total degree at most
the table degree plus two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I σ K T : Type*} [Field K] [Field T] {m d : ℕ}

/-- Clearing chart numerators is compatible with every field embedding, at the same
prescribed denominator exponent. -/
theorem map_clearedSubstitution (f : K →+* T) (den : MvPolynomial σ K) (num : I → MvPolynomial σ K)
    (e : ℕ) (p : MvPolynomial I K) :
    map f (clearedSubstitution den num e p) =
      clearedSubstitution (map f den) (fun i => map f (num i)) e (map f p) := by
  classical
  simp only [clearedSubstitution, map_sum, map_mul, map_pow, Finsupp.prod, map_prod, map_C,
    support_map_of_injective p f.injective, coeff_map]

/-- Every advice-field affine row numerator maps to the identical numerator over the
ambient constants. -/
theorem map_affineSlice (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (row : MvPolynomial (Option (Fin m) ⊕ I) K) :
    map f (affineSlice Y k row) = affineSlice (fun i => map f (Y i)) k (map f row) := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineGraphNums Y k j) = affineGraphNums (fun i => map f (Y i)) k j := by
    cases j <;> simp [affineGraphNums, hd]
  rw [affineSlice, map_clearedSubstitution, hd, funext hn]
  rfl

/-- The actual polynomial equation in the affine parameters and the extra variable `t`. -/
noncomputable def affineEquation (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    MvPolynomial (Option (Fin m)) K :=
  rename some (affineSlice Y k (D i)) + X none * rename some (affineChartNum k i - C (v i) * affineChartDen k)

/-- The bivariate parameter system has total degree at most `d + 2` in the original
affine parameters and `t`, including on the chart boundary. -/
theorem affineEquation_degree (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K)
    (hD : ∀ i, (D i).totalDegree ≤ 1) (v : Fin m → K) (i : Fin m) :
    (affineEquation Y k D v i).totalDegree ≤ d+2 := by
  obtain ⟨hd, hn⟩ := affineChart_degrees (K := K) k
  have hrow := affineSlice_degree Y k (D i) hY (hD i)
  have hlin : (affineChartNum k i - C (v i) * affineChartDen k).totalDegree ≤ 1 := by
    apply (totalDegree_sub ..).trans (max_le (hn i) _)
    exact (totalDegree_mul ..).trans (by simpa using hd)
  apply (totalDegree_add ..).trans
  apply max_le
  · exact (totalDegree_rename_le ..).trans (hrow.trans (by omega))
  · exact (totalDegree_mul ..).trans (Nat.add_le_add (totalDegree_X none).le
      ((totalDegree_rename_le ..).trans hlin) |>.trans (by omega))

/-- Mapping the coefficient field of the full equation gives the equation built after
extending every table entry, slice and target. -/
theorem map_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) :
    map f (affineEquation Y k D v i) = affineEquation (fun i => map f (Y i)) k
      (fun j => map f (D j)) (f ∘ v) i := by
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, map_X, map_rename, map_sub, map_C, map_affineSlice,
    Function.comp_apply, hd, hn]

/-- Replacing the distinguished polynomial variable by the generic field parameter
recovers the cleared row used to prove nonsingularity. -/
theorem specialize_affineEquation (f : K →+* T) (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (D : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (v : Fin m → K) (i : Fin m) (t : T) :
    eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (affineEquation Y k D v i) =
      affineRow k t (fun j => map f (affineSlice Y k (D j))) (f ∘ v) i := by
  have ev (p : MvPolynomial (Fin m) K) :
      eval₂Hom (C.comp f) (fun o : Option (Fin m) => o.elim (C t) X) (rename some p) = map f p := by
    rw [coe_eval₂Hom, eval₂_rename]
    induction p using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp]
  have hd (j : Option (Fin m)) : map f (affineChartDen j) = affineChartDen j := by
    cases j <;> simp [affineChartDen]
  have hn (j) : map f (affineChartNum k j) = affineChartNum k j := hd (chartIndex k j)
  simp only [affineEquation, map_add, map_mul, ev, eval₂Hom_X', Option.elim_none, map_sub,
    map_C, affineRow, Function.comp_apply, hd, hn]
  ring

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveGeometric

/-!
# The horizontal geometric branch through the prescribed output

The special-fiber point of the sliced parameter graph lifts to a function field
over the parameter line. Its finite-parameter generic point satisfies the
deformed square system with invertible Jacobian, while its discrete valuation
specializes all output coordinates simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

universe u

namespace Branch

open MvPolynomial

variable {K : Type u} [Field K] {I : Type*} {h d : ℕ}

private theorem branch_on_component {A L : Type u} [CommRing A] [Field L]
    [Algebra K A] [Algebra K L] [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
    [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
    [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [Infinite K] (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (t : FractionRing (Polynomial K)) (ht : t = algebraMap (Polynomial K) _ Polynomial.X)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K)))
    (he : graphChartMap (fun i => map (algebraMap K (FractionRing (Polynomial K))) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t
        (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (h*(2*(d+1))) * q) = 0)
    (π : Polynomial (ChartRing Y k) →ₐ[K] A) (hπ : Function.Surjective π)
    (hparam : π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X)
    (hdeform : ∀ i, π (Polynomial.C ((graphChartAlgHom Y k).rangeRestrict (D i)) + Polynomial.X *
      Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K _ (v i))) = 0)
    (point : A →ₐ[K] K) (c : I → K) (hzero : point (π Polynomial.X) = 0)
    (hc : ∀ i, point (π (Polynomial.C (chartOutput Y k i))) = c i) :
    Nonempty (GeometricBranch Y c (affineRow k t
      (fun i => map (algebraMap K _) (affineSlice Y k (D i))) (algebraMap K _ ∘ v))) := by
  let T := FractionRing (Polynomial K)
  let φ := (IsScalarTower.toAlgHom K A L).comp (π.comp (IsScalarTower.toAlgHom K
    (ChartRing Y k) (Polynomial (ChartRing Y k))))
  have hφ (r : ChartRing Y k) : φ r = algebraMap A L (π (Polynomial.C r)) := rfl
  have t_nonzero : t ≠ 0 := by
    rw [ht]
    intro h0
    exact Polynomial.X_ne_zero ((IsFractionRing.injective (Polynomial K) T)
      (h0.trans (map_zero _).symm))
  have hline : algebraMap A L (π Polynomial.X) = algebraMap T L t := by
    rw [hparam, ht, ← IsScalarTower.algebraMap_apply (Polynomial K) A L,
      ← IsScalarTower.algebraMap_apply (Polynomial K) T L]
  have hroot (i : Fin h) : φ ((graphChartAlgHom Y k).rangeRestrict (D i)) + algebraMap T L t *
      (φ (chartRatio Y k (chartIndex k i)) - algebraMap T L ((algebraMap K T ∘ v) i)) = 0 := by
    have eq := congrArg (algebraMap A L) (hdeform i)
    simp only [map_add, map_mul, map_zero] at eq
    rw [← hφ, ← hφ, map_sub, AlgHom.commutes, hline] at eq
    simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply K T L] using eq
  obtain ⟨hd, hg, hJ⟩ := affine_slice_component_root Y k hk D hD hY t t_nonzero
    (algebraMap K T ∘ v) f hv q he φ hroot
  have hgen := chart_generates_component Y k hk π hπ φ hφ hd ⟨t, hline⟩
  obtain ⟨hfin, hsep⟩ := finite_separable_of_nonsingular_system _ _ hgen hg hJ
  obtain ⟨V, hdis, reg, hz, res⟩ := chart_place_realizes_outputs Y k hk π hπ hparam φ hφ hd
    point c hzero hc _ hg hJ
  refine ⟨⟨L, chartParameters Y k φ, hgen, hfin, hsep, hg, hJ, V, hdis, fun p => ?_, ?_, res⟩⟩
  · rw [← IsScalarTower.algebraMap_apply (Polynomial K) T L]
    exact reg p
  · rwa [← IsScalarTower.algebraMap_apply (Polynomial K) T L]

private theorem use_chart_component {S : Type u} [CommRing S] [Algebra K S]
    (δ : Fin h → Polynomial S) (χ : S →ₐ[K] K)
    (P : Ideal (Polynomial S)) [P.IsPrime] (hmem : ∀ i, δ i ∈ P)
    (hthrough : P ≤ RingHom.ker (Polynomial.aevalTower χ 0))
    (ha : Function.Injective (Polynomial.aeval (R := K)
      (Ideal.Quotient.mk (R := Polynomial S) P Polynomial.X)))
    {claim : Prop}
    (finish : ∀ (A L : Type u) [CommRing A] [Field L] [Algebra K A] [Algebra K L]
      [Algebra A L] [IsScalarTower K A L] [IsFractionRing A L]
      [Algebra (Polynomial K) A] [Algebra (Polynomial K) L] [IsScalarTower (Polynomial K) A L]
      [Algebra (FractionRing (Polynomial K)) L] [IsScalarTower K (FractionRing (Polynomial K)) L]
      [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
      (π : Polynomial S →ₐ[K] A), Function.Surjective π →
        π Polynomial.X = algebraMap (Polynomial K) A Polynomial.X →
        (∀ i, π (δ i) = 0) → ∀ point : A →ₐ[K] K, point (π Polynomial.X) = 0 →
          (∀ r : S, point (π (Polynomial.C r)) = χ r) → claim) : claim := by
  let A := ComponentRing (A := Polynomial S) P
  let π : Polynomial S →ₐ[K] A := Ideal.Quotient.mkₐ (A := Polynomial S) K P
  let a : A := π Polynomial.X
  let := (Polynomial.aeval (R := K) a).toRingHom.toAlgebra
  let := (Decision.parameterFractionMap K a ha).toAlgebra
  obtain ⟨hline, hfrac, hbase, _, ht⟩ := component_scalar_towers K a ha
  obtain ⟨point, hzero, hs⟩ := special_point_on_component χ P hthrough
  exact finish A (FractionRing A) π (Ideal.Quotient.mkₐ_surjective K P) ht
    (fun i => Ideal.Quotient.eq_zero_iff_mem.mpr (hmem i)) point hzero hs

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 500000 in
/-- A finite weighted special fiber and a displacement target avoiding the
exceptional polynomial produce a discrete, finite separable branch through
the retained point with all the prescribed output residues. -/
theorem geometric_branch_of_finite_slice [IsAlgClosed K] [Finite I]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h))
    (hk : homogeneousParameters (Fin h) K k ≠ 0)
    (D : Fin h → MvPolynomial (Option (Fin h) ⊕ I) K) (hD : ∀ i, (D i).totalDegree ≤ 1)
    (hY : ∀ i, (Y i).totalDegree ≤ d)
    (finite : {x ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ i, eval x (D i) = 0}.Finite)
    (z : Option (Fin h) → K) (c : I → K)
    (retained : Sum.elim z c ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)))
    (cuts : ∀ i, eval (Sum.elim z c) (D i) = 0)
    (v : Fin h → K) (f : MvPolynomial (Fin h) (FractionRing (Polynomial K)))
    (hv : eval (algebraMap K _ ∘ v) f ≠ 0)
    (q : MvPolynomial (Option (Fin h) ⊕ I) (FractionRing (Polynomial K))) :
    let T := FractionRing (Polynomial K)
    let t := algebraMap (Polynomial K) T Polynomial.X
    let A := fun i => map (algebraMap K T) (affineSlice Y k (D i))
    graphChartMap (fun i => map (algebraMap K T) (Y i)) k
      (aeval (displacementMap k t D) f - affineChartException k t A (h*(2*(d+1))) * q) = 0 →
    Nonempty (GeometricBranch Y c (affineRow k t A (algebraMap K T ∘ v))) := by
  classical
  intro T t _ he
  let S : Type u := ChartRing Y k
  let ρ : MvPolynomial (Option (Fin h) ⊕ I) K →ₐ[K] S := (graphChartAlgHom Y k).rangeRestrict
  let δ (i : Fin h) := Polynomial.C (ρ (D i)) + Polynomial.X *
    Polynomial.C (chartRatio Y k (chartIndex k i) - algebraMap K S (v i))
  let eqns := Finset.univ.image δ
  have eqs : (eqns : Set _) = Set.range δ := by simp [eqns]
  obtain ⟨χ, hχr, hχo⟩ := graph_point_character Y k z c retained
  have ev : χ.comp ρ = aeval (R := K) (Sum.elim z c) := by
    apply MvPolynomial.algHom_ext
    intro i
    rw [AlgHom.comp_apply, aeval_X]
    cases i with
    | inl j => exact hχr j
    | inr j => exact hχo j
  have hcut (i : Fin h) : χ (ρ (D i)) = 0 := by
    change (χ.comp ρ) (D i) = 0
    rw [ev]
    exact cuts i
  have ker : RingHom.ker ρ.toRingHom = RingHom.ker (graphChartMap Y k) :=
    (AlgHom.ker_rangeRestrict (graphChartAlgHom Y k)).trans (congrArg RingHom.ker
      (graphChartAlgHom_toRingHom Y k))
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  have isolated : m ∈ (Ideal.span (eqns : Set _) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
    rw [eqs]
    refine isolated_point_of_finite_fiber ρ.toRingHom (graphChartAlgHom Y k).rangeRestrict_surjective
      D δ (fun i => by simp [δ]) ?_ χ hcut
    rwa [ker]
  have count : eqns.card ≤ Nat.card (Fin h) := by
    simpa only [Finset.card_univ, Nat.card_eq_fintype_card] using (Finset.card_image_le
      (f := δ) (s := Finset.univ))
  obtain ⟨P, hP, hPm, _, hdom⟩ := exists_chart_curve Y k hk eqns count m isolated
  have : P.IsPrime := hP.isPrime
  apply use_chart_component (S := S) δ χ P (fun i => hP.le (Ideal.subset_span
    (eqs ▸ Set.mem_range_self i))) hPm.le hdom
  intro A L _ _ _ _ _ _ _ _ _ _ _ _ _ π hπ ht eqn point hzero hs
  exact branch_on_component (A := A) (L := L) Y k hk D hD hY t rfl v f hv q he
    π hπ ht eqn point c hzero (fun i => (hs _).trans (hχo i))

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAdviceBitsTable

/-! # The size bounds specialized to the universal homogeneous table

The paired family of degree `n` has `2n` variables, so all its coordinates fit in
`(n+1)^(2n)` digit slots. The table for a gate budget `s` uses the actual terminal and
binary-production labels from Lemma 2.2. Its degree in those parameters is at most
`2n−1`. Size estimates below are indexed by `M`, allowing `s` to grow faster than a
polynomial in `n` while `n,s ≤ M`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP

private theorem digit_le_of_degree {k n : ℕ} (ν : DegreeMonomial (Fin k) n) (i : Fin k) :
    ν.val i ≤ n := (Finsupp.le_degree i ν.val).trans ν.prop.le

/-- The number of formal coefficient coordinates is bounded by the full digit box. -/
theorem card_degreeMonomial_le (k n : ℕ) :
    Nat.card (DegreeMonomial (Fin k) n) ≤ (n+1)^k := by
  let enc (ν : DegreeMonomial (Fin k) n) (i : Fin k) : Fin (n+1) := ⟨ν.val i, Nat.lt_succ_of_le (digit_le_of_degree ν i)⟩
  have hinj : Function.Injective enc := fun x y eq ↦ Subtype.ext <| Finsupp.ext fun i ↦
    congrArg Fin.val (congrFun eq i)
  simpa only [Nat.card_eq_fintype_card (α := Fin k → Fin (n+1)), Fintype.card_fun, Fintype.card_fin]
    using Nat.card_le_card_of_injective enc hinj

/-- The paper's digit exponent on all degree-`n` monomials, including non-multilinear
monomials whose prescribed coefficient is zero. -/
def pairedDegreeExponent (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) : ℕ :=
  digitExponent (n+1) ν.val

/-- The slice coefficients occupy distinct slots, also at length zero. -/
theorem pairedDegreeExponent_injective (n : ℕ) : Function.Injective (pairedDegreeExponent n) := by
  cases n with
  | zero =>
    intro x y _
    apply Subtype.ext
    apply Finsupp.ext
    exact fun i ↦ Fin.elim0 (i.cast (by decide))
  | succ n =>
    intro x y eq
    exact Subtype.ext (DFunLike.coe_injective (digitExponent_inj (by omega)
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree x i))
      (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree y i)) eq))

/-- All original coefficient slots are below the first hyperplane exponent. -/
theorem pairedDegreeExponent_lt (n : ℕ) (ν : DegreeMonomial (Fin (2*n)) n) :
    pairedDegreeExponent n ν < (n+1)^(2*n) := by
  cases n with
  | zero => simp [pairedDegreeExponent, digitExponent]
  | succ n => exact digitExponent_lt (by omega) (fun i ↦ Nat.lt_succ_of_le (digit_le_of_degree ν i))

/-- Number of advice input parameters in the genuine universal parse table. -/
def pairedTableParameters (n s : ℕ) : ℕ :=
  Fintype.card (GrammarLabel (Fin (2*n)) (ParseTable.State (Fin (2*n)) s) n)

/-- The table has polynomially many labels in the length and gate budget. -/
theorem pairedTableParameters_le (n s : ℕ) :
    pairedTableParameters n s ≤ (2*n+s+1)*(2*n) + n^2*(2*n+s+1)^3 := by
  cases n with
  | zero => simp [pairedTableParameters, ParseTable.State]
  | succ n =>
    simpa [pairedTableParameters] using ParseTable.parameter_count_le (Fin (2*(n+1))) n s

/-- The parameter count remains polynomial when both `n` and `s` are measured against `M`. -/
theorem pairedTableParameters_polynomial {n s : ℕ → ℕ} (hn : PolynomiallyBounded n)
    (hs : PolynomiallyBounded s) : PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m)) := by
  let c := PolynomiallyBounded.const
  have vars := (c 2).mul hn
  have states := (vars.add hs).add (c 1)
  exact ((states.mul vars).add ((hn.pow 2).mul (states.pow 3))).of_le fun m ↦ pairedTableParameters_le ..

/-- Actual simultaneous grid and displacement degree bounds for the paired table. -/
theorem pairedTable_choice_bits {n s : ℕ → ℕ} (hn : PolynomiallyBounded n) (hs : PolynomiallyBounded s) :
    let h := fun m ↦ pairedTableParameters (n m) (s m)
    let d := fun m ↦ 2 * n m - 1
    let B := fun m ↦ (n m + 1) ^ (2 * n m)
    let N := fun m ↦ Nat.card (DegreeMonomial (Fin (2 * n m)) (n m))
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (sliceGridBound (h m) (d m) (B m) (N m))) ∧
      PolynomiallyBounded (fun m ↦ Nat.clog 2 (displacementDegree (h m) (d m) (d m + 1))) := by
  let c := PolynomiallyBounded.const
  let vars := fun m ↦ 2 * n m
  have hv : PolynomiallyBounded vars := (c 2).mul hn
  have hd : PolynomiallyBounded (fun m ↦ 2 * n m - 1) := hv.of_le fun _ ↦ Nat.sub_le ..
  have hB := PolynomiallyBounded.clog_pow (hn.add (c 1)).clog hv
  have hh := pairedTableParameters_polynomial hn hs
  exact ⟨sliceGridBound_clog hh hd hB (hB.of_le fun m ↦ Nat.clog_mono_right _ (card_degreeMonomial_le ..)),
    displacementDegree_clog hh hd (hd.add (c 1))⟩

/-- Combined bit lengths of the two geometric choice thresholds at actual length and gate
budget, before extending the field of constants. -/
noncomputable def pairedChoiceBitBudget (n s : ℕ) : ℕ :=
  let h := pairedTableParameters n s
  let d := 2*n - 1
  Nat.clog 2 (sliceGridBound h d ((n+1)^(2*n)) (Nat.card (DegreeMonomial (Fin (2*n)) n))) +
    Nat.clog 2 (displacementDegree h d (d+1))

/-- One pair of constants works simultaneously for every length and gate budget below
`M`. They are chosen before the circuit, its size, its field, or its characteristic. -/
theorem uniform_paired_choice_bits :
    ∃ A c : ℕ, ∀ M n s : ℕ, n ≤ M → s ≤ M → pairedChoiceBitBudget n s ≤ A*(M+1)^c := by
  let budget (M : ℕ) (u : Fin (M+1) × Fin (M+1)) := pairedChoiceBitBudget u.1.val u.2.val
  have hmax (M : ℕ) := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (budget M)
  choose u _ hu using hmax
  have h₁ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).1.isLt
  have h₂ := PolynomiallyBounded.id.of_le fun M ↦ Nat.le_of_lt_succ (u M).2.isLt
  obtain ⟨hgrid, hdisp⟩ := pairedTable_choice_bits h₁ h₂
  obtain ⟨A, c, hbound⟩ := (hgrid.add hdisp).exists_global_bound
  refine ⟨A, c, fun M n s hn hs ↦ ?_⟩
  let z : Fin (M+1) × Fin (M+1) := (⟨n, Nat.lt_succ_of_le hn⟩, ⟨s, Nat.lt_succ_of_le hs⟩)
  exact (Finset.le_sup (f := budget M) (Finset.mem_univ z)).trans ((hu M) ▸ hbound M)

/-- Both field extensions, and every scalar in the whole advised system of equations, fit
the polynomial-bit budget when the input length and gate budget are at most `M`. -/
theorem pairedTable_field_advice_bits (n s q₀ q₁ q₂ : ℕ → ℕ) (hn : ∀ m, n m ≤ m)
    (hs : ∀ m, s m ≤ m) (hq : PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₀ m)))
    (first : ∀ m, q₁ m ≤ q₀ m * max (sliceGridBound (pairedTableParameters (n m) (s m))
      (2*n m-1) ((n m+1)^(2*n m)) (Nat.card (DegreeMonomial (Fin (2*n m)) (n m)))) 1)
    (second : ∀ m, q₂ m ≤ q₁ m * max (displacementDegree (pairedTableParameters (n m) (s m))
      (2*n m-1) (2*n m-1+1)) 1) :
    PolynomiallyBounded (fun m ↦ Nat.clog 2 (q₂ m)) ∧
      PolynomiallyBounded (fun m ↦ pairedTableParameters (n m) (s m) *
        (pairedTableParameters (n m) (s m)+3) * Nat.clog 2 (q₂ m)) := by
  have hn' := PolynomiallyBounded.id.of_le hn
  have hs' := PolynomiallyBounded.id.of_le hs
  obtain ⟨h₁, h₂⟩ := pairedTable_choice_bits hn' hs'
  have he := grid_field_card_clog (grid_field_card_clog hq h₁ first) h₂ second
  exact ⟨he, slice_advice_bits (pairedTableParameters_polynomial hn' hs') he⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxOrdinal

/-! # Stable box numbers inside a merged cell

A site contributes its one-copy box list once, independently of the number of
invocations. A stable same-owner scan of these list lengths gives the site's
first box number in the cell packet. Both inherited lists and empty sites use
the same allocation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
open scoped BigOperators

variable {s k w : ℕ} {α : Type*}

private def entries (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :=
  List.ofFn fun i => if owner i = cell then boxes i else []

/-- One cell's merged box table in increasing public site-row order. -/
def table (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) : List α :=
  (entries owner boxes cell).flatten

/-- The first merged ordinal reserved for a site. -/
def base (owner count : Fin s → ℕ) (v : Fin s) : ℕ :=
  ∑ i, if owner i = owner v ∧ i < v then count i else 0

/-- The stable table is the concatenation of the sites owned by this cell. -/
theorem table_eq_filtered (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    table owner boxes cell = ((List.finRange s).filter fun i => owner i = cell).flatMap boxes := by
  unfold table entries
  rw [List.ofFn_eq_map]
  generalize List.finRange s = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases he : owner i = cell <;> simp [he,ih]

/-- The directory's public count includes all local list entries, even unused ones. -/
theorem table_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (cell : ℕ) :
    (table owner boxes cell).length = ∑ i, if owner i = cell then (boxes i).length else 0 := by
  simp only [table,entries,List.length_flatten,List.map_ofFn,List.sum_ofFn,Function.comp_def]
  apply Finset.sum_congr rfl
  intro i _
  split <;> rfl

private theorem before_length (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    ((entries owner boxes (owner v)).take v.val).flatten.length =
      base owner (fun i => (boxes i).length) v := by
  rw [entries,List.length_flatten,List.map_take,List.map_ofFn,List.sum_take_ofFn,Finset.sum_filter,base]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : i < v <;> by_cases he : owner i = owner v <;> simp [h,he]

private theorem split_table (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) :
    let rows := entries owner boxes (owner v)
    table owner boxes (owner v) = (rows.take v.val).flatten ++
      (boxes v ++ (rows.drop (v.val+1)).flatten) := by
  intro rows
  have h : v.val < rows.length := by simp [rows,entries]
  have hv : rows[v.val] = boxes v := by simp [rows,entries]
  rw [← hv,← List.flatten_cons,← List.drop_eq_getElem_cons h,← List.flatten_append,List.take_append_drop]
  rfl

/-- Every local ordinal, relocated by the site prefix, lies in the merged table. -/
theorem index_lt (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    base owner (fun i => (boxes i).length) v + j.val < (table owner boxes (owner v)).length := by
  rw [split_table,List.length_append,List.length_append,← before_length]
  have := j.isLt
  omega

/-- Reading the relocated number in the cell retrieves exactly the site's original entry. -/
theorem table_get (owner : Fin s → ℕ) (boxes : Fin s → List α) (v : Fin s) (j : Fin (boxes v).length) :
    (table owner boxes (owner v))[base owner (fun i => (boxes i).length) v + j.val]? =
      some ((boxes v).get j) := by
  rw [split_table,← before_length,List.getElem?_append_right (Nat.le_add_right _ _),
    Nat.add_sub_cancel_left,List.getElem?_append_left j.isLt]
  exact getElem?_pos (boxes v) j.val j.isLt

/-- Input bit rows carry the owning cell and the number of one-copy box entries. -/
abbrev Input (s k w : ℕ) := Fin s × (Fin k ⊕ Fin w)

private def slot (s : ℕ) : Fin s ↪ Fin (2^Nat.clog 2 s) :=
  Fin.castLEEmb (Nat.le_pow_clog (by decide) _)

private def pad (u : Stable.Input (Nat.clog 2 s) k w) : Input s k w ⊕ Unit :=
  if h : u.1.val < s then .inl (⟨u.1.val,h⟩,u.2) else .inr ()

private noncomputable def source (s k w : ℕ) : Frame (Input s k w) (Stable.Input (Nat.clog 2 s) k w) :=
  (((Frame.initial id).step (fun _ : Unit => .const false)).withInput).select pad

/-- Public Boolean circuit returning a base box number at each real site row. -/
noncomputable def frame (s k w : ℕ) : Frame (Input s k w) (Fin s × Fin w) :=
  ((Stable.frame (Nat.clog 2 s) k w).subst (source s k w)).select fun ij => (slot s ij.1,ij.2)

/-- Stable-sort and scan gates per padded site. -/
def laneCost (b k w : ℕ) : ℕ :=
  ((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+40*w+63) + b^2*(24*(w+b)+1)

/-- The number of gates is linear in sites times a polynomial in the binary word widths. -/
theorem frame_size (s k w : ℕ) :
    (frame s k w).size ≤ 2 + 2*(s+1)*laneCost (Nat.clog 2 s) k w := by
  have h := Frame.step_size_le (Frame.initial (id : Input s k w → _)) (fun _ : Unit => .const false) 1 (fun _ => le_rfl)
  have hs : (source s k w).size ≤ 1 := by simpa [source] using h
  have hp : 2^Nat.clog 2 s ≤ 2*(s+1) := by
    by_cases hn : s = 0
    · simp [hn]
    · have hlt := layout_size (Fin s) (Fin 0) (by simpa using Nat.pos_of_ne_zero hn)
      simp only [Fintype.card_fin,Nat.add_zero] at hlt
      omega
  have hf : (Stable.frame (Nat.clog 2 s) k w).size ≤ 1 + 2^Nat.clog 2 s*laneCost (Nat.clog 2 s) k w :=
    Stable.frame_size _ _ _
  simp only [frame,Frame.select_size,Frame.subst_size]
  have hm := Nat.mul_le_mul_right (laneCost (Nat.clog 2 s) k w) hp
  omega

/-- Decoded owner word of one real input row. -/
def ownerWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inl j)

/-- Decoded one-copy box count, independent of the multiplicity of the local tensor. -/
def countWord (x : Input s k w → Bool) (i : Fin s) := value fun j => x (i,.inr j)

private theorem source_key (x : Input s k w → Bool) (i : Fin s) :
    Stable.key ((source s k w).eval x) (slot s i) = ownerWord x i := by
  simp [Stable.key,source,slot,pad,ownerWord,i.isLt]

private theorem source_count (x : Input s k w → Bool) (i : Fin s) :
    Stable.weight ((source s k w).eval x) (slot s i) = countWord x i := by
  simp [Stable.weight,source,slot,pad,countWord,i.isLt]

private theorem selected_sum (x : Input s k w → Bool) (pick : Fin (2^Nat.clog 2 s) → Prop) [DecidablePred pick] :
    (∑ i, if pick i then Stable.weight ((source s k w).eval x) i else 0) =
      ∑ u, if pick (slot s u) then countWord x u else 0 := by
  symm
  apply Fintype.sum_of_injective (slot s) (slot s).injective
  · intro i hi
    have hn : ¬ i.val < s := fun h => hi ⟨⟨i.val,h⟩,Fin.ext rfl⟩
    have hzero : ∀ a, value (fun _ : Fin a => false) = 0 := by
      intro a
      induction a with
      | zero => rfl
      | succ a ih => simp [value,ih]
    simp [Stable.weight,source,pad,hn,StatementCircuit.Expr.eval,hzero]
  · intro u
    rw [source_count]

/-- Two stable sorts and a segmented scan give the first ordinal of each input site. -/
theorem frame_value (x : Input s k w → Bool)
    (fits : ∀ c, (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w) (v : Fin s) :
    value (fun j => (frame s k w).eval x (v,j)) = base (ownerWord x) (countWord x) v := by
  let y := (source s k w).eval x
  have hfit (c : ℕ) : bucket (Stable.key y) (Stable.weight y) c < 2^w := by
    unfold bucket
    rw [selected_sum x (fun i => Stable.key y i = c)]
    simpa only [y,source_key] using fits c
  simp only [frame,Frame.select_eval,Frame.subst_eval]
  rw [Stable.frame_value y hfit,selected_sum x (fun i => Stable.key y i = Stable.key y (slot s v) ∧ i < slot s v)]
  simp only [y,source_key]
  rfl

/-- The actual public frame's number selects the intended box in the merged packet. -/
theorem frame_getD (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List α)
    (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
    (room : ∀ c, (table owner boxes c).length < 2^w) (v : Fin s) (j : Fin (boxes v).length) (d : α) :
    (table owner boxes (owner v)).getD (value (fun b => (frame s k w).eval x (v,b)) + j.val) d =
      (boxes v).get j := by
  have hfit (c : ℕ) : (∑ i, if ownerWord x i = c then countWord x i else 0) < 2^w := by
    simpa only [ho,hc,table_length] using room c
  rw [frame_value x hfit,funext ho,funext hc,List.getD_eq_getElem?_getD,table_get,Option.getD_some]

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end
