module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.VPVNP.RAMWordBits
public import OAI.Computability.VPVNP.RAMTapeStacks
public import Mathlib.Tactic.DeriveFintype
public import OAI.Computability.VPVNP.RAMTapeInputRoutines
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
public import OAI.Computability.VPVNP.EvaluatorInputBank
public import OAI.Computability.VPVNP.AffinePinIndex
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Fintype.BigOperators
public import OAI.Computability.VPVNP.CircuitSize
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.Nullstellensatz
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fin.Embedding
public import Mathlib.Tactic
public import Mathlib.Algebra.MonoidAlgebra.Support
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.Linarith

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffFrame

/-!
# Canonical successor messages in the team computation

A live processor transmits its program counter, register file and cumulative
tick count. An accepting halt clears the instruction fields and retains the
time. No private path sign is present in the message. A physical comparison
accepts exactly the binary encoding of the locally determined outgoing frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP.RAMTape VPVNP.BurstRAM

/-- Canonical live and halted forms of the successor link. -/
inductive Frame (w k : ℕ) where
  | live (pc : Word w) (registers : Fin k → Word w) (ticks : Word w)
  | accepted (ticks : Word w)

variable {w k : ℕ}

/-- The elapsed logical ticks are visible in either form. -/
def Frame.elapsed : Frame w k → Word w
  | .live _ _ t | .accepted t => t

/-- Unique accepted-halt representation at this logical time. -/
def Frame.halt (f : Frame w k) : Frame w k := .accepted f.elapsed

/-- The status bit is true exactly for the propagated accepted halt. -/
def Frame.halted : Frame w k → Bool
  | .live .. => false
  | .accepted _ => true

/-- Fixed-width payload in the order program counter, registers, cumulative ticks.
At a halt the program counter and registers are zero and the cumulative clock is retained. -/
def Frame.words : Frame w k → List (Word w)
  | .live pc regs tick => pc :: List.ofFn regs ++ [tick]
  | .accepted tick => (0 : Word w) :: List.replicate k 0 ++ [tick]

/-- The actual shared binary link payload, least-significant bit first within a word. -/
def Frame.bits (f : Frame w k) : List Bool := f.halted :: f.words.flatMap wordBits

private theorem wordData_length (xs : List (Word w)) : (xs.flatMap wordBits).length = xs.length*w := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.flatMap_cons, List.length_append, length_wordBits, ih, List.length_cons, Nat.succ_mul, Nat.add_comm]

/-- Each predecessor/successor link has exactly one tag bit and `k+2` complete words. -/
theorem Frame.bits_length (f : Frame w k) : f.bits.length = 1+(k+2)*w := by
  rw [Frame.bits, List.length_cons, wordData_length]
  cases f <;> simp only [Frame.words, List.length_cons, List.length_append, List.length_ofFn, List.length_nil, List.length_replicate] <;> ring

private theorem eq_of_flatMap_words {xs ys : List (Word w)} (hlen : xs.length = ys.length)
    (h : xs.flatMap wordBits = ys.flatMap wordBits) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using hlen.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have he := List.append_inj h (show (wordBits x).length = (wordBits y).length by simp)
      rw [(List.ofFn_injective.comp (VPVNP.RAMSerialization.wordBits w).injective) he.1,
        ih (Nat.succ.inj hlen) he.2]

/-- Two checked ends of a physical link agree in status, PC, every register and time.
This includes zero-width words and an empty register file. -/
theorem Frame.bits_injective : Function.Injective (@Frame.bits w k) := by
  intro f g he
  have ht := (List.cons.inj he).1
  have hw := eq_of_flatMap_words (show f.words.length = g.words.length by cases f <;> cases g <;> simp [Frame.words])
    (List.cons.inj he).2
  cases f with
  | accepted t =>
    cases g with
    | live => contradiction
    | accepted u => simpa [Frame.words] using hw
  | live pc regs t =>
    cases g with
    | accepted => contradiction
    | live pc' regs' u =>
      have ⟨hp, he'⟩ := List.cons.inj hw
      have eqs := List.append_inj he' (by simp)
      obtain rfl := hp
      obtain rfl : regs = regs' := List.ofFn_injective eqs.1
      obtain rfl : t = u := List.cons.inj eqs.2 |>.1
      rfl

/-- The unique startup frame. No predecessor is needed at processor zero. -/
def initial (pc : Word w) (regs : Fin k → Word w) : Frame w k := .live pc regs 0

/-- Scan a locally prescribed outgoing frame and the guessed shared bits. Both
streams must end together and all compared bit positions must agree. -/
inductive CompareState where
  | left (agree : Bool) | right (bit : Option Bool) (agree : Bool) | done (agree : Bool)
  deriving Fintype

private def afterPair (eq : Bool) : Option Bool → Option Bool → CompareState
  | none, b => .done (eq && b.isNone)
  | some _, none => .done false
  | some a, some b => .left (eq && (a == b))

/-- The left stream is on the false port and the physical link stream on the true port. -/
def compareCode : StackCode Bool CompareState
  | .left eq => .pop false (fun b => .right b eq)
  | .right bit eq => .pop true (afterPair eq bit)
  | .done eq => .halt eq

/-- The two physical bit stacks compared by the outgoing validator. -/
def streams (xs ys : List Bool) : Stacks Bool := fun b => if b then ys else xs

private theorem update_left (xs ys us : List Bool) :
    Function.update (streams xs ys) false us = streams us ys := by
  funext b; cases b <;> simp [streams]

private theorem update_right (xs ys vs : List Bool) :
    Function.update (streams xs ys) true vs = streams xs vs := by
  funext b; cases b <;> simp [streams]

private theorem pair_run (xs ys : List Bool) (eq : Bool) :
    StackRuns compareCode 2 (.left eq) (streams xs ys) (afterPair eq xs.head? ys.head?) (streams xs.tail ys.tail) := by
  refine .cons (.pop (k := false) (f := fun b => .right b eq) rfl) ?_
  change StackRuns compareCode 1 (.right xs.head? eq) (Function.update (streams xs ys) false xs.tail) _ _
  rw [update_left]
  refine .cons (.pop (k := true) (f := afterPair eq xs.head?) rfl) ?_
  change StackRuns compareCode 0 _ (Function.update (streams xs.tail ys) true ys.tail) _ _
  rw [update_right]
  exact .nil ..

/-- The comparison halts within two instructions per common bit and two end tests,
including malformed input with unequal lengths. -/
theorem compare_run (xs ys : List Bool) (eq : Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min xs.length ys.length + 2)
      (.left eq) (streams xs ys) (.done (eq && decide (xs = ys))) st := by
  induction xs generalizing ys eq with
  | nil =>
    refine ⟨streams [] ys.tail, ?_⟩
    cases ys with
    | nil => simpa [afterPair] using pair_run [] [] eq
    | cons y ys => simpa [afterPair] using pair_run [] (y :: ys) eq
  | cons x xs ih =>
    cases ys with
    | nil => exact ⟨streams xs [], by simpa [afterPair] using pair_run (x :: xs) [] eq⟩
    | cons y ys =>
      obtain ⟨st, hr⟩ := ih ys (eq && (x == y))
      refine ⟨st, ?_⟩
      rw [List.length_cons, List.length_cons, show min (xs.length + 1) (ys.length + 1) = min xs.length ys.length + 1 by omega,
        show 2*(min xs.length ys.length + 1)+2 = 2+(2*min xs.length ys.length + 2) by omega]
      have h := (pair_run (x :: xs) (y :: ys) eq).trans hr
      cases x <;> cases y <;> simpa [List.cons.injEq, Bool.and_assoc] using h

/-- A raw outgoing message passes the concrete bit comparison exactly when it is the
prescribed frame, including the canonical zero fields in an accepted halt. -/
theorem outgoing_checked (f : Frame w k) (raw : List Bool) :
    ∃ st : Stacks Bool, StackRuns compareCode (2 * min (1+(k+2)*w) raw.length + 2)
      (.left true) (streams f.bits raw) (.done (decide (f.bits = raw))) st := by
  simpa only [Frame.bits_length, Bool.true_and] using compare_run f.bits raw true

/-- A shared successor link has at most one locally admissible typed frame. -/
theorem unique_frame_on_link (raw : List Bool) (f : Frame w k) (h : f.bits = raw) :
    ∃! g : Frame w k, g.bits = raw := ⟨f, h, fun _ hg => Frame.bits_injective (hg.trans h.symm)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputHeader

/-! # Public field lengths in the processor literal

The first bits of a processor's literal are its own self-delimiting machine table. The
two cut lengths follow in compact binary fields. The parser reads the parameters on a
copy of the tape. Its original bit stream, including the machine's complete prefix and
the public length fields themselves, remains available for time-zero memory initialization.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader SuccessorFields

/-- Named stacks for the full original input, its separate parameter-reader copy, and
the bit-to-tally decoder. Each destination counter is a distinct input-cutter port. -/
inductive Port
  | cut (p : InputPort)
  | peek (p : InputPort)
  | bits | high | scratch
  deriving DecidableEq, Fintype

/-- The binary counts specify the input-memory and physical routing lengths. -/
inductive LengthField | memory | routing
  deriving DecidableEq

/-- The public unary counter obtained after decoding a length parameter. -/
def counter : LengthField → Port
  | .memory => .cut .count
  | .routing => .cut .incidentCount

private def readPorts : Option Unit → Port
  | none => .peek .input
  | some _ => .bits

private def decodePorts (f : LengthField) : AffinePin.Index.Port → Port
  | .bits => .bits
  | .high => .high
  | .index => counter f
  | .tmp => .scratch

/-- Read one tagged binary public length and expand its little-endian bits into a unary
count. The large unary count exists only on work stacks. -/
def readLength (f : LengthField) : FiniteRoutine Port :=
  ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).followedBy
    (AffinePin.Index.decode.onPorts (decodePorts f))

/-- Scratch fields are empty on entry. The public length's tagged bits are consumed only
from the peek stack, leaving the original input untouched. -/
theorem readLength_runs (f : LengthField) (s : Stacks Port) (bs tail : List Bool)
    (hin : s (.peek .input) = Evaluator.InputBank.fieldBits bs ++ tail)
    (hb : s .bits = []) (hh : s .high = []) (hs : s .scratch = []) (hc : s (counter f) = []) :
    ∃ t ≤ 7*TapeWord.value bs + 9*bs.length+3, (readLength f).Runs t s
      (Function.update (Function.update s (.peek .input) tail) (counter f)
        (List.replicate (TapeWord.value bs) true)) := by
  let u := Function.update (Function.update s (.peek .input) tail) Port.bits bs
  let z := Function.update (Function.update s (.peek .input) tail) (counter f) (List.replicate (TapeWord.value bs) true)
  have raw := Evaluator.InputBank.readField_runs () bs tail (fun _ => [])
  have r : ((FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts readPorts).Runs
      (3*bs.length+1) s u := by
    apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed
      (by decide : Function.Injective readPorts) raw
    · intro k; cases k <;> first | exact hin | exact hb
    · intro k; cases k <;> simp [readPorts, u, Evaluator.InputBank.frame]
    · intro k hk
      have h₁ : k ≠ .peek .input := fun e => hk none e.symm
      have h₂ : k ≠ .bits := fun e => hk (some ()) e.symm
      simp [u, h₁, h₂]
  obtain ⟨t, ht, dec⟩ := AffinePin.Index.decode_runs bs
  have hd : (AffinePin.Index.decode.onPorts (decodePorts f)).Runs t u z := by
    apply AffinePin.Index.decode.runs_onPorts_framed
      (by cases f <;> decide : Function.Injective (decodePorts f)) dec
    · intro k; cases k <;> cases f <;> simp_all [u, decodePorts, counter, AffinePin.Index.bank]
    · intro k; cases k <;> cases f <;> simp_all [z, decodePorts, counter, AffinePin.Index.bank]
    · intro k hk
      have h₁ : k ≠ .bits := fun e => hk .bits e.symm
      have h₂ : k ≠ counter f := fun e => hk .index e.symm
      simp [z, u, h₁, h₂]
  exact ⟨_, by omega, r.followedBy hd⟩

private def copyInput : FiniteRoutine Port :=
  prependCopy (.cut .input) (.peek .input) .scratch

private def readPrefix : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine InputReader.prefixRoutine).onPorts Port.peek

/-- Look at the machine table, then read both length parameters. -/
def header : FiniteRoutine Port :=
  (copyInput.followedBy readPrefix).followedBy ((readLength .memory).followedBy (readLength .routing))

/-- The two tagged binary fields follow the prefix and are themselves part of the literal. -/
def parameters (memory routing : List Bool) : List Bool :=
  Evaluator.InputBank.fieldBits memory ++ Evaluator.InputBank.fieldBits routing

/-- Input bank before any tape bit is consumed. -/
def initial (raw : List Bool) : Stacks Port
  | .cut .input => raw
  | _ => []

/-- Retained raw tape and parsed counters. The peek and prefix stacks also preserve the
public parser's remaining data, allowing another fixed public field to be read later. -/
def prepared (raw savedPrefix rest : List Bool) (mem inc : ℕ) : Stacks Port
  | .cut .input => raw
  | .peek .input => rest
  | .peek .prefix => savedPrefix
  | .cut .count => List.replicate mem true
  | .cut .incidentCount => List.replicate inc true
  | _ => []

/-- The finite table starts on the unmodified whole input. Its running time is linear in
the input length, the tagged binary lengths, and the two decoded numerical values. -/
theorem header_runs (table mem inc rest : List Bool) :
    let pref := UniversalMachine.unary table.length ++ table
    let raw := pref ++ parameters mem inc ++ rest
    ∃ t ≤ 5*raw.length + 10*table.length + 7*(TapeWord.value mem + TapeWord.value inc) +
      9*(mem.length+inc.length) + 14, header.Runs t (initial raw)
      (prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc)) := by
  intro pref raw
  let s := Function.update (initial raw) (.peek .input) raw
  let u := Function.update (Function.update s (.peek .input) (parameters mem inc ++ rest)) (.peek .prefix) pref
  let z := Function.update (Function.update u (.peek .input) (Evaluator.InputBank.fieldBits inc ++ rest))
    (counter .memory) (List.replicate (TapeWord.value mem) true)
  have c : copyInput.Runs (5*raw.length+2) (initial raw) s := by
    have h := prependCopy_runs (Port.cut .input) (.peek .input) .scratch
      (by decide) (by decide) (by decide) (initial raw) rfl
    simpa [copyInput, initial, s] using h
  have p : readPrefix.Runs (10*table.length+6) s u := by
    have src := InputReader.prefixRoutine_runs (s ∘ Port.peek) table (parameters mem inc ++ rest)
      (by simp [s, raw, pref, List.append_assoc]) rfl rfl rfl
    apply (FiniteRoutine.ofRoutine InputReader.prefixRoutine).runs_onPorts_framed
      (by decide : Function.Injective Port.peek) src
    · exact fun _ => rfl
    · intro k; cases k <;> rfl
    · intro k hk
      simp [u, Function.update_of_ne (fun e => hk .input e.symm), Function.update_of_ne (fun e => hk .prefix e.symm)]
  obtain ⟨t₁, ht₁, a⟩ := readLength_runs .memory u mem (Evaluator.InputBank.fieldBits inc ++ rest)
    (by simp [u, parameters, List.append_assoc]) rfl rfl rfl rfl
  obtain ⟨t₂, ht₂, b⟩ := readLength_runs .routing z inc rest rfl rfl rfl rfl rfl
  have out : Function.update (Function.update z (.peek .input) rest) (counter .routing)
        (List.replicate (TapeWord.value inc) true) =
      prepared raw pref rest (TapeWord.value mem) (TapeWord.value inc) := by
    funext k; rcases k with k | k | _ | _ | _ <;> first | cases k <;> rfl | rfl
  rw [out] at b
  refine ⟨_, by omega, (c.followedBy p).followedBy (a.followedBy b)⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.Diagonal

/-!
# The two pin indices in the border diagonal

In equations (11.1)–(11.3) the polynomial obtained by substitution is indexed
by a row. The live input selects a column. The regularity test is applied to
the sum over all contraction assignments in a row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

section Substitution

variable {Query Wire Proc : Type*} [Fintype Wire] [Fintype Proc]

/-- The polynomial `F_I` of (11.1). A shared physical wire has one Boolean
assignment in the outer sum, regardless of its number of processor uses. -/
noncomputable def queryPolynomial (k : Type*) [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) : MvPolynomial Query k := by
  classical
  exact ∑ links, ∏ proc, X (query links proc)

/-- Specializing the query variables at the live coefficient vector gives
the contraction with one factor per processor. -/
theorem eval_queryPolynomial {k : Type*} [CommSemiring k]
    (query : (Wire → Bool) → Proc → Query) (c : Query → k) :
    eval c (queryPolynomial k query) = ∑ links, ∏ proc, c (query links proc) := by
  classical
  simp [queryPolynomial]

/-- Substituting the full polynomial table for each queried coefficient gives
the contraction `A_I` over the parameter ring, before taking a boundary value. -/
theorem substitute_queryPolynomial {k E Param : Type*} [CommSemiring k] [CommSemiring E]
    (base : k →+* E) (Y : Query → MvPolynomial Param E)
    (query : (Wire → Bool) → Proc → Query) :
    eval₂Hom (C.comp base) Y (queryPolynomial k query) =
      ∑ links, ∏ proc, Y (query links proc) := by
  classical
  simp [queryPolynomial]

end Substitution

section Rows

variable {Param I k E : Type*} [CommRing k] [CommSemiring E]

/-- Apply the residue matrix for each monomial and add the entries at a
fixed pair of pins. Only additivity in the gadget coefficient is required. -/
noncomputable def pinEntry (W : (Param →₀ ℕ) → I → I → E →+ k) (i h : I) :
    MvPolynomial Param E →+ k :=
  (Finsupp.liftAddHom fun μ => W μ i h).comp AddMonoidAlgebra.coeffAddEquiv.toAddMonoidHom

/-- One assigned term contributes its own residue-matrix entry. -/
@[simp] theorem pinEntry_monomial (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (μ : Param →₀ ℕ) (a : E) :
    pinEntry W i h (monomial μ a) = W μ i h a :=
  Finsupp.liftAddHom_apply_single _ _ _

/-- The entry of the whole polynomial is the coefficient-weighted sum from
equation (10.1), even if a coefficient arises by cancellation of assignments. -/
theorem pinEntry_eq_support_sum (W : (Param →₀ ℕ) → I → I → E →+ k)
    (i h : I) (A : MvPolynomial Param E) :
    pinEntry W i h A = ∑ μ ∈ A.support, W μ i h (A.coeff μ) := by
  nth_rw 1 [A.as_sum]
  simp only [map_sum, pinEntry_monomial]

variable [Fintype I]

/-- Pair the live column equation with the residue vector and use the
substituted row equations. The extra branch would force its chosen nonzero
residue coordinate to vanish. This holds also in characteristic two. -/
theorem incompatible_pin_equations [DecidableEq I] (hstar : I) (Ω Z : I → k)
    (K : I → I → k) (hnonzero : Ω hstar ≠ 0)
    (hrow : ∀ i, ∑ h, K i h * Ω h = Z i * Ω i)
    (hcol : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, K i h) : False := by
  have htotal :
      (∑ h, Z h * Ω h) = Ω hstar + ∑ i, Z i * Ω i := by
    calc
      (∑ h, Z h * Ω h) =
          ∑ h, ((if h = hstar then 1 else 0) + ∑ i, K i h) * Ω h := by
            simp_rw [← hcol]
      _ = (∑ h, (if h = hstar then (1 : k) else 0) * Ω h) +
          ∑ h, ∑ i, K i h * Ω h := by
            simp only [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
      _ = Ω hstar + ∑ i, ∑ h, K i h * Ω h := by
            congr 1
            · simp [ite_mul]
            · exact Finset.sum_comm
      _ = Ω hstar + ∑ i, Z i * Ω i := by simp_rw [hrow]
  exact hnonzero ((add_eq_right.mp htotal.symm))

/-- In (11.3) the evaluator guesses one expansion assignment and evaluates
one matrix entry. Additivity converts this path sum into the column equation
for the same row polynomials tested by (10.1). -/
theorem incompatible_assignment_evaluator [DecidableEq I] {Path : I → Type*}
    [∀ i, Fintype (Path i)] (W : (Param →₀ ℕ) → I → I → E →+ k)
    (hstar : I) (Ω Z : I → k) (hnonzero : Ω hstar ≠ 0)
    (A : I → MvPolynomial Param E)
    (μ : ∀ i, Path i → Param →₀ ℕ) (a : ∀ i, Path i → E)
    (hexpand : ∀ i, A i = ∑ e, monomial (μ i e) (a i e))
    (hresidue : ∀ i, ∑ h, pinEntry W i h (A i) * Ω h = Z i * Ω i)
    (hlive : ∀ h, Z h = (if h = hstar then 1 else 0) + ∑ i, ∑ e, W (μ i e) i h (a i e)) :
    False := by
  apply incompatible_pin_equations hstar Ω Z (fun i h => pinEntry W i h (A i)) hnonzero hresidue
  intro h
  simpa only [hexpand, map_sum, pinEntry_monomial] using hlive h

end Rows

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.Model

/-!
# Degree-component border circuits

Section 2.1 takes the Zariski closure over the algebraic closure of the scalar field.
The coordinates of the ambient affine space record only the prescribed degree. Circuit
outputs before this projection may have arbitrary degree. The circuit size counts binary
gates and permits the use of any earlier gate as an operand.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The exponent vectors indexing the coefficient space of a degree-`d` form. -/
def DegreeMonomial (σ : Type*) (d : ℕ) := {m : σ →₀ ℕ // m.degree = d}

instance {σ : Type*} [Finite σ] (d : ℕ) : Finite (DegreeMonomial σ d) :=
  Finsupp.finite_of_degree_eq d

/-- Projection from arbitrary formal polynomials to their degree-`d` coefficient vectors. -/
def coeffVector {σ K : Type*} [CommSemiring K] (d : ℕ) (p : MvPolynomial σ K) :
    DegreeMonomial σ d → K := fun i => p.coeff i.val

/-- Taking the homogeneous component first gives the same coefficient vector. -/
theorem coeffVector_homogeneousComponent {σ K : Type*} [CommSemiring K] (d : ℕ)
    (p : MvPolynomial σ K) : coeffVector d (homogeneousComponent d p) = coeffVector d p := by
  funext i
  simp only [coeffVector, coeff_homogeneousComponent, i.property, ite_true]

/-- Scalar extension on coefficient vectors is pointwise. -/
theorem coeffVector_map {σ K E : Type*} [CommSemiring K] [CommSemiring E] (d : ℕ)
    (h : K →+* E) (p : MvPolynomial σ K) :
    coeffVector d (map h p) = h ∘ coeffVector d p := by
  funext i
  exact coeff_map h _ _

/-- The affine Zariski closure, expressed as the common zero locus of all equations of a set. -/
def imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : Set (ι → K) :=
  {x | ∀ q : MvPolynomial ι K, (∀ y ∈ S, eval y q = 0) → eval x q = 0}

/-- Agreement with the affine zero locus of the vanishing ideal. -/
theorem imageClosure_eq_zeroLocus {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure S = zeroLocus K (vanishingIdeal K S) := rfl

/-- The set being approximated lies in its closure. -/
theorem subset_imageClosure {ι K : Type*} [Field K] (S : Set (ι → K)) : S ⊆ imageClosure S :=
  fun _ hx _ hq => hq _ hx

/-- Enlarging the set of attainable outputs enlarges its closure. -/
theorem imageClosure_mono {ι K : Type*} [Field K] {S T : Set (ι → K)} (h : S ⊆ T) :
    imageClosure S ⊆ imageClosure T :=
  fun _ hx q hq => hx q fun y hy => hq y (h hy)

/-- Taking the closure twice has the same equations as taking it once. -/
theorem imageClosure_idem {ι K : Type*} [Field K] (S : Set (ι → K)) :
    imageClosure (imageClosure S) = imageClosure S :=
  Set.Subset.antisymm (fun _ hx q hq => hx q fun _ hy => hy q hq) (subset_imageClosure _)

/-- Polynomial maps send a point of a closure into the closure of the image. -/
theorem imageClosure_polynomial {ι κ K : Type*} [Field K] {S : Set (ι → K)}
    {x : ι → K} (hx : x ∈ imageClosure S) (f : κ → MvPolynomial ι K) :
    (fun i => eval x (f i)) ∈ imageClosure ((fun y i => eval y (f i)) '' S) := by
  intro q hq
  have pullback (y : ι → K) : eval y (eval₂ C f q) = eval (fun i => eval y (f i)) q := by
    rw [eval_eval₂]
    have h : (eval y).comp C = RingHom.id K := by ext; simp
    rw [h, eval₂_id]
  rw [← pullback]
  exact hx _ fun y hy => (pullback y).trans (hq _ ⟨y, hy, rfl⟩)

/-- The set of degree-`d` vectors attained by circuits over `K` using at most `s` gates. -/
def circuitImage (K σ : Type*) [Field K] (d s : ℕ) : Set (DegreeMonomial σ d → K) :=
  {v | ∃ m ≤ s, ∃ c : VPVNP.Circuit K σ m, coeffVector d c.polynomial = v}

/-- Approximation in a given ambient field. For geometric border size the ambient field is
the algebraic closure of the original scalar field. -/
def geometricApprox {σ K : Type*} [Field K] (d s : ℕ) (p : MvPolynomial σ K) : Prop :=
  coeffVector d p ∈ imageClosure (circuitImage K σ d s)

/-- Section 2.1's approximation predicate over `F`. Both circuit labels and closure equations
are taken over `AlgebraicClosure F`. -/
def BorderApprox {σ F : Type*} [Field F] (d s : ℕ) (p : MvPolynomial σ F) : Prop :=
  geometricApprox d s (map (algebraMap F (AlgebraicClosure F)) p)

/-- More available gates preserve an approximation. -/
theorem geometricApprox_mono {σ K : Type*} [Field K] {d s t : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s p) (hst : s ≤ t) : geometricApprox d t p := by
  apply imageClosure_mono _ h
  rintro v ⟨m, hm, c, hc⟩
  exact ⟨m, hm.trans hst, c, hc⟩

/-- An exact formal output belongs to the geometric image at its circuit size. -/
theorem geometricApprox_circuitSize {σ K : Type*} [Field K] (d : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d (VPVNP.circuitSize p) p := by
  obtain ⟨c, hc⟩ := VPVNP.circuitSize_spec p
  exact subset_imageClosure _ ⟨_, le_rfl, c, congrArg (coeffVector d) hc⟩

/-- An exact circuit over the original field gives a geometric approximation at the same size. -/
theorem borderApprox_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (VPVNP.circuitSize p) p :=
  geometricApprox_mono (geometricApprox_circuitSize d _)
    (VPVNP.circuitSize_map_le (algebraMap F (AlgebraicClosure F)) p)

/-- The least gate count in the projected image closure of §2.1. For homogeneous inputs of
degree `d` this is the manuscript's degree-component border size. -/
noncomputable def borderSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) : ℕ := by
  classical
  exact Nat.find (show ∃ s, BorderApprox d s p from ⟨_, borderApprox_circuitSize d p⟩)

/-- A gate bound on the minimum is equivalent to the full image-closure condition. -/
theorem borderSize_le_iff {σ F : Type*} [Field F] {d s : ℕ} {p : MvPolynomial σ F} :
    borderSize d p ≤ s ↔ BorderApprox d s p := by
  classical
  rw [borderSize, Nat.find_le_iff]
  exact ⟨fun ⟨_, hm, h⟩ => geometricApprox_mono h hm, fun h => ⟨s, le_rfl, h⟩⟩

/-- The minimum is attained as a closure condition. -/
theorem borderSize_spec {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    BorderApprox d (borderSize d p) p := borderSize_le_iff.mp le_rfl

/-- Degree-component border size is bounded above by exact circuit size. -/
theorem borderSize_le_circuitSize {σ F : Type*} [Field F] (d : ℕ) (p : MvPolynomial σ F) :
    borderSize d p ≤ VPVNP.circuitSize p :=
  borderSize_le_iff.mpr (borderApprox_circuitSize d p)

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingLoad

/-!
# Round-robin routing on the complete team graph

In §8.3 of *An explicit VNP family requires superpolynomial border circuit size
over every field*, each unordered pair distributes its bits cyclically over
all teams except the two endpoints. Each physical block can be used with either
endpoint acting as a relay. Equation (8.2) bounds the sum of those two loads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Intermediate teams available for a transmission between two endpoints. -/
def pool (u w : Fin R) : Finset (Fin R) := (univ.erase u).erase w

/-- Removing the two distinct endpoints leaves exactly `R - 2` relays. -/
theorem pool_card {u w : Fin R} (h : u ≠ w) :
    (pool u w).card = R - 2 := by
  have hw : w ∈ (univ : Finset (Fin R)).erase u := by simp [h.symm]
  simp only [pool, card_erase_of_mem hw, card_erase_of_mem (mem_univ u), card_univ, Fintype.card_fin]
  omega

/-- Team used for transmission number `j` in a pair's list, in increasing
team-number order with both endpoints omitted. -/
def relay (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) : Fin R :=
  (pool u w).orderEmbOfFin (pool_card h) ⟨j % (R - 2), Nat.mod_lt _ (by omega)⟩

/-- Both endpoints compute the same relay from their copy of the ordered
transmission list. -/
theorem relay_swap (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j = relay hR h.symm j := by
  have hp : pool u w = pool w u := by
    ext x
    simp [pool, and_comm]
  simp only [relay, orderEmbOfFin_apply]
  congr 1
  rw [hp]

/-- Every routed bit goes through a third team. -/
theorem relay_ne_endpoints (hR : 2 < R) {u w : Fin R} (h : u ≠ w) (j : ℕ) :
    relay hR h j ≠ u ∧ relay hR h j ≠ w := by
  have hm : relay hR h j ∈ pool u w := (pool u w).orderEmbOfFin_mem _ _
  simpa [pool, and_comm] using hm

/-- Ordinals of the bits from an endpoint pair passing through relay `v`. -/
def pairBits (hR : 2 < R) (u w v : Fin R) (width : ℕ) : Finset ℕ :=
  if h : u ≠ w then (range width).filter (fun j ↦ relay hR h j = v) else ∅

/-- How many of the bits from a given endpoint pair pass through `v`. -/
def pairLoad (hR : 2 < R) (u w v : Fin R) (width : ℕ) : ℕ :=
  (pairBits hR u w v width).card

/-- Each relay handles at most one bit per full round and one more in the
last, possibly incomplete round. -/
theorem pairLoad_le (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    pairLoad hR u w v width ≤ width / (R - 2) + 1 := by
  by_cases h : u ≠ w
  · rw [pairLoad, pairBits, dite_eq_left h]
    rw [← card_range (width / (R - 2) + 1)]
    apply card_le_card_of_injOn (fun j ↦ j / (R - 2))
    · intro j hj
      have hj' := mem_range.mp (mem_filter.mp hj).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hj'.le))
    · intro i hi j hj hij
      have he := (mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm
      have hm := congrArg Fin.val (((pool u w).orderEmbOfFin (pool_card h)).injective he)
      change i % (R - 2) = j % (R - 2) at hm
      change i / (R - 2) = j / (R - 2) at hij
      calc
        i = i % (R - 2) + (R - 2) * (i / (R - 2)) := (Nat.mod_add_div ..).symm
        _ = j % (R - 2) + (R - 2) * (j / (R - 2)) := by rw [hm, hij]
        _ = j := Nat.mod_add_div ..
  · simp [pairLoad, pairBits, h]

/-- The width of the unordered demand list, indexed in increasing endpoint
order. Co-located transmissions use no physical link. -/
def demand (width : Fin R → Fin R → ℕ) (u w : Fin R) : ℕ :=
  if u = w then 0 else width (min u w) (max u w)

/-- Load on the block joining `u` and `v` due to transmissions for which `u`
is an endpoint and `v` is the relay. -/
def legLoad (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) : ℕ :=
  ∑ w, pairLoad hR u w v (demand width u w)

/-- In one direction on a block, the endpoint's total demand is divided by
the relay count, with at most one extra bit for each possible partner. -/
theorem legLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    legLoad hR width u v ≤ (∑ w, demand width u w) / (R - 2) + R := by
  have hsum : (∑ w, demand width u w / (R - 2)) ≤ (∑ w, demand width u w) / (R - 2) := by
    apply (Nat.le_div_iff_mul_le (by omega : 0 < R - 2)).2
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun _ _ ↦ Nat.div_mul_le_self _ _
  calc
    legLoad hR width u v ≤ ∑ w, (demand width u w / (R - 2) + 1) :=
      sum_le_sum fun w _ ↦ pairLoad_le hR u w v _
    _ = (∑ w, demand width u w / (R - 2)) + R := by simp [sum_add_distrib]
    _ ≤ _ := Nat.add_le_add_right hsum R

/-- Equation (8.2), with integer division and both uses of the same physical
block counted. `X` denotes the exterior communication budget of one team. -/
theorem blockLoad_le (hR : 2 < R) (width : Fin R → Fin R → ℕ) (X : ℕ)
    (budget : ∀ u, ∑ w, demand width u w ≤ X / 64) (u v : Fin R) :
    legLoad hR width u v + legLoad hR width v u ≤ 2 * (X / (64 * (R - 2)) + R) := by
  have dir (x y : Fin R) : legLoad hR width x y ≤ X / (64 * (R - 2)) + R := by
    rw [← Nat.div_div_eq_div_mul]
    exact (legLoad_le hR width x y).trans (Nat.add_le_add_right (Nat.div_le_div_right (budget x)) _)
  rw [two_mul]
  exact Nat.add_le_add (dir u v) (dir v u)

end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeliveries

/-!
# Consecutive private strings and public deliveries in Proposition 7.2

The public directory lists the initial sites of each bottom bundle in row-major order.
A string's offset is the sum of preceding string lengths. The consecutive processor tails
supply the storage, and the directory addresses every destination once, independently of the
strings' contents.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Every index in an interval of length at most one block lies in its first or second block. -/
theorem interval_two_blocks (start len block : ℕ) (hlen : len ≤ block) (i : Fin len) :
    (start + i) / block = start / block ∨ (start + i) / block = start / block + 1 := by
  have hlo := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have hhi : (start + i) / block ≤ start / block + 1 := by
    rw [← Nat.add_div_right start (Nat.zero_lt_of_lt (i.isLt.trans_le hlen))]
    exact Nat.div_le_div_right (Nat.add_le_add_left (i.isLt.le.trans hlen) start)
  omega

/-- If two variable-width fields meet a half-open site block, at most one boundary separates
them when each field is at least the width of that site block. -/
theorem intersected_fields_adjacent (boundary : ℕ → ℕ) (ordered : Monotone boundary)
    (start width i j : ℕ) (wide : ∀ k, boundary k + width ≤ boundary (k + 1))
    (leftHit : start < boundary (i + 1)) (rightHit : boundary j < start + width) :
    j ≤ i + 1 := by
  by_contra! h
  have := (wide (i + 1)).trans (ordered (show i + 1 + 1 ≤ j by omega))
  omega

/-- The processor and position within its reserved tail for every bit in the public directory.
The capacity inequality is exactly the one for concatenating all the site strings. -/
def tailAddress {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) :
    ((j : Fin entries) × Fin (width j)) ↪ Fin processors × Fin tail :=
  (finSigmaFinEquiv.toEmbedding.trans (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- Concatenation places a bit at its string's prefix offset plus its local position. -/
theorem tailAddress_linear {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (bit : Fin (width j)) :
    (finProdFinEquiv (tailAddress width fits ⟨j, bit⟩) : ℕ) =
      (∑ i : Fin j, width (Fin.castLE j.isLt.le i)) + bit := by
  change (finProdFinEquiv (finProdFinEquiv.symm _) : ℕ) = _
  rw [Equiv.apply_symm_apply]
  exact finSigmaFinEquiv_apply _

/-- The nonempty pieces of each short string come from at most two adjacent processor tails. -/
theorem private_string_two_tails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (j : Fin entries) (short : width j ≤ tail) :
    ∃ first : ℕ, ∀ bit : Fin (width j), ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first ∨
      ((tailAddress width fits ⟨j, bit⟩).1 : ℕ) = first + 1 := by
  let start := ∑ i : Fin j, width (Fin.castLE j.isLt.le i)
  refine ⟨start / tail, fun bit ↦ ?_⟩
  change (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _ ∨ (finSigmaFinEquiv ⟨j, bit⟩ : ℕ) / tail = _
  simp only [finSigmaFinEquiv_apply]
  exact interval_two_blocks start _ tail short bit

/-- Fill occupied positions from the public directory and unused positions with zero. -/
def storeTails {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (strings : (j : Fin entries) → Fin (width j) → Bool)
    (address : Fin processors × Fin tail) : Bool :=
  let flat := finProdFinEquiv address
  if h : flat.val < ∑ j, width j then
    let bit := finSigmaFinEquiv.symm ⟨flat.val, h⟩
    strings bit.1 bit.2
  else false

/-- Reading the assigned tail position recovers the original private bit. -/
theorem read_stored_bit {entries processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ processors * tail)
    (strings : (j : Fin entries) → Fin (width j) → Bool) (bit : (j : Fin entries) × Fin (width j)) :
    storeTails width strings (tailAddress width fits bit) = strings bit.1 bit.2 := by
  have hflat : finProdFinEquiv (tailAddress width fits bit) = Fin.castLE fits (finSigmaFinEquiv bit) :=
    Equiv.apply_symm_apply finProdFinEquiv _
  unfold storeTails
  rw [hflat]
  simp only [Fin.val_castLE, Fin.is_lt, dite_true]
  exact congrArg (fun b : (j : Fin entries) × Fin (width j) ↦ strings b.1 b.2)
    (finSigmaFinEquiv.symm_apply_apply bit)

/-- Record of one public demand. Each bundle/site pair is numbered once regardless of how many
copies share its private string at the destination cell. -/
def privateDemand {bundles sites : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (j : Fin (bundles * sites)) :
    (Fin bundles × Fin sites) × Cell :=
  let key := finProdFinEquiv.symm j
  (key, cell key)

/-- The public order has exactly one record delivering the full private string of each bundle
and site to its assigned cell. All reads in that record return the intended bits. -/
theorem private_delivery_once {bundles sites processors tail : ℕ} {Cell : Type*}
    (cell : Fin bundles × Fin sites → Cell) (width : Fin (bundles * sites) → ℕ)
    (fits : ∑ j, width j ≤ processors * tail) (strings : ∀ j, Fin (width j) → Bool)
    (key : Fin bundles × Fin sites) :
    ∃! j : Fin (bundles * sites), privateDemand cell j = (key, cell key) ∧
      ∀ bit : Fin (width j), storeTails width strings (tailAddress width fits ⟨j, bit⟩) = strings j bit := by
  refine ⟨finProdFinEquiv key, ⟨by simp [privateDemand], fun bit ↦ read_stored_bit ..⟩, ?_⟩
  intro j hj
  exact finProdFinEquiv.symm.injective ((congrArg Prod.fst hj.1).trans
    (finProdFinEquiv.symm_apply_apply key).symm)

/-- A team's private deliveries originate at distinct processor/bit addresses in its reserved
tails. This gives the required per-team bound even for uneven string lengths. -/
theorem private_origins_per_team {entries teams processors tail : ℕ} (width : Fin entries → ℕ)
    (fits : ∑ j, width j ≤ teams * processors * tail) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} ≤ processors * tail := by
  let addr := tailAddress width fits
  let decode : Fin (teams * processors) × Fin tail ≃ (Fin teams × Fin processors) × Fin tail :=
    finProdFinEquiv.symm.prodCongr (Equiv.refl _)
  let e := addr.trans decode.toEmbedding
  let localAddr (bit : {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team}) : Fin processors × Fin tail :=
    ((e bit.val).1.2, (e bit.val).2)
  have inj : Function.Injective localAddr := by
    intro x y heq
    apply Subtype.ext
    apply e.injective
    have hl := congrArg (fun p : Fin processors × Fin tail ↦ p.1) heq
    have hr := congrArg (fun p : Fin processors × Fin tail ↦ p.2) heq
    exact Prod.ext (Prod.ext (x.property.trans y.property.symm) hl) hr
  simpa using Fintype.card_le_of_injective localAddr inj

/-- Adding the actual literal of every processor to the private requests costs at most twice
the total literal width of a team, as in Proposition 7.2(iii). -/
theorem private_and_literal_source_bound {entries teams processors tail literal : ℕ}
    (width : Fin entries → ℕ) (fits : ∑ j, width j ≤ teams * processors * tail)
    (tail_le : tail ≤ literal) (team : Fin teams) :
    Fintype.card {bit : (j : Fin entries) × Fin (width j) //
      (finProdFinEquiv.symm ((tailAddress width fits bit).1)).1 = team} +
        processors * literal ≤ 2 * (processors * literal) := by
  have h := (private_origins_per_team width fits team).trans (Nat.mul_le_mul_left processors tail_le)
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueBox

/-!
# Finite support of the Cartier tests

Section 10.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses the exponent box with nonnegative polynomial coordinates and one signed Laurent
coordinate. This file proves the support assertion for the actual product in (10.3) and for
the compression of an arbitrary test in the proof that the residue vector is nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

open scoped BigOperators Pointwise

variable {σ ι E : Type*} [CommSemiring E]

/-- Laurent exponent vectors, with `none` denoting the coordinate of `t`. -/
abbrev Exponent (σ : Type*) := Option σ → ℤ

/-- Finite Laurent polynomials in the coordinates of the curve chart. -/
abbrev Laurent (σ E : Type*) [CommSemiring E] := AddMonoidAlgebra E (Exponent σ)

/-- The support box of §10.2, with signed exponents allowed only in the last variable. -/
def InBox (H : ℕ) (e : Exponent σ) : Prop :=
  (- (H : ℤ) ≤ e none ∧ e none ≤ H) ∧ ∀ i, 0 ≤ e (some i) ∧ e (some i) ≤ H

/-- The radius of the box of tests, for degree bound `L` and sum of equation degrees `S`. -/
def radius (L S : ℕ) : ℕ := 4 * (L + S + 2)

/-- Including the exponent vectors of ordinary polynomials among signed vectors. -/
def polynomialExponents (ι : Type*) : (ι →₀ ℕ) →+ (ι → ℤ) where
  toFun e i := e i
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- The polynomial chart equations embedded in the Laurent algebra. -/
noncomputable def toLaurent : MvPolynomial (Option σ) E →+* Laurent σ E :=
  AddMonoidAlgebra.mapDomainRingHom E (polynomialExponents _)

/-- Each coordinate of an embedded polynomial monomial is between zero and the total degree. -/
theorem polynomial_coordinate_bounds (g : MvPolynomial (Option σ) E)
    {e : Exponent σ} (he : e ∈ (toLaurent g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ g.totalDegree := by
  classical
  change e ∈ (g.coeff.mapDomain (polynomialExponents _)).support at he
  obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support he)
  change 0 ≤ (m i : ℤ) ∧ (m i : ℤ) ≤ g.totalDegree
  exact ⟨Int.natCast_nonneg _, by exact_mod_cast
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans (g.degreeOf_le_totalDegree i)⟩

/-- The polynomial factor multiplying each test before Cartier extraction. -/
noncomputable def equationProduct [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) : Laurent σ E :=
  toLaurent (∏ i, g i ^ (q - 1))

/-- The interval of possible shifts of a test exponent, including possible cancellations. -/
theorem equationProduct_coordinate_bounds [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) {e : Exponent σ}
    (he : e ∈ (equationProduct q g).coeff.support) (i : Option σ) :
    0 ≤ e i ∧ e i ≤ ((q - 1) * ∑ j, (g j).totalDegree : ℕ) := by
  obtain ⟨hl, hu⟩ := polynomial_coordinate_bounds _ he i
  refine ⟨hl, hu.trans ?_⟩
  exact_mod_cast calc
    (∏ j, g j ^ (q - 1)).totalDegree ≤ ∑ j, (g j ^ (q - 1)).totalDegree :=
      MvPolynomial.totalDegree_finsetProd _ _
    _ ≤ ∑ j, (q - 1) * (g j).totalDegree := Finset.sum_le_sum fun j _ =>
      MvPolynomial.totalDegree_pow _ _
    _ = _ := (Finset.mul_sum ..).symm

/-- The exponent inspected to compute the coefficient at `d` in the Cartier extraction. -/
def sourceIndex (q : ℕ) (d : Exponent σ) : Exponent σ :=
  fun i => q * d i + (q : ℤ) - 1

private theorem sourceIndex_injective {q : ℕ} (hq : 0 < q) :
    Function.Injective (sourceIndex (σ := σ) q) := by
  intro x y h
  funext i
  have hi := congrFun h i
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  apply mul_left_cancel₀ hq'
  change (q : ℤ) * x i + q - 1 = (q : ℤ) * y i + q - 1 at hi
  omega

/-- The coefficient operator of (10.2). The coefficient map is inverse Frobenius,
or the identity when `q` is a power of the coefficient field's cardinality. -/
noncomputable def extract (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E) :
    Laurent σ E := .ofCoeff
  ((f.coeff.comapDomain (sourceIndex q) (sourceIndex_injective hq).injOn).mapRange root root.map_zero)

/-- Coefficient rule for the Laurent-polynomial extraction. -/
theorem extract_coeff (q : ℕ) (hq : 0 < q) (root : E →+* E) (f : Laurent σ E)
    (d : Exponent σ) : (extract q hq root f).coeff d = root (f.coeff (sourceIndex q d)) := rfl

private theorem mem_source_of_mem_extract {q : ℕ} {hq : 0 < q} {root : E →+* E}
    {f : Laurent σ E} {d : Exponent σ} (hd : d ∈ (extract q hq root f).coeff.support) :
    sourceIndex q d ∈ f.coeff.support := by
  rw [Finsupp.mem_support_iff] at hd ⊢
  intro hz
  exact hd ((extract_coeff ..).trans (by rw [hz, map_zero]))

/-- Each exponent before extraction is the sum of an exponent of the test and a
nonnegative shift whose coordinates are bounded by `(q − 1) S`. -/
theorem before_extraction_bounds [Fintype ι] (q : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (f : Laurent σ E) {j : Exponent σ} (hj : j ∈ (f * equationProduct q g).coeff.support) :
    ∃ e ∈ f.coeff.support, ∀ i, e i ≤ j i ∧
      j i ≤ e i + ((q - 1) * ∑ k, (g k).totalDegree : ℕ) := by
  classical
  obtain ⟨e, he, a, ha, rfl⟩ :=
    Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset _ _ hj)
  refine ⟨e, he, fun i => ?_⟩
  obtain ⟨hl, hu⟩ := equationProduct_coordinate_bounds q g ha i
  change e i ≤ e i + a i ∧ e i + a i ≤ _
  omega

private theorem extracted_nonnegative {q d : ℤ} (hq : 0 < q) (hl : 0 ≤ q * d + q - 1) :
    0 ≤ d := by
  by_contra! h
  have := mul_le_mul_of_nonneg_left (show d ≤ -1 by omega) hq.le
  linarith

private theorem extracted_lower {q H d : ℤ} (hq : 1 ≤ q) (hH : 0 ≤ H)
    (hl : -H ≤ q * d + q - 1) : -H ≤ d := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show d ≤ -H - 1 by omega) (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) hH]

private theorem extracted_upper {q S L d : ℤ} (hq : 2 ≤ q) (hS : 0 ≤ S) (hL : 0 ≤ L)
    (hu : q * d + q - 1 ≤ 4 * (L + S + 2) + (q - 1) * S) :
    d + L ≤ 4 * (L + S + 2) := by
  by_contra! h
  have hd := mul_le_mul_of_nonneg_left (show 4 * (L + S + 2) - L + 1 ≤ d by omega)
    (by omega : 0 ≤ q)
  nlinarith [mul_nonneg (sub_nonneg.mpr hq) (show 0 ≤ 3 * L + 3 * S + 10 by omega)]

/-- The Laurent polynomial in a row of a residue pin matrix, as written in (10.3). -/
noncomputable def rowPolynomial [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) : Laurent σ E :=
  AddMonoidAlgebra.single μ a *
    extract q hq root (AddMonoidAlgebra.single e b * equationProduct q g)

/-- The coefficient of (10.3) before expressing it in the prime-field basis. -/
theorem rowPolynomial_coeff [Fintype ι] (q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ k : Exponent σ) : (rowPolynomial q hq g root a b e μ).coeff k =
      a * root ((AddMonoidAlgebra.single e b * equationProduct q g).coeff
        (sourceIndex q (k - μ))) := by
  rw [rowPolynomial, AddMonoidAlgebra.coeff_single_mul_apply, extract_coeff]
  simp only [sub_eq_add_neg, add_comm k]

/-- The support of (10.3) stays in the same box. The shift `μ` has zero Laurent coordinate
and coordinate bounds `0 ≤ μᵢ ≤ L`, as follows in particular from its total degree bound. -/
theorem row_supported [Fintype ι] {q L : ℕ} (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a b : E)
    (e μ : Exponent σ) (he : InBox (radius L (∑ k, (g k).totalDegree)) e)
    (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    {k : Exponent σ} (hk : k ∈ (rowPolynomial q (by omega) g root a b e μ).coeff.support) :
    InBox (radius L (∑ j, (g j).totalDegree)) k := by
  classical
  let S := ∑ j, (g j).totalDegree
  let H := radius L S
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hq' : (2 : ℤ) ≤ q := by exact_mod_cast hq
  obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp
    (AddMonoidAlgebra.support_coeff_single_mul_subset _ _ _ hk)
  have hs := mem_source_of_mem_extract hd
  obtain ⟨u, hu, hb⟩ := before_extraction_bounds q g _ hs
  have hue : u = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hu)
  subst u
  have hh (i : Option σ) := hb i
  have hwidth : (((q - 1) * S : ℕ) : ℤ) = ((q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  have upper (i : Option σ) (hi : e i ≤ H) : d i + L ≤ H := by
    apply le_trans (extracted_upper hq' (Int.natCast_nonneg S) (Int.natCast_nonneg L) ?_) hH.ge
    have h := (hh i).2
    change (q : ℤ) * d i + q - 1 ≤ e i + (((q - 1) * S : ℕ) : ℤ) at h
    rw [hwidth] at h
    linarith
  constructor
  · change - (H : ℤ) ≤ μ none + d none ∧ μ none + d none ≤ H
    rw [hμt, zero_add]
    refine ⟨extracted_lower (by omega) (Int.natCast_nonneg H) (he.1.1.trans (hh none).1), ?_⟩
    have := upper none he.1.2
    omega
  · intro i
    have hpos := extracted_nonnegative (by omega : (0 : ℤ) < q) ((he.2 i).1.trans (hh _).1)
    have htop := upper _ (he.2 i).2
    have := hμ i
    change 0 ≤ μ (some i) + d (some i) ∧ μ (some i) + d (some i) ≤ H
    omega

/-- For any test in `E[X,t,t⁻¹]`, taking `Q` larger than the absolute values of its
exponents brings the extracted test into the fixed box, independently of the test's degree. -/
theorem large_extraction_supported [Fintype ι] {Q : ℕ} (hQ : 0 < Q) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i))
    (hlarge : ∀ e ∈ f.coeff.support, ∀ i, (e i).natAbs < Q)
    {d : Exponent σ} (hd : d ∈ (extract Q hQ root (f * equationProduct Q g)).coeff.support) :
    InBox (radius L (∑ k, (g k).totalDegree)) d := by
  let S := ∑ k, (g k).totalDegree
  let H := radius L S
  have hQ' : (0 : ℤ) < Q := by exact_mod_cast hQ
  have hH : (H : ℤ) = 4 * ((L : ℤ) + S + 2) := by simp [H, radius]
  have hS : (0 : ℤ) ≤ S := Int.natCast_nonneg S
  have hwidth : (((Q - 1) * S : ℕ) : ℤ) = ((Q : ℤ) - 1) * S := by
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_one]
  obtain ⟨e, he, hspan⟩ := before_extraction_bounds Q g f (mem_source_of_mem_extract hd)
  have hsmall (i : Option σ) : - (Q : ℤ) < e i ∧ e i < Q := by
    have h := hlarge e he i
    omega
  have upper (i : Option σ) : d i ≤ S := by
    have hu := (hspan i).2
    change (Q : ℤ) * d i + Q - 1 ≤ e i + (((Q - 1) * S : ℕ) : ℤ) at hu
    rw [hwidth] at hu
    by_contra! hh
    have hm := mul_le_mul_of_nonneg_left (show (S : ℤ) + 1 ≤ d i by omega) hQ'.le
    nlinarith [(hsmall i).2]
  constructor
  · have hl := (hspan none).1
    change e none ≤ (Q : ℤ) * d none + Q - 1 at hl
    have hlow : -1 ≤ d none := by
      by_contra! hh
      have hm := mul_le_mul_of_nonneg_left (show d none ≤ -2 by omega) hQ'.le
      linarith [(hsmall none).1]
    have hu := upper none
    change - (H : ℤ) ≤ d none ∧ d none ≤ H
    omega
  · intro i
    have hpos := extracted_nonnegative hQ' ((hpoly e he i).trans (hspan _).1)
    have hu := upper (some i)
    change 0 ≤ d (some i) ∧ d (some i) ≤ H
    omega

/-- A positive power of any integer `p ≥ 2` suffices to compress a prescribed finite test
into the box. This auxiliary power may depend on the test. -/
theorem exists_large_extraction [Fintype ι] [Fintype σ] {p : ℕ} (hp : 2 ≤ p) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (f : Laurent σ E)
    (hpoly : ∀ e ∈ f.coeff.support, ∀ i, 0 ≤ e (some i)) :
    ∃ u > 0, ∀ root : E →+* E, ∀ d ∈
      (extract (p ^ u) (pow_pos (by omega) _) root (f * equationProduct (p ^ u) g)).coeff.support,
      InBox (radius L (∑ k, (g k).totalDegree)) d := by
  classical
  let T := ∑ e ∈ f.coeff.support, ∑ i, (e i).natAbs
  refine ⟨T + 1, by omega, fun root d hd => ?_⟩
  apply large_extraction_supported _ L g root f hpoly _ hd
  intro e he i
  have hi := Finset.single_le_sum (fun j _ => Nat.zero_le (e j).natAbs) (Finset.mem_univ i)
  have he' := Finset.single_le_sum (fun e' _ => Nat.zero_le (∑ j, (e' j).natAbs)) he
  have h : (e i).natAbs ≤ T := hi.trans he'
  exact (h.trans (Nat.le_succ T)).trans_lt (Nat.lt_pow_self (by omega))

/-- In an interval shorter than the multiplicative group order, no distinct Laurent exponents
are congruent. The interval may start at a negative exponent. -/
theorem eq_of_modEq_of_mem_interval {lo W N a b : ℤ} (hW : W < N)
    (ha : lo ≤ a ∧ a ≤ lo + W) (hb : lo ≤ b ∧ b ≤ lo + W) (hab : a ≡ b [ZMOD N]) :
    a = b := by
  have h := (hab.sub_right lo).eq
  rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)] at h
  omega

end ResidueBox

end BorderVNP
end Computability
end OAI

end
