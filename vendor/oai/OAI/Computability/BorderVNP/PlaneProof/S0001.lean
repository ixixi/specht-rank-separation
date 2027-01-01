module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
public import OAI.Computability.VPVNP.RAMTapeWord
public import OAI.Computability.VPVNP.StructuredStackTotal
public import OAI.Computability.VPVNP.ChoiceWitness
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Group.Unbundled.Int
public import Mathlib.Algebra.Order.Ring.Int
public import OAI.Computability.VPVNP.SliceArithmeticCallClear
public import OAI.Computability.VPVNP.RAMTapeRoutinePorts
public import OAI.Computability.VPVNP.RAMBuckets
public import Mathlib.Algebra.BigOperators.Group.List.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeGuard

/-! # Checking a burst probe against its cap and address space

The controller preserves all three RAM operands. It consumes their temporary copies in
little-endian order, subtracting the requested length from the cap and adding it to
the starting address. A carry out of the address sum is legal precisely when every
lower sum bit was zero, so a half-open interval may end at the address-space boundary.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstGuard

open VPVNP RAMTape BurstRAM TapeWord

/-- Original operands, their disposable copies, the common copy scratch, and the verdict stack. -/
inductive Port
  | address | length | cap | addressCopy | lengthCopy | capCopy | temp | flag
  deriving DecidableEq

instance : Fintype Port := derive_fintype% Port

/-- Three one-bit registers carried from a less significant column to the next. -/
private structure Flags where
  carry : Bool
  nonzero : Bool
  borrow : Bool
  deriving DecidableEq, Fintype

private def initial : Flags := ⟨false, false, false⟩

private def next (f : Flags) (a q c : Bool) : Flags :=
  let digit := addBit f.carry a q
  ⟨digit.2, f.nonzero || digit.1, (subBit f.borrow c q).2⟩

private def ok (f : Flags) : Bool := !f.borrow && !(f.carry && f.nonzero)

private def test (f : Flags) (as qs cs : List Bool) : Prop :=
  value qs + f.borrow.toNat ≤ value cs ∧
    value as + value qs + f.carry.toNat + f.nonzero.toNat ≤ 2^as.length

private instance (f : Flags) (as qs cs : List Bool) : Decidable (test f as qs cs) :=
  inferInstanceAs (Decidable (_ ∧ _))

private theorem subtract_column (b q c : Bool) (x y : ℕ) :
    q.toNat + 2*x + b.toNat ≤ c.toNat + 2*y ↔ x + (subBit b c q).2.toNat ≤ y := by
  cases b <;> cases q <;> cases c <;> simp [subBit] <;> omega

private theorem add_column (k z a q : Bool) (x y limit : ℕ) :
    a.toNat + 2*x + (q.toNat + 2*y) + k.toNat + z.toNat ≤ limit*2 ↔
      x + y + (addBit k a q).2.toNat + (z || (addBit k a q).1).toNat ≤ limit := by
  cases k <;> cases z <;> cases a <;> cases q <;> simp [addBit] <;> omega

private theorem test_cons (f : Flags) (a q c : Bool) (as qs cs : List Bool) :
    test f (a :: as) (q :: qs) (c :: cs) ↔ test (next f a q c) as qs cs := by
  simp only [test, next, value, List.length_cons, pow_succ, subtract_column, add_column]

private theorem ok_nil (f : Flags) : ok f = decide (test f [] [] []) := by
  obtain ⟨a,b,c⟩ := f
  cases a <;> cases b <;> cases c <;> decide

private inductive Phase
  | address (f : Flags)
  | length (f : Flags) (a : Bool)
  | cap (f : Flags) (a q : Bool)
  | finish (b : Bool)
  deriving Fintype

private def readCopies : Routine Port Phase where
  entry := .address initial
  code
    | .address f => .pop .addressCopy fun v => some (v.elim (.finish (ok f)) (.length f))
    | .length f a => .pop .lengthCopy fun v => some (v.elim (.finish false) (.cap f a))
    | .cap f a q => .pop .capCopy fun v => some (v.elim (.finish false) (fun c => .address (next f a q c)))
    | .finish b => .push .flag b none

private def frame (s : Stacks Port) (as qs cs flags : List Bool) : Stacks Port
  | .addressCopy => as | .lengthCopy => qs | .capCopy => cs | .flag => flags
  | k => s k

private theorem write_address (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .addressCopy bits = frame s bits qs cs fs := by
  funext i; cases i <;> rfl

private theorem write_length (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .lengthCopy bits = frame s as bits cs fs := by
  funext i; cases i <;> rfl

private theorem write_cap (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .capCopy bits = frame s as qs bits fs := by
  funext i; cases i <;> rfl

private theorem write_flag (s : Stacks Port) (as qs cs fs bits : List Bool) :
    Function.update (frame s as qs cs fs) .flag bits = frame s as qs cs bits := by
  funext i; cases i <;> rfl

private theorem read_runs (s : Stacks Port) (flags : List Bool) (f : Flags) (as qs cs : List Bool)
    (hq : as.length = qs.length) (hc : as.length = cs.length) :
    StackRuns readCopies.standalone (3*as.length+2) (some (.address f)) (frame s as qs cs flags)
      none (frame s [] [] [] (decide (test f as qs cs) :: flags)) := by
  induction as generalizing f qs cs with
  | nil =>
    cases qs <;> cases cs <;> simp_all only [List.length_cons, List.length_nil, Nat.zero_ne_add_one]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simp only [frame, write_address, write_flag, List.tail_nil, ok_nil]
    exact .nil ..
  | cons a as ih =>
    cases qs with
    | nil => simp at hq
    | cons q qs =>
      cases cs with
      | nil => simp at hc
      | cons c cs =>
        rw [List.length_cons, show 3*(as.length+1)+2 = ((3*as.length+2)+1)+1+1 by omega]
        refine .cons (.pop rfl) (.cons (.pop rfl) (.cons (.pop rfl) ?_))
        simp only [frame, write_address, write_length, write_cap, List.head?_cons, List.tail_cons, Option.elim_some]
        simpa only [test_cons] using ih (next f a q c) qs cs (Nat.succ.inj hq) (Nat.succ.inj hc)

/-- Fixed finite routine for validating one burst. It pushes one decision bit. -/
def program : FiniteRoutine Port :=
  (((SuccessorFields.prependCopy .address .addressCopy .temp).followedBy
     (SuccessorFields.prependCopy .length .lengthCopy .temp)).followedBy
     (SuccessorFields.prependCopy .cap .capCopy .temp)).followedBy (.ofRoutine readCopies)

/-- Input representation for the guard, including all four initially empty work stacks. -/
structure Ready {w : ℕ} (a q c : Word w) (s : Stacks Port) : Prop where
  /-- Little-endian address. -/
  address : s .address = wordBits a
  /-- Little-endian requested length. -/
  length : s .length = wordBits q
  /-- Little-endian public cap. -/
  cap : s .cap = wordBits c
  /-- No pending address-copy bits. -/
  addressCopy : s .addressCopy = []
  /-- No pending length-copy bits. -/
  lengthCopy : s .lengthCopy = []
  /-- No pending cap-copy bits. -/
  capCopy : s .capCopy = []
  /-- The shared copy scratch is clean. -/
  temp : s .temp = []

/-- The complete physical guard costs exactly eighteen instructions per bit and eight
instructions for empty scans and the verdict. The sole change to the bank is the new flag. -/
theorem runs {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s) :
    program.Runs (18*w+8) s
      (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) := by
  let as := wordBits a
  let qs := wordBits q
  let cs := wordBits c
  let fs := s .flag
  have clean : frame s [] [] [] fs = s := by
    funext i; cases i <;> first | rfl | exact h.addressCopy.symm | exact h.lengthCopy.symm | exact h.capCopy.symm
  have h1 := SuccessorFields.prependCopy_runs Port.address .addressCopy .temp (by decide) (by decide)
    (by decide) (frame s [] [] [] fs) h.temp
  have h2 := SuccessorFields.prependCopy_runs Port.length .lengthCopy .temp (by decide) (by decide)
    (by decide) (frame s as [] [] fs) h.temp
  have h3 := SuccessorFields.prependCopy_runs Port.cap .capCopy .temp (by decide) (by decide)
    (by decide) (frame s as qs [] fs) h.temp
  simp only [frame, write_address, h.address, length_wordBits, List.append_nil] at h1
  simp only [frame, write_length, h.length, length_wordBits, List.append_nil] at h2
  simp only [frame, write_cap, h.cap, length_wordBits, List.append_nil] at h3
  have h4 := read_runs s fs initial as qs cs (by simp [as, qs]) (by simp [as, cs])
  have he : test initial as qs cs ↔ q.val ≤ c.val ∧ a.val+q.val ≤ 2^w := by
    simp [test, initial, as, qs, cs, value_wordBits]
  have h4' : (FiniteRoutine.ofRoutine readCopies).Runs (3*w+2) (frame s as qs cs fs)
      (frame s [] [] [] (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs)) := by
    change StackRuns readCopies.standalone (3*w+2) (some (.address initial)) _ none _
    simpa only [as, length_wordBits, he] using h4
  have all := ((h1.followedBy h2).followedBy h3).followedBy h4'
  rw [← write_flag s [] [] [] fs (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: fs), clean] at all
  simpa only [program, show 5*w+2+(5*w+2)+(5*w+2)+(3*w+2) = 18*w+8 by omega] using all

/-- Every continuation receives the decision and the exact remaining fuel. -/
theorem allStops {w : ℕ} (a q c : Word w) (s : Stacks Port) (h : Ready a q c s)
    (cont : ℕ → Stacks Port → Prop) (fuel : ℕ) :
    program.body.AllStops cont (fuel+(18*w+8)) s ↔
      cont fuel (Function.update s .flag (decide (q.val ≤ c.val ∧ a.val+q.val ≤ 2^w) :: s .flag)) :=
  (runs a q c s h).allStops_iff cont fuel

end TeamBurstGuard

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.SignedPaths

/-!
# The signed path count in §2.2

We use the self-delimiting two-tape program format of `VPVNP.UniversalMachine`. A halt in
state one returns minus one when the work tape head reads binary one (symbol two), and plus
one otherwise. State zero, malformed inputs and timeouts return zero. A Boolean string has
one slot per tick. At deterministic steps and after a halt, only zero is valid padding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP.UniversalMachine

/-- Signed output observed at the end of a clocked run. -/
def haltOutput {extra : ℕ} (c : Config extra) : ℤ :=
  if c.state.val = 1 then (if c.secondTape.head = 2 then -1 else 1) else 0

/-- Sum of the signed leaves in the binary computation tree, including a halt at time zero. -/
def signedPaths (p : Program) : ℕ → Config p.extra → ℤ
  | 0, c => haltOutput c
  | fuel + 1, c =>
    if c.state.val = 1 then haltOutput c else if c.state.val = 0 then 0 else
      match branches p c with
      | .stop => 0
      | .one a => signedPaths p fuel (advance c a)
      | .two a b => signedPaths p fuel (advance c a) + signedPaths p fuel (advance c b)

private theorem signedPaths_halt (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 1) : signedPaths p t c = haltOutput c := by
  cases t <;> simp [signedPaths, h]

private theorem signedPaths_reject (p : Program) (t : ℕ) (c : Config p.extra)
    (h : c.state.val = 0) : signedPaths p t c = 0 := by
  cases t <;> simp [signedPaths, haltOutput, h]

private theorem signedPaths_succ (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p (t + 1) c =
      signedPaths p t (choiceStep p c false) + signedPaths p t (choiceStep p c true) := by
  have hbad := signedPaths_reject p t (reject c) rfl
  by_cases ha : c.state.val = 1
  · simp [signedPaths, choiceStep, ha, hbad, signedPaths_halt p t c ha]
  by_cases hr : c.state.val = 0
  · simp [signedPaths, choiceStep, hr, signedPaths_reject p t c hr]
  cases h : branches p c <;> simp [signedPaths, choiceStep, ha, hr, h, hbad]

/-- One canonical zero-padded choice string per path, weighted by the output of that path. -/
theorem signedPaths_eq_sum (p : Program) (t : ℕ) (c : Config p.extra) :
    signedPaths p t c =
      ∑ w : Fin t → Bool, haltOutput ((List.ofFn w).foldl (choiceStep p) c) := by
  induction t generalizing c with
  | zero => simp [signedPaths]
  | succ t ih =>
    rw [signedPaths_succ, ih, ih,
      ← (Fin.consEquiv (fun _ : Fin (t + 1) => Bool)).sum_comp,
      Fintype.sum_prod_type, Fintype.sum_bool, add_comm]
    simp [Fin.consEquiv]

/-- A single deterministically verified witness for the coefficient of input `x`. -/
def signedWitness {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => haltOutput ((List.ofFn w).foldl (choiceStep p) (initial p (List.ofFn x)))

/-- The integer coefficient `U*_n(x)` in (2.1) of the border-circuit paper. -/
def signedCount {n : ℕ} (x : Fin n → Bool) : ℤ :=
  match decode (List.ofFn x) with
  | none => 0
  | some p => signedPaths p (n ^ 100) (initial p (List.ofFn x))

/-- The signed path sum is an ordinary finite Boolean witness sum over the integers. -/
theorem signedCount_eq_sum_witnesses {n : ℕ} (x : Fin n → Bool) :
    signedCount x = ∑ w, signedWitness x w := by
  cases h : decode (List.ofFn x) <;> simp [signedCount, signedWitness, h, signedPaths_eq_sum]

/-- A witness is weighted by one of the three allowed signed outputs. -/
theorem abs_signedWitness_le {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    |signedWitness x w| ≤ 1 := by
  cases h : decode (List.ofFn x) <;> simp only [signedWitness, h, haltOutput]
  · decide
  · split_ifs <;> decide

/-- The verifier returns exactly one of the three output labels permitted by the manuscript. -/
theorem signedWitness_values {n : ℕ} (x : Fin n → Bool) (w : Fin (n ^ 100) → Bool) :
    signedWitness x w = 0 ∨ signedWitness x w = 1 ∨ signedWitness x w = -1 :=
  Int.abs_le_one_iff.mp (abs_signedWitness_le x w)

/-- The coefficient magnitude bound from §2.2, with binary branching and clock `n^100`. -/
theorem abs_signedCount_le {n : ℕ} (x : Fin n → Bool) :
    |signedCount x| ≤ 2 ^ (n ^ 100) := by
  rw [signedCount_eq_sum_witnesses]
  calc
    _ ≤ ∑ w, |signedWitness x w| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _w : Fin (n ^ 100) → Bool, (1 : ℤ) :=
      Finset.sum_le_sum fun w _ => abs_signedWitness_le x w
    _ = _ := by simp

/-- On a nonempty all-zero input the empty program halts immediately with output plus one. -/
theorem signedCount_allFalse {n : ℕ} (hn : 0 < n) :
    signedCount (fun _ : Fin n => false) = 1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  simp only [signedCount, List.ofFn_succ, decode_false_cons]
  rw [signedPaths_halt _ _ _ rfl]
  rfl

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateCleanup

/-! # Reclaiming the private stacks at a team validator return

The finite control visits the private ports once in a fixed order. Each nonempty pop
discards one bit, each empty pop advances to the next port, and the last instruction
returns to the caller. The caller may choose the return label using a sign held in control.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCleanup

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {k : ℕ} {K L R : Type}

/-- The number of pops and the final return, including one empty pop at every private port. -/
def steps [Fintype K] (s : Stacks K) : ℕ := (∑ i, (s i).length) + Fintype.card K + 1

private theorem cleanup_exact [DecidableEq K] (ks : List K) (hd : ks.Nodup) (s : Stacks K) :
    (cleanup ks).Runs ((ks.map fun i => (s i).length).sum + ks.length + 1) s (erased ks s) := by
  induction ks generalizing s with
  | nil =>
    have h : erased [] s = s := by funext j; simp [erased]
    rw [h]
    exact Routine.runs_ret s
  | cons i ks ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    have lengths : (ks.map fun j => ((Function.update s i []) j).length) =
        (ks.map fun j => (s j).length) := by
      apply List.map_congr_left
      intro j hj
      have hji : j ≠ i := fun h => hi (h ▸ hj)
      rw [Function.update_of_ne hji]
    have bank : erased ks (Function.update s i []) = erased (i :: ks) s := by
      funext j
      by_cases hji : j = i <;> by_cases hj : j ∈ ks <;> simp [erased, hji, hj]
    have tail := ih hd (Function.update s i [])
    rw [lengths, bank] at tail
    simpa only [cleanup, List.map_cons, List.sum_cons, List.length_cons, Nat.add_assoc,
      Nat.add_left_comm, Nat.add_comm] using (clear_runs i s).followedBy tail

/-- Visit the private stacks in numerical order and return with all of them empty. -/
def routine (k : ℕ) : FiniteRoutine (Fin k) := cleanup (List.finRange k)

/-- Every private bit is popped exactly once, including on a completely empty bank. -/
theorem runs (s : Stacks (Fin k)) : (routine k).Runs (steps s) s (fun _ => []) := by
  have h := cleanup_exact (List.finRange k) (List.nodup_finRange k) s
  have hb : erased (List.finRange k) s = fun _ => [] := by funext i; simp [erased]
  simpa only [routine, steps, Fintype.card_fin, ← List.sum_toFinset _ (List.nodup_finRange k),
    List.toFinset_finRange, List.length_finRange, hb] using h

/-- The installed routine empties its private bank and preserves every other port. -/
theorem runs_onPorts [DecidableEq L] (ports : Fin k → L) (hp : Function.Injective ports)
    (base : Stacks L) :
    ((routine k).onPorts ports).Runs (steps (base ∘ ports)) base
      (installStacks ports base (fun _ => [])) := by
  have h := (routine k).runs_onPorts hp base (runs (base ∘ ports))
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

/-- Choose a fixed order for any finite set of private port names. -/
noncomputable def all (K : Type) [Fintype K] : FiniteRoutine K :=
  cleanup (List.ofFn (Fintype.equivFin K).symm)

/-- Cleanup of a finite named bank has the same exact cost as cleanup in numerical order. -/
theorem all_runs [Fintype K] [DecidableEq K] (s : Stacks K) :
    (all K).Runs (steps s) s (fun _ => []) := by
  let e := (Fintype.equivFin K).symm
  have h := cleanup_exact (List.ofFn e) (List.nodup_ofFn.mpr e.injective) s
  have hm (i : K) : i ∈ List.ofFn e := List.mem_ofFn.mpr (e.surjective i)
  have hb : erased (List.ofFn e) s = fun _ => [] := by funext i; simp [erased, hm]
  have hs := e.sum_comp (fun i => (s i).length)
  simpa only [all, e, steps, List.map_ofFn, List.sum_ofFn, Function.comp_apply, hs,
    List.length_ofFn, hb] using h

/-- An installed cleanup resumes at the caller's designated label in exactly its local time.
Using one label map per saved sign retains that sign through every pop and the return. -/
theorem all_linked [Fintype K] [DecidableEq K] [DecidableEq L] (target : StackCode L R)
    (ports : K → L) (hp : Function.Injective ports) (label : (all K).State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = ((all K).body.code q).rename ports (fun x => x.elim resume label)) :
    StackRuns target (steps (base ∘ ports)) (label (all K).body.entry) base resume
      (installStacks ports base (fun _ => [])) := by
  have h := (all_runs (base ∘ ports)).lift ports hp (fun x => x.elim resume label) base (by
    rintro (_ | q) hr
    · contradiction
    · exact rows q)
  rwa [installStacks_eq hp base (base ∘ ports) (fun _ => rfl)] at h

end TeamPrivateCleanup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBlocks

/-!
# Scheduling the instructions of a team in Lemma 7.1

A processor consumes the longest initial segment fitting its own block. An instruction costs
one tick plus the length of its burst, with zero additional cost for an ordinary instruction.
The payload can include the instruction's private choices and its signed output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Team

open VPVNP.RAMBuckets (cost cost_append cost_eq_zero_iff)

variable {α : Type*}

/-- Take the longest prefix whose total charge fits the available ticks. -/
def splitBlock (burst : α → ℕ) : ℕ → List α → List α × List α
  | _, [] => ([], [])
  | h, a :: xs => if 1 + burst a ≤ h then
      let rest := splitBlock burst (h - (1 + burst a)) xs
      (a :: rest.1, rest.2)
    else ([], a :: xs)

/-- A processor executes its prefix in full, handing off only when the next call would overflow. -/
def MaximalBlock (burst : α → ℕ) (h : ℕ) (front tail : List α) : Prop :=
  cost burst front ≤ h ∧ ∀ a xs, tail = a :: xs → h < cost burst front + (1 + burst a)

/-- Splitting a block preserves the path and meets both local handoff tests. -/
theorem splitBlock_spec (burst : α → ℕ) (h : ℕ) (xs : List α) :
    let p := splitBlock burst h xs
    p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := by
  induction xs generalizing h with
  | nil => exact ⟨rfl, Nat.zero_le _, by simp [splitBlock]⟩
  | cons a xs ih =>
    by_cases fits : 1 + burst a ≤ h
    · simp only [splitBlock, fits, ↓reduceIte, List.cons_append]
      obtain ⟨hf, hc, ht⟩ := ih (h - (1 + burst a))
      refine ⟨congrArg (List.cons a) hf, ?_, ?_⟩
      · simp only [cost]; omega
      · intro b ys hy
        have := ht b ys hy
        simp only [cost]; omega
    · simp only [splitBlock, fits, ↓reduceIte, List.nil_append]
      refine ⟨trivial, Nat.zero_le _, ?_⟩
      intro b ys e
      cases e
      simpa only [cost, Nat.zero_add] using Nat.lt_of_not_ge fits

/-- The local handoff tests force the split, including at a halt or an exact boundary. -/
theorem MaximalBlock.eq_splitBlock {burst : α → ℕ} {h : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) :
    splitBlock burst h (front ++ tail) = (front, tail) := by
  induction front generalizing h with
  | nil =>
    cases tail with
    | nil => rfl
    | cons a xs =>
      have stop := valid.2 a xs rfl
      simp only [cost, Nat.zero_add] at stop
      simp [splitBlock, Nat.not_le.mpr stop]
  | cons a front ih =>
    obtain ⟨bound, stop⟩ := valid
    simp only [cost] at bound stop
    have fits : 1 + burst a ≤ h := by omega
    have tailValid : MaximalBlock burst (h - (1 + burst a)) front tail := by
      refine ⟨by omega, ?_⟩
      intro b ys eq
      have := stop b ys eq
      omega
    simp [splitBlock, fits, ih tailValid]

/-- A nonhalting handoff leaves at most the maximum burst length unused. -/
theorem MaximalBlock.idle_le {burst : α → ℕ} {h maxBurst : ℕ} {front tail : List α}
    (valid : MaximalBlock burst h front tail) (hne : tail ≠ [])
    (bounded : ∀ a ∈ tail, burst a ≤ maxBurst) : h - cost burst front ≤ maxBurst := by
  cases tail with
  | nil => contradiction
  | cons a xs =>
    have hs := valid.2 a xs rfl
    have hb := bounded a (List.mem_cons_self ..)
    omega

/-- Partition a path among consecutive processors, filling empty blocks after a halt. -/
def teamBlocks (burst : α → ℕ) (h : ℕ) : ℕ → List α → List (List α)
  | 0, _ => []
  | r + 1, xs => let p := splitBlock burst h xs
                 p.1 :: teamBlocks burst h r p.2

/-- The local stop rule holds at every processor boundary. -/
def ValidBlocks (burst : α → ℕ) (h : ℕ) : List (List α) → Prop
  | [] => True
  | front :: rest => MaximalBlock burst h front rest.flatten ∧ ValidBlocks burst h rest

@[simp] theorem teamBlocks_length (burst : α → ℕ) (h r : ℕ) (xs : List α) :
    (teamBlocks burst h r xs).length = r := by
  induction r generalizing xs with
  | zero => rfl
  | succ r ih => simp [teamBlocks, ih]

/-- Every path below the effective tick capacity fits, with all private choices preserved. -/
theorem teamBlocks_spec (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    (teamBlocks burst h r xs).flatten = xs ∧ ValidBlocks burst h (teamBlocks burst h r xs) := by
  induction r generalizing xs with
  | zero =>
    have he := (cost_eq_zero_iff burst xs).mp (by simpa using cap)
    subst xs; exact ⟨rfl, trivial⟩
  | succ r ih =>
    let p := splitBlock burst h xs
    obtain ⟨hflat, hblock⟩ : p.1 ++ p.2 = xs ∧ MaximalBlock burst h p.1 p.2 := splitBlock_spec ..
    have htail (a) (ha : a ∈ p.2) : burst a ≤ maxBurst :=
      bounded a (hflat ▸ List.mem_append_right _ ha)
    have restCap : cost burst p.2 ≤ r * (h - maxBurst) := by
      by_cases empty : p.2 = []
      · simp [empty, cost]
      · have idle := hblock.idle_le empty htail
        have total : cost burst p.1 + cost burst p.2 = cost burst xs := by rw [← cost_append, hflat]
        rw [Nat.succ_mul] at cap
        omega
    obtain ⟨flat, valid⟩ := ih p.2 htail restCap
    change p.1 ++ (teamBlocks burst h r p.2).flatten = xs ∧
      MaximalBlock burst h p.1 (teamBlocks burst h r p.2).flatten ∧ _
    rw [flat]; exact ⟨hflat, hblock, valid⟩

/-- The boundary tests uniquely recover the partition from its full path. -/
theorem ValidBlocks.eq_teamBlocks {burst : α → ℕ} {h : ℕ} {blocks : List (List α)}
    (valid : ValidBlocks burst h blocks) : teamBlocks burst h blocks.length blocks.flatten = blocks := by
  induction blocks with
  | nil => rfl
  | cons front rest ih =>
    obtain ⟨hb, hr⟩ := valid
    simp [teamBlocks, hb.eq_splitBlock, ih hr]

/-- Existence and uniqueness of the team schedule at the tick bound of Lemma 7.1. -/
theorem existsUnique_teamBlocks (burst : α → ℕ) (h maxBurst r : ℕ) (xs : List α)
    (bounded : ∀ a ∈ xs, burst a ≤ maxBurst) (cap : cost burst xs ≤ r * (h - maxBurst)) :
    ∃! blocks : List (List α), blocks.length = r ∧ blocks.flatten = xs ∧ ValidBlocks burst h blocks := by
  refine ⟨teamBlocks burst h r xs, ⟨teamBlocks_length .., teamBlocks_spec burst h maxBurst r xs bounded cap⟩, ?_⟩
  rintro bs ⟨hlen, hflat, valid⟩
  simpa [hlen, hflat] using valid.eq_teamBlocks.symm

/-- Multiplying local path weights in execution order preserves the global path weight. -/
theorem prod_block_weights {M : Type*} [Monoid M] (weight : α → M)
    {blocks : List (List α)} {xs : List α} (flat : blocks.flatten = xs) :
    (blocks.map (fun block => (block.map weight).prod)).prod = (xs.map weight).prod := by
  subst xs
  induction blocks with
  | nil => rfl
  | cons front rest ih => simp [ih]

end Team

end BorderVNP
end Computability
end OAI

end
