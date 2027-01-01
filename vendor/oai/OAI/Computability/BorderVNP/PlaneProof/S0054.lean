module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0045
public import OAI.Computability.BorderVNP.PlaneProof.S0001
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.VPVNP.RAMTapeISADispatch
public import OAI.Computability.VPVNP.RAMTapeRoutinePorts
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import Mathlib.Data.Nat.Log
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
public import OAI.Computability.BorderVNP.PlaneProof.S0012

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeStep

/-! # One physical probe in a team's consecutive burst read

A guessed word is both the previous and resulting value of a read-only probe. The
machine emits its two physical records, accumulates its bits for the private verifier
and advances the shared address and tick before starting the next guess.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP RAMTape BurstRAM RAMSerialization TeamProbeEmit

variable {w H : ℕ}

/-- The emitter's registers, the reversed private string, and the caller's loop ports. -/
inductive Port where
  | probe (p : TeamProbeEmit.Port)
  | privateReverse | privateInput | marks | width | saved
  deriving DecidableEq, Fintype

/-- A logical operand in the shared probe emitter. -/
abbrev word (i : Operand) : Port := .probe (.operand i)

private def operands (a tick old : Word w) : Operand → Word w
  | .address => a
  | .tick => tick
  | .before | .after => old

/-- The two widened sorting slots for a read-only burst probe. -/
def pair (a tick old : Word w) : List (WordRecord (w+1)) :=
  let z := operands a tick old
  TeamTapeSorting.wordPair (widenRecord (TeamProbeEmit.probe z)) (probeFits z)

/-- At a burst-word boundary the next guess starts on a blank previous-word stack. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (WordRecord (w+1))) (rev : List Bool) (s : Stacks Port) : Prop where
  /-- Address of the next consecutive word. -/
  address : s (word .address) = BurstRAM.wordBits a
  /-- Logical time of this probe. -/
  time : s (word .tick) = BurstRAM.wordBits tick
  /-- Destination for the next word guess. -/
  before : s (word .before) = []
  /-- The read-only probe's result word will be staged here. -/
  after : s (word .after) = []
  /-- Words read so far, accumulated in reverse bit order. -/
  bytes : s .privateReverse = rev
  /-- Empty temporary stack for copying and incrementing words. -/
  scratch : s (.probe .temp) = []
  /-- Reusable widened registers contain at most one widened word. -/
  lifted : ∀ k, (s (.probe (.lifted k))).length ≤ w+1
  /-- The physical sorter already contains precisely the specified prefix. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serialization registers fit the sorting width. -/
  fields : ∀ j, (s (.probe (.buffer (.field j)))).length ≤ w+1

private abbrev tmp : Port := .probe .temp

private def finish : FiniteRoutine Port :=
  ((EvaluatorRadixDivision.reverseOnto (word .before) .privateReverse).followedBy
    (SliceArithmetic.CallClear.clear (word .after))).followedBy
    ((increment (word .address) tmp).followedBy (increment (word .tick) tmp))

/-- The deterministic portion of one burst iteration, immediately after the word guess. -/
def program : FiniteRoutine Port :=
  ((TeamWords.assign (word .before) (word .after) tmp).followedBy
    (TeamProbeEmit.program.onPorts Port.probe)).followedBy finish

/-- The post-guess machine emits exactly the read and write halves, collects the old
word in reverse, clears both guess operands, advances both counters modulo the word
range, and preserves the four caller stacks. -/
theorem runs {hw : 2 ≤ w+1} {a tick : Word w} {rs : List (WordRecord (w+1))}
    {rev : List Bool} {s : Stacks Port} (ready : Ready hw H a tick rs rev s)
    (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 200*w+230 ∧ program.Runs n (Function.update s (word .before) (BurstRAM.wordBits old)) out ∧
      Ready hw H (next a) (next tick) (rs++pair a tick old) ((BurstRAM.wordBits old).reverse++rev) out ∧
      out .marks = s .marks ∧ out .width = s .width ∧ out .saved = s .saved ∧
      out .privateInput = s .privateInput := by
  let g := Function.update s (word .before) (BurstRAM.wordBits old)
  let u := Function.update g (word .after) (BurstRAM.wordBits old)
  have hg : g (word .before) = BurstRAM.wordBits old := Function.update_self ..
  have copy := TeamWords.assign_runs (word .before) (word .after) tmp (by decide) (by decide)
    (by decide) g ready.scratch
  rw [hg, length_wordBits, show g (word .after) = [] from ready.after] at copy
  have staged : Staged hw H (operands a tick old) rs (u ∘ Port.probe) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact ready.address
    | tick => exact ready.time
    | before => exact hg
    | after => exact Function.update_self (word .after) (BurstRAM.wordBits old) g
  obtain ⟨n,emitted,hn,emitRun,endStage⟩ := TeamProbeEmit.runs staged free
  let v := installStacks Port.probe u emitted
  have inj : Function.Injective Port.probe := fun _ _ he => Port.probe.inj he
  have inside : v ∘ Port.probe = emitted := funext (installStacks_at inj u emitted)
  have outside {p : Port} (hp : ∀ i, Port.probe i ≠ p) : v p = u p :=
    installStacks_outside u emitted hp
  have emit := TeamProbeEmit.program.runs_onPorts inj u emitRun
  rw [installStacks_eq inj u (u ∘ Port.probe) (fun _ => rfl)] at emit
  rw [← inside] at endStage
  have oldV : v (word .before) = BurstRAM.wordBits old := endStage.operands .before
  have afterV : v (word .after) = BurstRAM.wordBits old := endStage.operands .after
  have revV : v .privateReverse = rev := (outside (by simp)).trans ready.bytes
  let r := Function.update (Function.update v (word .before) []) .privateReverse ((BurstRAM.wordBits old).reverse++rev)
  have collect := EvaluatorRadixDivision.reverseOnto_runs (src := word .before) (dst := .privateReverse)
    (by decide) v r rfl (by simp [r, oldV, revV]) (fun k hk hd => by simp [r, hk, hd])
  rw [oldV, length_wordBits] at collect
  let cleared := Function.update r (word .after) []
  have clear := SliceArithmetic.CallClear.clear_runs (word .after) r
  rw [show r (word .after) = BurstRAM.wordBits old from afterV, length_wordBits] at clear
  let bumped := Function.update cleared (word .address) (BurstRAM.wordBits (next a))
  let out := Function.update bumped (word .tick) (BurstRAM.wordBits (next tick))
  have ha := increment_runs (word .address) tmp (by decide) cleared a
    (endStage.operands .address) endStage.scratch
  have ht := increment_runs (word .tick) tmp (by decide) bumped tick
    (endStage.operands .tick) endStage.scratch
  refine ⟨_, out, ?_, (copy.followedBy emit).followedBy ((collect.followedBy clear).followedBy
    (ha.followedBy ht)), ?_, outside (by simp), outside (by simp), outside (by simp), outside (by simp)⟩
  · simp only [List.length_nil]; omega
  · exact ⟨by simp [out, bumped, word], by simp [out], by simp [out, bumped, cleared, r, word],
      by simp [out, bumped, cleared, word], by simp [out, bumped, cleared, r, word],
      endStage.scratch, endStage.work, endStage.buffer, endStage.fields⟩

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateFragment

/-!
# Linking a private multitape call to the processor validator

The outer finite control designates a continuation for each of the three returned
weights. A native branch uses exactly one bit on its choice tape. Movement of
the bit planes and cleanup of every private work stack are deterministic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateFragment

open VPVNP.RAMTape TeamPrivateTape

variable {K R : Type} {Q : Type*} {d : ℕ}

/-- A path with its exact list of binary choices. Its natural index counts continuing
transitions, and the result records the sign on the terminal (or zero on rejection). -/
inductive Run (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option Bool →
    (Fin d → Track) → Prop
  | stop {q t accept neg} (h : P q (heads t) = .halt accept neg) :
    Run P 0 q t [] (if accept then some neg else none) t
  | one {q t c n bs out u} (h : P q (heads t) = .one c) (rest : Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t bs out u
  | two {q t l r n bs out u} (b : Bool) (h : P q (heads t) = .two l r)
    (rest : let c := if b then r else l; Run P n c.next (c.apply t) bs out u) :
    Run P (n+1) q t (b :: bs) out u

/-- Space along a native path grows by at most one cell per track per transition. -/
theorem Run.cells_le {P : Table Q d} {n q t bs out u} (run : Run P n q t bs out u) :
    cells u ≤ cells t + n * d := by
  induction run with
  | stop => simp
  | @one q t c n bs out u _ _ ih =>
    have := cells_apply_le c t
    exact ih.trans (by rw [Nat.succ_mul]; omega)
  | @two q t l r n bs out u b _ _ ih =>
    have := cells_apply_le (if b then r else l) t
    exact ih.trans (by rw [Nat.succ_mul]; omega)

/-- An auxiliary deterministic replay of a stack code on a supplied list of choice bits.
Ordinary instructions preserve the entire list and a binary row consumes its head. -/
def replay (C : StackCode K R) : StackCode K (R × List Bool)
  | (q, bs) => match C q with
    | .choose l r => match bs with
      | [] => .halt false
      | b :: tail => .goto ((if b then r else l), tail)
    | op => op.rename id (fun q' => (q', bs))

/-- Lifting a deterministic stack segment to replay leaves all choice bits untouched. -/
theorem replay_segment [DecidableEq K] {C : StackCode K R} {n q s q' s'}
    (run : StackRuns C n q s q' s') (bs : List Bool) :
    StackRuns (replay C) n (q, bs) s (q', bs) s' := by
  induction run with
  | nil => exact .nil ..
  | cons step _ ih =>
    cases step with
    | push h => exact .cons (.push (by simp [replay, h])) ih
    | @pop k f h => exact .cons (.pop (k := k) (f := fun b => (f b, bs)) (by simp [replay, h, Function.comp_def])) ih
    | goto h => exact .cons (.goto (by simp [replay, h])) ih

/-- Named fragment labels, including separate cleanup controls for the three possible returns. -/
abbrev Label (Q : Type*) (d : ℕ) := State Q d ⊕ (Option Bool × (TeamPrivateCleanup.all (Port d)).State)

/-- Install the private code at caller labels. Every halt first jumps into cleanup and
resumes at the caller's continuation for that sign. -/
noncomputable def rows (P : Table Q d) (ports : Port d → K) (label : Label Q d → R)
    (resume : Option Bool → R) : Label Q d → StackOp K R
  | .inl q => match code P q with
    | .halt accept => .goto (label (.inr (if accept then some (negative P q) else none,
        (TeamPrivateCleanup.all (Port d)).body.entry)))
    | op => op.rename ports (label ∘ Sum.inl)
  | .inr (out, z) => ((TeamPrivateCleanup.all (Port d)).body.code z).rename ports
      (fun next => next.elim (resume out) (fun z' => label (.inr (out, z'))))

/-- Entry label of the installed routine with the prescribed initial scanned symbols. -/
def entry (label : Label Q d → R) (start : Q) (t : Fin d → Track) : R :=
  label (.inl (.ready start (heads t)))

private theorem install_twice (ports : Port d → K) (hp : Function.Injective ports)
    (base : Stacks K) (s u : Stacks (Port d)) :
    installStacks ports (installStacks ports base s) u = installStacks ports base u := by
  funext k
  by_cases hk : ∃ j, ports j = k
  · obtain ⟨j, rfl⟩ := hk; simp [installStacks_at hp]
  · simp [installStacks_outside (hl := not_exists.mp hk)]

private theorem linked_sweep [DecidableEq K] (P : Table Q d) (ports : Port d → K)
    (hp : Function.Injective ports) (label : Label Q d → R) (resume : Option Bool → R)
    (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (c : Command Q d) (t : Fin d → Track) (bits : List Bool) :
    StackRuns (replay C) (2*d+1) (label (.inl (.sweep c 0 (heads t))), bits)
      (installStacks ports base (bank t)) (entry label c.next (c.apply t), bits)
      (installStacks ports base (bank (c.apply t))) := by
  apply replay_segment
  apply (sweep_run P c t).lift ports hp (label ∘ Sum.inl) base
  intro u hu
  rw [Function.comp_apply, hr]
  cases h : code P u <;> simp_all [rows]

/-- Replay of an actual native path enters the specified sign continuation with its exact
choices consumed, all private bit stacks empty, and every caller stack outside the bank
preserved. The exact cost includes clearing all occupied cells and checking each empty port. -/
theorem run_linked [DecidableEq K] {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u)
    (ports : Port d → K) (hp : Function.Injective ports) (label : Label Q d → R)
    (resume : Option Bool → R) (C : StackCode K R) (hr : ∀ z, C (label z) = rows P ports label resume z)
    (base : Stacks K) (suffix : List Bool) :
    StackRuns (replay C) (n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u))
      (entry label q t, bs ++ suffix) (installStacks ports base (bank t))
      (resume out, suffix) (installStacks ports base (fun _ => [])) := by
  induction native with
  | @stop q t accept neg h =>
    let out := if accept then some neg else none
    have hc := TeamPrivateCleanup.all_linked C ports hp (fun z => label (.inr (out,z))) (resume out)
      (installStacks ports base (bank t)) (fun z => hr (.inr (out,z)))
    have hb : installStacks ports base (bank t) ∘ ports = bank t := funext (fun j => installStacks_at hp base (bank t) j)
    rw [hb, install_twice ports hp] at hc
    have he : C (entry label q t) =
        .goto (label (.inr (out, (TeamPrivateCleanup.all (Port d)).body.entry))) := by
      rw [entry, hr]; simp [rows, code, h, negative, out]
    simpa only [Nat.zero_mul, Nat.zero_add, Nat.add_comm 1, List.nil_append] using
      (StackRuns.cons (StackStep.goto (by simp [replay, he])) (replay_segment hc suffix))
  | @one q t c n bs out u h _ ih =>
    have he : C (entry label q t) = .goto (label (.inl (.sweep c 0 (heads t)))) := by
      rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base c t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by simp [replay, he])) (sweep.trans ih)
  | @two q t l r n bs out u b h _ ih =>
    have he : C (entry label q t) = .choose (label (.inl (.sweep l 0 (heads t))))
        (label (.inl (.sweep r 0 (heads t)))) := by rw [entry, hr]; simp [rows, code, h]
    have sweep := linked_sweep P ports hp label resume C hr base (if b then r else l) t (bs ++ suffix)
    rw [show (n+1)*(2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) =
      ((2*d+1) + (n*(2*d+2)+1+TeamPrivateCleanup.steps (bank u))) + 1 by ring]
    exact .cons (.goto (by cases b <;> simp [replay, he])) (sweep.trans ih)

/-- The total elementary time, including cleanup, is linear in the private input space
and native transition bound for fixed track count. -/
theorem run_cost_le {P : Table Q d} {n q t bs out u} (native : Run P n q t bs out u) :
    n * (2*d+2) + 1 + TeamPrivateCleanup.steps (bank u) ≤
      n * (3*d+2) + cells t + 2*d + 2 := by
  have h := native.cells_le
  rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  calc
    _ ≤ n*(2*d+2)+1 + (cells t + n*d + d*2 + 1) := by omega
    _ = _ := by ring

end TeamPrivateFragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamOpcode

/-! # The finite instruction table of the signed team RAM

Ordinary word instructions use the project's register arithmetic and jumps. Explicit
sign and private call opcodes extend that fixed table. A call reads the consecutive words
selected by its address and length registers. Registers and the counter persist across all
ordinary and private calls. A zero divisor and forbidden operations reject.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.RAMTape

variable {v w p r k m : ℕ}

/-- Choose the base opcode or one of the two additional kinds of signed team instruction. -/
inductive Tag (p r m : ℕ) where
  | native
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  | callReg (routineID address length : Fin r) (next : Fin p)
  deriving DecidableEq

/-- One fixed table, whose literals can be installed at any runtime width. -/
structure Program (p r k m : ℕ) where
  /-- Finite register, arithmetic, conditional, and external probe table. -/
  base : Template p r k
  /-- Signed instructions and read-only private macro calls. -/
  tag : Fin p → Tag p r m

/-- Control and the finite register bank at an instruction boundary. -/
structure State (w p r : ℕ) where
  /-- Instruction counter. -/
  pc : Fin p
  /-- Words carried across instructions and handoffs. -/
  reg : Fin r → Word w

/-- Lift the registers into the existing physical arithmetic dispatcher, with no private log. -/
def State.logged (s : State w p r) : LogConfig w p r := ⟨s.pc, 0, s.reg, []⟩

/-- Register actions dispatched without involving hidden private memory or a return stack. -/
def permitted : Instr v p r k → Bool
  | .loadPrivate .. | .storePrivate .. | .returnState .. => false
  | _ => true

/-- Register requiring a nonzero operand for Euclidean division. -/
def divisor : Instr v p r k → Option (Fin r)
  | .binary .div _ _ y _ | .binary .mod _ _ y _ => some y
  | _ => none

/-- The admissibility check uses the original bank before a binary opcode can overwrite its
own divisor. -/
def enabled (i : Instr v p r k) (s : State w p r) : Bool :=
  permitted i && (divisor i).all fun y => decide (s.reg y ≠ 0)

/-- Translate a decoded ordinary action to the local/shared instructions of §7.2. -/
def nativeAction : CallAction w (LogConfig w p r) → TeamRAM.Instr w (State w p r)
  | .localStep s => .localStep ⟨s.pc, s.reg⟩ .plus
  | .branch f => .choose fun b => ⟨(f b).pc, (f b).reg⟩
  | .read a f => .load a fun v => ⟨(f v).pc, (f v).reg⟩
  | .write a v s => .store a v ⟨s.pc, s.reg⟩
  | .finish none => .accept
  | .finish (some _) | .reject => .reject

/-- The signed private macros have exactly the private word input and choice list in the
manuscript's local call semantics. -/
abbrev Macros (w m : ℕ) := Fin m → List (Word w) → List Bool → Option TeamRAM.Sign

/-- The decoded finite table operating on actual persistent register values. -/
def Program.fetch (P : Program p r k m) (pub : Fin k → Word w) (macros : Macros w m)
    (s : State w p r) : TeamRAM.Instr w (State w p r) :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then nativeAction ((i.resize w).runLogged pub s.logged) else .reject
  | .sign minus next => .localStep { s with pc := next } (if minus then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select m (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- A typed exit tells the enclosing processor which continuation and old-word probes to run. -/
inductive Exit (p r m : ℕ) where
  | native (action : ISA.Callback p r)
  | sign (negative : Bool) (next : Fin p)
  | call (routine : Fin m) (address length : Fin r) (next : Fin p)
  deriving DecidableEq, Fintype

/-- A dynamically selected subroutine reaches the same typed callback as a literal
routine number. An invalid identifier rejects before any private choice or probe. -/
def selectedExit (id : Option (Fin m)) (address length : Fin r) (next : Fin p) : Exit p r m :=
  id.elim (.native .reject) (fun j => .call j address length next)

/-- The semantics of the physical exit after arithmetic register preparation. -/
def Exit.action (macros : Macros w m) (s : LogConfig w p r) : Exit p r m → TeamRAM.Instr w (State w p r)
  | .native cb => nativeAction (cb.action s)
  | .sign b next => .localStep ⟨next, s.reg⟩ (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) ⟨next, s.reg⟩

/-- The typed exit and the bank prepared before the external word or choice is obtained. -/
def prepare (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) : Exit p r m × LogConfig w p r :=
  match P.tag s.pc with
  | .native => let i := P.base.code s.pc
               if enabled i s then
                 (.native (ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)), ISA.post i pub s.logged)
               else (.native .reject, s.logged)
  | .sign b next => (.sign b next, s.logged)
  | .call j a l next => (.call j a l next, s.logged)
  | .callReg idReg a l next => (selectedExit (TeamOpcodeSelect.select m (s.reg idReg).val) a l next,s.logged)

/-- The word-level dispatcher obtains precisely the next adaptive instruction, with no
prior access to the unknown word returned by a shared-memory load. -/
theorem prepare_action (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (macros : Macros w m) :
    (prepare P pub s).1.action macros (prepare P pub s).2 = P.fetch pub macros s := by
  cases h : P.tag s.pc with
  | native =>
    by_cases he : enabled (P.base.code s.pc) s = true
    · simp only [prepare, Program.fetch, h, he, ↓reduceIte, Exit.action, ISA.callback_action]
    · simp [prepare, Program.fetch, h, he, Exit.action, nativeAction, ISA.Callback.action]
  | sign b j => simp [prepare, Program.fetch, h, Exit.action, State.logged]
  | call j a l q => simp [prepare, Program.fetch, h, Exit.action, State.logged]

  | callReg idReg a l next =>
    cases hs : TeamOpcodeSelect.select m (s.reg idReg).val <;>
      simp [prepare,Program.fetch,h,hs,selectedExit,Exit.action,nativeAction,ISA.Callback.action,State.logged]

end TeamOpcode

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateInput

/-! # Loading a binary string onto the input tape of a private machine

The first pop supplies the scanned symbol. The loader reverses the remaining bits onto
scratch, then pops them in reverse order and pushes each digit onto the input tape's right
bit stacks. The two passes restore the original order and empty the scratch stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateInput

open VPVNP.RAMTape TeamPrivateTape

variable {g m : ℕ} {Γ R : Type*}

/-- Ports touched by the input loader. Each lane is one right-neighbor stack. -/
inductive Port (g : ℕ)
  /-- Unconsumed binary input, first bit at the top. -/
  | raw
  /-- Holds the reversed tail while the loader fills the output lanes. -/
  | scratch
  /-- Right-neighbor bits of one symbol track of the selected input tape. -/
  | lane (j : Fin g)
  deriving DecidableEq, Fintype

/-- The first digit, the digit being distributed, and the bounded lane cursor are finite. -/
inductive State (g : ℕ)
  /-- Pop the initial scanned digit, including the empty-input case. -/
  | start
  /-- Read the next bit of the tail. -/
  | reverse (head : Option Bool)
  /-- Save one tail bit on the reversal stack. -/
  | stash (head : Option Bool) (b : Bool)
  /-- Read the next bit from the reversed tail. -/
  | take (head : Option Bool)
  /-- Push the encoded digit onto the remaining symbol tracks. -/
  | spread (head : Option Bool) (b : Bool) (j : Fin (g+1))
  /-- Return the original first digit to the simulator. -/
  | done (head : Option Bool)
  deriving Fintype

/-- Fixed elementary instructions for any binary-to-symbol encoding. -/
def code (enc : Bool → Fin g → Bool) : StackCode (Port g) (State g)
  | .start => .pop .raw .reverse
  | .reverse h => .pop .raw fun b => b.elim (.take h) (.stash h)
  | .stash h b => .push .scratch b (.reverse h)
  | .take h => .pop .scratch fun b => b.elim (.done h) (fun x => .spread h x 0)
  | .spread h b j => if hj : j.val < g then
      .push (.lane ⟨j.val, hj⟩) (enc b ⟨j.val, hj⟩) (.spread h b (⟨j.val, hj⟩ : Fin g).succ)
    else .goto (.take h)
  | .done _ => .halt false

/-- Raw stack, reversal scratch, and the right neighbors in each bit plane. -/
def store (raw scratch : List Bool) (lanes : Fin g → List Bool) : Stacks (Port g)
  | .raw => raw
  | .scratch => scratch
  | .lane j => lanes j

private theorem setRaw (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .raw w = store w y z := by
  funext j; cases j <;> simp [store]

private theorem setScratch (x y : List Bool) (z : Fin g → List Bool) (w : List Bool) :
    Function.update (store x y z) .scratch w = store x w z := by
  funext j; cases j <;> simp [store]

private theorem setLane (x y : List Bool) (z : Fin g → List Bool) (i : Fin g) (w : List Bool) :
    Function.update (store x y z) (.lane i) w = store x y (Function.update z i w) := by
  funext j
  cases j with
  | raw | scratch => simp [store]
  | lane j => by_cases he : j = i <;> simp [store, he]

variable (enc : Bool → Fin g → Bool) (h : Option Bool)

private theorem reverse_run (xs acc : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) (2*xs.length+1) (.reverse h) (store xs acc z)
      (.take h) (store [] (xs.reverse ++ acc) z) := by
  induction xs generalizing acc with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, Option.elim_none, List.tail_nil, List.reverse_nil,
      List.nil_append, setRaw]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ, show 2*xs.length+2+1 = (2*xs.length+1)+1+1 by omega]
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_cons, Option.elim_some, List.tail_cons, setRaw]
    refine .cons (.push rfl) ?_
    simpa only [store, setScratch, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b :: acc)

private def filledLanes (b : Bool) (z : Fin g → List Bool) (n : ℕ) (j : Fin g) : List Bool :=
  if j.val < n then enc b j :: z j else z j

private theorem spread_run (b : Bool) (scratch : List Bool) (z : Fin g → List Bool)
    (n : ℕ) (i : Fin (g+1)) (hn : i.val + n = g) :
    StackRuns (code enc) (n+1) (.spread h b i) (store [] scratch (filledLanes enc b z i.val))
      (.take h) (store [] scratch (fun j => enc b j :: z j)) := by
  induction n generalizing i with
  | zero =>
    have hi : i.val = g := by omega
    have hz : filledLanes enc b z i.val = fun j => enc b j :: z j := by
      funext j; simp [filledLanes, hi, j.isLt]
    rw [hz]
    exact .cons (.goto (by simp [code, hi])) (.nil ..)
  | succ n ih =>
    let j : Fin g := ⟨i.val, by omega⟩
    have hc : code enc (.spread h b i) = .push (.lane j) (enc b j) (.spread h b j.succ) := by
      simp [code, j.isLt, j]
    have hz : Function.update (filledLanes enc b z i.val) j (enc b j :: filledLanes enc b z i.val j) =
        filledLanes enc b z j.succ.val := by
      funext l
      by_cases hl : l = j
      · subst l; simp [filledLanes, j]
      · have hd : l.val ≠ i.val := fun he => hl (Fin.ext he)
        have he : l.val < i.val+1 ↔ l.val < i.val := by omega
        simp [filledLanes, hl, j, he]
    refine .cons (.push hc) ?_
    rw [setLane]
    simp only [store]
    rw [hz]
    exact ih j.succ (by dsimp [j]; omega)

private theorem take_run (xs : List Bool) (z : Fin g → List Bool) :
    StackRuns (code enc) ((g+2)*xs.length+1) (.take h) (store [] xs z)
      (.done h) (store [] [] (fun j => (xs.map (fun b => enc b j)).reverse ++ z j)) := by
  induction xs generalizing z with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [store, List.head?_nil, List.tail_nil, Option.elim_none, setScratch,
      List.map_nil, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    have hs := spread_run enc h b xs z g 0 (by simp)
    have hz : filledLanes enc b z 0 = z := by funext j; simp [filledLanes]
    rw [Fin.val_zero, hz] at hs
    have hr := hs.trans (ih (fun j => enc b j :: z j))
    rw [List.length_cons, Nat.mul_succ, show (g+2)*xs.length+(g+2)+1 =
      (g+1 + ((g+2)*xs.length+1))+1 by omega]
    refine .cons (.pop rfl) ?_
    simpa only [store, List.head?_cons, List.tail_cons, Option.elim_some, setScratch,
      List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append] using hr

/-- Exact loading time, valid also for an empty input or zero symbol tracks. -/
def steps (g : ℕ) (bs : List Bool) : ℕ := (g+4)*bs.tail.length+3

/-- The first bit is retained in control and all remaining bits occur in their original order
in every lane. Both unbounded auxiliary stacks are empty on return. -/
theorem runs (bs : List Bool) :
    StackRuns (code enc) (steps g bs) .start (store bs [] (fun _ => []))
      (.done bs.head?) (store [] [] (fun j => bs.tail.map (fun b => enc b j))) := by
  have r := reverse_run enc bs.head? bs.tail [] (fun _ => [])
  have t := take_run enc bs.head? bs.tail.reverse (fun _ => [])
  simp only [List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at r t
  have he : steps g bs = ((2*bs.tail.length+1)+((g+2)*bs.tail.length+1))+1 := by
    unfold steps; ring
  rw [he]
  refine .cons (.pop rfl) ?_
  simpa only [store, setRaw] using r.trans t

/-- Raw and scratch stacks alongside the full bank of native tape bit tracks. -/
abbrev NativePort (m g : ℕ) := Bool ⊕ TeamPrivateTape.Port (m*g)

/-- Install the loader's output lanes as the selected tape's right-neighbor stacks. -/
def ports (i : Fin m) : Port g → NativePort m g
  | .raw => .inl false
  | .scratch => .inl true
  | .lane j => .inr (finProdFinEquiv (i,j), true)

/-- Every stack used by the loader has a distinct physical port. -/
theorem ports_injective (i : Fin m) : Function.Injective (ports (g := g) i) := by
  intro p q h
  cases p <;> cases q <;> simp_all [ports]

/-- Before loading, only the raw binary input port is occupied. -/
def initial (bs : List Bool) : Stacks (NativePort m g) :=
  Sum.elim (fun b => if b then [] else bs) (fun _ => [])

/-- The native simulator sees its prescribed tape bank, with both loader auxiliaries empty. -/
def loaded (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    Stacks (NativePort m g) := Sum.elim (fun _ => []) (bank (tracks a (input a.blank digit i bs)))

/-- Fixed lookup of the initial scanned bits from the first pop of the input stack. -/
def headBits (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (b : Option Bool) :
    Fin (m*g) → Bool := fun j =>
  let p := finProdFinEquiv.symm j
  if p.1 = i then a.bits ((b.map digit).getD a.blank) p.2 else false

/-- Initial head bits agree with the native tape input, including its empty case. -/
theorem headBits_eq (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool) :
    headBits a digit i bs.head? = heads (tracks a (input a.blank digit i bs)) := by
  funext j
  obtain ⟨⟨t, k⟩, rfl⟩ := finProdFinEquiv.surjective j
  by_cases he : t = i <;>
    simp [headBits, heads, tracks, input, SymbolTape.track, he, a.blank_bits, List.head?_map]

/-- Replace the return for each possible first pop by the caller's simulator entry for
the corresponding native tuple of scanned bits. -/
def withHead (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R) : State g → R
  | .done h => entry (headBits a digit i h)
  | q => label q

private theorem loaded_at (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (j : Port g) :
    loaded a digit i bs (ports i j) =
      store [] [] (fun k => bs.tail.map (fun b => a.bits (digit b) k)) j := by
  cases j with
  | raw | scratch => rfl
  | lane k =>
    cases bs <;> simp [loaded, ports, store, bank, tracks, input, SymbolTape.track, List.map_map,
      Function.comp_def]

private theorem loaded_outside (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (p : NativePort m g) (hp : ∀ j, ports i j ≠ p) :
    loaded a digit i bs p = initial bs p := by
  rcases p with (b | ⟨k, side⟩)
  · cases b
    · exact (hp .raw rfl).elim
    · rfl
  · obtain ⟨⟨t, j⟩, rfl⟩ := finProdFinEquiv.surjective k
    by_cases ht : t = i
    · subst t
      cases side
      · simp [loaded, initial, bank, tracks, input, SymbolTape.track]
      · exact (hp (.lane j) rfl).elim
    · cases side <;> simp [loaded, initial, bank, tracks, input, SymbolTape.track, ht]

/-- Link the loader to an arbitrary native simulator entry. On every raw binary string its
deterministic run prepares exactly the native input tapes and scanned bits in linear time. -/
theorem native_runs (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (bs : List Bool)
    (target : StackCode (NativePort m g) R) (label : State g → R)
    (entry : (Fin (m*g) → Bool) → R)
    (rows : ∀ q, ((code (fun b => a.bits (digit b))) q).returns = false →
      target (withHead a digit i label entry q) =
        ((code (fun b => a.bits (digit b))) q).rename (ports i) (withHead a digit i label entry)) :
    StackRuns target (steps g bs) (label .start) (initial bs)
      (entry (heads (tracks a (input a.blank digit i bs)))) (loaded a digit i bs) := by
  have r := (runs (fun b => a.bits (digit b)) bs).lift (ports i) (ports_injective i)
    (withHead a digit i label entry) (initial bs) rows
  have hin (p : Port g) : initial bs (ports i p) = store bs [] (fun _ => []) p := by
    cases p <;> rfl
  rw [installStacks_eq (ports_injective i) _ _ hin, installStacks_frame (ports_injective i)
    (loaded_at a digit i bs) (loaded_outside a digit i bs)] at r
  simpa only [withHead, headBits_eq] using r

end TeamPrivateInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputLayout

/-! # Staging a full processor literal and its routing fields

Both cut lengths fit in `⌈log₂(n+1)⌉` bits at processor length `n`. The parser recovers
the complete prescribed memory segment, including its own program prefix and both length
fields. A following finite table emits exactly two canonical physical slots for each input
bit. Its named-port embedding retains all private parser state and the independent interior
routing bytes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP BurstRAM RAMTape RAMSerialization

/-- Public lengths occupy a fixed compact binary width determined by the processor input length. -/
def digits (n m : ℕ) : List Bool :=
  BurstRAM.wordBits (Fin.ofNat (2^(Nat.clog 2 (n+1))) m)

theorem digits_value {n m : ℕ} (hm : m ≤ n) : TapeWord.value (digits n m) = m := by
  simp only [digits, TapeWord.value_wordBits, Fin.val_ofNat]
  exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hm).trans_le (Nat.le_pow_clog (by decide) _))

/-- Bit count including both delimiters in the pinned compact length fields. -/
theorem length_parameters (n m i : ℕ) :
    (parameters (digits n m) (digits n i)).length = 4*Nat.clog 2 (n+1)+2 := by
  simp [parameters, digits, Evaluator.InputBank.length_fieldBits]
  omega

/-- The complete length-`n` tape, with a literal of length `t₀`, free residual literal
bits, exterior and pin data, routing input and canonical trailing zeros. -/
theorem run_layout (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    raw.length = n ∧ literal.length = t₀ ∧ ∃ t ≤ 46*n+19,
      program.Runs t (initial raw)
        (loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ padding) data routing) := by
  intro m publicBits literal data pad raw
  have hl : literal.length = t₀ := by simpa [literal, publicBits, length_parameters, Nat.add_assoc] using hf
  have hd : data.length = m := by simp [data, inputData, hl, m, Nat.add_assoc]
  have hr : raw.length = n := by simp only [raw, List.length_append, hd, pad, List.length_replicate]; omega
  have hm : TapeWord.value (digits n m) = data.length := (digits_value (by dsimp [m]; omega)).trans hd.symm
  have hi := digits_value (show routing.length ≤ n by omega)
  obtain ⟨t, ht, htape⟩ := runs (UniversalMachine.tableBits p) (digits n m) (digits n routing.length)
    free pins routing exterior (n-(m+routing.length)) hm hi
  have htab : (UniversalMachine.tableBits p).length ≤ n := by
    have hh : (UniversalMachine.tableBits p).length ≤ (UniversalMachine.programPrefix p).length := by
      simp [UniversalMachine.programPrefix]
    omega
  have hbits : Nat.clog 2 (n+1) ≤ n := Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := n))
  change t ≤ 5*raw.length + 10*(UniversalMachine.tableBits p).length + 12*(data.length+routing.length) +
    9*((digits n m).length+(digits n routing.length).length) + 2*(n-(m+routing.length)) + 19 at ht
  simp only [digits, length_wordBits, hr, hd] at ht
  exact ⟨hr, hl, t, by dsimp [m] at *; omega, htape⟩

/-- Processor ports for the input parser and the physical record emitter. -/
abbrev InitPort := Port ⊕ TeamTapeInputEmit.Port

/-- The emitter consumes the actual extracted header. Its other ports hold the staged
address cursor and the growing physical sorting buffer. -/
def emitPort : TeamTapeInputEmit.Port → InitPort
  | .bits => .inl (.cut .header)
  | k => .inr k

private theorem emitPort_inj : Function.Injective emitPort := by
  intro i j h
  cases i <;> cases j <;> simp_all [emitPort]

/-- The joined fixed input splitter and initialization-pair emitter. -/
def parserAndEmitter : FiniteRoutine InitPort :=
  (program.onPorts Sum.inl).followedBy (TeamTapeInputEmit.program.onPorts emitPort)

/-- A staged record buffer and cursor suffice on entry; the emitter's bit port is wired
directly to the output of the parser. Each initialization record is then appended and
the interior routing stack is kept bit for bit. -/
theorem initialize_runs {w H a : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool))
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2+free.length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n)
    (s : Stacks TeamTapeInputEmit.Port) (rs : List (WordRecord w))
    (ready : TeamTapeInputEmit.Ready hw H a [] rs s) :
    let m := t₀+exterior.flatten.length+pins.length
    let publicBits := parameters (digits n m) (digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ publicBits ++ free
    let data := inputData literal exterior pins
    let padding := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ padding
    2*(a+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ t out, t ≤ 46*n+19 + TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs t (Sum.elim (initial raw) s) out ∧
        TeamTapeInputEmit.Ready hw H (a+data.length) []
          (rs ++ TeamTapeInputEmit.records w a data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = routing := by
  intro m publicBits literal data pad raw fits cap
  obtain ⟨_, _, t, ht, hr⟩ := run_layout p n t₀ free pins routing exterior hf hsize
  let u := loaded (UniversalMachine.programPrefix p) (free ++ exterior.flatten ++ pins ++ routing ++ pad) data routing
  let mid : Stacks InitPort := Sum.elim u s
  have parse : (program.onPorts Sum.inl).Runs t (Sum.elim (initial raw) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective hr
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  have r : TeamTapeInputEmit.Ready hw H a data rs (mid ∘ emitPort) :=
    ⟨rfl, ready.cursor, ready.buffer, ready.fields⟩
  obtain ⟨k, v, hk, hrun, hout⟩ := TeamTapeInputEmit.runs r fits cap
  let out := installStacks emitPort mid v
  have hstart : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  have emit := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid hrun
  rw [hstart] at emit
  have he : out ∘ emitPort = v := funext fun k => installStacks_at emitPort_inj mid v k
  exact ⟨_, out, Nat.add_le_add ht hk, parse.followedBy emit, he ▸ hout,
    installStacks_outside mid v (fun k => by cases k <;> simp [emitPort])⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputEmitSetup

/-! # Initializing the team record-buffer stacks from the processor's public fields

The padded binary starting address supplies the width for the zero word. Four scans
of the unary bucket capacity allocate every sorting slot. The header, the address
word, and the public capacity are preserved while the fixed named-stack table prepares
the cursor and buffer. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputEmit.Setup

open VPVNP BurstRAM RAMTape

/-- Public data and named ports of the emitter. -/
inductive Port where
  | start | bucket | emit (p : TeamTapeInputEmit.Port)
  deriving DecidableEq, Fintype

private abbrev scratch := Port.emit (.buffer .temp)
private abbrev zeros := Port.emit (.buffer .zeros)
private abbrev remaining := Port.emit (.buffer .remaining)

private def copyCursor := SuccessorFields.prependCopy Port.start (.emit .cursor) scratch
private def zeroWord := WordCopy.mapWord scratch zeros (fun _ => false) .start
private def addSlots := WordCopy.mapWord scratch remaining (fun _ => true) .bucket

private def slotCopies : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => addSlots.followedBy (slotCopies k)

/-- Copy the starting address, form the zero word and install four free slots per
unit of the public capacity. -/
def setup : FiniteRoutine Port :=
  (copyCursor.followedBy zeroWord).followedBy (slotCopies 4)

/-- Initial public parameters and input bits, with empty scratch and record storage. -/
def input (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .start => wordBits (word w a)
  | .bucket => List.replicate H true
  | .emit .bits => bs
  | _ => []

/-- Public parameters preserved, cursor and empty record buffer installed. -/
def prepared (w H a : ℕ) (bs : List Bool) : Stacks Port
  | .emit .cursor => wordBits (word w a)
  | .emit (.buffer .zeros) => List.replicate w false
  | .emit (.buffer .remaining) => List.replicate (4*H) true
  | p => input w H a bs p

private theorem slotCopies_runs (k H : ℕ) (s : Stacks Port) (hs : s scratch = [])
    (hH : (s .bucket).length = H) :
    (slotCopies k).Runs (k*(5*H+2)+1) s
      (Function.update s remaining (List.replicate (k*H) true ++ s remaining)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let mid := Function.update s remaining (List.replicate H true ++ s remaining)
    have h₁ : addSlots.Runs (5*H+2) s mid := by
      simpa [addSlots, mid, List.map_const', hH] using
        WordCopy.mapWord_run scratch remaining (fun _ => true) (by decide : Port.bucket ≠ scratch)
          (by decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs) (by simpa [mid] using hH)
    have run := h₁.followedBy h₂
    rw [show (k+1)*(5*H+2)+1 = (5*H+2)+(k*(5*H+2)+1) by ring, Nat.succ_mul k H, List.replicate_add]
    simpa only [slotCopies, mid, Function.update_self, Function.update_idem, List.append_assoc] using run

/-- Exact deterministic execution from the parsed layout and header. The table derives the
word width from the address and the free-slot marks from the bucket tally. -/
theorem setup_runs (w H a : ℕ) (bs : List Bool) :
    setup.Runs (10*w+20*H+13) (input w H a bs) (prepared w H a bs) := by
  let s := input w H a bs
  let x := Function.update s (.emit .cursor) (wordBits (word w a))
  let y := Function.update x zeros (List.replicate w false)
  have hx : copyCursor.Runs (5*w+2) s x := by
    simpa [copyCursor, s, x, input] using SuccessorFields.prependCopy_runs Port.start (.emit .cursor)
      scratch (by decide) (by decide) (by decide) s rfl
  have hy : zeroWord.Runs (5*w+2) x y := by
    simpa [zeroWord, x, y, s, input] using WordCopy.zero_template scratch zeros
      (by decide : Port.start ≠ scratch) (by decide) (by decide) x rfl rfl
  have hz := slotCopies_runs 4 H y rfl (by simp [y,x,s,input])
  have hout : Function.update y remaining (List.replicate (4*H) true ++ y remaining) =
      prepared w H a bs := by
    funext p; cases p with
    | start => rfl
    | bucket => rfl
    | emit q =>
      cases q with
      | bits => rfl
      | cursor => rfl
      | buffer r => cases r <;> simp [prepared,y,x,s,input]
  rw [hout] at hz
  simpa only [setup, show 5*w+2+(5*w+2)+(4*(5*H+2)+1) = 10*w+20*H+13 by omega] using
    (hx.followedBy hy).followedBy hz

/-- The prepared bank meets every entry condition of the physical initialization emitter. -/
theorem ready {w : ℕ} (hw : 2 ≤ w) (H a : ℕ) (bs : List Bool) :
    Ready hw H a bs [] (prepared w H a bs ∘ Port.emit) :=
  ⟨rfl, rfl, ⟨by simp, rfl, rfl, rfl, rfl, rfl⟩, fun _ => Nat.zero_le _⟩

end TeamTapeInputEmit.Setup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeSortingLayout

/-! # Per-processor layout of the physical team sorter

Each processor stages its own bounded probe records as successive read/write pairs, then
pads its block with the canonical empty slot. The global input address is the ordinary
row-major index. Extra power-of-two blocks start empty. These definitions identify the
block emitted by the physical buffer with the one consumed by the named-stack post-pass.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeSorting

open VPVNP BurstRAM RAMTape RAMMemory RAMSerialization RAMSort

attribute [local instance] portDecidableEq

variable {w e d : ℕ}

/-- Pack all probes in one local row into their bounded physical read/write slots. -/
def packRow : (rs : List (TeamRecords.Record (Word w))) →
    (∀ r ∈ rs, ProbeFits r) → List (WordRecord w)
  | [], _ => []
  | r :: rs, hf => wordPair r (hf r (by simp)) ++ packRow rs (fun z hz => hf z (List.mem_cons_of_mem _ hz))

/-- Doubling the number of slots accounts for every old-word check, including writes. -/
theorem length_packRow (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).length = 2*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair, ih]; omega

/-- Widening the serialized slots gives the exact chronology-preserving expansion. -/
theorem packRow_decode (rs : List (TeamRecords.Record (Word w))) (hf) :
    (packRow rs hf).map WordRecord.record = rs.flatMap TeamRecords.pair := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [packRow, wordPair_decode, ih]

/-- Row-major packed record array. Missing positions within a block, and addresses past
the last virtual block, have the unique empty slot. -/
def rowInput (e : ℕ) (rows : Word d → List (WordRecord w)) (i : ℕ) : Option (WordRecord w) :=
  if hv : i / 2^(2+e) < 2^d then (rows ⟨i / 2^(2+e), hv⟩)[i % 2^(2+e)]? else none

private theorem rowInput_at (rows : Word d → List (WordRecord w)) (v : Word d)
    (i : Word (2+e)) : block (2+e) v.val (rowInput e rows) i = (rows v)[i.val]? := by
  simp [block, rowInput, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt i.isLt,
    Nat.mul_comm v.val, Nat.mod_eq_of_lt i.isLt, v.isLt]

/-- After closing the local pair buffer the physical post-pass reads its bytes verbatim. -/
theorem rawBlock_eq_emitted (hw : 2 ≤ w) (rows : Word d → List (WordRecord w)) (v : Word d) :
    rawBlock hw e v (rowInput e rows) = SortReplay.emittedBlock hw e (rows v) := by
  funext i
  rw [rawBlock, rowInput_at]
  rfl

private theorem row_occupied (rows : Word d → List (WordRecord w)) (v : Word d)
    (hfit : (rows v).length ≤ 4*2^e) :
    (List.ofFn (block (2+e) v.val (wire (rowInput e rows)))).filterMap OrderedSlot.record =
      (rows v).map WordRecord.record := by
  have eq : block (2+e) v.val (wire (rowInput e rows)) = fun i =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) (recordPosition e i)).map WordRecord.record) := by
    funext i
    apply congrArg OrderedSlot.mk
    apply congrArg (Option.map WordRecord.record)
    exact rowInput_at rows v i
  rw [eq, List.ofFn_congr (record_width e)]
  have hl : (List.ofFn fun i : Fin (4*2^e) =>
      OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)) =
      (List.ofFn (RecordBuffer.slots (2^e) (rows v))).map
        (fun r => OrderedSlot.mk (r.map WordRecord.record)) := by rw [List.map_ofFn]; rfl
  change (List.ofFn fun i : Fin (4*2^e) =>
    OrderedSlot.mk (((RecordBuffer.slots (2^e) (rows v)) i).map WordRecord.record)).filterMap _ = _
  rw [hl, RecordBuffer.slots_list _ _ hfit, List.filterMap_map]
  simp [List.filterMap_append, List.filterMap_map]

/-- Recover every active slot exactly once and erase all padding in the global input. -/
theorem occupied_rowInput (rows : Word d → List (WordRecord w)) (hfit : ∀ v, (rows v).length ≤ 4*2^e) :
    occupied ((2+e)+d) (rowInput e rows) = (List.ofFn rows).flatten.map WordRecord.record := by
  rw [occupied, ← flatten_ofFn_blocks, List.filterMap_flatten, List.map_flatten]
  simp only [List.map_ofFn, Function.comp_def, row_occupied rows _ (hfit _)]

/-- The layout assigns each real processor its own original row and every virtual padding
processor an empty row. -/
def padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) (v : Word (Nat.clog 2 r)) : List α :=
  if hv : v.val < r then rows ⟨v.val, hv⟩ else []

/-- Power-of-two padding adds no occupied records to the chronological concatenation. -/
theorem flatten_padRows {r : ℕ} {α : Type*} (rows : Fin r → List α) :
    (List.ofFn (padRows rows)).flatten = (List.ofFn rows).flatten := by
  let extra := 2 ^ Nat.clog 2 r - r
  have heq : 2 ^ Nat.clog 2 r = r+extra := by have := Nat.le_pow_clog (b := 2) (by decide) r; dsimp [extra]; omega
  rw [List.ofFn_congr heq, List.ofFn_add, List.flatten_append]
  have lhs : (fun i : Fin r => padRows rows (Fin.cast heq.symm (Fin.castAdd extra i))) = rows := by
    funext i; simp [padRows, i.isLt]
  have rhs : (fun i : Fin extra => padRows rows (Fin.cast heq.symm (Fin.natAdd r i))) =
      fun _ => [] := by funext i; simp [padRows]
  have he : ∀ k : ℕ, (List.replicate k ([] : List α)).flatten = [] := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp [List.replicate_succ, ih]
  simp only [rhs, List.ofFn_const, he, List.append_nil]
  exact congrArg (fun f : Fin r → List α => (List.ofFn f).flatten) lhs

/-- Per-processor raw memory sort, for any positive number of real processors. No
permutation of packed physical slots is required as a premise. Only the chronology
of the locally emitted probes is compared with the original RAM path. -/
theorem existsUnique_rowBits {r : ℕ} (hw : 2 ≤ w) (hc : 2^(Nat.clog 2 r)*2^e < 2^w)
    (rows : Fin r → List (TeamRecords.Record (Word w))) (hf : ∀ v, ∀ z ∈ rows v, ProbeFits z)
    (hfit : ∀ v, 2*(rows v).length ≤ 4*2^e)
    {es : List (TeamRecords.Access (Word w))} {rs : List (TeamRecords.Record (Word w))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : rs.Perm (List.ofFn rows).flatten) (t : ℕ) (hclock : siteBudget (Nat.clog 2 r) e w ≤ t) :
    let bytes := rowInput e (padRows (fun v => packRow (rows v) (hf v)))
    (∃! a : Fields (Nat.clog 2 r) e w, ∀ v,
      program.body.count (fun _ _ => 0) t (siteInput hw a v bytes) = 1) ↔
      rs = TeamRecords.transcript (fun _ => 0) es := by
  let packed := fun v => packRow (rows v) (hf v)
  let virtual := padRows packed
  have cap (v) : (virtual v).length ≤ 4*2^e := by
    by_cases hv : v.val < r
    · simpa [virtual, padRows, hv, packed, length_packRow] using hfit ⟨v.val,hv⟩
    · simp [virtual, padRows, hv]
  have hp' : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) (rowInput e virtual)) := by
    rw [occupied_rowInput virtual cap, flatten_padRows, List.map_flatten]
    have eq : ((List.ofFn rows).flatten.flatMap TeamRecords.pair) =
        ((List.ofFn packed).map (List.map WordRecord.record)).flatten := by
      simp only [List.flatMap_def, List.map_flatten, List.map_ofFn, Function.comp_def, packed,
        packRow_decode, List.flatten_flatten]
    rw [← eq]
    exact hp.flatMap (fun _ _ => .refl _)
  exact existsUnique_bits_iff_transcript hw hc (rowInput e virtual) he ht hp' t hclock

end TeamTapeSorting

end BorderVNP
end Computability
end OAI

end
