module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0072
public import OAI.Computability.BorderVNP.PlaneProof.S0078
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.VPVNP.RAMSharedFields
public import OAI.Computability.BorderVNP.PlaneProof.S0037

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSitePorts

/-! # Physical ports shared by one processor's instruction loop

Every memory callback and every private burst appends to the same physical record
buffer. Private calls receive the burst reader's own input stack. Ordinary loads,
stores and calls use the timestamp supplied by the real clock guard.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM

variable {r k m g d : ℕ}

/-- Persistent registers, the shared record emitter, and disjoint private scratch. -/
inductive Port (r k d : ℕ) where
  | clock (p : TeamLocalClock.Port r k)
  | burst (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high | privateTemp
  | track (p : TeamPrivateTape.Port d)
  deriving DecidableEq, Fintype

/-- The emitter used by ordinary and consecutive memory probes. -/
abbrev probe (p : TeamProbeEmit.Port) : Port r k d := .burst (.probe p)

/-- The adaptive RAM's word-register bank, shared with the clocked dispatcher. -/
abbrev isa (p : ISA.Port r k) : Port r k d := .clock (.isa p)

/-- Wire a load or store to the actual registers, cumulative timestamp and record buffer. -/
def memory : TeamMemoryCallback.Port r k → Port r k d
  | .inl p => isa p
  | .inr (.inl p) => probe p
  | .inr (.inr false) => .clock .stamp
  | .inr (.inr true) => .clock .copyScratch

/-- The ordinary callback's distinct named ports have distinct physical locations. -/
theorem memory_injective : Function.Injective (memory (r := r) (k := k) (d := d)) := by
  rintro (p | p | b) (q | q | c) h <;>
    first | cases b <;> cases c <;> simp_all [memory] | cases b <;> simp_all [memory] |
      cases c <;> simp_all [memory] | simp_all [memory]

/-- The native private input is the bit string physically assembled by the burst.
The tape workspaces and the loader's reversal scratch are inaccessible to ordinary RAM opcodes. -/
def privateTape : TeamPrivateInput.NativePort m g → Port r k (m*g)
  | .inl false => .burst .privateInput
  | .inl true => .privateTemp
  | .inr p => .track p

/-- The loader and native machine use pairwise distinct physical ports. -/
theorem privateTape_injective : Function.Injective (privateTape (r := r) (k := k) (m := m) (g := g)) := by
  rintro (b | p) (c | q) h <;>
    first | cases b <;> cases c <;> simp_all [privateTape] | cases b <;> simp_all [privateTape] |
      cases c <;> simp_all [privateTape] | simp_all [privateTape]

/-- Lift the actual prepared-register and countdown execution into the shared site bank.
It leaves the probe buffer and all private data exactly as it found them. -/
theorem clock_step {w p m : ℕ} (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k d))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) n
      (.enter s.pc) base (.exit x.1) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n, hn, h⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  refine ⟨n, hn, ?_⟩
  have lift := h.lift Port.clock (fun _ _ he => Port.clock.inj he) id base
    (target := fun q => (TeamLocalClock.Loop.rows P q).rename Port.clock id) (fun _ _ => rfl)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  simpa only [id_eq, he] using lift

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteSize

/-! # Decoding the public comparator suffix size on the saved literal

The row cutter obtains its sole extra numerical parameter from a tagged binary field
immediately following the public buffer parameters. Its unary working tally is constructed
by the same finite binary-to-tally table used by the physical input splitter. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape TeamTapeSorting

/-- Install the existing public-length reader in the parser's scratch bank, directing its
decoded unary output to the comparator size register. -/
def sizePort : TeamTapeInput.Port → Port
  | .cut .incidentCount => .suffixSize
  | p => .entry (.inl p)

private theorem sizePort_inj : Function.Injective sizePort := by
  intro i j h
  rcases i with i | i | _ | _ | _ <;> rcases j with j | j | _ | _ | _ <;>
    first | cases i <;> cases j <;> simp_all [sizePort] | cases i <;> simp_all [sizePort] |
      cases j <;> simp_all [sizePort] | simp_all [sizePort]

/-- Read the next tagged parameter from the still-retained literal prefix. -/
def readSize : FiniteRoutine Port := (TeamTapeInput.readLength .routing).onPorts sizePort

/-- Public binary parameter as it is written on the processor's literal tape. -/
def sizeBits (n d e w : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (TeamTapeInput.digits n (comparisonSize d e w))

/-- After reading the tagged length, the literal remainder is preserved, the unary count
matches the actual Batcher suffix, and all other parser registers remain in place. -/
theorem readSize_runs (n d e w : ℕ) (hsize : comparisonSize d e w ≤ n)
    (s : Stacks Port) (rest : List Bool)
    (hin : s (.entry (.inl (.peek .input))) = sizeBits n d e w ++ rest)
    (hb : s (.entry (.inl .bits)) = []) (hh : s (.entry (.inl .high)) = [])
    (hs : s (.entry (.inl .scratch)) = []) (hc : s .suffixSize = []) :
    ∃ t ≤ 7*comparisonSize d e w + 9*Nat.clog 2 (n+1)+3,
      readSize.Runs t s (Function.update (Function.update s (.entry (.inl (.peek .input))) rest)
        .suffixSize (List.replicate (comparisonSize d e w) true)) := by
  let L := comparisonSize d e w
  let bs := TeamTapeInput.digits n L
  let out := Function.update (Function.update s (.entry (.inl (.peek .input))) rest) .suffixSize (List.replicate L true)
  obtain ⟨t,ht,run⟩ := TeamTapeInput.readLength_runs .routing (s ∘ sizePort) bs rest hin hb hh hs hc
  have eq : TapeWord.value bs = L := TeamTapeInput.digits_value hsize
  rw [eq] at ht run
  have hl : bs.length = Nat.clog 2 (n+1) := length_wordBits _
  rw [hl] at ht
  refine ⟨t,ht,?_⟩
  apply (TeamTapeInput.readLength .routing).runs_onPorts_framed sizePort_inj run
  · intro i; rfl
  · intro i; rcases i with i | i | _ | _ | _ <;> first | cases i <;> rfl | rfl
  · intro i hi
    have h₁ : i ≠ .entry (.inl (.peek .input)) := fun e => hi (.peek .input) e.symm
    have h₂ : i ≠ .suffixSize := fun e => hi (.cut .incidentCount) e.symm
    simp [h₁,h₂]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChoices

/-! # Choice prefixes for complete physical processor paths

The source RAM and the validator take binary choices at different clock ticks. An
infinite supply of bits lets both machines consume exactly their own finite prefix.
A bounded private machine determines that prefix on every supply, including the
branches whose contribution is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteChoices

open TeamPrivateTape TeamPrivateFragment TeamPrivateValue

/-- An unlimited branch supply. Only a finite prefix contributes to a path. -/
abbrev Supply := ℕ → Bool

/-- First `n` choices, in consumption order. -/
def takeBits (s : Supply) (n : ℕ) := List.ofFn fun i : Fin n => s i.val

/-- Supply left to the continuation after a finite segment. -/
def drop (s : Supply) (n : ℕ) : Supply := fun i => s (n+i)

@[simp] theorem prefix_zero (s : Supply) : takeBits s 0 = [] := rfl

@[simp] theorem prefix_length (s : Supply) (n : ℕ) : (takeBits s n).length = n := List.length_ofFn

/-- Consume the first bit before running a continuation on the remaining stream. -/
theorem prefix_succ (s : Supply) (n : ℕ) : takeBits s (n+1) = s 0 :: takeBits (drop s 1) n := by
  rw [takeBits, List.ofFn_succ]
  congr 1
  simp only [takeBits, drop, Fin.val_succ, Nat.add_comm]

@[simp] theorem drop_zero (s : Supply) : drop s 0 = s := by funext i; simp [drop]

/-- Successive shifts of the choice stream add their offsets. -/
theorem drop_drop (s : Supply) (a b : ℕ) : drop (drop s a) b = drop s (a+b) := by
  funext i; simp only [drop, Nat.add_assoc]

/-- Consecutive portions of one stream concatenate in the order used by the processor. -/
theorem prefix_add (s : Supply) (a b : ℕ) : takeBits s (a+b) = takeBits s a ++ takeBits (drop s a) b := by
  induction a generalizing s with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_add, prefix_succ, prefix_succ, ih]
    simp only [List.cons_append, drop_drop, Nat.one_add]

variable {Q : Type} {d : ℕ}

/-- All bounded private tape paths, including rejecting halts, arise with their exact
finite choice prefix from an arbitrary supplied stream. -/
theorem private_prefix {P : Table Q d} {f q t} (halt : Stops P f q t) (s : Supply) :
    ∃ a n, a ≤ n ∧ n < f ∧ ∃ out u, Run P n q t (takeBits s a) out u := by
  induction f generalizing q t s with
  | zero => exact False.elim halt
  | succ f ih =>
    cases h : P q (heads t) with
    | halt accept neg =>
      exact ⟨0, 0, le_rfl, Nat.zero_lt_succ _, _, _, .stop h⟩
    | one c =>
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih (q := c.next) (t := c.apply t) (by simpa [Stops, h] using halt) s
      exact ⟨a, n+1, by omega, by omega, out, u, .one h run⟩
    | two l r =>
      let b := s 0
      let c := if b then r else l
      have both : Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t) := by simpa [Stops, h] using halt
      have hs : Stops P f c.next (c.apply t) := by cases hb : b <;> simp only [c, hb, Bool.false_eq_true, ↓reduceIte]; exacts [both.1, both.2]
      obtain ⟨a, n, ha, hn, out, u, run⟩ := ih hs (drop s 1)
      exact ⟨a+1, n+1, by omega, by omega, out, u, prefix_succ s a ▸ Run.two b h run⟩

/-- Extend any finite replay witness to a supply without changing its consumed bits. -/
def extend (bs : List Bool) : Supply := fun i => bs[i]?.getD false

/-- Reading the full original prefix from its extension returns exactly that witness. -/
theorem prefix_extend (bs : List Bool) : takeBits (extend bs) bs.length = bs := by
  apply List.ext_getElem
  · simp
  · intro i hi hi'
    simp [takeBits, extend]

end TeamSiteChoices

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstCallback

/-! # Installing the guarded variable-length burst callback

A single finite control starts with the four live RAM operands, prepares the sorter and
guess scratch, checks the address-space and cap inequalities, and enters the physical
consecutive-probe loop. A failed check reaches a literal rejecting halt before any
choice is made. All links preserve the caller's unaddressed stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallback

open VPVNP BurstRAM RAMTape RAMSerialization
open TeamBurstCallbackSetup (Port Ready)

/-- Labels of the physical setup, range check and probe loop. The selected source registers
are fixed by the RAM instruction's two literal register indices. -/
inductive State {r : ℕ} (addr len : Fin r)
  | setup (z : (TeamBurstCallbackSetup.program addr len).State)
  | entry (z : TeamBurstEntry.program.State)
  | loop (z : TeamBurstProbe.LoopState)
  deriving Fintype

/-- Initial setup control of a fixed burst instruction. -/
def start {r : ℕ} (addr len : Fin r) : State addr len :=
  .setup (TeamBurstCallbackSetup.program addr len).body.entry

/-- Install all callback rows. A normal setup return enters the guard, a normal guard
return enters the loop, and the loop finishes at the supplied private-machine entry. -/
def rows {r : ℕ} {K R : Type} (addr len : Fin r) (ports : Port r → K)
    (label : State addr len → R) (resume : R) : State addr len → StackOp K R
  | .setup z => ((TeamBurstCallbackSetup.program addr len).body.code z).rename ports
      (Option.elim · (label (.entry TeamBurstEntry.program.body.entry)) (label ∘ State.setup))
  | .entry z => (TeamBurstEntry.program.body.code z).rename (ports ∘ TeamBurstCallbackSetup.entryPorts)
      (Option.elim · (label (.loop .test)) (label ∘ State.entry))
  | .loop z => TeamBurstProbe.rows (ports ∘ Port.step) (label ∘ State.loop) resume z

/-- Caller bank at the first loop test, with the fresh private input and the unary countdown. -/
def initialized {r : ℕ} (addr len : Fin r) (s : Stacks (Port r)) (q : ℕ) : Stacks (Port r) :=
  Function.update (TeamBurstCallbackSetup.prepared addr len s) (.step .marks) (List.replicate q true)

/-- Uniform cost bound for a successful deterministic prefix. -/
def entryCost (w q : ℕ) : ℕ := 60*(w+1) + (7*q+29*w+13)

/-- The last instruction counted in this bound reaches the rejecting halt label. -/
def rejectCost (w : ℕ) : ℕ := 60*(w+1) + (18*w+9)

/-- Reinsert a complete probe bank, retaining the caller's registers and guard scratch. -/
def withStep {r : ℕ} (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) : Stacks (Port r)
  | .step j => u j
  | j => s j

/-- Framing a probe run in its callback and then in an enclosing machine agrees with
framing it directly in the enclosing machine. -/
theorem mount_step {r : ℕ} {K : Type} (ports : Port r → K) (hp : Function.Injective ports)
    (base : Stacks K) (s : Stacks (Port r)) (u : Stacks TeamBurstProbeStep.Port) :
    installStacks (ports ∘ Port.step) (installStacks ports base s) u =
      installStacks ports base (withStep s u) := by
  apply installStacks_frame (hp.comp (fun _ _ h => Port.step.inj h))
  · intro j
    exact installStacks_at hp base (withStep s u) (.step j)
  · intro k hk
    by_cases h : ∃ j, ports j = k
    · obtain ⟨j,rfl⟩ := h
      rw [installStacks_at hp, installStacks_at hp]
      cases j with
      | step j => exact (hk j rfl).elim
      | _ => rfl
    · rw [installStacks_outside _ _ (not_exists.mp h), installStacks_outside _ _ (not_exists.mp h)]

variable {r w H : ℕ} {hw : 2 ≤ w+1} {addr len : Fin r} {a q tick cap : Word w}
variable {rs : List (WordRecord (w+1))} {s : Stacks (Port r)}

/-- The setup and guard leave exactly the ready bank required by the installed loop. -/
theorem ready_loop (ready : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] q.val ((initialized addr len s q.val) ∘ Port.step) := by
  have first := TeamBurstCallbackSetup.loop_ready ready
  refine ⟨⟨first.step.address, first.step.time, first.step.before, first.step.after, first.step.bytes,
    first.step.scratch, ?_, ?_, ?_⟩, ?_, first.width, first.saved, first.input⟩
  · exact first.step.lifted
  · exact first.step.buffer
  · exact first.step.fields
  · simp [initialized, Function.comp_apply]

variable {K R : Type} [DecidableEq K]

omit [DecidableEq K] in
/-- A guard bank is the restriction of the full callback bank to the guard's physical ports. -/
private theorem mount_eq (ports : Port r → K) (hp : Function.Injective ports) (base : Stacks K)
    (u : Stacks (Port r)) :
    installStacks (ports ∘ TeamBurstCallbackSetup.entryPorts) (installStacks ports base u)
      (u ∘ TeamBurstCallbackSetup.entryPorts) = installStacks ports base u :=
  installStacks_eq (hp.comp TeamBurstCallbackSetup.entryPorts_injective) _ _ fun _ =>
    installStacks_at hp ..

/-- The valid callback deterministically reaches the first probe test on the real bank.
The two source registers may alias. -/
theorem start_valid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (legal : q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w) :
    ∃ n ≤ entryCost w q.val, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.loop .test)) (installStacks ports base (initialized addr len s q.val)) := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  obtain ⟨j,hj,rj⟩ := TeamBurstEntry.runs (TeamBurstCallbackSetup.entry_ready ready) legal
  have inj := hp.comp (TeamBurstCallbackSetup.entryPorts_injective (r := r))
  have r₂ := TeamLink.routine rj target (ports ∘ m) inj (label ∘ State.entry) (label (.loop .test))
    (installStacks ports base u) fun z => hr (.entry z)
  have same := mount_eq ports hp base u
  change installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m) = installStacks ports base u at same
  change StackRuns target j _ (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) _
    (installStacks (ports ∘ m) (installStacks ports base u) (TeamBurstEntry.prepared (u ∘ m) q.val)) at r₂
  rw [TeamBurstEntry.prepared, ← installStacks_update inj, same] at r₂
  change StackRuns target j _ (installStacks ports base u) _
    (Function.update (installStacks ports base u) (ports (.step .marks)) (List.replicate q.val true)) at r₂
  rw [installStacks_update hp] at r₂
  exact ⟨_, Nat.add_le_add hk hj, r₁.trans r₂⟩

/-- A failed guard reaches an actual rejecting row in the enclosing machine without
consuming a choice or entering the word-guess loop. -/
theorem start_invalid_label (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      (label (.entry TeamBurstEntry.rejection)) bank ∧ target (label (.entry TeamBurstEntry.rejection)) = .halt false := by
  let u := TeamBurstCallbackSetup.prepared addr len s
  let m := TeamBurstCallbackSetup.entryPorts (r := r)
  let toState (z : Option TeamBurstEntry.program.State) : R :=
    z.elim (label (.loop .test)) (label ∘ State.entry)
  obtain ⟨k,hk,rk⟩ := TeamBurstCallbackSetup.runs addr len ready
  have r₁ := TeamLink.routine rk target ports hp (label ∘ State.setup)
    (label (.entry TeamBurstEntry.program.body.entry)) base fun z => hr (.setup z)
  have rj := TeamBurstEntry.invalid_runs (TeamBurstCallbackSetup.entry_ready ready) bad
  have r₂ := rj.lift (target := target) (ports ∘ m) (hp.comp TeamBurstCallbackSetup.entryPorts_injective)
    toState (installStacks ports base u) (by
      rintro (_ | z) h
      · contradiction
      · exact hr (.entry z))
  change StackRuns target (18*w+9) (label (.entry TeamBurstEntry.program.body.entry))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m))
    (label (.entry TeamBurstEntry.rejection))
    (installStacks (ports ∘ m) (installStacks ports base u) (u ∘ m)) at r₂
  have same := mount_eq ports hp base u
  rw [same] at r₂
  refine ⟨_, Nat.add_le_add_right hk _, _, r₁.trans r₂, ?_⟩
  simpa only [rows, TeamBurstEntry.rejection_code, StackOp.rename] using hr (.entry TeamBurstEntry.rejection)

/-- On invalid operands the callback deterministically reaches a rejecting halt. -/
theorem start_invalid (target : StackCode K R) (ports : Port r → K) (hp : Function.Injective ports)
    (label : State addr len → R) (resume : R)
    (hr : ∀ z, target (label z) = rows addr len ports label resume z) (base : Stacks K)
    (ready : Ready hw H addr len a q tick cap rs s) (bad : ¬ (q.val ≤ cap.val ∧ a.val+q.val ≤ 2^w)) :
    ∃ n ≤ rejectCost w, ∃ state bank, StackRuns target n (label (start addr len)) (installStacks ports base s)
      state bank ∧ target state = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := start_invalid_label target ports hp label resume hr base ready bad
  exact ⟨t,ht,_,b,run,halt⟩

end TeamBurstCallback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockModel

/-!
# Finite program-counter labels and full-word successor frames

A decoded register message has a word-sized PC. The physical dispatcher names
only the valid labels of its fixed table. Encoding a valid finite PC commutes
with every adaptive RAM instruction, including the sign and private choice
tape of a subroutine. An out-of-range PC rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Model

open VPVNP BurstRAM RAMTape.PublicExprMachine Filter

variable {w p r k m : ℕ} {S R : Type*}

/-- Relabel only the continuing register state. Read addresses, intervals, private
choice identities, terminal signs and branch slots are preserved literally. -/
def mapControl (f : S → R) : TeamRAM.Instr w S → TeamRAM.Instr w R
  | .accept => .accept
  | .reject => .reject
  | .localStep next sign => .localStep (f next) sign
  | .choose next => .choose (f ∘ next)
  | .load a next => .load a (f ∘ next)
  | .store a v next => .store a v (f next)
  | .call a n run next => .call a n run (f next)

/-- The local memory actions are invariant under control relabeling. -/
theorem action_mapControl (f : S → R) (i : TeamRAM.Instr w S) :
    (mapControl f i).action = i.action := by cases i <;> rfl

/-- Successful private or ordinary continuations retain the same output sign. -/
theorem advance_mapControl (f : S → R) (i : TeamRAM.Instr w S) (bs : List Bool) (vs : List (Word w)) :
    (mapControl f i).advance bs vs = (i.advance bs vs).map (fun z => (f z.1,z.2)) := by
  cases i with
  | accept | reject => rfl
  | localStep next sign => cases bs <;> cases vs <;> rfl
  | choose next =>
    cases bs with
    | nil => rfl
    | cons b tail => cases tail <;> cases vs <;> rfl
  | load a next | store a _ next =>
    cases bs <;> cases vs with
    | nil => rfl
    | cons v tail => cases tail <;> rfl
  | call a n run next =>
    simp only [mapControl, TeamRAM.Instr.advance]
    split <;> simp [Option.map_map, Function.comp_def]

/-- Commuting with fetch suffices for equality of complete native signed event histories
on every initial memory and every proposed choice tape. -/
theorem execute_commutes (f : S → R) (P : S → TeamRAM.Instr w S) (T : R → TeamRAM.Instr w R)
    (h : ∀ s, T (f s) = mapControl f (P s)) (s : S) (mem : Memory w) (bs : List (List Bool)) :
    TeamRAM.execute T (f s) mem bs = TeamRAM.execute P s mem bs := by
  induction bs generalizing s mem with
  | nil => cases e : P s <;> simp [TeamRAM.execute, h, e, mapControl]
  | cons bits tail ih =>
    rw [TeamRAM.execute, TeamRAM.execute, h, action_mapControl]
    cases he : (P s).action with
    | none => rfl
    | some act =>
      simp only [advance_mapControl]
      cases ha : (P s).advance bits (TeamRAM.previous mem act) with
      | none => rfl
      | some result =>
        obtain ⟨next, sign⟩ := result
        simp only [Option.map_some, ih]

/-- Encode the fixed PC label and retain all architectural register words. -/
def encode (s : TeamOpcode.State w p r) : TeamTapeHandoff.Control w r := ⟨packed w s.pc.val, s.reg⟩

/-- The actual full-word fetch, using the physical finite-PC decoder before accessing the table. -/
def wordFetch (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) : TeamRAM.Instr w (TeamTapeHandoff.Control w r) :=
  match TeamLocalClockPC.lookup p s.pc.val with
  | .live pc => mapControl encode (P.fetch pub macros ⟨pc, s.regs⟩)
  | .accepted | .reject => .reject

/-- Every fixed table label has the same fetched instruction in the word-sized model. -/
theorem fetch_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (s : TeamOpcode.State w p r) :
    wordFetch P pub macros (encode s) = mapControl encode (P.fetch pub macros s) := by
  rw [wordFetch, encode, TeamLocalClockPC.lookup_packed _ fits]

/-- An invalid full-word PC is rejected before indexing the finite program. -/
theorem fetch_badPC (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (s : TeamTapeHandoff.Control w r) (bad : p ≤ s.pc.val) :
    wordFetch P pub macros s = .reject := by
  rw [wordFetch, (TeamLocalClockPC.lookup_reject_iff ..).mpr bad]

/-- Full-word and finite-PC runs are identical on the exact choice blocks, at all memories. -/
theorem execute_encode (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m)
    (fits : p ≤ 2^w) (start : TeamOpcode.State w p r) (mem : Memory w) (bits : List (List Bool)) :
    TeamRAM.execute (wordFetch P pub macros) (encode start) mem bits =
      TeamRAM.execute (P.fetch pub macros) start mem bits :=
  execute_commutes encode _ _ (fetch_encode P pub macros fits) start mem bits

/-- The quantitative typed handoff and sorted-record theorem for the actual finite
instruction-table program. One word-sized PC frame at each boundary represents precisely
the native finite-PC run, including the private word interval and all signed callbacks. -/
theorem eventually_execute_iff_joint {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ teams : ℕ, ∀ hr : 0 < teams, ∀ {w p r k m : ℕ}
      (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (macros : TeamOpcode.Macros w m),
      p ≤ 2^w → ∀ (start : TeamOpcode.State w p r) (limit : Word w),
      limit.val = TeamScales.ticks ξ teams n → ∀ I : ℕ, I ≤ teams*(3*TeamScales.block ξ n) →
      ∀ (header : ℕ → Word w) (es : List (TeamRAM.Event w)) (bits : List (List Bool)),
      (∀ e ∈ es, e.action.extra ≤ TeamScales.width n (1/2)) → TeamTapeHandoff.cost es ≤ limit.val →
      let h := Nat.clog 2 (4*TeamScales.block ξ n)
      ∀ place : Equiv.Perm (Fin (2^(h+Nat.clog 2 teams))),
        TeamRAM.execute (P.fetch pub macros) start (RAMMemory.initialMemory I header) bits = some es ↔
        ∃! t : TeamTapeHandoff.Joint w r teams h,
          t.Valid hr (TeamScales.block ξ n) (wordFetch P pub macros) (encode start) limit I header es bits place := by
  filter_upwards [TeamTapeHandoff.eventually_execute_iff_joint hξ hξ'] with n h
  intro teams hr w p r k m P pub macros fits start limit he I hi header es bits hb ht width place
  rw [← execute_encode P pub macros fits]
  exact h teams hr _ _ limit he I hi header es bits hb ht place

end TeamLocalClock.Model

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockStartup

/-!
# Entering the clocked processor from its physical successor link

The receiver decodes into the ISA and clock registers, reconstructs its finite
instruction label and initializes its remaining global budget. A prior accepted
halt checks its elapsed time before propagating. Processor zero enters at its
public instruction label
with the canonical time-zero architecture.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine
open TeamLocalClockPC (Outcome)

variable {p r k w : ℕ}

/-- Fixed entry labels for processor zero, the incident decoder, PC lookup and clock guard. -/
inductive State (p r : ℕ) where
  | first (pc : Fin p) | decode (q : (Codec.decode r).State)
  | lookup (q : TeamLocalClockPC.State p) | clock (pc : Fin p) (q : StartupState)
  | haltClock (q : SuccessorCap.State) | done (result : Outcome p)
  deriving Fintype

private def afterDecode : Option (Codec.decode r).State → State p r
  | some q => .decode q
  | none => .lookup .status

private def afterLookup : TeamLocalClockPC.State p → State p r
  | .done (.live pc) => .clock pc (.scan (.left true))
  | .done .accepted => .haltClock (.left true)
  | .done .reject => .done .reject
  | q => .lookup q

private def afterClock (pc : Fin p) : StartupState → State p r
  | .done ok => .done (if ok then .live pc else .reject)
  | q => .clock pc q

private abbrev pcPorts : TeamLocalClockPC.Port → Port r k :=
  codecPorts ∘ TeamLocalClockPC.framePorts

private abbrev meterPorts : ISA.Port 6 0 → Port r k := Port.clock ∘ TeamLocalClock.Port.meter

private def haltPorts : TapeWord.ScanPort → Port r k
  | .left => meterPorts (.reg 2)
  | .right => meterPorts (.reg 1)
  | .tmp => meterPorts (.work 0)
  | .out => meterPorts (.work 1)

private theorem haltPorts_injective : Function.Injective (@haltPorts r k) := by
  intro x y h
  cases x <;> cases y <;> simp_all [haltPorts, meterPorts]

private def afterHaltClock : SuccessorCap.State → State p r
  | .done ok => .done (if ok then .accepted else .reject)
  | q => .haltClock q

/-- The fixed control for starting a processor. Runtime width, clock budgets and the incoming
PC do not enter its instruction table. The outgoing terminal is available to a caller. -/
def code (p r k : ℕ) : StackCode (Port r k) (State p r)
  | .first pc => .goto (.done (.live pc))
  | .decode q => ((Codec.decode r).body.code q).rename codecPorts afterDecode
  | .lookup q => (TeamLocalClockPC.code p q).rename pcPorts afterLookup
  | .clock pc q => (startupCode q).rename meterPorts (afterClock pc)
  | .haltClock q => (SuccessorCap.code q).rename haltPorts afterHaltClock
  | .done .reject => .halt false
  | .done _ => .halt true

/-- Start of the noninitial processor's incident-message decoder. -/
def entry (p r : ℕ) : State p r := .decode (Codec.decode r).body.entry

private theorem decode_run (pub : Fin k → Word w) (f : Frame w r) (H limit max : Word w)
    (suffix : List Bool) :
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.lookup .status)
      (decoded pub f H limit max suffix) := by
  let start := input (r := r) pub H limit max (f.bits ++ suffix)
  have h := (Codec.decode_runs f suffix).lift (target := code p r k) codecPorts
    codecPorts_injective afterDecode start (fun q hh => by cases q <;> first | rfl | contradiction)
  have eq := installStacks_eq codecPorts_injective start (Codec.incoming r w (f.bits ++ suffix))
    (fun u => installStacks_at codecPorts_injective _ _ u)
  rw [eq, decoded_install] at h
  exact h

private theorem pcRows (q : TeamLocalClockPC.State p)
    (hq : (TeamLocalClockPC.code p q).returns = false) :
    code p r k (afterLookup q) = (TeamLocalClockPC.code p q).rename pcPorts afterLookup := by
  cases q with
  | done o => cases o <;> contradiction
  | _ => rfl

private theorem lookup_run (pub : Fin k → Word w) (pcWord elapsed : Word w)
    (regs : Fin r → Word w) (H limit max : Word w) (suffix : List Bool) :
    let f := Frame.live pcWord regs elapsed
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) (4 * w + 4) (.lookup .status) s
      (afterLookup (.done (TeamLocalClockPC.lookup p pcWord.val))) s := by
  intro f s
  let ports : TeamLocalClockPC.Port → Port r k := pcPorts
  have inj : Function.Injective ports :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have ht (i) : s (ports i) = Codec.bank f suffix (TeamLocalClockPC.framePorts i) :=
    decoded_codec pub f H limit max suffix _
  have hs := TeamLocalClockPC.live_run p (s ∘ ports) [] (ht .tag) (ht .tmp)
  have lifted := hs.lift ports inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ ports) (fun _ => rfl)] at lifted
  have hp : (s ∘ ports) .pc = wordBits pcWord := (ht .pc).trans rfl
  rw [hp, length_wordBits, TapeWord.value_wordBits] at lifted
  exact lifted

private theorem clock_run (pub : Fin k → Word w) (f : Frame w r) (pc : Fin p)
    (H limit max : Word w) (suffix : List Bool) :
    ∃ t ≤ 8 * w + 2 + 150 * (w + 1) ^ 2,
      StackRuns (code p r k) t (.clock pc (.scan (.left true))) (decoded pub f H limit max suffix)
        (.done (if f.elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if f.elapsed ≤ limit then packed w (limit.val - f.elapsed.val)
          else limit) max suffix) := by
  obtain ⟨t, ht, hr⟩ := startup_run H limit f.elapsed 0 (0 : Word w) []
  let s := decoded pub f H limit max suffix
  have inj : Function.Injective (@meterPorts r k) :=
    fun _ _ he => TeamLocalClock.Port.meter.inj (Port.clock.inj he)
  have lifted := hr.lift (target := code p r k) meterPorts inj (afterClock pc) s
    (fun q h => by cases q <;> first | rfl | contradiction)
  have he := installStacks_eq inj s
    (ISA.bank Fin.elim0 0 (startupRegisters H limit f.elapsed 0) []) (fun _ => rfl)
  rw [he] at lifted
  refine ⟨t, ht, ?_⟩
  by_cases h : f.elapsed ≤ limit <;>
    simpa only [s, h, decide_true, decide_false, afterClock, startupRegisters, Bool.false_eq_true,
      ite_false, ite_true, meter_install] using lifted

/-- The actual checked predecessor's words initialize both register banks. A valid program label
is recovered exactly, and clock overruns reject before the first opcode. -/
theorem live_run (pub : Fin k → Word w) (pc : Fin p) (fits : p ≤ 2 ^ w)
    (regs : Fin r → Word w) (H limit elapsed max : Word w) (suffix : List Bool) :
    let f := Frame.live (packed w pc.val) regs elapsed
    ∃ t ≤ (r + 2) * (6 * w + 2) + 3 + (4 * w + 4) + (8 * w + 2 + 150 * (w + 1) ^ 2),
      StackRuns (code p r k) t (entry p r) (input pub H limit max (f.bits ++ suffix))
        (.done (if elapsed ≤ limit then .live pc else .reject))
        (decoded pub f H (if elapsed ≤ limit then packed w (limit.val - elapsed.val)
          else limit) max suffix) := by
  intro f
  have first := decode_run (p := p) pub f H limit max suffix
  have second := lookup_run (p := p) pub (packed w pc.val) elapsed regs H limit max suffix
  dsimp only at second
  rw [TeamLocalClockPC.lookup_packed pc fits] at second
  obtain ⟨t, ht, last⟩ := clock_run pub f pc H limit max suffix
  exact ⟨_, by omega, (first.trans second).trans last⟩

/-- A live wire PC outside the finite instruction table rejects without changing the incoming
fields, even if the word encoding itself is otherwise well formed. -/
theorem invalidPC_run (pub : Fin k → Word w) (pcWord elapsed : Word w) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) (invalid : p ≤ pcWord.val) :
    let f := Frame.live pcWord regs elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + (4 * w + 4)) (entry p r)
      (input pub H limit max (f.bits ++ suffix)) (.done .reject)
      (decoded pub f H limit max suffix) := by
  intro f
  have second := lookup_run (p := p) pub pcWord elapsed regs H limit max suffix
  dsimp only at second
  rw [(TeamLocalClockPC.lookup_reject_iff ..).mpr invalid] at second
  exact (decode_run pub f H limit max suffix).trans second

/-- A canonical accepted frame propagates exactly when its elapsed tick fits the
public cap. This comparison restores all operands and leaves the suffix intact. -/
theorem halted_run (p : ℕ) (pub : Fin k → Word w) (H limit elapsed max : Word w)
    (suffix : List Bool) :
    let f : Frame w r := .accepted elapsed
    StackRuns (code p r k) ((r + 2) * (6 * w + 2) + 3 + 2 + (8 * w + 2)) (entry p r)
      (input pub H limit max (f.bits ++ suffix))
      (.done (if elapsed ≤ limit then .accepted else .reject))
      (decoded pub f H limit max suffix) := by
  intro f
  let s := decoded pub f H limit max suffix
  have h := TeamLocalClockPC.halted_run p (s ∘ pcPorts) []
    (decoded_codec pub f H limit max suffix .tag)
  have inj : Function.Injective (@pcPorts r k) :=
    codecPorts_injective.comp TeamLocalClockPC.framePorts_injective
  have last := h.lift pcPorts inj afterLookup s pcRows
  rw [installStacks_eq inj s (s ∘ pcPorts) (fun _ => rfl)] at last
  have guard := SuccessorCap.run_lift haltPorts haltPorts_injective
    (target := code p r k) afterHaltClock
    (by intro q hq; cases q <;> first | rfl | contradiction) s
    (show (wordBits elapsed).length = (wordBits limit).length by simp) rfl rfl
  change StackRuns _ (8 * (wordBits elapsed).length + 2) _ _
    (afterHaltClock (.done (decide (TapeWord.value (wordBits elapsed) ≤
      TapeWord.value (wordBits limit))))) _ at guard
  simp only [length_wordBits, TapeWord.value_wordBits, afterHaltClock, decide_eq_true_eq] at guard
  exact ((decode_run pub f H limit max suffix).trans last).trans guard

/-- Processor zero starts at the public label with the canonical initial register frame, zero
elapsed ticks and full global budget. It has no predecessor wire to read. -/
theorem first_run (pub : Fin k → Word w) (pc : Fin p) (regs : Fin r → Word w)
    (H limit max : Word w) (suffix : List Bool) :
    let f := initial (packed w pc.val) regs
    let s := decoded pub f H limit max suffix
    StackRuns (code p r k) 1 (.first pc) s (.done (.live pc)) s :=
  .cons (.goto rfl) (.nil ..)

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionWiresSort

/-! # Exact wire positions of the virtual sorting exchanges

There is one variable per internal boundary-record bit and one per source/layer/block bit.
The opposite endpoint names the same XOR-partner send. Missing boundary ports are physical
zero fields and introduce no summation variable. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Wires

open VPVNP BurstRAM RAMLayout RAMTape RAMSerialization RAMBoundary
open TeamTapeSorting (Fields embedFields incoming outgoing)
open TeamTapeInputRoute (comparisonSize comparisonBits rowBits)
open RAMTape.Boundary (recordBytes)

/-- One actual sender for each physical sorting or interblock boundary bit. -/
abbrev SortEdge (d e W : ℕ) :=
  (Fin (2^d-1) × Fin (5*W)) ⊕ (Layer d × (Word d × Fin (blockBits (2^e) W)))

variable {d e W : ℕ}

/-- Unrestricted assignments to precisely the real sorting wires are in bijection with
the two typed families of raw fields, including invalid record tags. -/
def sortEquiv : (SortEdge d e W → Bool) ≃ Fields d e W where
  toFun f := (fun u => (arrayBits 5 W).symm (fun i => f (.inl (u,i))),
    fun l v j => f (.inr (l,v,j)))
  invFun a
    | .inl (u,j) => arrayBits 5 W (a.1 u) j
    | .inr (l,v,j) => a.2 l v j
  left_inv f := by
    funext i; rcases i with ⟨u,j⟩ | ⟨l,v,j⟩
    · change arrayBits 5 W ((arrayBits 5 W).symm _) j = _
      rw [Equiv.apply_symm_apply]
    · rfl
  right_inv a := by
    apply Prod.ext
    · funext u; exact (arrayBits 5 W).symm_apply_apply _
    · rfl

/-- Incoming predecessor and outgoing successor boundary slots, including their zero clamps. -/
def boundarySlot (before : Bool) (v : Word d) (j : Fin (5*W)) : Option (SortEdge d e W) :=
  if before then
    if h : 0 < v.val then some (.inl (⟨v.val-1,by have := v.isLt; omega⟩,j)) else none
  else if h : v.val+1 < 2^d then some (.inl (⟨v.val,by omega⟩,j)) else none

private theorem recordBytes_raw (s : Fin 5 → Word W) :
    recordBytes s = List.ofFn (arrayBits 5 W s) := by
  have h := (SuccessorFields.raw_eq_flatten_words (arrayBits 5 W s)).symm
  simpa only [Boundary.recordBytes,Boundary.recordWords,Equiv.symm_apply_apply] using h

private theorem zeros_at (i : Fin (5*W)) : arrayBits 5 W (fun _ => 0) i = false := by
  obtain ⟨⟨j,k⟩,rfl⟩ := finProdFinEquiv.surjective i
  rw [arrayBits_at,wordBits_zero]

private theorem boundary_read (f : SortEdge d e W → Bool) (before : Bool) (v : Word d) :
    List.ofFn (fun j => (boundarySlot before v j).elim false f) =
      recordBytes (if before then incoming (sortEquiv f) v else outgoing (sortEquiv f) v) := by
  rw [recordBytes_raw]
  apply congrArg List.ofFn
  funext i
  cases before
  · by_cases h : v.val+1 < 2^d
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,sortEquiv]
    · simp [boundarySlot,TeamTapeSorting.outgoing,h,zeros_at]
  · by_cases h : 0 < v.val
    · simp [boundarySlot,incoming,h,sortEquiv]
    · simp [boundarySlot,incoming,h,zeros_at]

private def incidentIndex (i : Fin (comparisonSize d e W)) : Fin (width d (2^e) W) :=
  ⟨16*W+i.val, by rw [width_eq]; exact Nat.add_lt_add_left i.isLt _⟩

/-- Each retained comparator bit refers to the sending site in its physical XOR exchange. -/
def comparisonSlot (v : Word d) (i : Fin (comparisonSize d e W)) : Option (SortEdge d e W) :=
  match (offset d (2^e) W).symm (incidentIndex i) with
  | .inl _ => none
  | .inr (l,dir,j) => some (.inr (l,if dir = 0 then v else l.partner v,j))

private theorem comparison_at (f : SortEdge d e W → Bool) (v : Word d) (i : Fin (comparisonSize d e W)) :
    (comparisonSlot v i).elim false f = incidentBits (embedFields (sortEquiv f)) v (incidentIndex i) := by
  generalize hk : (offset d (2^e) W).symm (incidentIndex i) = k
  have he : offset d (2^e) W k = incidentIndex i := by rw [← hk,Equiv.apply_symm_apply]
  unfold comparisonSlot
  rw [hk,← he,incidentBits_offset]
  rcases k with ⟨dir,j⟩ | ⟨l,dir,j⟩
  · have hval := congrArg Fin.val he
    rw [offset_successor] at hval
    change 8*W*dir.val+j.val = 16*W+i.val at hval
    have hj := j.isLt
    fin_cases dir <;> simp only [Nat.mul_zero,Nat.mul_one] at hval <;> omega
  · fin_cases dir
    · exact (incident_send (embedFields (sortEquiv f)) (.inr (l,v,j))).symm
    · exact (incident_receive_sort (embedFields (sortEquiv f)) l v j).symm

private theorem comparisons_read (f : SortEdge d e W → Bool) (v : Word d) :
    List.ofFn (fun i => (comparisonSlot v i).elim false f) = comparisonBits (sortEquiv f) v := by
  apply List.ext_getElem
  · simp
  · intro i hi _
    have hi' : i < comparisonSize d e W := by simpa using hi
    simp only [List.getElem_ofFn,comparisonBits,List.getElem_drop]
    exact comparison_at f v ⟨i,hi'⟩

/-- Literal slot names for one virtual bank in exactly the order read by the physical
sorter, including the predecessor and successor record fields. -/
def sortSlots (v : Word d) : List (Option (SortEdge d e W)) :=
  List.ofFn (boundarySlot true v) ++ (List.ofFn (boundarySlot false v) ++ List.ofFn (comparisonSlot v))

/-- Real boundary fields and raw comparator messages are recovered from one assignment
of the actual physical wires. -/
theorem sortSlots_read (f : SortEdge d e W → Bool) (v : Word d) :
    (sortSlots v).map (fun k => k.elim false f) = rowBits (sortEquiv f) v := by
  simp only [sortSlots,List.map_append,List.map_ofFn,Function.comp_def,rowBits]
  rw [boundary_read f true v,boundary_read f false v,comparisons_read]
  rfl

@[simp] theorem sortSlots_length (v : Word d) :
    (sortSlots v : List (Option (SortEdge d e W))).length = 10*W+comparisonSize d e W := by
  simp [sortSlots]; omega

end TeamContraction.Wires

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAddress

/-!
# Physical address fragments of the fixed team evaluator

The frame carries the local team number, processor count and field widths.
The first private word of each processor is its literal. Exterior fields are
listed by increasing partner, with the local team omitted. The extra pin field
follows them. A physical block concatenates the `ℓlink` bits of each processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Address of flat block position in the actual initialization memory. -/
def physicalBitAddress (team teams literal link partner pos : ℕ) : ℕ :=
  let stride := 2*literal + (teams-1)*link
  let rank := if partner < team then partner else partner-1
  pos/link * stride + literal + rank*link + pos%link

/-- The processor and offset are the quotient and remainder in a nonempty block.
The address stays inside the exterior part of this processor's input. -/
theorem physicalBitAddress_bounds {team teams literal link partner pos processors : ℕ}
    (ht : team < teams) (hp : partner < teams) (hd : partner ≠ team) (hl : 0 < link)
    (hpos : pos < processors*link) :
    let stride := 2*literal + (teams-1)*link
    pos/link < processors ∧ pos/link*stride + literal ≤ physicalBitAddress team teams literal link partner pos ∧
    physicalBitAddress team teams literal link partner pos < pos/link*stride + literal + (teams-1)*link := by
  have hrank : (if partner < team then partner else partner-1) < teams-1 := by split <;> omega
  have hr := Nat.mod_lt pos hl
  have hh := Nat.mul_le_mul_right link (Nat.succ_le_of_lt hrank)
  rw [Nat.succ_mul] at hh
  dsimp only [physicalBitAddress]
  exact ⟨(Nat.div_lt_iff_lt_mul hl).mpr hpos, by omega, by omega⟩

/-- Input registers 30 and 31 name the physical partner and flat block position.
The emitted instructions return the true shared-memory bit address in register
48. Registers 0 through 29 are preserved. -/
def physicalAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1,
  readFrame 38 62 63 4, readFrame 39 62 63 3,
  .constant 51 1, .constant 52 2,
  .binary .sub 53 37 51, .binary .mul 53 53 38,
  .binary .mul 54 39 52, .binary .add 53 53 54,
  .binary .div 48 31 38, .binary .mul 48 48 53, .binary .add 48 48 39,
  .ifLt 30 36 (.copy 54 30) (.binary .sub 54 30 51),
  .binary .mul 54 54 38, .binary .add 48 48 54,
  .binary .mod 54 31 38, .binary .add 48 48 54]

/-- Address of an oriented pair entry in a row-major public table. -/
def pairAddress (out first second teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .add out out base]

/-- Address of a three-index entry in a row-major public table. -/
def tripleAddress (out first second third teams base : Reg) : Code := .block [
  .binary .mul out first teams, .binary .add out out second, .binary .mul out out teams,
  .binary .add out out third, .binary .add out out base]

/-- Address of one two-hop leg. Inputs are endpoint, relay, opposite endpoint
and local quotient in registers 32–35. The calling team may be either endpoint
of the physical block. Register 48 is the returned word address. -/
def legAddress : Code := .block [
  readFrame 36 62 63 0, readFrame 37 62 63 1, readFrame 40 62 63 5,
  readFrame 41 62 63 18, readFrame 42 62 63 17,
  tripleAddress 46 32 33 34 37 42, .load 31 46, .binary .add 31 31 35,
  .binary .add 31 31 40,
  .ifLt 33 32 (.block [pairAddress 46 33 32 37 41, .load 47 46, .binary .add 31 31 47]) .nop,
  .ifEq 36 32 (.copy 30 33) (.copy 30 32), physicalAddress]

/-- Fixed-word code for the ordinal skip at one endpoint. -/
def skipRegister (value missing one : Reg) : Code :=
  .ifLt value missing .nop (.binary .add value value one)

/-- Endpoint-side address of ordinal `j` in the unordered demand list to the
partner team. Input registers are 30 (other endpoint) and 31 (ordinal).
The result is in register 48. Registers 0–29 are preserved. -/
def endpointAddress : Code := .block [
  readFrame 32 62 63 0, readFrame 37 62 63 1, .copy 34 30,
  .constant 51 1, .constant 52 2, .binary .sub 53 37 52,
  .binary .div 35 31 53, .binary .mod 33 31 53,
  .ifLt 32 34 (.block [skipRegister 33 32 51, skipRegister 33 34 51])
    (.block [skipRegister 33 34 51, skipRegister 33 32 51]),
  legAddress]

end RoutingISA

end BorderVNP
end Computability
end OAI

end
