module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import OAI.Computability.BorderVNP.PlaneProof.S0089

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteMeter

/-! # Physical clock admission for actual adaptive RAM events

The extra cost is read from the pre-instruction architectural state. When a
native instruction supplies a valid action, its logical burst is exactly the
clock operand. Both countdowns and the cumulative tick have their integer values
without wraparound after a successful physical charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM TeamTapeHandoff RAMTape.PublicExprMachine

variable {w p r k a : ℕ}

/-- The processor's remaining block, remaining global ticks, elapsed ticks and burst cap. -/
structure Window (w : ℕ) where
  /-- Ticks still available at this processor. -/
  block : Word w
  /-- Ticks still available globally. -/
  global : Word w
  /-- Time of the last logical instruction. -/
  elapsed : Word w
  /-- Maximum private burst length. -/
  cap : Word w

/-- The current cumulative logical cap fits the timestamp word. -/
def Window.Safe (c : Window w) : Prop := c.elapsed.val+c.global.val < 2^w

/-- The current instruction and all its probes fit both countdowns. -/
def Window.Fits (c : Window w) (q : ℕ) : Prop := 1+q ≤ c.block.val ∧ 1+q ≤ c.global.val

/-- Update the countdowns and timestamp after an entire admitted instruction. -/
def Window.charge (c : Window w) (q : ℕ) : Window w :=
  ⟨packed w (c.block.val-(1+q)), packed w (c.global.val-(1+q)), packed w (c.elapsed.val+(1+q)), c.cap⟩

/-- Exact integer values of the physically stored words after an admitted charge. -/
theorem Window.charged_values (c : Window w) (q : ℕ) (safe : c.Safe) (fits : c.Fits q) :
    (c.charge q).block.val = c.block.val-(1+q) ∧
    (c.charge q).global.val = c.global.val-(1+q) ∧
    (c.charge q).elapsed.val = c.elapsed.val+(1+q) ∧ (c.charge q).Safe := by
  obtain ⟨hb,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  have b := c.block.isLt
  have t : c.elapsed.val+(1+q) < 2^w := by omega
  simp only [charge, Safe, packed, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : c.block.val-(1+q) < 2^w),
    Nat.mod_eq_of_lt (by omega : c.global.val-(1+q) < 2^w), Nat.mod_eq_of_lt t, true_and]
  omega

/-- The first timestamp of a successful ordinary or private call. -/
def Window.first (c : Window w) : Word w := packed w (c.elapsed.val+1)

/-- The first probe timestamp fits even for a burst using the last available ticks. -/
theorem Window.first_val (c : Window w) {q : ℕ} (safe : c.Safe) (fits : c.Fits q) :
    c.first.val = c.elapsed.val+1 := by
  obtain ⟨_,hg⟩ := fits
  change c.elapsed.val+c.global.val < 2^w at safe
  exact Nat.mod_eq_of_lt (by omega)

/-- The actual clock and register bank between instructions. -/
def Window.bank (c : Window w) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :=
  TeamLocalClock.bank pub s c.block c.global c.elapsed c.cap

/-- The staged register, clock and timestamp bank during a typed callback. -/
def Window.callbackBank (c : Window w) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (tick : Word w) : Stacks (TeamLocalClock.Port r k) :=
  TeamLocalClock.banks pub (p := 1) ⟨0,0,reg,[]⟩ (chargeRegisters c.block c.global c.elapsed 0)
    c.cap (wordBits tick)

/-- The extra charge read before the instruction alters any register. -/
def opcodeBurst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) : Word w :=
  match P.tag s.pc with
  | .call _ _ len _ | .callReg _ _ len _ => s.reg len
  | _ => 0

private theorem native_extra {cb : ISA.Callback p r} (s : PrivateRAM.LogConfig w p r)
    {act : TeamTranscript.Action (Word w)}
    (h : (TeamOpcode.nativeAction (cb.action s)).action = some act) : act.extra = 0 := by
  cases cb <;> simp only [ISA.Callback.action, TeamOpcode.nativeAction, TeamRAM.Instr.action,
    Option.some.injEq, reduceCtorEq] at h <;> subst_vars <;> rfl

/-- Each successful action charges the same burst length in the finite ISA and the
abstract native RAM, including zero-length private calls. -/
theorem opcodeBurst_eq (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (act : TeamTranscript.Action (Word w))
    (ha : (P.fetch pub lib s).action = some act) : (opcodeBurst P s).val = act.extra := by
  rw [← TeamOpcode.prepare_action] at ha
  cases tag : P.tag s.pc with
  | sign b next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action, Option.some.injEq] at ha
    subst act; simp [opcodeBurst, tag, TeamTranscript.Action.extra]
  | native =>
    simp only [TeamOpcode.prepare, tag] at ha
    split at ha
    · simpa [opcodeBurst, tag] using (native_extra _ ha).symm
    · simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
  | call j addr len next =>
    simp only [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
    split at ha
    · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
    · contradiction

  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, TeamOpcode.Exit.action,
        TeamOpcode.nativeAction, ISA.Callback.action, TeamRAM.Instr.action] at ha
    | some j =>
      simp only [TeamOpcode.prepare, tag, hs, TeamOpcode.selectedExit, Option.elim_some,
        TeamOpcode.Exit.action, TeamRAM.Instr.action] at ha
      split at ha
      · cases ha; simp [opcodeBurst, tag, TeamTranscript.Action.extra, TeamOpcode.State.logged]
      · contradiction

/-- The prepared bank cannot expose a write log or a private persistent word. -/
theorem prepared_clean (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (s : TeamOpcode.State w p r) :
    (TeamOpcode.prepare P pub s).2.persistent = 0 ∧ (TeamOpcode.prepare P pub s).2.writes = [] := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamOpcode.prepare, tag, TeamOpcode.State.logged]
  | native =>
    simp only [TeamOpcode.prepare, tag]
    split
    · rename_i ok
      cases hi : P.base.code s.pc <;> simp [ISA.post, TeamOpcode.State.logged]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted] at ok
    · exact ⟨rfl,rfl⟩

/-- The unclocked accept instruction is exactly the kind intercepted by the physical
loop before it spends a tick. -/
theorem accept_iff (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) :
    P.fetch pub lib s = .accept ↔ TeamLocalClock.Loop.kind P s.pc = .accept := by
  rw [← TeamOpcode.prepare_action]
  cases tag : P.tag s.pc with
  | sign | call => simp [TeamOpcode.prepare, tag, TeamOpcode.Exit.action, TeamLocalClock.Loop.kind]
  | callReg idReg addr len next =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val <;>
      simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,TeamOpcode.Exit.action,
        TeamLocalClock.Loop.kind,TeamOpcode.nativeAction,ISA.Callback.action]
  | native =>
    simp only [TeamOpcode.prepare, tag, TeamLocalClock.Loop.kind]
    split
    · cases hi : P.base.code s.pc <;>
        simp [ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
    · rename_i disabled
      cases hi : P.base.code s.pc <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action]
      simp [hi, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor] at disabled

/-- On a valid memory action below the private cap, the clock always executes its
normal local/global countdown guard with precisely the logical extra. -/
theorem result_action (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : TeamOpcode.Macros w a) (s : TeamOpcode.State w p r) (c : Window w)
    (act : TeamTranscript.Action (Word w)) (ha : (P.fetch pub lib s).action = some act) (bound : act.extra ≤ c.cap.val) :
    TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap =
      TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed (opcodeBurst P s) c.cap := by
  have hb : opcodeBurst P s ≤ c.cap := by
    change (opcodeBurst P s).val ≤ c.cap.val
    rwa [opcodeBurst_eq P pub lib s act ha]
  cases tag : P.tag s.pc with
  | sign => simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | call j addr len next | callReg j addr len next =>
    have hq : s.reg len ≤ c.cap := by simpa [opcodeBurst, tag] using hb
    simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, opcodeBurst, hq]
  | native =>
    rw [← TeamOpcode.prepare_action] at ha
    cases hi : P.base.code s.pc <;>
      simp [TeamLocalClock.Loop.result, TeamLocalClock.Loop.kind, tag, hi, opcodeBurst]
    all_goals simp [TeamOpcode.prepare, TeamOpcode.enabled, TeamOpcode.permitted, TeamOpcode.divisor,
          ISA.exitFor, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action, tag, hi, TeamRAM.Instr.action] at ha

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FinitePrivateReturnTape

/-! # Canonical choice strings for finite-field private returns

On raw input, a physical private call accepts precisely the tape obtained by
prefixing the original native choices with the code of their actual return
class. Thus guessing the return class preserves every native path once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldSelect

open TeamPrivateTape TeamPrivateValue
variable {Q Γ : Type} {F : Type*} {m g : ℕ}

/-- Observe the field output of a native finite-alphabet routine on exactly its
consumed choices. The halt uses one clock tick. -/
def nativeReturn (P : TapeTable Q Γ m) (blank : Γ) (w : Return Q Γ F m) :
    ℕ → Q → (Fin m → SymbolTape Γ) → List Bool → Option F
  | 0, _, _, _ => none
  | t+1, q, ts, bits => match P q (fun i => (ts i).head) with
    | .halt ok sign => if ok && bits.isEmpty then some (w q (fun i => (ts i).head) sign) else none
    | .one c => nativeReturn P blank w t c.next (c.apply blank ts) bits
    | .two l h => match bits with
      | [] => none
      | b :: tail => let c := if b then h else l; nativeReturn P blank w t c.next (c.apply blank ts) tail

private theorem observe_class [DecidableEq F] (a : Alphabet Γ g) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (v : F) (f : ℕ) (q : Q) (ts : Fin m → SymbolTape Γ) (bs : List Bool) :
    observe (trackTable a (selectTable P w v)) f q (tracks a ts) bs =
      (if nativeReturn P a.blank w f q ts bs = some v then some false else none) := by
  classical
  induction f generalizing q ts bs with
  | zero => simp [observe,TeamPrivateCall.evaluate,nativeReturn]
  | succ f ih =>
    have heads_eq : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using a.read_bits (ts i).head
    cases op : P q (fun i => (ts i).head) with
    | halt ok sign =>
      cases ok <;> cases bs <;> by_cases test : w q (fun i => (ts i).head) sign = v <;>
        simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,test]
    | one c =>
      simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,tracks_apply]
      change observe _ f c.next (tracks a (c.apply a.blank ts)) bs = _
      rw [ih]
    | two l h =>
      cases bs with
      | nil => simp [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op]
      | cons b bs =>
        cases b
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            Bool.false_eq_true,ite_false,tracks_apply]
          change observe _ f l.next (tracks a (l.apply a.blank ts)) bs = _
          rw [ih]
        · simp only [observe,TeamPrivateCall.evaluate,nativeReturn,trackTable,heads_eq,selectTable,op,
            ite_true,tracks_apply]
          change observe _ f h.next (tracks a (h.apply a.blank ts)) bs = _
          rw [ih]

variable [Field F] [Fintype F]

/-- The exact physical choice prefix for one field return. -/
noncomputable def returnTape (z : F) (bits : List Bool) : List Bool :=
  choiceTape (Fintype.card F - ((Fintype.equivFin F z).val + 1)) bits

/-- The real loader, output-class selector, finite-alphabet tape machine and cleanup
have exactly the native accepting paths. Only the prefix determined by the genuine
return element can pass, even when that element is zero. -/
theorem mem_call_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (w : Return Q Γ F m) (start : Q) (raw : List Bool) (f ticks : ℕ)
    (hs : TapeStops P a.blank f start (input a.blank digit i raw))
    (ht : TeamPrivateInput.steps g raw + budget f (tracks a (input a.blank digit i raw)) + Fintype.card F ≤ ticks)
    (tape : List Bool) (z : F) :
    (tape,z) ∈ FieldReplay.leaves (call a digit i P w start) callOutput ticks (.select (Fin.last _))
      (TeamPrivateInput.initial raw) ↔ ∃ bits,
      tape = returnTape z bits ∧ nativeReturn P a.blank w f start (input a.blank digit i raw) bits = some z := by
  classical
  let cls := (Fintype.equivFin F).symm
  let weight := fun (j : Fin (Fintype.card F)) (u : TeamPrivateCompiler.Control Q m g) =>
    if TeamPrivateCompiler.negative u then -(cls j) else cls j
  let ts := input a.blank digit i raw
  have body (j : Fin (Fintype.card F)) (skip : ℕ) (hj : j.val + skip + 1 = Fintype.card F) (bs : List Bool) :
      (bs,z) ∈ FieldReplay.leaves (classCode a digit i P w start j) (weight j) (ticks-(skip+1))
        (.load .start) (TeamPrivateInput.initial raw) ↔
      nativeReturn P a.blank w f start ts bs = some (cls j) ∧ cls j = z := by
    have hstop := (stops_iff P a.blank w f start ts (cls j)).mpr hs
    rw [classCode, private_leaf_iff a digit i _ start _ raw f _ hstop (by omega),observe_class]
    by_cases test : nativeReturn P a.blank w f start ts bs = some (cls j)
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
    · simp [weight,cls,TeamPrivateCompiler.negative,ts] at test ⊢
  change (tape,z) ∈ FieldReplay.leaves (code (classCode a digit i P w start) (.load .start)) (output weight) ticks
    (.select (Fin.last (Fintype.card F))) (TeamPrivateInput.initial raw) ↔ _
  refine (mem_selection_iff (classCode a digit i P w start) weight (.load .start) (TeamPrivateInput.initial raw) z
    (Fintype.card F) le_rfl ticks tape).trans ?_
  constructor
  · rintro ⟨j,skip,hj,bs,he,hm⟩
    obtain ⟨hv,hz⟩ := (body j skip hj bs).mp hm
    have heq : Fintype.equivFin F z = j := by rw [← hz]; exact (Fintype.equivFin F).apply_symm_apply j
    refine ⟨bs,?_,by simpa only [← hz] using hv⟩
    rw [he,returnTape,heq,show Fintype.card F - (j.val+1) = skip by omega]
  · rintro ⟨bs,he,hv⟩
    let j := Fintype.equivFin F z
    let skip := Fintype.card F - (j.val+1)
    have hj : j.val + skip + 1 = Fintype.card F := by have := j.isLt; dsimp [skip]; omega
    have hz : cls j = z := (Fintype.equivFin F).symm_apply_apply z
    exact ⟨j,skip,hj,bs,he,(body j skip hj bs).mpr ⟨by simpa only [hz] using hv,hz⟩⟩

end FieldSelect

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteWork

/-! # Work stacks at a team processor's instruction boundaries

The record emitter is shared by ordinary loads, stores and private bursts.
The same bank invariant applies while the ordered words of a burst are waiting
on the private input stack. All architectural and clock words have separate ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {w H p r k d a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

/-- Additional workspace cleared when a new burst begins. -/
inductive Aux
  | reverse | marks | width | saved | high | guard (i : TeamBurstGuard.Port)

/-- Physical location of the guard, counter, and private-input assembly scratch. -/
def Aux.port : Aux → Port r k d
  | .reverse => .burst .privateReverse
  | .marks => .burst .marks
  | .width => .burst .width
  | .saved => .burst .saved
  | .high => .high
  | .guard i => .guard i

/-- A complete shared workspace at a callback boundary. The private input can be
occupied between a burst and the native routine to which it is passed. -/
structure Bank (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1)))
    (input : List Bool) (s : Stacks (Port r k d)) : Prop where
  /-- The four old probe operands each fit one RAM word. -/
  short : ∀ i, (s (probe (.operand i))).length ≤ w
  /-- Shared widening and arithmetic scratch is available. -/
  scratch : s (probe .temp) = []
  /-- Four widened emitter words fit the sorting word width. -/
  lifted : ∀ i, (s (probe (.lifted i))).length ≤ w+1
  /-- Slots already serialized, with their exact order and remaining capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reusable serializer fields fit one sorting word. -/
  fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1
  /-- Remaining scratch discarded before a new burst takes at most a word per port. -/
  aux : ∀ i : Aux, (s i.port).length ≤ w
  /-- The real binary input supplied to the private call. -/
  raw : s (.burst .privateInput) = input
  /-- The private loader's other work stack is empty. -/
  temp : s .privateTemp = []
  /-- Native tapes start empty on every call. -/
  tracks : ∀ j, s (.track j) = []

/-- At an ordinary instruction boundary, the private input has also been cleared. -/
abbrev Ready (hw : 2 ≤ w+1) (H : ℕ) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k d)) :=
  Bank hw H rs [] s

variable {rs : List (WordRecord (w+1))} {input : List Bool} {s : Stacks (Port r k d)}

/-- After raw input initialization the only occupied site ports belong to the
architectural clock and record buffer. Any such bank with the specified
serialized prefix is ready for the first instruction. -/
theorem initial_ready (s : Stacks (Port r k d))
    (empty : ∀ j, (∀ u, j ≠ .clock u) → (∀ u, j ≠ probe (.buffer u)) → s j = [])
    (holds : RecordBuffer.Holds hw H rs (s ∘ probe ∘ TeamProbeEmit.Port.buffer))
    (fields : ∀ j, (s (probe (.buffer (.field j)))).length ≤ w+1) : Ready hw H rs s := by
  have blank (j) (hc : ∀ u, j ≠ .clock u) (hb : ∀ u, j ≠ probe (.buffer u)) : s j = [] :=
    empty j hc hb
  refine ⟨?_,blank _ (by simp) (by simp),?_,holds,fields,?_,
    blank _ (by simp) (by simp),blank _ (by simp) (by simp),fun j => blank _ (by simp) (by simp)⟩
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; rw [blank _ (by simp) (by simp)]; simp
  · intro i; cases i <;> rw [blank _ (by simp [Aux.port]) (by simp [Aux.port])] <;> simp

/-- Replacing only clock and architecture stacks preserves the entire work invariant. -/
theorem Bank.installClock (h : Bank hw H rs input s) (c : Stacks (TeamLocalClock.Port r k)) :
    Bank hw H rs input (installStacks Port.clock s c) := by
  have burst (j) : installStacks Port.clock s c (.burst j) = s (.burst j) :=
    installStacks_outside _ _ (by simp)
  have pr : installStacks Port.clock s c ∘ probe = s ∘ probe := funext fun j => burst _
  have aux (i : Aux) : installStacks Port.clock s c i.port = s i.port := by
    cases i <;> apply installStacks_outside <;> simp [Aux.port]
  refine ⟨fun i => (burst _ ▸ h.short i), (burst _).trans h.scratch,
    fun i => (burst _ ▸ h.lifted i), ?_, fun j => (burst _ ▸ h.fields j),
    fun i => (aux i ▸ h.aux i), (burst _).trans h.raw, ?_, ?_⟩
  · change RecordBuffer.Holds hw H rs ((installStacks Port.clock s c ∘ probe) ∘ _)
    rw [pr]; exact h.buffer
  · exact (installStacks_outside _ _ (by simp)).trans h.temp
  · exact fun j => (installStacks_outside _ _ (by simp)).trans (h.tracks j)

/-- Clearing the previous probe's timestamp preserves the complete workspace. -/
theorem Bank.reset (h : Bank hw H rs input s) :
    Bank hw H rs input (Function.update s (.clock .stamp) []) := by
  have eq := installStacks_eq (fun _ _ he => Port.clock.inj he) s (s ∘ Port.clock) (fun _ => rfl)
  rw [← eq, installStacks_update (fun _ _ he => Port.clock.inj he)]
  exact h.installClock _

/-- The common bank gives all operands and scratch required by one ordinary opcode. -/
theorem Bank.memoryReady (h : Bank hw H rs input s) {pub : Fin k → Word w} {reg : Fin r → Word w}
    {tick : Word w} (registers : s ∘ isa = ISA.bank pub 0 reg [])
    (stamp : s (.clock .stamp) = wordBits tick) (scratch : s (.clock .copyScratch) = []) :
    TeamMemoryCallback.Ready hw H pub reg tick rs (s ∘ memory) :=
  ⟨registers,stamp,scratch,h.short,h.scratch,h.lifted,h.buffer,h.fields⟩

/-- The same blank-input bank can be used for any pair of private-call registers,
including equal registers. The burst cap is supplied by the separate clock bank. -/
theorem Bank.burstReady (h : Ready hw H rs s) (addr len : Fin r) {a q tick cap : Word w}
    (address : s (isa (.reg addr)) = wordBits a) (length : s (isa (.reg len)) = wordBits q)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap) :
    TeamBurstCallbackSetup.Ready hw H addr len a q tick cap rs (s ∘ Loop.burstPort) := by
  refine ⟨address,length,stamp,maxBurst,?_,h.lifted,h.buffer,h.fields⟩
  intro i hi
  simp only [TeamBurstCallbackSetup.overwritten,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h'|h' <;> subst i
  all_goals first
    | exact h.short _
    | exact h.aux .width
    | exact h.aux .saved
    | exact h.aux .marks
    | exact h.aux .reverse
    | exact h.aux .high
    | exact h.aux (.guard _)
    | (change (s (probe .temp)).length ≤ w; simp [h.scratch])
    | (change (s (.burst .privateInput)).length ≤ w; simp [h.raw])

/-- The physical view of an ordinary callback's returned local bank. -/
def withMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) : Stacks (Port r k d)
  | .clock (.isa j) => b (.inl j)
  | .clock .stamp => b (.inr (.inr false))
  | .clock .copyScratch => b (.inr (.inr true))
  | .burst (.probe j) => b (.inr (.inl j))
  | j => s j

/-- Mounting the ordinary callback changes precisely the stacks in its port map. -/
theorem installMemory (s : Stacks (Port r k d)) (b : Stacks (TeamMemoryCallback.Port r k)) :
    installStacks memory s b = withMemory s b := by
  apply installStacks_frame memory_injective
  · rintro (i | j | bit) <;> first | cases bit <;> rfl | rfl
  · intro i hi
    cases i with
    | clock j =>
      cases j with
      | isa j => exact (hi (.inl j) rfl).elim
      | stamp => exact (hi (.inr (.inr false)) rfl).elim
      | copyScratch => exact (hi (.inr (.inr true)) rfl).elim
      | _ => rfl
    | burst j =>
      cases j with
      | probe j => exact (hi (.inr (.inl j)) rfl).elim
      | _ => rfl
    | _ => rfl

/-- Ordinary loads and stores replace the emitter prefix and retain the full burst
and private workspace, so either kind of operation may follow. -/
theorem Bank.withMemory {rs' : List (WordRecord (w+1))} {pub : Fin k → Word w}
    {reg : Fin r → Word w} {tick : Word w} {b : Stacks (TeamMemoryCallback.Port r k)}
    (h : Bank hw H rs input s) (out : TeamMemoryCallback.Ready hw H pub reg tick rs' b) :
    Bank hw H rs' input (withMemory s b) := by
  refine ⟨out.short,out.scratch,out.lifted,out.buffer,out.fields,?_,h.raw,h.temp,h.tracks⟩
  intro j; have hj := h.aux j; cases j <;> exact hj


/-- The dispatcher's exit corresponding to a fixed ordinary memory operation. -/
def memoryExit (pc : Fin p) : TeamMemoryCallback.Op r → TeamOpcode.Exit p r a
  | .load dst addr => .native (.read dst addr pc)
  | .store addr src => .native (.write addr src pc)

/-- The real loop takes one ordinary memory instruction all the way to its common
resume label. It consumes the previous word's bits, emits the pair, commits the
new register file, and preserves every countdown and the probe timestamp. -/
theorem memory_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (old : Word w) (suffix : List Bool)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (Loop.code P lib)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m) (g := g) sg pc op
  have path := TeamLink.replay_lift run (Loop.code P lib) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (Loop.code P lib)) 1 (label .done,suffix) (withMemory s b)
      (Loop.resume sg pc,suffix) (withMemory s b) := .cons (.goto rfl) (.nil ..)
  rw [installStacks_eq memory_injective s (s ∘ memory) (fun _ => rfl), installMemory] at path
  refine ⟨_,_,by omega,(first.trans path).trans last,h.withMemory out,?_⟩
  funext j
  cases j with
  | isa j => exact congrFun out.registers j
  | stamp => exact out.time
  | copyScratch => exact out.tmp
  | meter j => exact congrFun clock (.meter j)
  | maxBurst => exact congrFun clock .maxBurst

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteWitness

/-! # Recovering the unique finite choice prefix from a physical terminal witness

The RAM can be followed on any infinite branch supply. The deterministic replay
of a finite site witness is unaffected by appending unused choices. Two terminal
witnesses which start on prefixes of the same supply therefore have exactly the
same consumed bits, physical time, control and final stacks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteWitness

open VPVNP.RAMTape TeamPrivateFragment TeamSiteChoices TeamSiteEvents
open TeamContraction.Replay (terminal_unique)

variable {K Q : Type} [DecidableEq K]

/-- Extending a choice list changes neither the instruction sequence nor any stack,
and the added bits all survive into the returned suffix. -/
theorem append_choices {C : StackCode K Q} {n q choices s t rest out}
    (h : StackRuns (replay C) n (q,choices) s (t,rest) out) (xs : List Bool) :
    StackRuns (replay C) n (q,choices++xs) s (t,rest++xs) out := by
  let labels (z : Q × List Bool) := (z.1, z.2++xs)
  have lifted := h.lift id Function.injective_id labels s (target := replay C) (by
    rintro ⟨q,bs⟩ hc
    rw [replay, replay]
    cases row : C q with
    | choose l r =>
      cases bs with
      | nil => simp [replay,row] at hc
      | cons b tail => simp only [labels,List.cons_append,StackOp.rename]
    | _ => simp [labels,StackOp.rename,Function.comp_def])
  have eq (v : Stacks K) : installStacks id s v = v := funext fun u => installStacks_at Function.injective_id ..
  simpa only [labels,eq] using lifted

private theorem extension (u : Supply) (xs : List Bool) (hp : Prefix u xs) {n : ℕ} (hn : xs.length ≤ n) :
    xs ++ takeBits (drop u xs.length) (n-xs.length) = takeBits u n := by
  rw [← show takeBits u xs.length = xs from hp, prefix_length, ← prefix_add]
  congr 1; omega

/-- Successful or rejecting genuine halts reached on one infinite choice supply consume
the same finite prefix. The outputs, actual elapsed time and entire banks agree. -/
theorem prefix_unique {C : StackCode K Q} (supply : Supply) {x y : List Bool}
    (hx : Prefix supply x) (hy : Prefix supply y) {q s q₁ s₁ q₂ s₂ m n a b}
    (rx : StackRuns (replay C) m (q,x) s (q₁,[]) s₁)
    (ry : StackRuns (replay C) n (q,y) s (q₂,[]) s₂) (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) :
    x = y ∧ m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  let N := max x.length y.length
  let xx := takeBits (drop supply x.length) (N-x.length)
  let yy := takeBits (drop supply y.length) (N-y.length)
  have one := append_choices rx xx
  have two := append_choices ry yy
  rw [show x++xx = takeBits supply N from extension supply x hx (le_max_left ..)] at one
  rw [show y++yy = takeBits supply N from extension supply y hy (le_max_right ..)] at two
  have halt₁ : replay C (q₁, []++xx) = .halt a := by simp [replay, h₁, StackOp.rename]
  have halt₂ : replay C (q₂, []++yy) = .halt b := by simp [replay, h₂, StackOp.rename]
  obtain ⟨time, labels, bank⟩ := terminal_unique one two halt₁ halt₂
  obtain ⟨controls,suffix⟩ := Prod.mk.inj labels
  have hl := congrArg List.length suffix
  simp only [List.nil_append,xx,yy,prefix_length] at hl
  have len : x.length = y.length := by have h := le_max_left x.length y.length; have h' := le_max_right x.length y.length; dsimp [N] at hl; omega
  exact ⟨hx.symm.trans (len ▸ hy), time, controls, bank⟩

end TeamSiteWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialGridCells

/-! # Private assignments inside the boxes of the initial grid

Fix one word on each private fine edge of a cell. The public entry then has a
single tagged term. Summing these terms recovers the actual polynomial cell
table, including all fine assignments that fail a local check.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing MvPolynomial
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Restriction of a fine table to one fine site in one public box, with
its private wires fixed and its crossing wires read from the public boundary. -/
noncomputable def fineFactor {A : Type*} (table : N.Tables A) (c : Cell)
    (z : N.InsideAssignment cell c) (v : {v : N.Site // cell v = c}) :
    (∀ e : {e : N.CrossingEdge cell //
      cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}, Fin (N.width e.val.val) → Bool) →
    (∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) → A :=
  fun a x => table v.val (fun e =>
    if h : cell (N.src e.val) = cell (N.dst e.val) then
      z ⟨e.val, by
        rcases e.property with hs | ht
        · have hs' := (congrArg cell hs).trans v.property
          exact ⟨hs', h.symm.trans hs'⟩
        · have ht' := (congrArg cell ht).trans v.property
          exact ⟨h.trans ht', ht'⟩⟩
    else
      a ⟨⟨e.val,h⟩, e.property.imp (fun hs => (congrArg cell hs).trans v.property)
        (fun ht => (congrArg cell ht).trans v.property)⟩)
    (fun p => x ⟨p.val, (congrArg cell p.property).trans v.property⟩)

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))

/-- The local term before summing the hidden assignments of the fine edges. -/
noncomputable def conditionedCellTags (hidden : ∀ c, N.InsideAssignment cell c) :
    (N.cellNetwork cell position).Tables (Entry Param Gadget) :=
  fun c a x => ∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c (hidden c) v a x

/-- The cell's polynomial table sums the interpreted tagged product over its
own hidden assignment once, independently of the assignments in other boxes. -/
theorem cellTables_eq_local_sum (value : Gadget → E) (c : Cell) (a x) :
    N.cellTables cell position (fun v z y => interpret value (tags v z y)) c a x =
      ∑ h : N.InsideAssignment cell c,
        interpret value (∏ v : {v : N.Site // cell v = c}, fineFactor cell tags c h v a x) := by
  simp only [map_prod]
  rfl

omit [Fintype Cell] [DecidableEq Cell] in
private theorem hidden_read (h : ∀ c, N.InsideAssignment cell c) (e : N.Edge)
    {c d : Cell} (he : c = d) (hc : cell (N.src e) = c ∧ cell (N.dst e) = c)
    (hd : cell (N.src e) = d ∧ cell (N.dst e) = d) :
    h c ⟨e,hc⟩ = h d ⟨e,hd⟩ := by subst d; rfl

/-- The fixed fine assignments give the same local product read using the
physical reassembly of the private wires and the actual crossing assignment. -/
theorem conditionedCellTags_read (z : N.CrossingAssignment cell)
    (h : ∀ c, N.InsideAssignment cell c) (x : Ports bits) (c : Cell) :
    (N.cellNetwork cell position).read (conditionedCellTags cell position tags h) z x c =
      cellEntry N cell tags z h x c := by
  apply Finset.prod_congr rfl
  intro v _
  apply congrArg (fun a => tags v.val a (fun p => x p.val))
  funext e
  by_cases same : cell (N.src e.val) = cell (N.dst e.val)
  · have hc : cell (N.src e.val) = c := by
      rcases e.property with hsrc | hdst
      · exact (congrArg cell hsrc).trans v.property
      · exact same.trans ((congrArg cell hdst).trans v.property)
    simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_left same]
    exact hidden_read cell h _ hc.symm _ _
  · simp only [Network.cellAssignmentEquiv, Equiv.coe_fn_symm_mk, dite_eq_right same]

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridRepeat

/-! # Keeping the bottom bundle on the same public grid

All copies of a cell occupy the same physical box. On each directed host channel the
copy-number slices of one wide cable carry the independent indices of the copies.
External slots remain individually addressable for the original exterior contraction.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Packing BorderVNP.Shortening
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (b : ℕ)

/-- Repeat every cable width in the physical grid while keeping one cable per direction
and cell. External ports carry the original copy labels. -/
abbrev repeatGrid : Network D (Fin b × P) (fun p => bits p.2) where
  Site := N.Site
  Edge := N.Edge
  finiteSite := N.finiteSite
  finiteEdge := N.finiteEdge
  src := N.src
  dst := N.dst
  width e := b * N.width e
  attach p := N.attach p.2
  position := N.position
  in_ball := N.in_ball

/-- Split every physical cable word into its consecutive one-copy words. -/
def repeatWords : (N.repeatGrid b).Assignment ≃ (Fin b → N.Assignment) where
  toFun z i e := Profile.blocks (z e) i
  invFun a e := Profile.blocks.symm (fun i => a i e)
  left_inv z := funext fun e => Profile.blocks.symm_apply_apply (z e)
  right_inv a := by funext i e; exact congrFun (Profile.blocks.apply_symm_apply (fun j => a j e)) i

variable {R : Type*} [CommSemiring R]

/-- The one private box reads its table on each cable slice, multiplying the independent
copy factors. The same private table and slice convention are used throughout the bundle. -/
noncomputable def repeatTables (table : N.Tables R) : (N.repeatGrid b).Tables R :=
  fun v a x => ∏ i : Fin b, table v (fun e => Profile.blocks (a e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- The contracted repeated box computes the pointwise product on independent external
assignments. No copy's edge assignment is tied to the assignment of any other copy. -/
theorem value_repeatGrid (table : N.Tables R) (x : Ports (fun p : Fin b × P => bits p.2)) :
    (N.repeatGrid b).value (N.repeatTables b table) x =
      ∏ i : Fin b, N.value table (fun p => x (i,p)) := by
  classical
  unfold value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords b)
  intro z
  change (∏ v : N.Site, ∏ i : Fin b, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v) =
    ∏ i : Fin b, ∏ v : N.Site, N.read table (N.repeatWords b z i) (fun p => x (i,p)) v
  rw [Finset.prod_comm]

/-- In the paper's pack tree the physical bottom grid may replace the disjoint copies
without changing the tensor on its copy-indexed external slots. -/
theorem repeatGrid_tensor_parallel (table : N.Tables R) :
    (Pack.mk (N.repeatGrid b) (N.repeatTables b table)).tensor =
      (parallelPacks (fun _ : Fin b => (⟨N,table⟩ : ValuedPack R D bits))).tensor := by
  funext x
  exact (N.value_repeatGrid b table x).trans
    (parallel_value (fun _ : Fin b => N) (fun _ => table) x).symm

/-- Each local box and its directed neighbor records are charged once. The widths of
internal words are multiplied by `b`, and the external records repeat for every copy. -/
theorem repeatGrid_records [Fintype P] (expanded : Bool) (prior payload : N.Site → ℕ)
    (test : N.Site → Prop) :
    localRecords (N.repeatGrid b) expanded prior payload test =
      testedWidth (fun v => boxCost expanded (prior v) (payload v)) test +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.src e)) +
      testedWidth (fun e => recordCost expanded (b * N.width e)) (fun e => test (N.dst e)) +
      b * testedWidth (fun p => recordCost expanded (bits p)) (fun p => test (N.attach p)) := by
  unfold localRecords
  congr 1
  unfold testedWidth
  rw [Fintype.sum_prod_type]
  simp

/-- On the Cayley grid, the exact charge per site is one box, two ends per direction,
and the copy-indexed external records. Every end is a single record of width `b*H`. -/
theorem repeatCayley_records {G J : Type} [Group G] [Fintype G] [Fintype J] [Fintype P]
    (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (step : J → G) (H : ℕ) (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords ((N.cayleyGrid cell position step H).repeatGrid b) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded (b * H) +
        b * testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  rw [repeatGrid_records]
  have hc := N.cayleyGrid_records cell position step (b*H) expanded prior payload g
  unfold localRecords at hc
  exact congrArg (· + b * _) (Nat.add_right_cancel hc)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchUniversal

/-!
# The canonical simultaneous batch realization of the universal coefficient map

Here the gate-slot count, root slot, positive degree, paired coefficient address
and scalar parameters are those of Lemma 2.2. The unique unary sites and their
bits are the concrete sites and edges in `BooleanLayout.weightSite` and
`BooleanLayout.weightEdge`. All other physical tables have only zero-one entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseBatchTrees ParseBatch
open scoped Classical

/-- Full degree-`m` paired-monomial coefficient address in the ambient space. -/
noncomputable def pairedAddress {m : ℕ} (x : Fin m → Bool) : DegreeMonomial (Fin m × Bool) m :=
  ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩

/-- Lemma 2.3 for the actual universal map of Lemma 2.2. One network serves
every external batch of addresses. Even a complete truth-table row, including
its incident bits, has a logarithmic-size identifier. -/
theorem universal_query_network (k s r : ℕ) (hr : ((k+1)+s+2)^24 ≤ r) :
    let m := k+1
    let g := Fintype.card (Fin m × Bool) + s + 1
    let d := Fin.last k
    ∃ trees : VPVNP.VerifierNetwork.Frame (BatchPins m g m r d) Unit,
      let L := queryLayout d trees
      (∀ x : Fin r → Fin m → Bool,
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) =
        ∏ i, ParseTable.table (Fin m × Bool) k s (pairedAddress (x i))) ∧
      L.network.Trivalent ∧
      L.network.bitVolume ≤ 180000000*(m*r)*(Nat.clog 2 (2*m*r)+3)^3 ∧
      Nonempty (Entry L ↪ (Fin (38 + 4*Nat.clog 2 (2*m*r)) → Bool)) := by
  dsimp only
  have hg : Fintype.card (Fin (k+1) × Bool) + s + 1 ≤ 2*(k+1)+s+1 := by simp [Nat.mul_comm]
  obtain ⟨trees, hv, hvol, hdeg⟩ := batched_queries (m := k+1) (s := s)
    (g := Fintype.card (Fin (k+1) × Bool) + s + 1) (Fin.last k) 0 rfl hg hr
  refine ⟨trees, ?_, BooleanLayout.trivalent (verifier (Fin.last k) trees) weightedPin, ?_, ?_⟩
  · intro x
    refine (hv x).trans ?_
    apply Finset.prod_congr (Finset.ext fun _ => by simp)
    intro i _
    exact (universal_table_query k s (x i)).symm
  · exact hvol
  · apply entry_encoding (queryLayout (Fin.last k) trees) (k+1) r
      ((Nat.le_add_right _ _).trans ((Nat.le_add_right _ _).trans hvol))
    intro v
    convert hdeg v using 2
    ext e
    simp

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTaggedRound

/-! # Actual public pool splitting and simultaneous profile insertion on tagged boxes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening SeedIntervals Packing MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ}
    {Team Param Gadget E : Type*} [Field E]
variable (src : Pack D P bits (Entry Param Gadget))
    {A : Type} [Fintype A] (bin : src.layout.Edge → Option A)
    (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- The physical interval decomposition used by the seed pools. -/
noncomputable def roundPieces : Pack D P bits (Entry Param Gadget) :=
  ⟨src.layout.bands (label src.layout bin perm m),
    src.layout.bandTables (label src.layout bin perm m) src.table⟩

/-- Use-bit readback in the same sparse cable rows selected by the seed allocator. -/
noncomputable def roundPieceWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (roundPieces src bin perm m).layout
      (roundPieces src bin perm m).table where
  site := words.site
  selected := src.layout.bandTables (label src.layout bin perm m) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

variable {m} (e : PaidIdentity E D m) (position : e.Entry → Gadget)
    (positive : src.layout.Edge → Bool) (first : Fin D × Bool)

/-- The output network and its tagged factors for one attained public count tuple. -/
noncomputable def roundTags (q : ProfileCounts e (blocks src.layout bin perm m)) :
    Pack D P bits (Entry Param Gadget) :=
  seedTags (roundPieces src bin perm m) e position (blocks src.layout bin perm m)
    (partition src.layout bin perm m) (bundle src.layout bin perm m positive) first q

/-- The integer row names and intervals in the output agree with the actual
field-valued shortening step used by the geometric recursion. -/
theorem roundTags_layout (fieldTable : src.layout.Tables E)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    (roundTags src bin perm e position positive first q).layout =
      (CombiningStep.output e ⟨src.layout,fieldTable⟩ bin perm positive first q).layout := rfl

/-- Every tagged input gives a genuine exact sum of the tagged outputs in
the parameter polynomial ring. The identity uses precisely the same choices
as the public geometry, which consults the row names and widths. -/
theorem roundTags_sum (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q, (interpretPack values (roundTags src bin perm e position positive first q)).tensor x :=
  (src.layout.value_bands (label src.layout bin perm m) (interpretPack values src).table x).symm.trans
    (sum_seedTags (roundPieces src bin perm m) e position _ _ _ first values lookup x)

/-- Reading the original parameter bits from the current boxes remains
valid after this particular combining round, including cuts of old gadgets. -/
noncomputable def roundWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table)
    (q : ProfileCounts e (blocks src.layout bin perm m)) :
    PowerWords Team Param Gadget b (roundTags src bin perm e position positive first q).layout
      (roundTags src bin perm e position positive first q).table :=
  seedWords (roundPieces src bin perm m) e position _ _ _ first q (roundPieceWords src bin perm m words)

/-- Removing unused sparse row names preserves the local readback at the
original host sites and introduces no extra slot or scalar occurrence. -/
noncomputable def denseWords [Fintype Team] [Fintype Param]
    {M : ℕ} (rows : src.layout.Edge ↪ Fin M)
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (Names.denseLayout src.layout rows)
      (Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
        (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) src.table) where
  site := words.site
  selected := Names.tables src.layout (Names.denseRank src.layout rows).toEmbedding
    (fun i => src.layout.src ((Names.denseRank src.layout rows).symm i)) words.selected
  located v _ _ w h := words.located v _ _ w h
  exact v _ _ := words.exact v _ _

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochQuotientMidpoint

/-! # Midpoints of actual quotient wires -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Epoch

variable {I : Type*} [Fintype I]

/-- Every product-surface endpoint pair admits a genuine distance midpoint,
including zero-length feeders and pairs separated by a nontrivial deck move. -/
theorem exists_surface_midpoint {d : ℕ} (x y : SurfaceHost I d) :
    ∃ u : SurfaceHost I d, dist u x = dist x y / 2 ∧ dist u y = dist x y / 2 := by
  by_cases h : x = y
  · subst y; exact ⟨x,by simp,by simp⟩
  obtain ⟨a,ha,_⟩ := productProjection_closest_lift (productChart (0 : PiLp 2 (fun _ : I => ℂ))) x
  obtain ⟨b,hb,hd⟩ := productProjection_closest_lift a y
  rw [ha] at hd
  have hab : a ≠ b := fun he => h (ha.symm.trans ((congrArg _ he).trans hb))
  obtain ⟨c,v,hv,hl,hr⟩ := exists_product_midpoint_line a b hab
  let z := shiftTo c (productLine v 0)
  have hz (t : ℝ) : dist z (shiftTo c (productLine v t)) = |t| := by
    rw [shiftTo_isometry c |>.dist_eq,dist_productLine,zero_sub,abs_neg,hv,mul_one]
  have da : dist (productProjection d z) x ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d a) := by rw [ha]
      _ ≤ dist z a := productProjection_dist_le d z a
      _ = dist x y / 2 := by rw [← hl,hz,abs_neg,abs_of_nonneg (by positivity),hd]
  have db : dist (productProjection d z) y ≤ dist x y / 2 := by
    calc
      _ = dist (productProjection d z) (productProjection d b) := by rw [hb]
      _ ≤ dist z b := productProjection_dist_le d z b
      _ = dist x y / 2 := by rw [← hr,hz,abs_of_nonneg (by positivity),hd]
  have tri := dist_triangle x (productProjection d z) y
  rw [dist_comm x (productProjection d z)] at tri
  exact ⟨productProjection d z,by linarith only [da,db,tri],by linarith only [da,db,tri]⟩

/-- A fixed midpoint for each quotient endpoint pair. -/
noncomputable def surfaceMidpoint {d : ℕ} (x y : SurfaceHost I d) :=
  (exists_surface_midpoint x y).choose

/-- Both incident half-lengths of the chosen midpoint. -/
theorem surfaceMidpoint_dist {d : ℕ} (x y : SurfaceHost I d) :
    dist (surfaceMidpoint x y) x = dist x y / 2 ∧ dist (surfaceMidpoint x y) y = dist x y / 2 :=
  (exists_surface_midpoint x y).choose_spec

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameTangentAngle

/-! # Physical unit tangent angle and its Haar law in the frame coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix UpperHalfPlane
open scoped ComplexConjugate

/-- Squaring the circle parameter is onto, including the negative real direction. -/
theorem circle_square_surjective : Function.Surjective (fun w : Circle => w^2) := by
  intro w
  refine ⟨Circle.exp ((w : ℂ).arg / 2), ?_⟩
  change Circle.exp ((w : ℂ).arg / 2) ^ 2 = w
  rw [pow_two, ← Circle.exp_add, add_halves]
  apply Circle.coe_injective
  simpa using Complex.norm_mul_exp_arg_mul_I (w : ℂ)

/-- Passing from a spin frame to a physical direction preserves angular Haar probability. -/
theorem square_preserving : MeasurePreserving (fun w : Circle => w^2) Epoch.angularHaar Epoch.angularHaar := by
  have hH : Epoch.angularHaar.IsHaarMeasure := by unfold Epoch.angularHaar; infer_instance
  let p : Circle →* Circle := powMonoidHom 2
  have hp : Continuous p := continuous_id.pow 2
  have hH' := Measure.isHaarMeasure_map_of_isFiniteMeasure Epoch.angularHaar p hp circle_square_surjective
  have hP' := (Measure.isProbabilityMeasure_map_iff hp.measurable.aemeasurable).mpr
    (inferInstance : IsProbabilityMeasure Epoch.angularHaar)
  exact ⟨hp.measurable, Measure.isHaarMeasure_eq_of_isProbabilityMeasure
    (Epoch.angularHaar.map p) Epoch.angularHaar⟩

/-- Position and physical orientation have independent laws in the product frame chart. -/
theorem physicalAngle_preserving (l : ℕ) : MeasurePreserving
    (fun p : ℍ × Circle => (p.1,p.2^2)) ((positionLaw l).prod Epoch.angularHaar)
    ((positionLaw l).prod Epoch.angularHaar) := (MeasurePreserving.id _).prod square_preserving

private theorem denom_spin_frame (z : ℍ) (w : Circle) :
    denom ((z.toSL2R * spin w : SL) : GL (Fin 2) ℝ) I = ((w⁻¹ : Circle) : ℂ) / ↑(Real.sqrt z.im) := by
  have ha : (z.toSL2R * spin w) 1 0 = (1/Real.sqrt z.im) * -(w : ℂ).im := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 0 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  have hb : (z.toSL2R * spin w) 1 1 = (1/Real.sqrt z.im) * (w : ℂ).re := by
    change ((z.toSL2R : Mat) * (spin w : Mat)) 1 1 = _
    simp [spin, Matrix.mul_apply, Fin.sum_univ_two]
  rw [Circle.coe_inv_eq_conj]
  change (↑((z.toSL2R * spin w) 1 0) : ℂ) * Complex.I + ↑((z.toSL2R * spin w) 1 1) = _
  rw [ha,hb]
  apply Complex.ext <;>
    simp [div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re, Complex.mul_im, mul_comm]

/-- The differential of the Möbius action maps the reference unit horizontal tangent
at `I` to the Euclidean vector `z.im * w²`. Dividing by the local metric scale `z.im`
therefore gives the physical unit direction `w²`. -/
theorem derivative_spin_frame (z : ℍ) (w : Circle) :
    deriv (fun x : ℂ => (((z.toSL2R * spin w) • ofComplex x : ℍ) : ℂ)) (I : ℍ) =
      ↑z.im * (w : ℂ)^2 := by
  let g := (z.toSL2R * spin w : SL)
  have h := deriv_smul (g := (g : GL (Fin 2) ℝ)) (by simp) I
  change deriv (fun x : ℂ => (((g : GL (Fin 2) ℝ) • ofComplex x : ℍ) : ℂ)) (I : ℍ) = _
  rw [h, show (g : GL (Fin 2) ℝ).val.det = 1 from g.property]
  rw [denom_spin_frame, div_pow, Circle.coe_inv, inv_pow]
  have hs : (↑(Real.sqrt z.im) : ℂ)^2 = ↑z.im := by exact_mod_cast Real.sq_sqrt z.im_pos.le
  simp [hs, div_eq_mul_inv, mul_comm]

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverSurfaceMotionDegree

/-!
# Degree of the local isometry on the hyperbolic surfaces

The target lattice acts freely on every point of the hyperbolic plane. Thus
the fiber over a given surface point has one element for each right coset of
the conjugated source lattice in the target lattice. Combining this with
the Haar area calculation gives the exact stable covering degree of §5.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Hecke BorderVNP.Cover.Frame UpperHalfPlane

private theorem lattice_orbit_injective (d : ℕ) (y : ℍ) :
    Function.Injective (fun a : lattice (d+1) => (a : SL) • y) := by
  rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
  have hb : b⁻¹*a = 1 := eq_one_of_fix _ y (by
    rw [map_mul,map_inv,mul_smul]; change (gammaSL (d+1) b)⁻¹ • (gammaSL (d+1) a • y) = y
    rw [show gammaSL (d+1) a • y = gammaSL (d+1) b • y from he,inv_smul_smul])
  exact congrArg (fun v : gamma (d+1) => (gammaSL (d+1)).rangeRestrict v) ((eq_of_inv_mul_eq_one hb).symm)

/-- For positive base depth, each fiber of the surface map is parametrized by the
cosets of the conjugated lattice. -/
noncomputable def surfaceMotionFiber {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : ℍ) :
    Cosets ((movedLattice g (d+1+2*a)).subgroupOf (lattice (d+1))) ≃
      {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} := by
  let k := d+1+2*a
  let Γ := lattice (d+1)
  let T := (movedLattice g k).subgroupOf Γ
  let f (b : Γ) : {x // surfaceMotion hg (d+1) x = projectPoint (d+1) y} :=
    ⟨projectPoint k ((g⁻¹*(b : SL)) • y), by
      rw [surfaceMotion_project, mul_smul,smul_inv_smul]
      obtain ⟨v,hv⟩ := b.property
      exact Quotient.sound ((planeRel (d+1)).symm ⟨v,by rw [hv]⟩)⟩
  have he (b c : Γ) : f b = f c ↔ QuotientGroup.rightRel T b c := by
    rw [Subtype.ext_iff,QuotientGroup.rightRel_apply]
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k ((g⁻¹*(c : SL)) • y) ↔
      (c : SL)*(b : SL)⁻¹ ∈ movedLattice g k
    constructor
    · intro hbc
      obtain ⟨u,hu⟩ := Quotient.exact hbc
      let v : Γ := ⟨g*gammaSL k u*g⁻¹,conjugate_lattice hg (d+1) ⟨u,rfl⟩⟩
      have eq : v*b = c := lattice_orbit_injective d y (by
        have e := congrArg (fun z : ℍ => g • z) hu
        change ((g*gammaSL k u*g⁻¹)*(b : SL)) • y = (c : SL) • y
        simpa [mul_smul] using e)
      refine ⟨gammaSL k u,⟨u,rfl⟩,?_⟩
      change (v : SL) = (c : SL)*(b : SL)⁻¹
      rw [← eq,Subgroup.coe_mul,mul_inv_cancel_right]
    · rintro ⟨_,⟨u,rfl⟩,hu⟩
      change g * gammaSL k u * g⁻¹ = (c : SL)*(b : SL)⁻¹ at hu
      apply Quotient.sound
      refine ⟨u,?_⟩
      have eq : gammaSL k u * (g⁻¹*(b : SL)) = g⁻¹*(c : SL) := by
        calc
          _ = g⁻¹ * (g * gammaSL k u * g⁻¹) * (b : SL) := by group
          _ = _ := by rw [hu]; group
      exact (mul_smul _ _ _).symm.trans (congrArg (fun m : SL => m • y) eq)
  let F : Cosets T → _ := Quotient.lift f fun b c h => (he b c).mpr h
  apply Equiv.ofBijective F
  constructor
  · rintro ⟨b⟩ ⟨c⟩ e
    exact Quotient.sound ((he b c).mp e)
  · rintro ⟨⟨w⟩, hw⟩
    obtain ⟨u,hu⟩ := Quotient.exact hw.symm
    let b : Γ := (gammaSL (d+1)).rangeRestrict u
    refine ⟨coset T b,Subtype.ext ?_⟩
    change projectPoint k ((g⁻¹*(b : SL)) • y) = projectPoint k w
    rw [mul_smul,show (b : SL) • y = g • w from hu,inv_smul_smul]

/-- Exact fiber cardinality of the paper's hyperbolic surface covering map, uniform
over every target point at stable depth. -/
theorem surfaceMotion_card {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) (y : Surface (d+2)) :
    Nat.card {x // surfaceMotion hg (d+2) x = y} = (7^3)^(2*a) := by
  rcases y with ⟨y⟩
  let e := surfaceMotionFiber hg (d+1) y
  exact (Nat.card_congr (e.symm.trans (QuotientGroup.quotientRightRelEquivQuotientLeftRel _))).trans
    (movedLattice_index_eq hg d)

end Cover

end BorderVNP
end Computability
end OAI

end
