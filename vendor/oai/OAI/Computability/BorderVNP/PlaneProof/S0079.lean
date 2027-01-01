module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0072
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.VPVNP.RAMTapeMapWord
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.VPVNP.LiveHeaderBits

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamBurstCallbackSetup

/-! # Staging a private-call burst from architectural registers

The setup reads the chosen address and length registers without changing either one.
They may be the same register. It initializes the guesser's width template from the
timestamp, reuses the existing sorter buffer in place and passes the public cap directly
to the range guard. The previous burst cursor and other bounded scratch may be dirty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstCallbackSetup

open VPVNP BurstRAM RAMTape

variable {r w H : ℕ}

/-- Architectural sources, common emitter, entry guard and length decoder scratch. -/
inductive Port (r : ℕ)
  | reg (i : Fin r)
  | stamp | maxBurst
  | step (p : TeamBurstProbeStep.Port)
  | guard (p : TeamBurstGuard.Port)
  | high
  deriving DecidableEq, Fintype

private abbrev word (k : TeamProbeEmit.Operand) : Port r := .step (TeamBurstProbeStep.word k)

private abbrev tmp : Port r := .step (.probe .temp)

/-- The guard shares the probe address, the public cap, the countdown and private input. -/
def entryPorts : TeamBurstEntry.Port → Port r
  | .guard .address => word .address
  | .guard .cap => .maxBurst
  | .guard p => .guard p
  | .marks => .step .marks
  | .high => .high
  | .privateInput => .step .privateInput

/-- The entry submachine has distinct physical ports after mounting it in the callback. -/
theorem entryPorts_injective : Function.Injective (entryPorts (r := r)) := by
  intro i j h
  cases i <;> cases j <;> first
    | (rename_i p q; cases p <;> cases q <;> simp_all [entryPorts])
    | (rename_i p; cases p <;> simp_all [entryPorts])
    | simp_all [entryPorts]

/-- Exactly the reused stack locations erased before staging the burst. -/
def overwritten : List (Port r) :=
  [word .address, word .tick, word .before, word .after, tmp, .step .width, .step .saved,
   .step .marks, .step .privateReverse, .step .privateInput, .high, .guard .length,
   .guard .addressCopy, .guard .lengthCopy, .guard .capCopy, .guard .temp, .guard .flag]

/-- Physical precondition at a private-call opcode. Old word scratch may hold any word. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (addr len : Fin r) (a q tick cap : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (s : Stacks (Port r)) : Prop where
  /-- Current address register selected by the opcode. -/
  address : s (.reg addr) = wordBits a
  /-- Current length register selected by the opcode. -/
  length : s (.reg len) = wordBits q
  /-- First probe time supplied by the charging routine. -/
  time : s .stamp = wordBits tick
  /-- Public cap retained throughout the callback. -/
  capWord : s .maxBurst = wordBits cap
  /-- All discarded words and work stacks fit within the logical word width. -/
  short : ∀ i ∈ overwritten, (s i).length ≤ w
  /-- Widened emitter work registers from previous probes. -/
  lifted : ∀ i, (s (.step (.probe (.lifted i)))).length ≤ w+1
  /-- Already emitted physical slots in the sorter. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ Port.step ∘ TeamBurstProbeStep.Port.probe ∘ TeamProbeEmit.Port.buffer)
  /-- Reused physical record fields fit the sorter width. -/
  fields : ∀ j, (s (.step (.probe (.buffer (.field j))))).length ≤ w+1

/-- Precise post-setup bank, including the new guesses' width template. -/
def prepared (addr len : Fin r) (s : Stacks (Port r)) : Stacks (Port r)
  | .step (.probe (.operand .address)) => s (.reg addr)
  | .step (.probe (.operand .tick)) => s .stamp
  | .step (.probe (.operand _)) | .step (.probe .temp) => []
  | .step .width => List.replicate (s .stamp).length true
  | .step .saved | .step .marks | .step .privateReverse | .step .privateInput | .high => []
  | .guard .length => s (.reg len)
  | .guard .addressCopy | .guard .lengthCopy | .guard .capCopy | .guard .temp | .guard .flag => []
  | p => s p

/-- Fixed finite table for staging two source registers and the first timestamp. -/
def program (addr len : Fin r) : FiniteRoutine (Port r) :=
  ((((SliceArithmetic.CallClear.cleanup overwritten).followedBy
    (SuccessorFields.prependCopy (.reg addr) (word .address) tmp)).followedBy
    (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp)).followedBy
    (SuccessorFields.prependCopy .stamp (word .tick) tmp)).followedBy
    (WordCopy.mapWord tmp (.step .width) (fun _ => true) .stamp)

variable {hw : 2 ≤ w+1} {a q tick cap : Word w}
variable {rs : List (RAMSerialization.WordRecord (w+1))} {s : Stacks (Port r)}

/-- The physical setup cost is independent of the requested length and the public cap. -/
theorem runs (addr len : Fin r) (h : Ready hw H addr len a q tick cap rs s) :
    ∃ n ≤ 60*(w+1), (program addr len).Runs n s (prepared addr len s) := by
  let clean := SliceArithmetic.CallClear.erased overwritten s
  obtain ⟨t,ht,clear⟩ := SliceArithmetic.CallClear.cleanup_runs overwritten s w h.short
  let copy (i j : Port r) (u : Stacks (Port r)) := Function.update u j (u i)
  let x := copy (.reg addr) (word .address) clean
  let y := copy (.reg len) (.guard .length) x
  let z := copy .stamp (word .tick) y
  have c1 := SuccessorFields.prependCopy_runs (.reg addr) (word .address) tmp (by simp)
    (by simp) (by simp) clean (by rfl)
  have c2 := SuccessorFields.prependCopy_runs (.reg len) (.guard .length) tmp (by simp)
    (by simp) (by simp) x (by rfl)
  have c3 := SuccessorFields.prependCopy_runs (.stamp : Port r) (word .tick) tmp (by simp)
    (by simp) (by simp) y (by rfl)
  have c4 := WordCopy.mapWord_run tmp (.step .width) (fun _ => true)
    (src := (Port.stamp : Port r)) (by simp) (by simp) (by simp) z (by rfl)
  have c1' : (SuccessorFields.prependCopy (.reg addr) (word .address) tmp).Runs (5*w+2) clean x := by
    simpa only [show clean (word .address) = [] from rfl, List.append_nil,
      show (clean (.reg addr)).length = w from (congrArg List.length h.address).trans (length_wordBits a)] using c1
  have c2' : (SuccessorFields.prependCopy (.reg len) (.guard .length) tmp).Runs (5*w+2) x y := by
    simpa only [show x (.guard .length) = [] from rfl, List.append_nil,
      show (x (.reg len)).length = w from (congrArg List.length h.length).trans (length_wordBits q)] using c2
  have c3' : (SuccessorFields.prependCopy .stamp (word .tick) tmp).Runs (5*w+2) y z := by
    simpa only [show y (word .tick) = [] from rfl, List.append_nil,
      show (y .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] using c3
  have eq : Function.update z (.step .width) (List.replicate (z .stamp).length true) =
      prepared addr len s := by
    funext i
    cases i with
    | reg | stamp | maxBurst | high => rfl
    | guard k => cases k <;> rfl
    | step k =>
      cases k with
      | probe p =>
        cases p with
        | operand i => cases i <;> rfl
        | lifted | buffer | temp => rfl
      | _ => rfl
  rw [List.map_const', List.reverse_replicate, show z (.step .width) = [] from rfl,
    List.append_nil, eq, show (z .stamp).length = w from (congrArg List.length h.time).trans (length_wordBits tick)] at c4
  change t ≤ 17*(w+1)+1 at ht
  exact ⟨_, by omega, (((clear.followedBy c1').followedBy c2').followedBy c3').followedBy c4⟩

/-- The finite entry guard sees the same address as the burst probe and a clean countdown. -/
theorem entry_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstEntry.Ready a q cap (prepared addr len s ∘ entryPorts) :=
  ⟨⟨h.address,h.length,h.capWord,rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- Before the entry table installs the countdown, the loop is ready with zero markers. -/
theorem loop_ready {addr len : Fin r} (h : Ready hw H addr len a q tick cap rs s) :
    TeamBurstProbe.LoopReady hw H a tick rs [] 0 (prepared addr len s ∘ Port.step) :=
  ⟨⟨h.address,h.time,rfl,rfl,rfl,rfl,h.lifted,h.buffer,h.fields⟩,rfl,
    by change List.replicate (s .stamp).length true = _; rw [h.time, length_wordBits],rfl,rfl⟩

end TeamBurstCallbackSetup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockStartupLayout

/-!
# Wiring the successor decoder directly into the local processor

Register words land on the architectural ISA register stacks and the last
word lands on clock register two. Status, PC, scratch and unread incident
data have their own ports beside the existing local clock bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Startup

open VPVNP RAMTape BurstRAM TeamTapeHandoff

variable {p r k w : ℕ}

/-- Physical startup stacks beside the architecture and meter. -/
inductive Port (r k : ℕ) where
  | wire | width | tmp | tag | pc | clock (u : TeamLocalClock.Port r k)
  deriving DecidableEq, Fintype

/-- The first word is the PC, the middle words are ISA registers and the last is elapsed time. -/
def fieldPort : Fin (r + 2) → Port r k :=
  Fin.cons .pc (Fin.snoc (fun i => .clock (.isa (.reg i))) (.clock (.meter (.reg 2))))

/-- Installation of the canonical frame decoder at the startup bank. -/
def codecPorts : Codec.Port r → Port r k
  | .field i => fieldPort i
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag

private def sourcePort : Port r k → Codec.Port r
  | .clock (.isa (.reg i)) => .field i.castSucc.succ
  | .clock (.meter (.reg _)) => .field (Fin.last r).succ
  | .pc => .field 0
  | .wire => .wire
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .clock _ => .tmp

theorem codecPorts_injective : Function.Injective (@codecPorts r k) := by
  apply Function.LeftInverse.injective (g := sourcePort)
  intro a
  cases a with
  | field i =>
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp only [codecPorts, fieldPort, Fin.cons_succ, Fin.snoc_last, Fin.snoc_castSucc,
          sourcePort]
  | _ => rfl

/-- Architectural register values recovered from a canonical incoming frame. -/
def registers : Frame w r → Fin r → Word w
  | .live _ regs _ => regs
  | .accepted _ => fun _ => 0

private def pcWord : Frame w r → Word w
  | .live pc _ _ => pc
  | .accepted _ => 0

private theorem words_eq (f : Frame w r) :
    f.words = List.ofFn (Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed)) := by
  rw [List.ofFn_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  rw [List.ofFn_succ']
  cases f <;> simp [Frame.words, Frame.elapsed, registers, pcWord, List.concat_eq_append,
    List.ofFn_const]

private theorem field_word (f : Frame w r) (i : Fin (r + 2)) :
    Codec.fields f i =
      wordBits ((Fin.cons (pcWord f) (Fin.snoc (registers f) f.elapsed) :
        Fin (r + 2) → Word w) i) := by
  unfold Codec.fields
  congr 1
  simp only [List.get_eq_getElem, Fin.val_cast, words_eq f, List.getElem_ofFn]

/-- Bank after a decoded frame has been installed, with the public local block and global count. -/
def decoded (pub : Fin k → Word w) (f : Frame w r) (H global max : Word w)
    (suffix : List Bool) : Stacks (Port r k)
  | .wire => suffix
  | .width => List.replicate w true
  | .tag => [f.halted]
  | .pc => wordBits (pcWord f)
  | .tmp => []
  | .clock (.isa u) => ISA.bank pub 0 (registers f) [] u
  | .clock (.meter u) => ISA.bank Fin.elim0 0 (chargeRegisters H global f.elapsed 0) [] u
  | .clock .stamp | .clock .copyScratch => []
  | .clock .maxBurst => wordBits max

/-- The entry stack bank contains raw incident bits, public initialization words and
empty decoder destinations. It depends only on the raw message and public parameters. -/
noncomputable def input (pub : Fin k → Word w) (H limit max : Word w) (raw : List Bool) :
    Stacks (Port r k) :=
  installStacks codecPorts (decoded pub (.accepted 0) H limit max []) (Codec.incoming r w raw)

theorem decoded_codec (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Codec.Port r) :
    decoded pub f H g max suffix (codecPorts u) = Codec.bank f suffix u := by
  cases u with
  | field i =>
    change decoded pub f H g max suffix (fieldPort i) = Codec.fields f i
    rw [field_word]
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · refine Fin.lastCases ?_ (fun x => ?_) j <;>
        simp [fieldPort, decoded, ISA.bank, chargeRegisters]
  | _ => rfl

private theorem decoded_outside (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) (u : Port r k) (outside : ∀ v, codecPorts v ≠ u) :
    decoded pub f H g max suffix u = decoded pub (.accepted 0) H g max [] u := by
  cases u with
  | wire => exact (outside .wire rfl).elim
  | width => exact (outside .width rfl).elim
  | tmp => exact (outside .tmp rfl).elim
  | tag => exact (outside .tag rfl).elim
  | pc => exact (outside (.field 0) rfl).elim
  | clock u =>
    cases u with
    | isa u =>
      cases u with
      | reg i =>
        apply False.elim (outside (.field i.castSucc.succ) ?_)
        simp [codecPorts, fieldPort]
      | _ => rfl
    | meter u =>
      cases u with
      | reg i =>
        have h : i ≠ 2 := by
          rintro rfl
          apply outside (.field (Fin.last r).succ)
          simp [codecPorts, fieldPort]
        fin_cases i <;> first | rfl | contradiction
      | _ => rfl
    | _ => rfl

/-- Frame decoding installs real register and clock words into their final physical ports. -/
theorem decoded_install (pub : Fin k → Word w) (f : Frame w r) (H g max : Word w)
    (suffix : List Bool) :
    installStacks codecPorts (input pub H g max (f.bits ++ suffix)) (Codec.bank f suffix) =
      decoded pub f H g max suffix := by
  apply installStacks_frame codecPorts_injective (decoded_codec pub f H g max suffix)
  intro u hu
  exact (decoded_outside pub f H g max suffix u hu).trans (installStacks_outside _ _ hu).symm

/-- A live frame gives exactly the bank expected by the local clock dispatcher. -/
theorem decoded_clock (pub : Fin k → Word w) (pc : Fin p) (z elapsed : Word w)
    (regs : Fin r → Word w) (H g max : Word w) (suffix : List Bool) (u : TeamLocalClock.Port r k) :
    decoded pub (.live z regs elapsed) H g max suffix (.clock u) =
      TeamLocalClock.bank pub ⟨pc, regs⟩ H g elapsed max u := by
  cases u <;> rfl

/-- Updating the clock bank leaves the instruction fields and unread link suffix in place. -/
theorem meter_install (pub : Fin k → Word w) (f : Frame w r) (H g g' max : Word w)
    (suffix : List Bool) :
    installStacks (Port.clock ∘ TeamLocalClock.Port.meter) (decoded pub f H g max suffix)
      (ISA.bank Fin.elim0 0 (chargeRegisters H g' f.elapsed 0) []) =
      decoded pub f H g' max suffix := by
  apply installStacks_frame (fun _ _ h => TeamLocalClock.Port.meter.inj (Port.clock.inj h))
  · intro u; rfl
  · intro u hu
    cases u with
    | clock u =>
      cases u with
      | meter v => exact (hu v rfl).elim
      | _ => rfl
    | _ => rfl

end TeamLocalClock.Startup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISALink

/-!
# Instruction fetching in linked evaluator fragments

A fragment occupies a half-open interval of the fixed instruction table.
Its final label can be the next fragment's entry or the enclosing loop test.
The decoder preserves the runtime word bank and chronological events.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w p : ℕ}

/-- Interpret one fixed ordinary/signed opcode row at the current machine state. -/
def fetchLine (row : Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  match row.2 with
  | .native => if TeamOpcode.enabled row.1 s then
      TeamOpcode.nativeAction ((row.1.resize w).runLogged pub s.logged) else .reject
  | .sign b next => .localStep {s with pc := next} (if b then .minus else .plus)
  | .call j a l next => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
  | .callReg idReg a l next =>
    match TeamOpcodeSelect.select 8 (s.reg idReg).val with
    | some j => .call (s.reg a) (s.reg l).val (macros j) {s with pc := next}
    | none => .reject

/-- Interpret an indexed table without changing the runtime instruction semantics. -/
def fetch (rows : Fin p → Line p) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w p 64) : TeamRAM.Instr w (TeamOpcode.State w p 64) :=
  fetchLine (rows s.pc) pub macros s

/-- Fetch of the assembled table uses the standard signed team dispatcher. -/
theorem fetch_row (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : TeamOpcode.State w (c.slots+1) 64) :
    fetch c.row pub macros s = c.program.fetch pub macros s := by
  cases h : (c.row s.pc).2 <;> simp [fetch, fetchLine, Code.program, TeamOpcode.Program.fetch, h]
  all_goals first | rfl | (split <;> rename_i he <;> simp [he])

/-- Install a fixed continuation on every successful transition of a primitive
statement. No chronological memory event or private choice changes. -/
def resume (pc : Fin p) : TeamRAM.Instr w (Bank w) → TeamRAM.Instr w (TeamOpcode.State w p 64)
  | .accept => .accept
  | .reject => .reject
  | .localStep next b => .localStep ⟨pc, next⟩ b
  | .choose f => .choose fun b ↦ ⟨pc, f b⟩
  | .load a f => .load a fun v ↦ ⟨pc, f v⟩
  | .store a v s => .store a v ⟨pc, s⟩
  | .call a q run s => .call a q run ⟨pc, s⟩

/-- Installing the next PC preserves the requested memory operation. -/
theorem resume_action (pc : Fin p) (i : TeamRAM.Instr w (Bank w)) :
    (resume pc i).action = i.action := by cases i <;> rfl

/-- A resumed opcode carries exactly the same new bank and path sign. -/
theorem resume_advance (pc : Fin p) (i : TeamRAM.Instr w (Bank w))
    (bits : List Bool) (vs : List (Word w)) :
    (resume pc i).advance bits vs = (i.advance bits vs).map fun (s,b) ↦ (⟨pc,s⟩,b) := by
  cases i <;> cases bits <;> cases vs <;>
    simp [resume, TeamRAM.Instr.advance]
  all_goals first | rename_i tail; cases tail <;> rfl | split <;> simp_all [Function.comp_def]


/-- Fetching a primitive row gives its word operation with the linked continuation. -/
theorem fetch_atom (label : ℕ → Fin p) (pc start finish : ℕ) (c : Code)
    (hc : c.isAtom = true) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetchLine (c.emit label pc start finish) pub macros ⟨label pc,s⟩ =
      resume (label finish) (c.atom pub macros s) := by
  cases c <;> try contradiction
  case binary op d x y =>
    cases op <;> by_cases hz : s y = 0 <;>
      simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
        TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
        TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
        LogConfig.denote, resume, hz]
  all_goals
    simp [Code.emit, Code.atom, fetchLine, TeamOpcode.enabled, TeamOpcode.permitted,
      TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.nextLog, Instr.run,
      TeamOpcode.State.logged, TeamOpcode.nativeAction, CallAction.mapState, Config.put,
      LogConfig.denote, resume]

/-- The equality test changes only the program counter. -/
theorem fetch_jumpEq (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpEq x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x = s y then a else b, s⟩ .plus := by
  rfl

/-- The unsigned less-than test changes only the program counter. -/
theorem fetch_jumpLt (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) (x y : Reg) :
    fetchLine (.jumpLt x y a b, .native) pub macros ⟨pc,s⟩ =
      .localStep ⟨if s x < s y then a else b, s⟩ .plus := by
  rfl

/-- A guess chooses one of two fixed destinations, preserving the registers. -/
theorem fetch_choose (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (pc a b : Fin p) (s : Bank w) :
    fetchLine (.choose a b, .native) pub macros ⟨pc,s⟩ =
      .choose fun v ↦ ⟨if v then a else b, s⟩ := by rfl

/-- All fetched rows in the fragment's interval are the fixed rows emitted
for this fragment, including the jump to its enclosing continuation. -/
def Contains (rows : Fin p → Line p) (label : ℕ → Fin p) (start finish : ℕ) (c : Code) : Prop :=
  ∀ i, start ≤ i → i < start+c.slots → rows (label i) = c.emit label i start finish

private theorem NativePrefix.jump {S : Type*} {P : S → TeamRAM.Instr w S} {s m q es z mz}
    (hp : P s = .localStep q .plus) (tail : NativePrefix P q m es z mz) :
    NativePrefix P s m (tick w :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

private theorem NativePrefix.guess {S : Type*} {P : S → TeamRAM.Instr w S} {s m f es z mz} (b : Bool)
    (hp : P s = .choose f) (tail : NativePrefix P (f b) m es z mz) :
    NativePrefix P s m (choiceTick w b :: es) z mz :=
  .cons (by rw [hp]; rfl) (by rw [hp]; rfl) tail

/-- The true branch occupies the interval immediately after its test. -/
theorem Contains.forkLeft {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → i < start+1+a.slots →
      c.emit label i start finish = a.emit label i (start+1) finish) :
    Contains rows label (start+1) finish a := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hhi)

/-- The false branch follows the test and the entire true branch. -/
theorem Contains.forkRight {rows : Fin p → Line p} {label : ℕ → Fin p}
    {c a b : Code} {start finish : ℕ} (hc : Contains rows label start finish c)
    (size : c.slots = 1 + a.slots + b.slots)
    (emit : ∀ i, start < i → start+1+a.slots ≤ i →
      c.emit label i start finish = b.emit label i (start+1+a.slots) finish) :
    Contains rows label (start+1+a.slots) finish b := by
  intro i hlo hhi
  exact (hc i (by omega) (by omega)).trans (emit i (by omega) hlo)

/-- Fetch the entry of a fragment from the containing table. -/
theorem fetch_entry {rows : Fin p → Line p} {label : ℕ → Fin p} {start finish : ℕ}
    {c : Code} (hc : Contains rows label start finish c) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) :
    fetch rows pub macros ⟨label start,s⟩ =
      fetchLine (c.emit label start start finish) pub macros ⟨label start,s⟩ := by
  exact congrArg (fun l ↦ fetchLine l pub macros ⟨label start,s⟩)
    (hc start le_rfl (Nat.lt_add_of_pos_right c.slots_pos))

/-- Every normal structured execution is the actual word-ISA path in any
instruction table that contains the fragment at the given interval. -/
theorem Runs.nativePrefix {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt)
    (rows : Fin p → Line p) (label : ℕ → Fin p) {start finish : ℕ}
    (hc : Contains rows label start finish c) :
    NativePrefix (fetch rows pub macros) ⟨label start,s⟩ m es ⟨label finish,t⟩ mt := by
  induction run generalizing start finish with
  | @atom c s m a s' sign bits atomic action advance =>
    have hf := (fetch_entry hc pub macros s).trans
      (fetch_atom label start start finish c atomic pub macros s)
    exact .cons (by rw [hf, resume_action, action])
      (by rw [hf, resume_advance, advance]; rfl) (.nil ..)
  | @seq a b s m es s' m' fs t mt first second ih₁ ih₂ =>
    have left : Contains rows label start (start+a.slots) a := by
      intro i hi hj
      rw [hc i hi (by simp only [Code.slots]; omega)]
      simp [Code.emit, hj]
    have right : Contains rows label (start+a.slots) finish b := by
      intro i hi hj
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp [Code.emit, not_lt.mpr hi]
    exact (ih₁ left).append (ih₂ right)
  | @ifEq x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpEq pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x = s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @ifLt x y a b s m es t mt branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_jumpLt pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s x y)
    by_cases hbit : s x < s y
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hbit, ite_true] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_true] using hf
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp only [hbit, ite_false] at ih
      apply NativePrefix.jump _ (ih child)
      simpa only [hbit, ite_false] using hf
  | @choose a b s m es t mt bit branch ih =>
    have hf := (fetch_entry hc pub macros s).trans (by
      simp only [Code.emit, ite_true]
      exact fetch_choose pub macros (label start) (label (start+1)) (label (start+1+a.slots)) s)
    by_cases hb : bit = true
    · have child := hc.forkLeft (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_left (hi)])
      simp only [hb, ite_true] at ih
      apply NativePrefix.guess bit hf
      simpa only [hb, ite_true] using ih child
    · have child := hc.forkRight (a := a) (b := b) rfl (fun i hlo hi ↦ by
        simp only [Code.emit, ite_eq_right (Nat.ne_of_gt hlo), ite_eq_right (not_lt.mpr hi)])
      simp [hb] at ih
      apply NativePrefix.guess bit hf
      simpa [hb] using ih child
  | @whileDone x y body s m h =>
    have hf := fetch_entry hc pub macros s
    apply NativePrefix.jump _ (.nil ..)
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_right h] using hf
  | @whileStep x y body s m es s' m' fs t mt guard first loop ih₁ ih₂ =>
    have child : Contains rows label (start+1) start body := by
      intro i hlo hhi
      rw [hc i (by omega) (by simp only [Code.slots]; omega)]
      simp only [Code.emit, ite_eq_right (by omega : i ≠ start)]
    apply NativePrefix.jump _ ((ih₁ child).append (ih₂ hc))
    simpa only [Code.emit, ite_true, fetch_jumpLt, ite_eq_left guard] using fetch_entry hc pub macros s

/-- Closing the emitted top-level table at its accepting continuation gives
exactly the events and private choices of the structured execution. -/
theorem Runs.execute {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) :
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es := by
  let lab (i : ℕ) : Fin (c.slots+1) := ⟨min i c.slots, by omega⟩
  have hc : Contains c.row lab 0 c.slots c := by
    intro i _ hi
    have hlt : i < c.slots := by omega
    simp [lab, Code.row, min_eq_left hlt.le, hlt]
  have pref := run.nativePrefix c.row lab hc
  rw [show fetch c.row pub macros = c.program.fetch pub macros by funext q; exact fetch_row c pub macros q] at pref
  have atZero : lab 0 = 0 := Fin.ext (by simp [lab])
  have atLast : lab c.slots = Fin.last c.slots := Fin.ext (by simp [lab])
  rw [atZero, atLast] at pref
  exact pref.execute (c.fetch_finish pub macros t)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISADeterministic

/-! # Unique execution of deterministic structured instruction fragments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- These fragments contain neither a private call nor a branch guess. -/
def Code.deterministic : Code → Bool
  | .choose .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b => a.deterministic && b.deterministic
  | .whileLt _ _ a => a.deterministic
  | _ => true

private theorem deterministic_atom_bits {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (h : c.deterministic = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) : bs = [] := by
  by_contra hn
  obtain ⟨b,bs,rfl⟩ := List.exists_cons_of_ne_nil hn
  cases c <;> simp [Code.atom, TeamRAM.Instr.advance, Code.deterministic] at h ha
  case binary op dst x y =>
    by_cases hz : (op = .div ∨ op = .mod) ∧ s y = 0 <;> simp [hz] at ha

/-- The full event trace and both return values of deterministic assembly are unique.
The claim includes loops whose bounds are held in registers. -/
theorem Runs.unique_of_deterministic {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.deterministic = true)
    {fs u mu} (r' : Runs pub macros c s m fs u mu) : es = fs ∧ t = u ∧ mt = mu := by
  induction r generalizing fs u mu with
  | @atom c s m a t z bs atomic action advance =>
    cases r' with
    | @atom _ _ _ a' t' z' bs' _ action' advance' =>
      have he := Option.some.inj (action.symm.trans action')
      subst a'
      have hb := deterministic_atom_bits hc advance
      have hb' := deterministic_atom_bits hc advance'
      subst bs
      subst bs'
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (advance.symm.trans advance'))
      exact ⟨rfl,rfl,rfl⟩
    | _ => contradiction
  | seq first second ih₁ ih₂ =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | seq a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hd a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ he b
      exact ⟨rfl,rfl,rfl⟩
  | ifEq branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifEq other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | ifLt branch ih =>
    obtain ⟨hd,he⟩ := Bool.and_eq_true_iff.mp hc
    cases r' with
    | atom ha _ _ => cases ha
    | ifLt other =>
      obtain ⟨rfl,rfl,rfl⟩ := ih (by split <;> assumption) other
      exact ⟨rfl,rfl,rfl⟩
  | choose => contradiction
  | whileDone guard =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => exact ⟨rfl,rfl,rfl⟩
    | whileStep => contradiction
  | whileStep guard first next ih₁ ih₂ =>
    cases r' with
    | atom ha _ _ => cases ha
    | whileDone => contradiction
    | whileStep _ a b =>
      obtain ⟨rfl,rfl,rfl⟩ := ih₁ hc a
      obtain ⟨rfl,rfl,rfl⟩ := ih₂ hc b
      exact ⟨rfl,rfl,rfl⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMAdvice

/-!
# Semantics of the three-word gate records

A gate appended at the next fresh address preserves all preceding inputs and
wires. The initial memory may carry unrelated data outside the valuation bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BooleanTranscript VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w u v : ℕ}

/-- Word encoding of a bit on the external RAM. -/
def wordBit (w : ℕ) (b : Bool) : Word w := Fin.ofNat _ b.toNat

/-- A canonical bit has its own natural representative at every positive width. -/
theorem wordBit_val (hw : 1 < 2^w) (b : Bool) : (wordBit w b).val = b.toNat := by
  cases b <;> simp [wordBit, Nat.mod_eq_of_lt hw]

/-- The raw word arithmetic executed by one row. -/
def Row.value (r : Row) (m : Memory w) : Word w :=
  BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (m r.left) (m r.right)) (wordBit w r.invert)

private theorem bit_ops (hw : 1 < 2^w) (x y z : Bool) :
    BinaryOp.bitXor.eval (BinaryOp.bitAnd.eval (wordBit w x) (wordBit w y)) (wordBit w z) =
      wordBit w (Bool.xor (x && y) z) := by
  cases x <;> cases y <;> cases z <;>
    simp [BinaryOp.eval, wordBit, Nat.mod_eq_of_lt hw]

/-- The input and already materialized gate registers agree with the designated valuation. -/
def Knows {k : ℕ} (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (g : Fin k → Bool) (m : Memory w) : Prop :=
  ∀ r : Ref Bool (Fin u ⊕ Fin v) k,
    m (address base r) = wordBit w (r.read id (Sum.elim x y) g)

/-- All possible sources for a gate precede its destination. -/
theorem address_lt {k : ℕ} (base : ℕ) (r : Ref Bool (Fin u ⊕ Fin v) k) :
    address base r < gateBase base u v + k := by
  cases r with
  | const b => cases b <;> simp [address, gateBase] <;> omega
  | var i => cases i <;> simp [address, gateBase] <;> omega
  | gate i => simp [address]

/-- Evaluating two loads and the Boolean word operations computes the specified gate. -/
theorem gateRow_value {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    (gateRow base r).value m = wordBit w (r.eval (Sum.elim x y) g) := by
  cases r with
  | and a b =>
    simp only [gateRow, Row.value, h a, h b, bit_ops hw, Bool.xor_false, Gate.eval]
  | not a =>
    simp only [gateRow, Row.value, h a, bit_ops hw, Bool.and_self, Bool.xor_true, Gate.eval]

/-- Writing the new gate bit extends the semantic invariant to its snoc. -/
theorem knows_snoc {k base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {g : Fin k → Bool} {m : Memory w} (h : Knows base x y g m) (r : Gate (Fin u ⊕ Fin v) k) :
    Knows base x y (Fin.snoc g (r.eval (Sum.elim x y) g))
      (Function.update m (gateBase base u v + k) ((gateRow base r).value m)) := by
  intro source
  cases source with
  | const b =>
    have hne : base + b.toNat ≠ gateBase base u v + k := (address_lt base (.const b : Ref Bool (Fin u ⊕ Fin v) k)).ne
    rw [address, Function.update_of_ne hne]
    exact h (.const b)
  | var i =>
    cases i with
    | inl i =>
      have hne : base + 2 + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inl i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inl i))
    | inr i =>
      have hne : base + 2 + u + i.val ≠ gateBase base u v + k :=
        (address_lt base (.var (.inr i) : Ref Bool (Fin u ⊕ Fin v) k)).ne
      rw [address, Function.update_of_ne hne]
      exact h (.var (.inr i))
  | gate i =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [address, Ref.read, gateRow_value hw h]
    · have hne : gateBase base u v + j.val ≠ gateBase base u v + k := by omega
      simp only [address, Fin.val_castSucc, Ref.read, Fin.snoc_castSucc, Function.update_of_ne hne]
      exact h (.gate j)

/-- Gate evaluation in physical memory, in increasing gate order. -/
def executeGates (base : ℕ) (m : Memory w) : {k : ℕ} → Program (Fin u ⊕ Fin v) k → Memory w
  | _, .nil => m
  | k+1, .snoc p r =>
    let prev := executeGates base m p
    Function.update prev (gateBase base u v + k) ((gateRow base r).value prev)

/-- At the end of the row scan the designated output is its Boolean circuit value. -/
theorem executeGates_correct {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (p : Program (Fin u ⊕ Fin v) k) :
    Knows base x y (p.run (Sum.elim x y)) (executeGates base m p) := by
  induction p with
  | nil => exact h
  | snoc p r ih => exact knows_snoc hw ih r

/-- Word-level projection to the verifier's final bit after shared-gate evaluation. -/
theorem read_output {base : ℕ} (hw : 1 < 2^w) {x : Fin u → Bool} {y : Fin v → Bool}
    {m : Memory w} (h : Knows base x y Fin.elim0 m) {k : ℕ} (c : Circuit (Fin u ⊕ Fin v) k) :
    executeGates base m c.program (address base c.output) = wordBit w (c.eval (Sum.elim x y)) :=
  executeGates_correct hw h c.program c.output

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABlockAppend

/-! # Joining nonempty instruction blocks

Splitting a block at an interior boundary preserves its instruction count and
the full event trace, register bank and memory of each successful execution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Normal execution of a sequence splits at the state reached by the first statement. -/
theorem Runs.seq_iff {a b : Code} {s m es t mt} :
    Runs pub macros (.seq a b) s m es t mt ↔
      ∃ u mu fs gs, es = fs ++ gs ∧ Runs pub macros a s m fs u mu ∧
        Runs pub macros b u mu gs t mt := by
  constructor
  · intro run
    cases run with
    | atom ha _ _ => cases ha
    | seq first second => exact ⟨_, _, _, _, rfl, first, second⟩
  · rintro ⟨_, _, _, _, rfl, first, second⟩
    exact first.seq second

private theorem seq_assoc {a b c : Code} {s m es t mt} :
    Runs pub macros (.seq a (.seq b c)) s m es t mt ↔
      Runs pub macros (.seq (.seq a b) c) s m es t mt := by
  constructor
  · intro run
    obtain ⟨_, _, _, _, rfl, first, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, mid, last⟩ := Runs.seq_iff.mp tail
    simpa only [List.append_assoc] using (first.seq mid).seq last
  · intro run
    obtain ⟨_, _, _, _, rfl, head, last⟩ := Runs.seq_iff.mp run
    obtain ⟨_, _, _, _, rfl, first, mid⟩ := Runs.seq_iff.mp head
    simpa only [List.append_assoc] using first.seq (mid.seq last)

/-- Running concatenated nonempty blocks is equivalent to sequencing their executions. -/
theorem Runs.block_append_iff {a b : List Code} (ha : a ≠ []) (hb : b ≠ [])
    {s m es t mt} :
    Runs pub macros (.block (a ++ b)) s m es t mt ↔
      Runs pub macros (.seq (.block a) (.block b)) s m es t mt := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a generalizing s m es t mt with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change Runs _ _ (.seq x (.block ((y :: ys) ++ (z :: zs)))) _ _ _ _ _ ↔
        Runs _ _ (.seq (.seq x (.block (y :: ys))) (.block (z :: zs))) _ _ _ _ _
      rw [← seq_assoc]
      simp only [Runs.seq_iff, ih (List.cons_ne_nil _ _)]

/-- The split of a nonempty instruction block introduces no additional opcode slot. -/
theorem Code.slots_block_append {a b : List Code} (ha : a ≠ []) (hb : b ≠ []) :
    (Code.block (a ++ b)).slots = (Code.block a).slots + (Code.block b).slots := by
  obtain ⟨z, zs, rfl⟩ := List.exists_cons_of_ne_nil hb
  induction a with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      change x.slots + (Code.block ((y :: ys) ++ (z :: zs))).slots =
        x.slots + (Code.block (y :: ys)).slots + (Code.block (z :: zs)).slots
      rw [ih (List.cons_ne_nil _ _), Nat.add_assoc]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeGeometry

/-! # The consecutive memory and private-input fields of a team burst

The endpoint of the half-open interval may be exactly the word modulus. Every emitted
record still has its natural address and global tick. The wrap of the final cursor takes
place after the last probe. The bits delivered to the private machine are its actual input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP BurstRAM RAMSerialization
open TeamBurstProbeStep (next)
variable {w : ℕ}

/-- The low-bit-first physical private argument has the encoding read by the native call. -/
theorem bytes_eq_inputBits (vs : List (Word w)) : bytes vs = TeamPrivateCall.inputBits vs := by
  simp only [bytes, TeamPrivateCall.inputBits, LiveHeader.testBit_wordBits]
  rfl

/-- Physical address and tick counters advance modulo the full word range. -/
theorem advance_val (k : ℕ) (a : Word w) : (advance k a).val = (a.val+k) % 2^w := by
  induction k with
  | zero => exact (Nat.mod_eq_of_lt a.isLt).symm
  | succ k ih =>
    change ((advance k a).val+1) % 2^w = (a.val+(k+1)) % 2^w
    rw [ih,Nat.mod_add_mod, Nat.add_assoc]

/-- Before the endpoint every physical counter agrees with its natural offset. -/
theorem advance_val_of_lt (a : Word w) (k : ℕ) (h : a.val+k < 2^w) :
    (advance k a).val = a.val+k := (advance_val k a).trans (Nat.mod_eq_of_lt h)

/-- The logical four-field reads emitted by a burst with the indicated old-word choices. -/
def claimed (address tick : ℕ) : List (Word w) → List (TeamRecords.Record (Word w))
  | [] => []
  | v :: vs => ⟨address,tick,v,v⟩ :: claimed (address+1) (tick+1) vs

/-- The old words are exactly the free fields of the paper's consecutive read accesses. -/
theorem claimed_matches (a t : ℕ) (vs : List (Word w)) :
    TeamRecords.Matches (TeamRecords.readBurst a t vs.length) (claimed a t vs) := by
  induction vs generalizing a t with
  | nil => exact .nil
  | cons _ vs ih => exact .cons rfl (ih _ _)

/-- Decoding every physical slot yields precisely the canonical widened pair expansion
of the paper's read records, even when the last read is at the greatest word address. -/
theorem records_decode (a t : Word w) (vs : List (Word w))
    (ha : a.val+vs.length ≤ 2^w) (ht : t.val+vs.length ≤ 2^w) :
    (records a t vs).map WordRecord.record =
      ((claimed a.val t.val vs).map TeamProbeEmit.widenRecord).flatMap TeamRecords.pair := by
  induction vs generalizing a t with
  | nil => rfl
  | cons v vs ih =>
    have first : (TeamBurstProbeStep.pair a t v).map WordRecord.record =
        TeamRecords.pair (TeamProbeEmit.widenRecord ⟨a.val,t.val,v,v⟩) := rfl
    simp only [records, List.map_append, claimed, List.map_cons, List.flatMap_cons, first]
    congr 1
    by_cases e : vs = []
    · subst vs; rfl
    have pos := List.length_pos_iff.mpr e
    simp only [List.length_cons] at ha ht
    have a' : (next a).val = a.val+1 := Nat.mod_eq_of_lt (by omega)
    have t' : (next t).val = t.val+1 := Nat.mod_eq_of_lt (by omega)
    have rest := ih (next a) (next t) (by rw [a']; omega) (by rw [t']; omega)
    simpa only [a',t'] using rest

/-- Replacing the guesses with actual memory yields the canonical shared-memory transcript. -/
theorem claimed_true (m : ℕ → Word w) (a t q : ℕ) :
    claimed a t (List.ofFn fun i : Fin q => m (a+i.val)) =
      TeamRecords.transcript m (TeamRecords.readBurst a t q) := by
  rw [← List.append_nil (TeamRecords.readBurst (Word := Word w) a t q),
    TeamRecords.transcript_readBurst]
  simp only [TeamRecords.transcript,List.append_nil]
  induction q generalizing a t with
  | zero => rfl
  | succ q ih =>
    rw [List.ofFn_succ, List.ofFn_succ]
    simp only [claimed,Fin.val_zero,Nat.add_zero,Fin.val_succ,List.cons.injEq,true_and]
    simpa only [Nat.add_assoc,Nat.add_comm 1] using ih (a+1) (t+1)

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeReplay

/-! # Path replay through the consecutive team-memory probe loop

For every list of old words the enclosing physical interpreter consumes exactly the bit
choices encoding that list, appends the consecutive timed read pairs, and releases the
ordered private input. All choice bits belonging to later calls are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open TeamBurstProbeStep (Port Ready next pair word)

/-- The order of choices along the physical word-guesser path. -/
def choices {w : ℕ} (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun v => (wordBits v).reverse)

/-- Uniform upper bound on one burst, including the final reversal of all collected bits. -/
def loopTime (w q previousBits : ℕ) : ℕ :=
  q*(206*w+233)+2*(previousBits+q*w)+2

private theorem loopTime_succ (w q k : ℕ) :
    loopTime w (q+1) k = 1+(6*w+2)+(200*w+230)+loopTime w q (w+k) := by
  unfold loopTime
  ring

/-- Replay each guess along the actual word-choice rows, emit its two physical records,
and deliver the chronological word bytes to the enclosing signed private call. -/
theorem replay_runs {K R : Type} [DecidableEq K] (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : LoopState → R)
    (resume : R) (hr : ∀ j, target (label j) = rows ports label resume j)
    (base : Stacks K) {w H : ℕ} {hw : 2 ≤ w+1} (vs : List (Word w))
    (a tick : Word w) (rs : List (RAMSerialization.WordRecord (w+1))) (rev suffix : List Bool)
    (s : Stacks Port) (ready : LoopReady hw H a tick rs rev vs.length s)
    (free : rs.length+2*vs.length ≤ 4*H) :
    ∃ t u, t ≤ loopTime w vs.length rev.length ∧
      StackRuns (replay target) t (label .test, choices vs++suffix) (installStacks ports base s)
        (resume,suffix) (installStacks ports base u) ∧
      Ready hw H (advance vs.length a) (advance vs.length tick) (rs++records a tick vs) [] u ∧
      u .privateInput = rev.reverse++bytes vs ∧ u .marks = [] ∧
      u .width = List.replicate w true ∧ u .saved = [] := by
  induction vs generalizing a tick rs rev s with
  | nil =>
    have first := emptyMark target ports hp label resume hr base ready
    have last := finishRun target ports hp label resume hr base s rev ready.step.bytes ready.input
    have run := replay_segment (first.trans last) suffix
    refine ⟨_,finalized s rev, ?_, run, ?_, ?_, ready.marks, ready.width, ready.saved⟩
    · simp [loopTime]; omega
    · simpa only [records,List.append_nil,List.length_nil,advance,Nat.rec_zero] using finalized_ready ready
    · simp [finalized,bytes]
  | cons v vs ih =>
    have pop := consumeMark target ports hp label resume hr base ready
    have marked := ready.pop
    let u := afterPop s vs.length
    have guess := TeamGuessWord.replay_runs target (ports ∘ guessPorts)
      (hp.comp guessPorts_injective) (guessLabel label) (installStacks ports base u)
      (guessRows target ports label resume hr) (List.replicate w true) (wordBits v)
      (choices vs++suffix) (by simp [length_wordBits])
    rw [guessInput ports hp base marked, guessOutput ports hp base marked] at guess
    simp only [List.length_replicate] at guess
    have freeStep : rs.length+2 ≤ 4*H := by simp only [List.length_cons,Nat.mul_add] at free; omega
    obtain ⟨n,s',hn,emit,nextReady⟩ := afterGuess target ports hp label resume hr base marked v freeStep
    have freeNext : (rs++pair a tick v).length+2*vs.length ≤ 4*H := by
      rw [List.length_append, show (pair a tick v).length = 2 from rfl]
      simp only [List.length_cons,Nat.mul_add] at free
      omega
    obtain ⟨n',out,hn',later,recordsReady,input,marks,width,saved⟩ :=
      ih (next a) (next tick) (rs++pair a tick v) ((wordBits v).reverse++rev) s' nextReady freeNext
    have run := (((replay_segment pop ((wordBits v).reverse++(choices vs++suffix))).trans guess).trans
      (replay_segment emit (choices vs++suffix))).trans later
    refine ⟨1+(6*w+2)+n+n',out,?_,?_,?_,?_,marks,width,saved⟩
    · rw [List.length_cons,loopTime_succ]
      simp only [List.length_append,List.length_reverse,length_wordBits] at hn'
      omega
    · simpa only [choices,List.flatMap_cons,List.append_assoc] using run
    · simpa only [List.length_cons,advance_succ,records,List.append_assoc] using recordsReady
    · simpa only [List.reverse_append,List.reverse_reverse,List.append_assoc,bytes,List.flatMap_cons] using input

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionNative

/-! # Signed team values as finite sums over actual replay leaves

One fixed table is compiled once, before the input length is chosen. Each copy of the
universal processor observes its own actual program prefix and data. At any sufficiently
large common length the signed team value is the finite sum of products of terminal
weights over one interior assignment and one exact physical replay leaf per processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Filter
open scoped BigOperators Classical

variable {R r t d link inner n : ℕ} {Edge : Type} {K Q : Type}
variable [DecidableEq K] [Fintype K] [Fintype Q]

private theorem list_input (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (u : Fin (R+1)) (j : Fin r) :
    List.ofFn (G.word pin ext int u j) = G.input pin ext int u j :=
  G.read_bits pin ext (fun _ => int) u j

/-- The literal code in all sufficiently long physical slots has precisely the signed
stack value of its own input, including that code and its complete public literal. -/
theorem eventually_site_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type)
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext int team j, signedCount (G.word pin ext int team j) =
        TeamStack.paths C negative (n^u) start
          (StackCompiler.labeledInput input (G.input pin ext int team j)) := by
  filter_upwards [TeamClocked.eventually_prefix_value input u hu clock C negative start] with n compiled
  intro R r t d link inner Edge G hg pin ext int team j
  let word := G.word pin ext int team j
  let raw := G.input pin ext int team j
  let payload := raw.drop G.program.length
  have heq : raw = G.program ++ payload := by simp [payload,raw,Wiring.input,List.append_assoc]
  have hraw : List.ofFn word = G.program ++ payload := (list_input ..).trans heq
  have hlen : (G.program ++ payload).length = n := by rw [← hraw,List.length_ofFn]
  have hc := compiled payload (by simpa only [← hg] using hlen)
  rw [← hg, ← hraw] at hc
  have hout : raw = List.ofFn word := (list_input ..).symm
  change signedCount word = TeamStack.paths C negative (n^u) start (StackCompiler.labeledInput input raw)
  rw [hout]
  simpa only [signedCount, List.ofFn_get, List.length_ofFn, List.get_ofFn, Fin.cast_cast, Fin.cast_eq_self]
    using hc

/-- Finite family of local replay leaves, indexed by each processor's own consumed
choices and terminal sign for the specified interior links. -/
def physicalLeaves (G : Wiring R r t d link inner n Edge) (input : K) (C : StackCode K Q)
    (negative : Q → Bool) (start : Q) (u : ℕ) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (team : Fin (R+1)) (j : Fin r) :=
  Replay.leaves C negative (n^u) start (StackCompiler.labeledInput input (G.input pin ext int team j))

/-- Reindex the team's actual universal coefficients by independent local accepting
replays. The one common length threshold works for all numbers of processors, shared
wire types, assigned links, and live pins. -/
theorem eventually_replay_value (input : K) (u : ℕ) (hu : 1 ≤ u) (clock : 2*(u+2)+1 ≤ 100)
    (C : StackCode K Q) (negative : Q → Bool) (start : Q) :
    ∀ᶠ n : ℕ in atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamClocked.machine input u C negative start) →
      ∀ pin ext team, G.value pin ext team =
        ∑ int : Edge → Bool,
          ∑ leaves : (j : Fin r) → ↥(physicalLeaves G input C negative start u pin ext int team j),
            ∏ j, TeamTape.haltWeight true (leaves j).val.2 := by
  filter_upwards [eventually_site_value input u hu clock C negative start] with n atLength
  intro R r t d link inner Edge _ G hG pin ext team
  unfold Wiring.value
  apply Finset.sum_congr rfl
  intro int _
  refine Eq.trans ?_ (Fintype.prod_sum (fun j (z : ↥(physicalLeaves G input C negative start u pin ext int team j)) =>
    TeamTape.haltWeight true z.val.2))
  apply Finset.prod_congr rfl
  intro j _
  rw [atLength _ _ _ _ _ _ _ G hG,Replay.paths_eq_sum]
  exact (Finset.sum_coe_sort (physicalLeaves ..) (fun x => TeamTape.haltWeight true x.2)).symm

end TeamContraction

end BorderVNP
end Computability
end OAI

end
