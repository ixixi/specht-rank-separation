module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0065
public import OAI.Computability.BorderVNP.PlaneProof.S0045
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.VPVNP.SliceArithmeticCallClear
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.VPVNP.RAMTapeSuccessorFields
public import OAI.Computability.VPVNP.RAMTapeISAPorts
public import OAI.Computability.VPVNP.RAMTapeInputFields
public import OAI.Computability.VPVNP.EvaluatorRadixDivision

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamMemoryCallback

/-! # Physical preparation and completion of an ordinary RAM probe

The processor stages the address before changing a load destination, including when the two
registers coincide. It guesses one full previous word, writes the previous and resulting
words to the shared sort buffer, and installs the result of a load. A store's previous word
is guessed and checked exactly like that of a load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamMemoryCallback

open VPVNP RAMTape BurstRAM RAMSerialization TeamPrivateFragment TeamProbeEmit

variable {r k w H : ℕ}

/-- Register operands of an ordinary shared-memory instruction. -/
inductive Op (r : ℕ) where
  | load (dst address : Fin r)
  | store (address src : Fin r)
  deriving DecidableEq, Fintype

/-- Register whose original word addresses the external probe. -/
def Op.addr : Op r → Fin r | .load _ a | .store a _ => a

/-- The register file, physical paired-probe buffer, probe tick, and reusable copy scratch. -/
abbrev Port (r k : ℕ) := ISA.Port r k ⊕ TeamProbeEmit.Port ⊕ Bool

private abbrev isa (p : ISA.Port r k) : Port r k := .inl p
private abbrev emit (p : TeamProbeEmit.Port) : Port r k := .inr (.inl p)
private abbrev word (p : Operand) : Port r k := emit (.operand p)
private abbrev tick : Port r k := .inr (.inr false)
private abbrev temp : Port r k := .inr (.inr true)

private def src (op : Op r) : Port r k :=
  match op with | .load .. => word .before | .store _ reg => isa (.reg reg)

/-- Original register and tick values and a possibly reused probe buffer. -/
structure Ready (hw : 2 ≤ w+1) (H : ℕ) (pub : Fin k → Word w) (reg : Fin r → Word w)
    (t : Word w) (rs : List (WordRecord (w+1))) (s : Stacks (Port r k)) : Prop where
  /-- Register, public, and arithmetic work ports form a clean instruction boundary. -/
  registers : s ∘ isa = ISA.bank pub 0 reg []
  /-- Tick of the probe, starting at one in the global run. -/
  time : s tick = BurstRAM.wordBits t
  /-- Scratch used by copies and the binary guess is blank. -/
  tmp : s temp = []
  /-- Reused operand ports hold at most one logical word apiece. -/
  short : ∀ i, (s (word i)).length ≤ w
  /-- The scratch of the widening routine is blank. -/
  scratch : s (emit .temp) = []
  /-- All reused widened words fit the sorting width. -/
  lifted : ∀ i, (s (emit (.lifted i))).length ≤ w+1
  /-- Existing record prefix and remaining physical capacity. -/
  buffer : RecordBuffer.Holds hw H rs (s ∘ emit ∘ TeamProbeEmit.Port.buffer)
  /-- The five reusable serialization words fit the physical width. -/
  fields : ∀ j, (s (emit (.buffer (.field j)))).length ≤ w+1

private def pre (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (isa (.reg op.addr)) (word .address) temp).followedBy
    (TeamWords.assign tick (word .tick) temp)).followedBy (SliceArithmetic.CallClear.clear (word .before))

private def begun (s : Stacks (Port r k)) (op : Op r) : Stacks (Port r k) :=
  Function.update (Function.update (Function.update s (word .address) (s (isa (.reg op.addr)))) (word .tick)
    (s tick)) (word .before) []

private theorem pre_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (ready : Ready hw H pub reg t rs s) :
    ∃ n ≤ 13*w+7, (pre op).Runs n s (begun s op) := by
  let mid := Function.update s (word .address) (s (isa (.reg op.addr)))
  let next := Function.update mid (word .tick) (s tick)
  have h1 := TeamWords.assign_runs (isa (.reg op.addr)) (word .address) temp (by simp) (by simp)
    (by simp) s ready.tmp
  have h2 := TeamWords.assign_runs tick (word .tick) temp (by simp) (by simp) (by simp) mid
    (by simpa [mid] using ready.tmp)
  have h3 := SliceArithmetic.CallClear.clear_runs (word .before) next
  have hreg : s (isa (.reg op.addr)) = BurstRAM.wordBits (reg op.addr) := congrFun ready.registers _
  simp only [mid, Function.update_of_ne (show tick ≠ (word .address : Port r k) by simp)] at h2
  refine ⟨_, ?_, (h1.followedBy h2).followedBy h3⟩
  have ha := ready.short .address; have ht := ready.short .tick; have hb := ready.short .before
  simp [mid, next, hreg, ready.time]; omega

/-- Words in the RAM probe, including the previous word on a store. -/
def operands (op : Op r) (reg : Fin r → Word w) (t old : Word w) : Operand → Word w
  | .address => reg op.addr | .tick => t | .before => old
  | .after => match op with | .load .. => old | .store _ i => reg i

/-- Architectural register update after the memory probe. -/
def registers (op : Op r) (reg : Fin r → Word w) (old : Word w) : Fin r → Word w :=
  match op with | .load dst _ => Function.update reg dst old | .store .. => reg

/-- The two physical slots to append, on the widened sorter wires. -/
def pair (op : Op r) (reg : Fin r → Word w) (t old : Word w) : List (WordRecord (w+1)) :=
  let z := operands op reg t old
  TeamTapeSorting.wordPair (widenRecord (probe z)) (probeFits z)

private def setResult (op : Op r) : FiniteRoutine (Port r k) :=
  match op with | .load dst _ => TeamWords.assign (word .before) (isa (.reg dst)) temp | .store .. => .ret

private def post (op : Op r) : FiniteRoutine (Port r k) :=
  ((TeamWords.assign (src op) (word .after) temp).followedBy (TeamProbeEmit.program.onPorts emit)).followedBy
    (setResult op)

private abbrev guessed (s : Stacks (Port r k)) (op : Op r) (old : Word w) :=
  Function.update (begun s op) (word .before) (BurstRAM.wordBits old)

private theorem emit_inj : Function.Injective (emit : TeamProbeEmit.Port → Port r k) :=
  Sum.inr_injective.comp Sum.inl_injective

private theorem post_runs {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 167*w+215 ∧ (post op).Runs n (guessed s op old) out ∧
      Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  let g := guessed s op old
  let z := operands op reg t old
  let staged := Function.update g (word .after) (g (src op))
  have hgReg (i) : g (isa (.reg i)) = BurstRAM.wordBits (reg i) := by
    exact congrFun ready.registers _
  have hsrc : g (src op) = BurstRAM.wordBits (z .after) := by
    cases op with
    | load d a => simp [g, guessed, src, z, operands]
    | store a i => exact hgReg i
  have tmpG : g temp = [] := ready.tmp
  have prepare := TeamWords.assign_runs (src op) (word .after) temp (by cases op <;> simp [src])
    (by cases op <;> simp [src]) (by simp) g tmpG
  have regStage : staged ∘ isa = ISA.bank pub 0 reg [] := ready.registers
  have hs : Staged hw H z rs (staged ∘ emit) := by
    refine ⟨?_,ready.scratch,ready.lifted,ready.buffer,ready.fields⟩
    intro i
    cases i with
    | address => exact congrFun ready.registers _
    | tick => exact ready.time
    | before => simp [staged, g, guessed, operands, z, emit, word]
    | after => simpa [staged, emit, word] using hsrc
  obtain ⟨em, small, he, emitRun, hend⟩ := TeamProbeEmit.runs hs free
  let v := installStacks emit staged small
  have hv : v ∘ emit = small := funext fun p => installStacks_at emit_inj staged small p
  have outside (p : ISA.Port r k) : v (isa p) = staged (isa p) := installStacks_outside _ _ (by simp [emit, isa])
  have outsideAux (p : Bool) : v (.inr (.inr p)) = staged (.inr (.inr p)) := installStacks_outside _ _ (by simp [emit])
  have rt := TeamProbeEmit.program.runs_onPorts emit_inj staged emitRun
  rw [installStacks_eq emit_inj staged (staged ∘ emit) (fun _ => rfl)] at rt
  have vregs : v ∘ isa = ISA.bank pub 0 reg [] := (funext outside).trans regStage
  have postV : Ready hw H pub reg t (rs++pair op reg t old) v := by
    rw [← hv] at hend
    exact ⟨vregs,(outsideAux false).trans ready.time,(outsideAux true).trans ready.tmp,
      fun i => by rw [show v (word i) = BurstRAM.wordBits (z i) from hend.operands i, length_wordBits],
      hend.scratch,hend.work,hend.buffer,hend.fields⟩
  have hl := ready.short .after
  have hlen : (g (word .after)).length ≤ w := hl
  have before : v (word .before) = BurstRAM.wordBits old := (congrFun hv _).trans (hend.operands .before)
  cases op with
  | store a i =>
    refine ⟨_,v,?_,(prepare.followedBy rt).followedBy (Routine.runs_ret v),postV⟩
    rw [hsrc, length_wordBits]; omega
  | load dst a =>
    let final := Function.update v (isa (.reg dst)) (BurstRAM.wordBits old)
    have update := TeamWords.assign_runs (word .before) (isa (.reg dst)) temp (by simp) (by simp) (by simp) v postV.tmp
    rw [before] at update
    have dval : v (isa (.reg dst)) = BurstRAM.wordBits (reg dst) := congrFun vregs _
    refine ⟨_,final,?_,(prepare.followedBy rt).followedBy update,?_,postV.time,postV.tmp,postV.short,
      postV.scratch,postV.lifted,postV.buffer,postV.fields⟩
    · rw [dval, hsrc, length_wordBits, length_wordBits, length_wordBits]; omega
    · rw [registers, ← ISA.bank_updateReg]
      funext p; by_cases eq : p = .reg dst <;> simp [final, eq, isa, ← vregs]

/-- Embedded stack labels of one complete ordinary load or store. -/
inductive Label (k : ℕ) (op : Op r) where
  | setup (q : (pre (k := k) op).State)
  | guess (q : TeamGuessWord.State)
  | finish (q : (post (k := k) op).State)
  | done
  deriving Fintype

private def guessPort : TeamGuessWord.Port → Port r k
  | .width => word .address | .saved => temp | .out => word .before

private theorem guess_inj : Function.Injective (guessPort (r := r) (k := k)) := by
  intro p q eq; cases p <;> cases q <;> simp_all [guessPort]

/-- Physical stack machine for one adaptive shared-memory load or store. -/
def code (op : Op r) : StackCode (Port r k) (Label k op)
  | .setup q => ((pre op).body.code q).rename id (fun z => z.elim (.guess .scan) Label.setup)
  | .guess .done => .goto (.finish (post op).body.entry)
  | .guess q => (TeamGuessWord.code q).rename guessPort Label.guess
  | .finish q => ((post op).body.code q).rename id (fun z => z.elim .done Label.finish)
  | .done => .halt true

/-- Entry point for the opcode controller before consuming any guessed old-word bits. -/
def entry (op : Op r) : Label k op := .setup (pre op).body.entry

/-- The real stack machine takes exactly one spelling of the previous word, appends both
physical records, preserves the continuation bits and commits the advertised registers.
The bound includes every instruction of staging, guessing, emission and register writeback. -/
theorem run {hw : 2 ≤ w+1} {pub : Fin k → Word w} {reg : Fin r → Word w} {t : Word w}
    {rs : List (WordRecord (w+1))} {s : Stacks (Port r k)} (op : Op r) (old : Word w) (suffix : List Bool)
    (ready : Ready hw H pub reg t rs s) (free : rs.length+2 ≤ 4*H) :
    ∃ n out, n ≤ 186*w+225 ∧ StackRuns (replay (code op)) n (entry op, (BurstRAM.wordBits old).reverse ++ suffix) s
      (.done,suffix) out ∧ Ready hw H pub (registers op reg old) t (rs++pair op reg t old) out := by
  obtain ⟨a, ha, preRun⟩ := pre_runs op ready
  have hpre := TeamLink.routine_id preRun (code op) Label.setup (.guess .scan) (fun _ => rfl)
  let mid := begun s op
  let bits := BurstRAM.wordBits (reg op.addr)
  have hreg : s (isa (.reg op.addr)) = bits := congrFun ready.registers _
  have hinit : installStacks guessPort mid (TeamGuessWord.bank bits [] []) = mid := by
    apply installStacks_eq guess_inj
    intro p
    cases p <;> simp [mid, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
  have hout : installStacks guessPort mid (TeamGuessWord.bank bits [] (BurstRAM.wordBits old)) = guessed s op old := by
    apply installStacks_frame guess_inj
    · intro p; cases p <;> simp [guessed, begun, guessPort, TeamGuessWord.bank, ready.tmp, hreg]
    · intro p hp
      have ho := Ne.symm (hp .out)
      change p ≠ word .before at ho
      simp [guessed, ho, mid]
  have hguess := TeamGuessWord.replay_runs (code op) guessPort guess_inj Label.guess mid
    (fun q h => by cases q <;> first | rfl | contradiction) bits (BurstRAM.wordBits old) suffix
    (by simp [bits])
  rw [hinit, hout, show bits.length = w from length_wordBits _] at hguess
  have hg : StackRuns (replay (code op)) 1 (.guess .done, suffix) (guessed s op old)
      (.finish (post op).body.entry, suffix) (guessed s op old) := .cons (.goto rfl) (.nil ..)
  obtain ⟨b,out,hb,postRun,houtReady⟩ := post_runs op old ready free
  have hpost := TeamLink.routine_id postRun (code op) Label.finish .done (fun _ => rfl)
  refine ⟨_,out,?_,(((replay_segment hpre _).trans hguess).trans hg).trans (replay_segment hpost suffix),houtReady⟩
  omega

end TeamMemoryCallback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClock

/-!
# Processor clock and architecture on a common stack bank

The word dispatcher uses the persistent architectural register bank. Its clock
guard has six separate registers. A private call copies its length from the
architectural bank, and a successful instruction records its first probe tick
on a separate stack. No architectural register is changed by this clock code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Work port layout of the callback loop. The private burst cap is a read-only parameter. -/
inductive Port (r k : ℕ) where
  | isa (port : ISA.Port r k)
  | meter (port : ISA.Port 6 0)
  | stamp | copyScratch | maxBurst
  deriving DecidableEq, Fintype

/-- Put the logged architectural bank and the six-word clock bank at disjoint physical ports. -/
def banks (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg : Fin 6 → Word w)
    (maxBurst : Word w) (stamp : List Bool) : Stacks (Port r k)
  | .isa u => ISA.configBank pub s u
  | .meter u => ISA.bank Fin.elim0 0 reg [] u
  | .stamp => stamp
  | .copyScratch => []
  | .maxBurst => wordBits maxBurst

/-- Canonical instruction entry; no previous probe data or transient burst word is available. -/
def bank (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (H left elapsed maxBurst : Word w) :
    Stacks (Port r k) := banks pub s.logged (chargeRegisters H left elapsed 0) maxBurst []

/-- Replace a word stack from a disjoint read-only source, preserving its bit order. -/
def assign (src dst : Port r k) : FiniteRoutine (Port r k) :=
  (SliceArithmetic.CallClear.clear dst).followedBy
    (SuccessorFields.prependCopy src dst Port.copyScratch)

/-- Copying the length register into the meter takes a linear number of bit instructions
and preserves the actual program state at a handoff. -/
theorem assign_runs (src dst : Port r k) (hd : src ≠ dst) (hs : src ≠ .copyScratch)
    (ht : dst ≠ .copyScratch) (s : Stacks (Port r k)) (hc : s .copyScratch = []) :
    (assign src dst).Runs ((s dst).length+1+(5*(s src).length+2)) s (Function.update s dst (s src)) := by
  have clear := SliceArithmetic.CallClear.clear_runs dst s
  have copy := SuccessorFields.prependCopy_runs src dst Port.copyScratch hd hs ht
    (Function.update s dst []) (by simp [Function.update_of_ne ht.symm, hc])
  simp only [Function.update_of_ne hd, Function.update_self, List.append_nil, Function.update_idem] at copy
  exact clear.followedBy copy

/-- The chosen private-call length is the current word in the named register. -/
def stageLength (length : Fin r) : FiniteRoutine (Port r k) := assign (.isa (.reg length)) (.meter (.reg 3))

private theorem banks_update (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) (dst : Fin 6) (x : Word w) :
    Function.update (banks pub s reg max stamp) (.meter (.reg dst)) (wordBits x) =
      banks pub s (Function.update reg dst x) max stamp := by
  funext u
  cases u with
  | meter v =>
    cases v with
    | reg j => by_cases h : j = dst <;> simp [banks, ISA.bank, h]
    | pub j => exact Fin.elim0 j
    | persistent | work | logPort => simp [banks, ISA.bank]
  | isa | stamp | copyScratch | maxBurst => simp [banks]

/-- Physical staging from an existing RAM register, including when its word is zero. -/
theorem stageLength_runs (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (j : Fin r) :
    (stageLength (k := k) j).Runs (6*w+3) (bank pub s H left elapsed max)
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg j)) max []) := by
  have h := assign_runs (Port.isa (.reg j)) (.meter (.reg 3)) (by simp) (by simp) (by simp)
    (bank pub s H left elapsed max) rfl
  have he : Function.update (chargeRegisters H left elapsed 0) 3 (s.reg j) =
      chargeRegisters H left elapsed (s.reg j) := by funext a; fin_cases a <;> rfl
  change (stageLength j).Runs ((wordBits (0 : Word w)).length+1+(5*(wordBits (s.reg j)).length+2))
    _ (Function.update (banks pub s.logged (chargeRegisters H left elapsed 0) max [])
      (.meter (.reg 3)) (wordBits (s.reg j))) at h
  rwa [length_wordBits, length_wordBits, show w+1+(5*w+2)=6*w+3 by omega, banks_update, he] at h

/-- Replace only the meter bank after a word-kernel operation. -/
theorem install_meter (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w)
    (max : Word w) (stamp : List Bool) :
    installStacks Port.meter (banks pub s reg max stamp) (ISA.bank Fin.elim0 0 reg' []) =
      banks pub s reg' max stamp := by
  funext u
  cases u with
  | meter v => exact installStacks_at (fun _ _ h => Port.meter.inj h) _ _ _
  | isa | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Replace only the architecture bank after dispatching an opcode. -/
theorem install_isa (pub : Fin k → Word w) (s s' : PrivateRAM.LogConfig w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    installStacks Port.isa (banks pub s reg max stamp) (ISA.configBank pub s') =
      banks pub s' reg max stamp := by
  funext u
  cases u with
  | isa v => exact installStacks_at (fun _ _ h => Port.isa.inj h) _ _ _
  | meter | stamp | copyScratch | maxBurst => rw [installStacks_outside (hl := fun _ => by simp)]; rfl

/-- Install a meter operation without disturbing any saved probe or architectural operand. -/
theorem meter_runs {a : FiniteRoutine (ISA.Port 6 0)} {t : ℕ} (pub : Fin k → Word w)
    (s : PrivateRAM.LogConfig w p r) (reg reg' : Fin 6 → Word w) (max : Word w) (stamp : List Bool)
    (h : a.Runs t (ISA.bank Fin.elim0 0 reg []) (ISA.bank Fin.elim0 0 reg' [])) :
    (a.onPorts Port.meter).Runs t (banks pub s reg max stamp) (banks pub s reg' max stamp) := by
  simpa only [install_meter] using a.runs_onPorts (fun _ _ h => Port.meter.inj h) (banks pub s reg max stamp) h

/-- Clear the staged burst and arithmetic result words to the canonical zero word. -/
def clearMeter : FiniteRoutine (Port r k) :=
  ((ISA.loadLiteral 0 (3 : Fin 6)).followedBy (ISA.loadLiteral 0 (5 : Fin 6))).onPorts Port.meter

/-- Clearing the staging registers restores the entry invariant while preserving the stamp. -/
theorem clearMeter_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q scratch max : Word w) (stamp : List Bool) :
    clearMeter.Runs (2*(8*w+3)) (banks pub s ![H,left,elapsed,q,1,scratch] max stamp)
      (banks pub s (chargeRegisters H left elapsed 0) max stamp) := by
  let reg := ![H,left,elapsed,q,(1 : Word w),scratch]
  let r' := Function.update reg (3 : Fin 6) (0 : Word w)
  have first := ISA.loadLiteral_run 0 3 Fin.elim0 (0 : Word w) reg []
  have second := ISA.loadLiteral_run 0 5 Fin.elim0 (0 : Word w) r' []
  have he : Function.update r' 5 (Fin.ofNat (2^w) 0) = chargeRegisters H left elapsed 0 := by
    funext j; fin_cases j <;> rfl
  rw [he] at second
  exact meter_runs pub s reg _ max stamp (by simpa only [two_mul] using first.followedBy second)

/-- After a successful charge, subtract the private burst length from the new elapsed
tick. This recovers the first probe time, one past the previous logical tick. -/
def finishCharge : FiniteRoutine (Port r k) :=
  (((Arithmetic.sub.code 5 2 3).onPorts Port.meter).followedBy
    (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch)).followedBy clearMeter

/-- The first probe timestamp is saved separately, even when the private call reads zero
words. Transient meter words are cleared before the callback takes control. -/
theorem finishCharge_runs (pub : Fin k → Word w) (s : PrivateRAM.LogConfig w p r)
    (H left elapsed q max : Word w) (pass : decision H.val left.val q.val = .execute)
    (safe : elapsed.val+left.val < 2^w) :
    ∃ T ≤ 150*(w+1)^2 + 5*w+2 + 2*(8*w+3), finishCharge.Runs T
      (banks pub s (chargedRegisters H left elapsed q) max [])
      (banks pub s (chargeRegisters (packed w (H.val-(1+q.val))) (packed w (left.val-(1+q.val)))
        (packed w (elapsed.val+(1+q.val))) 0) max (wordBits (packed w (elapsed.val+1)))) := by
  let reg := chargedRegisters H left elapsed q
  let firstTick := packed w (elapsed.val+1)
  let r' := Function.update reg (5 : Fin 6) firstTick
  obtain ⟨t, ht, hr⟩ := Arithmetic.runs Arithmetic.sub (5 : Fin 6) 2 3 Fin.elim0 (0 : Word w) reg []
  obtain ⟨_, _, htime⟩ := charge_values H left elapsed q pass safe
  have hv : Arithmetic.sub.eval (reg 2).val (reg 3).val = elapsed.val+1 := by
    change (packed w (elapsed.val+(1+q.val))).val - q.val = elapsed.val+1
    rw [htime]; omega
  rw [hv] at hr
  have first := meter_runs pub s reg r' max [] hr
  let b := banks pub s r' max []
  have second := SuccessorFields.prependCopy_runs (Port.meter (.reg 5)) Port.stamp Port.copyScratch
    (by simp) (by simp) (by simp) b rfl
  have hst : Function.update b Port.stamp (wordBits firstTick ++ []) =
      banks pub s r' max (wordBits firstTick) := by
    funext u; cases u <;> simp [banks, b]
  change (SuccessorFields.prependCopy (.meter (.reg 5)) Port.stamp Port.copyScratch).Runs
    (5*(wordBits firstTick).length+2) b (Function.update b Port.stamp (wordBits firstTick ++ [])) at second
  rw [hst, length_wordBits] at second
  let h' := packed w (H.val-(1+q.val))
  let g' := packed w (left.val-(1+q.val))
  let e' := packed w (elapsed.val+(1+q.val))
  have he : r' = ![h',g',e',q,(1 : Word w),firstTick] := by funext j; fin_cases j <;> rfl
  have last := clearMeter_runs pub s h' g' e' q firstTick max (wordBits firstTick)
  rw [← he] at last
  exact ⟨t+(5*w+2)+2*(8*w+3), by omega, (first.followedBy second).followedBy last⟩

end TeamLocalClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateCompiler

/-!
# The complete private subroutine on raw binary data

The loader, the signed multitape interpreter and the cleanup controls form one
fixed bit-stack program. Its three terminal labels are reusable caller continuations.
The replay theorem starts from raw bits, preserves every private branch choice and
returns with an empty workspace within a linear bound in the input length and time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCompiler

open VPVNP.RAMTape TeamPrivateTape

variable {Q Γ : Type} {m g : ℕ}

/-- The complete private control, with disjoint loader, machine and signed return states. -/
inductive Control (Q : Type) (m g : ℕ) where
  | load (q : TeamPrivateInput.State g)
  | run (q : TeamPrivateFragment.Label Q (m*g))
  | result (sign : Option Bool)

noncomputable instance [Fintype Q] : Fintype (Control Q m g) := derive_fintype% _

private def launch (start : Q) (bits : Fin (m*g) → Bool) : Control Q m g :=
  .run (.inl (.ready start bits))

/-- A concrete fixed finite-control table for any private symbol-tape routine. -/
noncomputable def code (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m)
    (P : TapeTable Q Γ m) (start : Q) : StackCode (TeamPrivateInput.NativePort m g) (Control Q m g)
  | .load q => ((TeamPrivateInput.code (fun b => a.bits (digit b))) q).rename (TeamPrivateInput.ports i)
      (TeamPrivateInput.withHead a digit i Control.load (launch start))
  | .run q => TeamPrivateFragment.rows (trackTable a P) Sum.inr Control.run Control.result q
  | .result sign => .halt sign.isSome

/-- The terminal sign read by the universal signed stack processor. -/
def negative : Control Q m g → Bool
  | .result (some true) => true
  | _ => false

/-- An actual native signed path compiles all the way from a raw input stack to a
signed return label, with its exact list of binary choices consumed. -/
theorem run_input (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) (suffix : List Bool) :
    StackRuns (TeamPrivateFragment.replay (code a digit i P start))
      (TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)))
      (Control.load .start, choices ++ suffix) (TeamPrivateInput.initial bs)
      (Control.result sign, suffix) (fun _ => []) := by
  let C := code a digit i P start
  have hload := TeamPrivateInput.native_runs a digit i bs C Control.load (launch start) (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  let t := tracks a (input a.blank digit i bs)
  have hbody := TeamPrivateFragment.run_linked run Sum.inr Sum.inr_injective Control.run Control.result C
    (fun _ => rfl) (TeamPrivateInput.loaded a digit i bs) suffix
  have hbank : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (bank t) =
      TeamPrivateInput.loaded a digit i bs := installStacks_eq Sum.inr_injective _ _ (fun _ => rfl)
  have hclear : installStacks Sum.inr (TeamPrivateInput.loaded a digit i bs) (fun _ => []) =
      fun _ => [] := by
    funext k
    cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rw [hbank, hclear] at hbody
  exact (TeamPrivateFragment.replay_segment hload (choices ++ suffix)).trans hbody

/-- The exact elementary time for a compiled accepting path is linear in the binary
input length and native transition count for fixed tape count and alphabet width. -/
theorem run_input_cost_le (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (start : Q) (bs : List Bool) {n choices sign u}
    (run : TeamPrivateFragment.Run (trackTable a P) n start (tracks a (input a.blank digit i bs))
      choices sign u) :
    TeamPrivateInput.steps g bs + (n*(2*(m*g)+2)+1 + TeamPrivateCleanup.steps (bank u)) ≤
      (2*g+4)*bs.length + n*(3*(m*g)+2) + 2*(m*g) + 5 := by
  have h := TeamPrivateFragment.run_cost_le run
  have hi := input_cells_le a digit i bs
  have hh : bs.tail.length ≤ bs.length := by simp
  calc
    _ ≤ ((g+4)*bs.length+3) + (n*(3*(m*g)+2) + bs.length*g + 2*(m*g)+2) := by
      apply Nat.add_le_add
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hh) 3
      · omega
    _ = _ := by ring

end TeamPrivateCompiler

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPublicWords

/-! # Loading the fixed public operands from the team literal

Immediately after the length and initialization fields, the literal holds one logical
width-`w` word per public operand in increasing register order. A fixed finite parser
consumes exactly these bits, retaining the remainder for the subsequent routing and handoff
checks. These same bits already occur in the time-zero memory records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicWords

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

/-- Input, logical width tally, scratch, and public register stacks. -/
inductive Port (k : ℕ) | input | width | tmp | pub (i : Fin k)
  deriving DecidableEq, Fintype

variable {k w : ℕ}

private def onePort (i : Fin k) : SuccessorFields.WordPort → Port k
  | .input => .input | .width => .width | .tmp => .tmp | .out => .pub i

private theorem inj (i : Fin k) : Function.Injective (onePort i) := by
  intro a b eq; cases a <;> cases b <;> first | rfl | cases eq

private def one (i : Fin k) : FiniteRoutine (Port k) :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (onePort i) .collect (fun q => decide (q = .done))

private theorem one_runs (i : Fin k) (s : Stacks (Port k)) (xs rest : List Bool)
    (hi : s .input = xs ++ rest) (hw : s .width = List.replicate xs.length true) (ht : s .tmp = []) :
    (one i).Runs (6*xs.length+2) s (Function.update (Function.update s .input rest) (.pub i) (xs ++ s (.pub i))) := by
  let small := s ∘ onePort i
  unfold one
  apply FiniteRoutine.runs_ofStackCode_framed (src := SuccessorFields.wordCode) (s := s) (inj i) (normal := fun q : SuccessorFields.Phase => decide (q = .done))
    (entry := .collect) (exit := .done) rfl rfl (fun q h => by have := of_decide_eq_true h; subst q; rfl)
    (SuccessorFields.word_runs small xs rest hi hw ht) (fun _ => rfl)
  · intro j; cases j <;> simp [small, onePort]
  · intro j hj
    have h1 := Ne.symm (hj .out)
    have h2 := Ne.symm (hj .input)
    change j ≠ Port.pub i at h1
    change j ≠ Port.input at h2
    simp [h1, h2]

private def read : List (Fin k) → FiniteRoutine (Port k)
  | [] => .ret
  | i :: is => (one i).followedBy (read is)

private def loaded (s : Stacks (Port k)) (is : List (Fin k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .input => tail
  | .pub i => if i ∈ is then wordBits (pub i) ++ s (.pub i) else s (.pub i)
  | p => s p

private theorem read_runs (s : Stacks (Port k)) (is : List (Fin k)) (hd : is.Nodup) (pub : Fin k → Word w)
    (tail : List Bool) (hin : s .input = is.flatMap (wordBits ∘ pub) ++ tail)
    (hw : s .width = List.replicate w true) (ht : s .tmp = []) :
    (read is).Runs (is.length*(6*w+2)+1) s (loaded s is pub tail) := by
  induction is generalizing s with
  | nil =>
    have hl : loaded s [] pub tail = s := by funext p; cases p <;> simp_all [loaded]
    rw [hl, List.length_nil, Nat.zero_mul, Nat.zero_add]; exact Routine.runs_ret s
  | cons i is ih =>
    let rest := is.flatMap (wordBits ∘ pub) ++ tail
    let mid := Function.update (Function.update s .input rest) (.pub i) (wordBits (pub i) ++ s (.pub i))
    have step : (one i).Runs (6*w+2) s mid := by
      simpa only [length_wordBits] using one_runs i s (wordBits (pub i)) rest
        (by simpa only [List.flatMap_cons, List.append_assoc, Function.comp_apply, rest] using hin)
        (by simpa using hw) ht
    have next := ih mid hd.of_cons (by simp [mid, rest]) (by simpa [mid] using hw) (by simpa [mid] using ht)
    have hl : loaded mid is pub tail = loaded s (i :: is) pub tail := by
      funext p
      cases p with
      | pub j => by_cases e : j = i <;> simp [loaded, mid, e, hd.notMem]
      | input | width | tmp => simp [loaded, mid]
    rw [hl] at next
    simpa only [read, List.length_cons, Nat.succ_mul, Nat.add_assoc, Nat.add_left_comm, Nat.add_comm]
      using step.followedBy next

/-- Fixed table for the `k` public register operands of a RAM template. -/
def program (k : ℕ) : FiniteRoutine (Port k) := read (List.finRange k)

/-- Actual public-word bytes embedded in the processor literal. -/
def bytes (pub : Fin k → Word w) : List Bool := (List.finRange k).flatMap (wordBits ∘ pub)

theorem bytes_length (pub : Fin k → Word w) : (bytes pub).length = k*w := by
  simp [bytes, List.length_flatMap, List.map_const', Function.comp_def]

/-- The decoder fills all initially empty public registers with the literal word values. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hin : s .input = bytes pub ++ tail) (hw : s .width = List.replicate w true) (ht : s .tmp = [])
    (empty : ∀ i, s (.pub i) = []) :
    let out : Stacks (Port k) := fun | .input => tail | .pub i => wordBits (pub i) | p => s p
    (program k).Runs (k*(6*w+2)+1) s out := by
  have h := read_runs s (List.finRange k) (List.nodup_finRange k) pub tail hin hw ht
  have eq : loaded s (List.finRange k) pub tail = _ := show _ =
    (fun | .input => tail | .pub i => wordBits (pub i) | p => s p) from by
      funext p; cases p <;> simp [loaded, empty]
  simp only [program, List.length_finRange, eq] at h ⊢
  exact h

end TeamPublicWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteCut

/-! # Routing a processor's interior bits to its physical sort registers

A real owner handles at most two virtual blocks. For each block the routing stream
contains its previous record, sent record, and the Batcher send/receive bits in schedule
order. The cutter stages these disjoint fields while retaining the rest of the stream and
all registers of the processor's initialization and instruction verifier.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- Input parser and initialized record buffer, public comparison-bit count, input-cutter
workspaces, and two post-pass banks for the virtual blocks of a single owner. -/
inductive Port where
  | entry (p : TeamTapeInput.Entry.Port)
  | suffixSize
  | work (p : InputPort)
  | post (lane : Bool) (p : SitePost.Port)
  deriving DecidableEq, Fintype

/-- The actual interior link stream retained by the input splitter. -/
abbrev source : Port := .entry (.inl (.cut .incident))

/-- The preserved padded address word also supplies the sorter-word width. -/
abbrev widthSource : Port := .entry (.inr .start)

private abbrev count := Port.work .count
private abbrev scratch := Port.work .tmp

/-- Three serialized fields of one virtual post-pass. -/
inductive Field where
  | previous | sent | comparisons
  deriving DecidableEq

/-- The exact post-pass destination used by the boundary and sorting checks. -/
def Field.sink : Field → SitePost.Port
  | .previous => SitePost.previousPort
  | .sent => SitePost.sentPort
  | .comparisons => SitePost.incidentPort

/-- Width source for a boundary field or comparison payload. -/
def template : Field → Port
  | .previous | .sent => widthSource
  | .comparisons => .suffixSize

/-- A boundary field has five words; a comparison payload uses one bit tally. -/
def copies : Field → ℕ
  | .previous | .sent => 5
  | .comparisons => 1

private def marks (f : Field) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord scratch count (fun _ => true) (template f)).followedBy (marks f k)

private theorem marks_runs (f : Field) (k : ℕ) (s : Stacks Port) (hs : s scratch = []) :
    (marks f k).Runs (k*(5*(s (template f)).length+2)+1) s
      (Function.update s count (List.replicate (k*(s (template f)).length) true ++ s count)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, List.replicate_zero, List.nil_append, Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s (template f)).length
    let mid := Function.update s count (List.replicate L true ++ s count)
    have h₁ : (WordCopy.mapWord scratch count (fun _ => true) (template f)).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run scratch count (fun _ => true)
        (by cases f <;> decide : template f ≠ scratch) (by cases f <;> decide) (by decide) s hs
    have h₂ := ih mid (by simpa [mid] using hs)
    have eq : mid (template f) = s (template f) := by cases f <;> rfl
    rw [eq] at h₂
    change (marks f k).Runs (k*(5*L+2)+1) mid
      (Function.update mid count (List.replicate (k*L) true ++ mid count)) at h₂
    change (marks f (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s count (List.replicate ((k+1)*L) true ++ s count))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring, Nat.succ_mul k L, List.replicate_add]
    simpa only [marks, mid, Function.update_self, Function.update_idem, List.append_assoc]
      using h₁.followedBy h₂

private def readerPorts (lane : Bool) (f : Field) : InputPort → Port
  | .input => source
  | .header => .post lane f.sink
  | p => .work p

private theorem reader_inj (lane : Bool) (f : Field) : Function.Injective (readerPorts lane f) := by
  intro i j h; cases i <;> cases j <;> simp_all [readerPorts]

/-- Extract one raw field in its original bit order; the sizes of endpoint records are five
times the physical word width. -/
def take (lane : Bool) (f : Field) : FiniteRoutine Port :=
  (marks f (copies f)).followedBy
    ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f))

/-- Full poststate after one extraction. This specifies exactly which two stacks change. -/
def putField (s : Stacks Port) (lane : Bool) (f : Field) (data suffix : List Bool) : Stacks Port :=
  Function.update (Function.update s source suffix) (.post lane f.sink)
    (data ++ s (.post lane f.sink))

/-- Bound-independent run on arbitrary raw bits, including malformed record tags. -/
theorem take_runs (lane : Bool) (f : Field) (s : Stacks Port) (data suffix : List Bool)
    (hin : s source = data ++ suffix) (hlen : data.length = copies f * (s (template f)).length)
    (hc : s count = []) (ht : s scratch = []) :
    (take lane f).Runs (10*data.length+2*copies f+3) s (putField s lane f data suffix) := by
  let mid := Function.update s count (List.replicate data.length true)
  have hm := marks_runs f (copies f) s ht
  rw [← hlen, hc, List.append_nil] at hm
  have hd := InputReader.readField_runs (mid ∘ readerPorts lane f) .header data suffix hin
    (by change mid count = _; exact Function.update_self ..) ht
  have hr : ((FiniteRoutine.ofRoutine (InputReader.readField .header)).onPorts (readerPorts lane f)).Runs
      (5*data.length+2) mid (putField s lane f data suffix) := by
    apply (FiniteRoutine.ofRoutine (InputReader.readField .header)).runs_onPorts_framed (reader_inj lane f) hd
    · intro p; rfl
    · intro p
      cases p <;> simp [putField, InputReader.fieldResult, InputReader.Field.counter, InputReader.Field.output,
        readerPorts, mid, hc]
    · intro p hp
      have h₁ : p ≠ source := fun e => hp .input e.symm
      have h₂ : p ≠ .post lane f.sink := fun e => hp .header e.symm
      have h₃ : p ≠ count := fun e => hp .count e.symm
      simp [putField,mid,h₁,h₂,h₃]
  have he : copies f*(5*(s (template f)).length+2)+1+(5*data.length+2) =
      10*data.length+2*copies f+3 := by rw [hlen]; ring
  simpa only [take, he] using hm.followedBy hr

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeControl

/-! # Fixed control for the consecutive shared-memory reads of a private call

Each consumed length mark leads through one genuine width-bit guess and one timed pair
emission. The final empty pop restores the private input to forward byte order. The rows
are parameterized by physical port and control-label embeddings so the private call and
its signed continuation can be linked without introducing another nondeterministic step.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbe

open VPVNP RAMTape BurstRAM
open TeamBurstProbeStep (Port Ready next pair word)

/-- Emit the accumulated words in chronological order on the private input stack. -/
def finish : FiniteRoutine Port := EvaluatorRadixDivision.reverseOnto .privateReverse .privateInput

/-- Fixed states of the variable-length probe loop. -/
inductive LoopState
  | test
  | guess (q : TeamGuessWord.State)
  | emit (q : TeamBurstProbeStep.program.State)
  | finish (q : finish.State)
  deriving Fintype

noncomputable instance : DecidableEq LoopState := Classical.decEq _

/-- The guessing routine writes directly to the read's previous-word register. -/
def guessPorts : TeamGuessWord.Port → Port
  | .width => .width
  | .saved => .saved
  | .out => word .before

theorem guessPorts_injective : Function.Injective guessPorts := by decide

/-- The terminal guess state is the entry to the physical deterministic emission. -/
def guessLabel {R : Type*} (label : LoopState → R) : TeamGuessWord.State → R
  | .done => label (.emit TeamBurstProbeStep.program.body.entry)
  | q => label (.guess q)

/-- Embed the entire loop directly into the outer validator. The empty counter goes to
the private-input reversal; the two choices in each old-word bit remain distinct. -/
def rows {K R : Type} (ports : Port → K) (label : LoopState → R) (resume : R) :
    LoopState → StackOp K R
  | .test => .pop (ports .marks) fun b => b.elim (label (.finish finish.body.entry))
      (fun _ => guessLabel label .scan)
  | .guess q => (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label)
  | .emit q => (TeamBurstProbeStep.program.body.code q).rename ports (Option.elim · (label .test) (label ∘ LoopState.emit))
  | .finish q => (finish.body.code q).rename ports (Option.elim · resume (label ∘ LoopState.finish))

variable {K R : Type}

/-- Correct links from the guesser's nonterminal states. -/
theorem guessRows (target : StackCode K R) (ports : Port → K) (label : LoopState → R)
    (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (q : TeamGuessWord.State) (hq : q ≠ .done) :
    target (guessLabel label q) = (TeamGuessWord.code q).rename (ports ∘ guessPorts) (guessLabel label) := by
  cases q <;> first | exact (hq rfl).elim | exact hr _

variable [DecidableEq K]

private theorem linkedRun (r : FiniteRoutine Port) (target : StackCode K R)
    (ports : Port → K) (hp : Function.Injective ports) (label : r.State → R) (resume : R)
    (hr : ∀ q, target (label q) = (r.body.code q).rename ports (Option.elim · resume label))
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : r.Runs t s u) :
    StackRuns target t (label r.body.entry) (installStacks ports base s) resume (installStacks ports base u) := by
  apply run.lift ports hp (fun q => q.elim resume label) base
  rintro (_ | q) hn
  · contradiction
  · exact hr q

/-- Embedded deterministic emission returns to the next counter test. -/
theorem emitRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) {t : ℕ} {s u : Stacks Port} (run : TeamBurstProbeStep.program.Runs t s u) :
    StackRuns target t (label (.emit TeamBurstProbeStep.program.body.entry)) (installStacks ports base s)
      (label .test) (installStacks ports base u) :=
  linkedRun TeamBurstProbeStep.program target ports hp (label ∘ LoopState.emit) (label .test)
    (fun q => hr (.emit q)) base run

/-- Stack updates when a complete private argument is installed. -/
def finalized (s : Stacks Port) (rev : List Bool) : Stacks Port :=
  Function.update (Function.update s .privateReverse []) .privateInput rev.reverse

/-- Embedded chronological byte reversal delivers the private input and clears the temporary
reverse stack, including on a zero-length burst. -/
theorem finishRun (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (s : Stacks Port) (rev : List Bool)
    (hrev : s .privateReverse = rev) (hempty : s .privateInput = []) :
    StackRuns target (2*rev.length+1) (label (.finish finish.body.entry)) (installStacks ports base s)
      resume (installStacks ports base (finalized s rev)) := by
  apply linkedRun finish target ports hp (label ∘ LoopState.finish) resume (fun q => hr (.finish q)) base
  have h := EvaluatorRadixDivision.reverseOnto_runs (src := Port.privateReverse) (dst := .privateInput)
    (by decide) s (finalized s rev) (by simp [finalized]) (by simp [finalized, hrev, hempty])
    (fun k h₁ h₂ => by simp [finalized, h₁, h₂])
  simpa only [finish, hrev] using h

/-- Probe pairs emitted on a fixed chronological list of old-word choices. -/
def records {w : ℕ} (a tick : Word w) : List (Word w) → List (RAMSerialization.WordRecord (w+1))
  | [] => []
  | old :: xs => pair a tick old ++ records (next a) (next tick) xs

/-- Private byte stream in low-bit-first word order. -/
def bytes {w : ℕ} (vs : List (Word w)) : List Bool := vs.flatMap BurstRAM.wordBits

/-- Iterated modulo-word address or time counter. -/
def advance {w : ℕ} (k : ℕ) (a : Word w) : Word w :=
  Nat.rec a (fun _ b => next b) k

theorem advance_succ {w : ℕ} (k : ℕ) (a : Word w) : advance (k+1) a = advance k (next a) := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg next ih

/-- A loop-ready bank, with an empty private input until the final reversal. -/
structure LoopReady {w : ℕ} (hw : 2 ≤ w+1) (H : ℕ) (a tick : Word w)
    (rs : List (RAMSerialization.WordRecord (w+1))) (rev : List Bool) (q : ℕ) (s : Stacks Port) : Prop where
  step : Ready hw H a tick rs rev s
  marks : s .marks = List.replicate q true
  width : s .width = List.replicate w true
  saved : s .saved = []
  input : s .privateInput = []

variable {w H q : ℕ} {hw : 2 ≤ w+1} {a tick : Word w}
    {rs : List (RAMSerialization.WordRecord (w+1))} {rev : List Bool} {s : Stacks Port}

/-- The deterministic removal of a length mark leaves the entire probe bank intact. -/
def afterPop (s : Stacks Port) (q : ℕ) : Stacks Port := Function.update s .marks (List.replicate q true)

omit [DecidableEq K] in
theorem LoopReady.pop (r : LoopReady hw H a tick rs rev (q+1) s) :
    LoopReady hw H a tick rs rev q (afterPop s q) :=
  ⟨⟨r.step.address,r.step.time,r.step.before,r.step.after,r.step.bytes,r.step.scratch,r.step.lifted,
      r.step.buffer,r.step.fields⟩, Function.update_self .., r.width, r.saved, r.input⟩

/-- The counter test consumes exactly one physical symbol and enters the word guess. -/
theorem consumeMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev (q+1) s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (guessLabel label .scan) (installStacks ports base (afterPop s q)) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_succ, List.head?_cons,
    List.tail_cons, Option.elim_some, installStacks_update hp] at h
  exact .cons h (.nil ..)

/-- The empty counter enters the final reversal without modifying any stack. -/
theorem emptyMark (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev 0 s) :
    StackRuns target 1 (label .test) (installStacks ports base s)
      (label (.finish finish.body.entry)) (installStacks ports base s) := by
  have h := StackStep.pop (s := installStacks ports base s) (k := ports .marks) (hr .test)
  simp only [installStacks_at hp, r.marks, List.replicate_zero, List.head?_nil,
    List.tail_nil, Option.elim_none, installStacks_update hp] at h
  have he : s .marks = [] := r.marks
  rw [← he, Function.update_eq_self] at h
  exact .cons h (.nil ..)

omit [DecidableEq K] in
/-- The embedded word guess begins in the supplied width template and empty old-word stack. -/
theorem guessInput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] []) = installStacks ports base s := by
  apply installStacks_eq (hp.comp guessPorts_injective)
  intro j
  cases j <;> simp [installStacks_at hp, guessPorts, TeamGuessWord.bank,
    r.width, r.saved, r.step.before]

/-- Each word guess changes only the old-word operand of the ambient bank. -/
theorem guessOutput (ports : Port → K) (hp : Function.Injective ports) (base : Stacks K)
    (r : LoopReady hw H a tick rs rev q s) (bits : List Bool) :
    installStacks (ports ∘ guessPorts) (installStacks ports base s)
      (TeamGuessWord.bank (List.replicate w true) [] bits) =
    installStacks ports base (Function.update s (word .before) bits) := by
  have e : Function.update (TeamGuessWord.bank (List.replicate w true) [] []) .out bits =
      TeamGuessWord.bank (List.replicate w true) [] bits := by funext j; cases j <;> rfl
  rw [← e, ← installStacks_update (hp.comp guessPorts_injective), guessInput ports hp base r,
    ← installStacks_update hp]
  rfl

/-- Deterministically emit the just-guessed word and prepare the next iteration. -/
theorem afterGuess (target : StackCode K R) (ports : Port → K) (hp : Function.Injective ports)
    (label : LoopState → R) (resume : R) (hr : ∀ q, target (label q) = rows ports label resume q)
    (base : Stacks K) (r : LoopReady hw H a tick rs rev q s) (old : Word w) (free : rs.length+2 ≤ 4*H) :
    ∃ n u, n ≤ 200*w+230 ∧
      StackRuns target n (guessLabel label .done) (installStacks ports base (Function.update s (word .before) (wordBits old)))
        (label .test) (installStacks ports base u) ∧
      LoopReady hw H (next a) (next tick) (rs++pair a tick old) ((wordBits old).reverse++rev) q u := by
  obtain ⟨n,u,hn,run,step,hm,hwidth,hs,hi⟩ := TeamBurstProbeStep.runs r.step old free
  exact ⟨n,u,hn,emitRun target ports hp label resume hr base run,
    step, hm.trans r.marks, hwidth.trans r.width, hs.trans r.saved, hi.trans r.input⟩

/-- The final reversal clears its scratch space and preserves the complete probe prefix. -/
theorem finalized_ready (r : LoopReady hw H a tick rs rev 0 s) :
    Ready hw H a tick rs [] (finalized s rev) :=
  ⟨r.step.address,r.step.time,r.step.before,r.step.after,rfl,r.step.scratch,r.step.lifted,
    r.step.buffer,r.step.fields⟩

end TeamBurstProbe

end BorderVNP
end Computability
end OAI

end
