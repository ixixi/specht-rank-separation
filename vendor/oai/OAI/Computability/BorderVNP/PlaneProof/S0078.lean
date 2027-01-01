module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0072
public import OAI.Computability.VPVNP.StructuredStackClock

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamLocalClockLoop

/-! # Clocked physical opcode dispatch at a processor boundary

The opcode and its source registers determine the burst length before any
arithmetic updates, probes, private calls or path choices. The live PC label
is retained on a refusal. A successful charge stores the first probe time and
then enters the project's physical opcode implementation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLocalClock.Loop

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff

variable {w p r k m : ℕ}

/-- Static kind of an instruction at the point where its tick guard runs. -/
inductive Kind (r : ℕ) where
  | accept | reject | ordinary | burst (length : Fin r)
  deriving Fintype

/-- Native halts and forbidden opcodes are terminal; private macros take their burst
length from the named live register. -/
def kind (P : TeamOpcode.Program p r k m) (pc : Fin p) : Kind r :=
  match P.tag pc with
  | .call _ _ len _ | .callReg _ _ len _ => .burst len
  | .sign .. => .ordinary
  | .native => match P.base.code pc with
    | .accept => .accept
    | .reject | .loadPrivate .. | .storePrivate .. | .returnState .. => .reject
    | _ => .ordinary

/-- A refusal retains the fetched PC for the successor; a checked opcode exit requests
the actual callback with its freshly prepared architectural state. -/
inductive Exit (p r m : ℕ) where
  | accepted | reject | handoff (pc : Fin p) | callback (out : TeamOpcode.Exit p r m)
  deriving Fintype

/-- All labels of the fixed pre-callback code. -/
inductive Label (P : TeamOpcode.Program p r k m) where
  | enter (pc : Fin p)
  | size (pc : Fin p) (len : Fin r) (q : SuccessorCap.State)
  | stage (pc : Fin p) (len : Fin r) (q : (stageLength (k := k) len).State)
  | check (pc : Fin p) (q : StepState)
  | clear (out : Exit p r m) (q : (clearMeter (r := r) (k := k)).State)
  | finish (pc : Fin p) (q : (finishCharge (r := r) (k := k)).State)
  | opcode (q : TeamOpcode.Dispatch.Label P)
  | exit (out : Exit p r m)
  deriving Fintype

private def sizePorts (len : Fin r) : TapeWord.ScanPort → Port r k
  | .left => .isa (.reg len)
  | .right => .maxBurst
  | .tmp => .meter (.work 0)
  | .out => .meter (.work 1)

private theorem sizePorts_inj (len : Fin r) : Function.Injective (sizePorts (k := k) len) := by
  intro u v he
  cases u <;> cases v <;> simp_all [sizePorts]

private def sizeLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) (len : Fin r) :
    SuccessorCap.State → Label P
  | .done ok => if ok then .stage pc len (stageLength len).body.entry else .exit .reject
  | q => .size pc len q

private def checkLabel {P : TeamOpcode.Program p r k m} (pc : Fin p) : StepState → Label P
  | .done .handoff => .clear (.handoff pc) clearMeter.body.entry
  | .done .reject => .clear .reject clearMeter.body.entry
  | .done .execute => .finish pc finishCharge.body.entry
  | q => .check pc q

private def opcodeLabel {P : TeamOpcode.Program p r k m} : TeamOpcode.Dispatch.Label P → Label P
  | .exit out => .exit (.callback out)
  | q => .opcode q

/-- The physical guard, charge, timestamp preparation and opcode dispatch share one table.
Its labels depend on the fixed program, not on the word width or processor length. -/
def rows (P : TeamOpcode.Program p r k m) : StackCode (Port r k) (Label P)
  | .enter pc => .goto (match kind P pc with
    | .accept => .exit .accepted
    | .reject => .exit .reject
    | .ordinary => .check pc (.guard (.scan false (.left true)))
    | .burst len => .size pc len (.left true))
  | .size pc len q => (SuccessorCap.code q).rename (sizePorts len) (sizeLabel pc len)
  | .stage pc len q => ((stageLength len).body.code q).rename id
      (fun u => u.elim (.check pc (.guard (.scan false (.left true)))) (.stage pc len))
  | .check pc q => (stepCode q).rename Port.meter (checkLabel pc)
  | .clear out q => (clearMeter.body.code q).rename id (fun u => u.elim (.exit out) (.clear out))
  | .finish pc q => (finishCharge.body.code q).rename id
      (fun u => u.elim (.opcode (.enter pc)) (.finish pc))
  | .opcode q => (TeamOpcode.Dispatch.rows P q).rename Port.isa opcodeLabel
  | .exit _ => .halt false

private theorem installRoutine {K Z : Type} [DecidableEq K] (routine : FiniteRoutine K) (C : StackCode K Z)
    (label : routine.State → Z) (exit : Z) (hc : ∀ q, C (label q) = (routine.body.code q).rename id
      (fun u => u.elim exit label)) {t : ℕ} {s b : Stacks K} (run : routine.Runs t s b) :
    StackRuns C t (label routine.body.entry) s exit b := by
  have h := run.lift id Function.injective_id (fun u => u.elim exit label) s (target := C) (by
    rintro (_ | q) hr
    · contradiction
    · exact hc q)
  have hi (v : Stacks K) : installStacks id s v = v := funext fun j => installStacks_at Function.injective_id s v j
  simpa only [hi, Option.elim_some, Option.elim_none] using h

/-- The literal word limit on a private read is checked against the actual live register
before entering the staging or metering code. -/
theorem size_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (8*w+2) (.size s.pc len (.left true)) (bank pub s H left elapsed max)
      (if s.reg len ≤ max then .stage s.pc len (stageLength len).body.entry else .exit .reject)
      (bank pub s H left elapsed max) := by
  have h := SuccessorCap.run_lift (sizePorts len) (sizePorts_inj len) (sizeLabel s.pc len)
    (target := rows P) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (bank pub s H left elapsed max)
    (show (wordBits (s.reg len)).length = (wordBits max).length by simp) rfl rfl
  change StackRuns (rows P) (8*(wordBits (s.reg len)).length+2) _ _
    (sizeLabel s.pc len (.done (decide (TapeWord.value (wordBits (s.reg len)) ≤ TapeWord.value (wordBits max))))) _ at h
  simpa only [length_wordBits, TapeWord.value_wordBits, sizeLabel, decide_eq_true_eq, Fin.le_def] using h

private theorem stage_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (len : Fin r) :
    StackRuns (rows P) (6*w+3) (.stage s.pc len (stageLength len).body.entry) (bank pub s H left elapsed max)
      (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed (s.reg len)) max []) :=
  installRoutine (stageLength (k := k) len) (rows P) (Label.stage s.pc len) _ (fun _ => rfl) (stageLength_runs ..)

private theorem check_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) :
    ∃ t ≤ 2*(8*w+2)+600*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max [])
      (checkLabel s.pc (.done (decision H.val left.val q.val)))
      (banks pub s.logged (if decision H.val left.val q.val = .execute then chargedRegisters H left elapsed q
        else chargeRegisters H left elapsed q) max []) := by
  obtain ⟨t, ht, hr⟩ := step_run H left elapsed q 0 []
  have h := hr.lift Port.meter (fun _ _ he => Port.meter.inj he) (checkLabel s.pc)
    (banks pub s.logged (chargeRegisters H left elapsed q) max []) (target := rows P) (by
      intro z hz; cases z with
      | guard | charge => rfl
      | done d => simp [stepCode] at hz)
  exact ⟨t, ht, by simpa only [install_meter, checkLabel] using h⟩

private theorem opcode_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (reg : Fin 6 → Word w) (max : Word w) (stamp : List Bool) :
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.opcode (.enter s.pc)) (banks pub s.logged reg max stamp)
      (.exit (.callback (TeamOpcode.prepare P pub s).1)) (banks pub (TeamOpcode.prepare P pub s).2 reg max stamp) := by
  obtain ⟨t, ht, run⟩ := TeamOpcode.Dispatch.step P pub s
  have h := run.lift Port.isa (fun _ _ he => Port.isa.inj he) opcodeLabel (banks pub s.logged reg max stamp)
    (target := rows P) (by intro q hq; cases q <;> first | rfl | simp [TeamOpcode.Dispatch.rows] at hq)
  exact ⟨t, ht, by simpa only [install_isa, opcodeLabel] using h⟩

/-- Exact callback and physical bank produced after guard/charge for one staged opcode.
A refused handoff restores the entire entry bank. -/
def afterGuard (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed q max : Word w) : Exit p r m × Stacks (Port r k) :=
  match decision H.val left.val q.val with
  | .handoff => (.handoff s.pc, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .execute => let prep := TeamOpcode.prepare P pub s
                (.callback prep.1, banks pub prep.2 (chargeRegisters (packed w (H.val-(1+q.val)))
                  (packed w (left.val-(1+q.val))) (packed w (elapsed.val+(1+q.val))) 0)
                  max (wordBits (packed w (elapsed.val+1))))

private theorem after_guard_run (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (H left elapsed q max : Word w) (safe : elapsed.val+left.val < 2^w) :
    ∃ t ≤ 1000*(w+1)^2, StackRuns (rows P) t (.check s.pc (.guard (.scan false (.left true))))
      (banks pub s.logged (chargeRegisters H left elapsed q) max []) (.exit (afterGuard P pub s H left elapsed q max).1)
      (afterGuard P pub s H left elapsed q max).2 := by
  obtain ⟨t, ht, hcheck⟩ := check_run P pub s H left elapsed q max
  cases hd : decision H.val left.val q.val with
  | handoff =>
    have hc := installRoutine clearMeter (rows P) (.clear (.handoff s.pc)) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | reject =>
    have hc := installRoutine clearMeter (rows P) (.clear .reject) _ (fun _ => rfl)
      (clearMeter_runs pub s.logged H left elapsed q 0 max [])
    simp only [hd, checkLabel, reduceCtorEq, ↓reduceIte] at hcheck
    exact ⟨t+2*(8*w+3), by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd, bank] using hcheck.trans hc⟩
  | execute =>
    obtain ⟨tf, hf, finish⟩ := finishCharge_runs pub s.logged H left elapsed q max hd safe
    have hfinish := installRoutine finishCharge (rows P) (.finish s.pc) _ (fun _ => rfl) finish
    obtain ⟨top, ho, hop⟩ := opcode_run P pub s _ max (wordBits (packed w (elapsed.val+1)))
    simp only [hd, checkLabel, ↓reduceIte] at hcheck
    exact ⟨t+tf+top, by nlinarith [Nat.zero_le (w*w)], by simpa only [afterGuard, hd] using (hcheck.trans hfinish).trans hop⟩

/-- Native terminal instructions bypass charging; all other instructions use the pre-fetched
length, and a private call above the read cap is rejected before entering the guard. -/
def result (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) : Exit p r m × Stacks (Port r k) :=
  match kind P s.pc with
  | .accept => (.accepted, bank pub s H left elapsed max)
  | .reject => (.reject, bank pub s H left elapsed max)
  | .ordinary => afterGuard P pub s H left elapsed 0 max
  | .burst len => if s.reg len ≤ max then afterGuard P pub s H left elapsed (s.reg len) max
    else (.reject, bank pub s H left elapsed max)

/-- One concrete fixed table guards the whole instruction, stamps its first probe tick
and dispatches it on the actual `ISA.configBank`. Local refusal, over-budget rejection,
and native halt all return their prescribed architecture without executing the opcode. -/
theorem step (P : TeamOpcode.Program p r k m) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (H left elapsed max : Word w) (safe : elapsed.val + left.val < 2^w) :
    ∃ t ≤ 1050*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (bank pub s H left elapsed max)
      (.exit (result P pub s H left elapsed max).1) (result P pub s H left elapsed max).2 := by
  cases hk : kind P s.pc with
  | accept | reject =>
    exact ⟨1, by nlinarith [Nat.zero_le (w*w)], by simp only [result, hk]; exact .cons (.goto (by simp [rows, hk])) (.nil ..)⟩
  | ordinary =>
    obtain ⟨t, ht, hrun⟩ := after_guard_run P pub s H left elapsed 0 max safe
    simp only [result, hk]
    exact ⟨t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hrun⟩
  | burst len =>
    have hs := size_run P pub s H left elapsed max len
    by_cases hb : s.reg len ≤ max
    · rw [ite_eq_left hb] at hs
      obtain ⟨t, ht, run⟩ := after_guard_run P pub s H left elapsed (s.reg len) max safe
      have all := (hs.trans (stage_run P pub s H left elapsed max len)).trans run
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+(6*w+3)+t+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) all⟩
    · rw [ite_eq_right hb] at hs
      simp only [result, hk, hb, ↓reduceIte]
      exact ⟨8*w+2+1, by nlinarith [Nat.zero_le (w*w)], .cons (.goto (by simp [rows, hk])) hs⟩

end TeamLocalClock.Loop

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPublicStartup

/-! # Public RAM registers from the remaining literal bits

The retained physical start-address word has one extra high bit for the paired sorting
records. The startup measures that word and drops one width marker before decoding the
public register bank. The rest of the literal remains available to the routing parser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPublicStartup

open VPVNP VPVNP.RAMTape VPVNP.BurstRAM

variable {w k : ℕ}

/-- Existing entry workspace and the logical public operand workspace. -/
abbrev Port (k : ℕ) := TeamTapeInput.Entry.Port ⊕ TeamPublicWords.Port k

private abbrev peek : Port k := .inl (.inl (.peek .input))
private abbrev start : Port k := .inl (.inr .start)
private abbrev width : Port k := .inr .width
private abbrev tmp : Port k := .inr .tmp

/-- The logical public-word reader consumes the literal remainder. -/
def readPort : TeamPublicWords.Port k → Port k
  | .input => peek
  | p => .inr p

private theorem read_injective : Function.Injective (readPort (k := k)) := by
  intro a b h; cases a <;> cases b <;> simp_all [readPort]

private def removeMarker : FiniteRoutine (Port k) :=
  FiniteRoutine.ofRoutine (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret)

/-- Measure the retained physical address width and decode each fixed public register. -/
def program (k : ℕ) : FiniteRoutine (Port k) :=
  ((WordCopy.mapWord tmp width (fun _ => true) start).followedBy removeMarker).followedBy
    ((TeamPublicWords.program k).onPorts readPort)

/-- The output of the fixed physical public-operand loader. -/
def loaded (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool) : Stacks (Port k)
  | .inl (.inl (.peek .input)) => tail
  | .inr .width => List.replicate w true
  | .inr (.pub i) => wordBits (pub i)
  | p => s p

/-- The loader reads its actual logical word width from the already decoded physical start
word. It consumes exactly the contiguous public fields and preserves the record buffer,
routing stream and all unrelated workspace. -/
theorem runs (s : Stacks (Port k)) (pub : Fin k → Word w) (tail : List Bool)
    (hs : (s start).length = w+1) (hi : s peek = TeamPublicWords.bytes pub ++ tail)
    (hw : s width = []) (ht : s tmp = []) (hp : ∀ i, s (.inr (.pub i)) = []) :
    (program k).Runs ((5*(w+1)+2+2) + (k*(6*w+2)+1)) s (loaded s pub tail) := by
  let marked := Function.update s width (List.replicate (w+1) true)
  let ready := Function.update s width (List.replicate w true)
  have measure : (WordCopy.mapWord tmp width (fun _ => true) start).Runs (5*(w+1)+2) s marked := by
    simpa only [hs, hw, marked, List.map_const', List.reverse_replicate, List.append_nil] using
      WordCopy.mapWord_run tmp width (fun _ => true) (show (start : Port k) ≠ tmp from by intro e; cases e)
        (by intro e; cases e) (by intro e; cases e) s ht
  have marker : marked width = true :: List.replicate w true := by simp [marked, List.replicate_succ]
  have one : (removeMarker (k := k)).Runs 2 marked ready := by
    change (Routine.popCase width (Routine.halt false) (Routine.halt false) Routine.ret).Runs 2 marked ready
    simpa only [marked, ready, Function.update_idem] using
      Routine.runs_popCase_true width (Routine.halt false) (Routine.halt false) Routine.ret marker
        (Routine.runs_ret (Function.update marked width (List.replicate w true)))
  let small := ready ∘ readPort
  have smallRun := TeamPublicWords.runs small pub tail (by simpa [small, ready, readPort] using hi)
    (by simp [small, ready, readPort]) (by simpa [small, ready, readPort] using ht)
    (fun i => by simpa [small, ready, readPort] using hp i)
  have read : ((TeamPublicWords.program k).onPorts readPort).Runs (k*(6*w+2)+1) ready (loaded s pub tail) := by
    apply (TeamPublicWords.program k).runs_onPorts_framed read_injective smallRun (fun _ => rfl)
    · intro p; cases p <;> simp [small, loaded, readPort, ready]
    · intro p h
      have hn := Ne.symm (h .input)
      have hwidth := Ne.symm (h .width)
      have hpub (i) := Ne.symm (h (.pub i))
      rcases p with p | p
      · rcases p with p | p
        · rcases p with p | p | _ | _ | _ <;> first | cases p <;> simp_all [readPort, loaded, ready, peek, width] | simp [loaded, ready]
        · rfl
      · cases p <;> simp_all [readPort, loaded, ready, peek, width]
  exact (measure.followedBy one).followedBy read

end TeamPublicStartup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRoute

/-! # Extracting the Batcher and boundary fields of the virtual blocks at a real owner

The comparison suffix has exactly forty bits per bucket unit, word bit, and cross-site
sorting layer. The two boundary records each have five words. Absent boundaries use the
canonical zero clamp. All supplied link bits are data for the actual post-pass, including
malformed encodings. A real owner with two virtual blocks uses the same cutter twice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes)

variable {d e w : ℕ}

/-- Comparator suffix in the exact layer/direction/record/bit order inspected by SitePost. -/
def comparisonBits (a : Fields d e w) (v : Word d) : List Bool :=
  (List.ofFn (incidentBits (embedFields a) v)).drop (16*w)

/-- Public size of the comparison payload, in bits. -/
def comparisonSize (d e w : ℕ) : ℕ := 40*2^e*w*(d+1).choose 2

@[simp] theorem comparisonBits_length (a : Fields d e w) (v : Word d) :
    (comparisonBits a v).length = comparisonSize d e w := by
  simp [comparisonBits, width_eq, comparisonSize]

/-- Serialized virtual-block link segment cut from the owner's interior stream. -/
def rowBits (a : Fields d e w) (v : Word d) : List Bool :=
  recordBytes (incoming a v) ++ (recordBytes (outgoing a v) ++ comparisonBits a v)

@[simp] theorem rowBits_length (a : Fields d e w) (v : Word d) :
    (rowBits a v).length = 10*w + comparisonSize d e w := by simp [rowBits]; omega

/-- Consume precisely one virtual block's routing segment. -/
def row (lane : Bool) : FiniteRoutine Port :=
  ((take lane .previous).followedBy (take lane .sent)).followedBy (take lane .comparisons)

/-- All time for the physical field cutters, including formation of their unary counters. -/
def rowTime (w L : ℕ) := 100*w+10*L+31

/-- The source advances, the three post-pass ports receive their bit streams, and all
other stacks keep their exact contents. -/
def routed (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) : Stacks Port :=
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  putField y lane .comparisons cmp rest

/-- Starting from any raw assignment, this virtual site receives exactly its predecessor,
successor and comparator payloads. A trailing second virtual block or any other fields
remain available to the owner's continuation. -/
theorem row_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    (row lane).Runs (rowTime w (comparisonSize d e w)) s (routed lane a v rest s) := by
  let prev := recordBytes (incoming a v)
  let sent := recordBytes (outgoing a v)
  let cmp := comparisonBits a v
  let x := putField s lane .previous prev (sent ++ (cmp ++ rest))
  let y := putField x lane .sent sent (cmp ++ rest)
  have h₁ := take_runs lane .previous s prev (sent ++ (cmp ++ rest))
    (by simpa [rowBits,prev,sent,cmp,List.append_assoc] using hin)
    (by simp [copies,template,prev,hw]) hmarks ht
  have h₂ := take_runs lane .sent x sent (cmp ++ rest)
    (by simp [x,putField]) (by simp [copies,template,x,putField,sent,hw])
    (by simpa [x,putField] using hmarks) (by simpa [x,putField] using ht)
  have h₃ := take_runs lane .comparisons y cmp rest
    (by simp [y,putField]) (by simp [copies,template,y,x,putField,cmp,hc])
    (by simpa [y,x,putField] using hmarks) (by simpa [y,x,putField] using ht)
  have h := (h₁.followedBy h₂).followedBy h₃
  simp only [prev,sent,cmp, Boundary.length_recordBytes,comparisonBits_length,copies] at h
  convert h using 1 <;> first | rfl | (unfold rowTime; omega)

/-- The source and public layout after routing. -/
theorem routed_frame (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    routed lane a v rest s source = rest ∧ routed lane a v rest s widthSource = s widthSource ∧
    routed lane a v rest s .suffixSize = s .suffixSize ∧
    ∀ p, routed lane a v rest s (.work p) = s (.work p) := by simp [routed, putField]

/-- Each named sorting port receives exactly its field. These equations allow the verifier
to identify its initial bank after a raw extraction, even when boundary tags are malformed. -/
theorem routed_fields (lane : Bool) (a : Fields d e w) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    let r := routed lane a v rest s
    r (.post lane SitePost.previousPort) = recordBytes (incoming a v) ++ s (.post lane SitePost.previousPort) ∧
    r (.post lane SitePost.sentPort) = recordBytes (outgoing a v) ++ s (.post lane SitePost.sentPort) ∧
    r (.post lane SitePost.incidentPort) = comparisonBits a v ++ s (.post lane SitePost.incidentPort) := by
  have h₁ : SitePost.incidentPort ≠ SitePost.previousPort := by decide
  have h₂ : SitePost.incidentPort ≠ SitePost.sentPort := by decide
  have h₃ : SitePost.sentPort ≠ SitePost.previousPort := by decide
  simp [routed, putField, Field.sink, h₁, h₂, h₃, h₁.symm, h₂.symm, h₃.symm]

/-- If two virtual blocks share an owner, one table dispatches their separate field banks
in succession. -/
def twoRows : FiniteRoutine Port := (row false).followedBy (row true)

/-- The two fields of each boundary and all Batcher records reach the correct virtual banks
with the same uniform clock, leaving any unrelated routing suffix in place. -/
theorem twoRows_runs (a : Fields d e w) (first second : Word d) (s : Stacks Port) (rest : List Bool)
    (hin : s source = rowBits a first ++ (rowBits a second ++ rest)) (hw : (s widthSource).length = w)
    (hc : (s .suffixSize).length = comparisonSize d e w) (hmarks : s (.work .count) = [])
    (ht : s (.work .tmp) = []) :
    twoRows.Runs (2*rowTime w (comparisonSize d e w)) s
      (routed true a second rest (routed false a first (rowBits a second ++ rest) s)) := by
  have h₁ := row_runs false a first s _ hin hw hc hmarks ht
  obtain ⟨hsource,hwidth,hsize,hwork⟩ := routed_frame false a first (rowBits a second ++ rest) s
  have h₂ := row_runs true a second _ rest hsource (hwidth ▸ hw) (hsize ▸ hc)
    ((hwork .count).trans hmarks) ((hwork .tmp).trans ht)
  simpa only [twoRows, two_mul] using h₁.followedBy h₂

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateValue

/-!
# Signed path value of the complete private call

For a private routine whose branches stop within a common native clock, the fixed
stack code, including binary input loading and clearing all private stacks, stops
on every branch and returns exactly the native signed path sum. The single stack
clock is linear in the input size and native time for fixed alphabet and tape count.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateValue

open TeamPrivateTape VPVNP.RAMTape

variable {Q Γ : Type} {m g d : ℕ}

/-- All branches, including rejecting ones, reach a native terminal by the given clock. -/
def Stops (P : Table Q d) : ℕ → Q → (Fin d → Track) → Prop
  | 0, _, _ => False
  | f+1, q, t => match P q (heads t) with
    | .halt .. => True
    | .one c => Stops P f c.next (c.apply t)
    | .two l r => Stops P f l.next (l.apply t) ∧ Stops P f r.next (r.apply t)

/-- The ordinary multitape stopping bound for all branches at the native symbol level. -/
def TapeStops (P : TapeTable Q Γ m) (blank : Γ) : ℕ → Q → (Fin m → SymbolTape Γ) → Prop
  | 0, _, _ => False
  | f+1, q, ts => match P q (fun i => (ts i).head) with
    | .halt .. => True
    | .one c => TapeStops P blank f c.next (c.apply blank ts)
    | .two l r => TapeStops P blank f l.next (l.apply blank ts) ∧ TapeStops P blank f r.next (r.apply blank ts)

/-- Translating the finite alphabet into synchronized tracks preserves the native branch
time bound exactly. -/
theorem track_stops_iff (a : Alphabet Γ g) (P : TapeTable Q Γ m) (f : ℕ) (q : Q)
    (ts : Fin m → SymbolTape Γ) :
    Stops (trackTable a P) f q (tracks a ts) ↔ TapeStops P a.blank f q ts := by
  induction f generalizing q ts with
  | zero => rfl
  | succ f ih =>
    have he : (fun i : Fin m => a.read (fun j => heads (tracks a ts) (finProdFinEquiv (i,j)))) =
        (fun i => (ts i).head) := by
      funext i
      simpa only [heads, tracks, Equiv.symm_apply_apply, SymbolTape.track] using a.read_bits (ts i).head
    rw [Stops, TapeStops]
    unfold trackTable
    rw [he]
    cases P q (fun i => (ts i).head) with
    | halt => rfl
    | one c =>
      change Stops (trackTable a P) f c.next ((c.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, ih]
    | two l r =>
      change Stops (trackTable a P) f l.next ((l.tracks a).apply (tracks a ts)) ∧
        Stops (trackTable a P) f r.next ((r.tracks a).apply (tracks a ts)) ↔ _
      rw [tracks_apply, tracks_apply, ih, ih]

/-- The compiler can spend this many elementary stack steps from a ready control, including
terminal cleanup. There are two private bit stacks per track. -/
def budget (f : ℕ) (t : Fin d → Track) : ℕ := f*(3*d+2) + cells t + 2*d + 3

private def ambient (t : Fin d → Track) : Stacks (Bool ⊕ Port d) :=
  Sum.elim (fun _ => []) (bank t)

variable (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m) (start : Q)

private theorem install_eq (t u : Fin (m*g) → Track) :
    installStacks Sum.inr (ambient t) (bank u) = ambient u := by
  funext k
  cases k with
  | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
  | inr p => exact installStacks_at Sum.inr_injective _ _ _

private theorem sweep (c : Command Q (m*g)) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (2*(m*g)+1)
      (.run (.inl (.sweep c 0 (heads t)))) (ambient t)
      (.run (.inl (.ready c.next (heads (c.apply t))))) (ambient (c.apply t)) := by
  have r := (sweep_run (trackTable a P) c t).lift Sum.inr Sum.inr_injective
    (TeamPrivateCompiler.Control.run ∘ Sum.inl) (ambient t) (target := TeamPrivateCompiler.code a digit i P start) (by
      intro q h
      change TeamPrivateFragment.rows (trackTable a P) Sum.inr TeamPrivateCompiler.Control.run TeamPrivateCompiler.Control.result (.inl q) = _
      cases hc : TeamPrivateTape.code (trackTable a P) q <;> simp_all [TeamPrivateFragment.rows])
  simpa only [install_eq, Function.comp_apply] using r

private theorem cleanup (o : Option Bool) (t : Fin (m*g) → Track) :
    StackRuns (TeamPrivateCompiler.code a digit i P start) (TeamPrivateCleanup.steps (bank t))
      (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) (ambient t)
      (.result o) (fun _ => []) := by
  have r := TeamPrivateCleanup.all_linked (TeamPrivateCompiler.code a digit i P start) Sum.inr Sum.inr_injective
    (fun z => .run (.inr (o,z))) (.result o) (ambient t) (fun _ => rfl)
  have he : installStacks Sum.inr (ambient t) (fun _ => []) = fun _ => [] := by
    funext k; cases k with
    | inl b => rw [installStacks_outside (hl := fun _ => Sum.inr_ne_inl)]; rfl
    | inr p => rw [installStacks_at Sum.inr_injective]
  rwa [he] at r

private theorem prepend_run {K R : Type*} [DecidableEq K] {C : StackCode K R} (neg : R → Bool)
    {n q s r u} (run : StackRuns C n q s r u) {fuel : ℕ} (hn : n ≤ fuel) {v : ℤ}
    (hv : StopsWithin C (fuel-n) r u ∧ TeamStack.paths C neg (fuel-n) r u = v) :
    StopsWithin C fuel q s ∧ TeamStack.paths C neg fuel q s = v := by
  obtain ⟨hs, hw⟩ := hv
  have he : fuel - n + n = fuel := Nat.sub_add_cancel hn
  exact ⟨he ▸ (run.stopsWithin_iff _).mpr hs, he ▸ (signedPaths_runs run _).trans hw⟩

/-- At a ready state, all branches stop and the returned path sum is the signed sum of
the multitape transition table. The cost includes the clearing of terminal workspace. -/
theorem ready_value (f : ℕ) (q : Q) (t : Fin (m*g) → Track)
    (stop : Stops (trackTable a P) f q t) (ticks : ℕ) (ht : budget f t ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.run (.inl (.ready q (heads t)))) (ambient t) = paths (trackTable a P) f q t := by
  induction f generalizing q t ticks with
  | zero => exact stop.elim
  | succ f ih =>
    let M := TeamPrivateCompiler.code a digit i P start
    have hh : 0 < ticks := by unfold budget at ht; omega
    obtain ⟨ticks, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have continuation (c : Command Q (m*g)) (hs : Stops (trackTable a P) f c.next (c.apply t)) :
        StopsWithin M ticks (.run (.inl (.sweep c 0 (heads t)))) (ambient t) ∧
          TeamStack.paths M TeamPrivateCompiler.negative ticks (.run (.inl (.sweep c 0 (heads t))))
            (ambient t) = paths (trackTable a P) f c.next (c.apply t) := by
      have hg := cells_apply_le c t
      have hleft : budget f (c.apply t) + (2*(m*g)+1) ≤ ticks := by
        unfold budget at ht ⊢
        rw [Nat.succ_mul] at ht
        omega
      exact prepend_run _ (sweep a digit i P start c t) (by omega) (ih _ _ hs _ (by omega))
    change StopsWithin M (ticks+1) (.run (.inl (.ready q (heads t)))) (ambient t) ∧
      TeamStack.paths M TeamPrivateCompiler.negative (ticks+1) (.run (.inl (.ready q (heads t))))
        (ambient t) = paths (trackTable a P) (f+1) q t
    cases h : (trackTable a P) q (heads t) with
    | halt accept sign =>
      let o : Option Bool := if accept then some sign else none
      have hrow : M (.run (.inl (.ready q (heads t)))) =
          .goto (.run (.inr (o, (TeamPrivateCleanup.all (Port (m*g))).body.entry))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code,
          TeamPrivateTape.negative, h, o]
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      have hfit : TeamPrivateCleanup.steps (bank t) < ticks := by
        unfold budget at ht
        rw [TeamPrivateCleanup.steps, bank_cells, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
        omega
      apply prepend_run _ (cleanup a digit i P start o t) hfit.le
      obtain ⟨left, hl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.sub_pos_of_lt hfit).ne'
      rw [hl]
      cases accept <;> cases sign <;>
        simp [o, StopsWithin, TeamStack.paths, TeamPrivateCompiler.code,
          TeamPrivateCompiler.negative, TeamTape.haltWeight]
    | one c =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .goto (.run (.inl (.sweep c 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      simpa only [StopsWithin, TeamStack.paths, paths, hrow, h] using continuation c stop
    | two l r =>
      have hrow : M (.run (.inl (.ready q (heads t)))) = .choose
          (.run (.inl (.sweep l 0 (heads t)))) (.run (.inl (.sweep r 0 (heads t)))) := by
        simp [M, TeamPrivateCompiler.code, TeamPrivateFragment.rows, TeamPrivateTape.code, h]
      simp only [Stops, h] at stop
      have ⟨sl, vl⟩ := continuation l stop.1
      have ⟨sr, vr⟩ := continuation r stop.2
      simp only [StopsWithin, TeamStack.paths, paths, hrow, h]
      exact ⟨⟨sl, sr⟩, by rw [vl, vr]⟩

/-- On arbitrary binary input the concrete loader, interpreter and cleanup code return
the exact signed path sum of the ordinary finite-alphabet multitape machine. -/
theorem input_value (bs : List Bool) (f : ℕ)
    (stop : TapeStops P a.blank f start (input a.blank digit i bs)) (ticks : ℕ)
    (ht : TeamPrivateInput.steps g bs + budget f (tracks a (input a.blank digit i bs)) ≤ ticks) :
    StopsWithin (TeamPrivateCompiler.code a digit i P start) ticks (.load .start) (TeamPrivateInput.initial bs) ∧
      TeamStack.paths (TeamPrivateCompiler.code a digit i P start) TeamPrivateCompiler.negative ticks
        (.load .start) (TeamPrivateInput.initial bs) = tapePaths P a.blank f start (input a.blank digit i bs) := by
  let entry (bits : Fin (m*g) → Bool) : TeamPrivateCompiler.Control Q m g := .run (.inl (.ready start bits))
  have load := TeamPrivateInput.native_runs a digit i bs (TeamPrivateCompiler.code a digit i P start) .load entry (by
    intro q h
    cases q <;> first | rfl | simp [TeamPrivateInput.code] at h)
  rw [← track_paths]
  apply prepend_run _ load (by omega)
  exact ready_value a digit i P start _ _ _ ((track_stops_iff ..).mpr stop) _ (by omega)

end TeamPrivateValue

end BorderVNP
end Computability
end OAI

end
