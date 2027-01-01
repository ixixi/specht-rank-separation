module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0045
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.VPVNP.RAMTapeSuccessorEnds
public import OAI.Computability.BorderVNP.PlaneProof.S0036
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0046

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamGuessReplay

/-! # Exact choice-bit consumption of a team word guess

A guessed previous word has one binary spelling. The spelling is consumed by the actual
named-stack rows, with all continuation choices left untouched. Its reverse is the order
in which bits were pushed on the result stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamGuessWord

open VPVNP.RAMTape TeamPrivateFragment

variable {K Q : Type} [DecidableEq K]

private theorem set_bank (w s out bits : List Bool) (p : Port) :
    Function.update (bank w s out) p bits = match p with
      | .width => bank bits s out | .saved => bank w bits out | .out => bank w s bits := by
  funext j; cases p <;> cases j <;> rfl

private theorem collect (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w data saved out suffix : List Bool) (len : data.length = w.length) :
    StackRuns (replay target) (4*w.length+1) (labels .scan, data++suffix) (installStacks ports base (bank w saved out))
      (labels .restore, suffix) (installStacks ports base (bank [] (w.reverse++saved) (data.reverse++out))) := by
  induction w generalizing data saved out with
  | nil =>
    have he : data = [] := List.length_eq_zero_iff.mp len
    subst data
    simp only [List.length_nil, Nat.mul_zero, Nat.zero_add, List.nil_append, List.reverse_nil]
    refine .cons (.pop (k := ports .width) (f := fun b => (labels (b.elim .restore .save), suffix)) ?_) ?_
    · simp [replay, rows .scan (by decide), code, Function.comp_def]
    · simp only [installStacks_at hp, bank, List.head?_nil, List.tail_nil, Option.elim_none, installStacks_update hp, set_bank]
      exact .nil ..
  | cons a w ih =>
    cases data with
    | nil => simp at len
    | cons b data =>
      have step := ih data (a::saved) (b::out) (by simpa using len)
      rw [List.length_cons, show 4*(w.length+1)+1 = ((((4*w.length+1)+1)+1)+1)+1 by omega]
      let rest := data++suffix
      change StackRuns (replay target) _ (labels .scan, b::rest) _ _ _
      refine .cons (.pop (k := ports .width) (f := fun z => (labels (z.elim .restore .save), b::rest)) ?_) ?_
      · simp [replay, rows .scan (by decide), code, Function.comp_def]
      simp only [installStacks_at hp, bank, List.head?_cons, List.tail_cons, Option.elim_some,
        installStacks_update hp, set_bank]
      refine .cons (.push (k := ports .saved) (b := a) (q' := (labels .choose, b::rest)) ?_) ?_
      · simp [replay, rows (.save a) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank]
      refine .cons (.goto (q' := (labels (.write b), rest)) ?_) ?_
      · cases b <;> simp [replay, rows .choose (by decide), code]
      refine .cons (.push (k := ports .out) (b := b) (q' := (labels .scan, rest)) ?_) ?_
      · simp [replay, rows (.write b) (by simp), code]
      simp only [installStacks_at hp, bank, installStacks_update hp, set_bank, List.reverse_cons, List.append_assoc, List.singleton_append]
      exact step

/-- The real choice tape spells the old word in reverse push order. The template word is
restored and exactly those bits are consumed before the caller regains control. -/
theorem replay_runs (target : StackCode K Q) (ports : Port → K) (hp : Function.Injective ports)
    (labels : State → Q) (base : Stacks K) (rows : ∀ q, q ≠ .done → target (labels q) = (code q).rename ports labels)
    (w value suffix : List Bool) (len : value.length = w.length) :
    StackRuns (replay target) (6*w.length+2) (labels .scan, value.reverse++suffix)
      (installStacks ports base (bank w [] [])) (labels .done, suffix)
      (installStacks ports base (bank w [] value)) := by
  have start := collect target ports hp labels base rows w value.reverse [] [] suffix (by simpa using len)
  have restore := (restore_run [] w.reverse value).lift ports hp labels base
    (fun q h => rows q (fun e => by subst q; contradiction))
  simp only [List.reverse_reverse, List.append_nil, List.length_reverse] at start restore
  have h := start.trans (replay_segment restore suffix)
  simpa only [show 4*w.length+1+(2*w.length+1) = 6*w.length+2 by omega] using h

end TeamGuessWord

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamLink

/-! # Installing deterministic and choice-tracked stack fragments in the team validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamLink

open VPVNP.RAMTape TeamPrivateFragment

variable {K L Q R : Type} [DecidableEq K] [DecidableEq L]

/-- A normal return from an installed finite routine enters the caller's continuation at
the same clock tick. Ports outside the embedding retain their contents. -/
theorem routine {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (label : rt.State → R)
    (resume : R) (base : Stacks L)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename ports (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) (installStacks ports base s) resume (installStacks ports base out) := by
  have h := run.lift ports hp (fun q => q.elim resume label) base (by
    rintro (_ | q) hc
    · contradiction
    · exact rows q)
  exact h

/-- Link a same-port routine without changing its stack representation. -/
theorem routine_id {rt : FiniteRoutine K} {t : ℕ} {s out : Stacks K} (run : rt.Runs t s out)
    (target : StackCode K R) (label : rt.State → R) (resume : R)
    (rows : ∀ q, target (label q) = (rt.body.code q).rename id (fun next => next.elim resume label)) :
    StackRuns target t (label rt.body.entry) s resume out := by
  have e (z : Stacks K) : installStacks id s z = z := funext fun i => installStacks_at Function.injective_id s z i
  simpa only [e] using routine run target id Function.injective_id label resume s rows

/-- A fragment replay can be embedded in a larger nondeterministic machine with precisely
the same consumed choice prefix, including when its normal halt becomes a continuation. -/
theorem replay_lift {src : StackCode K Q} {t q bs s q' rest out}
    (run : StackRuns (replay src) t (q,bs) s (q',rest) out)
    (target : StackCode L R) (ports : K → L) (hp : Function.Injective ports) (labels : Q → R) (base : Stacks L)
    (rows : ∀ q, (src q).returns = false → target (labels q) = (src q).rename ports labels) :
    StackRuns (replay target) t (labels q,bs) (installStacks ports base s) (labels q',rest) (installStacks ports base out) := by
  let rename (p : Q × List Bool) := (labels p.1, p.2)
  apply run.lift ports hp rename base
  rintro ⟨q, bs⟩ h
  have hc : (src q).returns = false := by
    cases hs : src q <;> first | rfl | simp [replay, hs] at h
  rw [show rename (q,bs) = (labels q,bs) from rfl, replay, rows q hc, replay]
  cases hs : src q <;> simp only [StackOp.rename, Function.comp_def, rename, id_eq]
  cases bs <;> simp; split <;> rfl

end TeamLink

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamOpcodeDispatch

/-! # Physical word instructions in a signed RAM block

The fixed control dispatches each native arithmetic instruction on bit stacks. Division and
remainder first scan and restore the *original* divisor, including when it is also the output
register. Binary guesses, shared-memory loads/stores and private calls reach distinct typed
exits. No instruction consults shared memory during this preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamOpcode.Dispatch

open VPVNP.RAMTape VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {p r k m w : ℕ}

/-- Control states for the ordinary dispatcher, the divisor check and its typed exits. -/
inductive Label (P : Program p r k m) where
  | enter (pc : Fin p)
  | preflight (pc : Fin p) (operand : Fin r) (q : SuccessorEnds.State)
  | select (idReg address length : Fin r) (next : Fin p) (q : TeamOpcodeSelect.State m)
  | isa (q : ISA.State P.base)
  | exit (out : Exit p r m)
  deriving Fintype

/-- The arithmetic preparation table, independent of the runtime word width. -/
def rows (P : Program p r k m) : StackCode (ISA.Port r k) (Label P)
  | .enter pc => match P.tag pc with
    | .sign b next => .goto (.exit (.sign b next))
    | .call j a l next => .goto (.exit (.call j a l next))
    | .callReg idReg a l next => .goto (.select idReg a l next .enter)
    | .native => let i := P.base.code pc
                 if permitted i then match divisor i with
                   | some y => .goto (.preflight pc y (.read false false))
                   | none => .goto (.isa (ISA.entry P.base pc))
                 else .goto (.exit (.native .reject))
  | .preflight pc _ (.done _ nz) =>
    .goto (if nz then .isa (ISA.entry P.base pc) else .exit (.native .reject))
  | .preflight pc operand q =>
    (SuccessorEnds.code (.reg operand) (.work 15) q).rename id (Label.preflight pc operand)
  | .select _ a l next (.done j) => .goto (.exit (selectedExit j a l next))
  | .select idReg a l next q => (TeamOpcodeSelect.code m idReg q).rename id (Label.select idReg a l next)
  | .isa q => match ISA.resume? P.base q with
    | none => (ISA.code P.base q).rename id Label.isa
    | some cb => .goto (.exit (.native cb))
  | .exit _ => .halt true

private theorem install_id {K : Type*} (base small : Stacks K) : installStacks id base small = small := by
  funext i; exact installStacks_at Function.injective_id ..

private theorem native_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let i := P.base.code s.pc
    let cb := ISA.exitFor i ((ISA.jumpTest i s.logged).getD false)
    ∃ t ≤ 100*(w+1)^2 + 3, StackRuns (rows P) t (.isa (ISA.entry P.base s.pc))
      (ISA.configBank pub s.logged) (.exit (.native cb)) (ISA.configBank pub (ISA.post i pub s.logged)) := by
  intro i cb
  obtain ⟨t, ht, run⟩ := ISA.dispatch_step P.base pub s.logged
  have hc (q) (h : (ISA.code P.base q).returns = false) :
      rows P (.isa q) = (ISA.code P.base q).rename id Label.isa := by
    simp only [rows, ISA.resume_none_of_continuing _ _ h]
  have lifted := run.lift id Function.injective_id Label.isa (ISA.configBank pub s.logged) hc
  simp only [install_id] at lifted
  let b := ISA.configBank pub (ISA.post i pub s.logged)
  have last : StackRuns (rows P) 1 (.isa (ISA.callback P.base cb)) b (.exit (.native cb)) b :=
    .cons (.goto (by simp [rows])) (.nil ..)
  change t ≤ 100*(w+1)^2*(0+1)+2 at ht
  exact ⟨t+1, by omega, lifted.trans last⟩

private theorem preflight_run (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) (y : Fin r) :
    let z := s.reg y
    let endLabel : Label P := if z ≠ 0 then .isa (ISA.entry P.base s.pc) else .exit (.native .reject)
    StackRuns (rows P) (4*w+3) (.preflight s.pc y (.read false false)) (ISA.configBank pub s.logged)
      endLabel (ISA.configBank pub s.logged) := by
  intro z endLabel
  let bank := ISA.configBank pub s.logged
  let scanner := SuccessorEnds.code (ISA.Port.reg y : ISA.Port r k) (.work 15)
  have hc (q) (h : (scanner q).returns = false) :
      rows P (.preflight s.pc y q) = (scanner q).rename id (Label.preflight s.pc y) := by
    cases q <;> first | rfl | contradiction
  have hr := SuccessorEnds.word_run (ISA.Port.reg y) (.work 15) (by intro h; cases h) bank z rfl rfl
  have lift := hr.lift id Function.injective_id (Label.preflight s.pc y) bank hc
  simp only [install_id] at lift
  have hz : decide (0 < z.val) = decide (z ≠ 0) := by simp [Fin.pos_iff_ne_zero]
  have tail : StackRuns (rows P) 1 (.preflight s.pc y (.done (decide (z.val+1 < 2^w)) (decide (0<z.val))))
      bank endLabel bank := by
    refine .cons (.goto ?_) (.nil ..)
    simp only [rows, hz, decide_eq_true_eq, endLabel]
  exact lift.trans tail

/-- The actual named-stack table produces the native instruction's signed/probe/call exit
and the correct post-instruction register bank in a quadratic number of elementary steps. -/
theorem step (P : Program p r k m) (pub : Fin k → Word w) (s : State w p r) :
    let prepared := prepare P pub s
    ∃ t ≤ 110*(w+1)^2, StackRuns (rows P) t (.enter s.pc) (ISA.configBank pub s.logged)
      (.exit prepared.1) (ISA.configBank pub prepared.2) := by
  intro result
  have spare : 4*w + 7 ≤ 10*(w+1)^2 := by nlinarith [Nat.zero_le (w*w)]
  have cap : 1 ≤ 110*(w+1)^2 := by nlinarith
  cases tag : P.tag s.pc with
  | sign b pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | call j a l pc =>
    simp only [result, prepare, tag]
    exact ⟨1, cap, .cons (.goto (by simp [rows, tag])) (.nil ..)⟩
  | callReg idReg addr len pc =>
    let bank := ISA.configBank pub s.logged
    let j := TeamOpcodeSelect.select m (s.reg idReg).val
    have run := TeamOpcodeSelect.run_linked m idReg bank (s.reg idReg) rfl rfl
      (rows P) (Label.select idReg addr len pc) (by
        intro q hc; cases q <;> first | rfl | simp [TeamOpcodeSelect.code] at hc)
    have first : StackRuns (rows P) 1 (.enter s.pc) bank (.select idReg addr len pc .enter) bank :=
      .cons (.goto (by simp [rows,tag])) (.nil ..)
    have last : StackRuns (rows P) 1 (.select idReg addr len pc (.done j)) bank (.exit (selectedExit j addr len pc)) bank :=
      .cons (.goto rfl) (.nil ..)
    exact ⟨1+(4*w+6)+1,by nlinarith [Nat.zero_le (w*w)],by simpa only [result,prepare,tag] using (first.trans run).trans last⟩
  | native =>
    let i := P.base.code s.pc
    by_cases allow : permitted i = true
    · cases hd : divisor i with
      | none =>
        have hg : enabled i s = true := by simp [enabled, allow, hd]
        obtain ⟨t, ht, run⟩ := native_run P pub s
        refine ⟨t+1, by nlinarith, .cons (.goto (q' := .isa (ISA.entry P.base s.pc)) ?_) ?_⟩
        · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
        · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, ↓reduceIte] using run
      | some y =>
        have pre := preflight_run P pub s y
        dsimp only at pre
        have hg : enabled i s = decide (s.reg y ≠ 0) := by simp [enabled, allow, hd]
        by_cases nz : s.reg y ≠ 0
        · obtain ⟨t, ht, run⟩ := native_run P pub s
          refine ⟨(4*w+3+t)+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · rw [ite_eq_left nz] at pre
            have valid : enabled i s = true := hg.trans (decide_eq_true nz)
            simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, valid, ↓reduceIte] using pre.trans run
        · refine ⟨4*w+3+1, by nlinarith, .cons (.goto (q' := .preflight s.pc y (.read false false)) ?_) ?_⟩
          · simp only [rows, tag, ← show i = P.base.code s.pc from rfl, allow, ↓reduceIte, hd]
          · simpa only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, nz, decide_false,
              Bool.false_eq_true, ↓reduceIte] using pre
    · have dis : permitted i = false := Bool.eq_false_iff.mpr allow
      have hg : enabled i s = false := by simp [enabled, dis]
      refine ⟨1, cap, .cons (.goto (q' := .exit (.native .reject)) ?_) ?_⟩
      · simp only [rows, tag]; change (if permitted i then _ else _) = _; simp [dis]
      · simp only [result, prepare, tag, ← show i = P.base.code s.pc from rfl, hg, Bool.false_eq_true, ↓reduceIte]
        exact .nil ..

end TeamOpcode.Dispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamPrivateCall

/-!
# Private tape calls in the signed team RAM

A private routine receives the concatenation of the fixed-width binary words it
read. At a signed halt it returns its weight to the outer RAM. The exact list
of branch choices is passed only to that routine.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamPrivateCall

open TeamPrivateTape TeamPrivateFragment VPVNP.RAMTape
open VPVNP.BurstRAM (Word)

variable {Q Γ S : Type*} {w m g d : ℕ}

/-- Replay an exact private choice tape for at most `fuel` native steps, counting
the final halt check. Running out of fuel or bits, or leaving surplus bits, rejects. -/
def evaluate (P : Table Q d) : ℕ → Q → (Fin d → Track) → List Bool → Option (Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | f+1, q, t, bits => match P q (heads t) with
    | .halt accept neg => if bits = [] then some (if accept then some neg else none, t) else none
    | .one c => evaluate P f c.next (c.apply t) bits
    | .two l r => match bits with
      | [] => none
      | b :: tail => let c := if b then r else l; evaluate P f c.next (c.apply t) tail

/-- Successful native replay yields an exact bounded path with all private choices. -/
theorem evaluate_spec {P : Table Q d} {fuel q t bits out u}
    (h : evaluate P fuel q t bits = some (out,u)) :
    ∃ n < fuel, Run P n q t bits out u := by
  induction fuel generalizing q t bits with
  | zero => simp [evaluate] at h
  | succ f ih =>
    cases ht : P q (heads t) with
    | halt a s =>
      by_cases hb : bits = []
      · subst bits
        obtain ⟨rfl, rfl⟩ : (if a then some s else none) = out ∧ t = u := by simpa [evaluate, ht] using h
        exact ⟨0, Nat.zero_lt_succ _, .stop ht⟩
      · simp [evaluate, ht, hb] at h
    | one c =>
      obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
      exact ⟨n+1, Nat.succ_lt_succ hn, .one ht hr⟩
    | two l r =>
      cases bits with
      | nil => simp [evaluate, ht] at h
      | cons b bs =>
        obtain ⟨n, hn, hr⟩ := ih (by simpa [evaluate, ht] using h)
        exact ⟨n+1, Nat.succ_lt_succ hn, .two b ht hr⟩

/-- Every native path is accepted by the choice-tape decoder at all sufficient clocks. -/
theorem evaluate_of_run {P : Table Q d} {n q t bits out u} (r : Run P n q t bits out u)
    {fuel : ℕ} (hf : n < fuel) : evaluate P fuel q t bits = some (out,u) := by
  induction r generalizing fuel with
  | stop h => cases fuel <;> simp_all [evaluate]
  | one h _ ih => cases fuel <;> simp_all [evaluate]
  | two b h _ ih => cases fuel <;> simp_all [evaluate]

/-- Little-endian fixed-width encoding of the words supplied to one private call. -/
def inputBits (vs : List (Word w)) : List Bool :=
  vs.flatMap (fun x => List.ofFn (fun i : Fin w => x.val.testBit i.val))

/-- Input preparation uses exactly the advertised word width per probe. -/
theorem inputBits_length (vs : List (Word w)) : (inputBits vs).length = vs.length * w := by
  induction vs with
  | nil => simp [inputBits]
  | cons v vs ih =>
    change (List.ofFn (fun i : Fin w => v.val.testBit i.val) ++ inputBits vs).length = (vs.length+1)*w
    rw [List.length_append, List.length_ofFn, ih, Nat.succ_mul, Nat.add_comm]

/-- Decode the three possible terminal weights. -/
def sign : Option Bool → TeamRAM.Sign
  | none => .zero
  | some false => .plus
  | some true => .minus

/-- Actual finite-alphabet private routine as a RAM instruction. The original outer
register state fixes its address, read length and next state. Private tapes are
unavailable to the resumed RAM. -/
noncomputable def call (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) : TeamRAM.Instr w S :=
  .call address len (fun vs bits =>
    let t := tracks a (input a.blank digit i (inputBits vs))
    (evaluate (trackTable a P) fuel entry t bits).map (fun result => sign result.1)) next

/-- The RAM's private transition accepts precisely the signed native paths on the
read interval. The resulting outer state is its prescribed continuation. -/
theorem call_advance_iff (a : Alphabet Γ g) (digit : Bool → Γ) (i : Fin m) (P : TapeTable Q Γ m)
    (entry : Q) (fuel : ℕ) (address : Word w) (len : ℕ) (next : S) (vs : List (Word w))
    (bits : List Bool) (result : TeamRAM.Sign) :
    (call a digit i P entry fuel address len next).advance bits vs = some (next, result) ↔
      vs.length = len ∧ ∃ n < fuel, ∃ o u,
        Run (trackTable a P) n entry (tracks a (input a.blank digit i (inputBits vs))) bits o u ∧
          sign o = result := by
  simp only [call, TeamRAM.Instr.advance]
  split
  · rename_i hl
    rw [and_iff_right hl]
    cases he : evaluate (trackTable a P) fuel entry (tracks a (input a.blank digit i (inputBits vs))) bits with
    | none =>
      simp only [Option.map_none, reduceCtorEq, false_iff]
      rintro ⟨n, hn, o, u, hrun, _⟩
      rw [evaluate_of_run hrun hn] at he
      contradiction
    | some outcome =>
      obtain ⟨o, u⟩ := outcome
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and]
      constructor
      · intro hs
        obtain ⟨n, hn, hrun⟩ := evaluate_spec he
        exact ⟨n, hn, o, u, hrun, hs⟩
      · rintro ⟨n, hn, o', u', hrun, hs⟩
        have heq := Option.some.inj (he.symm.trans (evaluate_of_run hrun hn))
        exact (congrArg sign (congrArg Prod.fst heq)).trans hs
  · rename_i hl; simp [hl]

end TeamPrivateCall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputEntry

/-! # From the processor tape alone to its initialized record buffer

In the pinned literal, the public starting address follows the two cut lengths. It is
a padded binary word of width `w`. The public buffer capacity follows as a compact
binary field. This single instruction table starts on the raw tape with empty workspace,
decodes the four public fields, prepares the cursor and buffer, and emits the physical
pairs from the entire RAM initialization segment. The interior routing bytes survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput.Entry

open VPVNP BurstRAM RAMTape RAMSerialization TeamTapeInputEmit.Setup

/-- Parser workspace, public staging parameters and physical record buffer. -/
abbrev Port := TeamTapeInput.Port ⊕ TeamTapeInputEmit.Setup.Port

private abbrev peekPort : Port := .inl (.peek .input)
private abbrev dataPort : Port := .inl (.cut .header)
private abbrev incidentPort : Port := .inl (.cut .incident)

/-- The emitter consumes the extracted initialization segment directly from the parser. -/
def setupPort : TeamTapeInputEmit.Setup.Port → Port
  | .emit .bits => dataPort
  | p => .inr p

private theorem setup_injective : Function.Injective setupPort := by
  intro i j h
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    first | cases i <;> cases j <;> simp_all [setupPort] | cases i <;> simp_all [setupPort] |
      cases j <;> simp_all [setupPort] | simp_all [setupPort]

private def taggedPorts (dst : Port) : Option Unit → Port
  | none => peekPort
  | some _ => dst

private def tagged (dst : Port) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts dst)

private theorem tagged_runs (dst : Port) (hd : dst ≠ peekPort) (s : Stacks Port) (bs tail : List Bool)
    (hin : s peekPort = Evaluator.InputBank.fieldBits bs ++ tail) (hs : s dst = []) :
    (tagged dst).Runs (3*bs.length+1) s (Function.update (Function.update s peekPort tail) dst bs) := by
  have inj : Function.Injective (taggedPorts dst) := by
    rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed inj
    (Evaluator.InputBank.readField_runs () bs tail (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame, hd.symm]
  · intro p hp
    have h₁ : p ≠ peekPort := fun e => hp none e.symm
    have h₂ : p ≠ dst := fun e => hp (some ()) e.symm
    simp [h₁, h₂]

private def decodePorts : AffinePin.Index.Port → Port
  | .bits => .inl .bits
  | .high => .inl .high
  | .index => .inr .bucket
  | .tmp => .inl .scratch

/-- Parse both public staging fields, expanding the bucket capacity to a unary tally. -/
def readSetup : FiniteRoutine Port :=
  ((tagged (.inr .start)).followedBy (tagged (.inl .bits))).followedBy
    (AffinePin.Index.decode.onPorts decodePorts)

/-- Public staging fields as they appear in the literal, before any variable literal bits. -/
def setupBits (w n a H : ℕ) : List Bool :=
  Evaluator.InputBank.fieldBits (BurstRAM.wordBits (TeamTapeInputEmit.word w a)) ++
    Evaluator.InputBank.fieldBits (TeamTapeInput.digits n H)

/-- The full deterministic public-input and initialization procedure. -/
def program : FiniteRoutine Port :=
  ((TeamTapeInput.program.onPorts Sum.inl).followedBy readSetup).followedBy
    ((TeamTapeInputEmit.Setup.setup.onPorts setupPort).followedBy
      (TeamTapeInputEmit.program.onPorts (setupPort ∘ TeamTapeInputEmit.Setup.Port.emit)))

private theorem readSetup_runs (w n a H : ℕ) (hH : H ≤ n)
    (tail : List Bool) (s : Stacks Port) (hin : s peekPort = setupBits w n a H ++ tail)
    (hs : s (.inr .start) = []) (hb : s (.inl .bits) = []) (hh : s (.inl .high) = [])
    (ht : s (.inl .scratch) = []) (hc : s (.inr .bucket) = []) :
    let u := Function.update (Function.update (Function.update s peekPort tail)
      (.inr .start) (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
    ∃ t ≤ 3*w + 9*Nat.clog 2 (n+1) + 7*H+4, readSetup.Runs t s u := by
  intro u
  let addr := BurstRAM.wordBits (TeamTapeInputEmit.word w a)
  let bs := TeamTapeInput.digits n H
  let m := Function.update (Function.update s peekPort (Evaluator.InputBank.fieldBits bs ++ tail)) (.inr .start) addr
  let z := Function.update (Function.update m peekPort tail) (.inl .bits) bs
  have first := tagged_runs (.inr .start) (by decide) s addr (Evaluator.InputBank.fieldBits bs ++ tail)
    (by simpa [setupBits, addr, bs, List.append_assoc] using hin) hs
  have second := tagged_runs (.inl .bits) (by decide) m bs tail rfl (by simpa [m] using hb)
  obtain ⟨t, htime, dec⟩ := AffinePin.Index.decode_runs bs
  have hv : TapeWord.value bs = H := TeamTapeInput.digits_value hH
  rw [hv] at dec htime
  have run : (AffinePin.Index.decode.onPorts decodePorts).Runs t z u := by
    apply AffinePin.Index.decode.runs_onPorts_framed (by decide : Function.Injective decodePorts) dec
    · intro i; cases i <;> simp [z, m, decodePorts, AffinePin.Index.bank, hh, hc, ht]
    · intro i; cases i <;> simp [u, decodePorts, AffinePin.Index.bank, hb, hh, ht]
    · intro k hk
      have kb : k ≠ .inl .bits := fun e => hk .bits e.symm
      have kc : k ≠ .inr .bucket := fun e => hk .index e.symm
      by_cases kp : k = peekPort <;> by_cases ka : k = .inr .start <;>
        simp_all [z, m, u, addr]
  refine ⟨_, ?_, (first.followedBy second).followedBy run⟩
  simp only [addr, bs, TeamTapeInput.digits, length_wordBits] at htime ⊢
  omega

/-- Exact physical startup from the raw tape, with no preloaded cursor, buffer or width.
The caller can now append its ordinary/burst probe records and subsequently close and sort
the same buffer. The retained routing bits are independently available to that caller. -/
theorem runs {w : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program) (n t₀ a H : ℕ)
    (free pins routing : List Bool) (exterior : List (List Bool)) (hH : H ≤ n)
    (hf : (UniversalMachine.programPrefix p).length + 4*Nat.clog 2 (n+1)+2 +
      (setupBits w n a H ++ free).length = t₀)
    (hsize : t₀+exterior.flatten.length+pins.length+routing.length ≤ n) :
    let m := t₀+exterior.flatten.length+pins.length
    let pub := TeamTapeInput.parameters (TeamTapeInput.digits n m) (TeamTapeInput.digits n routing.length)
    let literal := UniversalMachine.programPrefix p ++ pub ++ (setupBits w n a H ++ free)
    let data := TeamTapeInput.inputData literal exterior pins
    let pad := List.replicate (n-(m+routing.length)) false
    let raw := data ++ routing ++ pad
    2*(a+data.length) ≤ 2^w → 2*data.length ≤ 4*H →
    ∃ t out, t ≤ 46*n+19 + (3*w + 9*Nat.clog 2 (n+1) + 7*H+4) +
        (10*w+20*H+13 + TeamTapeInputEmit.budget w data.length) ∧
      program.Runs t (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) out ∧
      TeamTapeInputEmit.Ready hw H (a+data.length) [] (TeamTapeInputEmit.records w a data)
        (out ∘ setupPort ∘ TeamTapeInputEmit.Setup.Port.emit) ∧ out incidentPort = routing ∧
      out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) ∧
      out peekPort = free ++ exterior.flatten ++ pins ++ routing ++ pad ∧
      out (.inl .bits) = [] ∧ out (.inl .high) = [] ∧ out (.inl .scratch) = [] ∧
      out (.inr .bucket) = List.replicate H true := by
  intro m pub lit data pad raw fits cap
  let tail := free ++ exterior.flatten ++ pins ++ routing ++ pad
  let parsed := TeamTapeInput.loaded (UniversalMachine.programPrefix p) (setupBits w n a H ++ tail) data routing
  let s : Stacks Port := Sum.elim parsed (fun _ => [])
  obtain ⟨_, _, t, htime, run⟩ := TeamTapeInput.run_layout p n t₀ (setupBits w n a H ++ free)
    pins routing exterior hf hsize
  have parse : (TeamTapeInput.program.onPorts Sum.inl).Runs t
      (Sum.elim (TeamTapeInput.initial raw) (fun _ => [])) s := by
    apply TeamTapeInput.program.runs_onPorts_framed Sum.inl_injective run
    · exact fun _ => rfl
    · intro k; cases k <;> first | rfl | (rename_i p'; cases p' <;> simp [s, parsed, TeamTapeInput.loaded, tail, data, lit, pub, m, pad, List.append_assoc])
    · rintro (k | k) hk
      · exact (hk k rfl).elim
      · rfl
  obtain ⟨t', ht', read⟩ := readSetup_runs w n a H hH tail s rfl rfl rfl rfl rfl rfl
  let u := Function.update (Function.update (Function.update s peekPort tail) (.inr .start)
    (BurstRAM.wordBits (TeamTapeInputEmit.word w a))) (.inr .bucket) (List.replicate H true)
  have su : u ∘ setupPort = TeamTapeInputEmit.Setup.input w H a data := by
    funext i
    rcases i with _ | _ | k <;> first | rfl | (cases k <;> rfl)
  let v := installStacks setupPort u (TeamTapeInputEmit.Setup.prepared w H a data)
  have setup := TeamTapeInputEmit.Setup.setup.runs_onPorts setup_injective u (TeamTapeInputEmit.Setup.setup_runs w H a data)
  rw [← su, installStacks_eq setup_injective u (u ∘ setupPort) (fun _ => rfl)] at setup
  let small := setupPort ∘ TeamTapeInputEmit.Setup.Port.emit
  have sv : v ∘ small = TeamTapeInputEmit.Setup.prepared w H a data ∘ TeamTapeInputEmit.Setup.Port.emit :=
    funext fun i => installStacks_at setup_injective u _ _
  have ready : TeamTapeInputEmit.Ready hw H a data [] (v ∘ small) := sv.symm ▸ TeamTapeInputEmit.Setup.ready hw H a data
  obtain ⟨k, smallOut, hk, hr, hfinal⟩ := TeamTapeInputEmit.runs ready fits (by simpa using cap)
  let out := installStacks small v smallOut
  have inj : Function.Injective small := setup_injective.comp (fun _ _ => TeamTapeInputEmit.Setup.Port.emit.inj)
  have emit := TeamTapeInputEmit.program.runs_onPorts inj v hr
  rw [installStacks_eq inj v (v ∘ small) (fun _ => rfl)] at emit
  have he : out ∘ small = smallOut := funext fun i => installStacks_at inj v smallOut i
  have outside : ∀ i, setupPort i ≠ incidentPort := by
    rintro (_ | _ | k)
    · simp [setupPort]
    · simp [setupPort]
    · cases k <;> simp [setupPort, incidentPort, dataPort]
  have hx : out incidentPort = routing := (installStacks_outside v smallOut (fun i => outside (.emit i))).trans
    (installStacks_outside u _ outside)
  have preserved (i : TeamTapeInput.Port) (hi : i ≠ .cut .header) : out (.inl i) = u (.inl i) := by
    have h : ∀ j, setupPort j ≠ .inl i := by
      rintro (_ | _ | j)
      · simp [setupPort]
      · simp [setupPort]
      · cases j <;> simp [setupPort, dataPort, hi.symm]
    exact (installStacks_outside v smallOut (fun j => h (.emit j))).trans (installStacks_outside u _ h)
  have hs : out (.inr .start) = BurstRAM.wordBits (TeamTapeInputEmit.word w a) :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .start)
  have hb : out (.inr .bucket) = List.replicate H true :=
    (installStacks_outside v smallOut (fun j => by cases j <;> simp [small, setupPort])).trans
      (installStacks_at setup_injective u _ .bucket)
  exact ⟨_, out, Nat.add_le_add (Nat.add_le_add htime ht') (Nat.add_le_add_left hk _),
    (parse.followedBy read).followedBy (setup.followedBy emit), by change TeamTapeInputEmit.Ready _ _ _ _ _ (out ∘ small); rw [he]; simpa only [List.nil_append] using hfinal, hx, hs,
    preserved (.peek .input) (by decide), preserved .bits (by decide),
    preserved .high (by decide), preserved .scratch (by decide), hb⟩

end TeamTapeInput.Entry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLayout

/-!
# Literal, pin and link positions of the border diagonal

The first field of each physical processor is the literal, beginning with the
same program. The extra field of team zero carries the matrix pin consecutively
across its processors. Exterior blocks join equal processor numbers in the
two teams. The interior communication layout can be supplied independently.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.Layout

open VPVNP.UniversalMachine

variable {R r t d link inner n : ℕ} {Edge : Type}

/-- An internal edge name belongs to one team. An exterior bit belongs to an
unordered team pair, one processor number, and one slot of its direct link. -/
abbrev Wire (R r link : ℕ) (Edge : Type) :=
  (Fin (R + 1) × Edge) ⊕ (Routing.Block (R + 1) × Fin r × Fin link)

/-- Both ends of a direct physical link name the same unordered block. -/
def blockOf (u v : Fin (R + 1)) (hne : u ≠ v) : Routing.Block (R + 1) :=
  if huv : u < v then ⟨(u, v), huv⟩ else ⟨(v, u), lt_of_le_of_ne (le_of_not_gt huv) hne.symm⟩

/-- Reading a paired exterior slot at the opposite endpoint uses the same
summation variable. -/
theorem blockOf_swap (u v : Fin (R + 1)) (hne : u ≠ v) :
    blockOf u v hne = blockOf v u hne.symm := by
  rcases lt_or_gt_of_ne hne with h | h <;> simp [blockOf, h, not_lt_of_gt h]

/-- The designated team reads the first `d` available pin bits in processor
order. All later slots and all other teams' pin fields are fixed zeros. -/
def pinSlot (d : ℕ) (u : Fin (R + 1)) (j : Fin r) (a : Fin t) : InputSlot (Fin d) (Wire R r link Edge) :=
  if u = 0 then
    let position := finProdFinEquiv (j, a)
    if h : position.val < d then .pin ⟨position.val, h⟩ else .literal false
  else .literal false

/-- Each supplied pin bit occurs at exactly its processor-field position in team zero. -/
theorem pinSlot_at (hfit : d ≤ r * t) (i : Fin d) :
    let p := finProdFinEquiv.symm (i.castLE hfit)
    pinSlot (Edge := Edge) (link := link) d (0 : Fin (R + 1)) p.1 p.2 = .pin i := by
  dsimp only
  simp [pinSlot, Nat.mod_add_div, i.isLt]

/-- The exterior slot is ordered by the rank of the other team among those
different from the current one, then by its direct-link bit. -/
def exteriorSlot (u : Fin (R + 1)) (j : Fin r) (offset : Fin (R * link)) :
    InputSlot (Fin d) (Wire R r link Edge) :=
  let ij := finProdFinEquiv.symm offset
  .link (.inr (blockOf u (u.succAbove ij.1) (u.ne_succAbove ij.1), j, ij.2))

/-- The tail following the program literal. It includes the remaining
literal values, live pin field, exterior blocks, interior links and padding. -/
def tail (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) : List (InputSlot (Fin d) (Wire R r link Edge)) :=
  (List.ofFn fun a => InputSlot.literal (tailBits u j a)) ++
    (List.ofFn fun a : Fin (R * link) => exteriorSlot u j a) ++
    (List.ofFn fun a : Fin (programBits.length + t) => pinSlot d u j a) ++
    (List.ofFn fun a => (interior j a).elim (.literal false) fun e => .link (.inl (u, e))) ++
    List.replicate pad (.literal false)

/-- The two literal-width fields use precisely their declared lengths. -/
theorem length_raw (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link pad : ℕ)
    (u : Fin (R + 1)) (j : Fin r) :
    (programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad u j).length =
      2 * (programBits.length + t) + R * link + inner + pad := by
  simp [tail]
  omega

/-- Each of the `n` inputs is an actual slot, even if it is only fixed padding. -/
def slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) : Fin n → InputSlot (Fin d) (Wire R r link Edge) :=
  let pad := n - (2 * (programBits.length + t) + R * link + inner)
  let raw : List (InputSlot (Fin d) (Wire R r link Edge)) := programBits.map InputSlot.literal ++ tail programBits tailBits interior d link pad site.1 site.2
  have hr : raw.length = n := (length_raw ..).trans (Nat.add_sub_of_le fit)
  fun j => raw.get (j.cast hr.symm)

/-- The actual `n`-bit layout starts with the common program and delivers
exactly the displayed literal tail to the stack interpreter. -/
theorem ofFn_slots (programBits : List Bool) (tailBits : Fin (R + 1) → Fin r → Fin t → Bool)
    (interior : Fin r → Fin inner → Option Edge) (d link : ℕ)
    (fit : 2 * (programBits.length + t) + R * link + inner ≤ n)
    (site : Fin (R + 1) × Fin r) :
    List.ofFn (slots programBits tailBits interior d link fit site) =
      programBits.map InputSlot.literal ++ tail programBits tailBits interior d link
        (n - (2 * (programBits.length + t) + R * link + inner)) site.1 site.2 := by
  apply List.ext_getElem
  · simp only [List.length_ofFn, length_raw]
    omega
  · intros
    rw [List.getElem_ofFn]
    rfl

end Diagonal.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISA

/-!
# Fixed instruction tables for the packed evaluator

Straight-line statements, conditionals, binary choices, and bounded loops
compile to the finite team instruction set. The emitted table and all of its
jump targets are independent of the input length and of every runtime word.
Arithmetic, memory probes, and private macro calls occupy individual opcodes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Register bank shared by all fragments of the packed evaluator. -/
abbrev Reg := Fin 64

/-- Fixed public operand indices. Runtime arrays reside in addressed memory. -/
abbrev Arg := Fin 32

/-- Fixed entry points for read-only private routines. -/
abbrev Macro := Fin 8

/-- Structured assembly on the ordinary signed team opcodes. No statement
takes a function of the runtime word bank or shared memory as its operand. -/
inductive Code where
  | nop
  | constant (dst : Reg) (value : Word 8)
  | publicWord (dst : Reg) (arg : Arg)
  | copy (dst src : Reg)
  | binary (op : BinaryOp) (dst x y : Reg)
  | load (dst addr : Reg)
  | store (addr src : Reg)
  | sign (negative : Bool)
  | call (routine : Macro) (addr len : Reg)
  | reject
  | accept
  | seq (first second : Code)
  | ifEq (x y : Reg) (yes no : Code)
  | ifLt (x y : Reg) (yes no : Code)
  | choose (yes no : Code)
  | whileLt (x y : Reg) (body : Code)

/-- A straight-line or branching block whose statements share the same bank. -/
def Code.block : List Code → Code
  | [] => .nop
  | [x] => x
  | x :: y :: tail => .seq x (.block (y :: tail))

/-- The number of fixed opcode slots before the fragment's continuation. -/
def Code.slots : Code → ℕ
  | .seq a b => a.slots + b.slots
  | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => 1 + a.slots + b.slots
  | .whileLt _ _ a => 1 + a.slots
  | _ => 1

/-- Every statement, including the empty block, has an actual entry slot. -/
theorem Code.slots_pos (c : Code) : 0 < c.slots := by
  induction c <;> simp only [slots] <;> omega

/-- The ordinary opcode and its optional signed/private extension at one PC. -/
abbrev Line (p : ℕ) := Instr 8 p 64 32 × TeamOpcode.Tag p 64 8

/-- Resolve structured labels relative to the start of a fragment and emit one
actual instruction. A sequence exits its first part directly into its second. -/
def Code.emit {p : ℕ} (label : ℕ → Fin p) (pc start finish : ℕ) : Code → Line p
  | .nop => (.jumpEq 0 0 (label finish) (label finish), .native)
  | .constant d v => (.constant d v (label finish), .native)
  | .publicWord d i => (.publicWord d i (label finish), .native)
  | .copy d s => (.copy d s (label finish), .native)
  | .binary op d x y => (.binary op d x y (label finish), .native)
  | .load d a => (.readExternal d a (label finish), .native)
  | .store a s => (.writeExternal a s (label finish), .native)
  | .sign b => (.reject, .sign b (label finish))
  | .call j a l => (.reject, .call j a l (label finish))
  | .reject => (.reject, .native)
  | .accept => (.accept, .native)
  | .seq a b =>
    if pc < start + a.slots then a.emit label pc start (start + a.slots)
    else b.emit label pc (start + a.slots) finish
  | .ifEq x y a b =>
    if pc = start then (.jumpEq x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .ifLt x y a b =>
    if pc = start then (.jumpLt x y (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .choose a b =>
    if pc = start then (.choose (label (start+1)) (label (start+1+a.slots)), .native)
    else if pc < start + 1 + a.slots then a.emit label pc (start+1) finish
    else b.emit label pc (start+1+a.slots) finish
  | .whileLt x y body =>
    if pc = start then (.jumpLt x y (label (start+1)) (label finish), .native)
    else body.emit label pc (start+1) start

/-- The final program counter accepts normal fall-through from the complete table. -/
def Code.row (c : Code) (pc : Fin (c.slots + 1)) : Line (c.slots + 1) :=
  if pc.val < c.slots then c.emit (fun j ↦ ⟨min j c.slots, by omega⟩) pc.val 0 c.slots
  else (.accept, .native)

/-- Compile the length-independent control graph to the same table the signed
physical processor dispatcher fetches. -/
def Code.program (c : Code) : TeamOpcode.Program (c.slots + 1) 64 32 8 where
  base := { literalWidth := 8, entry := 0, code := fun pc ↦ (c.row pc).1 }
  tag := fun pc ↦ (c.row pc).2

/-- The final fall-through instruction of the emitted table really accepts. -/
theorem Code.fetch_finish (c : Code) {w : ℕ} (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (regs : Reg → Word w) :
    c.program.fetch pub macros ⟨Fin.last c.slots, regs⟩ = .accept := by
  simp [program, row, TeamOpcode.Program.fetch, TeamOpcode.enabled, TeamOpcode.permitted,
    TeamOpcode.divisor, Instr.resize, Instr.runLogged, Instr.run, CallAction.mapState, TeamOpcode.nativeAction]

/-- Read a frame word at `public[0]+field` using an address and constant scratch
register. The frame is shared addressed memory, so dynamically computed values
come from actual earlier stores. -/
def readFrame (dst address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .load dst address]

/-- Store a frame word through the same fixed addressing convention. -/
def writeFrame (src address scratch : Reg) (field : Word 8) : Code :=
  .block [.publicWord address 0, .constant scratch field, .binary .add address address scratch,
    .store address src]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryCircuitRaw

/-! # Residue evaluation from the raw binary pin exponents

The same Boolean preprocessor and the same field circuit serve all entries
of all matrices. The former operates on signed integer labels and the
latter on the resulting words and the guessed multiplicative grid point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP ResidueBox ResidueIndex
open scoped Classical

/-- Connect the output wires of the binary query preprocessor to the field circuit. -/
noncomputable def queryAssignment {σ K : Type*} [Fintype σ] [Field K]
    (q H width w : ℕ) (x : Option σ → Kˣ) (raw : Raw σ w → Bool) (a b : K) :
    EntryInput σ w → K :=
  let y := (frame σ q H width w).eval raw
  entryAssignment x (fun i j => y (.inr (i,j))) (y (.inl ())) a b

/-- With raw binary pin exponents, the field circuit chosen once per chart produces
the Fourier summand of every matrix entry, including the out-of-box rejection case. -/
theorem exists_rawEntryCircuit {σ ι E K : Type*} [Fintype σ] [Fintype ι]
    [Field E] [Field K] [Fintype K] (φ : E →+* K) (q H width w s : ℕ) (hq : 0 < q)
    (hw : 2*H*q+3*H+q+width+1 < 2^w) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s
        (q-1).size (Fintype.card Kˣ-1).size w, ∃ c : Circuit K (EntryInput σ w) n,
      ∀ (a b : E) (e μ k : Exponent σ), Fits H e → Fits H μ → Fits H k →
      ∀ x : Option σ → Kˣ, c.eval id (queryAssignment q H width w x (encode w H e μ k) (φ a) (φ b)) =
        pathSummand φ q g a b e μ k x := by
  subst width
  obtain ⟨n, hn, c, hc⟩ := exists_entryCircuit φ q w s g hg (by omega)
  refine ⟨n, hn, c, ?_⟩
  intro a b e μ k he hm hk x
  let width := (q-1) * ∑ t, (g t).totalDegree
  let y := (frame σ q H width w).eval (encode w H e μ k)
  have valid := frame_valid q H width w hq hw e μ k he hm hk
  exact hc a b e μ k x (fun i j => y (.inr (i,j))) (y (.inl ())) valid
    fun h => frame_delta q H width w hq hw e μ k he hm hk (valid.mp h)

/-- Polynomial growth of all bit widths and chart sizes suffices for the field gate
budget, even when the raw powers and the grid itself have exponential size. -/
theorem polynomiallyBounded_entryGateBudget {charts coords s q f w : ℕ → ℕ}
    (hc : PolynomiallyBounded charts) (hn : PolynomiallyBounded coords)
    (hs : PolynomiallyBounded s) (hq : PolynomiallyBounded q)
    (hf : PolynomiallyBounded f) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded fun n => entryGateBudget (charts n) (coords n) (s n) (q n) (f n) (w n) :=
  let c := PolynomiallyBounded.const
  ((c 5).add (hc.mul ((hs.add ((c 5).mul hq)).add (c 1)))).add
    (hn.mul ((((c 5).mul hf).add ((c 5).mul hw)).add (c 1)))

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionReplayRun

/-! # Exact terminal witnesses for a deterministic replay table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.Replay

open VPVNP.RAMTape

variable {K Q : Type*} [DecidableEq K]

private theorem step_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂}
    (h₁ : StackStep C q s q₁ s₁) (h₂ : StackStep C q s q₂ s₂) : q₁ = q₂ ∧ s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> simp_all

/-- Two replay runs from the same tape contents to actual halting instructions have
identical elapsed time, terminal control (including the unread choice suffix), and stacks. -/
theorem terminal_unique {C : StackCode K Q} {q s q₁ s₁ q₂ s₂ m n a b}
    (r₁ : StackRuns C m q s q₁ s₁) (r₂ : StackRuns C n q s q₂ s₂)
    (h₁ : C q₁ = .halt a) (h₂ : C q₂ = .halt b) : m = n ∧ q₁ = q₂ ∧ s₁ = s₂ := by
  induction r₁ generalizing n with
  | nil =>
    cases r₂ with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons step _ => cases step <;> simp_all
  | cons step _ ih =>
    cases r₂ with
    | nil => cases step <;> simp_all
    | cons other tail =>
      obtain ⟨rfl,rfl⟩ := step_unique step other
      obtain ⟨he,hl,hs⟩ := ih tail h₁
      exact ⟨congrArg Nat.succ he,hl,hs⟩

/-- Read an accepting terminal label of a deterministic table within its physical clock.
An unresolved choice has no deterministic witness. -/
def observe (C : StackCode K Q) (label : Q → Option Bool) : ℕ → Q → Stacks K → Option Bool
  | 0, _, _ => none
  | n+1, q, s => match C q with
    | .push k b next => observe C label n next (Function.update s k (b :: s k))
    | .pop k f => observe C label n (f (s k).head?) (Function.update s k (s k).tail)
    | .goto next => observe C label n next s
    | .choose .. => none
    | .halt a => if a then label q else none

private theorem observe_runs {C : StackCode K Q} {m q s q' s'} (r : StackRuns C m q s q' s')
    (label : Q → Option Bool) (t : ℕ) : observe C label (t+m) q s = observe C label t q' s' := by
  induction r with
  | nil => rfl
  | cons step _ ih => cases step <;> simp_all [observe]

/-- A nonzero observation requires an actual deterministic run to an accepting halt.
The halt itself consumes one clock tick. -/
theorem observe_iff (C : StackCode K Q) (label : Q → Option Bool) (t : ℕ) (q : Q) (s : Stacks K) (z : Bool) :
    observe C label t q s = some z ↔
      ∃ k < t, ∃ u out, StackRuns C k q s u out ∧ C u = .halt true ∧ label u = some z := by
  constructor
  · induction t generalizing q s with
    | zero => simp [observe]
    | succ t ih =>
      intro h
      have extend {u next} (step : StackStep C q s u next) (val : observe C label t u next = some z) :
          ∃ k < t+1, ∃ v out, StackRuns C k q s v out ∧ C v = .halt true ∧ label v = some z := by
        obtain ⟨k,hk,v,out,run,halt,hlabel⟩ := ih u next val
        exact ⟨k+1,by omega,v,out,.cons step run,halt,hlabel⟩
      cases hc : C q with
      | push i b u => exact extend (.push hc) (by simpa [observe,hc] using h)
      | pop i f => exact extend (.pop hc) (by simpa [observe,hc] using h)
      | goto u => exact extend (.goto hc) (by simpa [observe,hc] using h)
      | choose low high => simp [observe,hc] at h
      | halt a =>
        cases a
        · simp [observe,hc] at h
        · exact ⟨0,Nat.zero_lt_succ _,q,s,.nil ..,hc,by simpa [observe,hc] using h⟩
  · rintro ⟨k,hk,u,out,run,halt,hlabel⟩
    have he : t = (t-(k+1)+1)+k := by omega
    rw [he,observe_runs run,observe,halt]
    exact hlabel

end TeamContraction.Replay

end BorderVNP
end Computability
end OAI

end
