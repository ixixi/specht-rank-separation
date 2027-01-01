module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0081
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0089

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEvents

/-! # Exact choice streams for the signed processor's instruction events

The physical processor guesses a previous word from high bit to low bit. It consumes
all consecutive old words before taking an instruction or private routine's own
choices. The decoder below realizes this order, including for zero-length bursts
and zero-weight private halts.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteEvents

open VPVNP RAMTape BurstRAM TeamSiteChoices TeamPrivateTape

variable {Q Γ : Type} {w p r a m g d : ℕ}

/-- Whether a finite list is the initial segment consumed from the given supply. -/
def Prefix (s : Supply) (bs : List Bool) : Prop := takeBits s bs.length = bs

theorem prefix_nil (s : Supply) : Prefix s [] := rfl

@[simp] theorem prefix_cons_iff (s : Supply) (b : Bool) (bs : List Bool) :
    Prefix s (b::bs) ↔ s 0 = b ∧ Prefix (drop s 1) bs := by
  simp only [Prefix, List.length_cons, prefix_succ, List.cons.injEq]

/-- Split the branch supply at the end of an encoded segment. -/
theorem prefix_append (s : Supply) (x y : List Bool) :
    Prefix s (x ++ y) ↔ Prefix s x ∧ Prefix (drop s x.length) y := by
  simp only [Prefix, List.length_append, prefix_add]
  exact ⟨fun h => List.append_inj h (prefix_length s _), fun ⟨hx,hy⟩ => congrArg₂ List.append hx hy⟩

/-- Decode one fixed-width word in the actual order of the nondeterministic rows. -/
def readWord (w : ℕ) (s : Supply) : Word w :=
  ⟨TapeWord.value (takeBits s w).reverse, by
    simpa only [List.length_reverse, prefix_length] using TapeWord.value_lt (takeBits s w).reverse⟩

@[simp] theorem readWord_bits (s : Supply) :
    (wordBits (readWord w s)).reverse = takeBits s w := by
  have eq : wordBits (readWord w s) = (takeBits s w).reverse := TapeWord.eq_of_length_value
    (by simp) (TapeWord.value_wordBits _)
  simp [eq]

/-- Decode a consecutive sequence of probe guesses, including the empty sequence. -/
def readWords (w : ℕ) : ℕ → Supply → List (Word w)
  | 0, _ => []
  | q+1, s => readWord w s :: readWords w q (drop s w)

@[simp] theorem readWords_length (s : Supply) (q : ℕ) : (readWords w q s).length = q := by
  induction q generalizing s <;> simp [readWords, *]

/-- Each word occupies exactly its advertised width on the physical branch stream. -/
theorem choices_length (vs : List (Word w)) : (TeamBurstProbe.choices vs).length = vs.length*w := by
  induction vs with
  | nil => simp [TeamBurstProbe.choices]
  | cons v vs ih =>
    change ((wordBits v).reverse ++ TeamBurstProbe.choices vs).length = (vs.length+1)*w
    simp only [List.length_append, List.length_reverse, length_wordBits, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- Reading words consumes exactly the physical guess prefix. -/
theorem readWords_prefix (s : Supply) (q : ℕ) : Prefix s (TeamBurstProbe.choices (readWords w q s)) := by
  induction q generalizing s with
  | zero => rfl
  | succ q ih =>
    rw [readWords, TeamBurstProbe.choices, List.flatMap_cons, prefix_append]
    constructor
    · simp only [Prefix, readWord_bits, prefix_length]
    · change Prefix (drop s (wordBits (readWord w s)).reverse.length) (TeamBurstProbe.choices _)
      simpa only [List.length_reverse, length_wordBits] using ih (drop s w)

/-- A well-sized list of claimed words is uniquely determined by its encoded prefix. -/
theorem readWords_eq (s : Supply) (vs : List (Word w)) (h : Prefix s (TeamBurstProbe.choices vs)) :
    readWords w vs.length s = vs := by
  induction vs generalizing s with
  | nil => rfl
  | cons v vs ih =>
    obtain ⟨head, tail⟩ := (prefix_append s (wordBits v).reverse (TeamBurstProbe.choices vs)).mp h
    have bits : (wordBits (readWord w s)).reverse = (wordBits v).reverse := by
      simpa only [readWord_bits, Prefix, List.length_reverse, length_wordBits] using head
    have eq : readWord w s = v := by
      apply Fin.ext
      simpa only [List.reverse_reverse, TapeWord.value_wordBits] using
        congrArg TapeWord.value (congrArg List.reverse bits)
    rw [List.length_cons, readWords, eq, ih (drop s w) (by simpa only [List.length_reverse, length_wordBits] using tail)]

/-- Run a private table on a supply, collecting only the bits at actual choice rows. -/
def readPrivate (P : Table Q d) : ℕ → Q → (Fin d → Track) → Supply →
    Option (List Bool × Option Bool × (Fin d → Track))
  | 0, _, _, _ => none
  | fuel+1, q, t, s => match P q (heads t) with
    | .halt accept neg => some ([], if accept then some neg else none, t)
    | .one c => readPrivate P fuel c.next (c.apply t) s
    | .two l r =>
      let b := s 0
      let c := if b then r else l
      (readPrivate P fuel c.next (c.apply t) (drop s 1)).map (fun z => (b :: z.1, z.2))

/-- The supply evaluator follows exactly the finite native path, with no surplus
or missing choice allowed. This also covers rejecting private halts. -/
theorem readPrivate_iff (P : Table Q d) (fuel : ℕ) (q : Q) (t : Fin d → Track)
    (s : Supply) (bs : List Bool) (out : Option Bool) (u : Fin d → Track) :
    readPrivate P fuel q t s = some (bs,out,u) ↔
      TeamPrivateCall.evaluate P fuel q t bs = some (out,u) ∧ Prefix s bs := by
  induction fuel generalizing q t bs s with
  | zero => simp [readPrivate, TeamPrivateCall.evaluate]
  | succ fuel ih =>
    cases h : P q (heads t) with
    | halt acc neg =>
      cases bs <;> simp [readPrivate, TeamPrivateCall.evaluate, h, prefix_nil]
    | one c => simpa [readPrivate, TeamPrivateCall.evaluate, h] using ih c.next (c.apply t) s bs
    | two l r =>
      cases bs with
      | nil => simp [readPrivate, TeamPrivateCall.evaluate, h, Option.map_eq_some_iff]
      | cons b bs =>
        by_cases hb : s 0 = b
        · simp only [readPrivate, TeamPrivateCall.evaluate, h, hb, prefix_cons_iff, true_and]
          rw [Option.map_eq_some_iff]
          constructor
          · rintro ⟨⟨cs,z,v⟩, he, heq⟩
            obtain ⟨rfl,rfl,rfl⟩ : cs = bs ∧ z = out ∧ v = u := by simpa using heq
            exact (ih ..).mp he
          · intro he; exact ⟨(bs,out,u), (ih ..).mpr he, rfl⟩
        · simp [readPrivate, TeamPrivateCall.evaluate, h, hb, Option.map_eq_some_iff]

/-- The native signed macros appearing in the instruction model. -/
noncomputable def macros (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ) : TeamOpcode.Macros w a :=
  fun j => (lib j).eval fuel

/-- Instruction-level branch prefix after reading every guessed word. -/
noncomputable def branches (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) : Option (List Bool) :=
  match out with
  | .native (.choose ..) => some [s 0]
  | .call j .. =>
    let M := lib j
    (readPrivate (trackTable M.alphabet M.table) fuel M.start (M.initial vs) s).map Prod.fst
  | _ => some []

/-- Number of old-word guesses required by a fetched action. -/
def probes : TeamTranscript.Action (Word w) → ℕ
  | .ordinary none => 0
  | .ordinary (some _) => 1
  | .burst _ q => q

/-- A generated event and its successor architectural state. -/
structure Next (w p r : ℕ) where
  /-- Full external action, claimed previous words, native choices and returned sign. -/
  event : TeamRAM.Event w
  /-- Architectural continuation selected by this instruction. -/
  state : TeamOpcode.State w p r

/-- Concatenate the processor's word-guess choices and the instruction's native choices. -/
def Next.bits (z : Next w p r) := TeamBurstProbe.choices z.event.old ++ z.event.choices

/-- Decode the actual signed RAM event on a branch supply. The cap and address range
are checked before any guess. Native halts and invalid instructions have no event. -/
noncomputable def generate (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) : Option (Next w p r) := do
  let i := out.action (macros lib fuel) bank
  let act ← i.action
  guard (act.extra ≤ cap)
  let vs := readWords w (probes act) s
  let bs ← branches lib fuel out vs (drop s (probes act * w))
  let (next, sign) ← i.advance bs vs
  return ⟨⟨act, vs, bs, sign⟩, next⟩


/-- The external action fixes the number of old words of every enabled transition. -/
theorem old_length {S : Type*} {i : TeamRAM.Instr w S} {act bs vs t sg}
    (action : i.action = some act) (adv : i.advance bs vs = some (t, sg)) :
    vs.length = probes act := by
  cases i with
  | accept | reject => contradiction
  | localStep | choose | load | store =>
    obtain rfl := Option.some.inj action
    rcases vs with _ | ⟨v, _ | ⟨u,vs⟩⟩ <;> rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩ <;>
      first | rfl | contradiction
  | call addr q run next =>
    by_cases h : addr.val+q ≤ 2^w
    · obtain rfl : TeamTranscript.Action.burst addr.val q = act := by simpa [TeamRAM.Instr.action,h] using action
      by_contra hq
      change vs.length ≠ q at hq
      simp [TeamRAM.Instr.advance, hq] at adv
    · simp [TeamRAM.Instr.action,h] at action

private theorem private_branches_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (j : Fin a) (addr len : Fin r) (pc : Fin p) (vs : List (Word w)) (s : Supply) (bs : List Bool) :
    branches lib fuel (.call j addr len pc) vs s = some bs ↔
      (∃ sign, (lib j).eval fuel vs bs = some sign) ∧ Prefix s bs := by
  change ((readPrivate _ _ _ _ _).map Prod.fst = some _) ↔ _
  rw [Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨cs,out,u⟩, hr, rfl⟩
    obtain ⟨he,hp⟩ := (readPrivate_iff ..).mp hr
    exact ⟨⟨TeamPrivateCall.sign out, by simp [TeamSite.Macro.eval,he]⟩,hp⟩
  · rintro ⟨⟨sign, he⟩, hp⟩
    obtain ⟨⟨out,u⟩,hr,_⟩ := Option.map_eq_some_iff.mp he
    exact ⟨(bs,out,u), (readPrivate_iff ..).mpr ⟨hr,hp⟩,rfl⟩

private theorem branches_prefix (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (out : TeamOpcode.Exit p r a) (vs : List (Word w)) (s : Supply) (bs : List Bool)
    (h : branches lib fuel out vs s = some bs) : Prefix s bs := by
  cases out with
  | sign => obtain rfl := Option.some.inj h; rfl
  | call j addr len pc => exact ((private_branches_iff ..).mp h).2
  | native cb =>
    cases cb <;> obtain rfl := Option.some.inj h <;> rfl

private theorem branches_of_advance (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (vs : List (Word w))
    (s : Supply) (bs : List Bool) {t sg}
    (ha : (out.action (macros lib fuel) bank).advance bs vs = some (t,sg))
    (hp : Prefix s bs) : branches lib fuel out vs s = some bs := by
  cases out with
  | call j addr len pc =>
    apply (private_branches_iff ..).mpr
    change (if vs.length = _ then ((lib j).eval fuel vs bs).map _ else none) = some (t,sg) at ha
    split at ha
    · obtain ⟨z,he,_⟩ := Option.map_eq_some_iff.mp ha
      exact ⟨⟨z,he⟩,hp⟩
    · contradiction
  | sign =>
    cases bs <;> first | rfl | contradiction
  | native cb =>
    cases cb with
    | choose =>
      rcases bs with _ | ⟨b, _ | ⟨c,bs⟩⟩
      · contradiction
      · change some [s 0] = some [b]
        rw [(prefix_cons_iff ..).mp hp |>.1]
      · contradiction
    | next | read | write | accept | reject | returnState =>
      cases bs <;> first | rfl | contradiction

/-- A successful event follows the fetched transition and the exact physical choice
prefix. Conversely each event with those properties is the decoder's unique result. -/
theorem generate_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply) (z : Next w p r) :
    generate lib fuel cap bank out s = some z ↔
      (out.action (macros lib fuel) bank).action = some z.event.action ∧
      (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign) ∧
      z.event.action.extra ≤ cap ∧ Prefix s z.bits := by
  constructor
  · intro hg
    simp only [generate, bind, Option.bind_eq_some_iff] at hg
    obtain ⟨act,ha,u,guardOk,bs,hb,⟨t,sg⟩,hn,hz⟩ := hg
    have hc : act.extra ≤ cap := by by_contra h; simp [h] at guardOk
    obtain rfl := Option.some.inj hz
    refine ⟨ha,hn,hc,(prefix_append ..).mpr ⟨readWords_prefix ..,?_⟩⟩
    simpa only [choices_length, readWords_length] using branches_prefix lib fuel out _ _ bs hb
  · rintro ⟨ha,hn,hc,hp⟩
    obtain ⟨hw,hb⟩ := (prefix_append ..).mp hp
    have hl := old_length ha hn
    have hv : readWords w (probes z.event.action) s = z.event.old := hl ▸ readWords_eq s z.event.old hw
    have hb' := branches_of_advance lib fuel bank out z.event.old
      (drop s (probes z.event.action * w)) z.event.choices hn (by simpa only [choices_length, hl] using hb)
    rcases z with ⟨⟨act,vs,bs,sg⟩,t⟩
    simp only at ha hn hc hv hb'
    simp [generate, ha, hc, hv, hb', hn]

/-- Any locally valid event within the burst cap can be replayed with its own finite
choice list as a prefix; the extension contributes no extra choices. -/
theorem generate_extend (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (z : Next w p r)
    (act : (out.action (macros lib fuel) bank).action = some z.event.action)
    (adv : (out.action (macros lib fuel) bank).advance z.event.choices z.event.old = some (z.state,z.event.sign))
    (bounded : z.event.action.extra ≤ cap) :
    generate lib fuel cap bank out (extend z.bits) = some z :=
  (generate_iff ..).mpr ⟨act,adv,bounded,prefix_extend _⟩


/-- For an admissibly clocked private machine, a call produces an event on every
supply exactly when both its size and its address interval pass the physical checks. -/
theorem call_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (j : Fin a) (addr len : Fin r) (pc : Fin p) (s : Supply)
    (bound : (bank.reg len).val ≤ cap → (bank.reg addr).val + (bank.reg len).val ≤ 2^w →
      (lib j).bounded fuel (readWords w (bank.reg len).val s)) :
    (generate lib fuel cap bank (.call j addr len pc) s).isSome ↔
      (bank.reg len).val ≤ cap ∧ (bank.reg addr).val + (bank.reg len).val ≤ 2^w := by
  let q := (bank.reg len).val
  let x := (bank.reg addr).val
  let vs := readWords w q s
  let rest := drop s (q*w)
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨z,hz⟩
    obtain ⟨ha,_,hc,_⟩ := (generate_iff ..).mp hz
    change (if x+q ≤ 2^w then some (.burst x q) else none) = some z.event.action at ha
    split at ha
    · rename_i valid
      rw [← Option.some.inj ha] at hc
      exact ⟨hc,valid⟩
    · contradiction
  · rintro ⟨hq,hx⟩
    obtain ⟨b,n,_,_,out,u,_,he⟩ := (lib j).prefix_run vs (bound hq hx) rest
    let bs := takeBits rest b
    let sg := TeamPrivateCall.sign out
    let event : TeamRAM.Event w := ⟨.burst x q,vs,bs,sg⟩
    refine ⟨⟨event, ⟨pc, bank.reg⟩⟩,(generate_iff ..).mpr ⟨?_,?_,hq,?_⟩⟩
    · change (if x+q ≤ 2^w then some (TeamTranscript.Action.burst (Word := Word w) x q) else none) = some (.burst x q)
      exact ite_eq_left hx
    · change (if vs.length = q then ((lib j).eval fuel vs bs).map _ else none) = _
      simp only [show vs.length = q from readWords_length .., ↓reduceIte]
      rw [show (lib j).eval fuel vs bs = some sg from he]; rfl
    · apply (prefix_append ..).mpr
      refine ⟨readWords_prefix ..,?_⟩
      change Prefix (drop s (TeamBurstProbe.choices vs).length) bs
      simp only [Prefix, bs, prefix_length, choices_length, vs, readWords_length, rest]

/-- An ordinary instruction produces an event precisely when it admits an external action;
invalid and terminal callbacks consume no event choices. -/
theorem native_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (cb : ISA.Callback p r) (s : Supply) :
    (generate lib fuel cap bank (.native cb) s).isSome ↔
      ((TeamOpcode.Exit.native cb).action (macros lib fuel) bank).action.isSome := by
  cases cb <;> simp [generate, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
    TeamRAM.Instr.action, TeamRAM.Instr.advance, TeamTranscript.Action.extra, probes, readWords, branches]

/-- Any reachable clocked macro gets an event whenever the fetched action exists and
its extra charge fits the cap. The test applies equally to every supplied choice stream. -/
theorem generate_isSome_iff (lib : Fin a → TeamSite.Macro Q Γ m g) (fuel cap : ℕ)
    (bank : PrivateRAM.LogConfig w p r) (out : TeamOpcode.Exit p r a) (s : Supply)
    (bound : ∀ j vs, vs.length ≤ cap → (lib j).bounded fuel (vs : List (Word w))) :
    (generate lib fuel cap bank out s).isSome ↔
      ∃ act, (out.action (macros lib fuel) bank).action = some act ∧ act.extra ≤ cap := by
  cases out with
  | call j addr len pc =>
    rw [call_isSome_iff lib fuel cap bank j addr len pc s (fun h _ => bound _ _ (by simpa using h))]
    by_cases h : (bank.reg addr).val + (bank.reg len).val ≤ 2^w <;>
      simp [TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamTranscript.Action.extra,h]
  | sign =>
    simp [generate, TeamOpcode.Exit.action, TeamRAM.Instr.action, TeamRAM.Instr.advance,
      TeamTranscript.Action.extra, probes, readWords, branches]
  | native cb =>
    rw [native_isSome_iff]
    cases cb <;> simp [TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
      TeamRAM.Instr.action, TeamTranscript.Action.extra]

end TeamSiteEvents

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedMacro

/-! # Timed private macro calls on the physically gathered RAM words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP.RAMTape VPVNP.BurstRAM TeamPrivateTape TeamPrivateFragment TeamSiteChoices
open TeamPrivateTimeout TeamPrivateCall

variable {Q Γ : Type} {m g w : ℕ} (M : TeamSite.Macro Q Γ m g) (mark : Γ)

/-- The true symbol tapes loaded from the burst, extended by the independently
prepared unary meter on tape zero. -/
def timedSymbols (n : ℕ) (vs : List (Word w)) :=
  timedTapes M.alphabet.blank mark [] n
    (input M.alphabet.blank M.digit M.inputTape (inputBits vs))

/-- The private tracks after data loading and trusted timer installation. -/
noncomputable def timedInitial (n : ℕ) (vs : List (Word w)) :=
  tracks M.alphabet (M.timedSymbols mark n vs)

/-- The transition table in the actual native bit-track control. -/
noncomputable def timedTable :=
  trackTable M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table)

/-- Signed result of the native timed call, with the exact private path bits. -/
noncomputable def timedEval (n : ℕ) (vs : List (Word w)) (bits : List Bool) : Option TeamRAM.Sign :=
  (evaluate (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) bits).map (fun z => sign z.1)

/-- Uniform clock for all bit tracks on every burst, even a malformed one. -/
theorem timedStops (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) :
    TeamPrivateValue.Stops (M.timedTable mark) (n+1) M.start (M.timedInitial mark n vs) :=
  (TeamPrivateValue.track_stops_iff ..).2 (stops M.alphabet.blank mark M.table hmark n M.start [] _)

/-- On a bounded original call the timed code gives precisely the same result
for every string, including zero paths and surplus unused bits. -/
theorem timedEval_eq (n : ℕ) (vs : List (Word w)) (bits : List Bool)
    (bound : M.bounded (n+1) vs) : M.timedEval mark n vs bits = M.eval (n+1) vs bits := by
  have timed := symbolEval_tracks M.alphabet (TeamPrivateTimeout.table M.alphabet.blank mark M.table) (n+1)
    M.start (M.timedSymbols mark n vs) bits
  let ts := input M.alphabet.blank M.digit M.inputTape (inputBits vs)
  have raw := symbolEval_tracks M.alphabet M.table (n+1) M.start ts bits
  have eq := timed.trans ((symbolEval_at_stops M.alphabet.blank mark M.table n M.start [] ts bits bound).trans raw.symm)
  simpa only [Option.map_map,Function.comp_def,Macro.timedEval,Macro.eval,timedTable,timedInitial,
    Macro.initial,ts] using congrArg (Option.map sign) eq

/-- Every infinite branch supply yields a native prefix spelling by
the original transition table and the true per-call clock. The witness also
covers the zero path generated by an expired meter. -/
theorem timed_prefix_run (hmark : M.alphabet.blank ≠ mark) (n : ℕ) (vs : List (Word w)) (s : Supply) :
    ∃ a t, a ≤ t ∧ t < n+1 ∧ ∃ out u, Run (M.timedTable mark) t M.start (M.timedInitial mark n vs)
      (takeBits s a) out u ∧ M.timedEval mark n vs (takeBits s a) = some (sign out) := by
  obtain ⟨a,t,hat,ht,out,u,hr⟩ := private_prefix (M.timedStops mark hmark n vs) s
  refine ⟨a,t,hat,ht,out,u,hr,?_⟩
  simp [timedEval,evaluate_of_run hr ht]

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridCells

/-! # Public Cayley cells for the private routes of Proposition 7.2

A cell and a generator index determine each channel and its two endpoints, whether or
not a private route uses the channel. Packing uses the private hop directions and their
congestion bound. The local record count charges both ends separately, including loops.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open BorderVNP.Shortening Finset
open scoped Classical
variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {G J : Type} [Group G] [Fintype G] [Fintype J]
variable (cell : N.Site → G) (position : G → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
variable (step : J → G) (H : ℕ)

/-- The directed cable numbered `(g,j)` runs from `g` to `g * step j`. -/
noncomputable abbrev cayleyGrid : Network D P bits :=
  (N.cellNetwork cell position).uniformGrid (fun q : G × J => q.1) (fun q => q.1 * step q.2) H

/-- Load counted at a cell's source ends on the distinct-cell wires. -/
noncomputable def crossingLoad (g : G) : ℕ :=
  ∑ e : N.CrossingEdge cell, if cell (N.src e.val) = g then N.width e.val else 0

/-- Choose a neighbor label privately for each crossing hop. A bound on the outgoing
width at a cell bounds the load of every one of its directed cables. -/
noncomputable def cayleyPacking
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cellNetwork cell position).ChannelPacking (fun q : G × J => q.1)
      (fun q => q.1 * step q.2) H := by
  let ch (e : N.CrossingEdge cell) : G × J := (cell (N.src e.val), (neighbor e).choose)
  refine ⟨ch, fun _ => rfl, fun e => (neighbor e).choose_spec, fun q => ?_⟩
  have hsum : (∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val) =
      ∑ e : N.CrossingEdge cell, if ch e = q then N.width e.val else 0 := by
    rw [← sum_filter, sum_subtype (p := fun e => ch e = q) _ (fun _ => by simp)]
  apply le_trans (b := ∑ e : {e : N.CrossingEdge cell // ch e = q}, N.width e.val.val)
  · exact (sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) fun _ _ => rfl).le
  rw [hsum]
  apply le_trans _ (congestion q.1)
  apply sum_le_sum
  intro e _
  by_cases he : ch e = q
  · simp [he, show cell (N.src e.val) = q.1 from congrArg Prod.fst he]
  · simp [he]

/-- The cell boxes and all public neighbor cables together compute the original fine
network on the same external input. -/
theorem value_cayleyGrid {R : Type*} [CommSemiring R] (table : N.Tables R) (x : Ports bits)
    (neighbor : ∀ e : N.CrossingEdge cell, ∃ j, cell (N.src e.val) * step j = cell (N.dst e.val))
    (congestion : ∀ g, N.crossingLoad cell g ≤ H) :
    (N.cayleyGrid cell position step H).value
      ((N.cayleyPacking cell position step H neighbor congestion).tables
        (N.cellTables cell position table)) x = N.value table x :=
  ((N.cayleyPacking cell position step H neighbor congestion).value_uniformGrid _ x).trans
    (N.value_cellNetwork cell position table x)

/-- Subdivide the original routes, retain same-cell hops in their boxes, and pack the
remaining wires into the public grid. The output tensor is unchanged for every input. -/
theorem exists_grid_of_routes {R : Type*} [CommSemiring R] (table : N.Tables R)
    (routes : N.WireRoutes) (cells : (N.subdivide routes).Site → G)
    (neighbor : ∀ e : (N.subdivide routes).CrossingEdge cells,
      ∃ j, cells ((N.subdivide routes).src e.val) * step j = cells ((N.subdivide routes).dst e.val))
    (congestion : ∀ g, (N.subdivide routes).crossingLoad cells g ≤ H) :
    ∃ table' : ((N.subdivide routes).cayleyGrid cells position step H).Tables R,
      ∀ x, ((N.subdivide routes).cayleyGrid cells position step H).value table' x = N.value table x :=
  ⟨_, fun x => ((N.subdivide routes).value_cayleyGrid cells position step H
    (N.subdivideTables routes table) x neighbor congestion).trans (N.value_subdivide routes table x)⟩

/-- Exact descriptor count at any public grid cell. In expanded mode, a cable record
also charges all its bits. Each generator has one initial and one final end at the cell. -/
theorem cayleyGrid_records [Fintype P] (expanded : Bool) (prior payload : G → ℕ) (g : G) :
    localRecords (N.cayleyGrid cell position step H) expanded prior payload (· = g) =
      boxCost expanded (prior g) (payload g) + 2 * Fintype.card J * recordCost expanded H +
        testedWidth (fun i => recordCost expanded (bits i)) (fun i => cell (N.attach i) = g) := by
  let w := recordCost expanded H
  have src : (∑ q : G × J, if q.1 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    simp
  have dst : (∑ q : G × J, if q.1 * step q.2 = g then w else 0) = Fintype.card J * w := by
    rw [Fintype.sum_prod_type_right]
    have leg (j : J) : (∑ s : G, if s * step j = g then w else 0) = w := by
      calc
        _ = ∑ s : G, if s = g then w else 0 :=
          Equiv.sum_comp (Equiv.mulRight (step j)) (fun s => if s = g then w else 0)
        _ = _ := by simp
    simp [leg]
  unfold localRecords
  change (∑ i : G, if i = g then boxCost expanded (prior i) (payload i) else 0) +
    (∑ q : G × J, if q.1 = g then w else 0) + (∑ q : G × J, if q.1 * step q.2 = g then w else 0) +
    _ = _
  rw [src, dst]
  simp only [sum_ite_eq', mem_univ, ite_true]
  dsimp only [w]
  ring

end Crossing.Network

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzProduct

/-!
# Placing wires in products of congruence surfaces

The host has the Riemannian ℓ² product metric, also for the quotient surfaces.
A collection of endpoint slots in a bounded ball admits a common local lift.
Different collections can use different lifts, even when two of their old sites
coincide in the quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open UpperHalfPlane BorderVNP.Cover.Frame BorderVNP.Epoch
open scoped ENNReal

variable {I : Type*} [Fintype I]

/-- The tiled product surface with the ℓ² metric of §6. -/
abbrev SurfaceHost (I : Type*) (l : ℕ) := PiLp 2 (fun _ : I => Surface l)

/-- Coordinatewise projection of the product universal cover. -/
def productProjection (l : ℕ) (x : HyperbolicHost I) : SurfaceHost I l :=
  WithLp.toLp 2 (fun i => projectPoint l (x i))

/-- Squared distances in the tiled host sum across the surface factors. -/
theorem surfaceHost_dist_sq {l : ℕ} (x y : SurfaceHost I l) :
    dist x y ^ 2 = ∑ i, dist (x i) (y i)^2 := by
  rw [PiLp.dist_eq_sum (by norm_num : 0 < (2 : ℝ≥0∞).toReal)]
  simp only [ENNReal.toReal_ofNat,Real.rpow_two]
  rw [← Real.sqrt_eq_rpow,Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]

/-- Projection to the tiled product host cannot increase any wire length. -/
theorem productProjection_dist_le (l : ℕ) (x y : HyperbolicHost I) :
    dist (productProjection l x) (productProjection l y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  exact Finset.sum_le_sum (fun i _ => pow_le_pow_left₀ dist_nonneg (dist_projectPoint_le l (x i) (y i)) 2)

/-- Each quotient point admits a lift realizing exactly its distance to a fixed lifted center. -/
theorem productProjection_closest_lift {l : ℕ} (o : HyperbolicHost I) (x : SurfaceHost I l) :
    ∃ y : HyperbolicHost I, productProjection l y = x ∧ dist o y = dist (productProjection l o) x := by
  have hc (i : I) : ∃ p : ℍ, projectPoint l p = x i ∧ dist (o i) p = dist (projectPoint l (o i)) (x i) := by
    obtain ⟨q,hq⟩ : ∃ q : ℍ, projectPoint l q = x i := Quotient.exists_rep (x i)
    obtain ⟨u,hu⟩ := orbitDistance_attained l (o i) q
    refine ⟨gammaSL l u • q,(Quotient.sound ((planeRel l).symm ⟨u,rfl⟩)).trans hq,?_⟩
    rw [← hq]
    exact hu.symm
  choose p hp he using hc
  let y : HyperbolicHost I := WithLp.toLp 2 p
  refine ⟨y,PiLp.ext hp,?_⟩
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,host_dist_sq,surfaceHost_dist_sq]
  exact Finset.sum_congr rfl (fun i _ => congrArg (·^2) (he i))

/-- The product projection eventually preserves distances throughout every fixed-radius ball. -/
theorem eventually_productProjection_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ o : HyperbolicHost I,
    Isometry (fun z : Metric.closedBall o r => productProjection d z.val) := by
  obtain ⟨l,hl⟩ := eventually_isometry_closedBall r
  refine ⟨l,?_⟩
  intro d hd o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productProjection d x.val) (productProjection d y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,host_dist_sq]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le x.val o i).trans x.2
  have hy : y.val i ∈ Metric.closedBall (o i) r := (PiLp.dist_apply_le y.val o i).trans y.2
  exact ((hl d hd (o i)).1.dist_eq ⟨_,hx⟩ ⟨_,hy⟩)

/-- A whole seed's endpoint slots in one ball have simultaneous lifts preserving all pair
distances. The lift is local to that seed. -/
theorem eventually_lift_slots (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ (o : HyperbolicHost I)
    {P : Type*} (x : P → SurfaceHost I d),
    (∀ i, dist (x i) (productProjection d o) ≤ r) →
    ∃ y : P → HyperbolicHost I, (∀ i, productProjection d (y i) = x i) ∧
      (∀ i, dist (y i) o = dist (x i) (productProjection d o)) ∧
      ∀ i j, dist (y i) (y j) = dist (x i) (x j) := by
  obtain ⟨l,hl⟩ := eventually_productProjection_isometry (I := I) r
  refine ⟨l,?_⟩
  intro d hd o P x hx
  choose y hp he using (fun i => productProjection_closest_lift o (x i))
  have hball (i : P) : y i ∈ Metric.closedBall o r := by
    change dist (y i) o ≤ r
    rw [dist_comm,he,dist_comm]
    exact hx i
  refine ⟨y,hp,fun i => by simpa only [dist_comm (y i) o,dist_comm (x i) (productProjection d o)] using he i,?_⟩
  intro i j
  rw [← hp i,← hp j]
  exact ((hl d hd o).dist_eq ⟨y i,hball i⟩ ⟨y j,hball j⟩).symm

/-- Product motion with a prescribed permutation of the surface factors. -/
noncomputable def productMotion {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (x : SurfaceHost I (d+2*a)) : SurfaceHost I d :=
  WithLp.toLp 2 (fun i => surfaceMotion (hg i) d (x (e i)))

/-- Whole-network product motion is globally distance-nonincreasing, including factor permutations. -/
theorem productMotion_dist_le {a : ℕ} (d : ℕ) (e : I ≃ I) {g : I → SL} (hg : ∀ i, Clears (g i) a)
    (x y : SurfaceHost I (d+2*a)) : dist (productMotion d e hg x) (productMotion d e hg y) ≤ dist x y := by
  rw [← sq_le_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  calc
    _ ≤ ∑ i, dist (x (e i)) (y (e i))^2 := Finset.sum_le_sum (fun i _ =>
      pow_le_pow_left₀ dist_nonneg (surfaceMotion_dist_le (hg i) d _ _) 2)
    _ = _ := e.sum_comp (fun j => dist (x j) (y j)^2)

/-- Whole-network motions preserve distances on every prescribed ball at sufficiently large
levels, uniformly over motions and permutations. -/
theorem eventually_productMotion_isometry (r : ℝ) : ∃ l, ∀ d ≥ l, ∀ {a : ℕ} (e : I ≃ I) {g : I → SL}
    (hg : ∀ i, Clears (g i) a) (o : SurfaceHost I (d+2*a)),
    Isometry (fun z : Metric.closedBall o r => productMotion d e hg z.val) := by
  obtain ⟨l,hl⟩ := eventually_surfaceMotion_isometry r
  refine ⟨l,?_⟩
  intro d hd a e g hg o
  apply Isometry.of_dist_eq
  intro x y
  change dist (productMotion d e hg x.val) (productMotion d e hg y.val) = dist x.val y.val
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg,surfaceHost_dist_sq,surfaceHost_dist_sq]
  rw [← e.sum_comp (fun j => dist (x.val j) (y.val j)^2)]
  refine Finset.sum_congr rfl (fun i _ => congrArg (·^2) ?_)
  have hx : x.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le x.val o (e i)).trans x.2
  have hy : y.val (e i) ∈ Metric.closedBall (o (e i)) r := (PiLp.dist_apply_le y.val o (e i)).trans y.2
  exact (hl d hd (hg i) (o (e i))).dist_eq ⟨_,hx⟩ ⟨_,hy⟩

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchQueries

/-! # Lemma 2.3 of the border-circuit paper -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatch ParseBatchTrees
open scoped Classical

/-- Lemma 2.3. One shared degree-three bit network over the integer parameter
polynomial ring computes a batch of coefficient queries. Its only weighted
sites are the fixed `WeightSites`, one per grammar parameter and count bit.
The bound counts vertices, edges, and even the external ports. -/
theorem batched_queries {m g s r : ℕ} (d : Fin m) (h : Fin g) (hm : m = d.val+1)
    (hg : g ≤ 2*m+s+1) (hr : (m+s+2)^24 ≤ r) :
    ∃ trees : Frame (BatchPins m g m r d) Unit,
      (∀ x : Fin r → Fin m → Bool, let L := queryLayout d trees
        L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
          (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i)) ∧
      (let L := queryLayout d trees
       Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
         180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) ∧
      (∀ v : (queryLayout d trees).Site,
        (Finset.univ.filter (fun e : (queryLayout d trees).Endpoint =>
          (queryLayout d trees).incident e = v)).card ≤ 3) := by
  have hb := histogramBudget_of_replication d hg hr
  have hpos : 0 < r := (Nat.pow_pos (by omega : 0 < m+s+2)).trans_le hr
  obtain ⟨trees, ht, he⟩ := exists_acceptFrame d h hm hpos hb.fieldRange
  refine ⟨trees, queryLayout_value d h trees he, queryLayout_volume d trees hb hpos ht, ?_⟩
  exact BooleanLayout.degree_bound (verifier d trees) (weightedPin (d := d))

/-- In the universal table for size `s`, the tensor entry at a bit address is
precisely the coefficient of the monomial selecting one variable from each pair. -/
theorem universal_table_query (k s : ℕ) (x : Fin (k+1) → Bool) :
    ParseTable.table (Fin (k+1) × Bool) k s
      ⟨pairedExponent x, by simp [pairedExponent, Finsupp.degree_single]⟩ =
        labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) x := rfl

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueNumberedExpansion

/-!
# Relabeling the assigned terms of a substituted row

The production labels read by the physical network and the numbers read by the
residue evaluator index the same coefficient parameters. Numbering a complete
expansion preserves its weights and sends each exponent vector to the
correspondingly numbered exponent vector, including repeated occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial Branch ParseTable
open scoped BigOperators Classical

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc]
variable {E : Type*} [Field E]

/-- The numbered contraction used at the geometric branch is precisely the relabeling
of the signed diagonal's substituted polynomial. -/
theorem numberedSubstituted_eq_rename (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    numberedSubstituted E k s e layout pins = rename (numberedLabelEquiv e k s)
      (substituted E k s layout pins) := by
  have hm (μ : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :
      numberedMonomial e μ = degreeEquiv e (k+1) μ :=
    Subtype.ext (degreeEquiv_val e μ).symm
  simp only [numberedSubstituted, substituted, map_sum, map_prod, hm, numberedTable_reindex]

/-- Any assignment expansion of the physical row yields the same assignment
expansion on the numbered variables after mapping every multiplicity vector. -/
theorem numberedSubstituted_expand {Path : Type*} [Fintype Path] (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (μ : Path → PairedParameters k s →₀ ℕ) (a : Path → E)
    (hex : substituted E k s layout pins = ∑ i, monomial (μ i) (a i)) :
    numberedSubstituted E k s e layout pins =
      ∑ i, monomial ((μ i).mapDomain (numberedLabelEquiv e k s)) (a i) := by
  rw [numberedSubstituted_eq_rename, hex, map_sum]
  simp only [rename_monomial]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSeedTags

/-! # The parameter-ring identity and use-bit readback for simultaneous seed profiles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Shortening MvPolynomial
open scoped BigOperators Classical

variable {D m b : ℕ} {P : Type*} {bits : P → ℕ} {E Param Gadget Team : Type*}
    [Field E] {A : Type} [Fintype A]
variable (src : Pack D P bits (Entry Param Gadget)) (e : PaidIdentity E D m)
    (position : e.Entry → Gadget) (j : A → ℕ) (t : AddressPartition src.layout A)
    (bundle : ∀ a, Bundle src.layout (t.part a) (j a*m)) (first : Fin D × Bool)
    (q : ProfileCounts e j)

/-- Network of all selected profiles, attached to the cut in seed order. -/
noncomputable abbrev seedLayout :=
  t.parallel (fun a => (bundle a).expose (e.profile (j a) (q a).val))

/-- Each local bank reads and counts its concrete one-copy gadget positions. -/
noncomputable def seedInner :
    (seedLayout src e j t bundle q).Tables (Entry Param Gadget) :=
  t.parallelTables _ (fun a => (bundle a).exposeTables _
    (profileTags e position (j a) (q a).val first))

/-- Physical result of the simultaneous replacement, indexed directly by
the attained public histogram at each seed. -/
noncomputable def seedTags : Pack D P bits (Entry Param Gadget) :=
  let O := src.layout.cut t.selected
  let G := seedLayout src e j t bundle q
  ⟨O.sew G, O.sewTables G (src.layout.cutTables t.selected src.table)
    (seedInner src e position j t bundle first q)⟩

/-- A source's grouped unary labels survive every public histogram insertion. -/
noncomputable def seedWords [Fintype Team] [Fintype Param]
    (words : PowerWords Team Param Gadget b src.layout src.table) :
    PowerWords Team Param Gadget b (seedTags src e position j t bundle first q).layout
      (seedTags src e position j t bundle first q).table :=
  words.cutSew t.selected _ _ (fun ⟨a,v⟩ _ _ =>
    profile_noPower e position (j a) (q a).val first v _ _)

/-- For every choice of private fine variables, specialization of the true
field-valued seed identities gives an exact polynomial sum. In particular,
the weighted unary positions remain formal throughout the adaptive construction. -/
theorem sum_seedTags (values : Gadget → E) (lookup : ∀ i, values (position i) = e.entry i)
    (x : Ports bits) :
    (interpretPack values src).tensor x =
      ∑ q : ProfileCounts e j, (interpretPack values (seedTags src e position j t bundle first q)).tensor x := by
  let empty : Pack D P bits E := ⟨src.layout, fun _ _ _ => 0⟩
  let G := seedLayout src e j t bundle
  let scalar (h : ProfileCounts e j) : (G h).Tables E :=
    t.parallelTables _ (seedTables e j (p := empty) t bundle first h)
  let inner (h : ProfileCounts e j) : (G h).Tables (MvPolynomial Param E) :=
    fun v z y => C (scalar h v z y)
  have field (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality t.selected s = ∑ h, (G h).value (scalar h) s :=
    sum_seedNetworks e j (p := empty) t bundle first s
  have joint (s : Ports (src.layout.cutWidths t.selected)) :
      src.layout.cutEquality (R := MvPolynomial Param E) t.selected s =
        ∑ h, (G h).value (inner h) s := by
    have eq := congrArg (C : E →+* MvPolynomial Param E) (field s)
    simpa only [Network.cutEquality, apply_ite C, map_one, map_zero, map_sum, map_prod,
      Network.value, Network.read, inner] using eq
  refine (src.layout.value_replace t.selected (interpretPack values src).table G inner joint x).trans ?_
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun tab : ((src.layout.cut t.selected).sew (G h)).Tables (MvPolynomial Param E) =>
    ((src.layout.cut t.selected).sew (G h)).value tab x)
  funext v z y
  rcases v with old | ⟨a,w⟩
  · rfl
  · exact (interpret_profileTags e position values lookup (j a) (h a).val first w _ _).symm

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDenseNames

/-! # Dense physical layouts behind sparse descriptor arrays

Static rectangles reserve slots for two hooks and a retained cable. A given history uses
only the slots whose cable constructors occur. Order real cables by their stable row IDs
and relabel them by their rank among those rows. This changes neither the tensor nor either
local record count. It also makes sorting by sparse row ID agree with the geometric allocator.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Names

open Crossing Shortening Shortening.SeedIntervals
open scoped Classical

variable {D M : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (rows : N.Edge ↪ Fin M)

/-- Increasing rank among the occupied sparse cable slots. -/
noncomputable def denseRank : N.Edge ≃ Fin (Fintype.card N.Edge) :=
  letI := LinearOrder.lift' rows rows.injective
  (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.toEquiv

/-- Comparing dense ranks is exactly comparing the stable sparse row IDs. -/
theorem denseRank_lt (e f : N.Edge) :
    denseRank N rows e < denseRank N rows f ↔ rows e < rows f := by
  let _ := LinearOrder.lift' rows rows.injective
  exact (Fintype.orderIsoFinOfCardEq N.Edge rfl).symm.lt_iff_lt

/-- Physical presentation containing one edge per occupied descriptor row. -/
noncomputable abbrev denseLayout : Network D P bits :=
  layout N (denseRank N rows).toEmbedding (fun i => N.src ((denseRank N rows).symm i))

/-- Maps a real cable to its unique edge in the reordered physical presentation. -/
noncomputable def denseSlot : N.Edge ≃ (denseLayout N rows).Edge := slotEquiv N (denseRank N rows)

/-- The physical allocator compares cables in public sparse array order. -/
theorem denseName_lt (e f : N.Edge) :
    cableName (denseLayout N rows) (denseSlot N rows e) <
      cableName (denseLayout N rows) (denseSlot N rows f) ↔ rows e < rows f := by
  rw [denseSlot,slotEquiv_apply,slotEquiv_apply,cableName_slot,cableName_slot]
  exact denseRank_lt N rows e f

/-- Reordering the real cable records preserves the tensor on every exterior input. -/
theorem value_denseLayout {R : Type*} [CommSemiring R] (T : N.Tables R) (x : Ports bits) :
    (denseLayout N rows).value (tables N (denseRank N rows).toEmbedding
      (fun i => N.src ((denseRank N rows).symm i)) T) x = N.value T x :=
  value_layout N _ _ T x

/-- Both expanded and public local resource counts agree at every set of sites. -/
theorem localRecords_denseLayout [Fintype P] (expanded : Bool)
    (prior payload : N.Site → ℕ) (test : N.Site → Prop) :
    localRecords (denseLayout N rows) expanded prior payload test =
      localRecords N expanded prior payload test := by
  classical
  let L := denseLayout N rows
  let e := denseSlot N rows
  have edges (old : N.Edge → N.Site) (new : L.Edge → L.Site)
      (eq : ∀ i, new (e i) = old i) :
      testedWidth (fun i => recordCost expanded (L.width i)) (fun i => test (new i)) =
        testedWidth (fun i => recordCost expanded (N.width i)) (fun i => test (old i)) := by
    unfold testedWidth
    rw [← e.sum_comp]
    apply Finset.sum_congr rfl
    intro i _
    change (if test (new (e i)) then recordCost expanded (L.width (e i)) else 0) =
      (if test (old i) then recordCost expanded (N.width i) else 0)
    rw [eq i, show L.width (e i) = N.width i from width_slot N _ _ i]
  exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg₂ (· + ·) rfl
    (edges N.src L.src (fun i => src_slot N _ _ i)))
    (edges N.dst L.dst (fun i => dst_slot N _ _ i))) rfl

/-- The ordinal at the first bit of a live cable is the sum of preceding equal-bin
widths in the sparse array. Empty reserved rows contribute zero. -/
theorem denseOffset {A : Type} (bin : N.Edge → Option A) (a : A) (e : N.Edge) :
    cableOffset (denseLayout N rows) (bin ∘ (denseSlot N rows).symm) a (denseSlot N rows e) =
      ∑ f, if bin f = some a ∧ rows f < rows e then N.width f else 0 := by
  classical
  rw [cableOffset_eq_sum, ← (denseSlot N rows).sum_comp]
  apply Finset.sum_congr rfl
  intro f _
  change (if bin ((denseSlot N rows).symm (denseSlot N rows f)) = some a ∧
      cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)
    then (denseLayout N rows).width (denseSlot N rows f) else 0) = _
  rw [Equiv.symm_apply_apply]
  by_cases h : bin f = some a ∧ rows f < rows e
  · have hh := And.intro h.1 ((denseName_lt N rows f e).mpr h.2)
    rw [ite_eq_left h, ite_eq_left hh]
    exact width_slot N _ _ f
  · have hh : ¬(bin f = some a ∧ cableName (denseLayout N rows) (denseSlot N rows f) <
        cableName (denseLayout N rows) (denseSlot N rows e)) :=
      fun t => h ⟨t.1,(denseName_lt N rows f e).mp t.2⟩
    rw [ite_eq_right h,ite_eq_right hh]

end Packing.Names

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCombiningConcentration

/-!
# Concentration of the sorted and sewn output

Interval subdivision preserves each bin's bit count. One chosen direction
at each seed supplies enough actual bits to pay for that seed's hooks and
new cables. The tile count below includes exactly the positive-length
charged edges in the specified midpoint tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals
open scoped BigOperators Classical

variable {D m : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} {K : Type*} [Field K]
variable {A : Type} [Fintype A] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- The widths of all active interval bands at a bin sum to its original population. -/
theorem bandAddressWidth (addr : p.layout.Edge → A)
    (haddr : ∀ c a, bin c = some a → addr c = a) (a : A) :
    addressWidth (layout p.layout bin perm m).width (fun c => (bin c.1).isSome = true)
      (fun c => addr c.1) a = count p.layout bin a := by
  unfold addressWidth testedWidth
  rw [count_eq_sum]
  refine (Fintype.sum_prod_type (fun c : p.layout.Edge × Band D =>
    @ite ℕ ((bin c.1).isSome = true ∧ addr c.1 = a) (Classical.propDecidable _)
      ((layout p.layout bin perm m).width c) 0)).trans ?_
  apply Finset.sum_congr rfl
  intro c _
  have he : ((bin c).isSome = true ∧ addr c = a) ↔ bin c = some a := by
    cases hb : bin c with
    | none => simp
    | some a' => simp [haddr c a' hb]
  by_cases hc : bin c = some a
  · simpa [hc, haddr c a hc] using p.layout.sum_bands_width (label p.layout bin perm m) c
  · simp [he, hc]

omit [Field K] [Fintype A] in
/-- The first direction supplies at least one input bit per block whenever
the one-copy width is positive. -/
theorem blocks_le_donor (hm : 0 < m) (a : A) :
    blocks p.layout bin perm m a ≤ count p.layout bin (perm 0 a) := by
  have h := take_le p.layout bin perm m (perm 0 a) 0
  simp only [take, Equiv.symm_apply_apply, common] at h
  exact (Nat.le_mul_of_pos_right _ hm).trans (h.trans (Nat.div_le_self ..))

variable {I : Type*} [Fintype I] {Q : Type*} [PseudoMetricSpace Q]
variable (e : PaidIdentity K D m) (positive : p.layout.Edge → Bool)

/-- The actual sewn layout independently of its local coefficient entries. -/
noncomputable abbrev physical (q : Counts e p bin perm) :=
  sewnProfile e (blocks p.layout bin perm m) (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q

/-- Quotient placement of retained old sites and inserted profile sites. -/
noncomputable def Placement.postSites (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) : (physical p bin perm e positive q).Site → Q :=
  let t := partition p.layout bin perm m
  let G := seedNetwork e _ (p := pieces (m := m) p bin perm) t (bundle p.layout bin perm m positive) q
  Sum.elim g.old (t.parallelSites G (fun a v => g.project a ((g.chart a).atSite ((G a).position v))))

/-- Designated output cables, including the hooks and selectors. -/
noncomputable def postMask (q : Counts e p bin perm) : (physical p bin perm e positive q).Edge → Bool :=
  profileCharges (layout p.layout bin perm m) (partition p.layout bin perm m).selected _
    (fun c => (bin c.1).isSome)

/-- The cost used in the length estimate is on the same edges, with the same
quotient placements and charge mask used in the concentration estimate. -/
theorem result_eq_chargedLength (g : Placement (m := m) p bin perm I Q) (q : Counts e p bin perm) :
    g.result e p bin perm positive q = chargedLength (physical p bin perm e positive q)
      (g.postSites p bin perm e positive q) (postMask p bin perm e positive q) := rfl

/-- Only positive-length charged segments contribute to an output midpoint tile. -/
def Placement.inTile {T : Type*} (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (o : T) (c : (physical p bin perm e positive q).Edge) : Prop :=
  let N := physical p bin perm e positive q
  let place := g.postSites p bin perm e positive q
  postMask p bin perm e positive q c = true ∧
    place (N.src c) ≠ place (N.dst c) ∧ tile c = o

variable {T B : Type} [Fintype T] [Fintype B]

/-- The second line of (6.3) for the concrete sorted-interval output, using
the measured support of retained midpoints, hooks and new profile segments.
All population and donor-width estimates come from the actual pool allocation. -/
theorem normalized_concentration (p : Pack D P bits K) (bin : p.layout.Edge → Option (T × B))
    (perm : Fin D → Equiv.Perm (T × B)) (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (g : Placement (m := m) p bin perm I Q)
    (q : Counts e p bin perm) (tile : (physical p bin perm e positive q).Edge → T)
    (addr : p.layout.Edge → T × B) (haddr : ∀ c a, bin c = some a → addr c = a)
    (near : T → Finset (T × B))
    (hretain : ∀ o (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}),
      g.inTile p bin perm e positive q tile o (.inr (.inl c)) → addr c.val.1 ∈ near o)
    (hhook : ∀ o a k, g.inTile p bin perm e positive q tile o
      (.inl ((partition p.layout bin perm m).includePort a k)) → perm 0 a ∈ near o)
    (hnew : ∀ o a x, g.inTile p bin perm e positive q tile o (.inr (.inr ⟨a,x⟩)) → perm 0 a ∈ near o)
    (fanIn fanOut : ℕ) (hIn : ∀ o, (near o).card ≤ fanIn)
    (hOut : ∀ a, (Finset.univ.filter fun o => a ∈ near o).card ≤ fanOut)
    (mean : T × B → ℝ) {copies W err : ℝ} (hk : 0 < copies)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy mean) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) *
      Real.sqrt (binEnergy fun a => count p.layout bin a / copies - mean a) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun o =>
      testedWidth (physical p bin perm e positive q).width (g.inTile p bin perm e positive q tile o) / copies)) ≤
      ((1 + profileWidthBound e : ℕ) : ℝ) * Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  let n := layout p.layout bin perm m
  let active := fun c : n.Edge => (bin c.1).isSome = true
  let label := fun c : n.Edge => addr c.1
  have hcount (a) : addressWidth (pieces (m := m) p bin perm).layout.width active label a = count p.layout bin a :=
    bandAddressWidth (m := m) p bin perm addr haddr a
  apply sewnProfile_concentration e _ (p := pieces (m := m) p bin perm)
    (partition p.layout bin perm m) (bundle p.layout bin perm m positive) q active label
    (perm 0) near (g.inTile p bin perm e positive q tile)
    (fun o c hc => ⟨hc.1, hretain o c hc⟩) hhook hnew _ fanIn fanOut hIn hOut mean hk hmean
  · simpa only [hcount] using hdev
  · intro a; rw [hcount]; exact blocks_le_donor p bin perm hm a

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end
