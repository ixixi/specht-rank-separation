module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0118
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import Mathlib.MeasureTheory.Measure.Real
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0119

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteCallback

/-! # Exact replay of every successful adaptive processor callback

The same physical site loop handles native continuations, binary choices,
ordinary probes, sign instructions and private bursts. The action and advance
conditions are the instruction semantics on its prepared register bank.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)

variable {w H p r k a m g : ℕ} {hw : 2 ≤ w+1} {Q Γ : Type}

@[simp] theorem signBit_sign (out : Option Bool) : signBit (TeamPrivateCall.sign out) = out := by
  rcases out with _ | (_ | _) <;> rfl

@[simp] theorem times_plus (sg : Option Bool) : Loop.times sg (signBit .plus) = sg := by
  rcases sg with _ | (_ | _) <;> rfl

private theorem encode_negative (b : Bool) : signBit (if b then .minus else .plus) = some b := by
  cases b <;> rfl

/-- Uniform elementary instruction budget for a callback with a burst of length
`q` and private native clock `fuel`. -/
def eventBudget (w m g fuel q : ℕ) : ℕ :=
  1200*(q+1)*(w+1) + (fuel+1)*(3*(m*g)+2) + (2*g+4)*(q*w) + 2*(m*g)+20

private theorem ordinary_budget (w m g fuel : ℕ) : 186*w+227 ≤ eventBudget w m g fuel 0 := by
  unfold eventBudget; simp only [Nat.zero_add,Nat.mul_one,Nat.zero_mul,Nat.mul_zero,Nat.add_zero]; omega

private theorem burst_budget (w m g fuel q n : ℕ) (hn : n ≤ fuel) :
    1 + TeamBurstCallback.entryCost w q + TeamBurstProbe.loopTime w q 0 +
        ((2*g+4)*(q*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ≤ eventBudget w m g fuel q := by
  have h := Nat.mul_le_mul_right (3*(m*g)+2) hn
  unfold eventBudget TeamBurstCallback.entryCost TeamBurstProbe.loopTime
  ring_nf at h ⊢
  omega

private theorem slots_empty (tick : Word w) (bits : List Bool) (weight : TeamRAM.Sign) :
    physicalSlots (w := w) tick.val ⟨.ordinary none,[],bits,weight⟩ = [] := rfl

/-- Every successful RAM event replays on the real charged site with exactly its
old-word and native choices. Its canonical records are appended, the native
successor registers are committed, and its path contribution multiplies the
site sign before the next instruction is entered. -/
theorem callback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (fuel : ℕ)
    (sg : Option Bool) (out : TeamOpcode.Exit p r a) (bank : PrivateRAM.LogConfig w p r)
    (e : TeamRAM.Event w) (next : TeamOpcode.State w p r) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) {rs : List (WordRecord (w+1))} {s : Stacks (Port r k (m*g))}
    (work : Ready hw H rs s) (clock : s ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (action : (out.action (fun j => (lib j).eval fuel) bank).action = some e.action)
    (advance : (out.action (fun j => (lib j).eval fuel) bank).advance e.choices e.old = some (next,e.sign))
    (cap : e.action.extra ≤ win.cap.val) (time : tick.val+e.action.extra ≤ 2^w)
    (free : rs.length+2*e.old.length ≤ 4*H) (suffix : List Bool) :
    ∃ t b, t ≤ eventBudget w m g fuel e.action.extra ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback out)),eventBits e ++ suffix) s
        (Loop.resume (Loop.times sg (signBit e.sign)) next.pc,suffix) b ∧
      Ready hw H (rs++physicalSlots tick.val e) b ∧ b ∘ Port.clock = win.callbackBank pub next.reg tick := by
  simp only [eventBits,List.append_assoc]
  rcases e with ⟨ac,vs,bits,weight⟩
  have simpleTime : 1 ≤ eventBudget w m g fuel 0 := le_trans (by omega) (ordinary_budget w m g fuel)
  have regs (i) : s (isa (.reg i)) = wordBits (bank.reg i) := congrFun clock (.isa (.reg i))
  have st : s (.clock .stamp) = wordBits tick := congrFun clock .stamp
  have max : s (.clock .maxBurst) = wordBits win.cap := congrFun clock .maxBurst
  cases out with
  | sign negative pc =>
    change some (.ordinary none) = some ac at action
    cases action
    cases bits <;> cases vs <;> try contradiction
    change some (⟨pc,bank.reg⟩, if negative then .minus else .plus) = some (next,weight) at advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
    simp only [slots_empty,List.append_nil,encode_negative]
    exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
  | native cb =>
    cases cb with
    | accept | reject | returnState => contradiction
    | next pc =>
      change some (.ordinary none) = some ac at action
      cases action
      cases bits <;> cases vs <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,.cons (.goto rfl) (.nil ..),work,clock⟩
    | choose yes no =>
      change some (.ordinary none) = some ac at action
      cases action
      rcases bits with _ | ⟨b,_ | ⟨_,tail⟩⟩ <;> cases vs <;> try contradiction
      change some (⟨if b then yes else no,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      simp only [slots_empty,List.append_nil,times_plus]
      exact ⟨1,s,simpleTime,Loop.choose_run P lib sg yes no b suffix s,work,clock⟩
    | read dst addr pc =>
      change some (.ordinary (some ((bank.reg addr).val,none))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc, Function.update bank.reg dst v⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.load dst addr) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.load dst addr) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.load dst addr) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
    | write addr src pc =>
      change some (.ordinary (some ((bank.reg addr).val,some (bank.reg src)))) = some ac at action
      cases action
      cases bits <;> rcases vs with _ | ⟨v,_ | ⟨_,tail⟩⟩ <;> try contradiction
      change some (⟨pc,bank.reg⟩,.plus) = some (next,weight) at advance
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj advance)
      obtain ⟨t,b,ht,run,ready,bank'⟩ := memory_run P lib sg pc (.store addr src) v suffix work pub
        ⟨pc,bank.reg⟩ (TeamTapeHandoff.chargeRegisters win.block win.global win.elapsed 0) tick win.cap clock
        (by simpa using free)
      rw [show TeamMemoryCallback.pair (.store addr src) bank.reg tick v = _ from
        TeamEventRecords.ordinary_slots (.store addr src) bank.reg tick v [] .plus] at ready
      simp only [times_plus]
      exact ⟨t,b,ht.trans (ordinary_budget ..),by simpa [TeamBurstProbe.choices,memoryExit] using run,ready,bank'⟩
  | call j addr len pc =>
    change (if (bank.reg addr).val+(bank.reg len).val ≤ 2^w
      then some (.burst (bank.reg addr).val (bank.reg len).val) else none) = some ac at action
    split at action <;> try contradiction
    rename_i legal
    obtain rfl := Option.some.inj action
    change (if vs.length = (bank.reg len).val then ((lib j).eval fuel vs bits).map
      (fun z => (⟨pc,bank.reg⟩,z)) else none) = some (next,weight) at advance
    split at advance <;> try contradiction
    rename_i length
    obtain ⟨z,he,eq⟩ := Option.map_eq_some_iff.mp advance
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    obtain ⟨n,hn,sign,u,native,rfl⟩ := ((lib j).eval_iff ..).mp he
    have range : (bank.reg addr).val+vs.length ≤ 2^w := length.symm ▸ legal
    have ticks : tick.val+vs.length ≤ 2^w := length.symm ▸ time
    obtain ⟨t,b,ht,run,ready,bank'⟩ := private_run P lib sg j addr len pc work (bank.reg addr)
      (bank.reg len) tick win.cap (regs addr) (regs len) st max ⟨cap,legal⟩ (length ▸ free)
      vs length native suffix
    have eqSlots := TeamEventRecords.burst_slots (bank.reg addr) tick vs bits (TeamPrivateCall.sign sign) range ticks
    rw [length] at eqSlots
    rw [eqSlots] at ready
    rw [length] at ht
    simp only [signBit_sign]
    exact ⟨_,_,ht.trans (burst_budget _ _ _ _ _ _ hn.le),run,ready,bank'.trans clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteSupplyGuard

/-! # Terminal and callback cases of the processor guard

The pre-instruction countdown examines the same burst length used by the
prepared opcode. After it has admitted that opcode, every bounded native
private routine has a branch on every supply. The only rejecting callbacks
are a native rejection or a private interval exceeding the word address space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape BurstRAM TeamSiteEvents TeamSiteChoices TeamTapeHandoff

variable {Q Γ : Type} {w p r k a m g : ℕ}

/-- Typed exit produced by the real processor's pre-instruction guard. -/
abbrev exit (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) :=
  (TeamLocalClock.Loop.result P pub s c.block c.global c.elapsed c.cap).1

/-- Decode the event belonging to the prepared callback. -/
noncomputable def decode (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) :=
  let prep := TeamOpcode.prepare P pub s
  generate lib fuel c.cap.val prep.2 prep.1 supply

/-- Whenever dispatch selects an actual private callback, the pre-instruction
guard charged exactly the length in that callback's live register bank. -/
theorem preparedBurst (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) {j : Fin a} {addr len : Fin r} {next : Fin p}
    (out : (TeamOpcode.prepare P pub s).1 = .call j addr len next) :
    (TeamOpcode.prepare P pub s).2.reg len = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign => simp [TeamOpcode.prepare,tag] at out
  | native =>
    by_cases ok : TeamOpcode.enabled (P.base.code s.pc) s = true <;> simp [TeamOpcode.prepare,tag,ok] at out
  | call i ad le pc =>
    simp only [TeamOpcode.prepare,tag,TeamOpcode.Exit.call.injEq] at out
    rcases out with ⟨rfl,rfl,rfl,rfl⟩
    simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]
  | callReg idReg ad le pc =>
    cases hs : TeamOpcodeSelect.select a (s.reg idReg).val with
    | none => simp [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit] at out
    | some i =>
      simp only [TeamOpcode.prepare,tag,hs,TeamOpcode.selectedExit,Option.elim_some,
        TeamOpcode.Exit.call.injEq] at out
      rcases out with ⟨rfl,rfl,rfl,rfl⟩
      simp [TeamOpcode.prepare,tag,opcodeBurst,TeamOpcode.State.logged]

/-- The pre-instruction guard and the prepared opcode read the same burst length. -/
theorem kind_burst (P : TeamOpcode.Program p r k a) (s : TeamOpcode.State w p r) :
    (match TeamLocalClock.Loop.kind P s.pc with
      | .burst len => s.reg len
      | _ => 0) = opcodeBurst P s := by
  cases tag : P.tag s.pc with
  | sign | call | callReg => simp [TeamLocalClock.Loop.kind, tag, opcodeBurst]
  | native => cases h : P.base.code s.pc <;> simp [TeamLocalClock.Loop.kind,tag,h,opcodeBurst]

private theorem guarded_callback (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (q : Word w) (out : TeamOpcode.Exit p r a) :
    (TeamLocalClock.Loop.afterGuard P pub s c.block c.global c.elapsed q c.cap).1 = .callback out ↔
      out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits q.val := by
  rw [show c.Fits q.val ↔ decision c.block.val c.global.val q.val = .execute from (decision_execute_iff ..).symm]
  cases h : decision c.block.val c.global.val q.val <;> simp [TeamLocalClock.Loop.afterGuard,h,eq_comm]

/-- A callback can only appear after executing its entire local and global charge.
Its prepared exit and read limit match the live table and its source registers. -/
theorem callback_info (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (out : TeamOpcode.Exit p r a)
    (h : exit P pub s c = .callback out) :
    out = (TeamOpcode.prepare P pub s).1 ∧ c.Fits (opcodeBurst P s).val ∧ (opcodeBurst P s).val ≤ c.cap.val := by
  have eq := kind_burst P s
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit, TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    simp only [hk] at eq
    rw [← eq]
    have hd := (guarded_callback P pub s c 0 out).mp (by simpa only [exit, TeamLocalClock.Loop.result,hk] using h)
    exact ⟨hd.1,hd.2,Nat.zero_le _⟩
  | burst len =>
    simp only [hk] at eq
    by_cases hc : s.reg len ≤ c.cap
    · have hd := (guarded_callback P pub s c (s.reg len) out).mp (by
        simpa only [exit, TeamLocalClock.Loop.result,hk,hc,↓reduceIte] using h)
      rw [← eq]
      exact ⟨hd.1,hd.2,hc⟩
    · simp [exit, TeamLocalClock.Loop.result,hk,hc] at h

/-- Handoff occurs before any instruction update and keeps the actual fetched PC. -/
theorem handoff_pc (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (s : TeamOpcode.State w p r) (c : Window w) (pc : Fin p) (h : exit P pub s c = .handoff pc) : pc = s.pc := by
  cases hk : TeamLocalClock.Loop.kind P s.pc with
  | accept | reject => simp [exit,TeamLocalClock.Loop.result,hk] at h
  | ordinary =>
    cases hd : decision c.block.val c.global.val 0 <;>
      simp [exit,TeamLocalClock.Loop.result,hk,TeamLocalClock.Loop.afterGuard,hd] at h
    exact h.symm
  | burst len =>
    by_cases hc : s.reg len ≤ c.cap
    · cases hd : decision c.block.val c.global.val (s.reg len).val <;>
        simp [exit,TeamLocalClock.Loop.result,hk,hc,TeamLocalClock.Loop.afterGuard,hd] at h
      exact h.symm
    · simp [exit,TeamLocalClock.Loop.result,hk,hc] at h

/-- Failure of a prepared callback before taking any physical choices. -/
inductive Invalid (bank : PrivateRAM.LogConfig w p r) : TeamOpcode.Exit p r a → Prop
  | nativeReject : Invalid bank (.native .reject)
  | nativeReturn (src : Fin r) : Invalid bank (.native (.returnState src))
  | badAddress (j : Fin a) (addr len : Fin r) (pc : Fin p)
      (overflow : 2^w < (bank.reg addr).val + (bank.reg len).val) :
      Invalid bank (.call j addr len pc)

/-- A missing event at a real admitted callback has a concrete local rejection cause.
Private timeout is ruled out by the native path clock for every legal input burst. -/
theorem invalid_of_none (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r)
    (c : Window w) (supply : Supply) (admit : exit P pub s c = .callback (TeamOpcode.prepare P pub s).1)
    (hg : decode P pub lib fuel s c supply = none)
    (bounded : ∀ j vs, vs.length ≤ c.cap.val → (lib j).bounded fuel (vs : List (Word w))) :
    Invalid (TeamOpcode.prepare P pub s).2 (TeamOpcode.prepare P pub s).1 := by
  let b := (TeamOpcode.prepare P pub s).2
  have cap := (callback_info P pub s c _ admit).2.2
  have no : ¬ ∃ act, ((TeamOpcode.prepare P pub s).1.action (macros lib fuel) b).action = some act ∧
      act.extra ≤ c.cap.val := by
    intro ok
    have yes := (generate_isSome_iff lib fuel c.cap.val b _ supply bounded).mpr ok
    change (decode P pub lib fuel s c supply).isSome at yes
    simp [hg] at yes
  cases h : (TeamOpcode.prepare P pub s).1 with
  | sign => simp [h,TeamOpcode.Exit.action,TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
  | native cb =>
    cases cb with
    | next | choose | read | write => simp [h, TeamOpcode.Exit.action, TeamOpcode.nativeAction, ISA.Callback.action,
        TeamRAM.Instr.action,TeamTranscript.Action.extra] at no
    | reject => exact .nativeReject
    | returnState src => exact .nativeReturn src
    | accept =>
      have terminal : P.fetch pub (macros lib fuel) s = .accept := by
        rw [← TeamOpcode.prepare_action,h]; rfl
      have hk := (accept_iff ..).mp terminal
      simp [exit,TeamLocalClock.Loop.result,hk] at admit
  | call j addr len pc =>
    have lim : (b.reg len).val ≤ c.cap.val := by
      rw [show b.reg len = opcodeBurst P s from preparedBurst P pub s h]; exact cap
    apply Invalid.badAddress
    by_contra! ok
    apply no
    rw [h]
    refine ⟨.burst (b.reg addr).val (b.reg len).val, ?_,lim⟩
    change (if (b.reg addr).val + (b.reg len).val ≤ 2^w then some _ else none) = some _
    exact ite_eq_left ok

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointLive

/-!
# A complete processor block on a live incoming frame

The actual predecessor decoder installs the public words and received registers
directly into the signed-loop bank. Its retained successor candidate and fresh
workspace then serve the physical closing check. A replay of the guarded inner
loop composes with both endpoints using the identical sequence of choice bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamPrivateFragment TeamLocalClock TeamTapeHandoff

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Installing a decoded live frame changes just the clock and architectural registers
inside the signed-loop bank. In particular the initialized record buffer is preserved. -/
theorem startup_site (base : Stacks (Port r k d)) (pub : Fin k → Word w)
    (pc : Fin p) (word : Word w) (regs : Fin r → Word w) (H left elapsed max : Word w) (suffix : List Bool) :
    let decoded := Startup.decoded pub (.live word regs elapsed) H left max suffix
    (installStacks startup base decoded) ∘ Port.site =
      installStacks TeamSite.Port.clock (base ∘ Port.site) (TeamLocalClock.bank pub ⟨pc,regs⟩ H left elapsed max) := by
  intro decoded
  funext i
  cases i with
  | clock j =>
    exact ((installStacks_at startup_injective base decoded (.clock j)).trans
      (Startup.decoded_clock pub pc word elapsed regs H left max suffix j)).trans
      (installStacks_at (fun _ _ he => TeamSite.Port.clock.inj he) _ _ j).symm
  | _ =>
    change installStacks startup base decoded _ = _
    rw [installStacks_outside (hl := fun u => by cases u <;> simp [startup])]
    rw [installStacks_outside (hl := fun _ => by simp)]
    rfl

/-- An actual signed-loop replay on the just-decoded live bank gives an end-to-end
physical endpoint execution on the original incoming and outgoing streams. Its terminal
sign includes the outgoing frame test and its complete record-emission bank is exposed
to the sorter. -/
theorem live_block (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (fits : p ≤ 2^w) (pub : Fin k → Word w) (start z : TeamOpcode.State w p r)
    (H limit elapsed max block' left' elapsed' : Word w) (safe : elapsed ≤ limit)
    (suffix script rest stamp : List Bool) (base : Stacks (Port r k (m*g)))
    (ready : base ∘ startup =
      Startup.input pub H limit max ((Frame.live (packed w start.pc.val) start.reg elapsed).bits ++ suffix))
    (payload : base .payload = []) (steps : ℕ) (sg : Option Bool) (live : Option (Fin p))
    (final : Stacks (TeamSite.Port r k (m*g)))
    (run : StackRuns (replay (TeamSite.Loop.code P lib)) steps
      (.clock (some false) (.enter start.pc), script)
      (installStacks TeamSite.Port.clock (base ∘ Port.site)
        (TeamLocalClock.bank pub start H (packed w (limit.val-elapsed.val)) elapsed max))
      (.close sg live, rest) final)
    (finalClock : ∀ i, final (.clock i) = banks pub z.logged (chargeRegisters block' left' elapsed' 0) max stamp i) :
    ∃ t ≤ Startup.budget r w + 1 + steps + (7*r+40)*(w+1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r),script) base
        (finishLabel sg (valid (closeMode live) last z.reg elapsed' (base .outgoing)),rest) out ∧
      ∀ i, out (.site i) = final i := by
  let f := Frame.live (packed w start.pc.val) start.reg elapsed
  let decoded := Startup.decoded pub f H (packed w (limit.val-elapsed.val)) max suffix
  let mid := installStacks startup base decoded
  obtain ⟨t, ht, first⟩ := predecessor_run P lib last fits pub f H limit max suffix script base ready
  have hv : (packed w start.pc.val).val = start.pc.val := packed_val (lt_of_lt_of_le start.pc.isLt fits)
  have hl : TeamLocalClockPC.lookup p start.pc.val = .live start.pc := by
    simpa only [hv] using TeamLocalClockPC.lookup_packed start.pc fits
  simp only [f, Startup.result, Frame.elapsed, safe, ite_true, hl,
    afterStartup, Startup.remaining, hv, start.pc.isLt, and_self] at first
  have hmid := startup_site base pub start.pc (packed w start.pc.val) start.reg H
    (packed w (limit.val-elapsed.val)) elapsed max suffix
  have body := loop_segment P lib last run mid hmid
  let endBank := installStacks Port.site mid final
  have aux (i : Port r k (m*g)) (h : ∀ u, Port.site u ≠ i) : endBank i = mid i :=
    installStacks_outside mid final h
  have temp : endBank .tmp = [] := (aux _ (fun _ => by simp)).trans
    (installStacks_at startup_injective base decoded Startup.Port.tmp)
  have stream : endBank .outgoing = base .outgoing := (aux _ (fun _ => by simp)).trans
    (installStacks_outside base decoded (fun u => by cases u <;> simp [startup]))
  have empty : endBank .payload = [] := (aux _ (fun _ => by simp)).trans
    ((installStacks_outside base decoded (fun u => by cases u <;> simp [startup])).trans payload)
  have site (i : TeamSite.Port r k (m*g)) : endBank (.site i) = final i :=
    installStacks_at (fun _ _ h => Port.site.inj h) mid final i
  obtain ⟨time, hb, out, endRun, preserve⟩ := close_run P lib sg live last pub z.logged block' left'
    elapsed' max stamp rest endBank (fun i => (site (.clock i)).trans (finalClock i)) empty temp
  rw [stream] at endRun
  exact ⟨t+steps+time, by omega, out, (first.trans body).trans endRun, fun i => (preserve i).trans (site i)⟩

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointHalt

/-!
# Propagating an already accepted processor through its physical endpoint

The predecessor decoder installs the canonical halt, checks its elapsed time
and bypasses the signed instruction loop. The final processor accepts with
positive sign. An interior processor writes the canonical halted frame and
compares it with the outgoing candidate. Neither path consumes choice bits
or touches the record buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamTapeHandoff TeamPrivateFragment

variable {w p r k a m g d : ℕ} {Q Γ : Type}

/-- Acceptance of a propagated halt, including the global clock check. The last processor
has no successor link to test. -/
def haltValid (last : Bool) (r : ℕ) (elapsed limit : Word w) (candidate : List Bool) : Bool :=
  decide (elapsed ≤ limit ∧ (last = true ∨ (Frame.accepted elapsed : Frame w r).bits = candidate))

/-- The final in-budget halt has signed value +1 for every outgoing candidate. -/
theorem final_halt_weight (P : TeamOpcode.Program p r k a) (elapsed limit : Word w)
    (safe : elapsed ≤ limit) (candidate : List Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) (some false)
      (haltValid true r elapsed limit candidate)) = 1 := by
  simp only [haltValid, safe, true_or, and_self, decide_true, weight_finishLabel, ite_true]
  rfl

private theorem decoded_site (pub : Fin k → Word w) (pc : Fin p) (H limit elapsed max : Word w)
    (suffix : List Bool) (base : Stacks (Port r k d)) (u : TeamSite.Port r k d) :
    let core := TeamLocalClock.bank pub ⟨pc, fun _ => 0⟩ H limit elapsed max
    let mid := installStacks startup base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix)
    mid (.site u) = match u with
      | .clock j => core j
      | _ => base (.site u) := by
  intro core mid
  cases u with
  | clock j =>
    have h := installStacks_at startup_injective base
      (Startup.decoded pub (.accepted elapsed) H limit max suffix) (.clock j)
    cases j <;> exact h
  | _ =>
    apply installStacks_outside
    intro j
    cases j <;> simp [startup]

/-- Complete installed path for an already accepted predecessor on an arbitrary processor.
An excessive elapsed time rejects immediately. Otherwise the final processor returns +1,
and an interior processor returns +1 exactly for the identical successor frame. The incident
suffix, all record-buffer stacks and all other non-clock site ports retain their contents. -/
theorem halted_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) (entryPC : Fin p) (fits : p ≤ 2 ^ w) (pub : Fin k → Word w)
    (H limit elapsed max : Word w) (suffix bits : List Bool) (base : Stacks (Port r k (m * g)))
    (ready : base ∘ startup = Startup.input pub H limit max
      ((Frame.accepted elapsed : Frame w r).bits ++ suffix)) (payload : base .payload = []) :
    ∃ t ≤ Startup.budget r w + (7 * r + 45) * (w + 1), ∃ out,
      StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
        (finishLabel (some false) (haltValid last r elapsed limit (base .outgoing)), bits) out ∧
      out .incoming = suffix ∧ ∀ u, out (.site u) = match u with
        | .clock j => TeamLocalClock.bank pub ⟨entryPC, fun _ => 0⟩ H limit elapsed max j
        | _ => base (.site u) := by
  let f : Frame w r := .accepted elapsed
  let decoded := Startup.decoded pub f H limit max suffix
  let mid := installStacks startup base decoded
  let st : TeamOpcode.State w p r := ⟨entryPC, fun _ => 0⟩
  let core := TeamLocalClock.bank pub st H limit elapsed max
  obtain ⟨t, ht, pre⟩ := predecessor_run P lib last fits pub f H limit max suffix bits base ready
  change StackRuns (replay (code P lib)) t (.startup last (Startup.entry p r), bits) base
    (afterStartup last (if elapsed ≤ limit then .accepted else .reject), bits) mid at pre
  have inc : mid .incoming = suffix := installStacks_at startup_injective base decoded .wire
  have sites := decoded_site pub entryPC H limit elapsed max suffix base
  by_cases safe : elapsed ≤ limit
  · rw [ite_eq_left safe] at pre
    have raw : mid .outgoing = base .outgoing :=
      installStacks_outside base decoded (fun u => by cases u <;> simp [startup])
    have readyFinish : mid ∘ finish = Finish.bank core [] (base .outgoing) := by
      funext u
      cases u with
      | clock j => exact sites (.clock j)
      | candidate => exact raw
      | tmp => exact installStacks_at startup_injective base decoded .tmp
      | payload =>
        exact (installStacks_outside (l := Port.payload) base decoded
          (fun u => by cases u <;> simp [startup])).trans payload
    cases last with
    | true =>
      have fin := finish_run P lib (some false) (Finish.last_run (.accepted : Finish.Mode p)
        (Finish.bank core [] (base .outgoing))) mid readyFinish bits
      rw [installStacks_eq finish_injective mid _ (congrFun readyFinish)] at fin
      refine ⟨t + 2, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
      · nlinarith [Nat.zero_le (r * w)]
      · simpa only [haltValid, safe, true_or, and_self, decide_true, Finish.Mode.halted]
          using pre.trans fin
    | false =>
      obtain ⟨next, finishRun, preserved⟩ :=
        Finish.successor_run .accepted pub st.logged H limit elapsed max [] (base .outgoing)
      have fin := finish_run P lib (some false) finishRun mid readyFinish bits
      let out := installStacks finish mid next
      let cost := 2 * (8 * w + 3) + (r + 2) * (5 * w + 2) + 2 +
        (2 * min (1 + (r + 2) * w) (base .outgoing).length + 2) + 1 + 1
      refine ⟨t + cost, ?_, out, ?_, ?_, ?_⟩
      · have hmin := min_le_left (1 + (r + 2) * w) (base .outgoing).length
        dsimp only [cost]
        nlinarith [Nat.zero_le (r * w)]
      · by_cases he : (Frame.accepted elapsed : Frame w r).bits = base .outgoing <;>
          simpa only [haltValid, safe, Bool.false_eq_true, false_or, true_and, Finish.frame,
            he, decide_true, decide_false, ite_false, ite_true] using pre.trans fin
      · exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans inc
      · intro u
        cases u with
        | clock j =>
          exact (installStacks_at finish_injective mid next (.clock j)).trans (preserved j)
        | _ =>
          exact (installStacks_outside mid next (fun u => by cases u <;> simp [finish])).trans
            (sites _)
  · rw [ite_eq_right safe] at pre
    refine ⟨t, ?_, mid, ?_, inc, fun u => by cases u <;> exact sites _⟩
    · nlinarith [Nat.zero_le (r * w)]
    · simpa only [haltValid, safe, false_and, decide_false, finishLabel, Bool.false_eq_true,
        ite_false, afterStartup] using pre

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialGridWords

/-! # Recovering the fine unary positions in a conditioned public box

The host cell map can identify any number of unary vertices. Each original
weight still reads its own fine incidence, conditional on the cell's private
assignment and on the acceptance of its local product.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.PowerWords

open Crossing
open scoped BigOperators Classical

variable {D b : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param] {tags : N.Tables (Entry Param Gadget)}
    (words : PowerWords Team Param Gadget b N tags)
    {Cell : Type} [Fintype Cell] [DecidableEq Cell]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i)

/-- At the hosting cell read this occurrence at its original fine vertex.
At a different cell the same occurrence contributes zero. -/
noncomputable def hosted : (N.cellNetwork cell position).Tables (PowerSlot Team Param b → Bool) :=
  fun v a x w => if hw : cell (words.site w) = v then
    fineFactor cell words.selected v (hidden v) ⟨words.site w,hw⟩ a x w else false

omit [Fintype Cell] in
private theorem fine_false (v : Cell) (u : {i : N.Site // cell i = v}) (a x w)
    (hne : u.val ≠ words.site w) :
    fineFactor cell words.selected v (hidden v) u a x w = false := by
  cases hb : fineFactor cell words.selected v (hidden v) u a x w with
  | false => rfl
  | true => exact False.elim (hne (words.located u.val _ _ w hb).symm)

private theorem sum_hosted (v : Cell) (a x w) :
    (∑ u : {i : N.Site // cell i = v},
      slotPower w (fineFactor cell words.selected v (hidden v) u a x w)) =
    slotPower w (words.hosted cell position hidden v a x w) := by
  by_cases hw : cell (words.site w) = v
  · rw [hosted, dite_eq_left hw]
    apply Finset.sum_eq_single (⟨words.site w,hw⟩ : {i : N.Site // cell i = v})
    · intro u _ hne
      rw [words.fine_false cell hidden v u a x w (fun h => hne (Subtype.ext h)), slotPower_false]
    · simp
  · rw [hosted, dite_eq_right hw, slotPower_false]
    apply Finset.sum_eq_zero
    intro u _
    exact (congrArg (slotPower w) (words.fine_false cell hidden v u a x w
      (fun he => hw (he ▸ u.property)))).trans (slotPower_false _)

/-- Fixing one hidden assignment per cell yields a grouped power-word table.
The current public owner is the host cell of the original fine owner. -/
noncomputable def cellWords : PowerWords Team Param Gadget b
    (N.cellNetwork cell position) (conditionedCellTags cell position tags hidden) where
  site w := cell (words.site w)
  selected v a x w := if conditionedCellTags cell position tags hidden v a x ≠ 0 then
    words.hosted cell position hidden v a x w else false
  located v a x w h := by
    by_contra hn
    simp [hn, hosted] at h
  exact v a x := by
    by_cases hp : conditionedCellTags cell position tags hidden v a x ≠ 0
    · simp only [ite_eq_left hp]
      change (counters (∏ u : {i : N.Site // cell i = v}, fineFactor cell tags v (hidden v) u a x)).1 = _
      rw [counters_prod _ (fun u => Finset.prod_ne_zero_iff.mp hp u (Finset.mem_univ _)), counters_passed]
      have each (u : {i : N.Site // cell i = v}) :
          (counters (fineFactor cell tags v (hidden v) u a x)).1 =
            ∑ w, slotPower w (fineFactor cell words.selected v (hidden v) u a x w) :=
        words.exact u.val _ _
      simp_rw [each]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun w _ => words.sum_hosted cell position hidden v a x w
    · have hz := not_ne_iff.mp hp
      simp [hz, show counters (0 : Entry Param Gadget) = 0 from rfl]

section Uniform
variable {Q : Type} [Fintype Q] {origin finish : Q → N.Site} {S : ℕ}
    (packing : N.ChannelPacking origin finish S)

/-- Public channel addressing preserves every old owner. Failed padding resets
every selected occurrence at the affected box. -/
noncomputable def paddedWords : PowerWords Team Param Gadget b
    (N.uniformGrid origin finish S) (paddedFactor packing tags) where
  site := words.site
  selected v a x := if padOK packing v a x then unpackFactor packing words.selected v a x
    else fun _ => false
  located v a x w h := by
    by_cases hp : padOK packing v a x
    · rw [ite_eq_left hp] at h
      exact words.located v _ _ w h
    · simp [hp] at h
  exact v a x := by
    by_cases hp : padOK packing v a x
    · simp only [paddedFactor, ite_eq_left hp]
      exact words.exact v _ _
    · simp [paddedFactor, hp, show counters (0 : Entry Param Gadget) = 0 from rfl]

end Uniform

variable {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- The public grid of conditioned private boxes carries every original
unary position, including coincident host cells and shared padded channels. -/
noncomputable def gridWords : PowerWords Team Param Gadget b
    ((N.cellNetwork cell position).uniformGrid src dst H)
    (conditionedGridTags cell position packing tags hidden) :=
  (words.cellWords cell position hidden).paddedWords packing

end Diagonal.CellEntries.PowerWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPackMotionMeanMeasure

/-!
# Deck-uniform ideal bin probabilities in the moved pack

The ideal single-wire law samples a configuration from its continuous
position/direction law and a destination tile uniformly. Its normalization
uses the measurable partition into the actual relative configuration bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch Packing MeasureTheory Set
open scoped BigOperators Classical

variable {X : Type*} {B T : Type} [MeasurableSpace X] [Fintype B] [Fintype T]

/-- Ideal probability of a destination tile and a relative bin under the continuous
configuration measure and the independent uniform final deck translation. -/
noncomputable def tileBinLaw (μ : Measure X) (code : X → B) (a : T × B) : ℝ :=
  μ.real (code ⁻¹' {a.2}) / Fintype.card T

/-- All actual relative bins and tiles account for one unit of ideal mass. -/
theorem tileBinLaw_sum [Nonempty T] (μ : Measure X) [IsProbabilityMeasure μ]
    (code : X → B) (hm : ∀ b, MeasurableSet (code ⁻¹' {b})) :
    ∑ a : T × B, tileBinLaw μ code a = 1 := by
  rw [Fintype.sum_prod_type]
  have h : (∑ b, μ.real (code ⁻¹' {b})) = 1 := by
    simpa using (sum_measureReal_preimage_singleton (μ := μ) Finset.univ (f := code) (fun b _ => hm b))
  simp only [tileBinLaw, ← Finset.sum_div, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hT : (Fintype.card T : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

omit [Fintype B] in
/-- A nonzero ideal bin mass has a configuration carrying that address. -/
theorem tileBinLaw_support (μ : Measure X) (code : X → B) (a : T × B) :
    tileBinLaw μ code a ≠ 0 → ∃ x, code x = a.2 := by
  intro h
  by_contra! he
  have hem : code ⁻¹' {a.2} = ∅ := by ext x; simp [he x]
  simp [tileBinLaw,hem] at h

variable {D copies : ℕ} [NeZero D] {P : Type} {bits : P → ℕ} {K : Type*} {M : Type} [Fintype M]
variable (input : Fin copies → Pack D P bits K)
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option (T × B))
variable (prob : Fin copies → M → ℝ)
variable {Q : Type*} [PseudoMetricSpace Q] (place : ∀ i, M → (input i).layout.Site → Q)

/-- Applying continuous configuration-bin estimates and uniform deck translation to the actual
pack counts proves the required half-length bound. The length labels and signed-permutation
invariance concern the individual geometric bins, before aggregation into any pack mean. -/
theorem half_binMean_of_measure [Nonempty T] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm (T × B))
    (length : T × B → ℝ) (wireLength : Active input charged → ℝ)
    (μ : Active input charged → Measure X) [∀ w, IsProbabilityMeasure (μ w)]
    (code : Active input charged → X → B)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hbin : ∀ a, 0 ≤ length a) (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hm : ∀ w b, MeasurableSet ((code w) ⁻¹' {b}))
    (hgeom : ∀ w t x, length (t, code w x) = wireLength w)
    (hinv : ∀ w j a, μ w ((code w) ⁻¹' {(perm j a).2}) = μ w ((code w) ⁻¹' {a.2}))
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - tileBinLaw (μ w) (code w) a|
      ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  apply half_binMean input charged movedBin prob place ω perm length wireLength
    (fun w => tileBinLaw (μ w) (code w)) hmask hmove _ hbin hlen htag _ _ _ hclose
  · intro w
    rw [← hmove w (ω w.1)]
    exact dist_nonneg
  · intro w
    exact tileBinLaw_sum (μ w) (code w) (hm w)
  · intro w a h
    obtain ⟨x,hx⟩ := tileBinLaw_support (μ w) (code w) a h
    rw [← hgeom w a.1 x, hx]
  · intro w j a
    exact congrArg (fun mass => ENNReal.toReal mass / Fintype.card T) (hinv w j a)

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRowCircuit

/-!
# Boolean serializer for the old-band rectangles

Every reserved output row has a statically known kind and band. Its enable
bit uses only the old-row occupancy, old charge bit, and the band's matchedBand
flag. Empty matched intervals still own both hooks. Absent rows emit the
designated padding-site loop with width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows.Serializer

open Crossing SeedIntervals VPVNP.VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Occupancy, old charge and endpoint orientation input pins. -/
inductive Flag | occupied | charged | positive deriving DecidableEq
instance : Fintype Flag := ⟨{.occupied,.charged,.positive}, by intro f; cases f <;> simp⟩

/-- Input words for one reserved row. Terminal words are the two seed-site addresses. -/
inductive Word | oldSrc | oldDst | span | terminalPos | terminalNeg | pad deriving DecidableEq
instance : Fintype Word := ⟨{.oldSrc,.oldDst,.span,.terminalPos,.terminalNeg,.pad}, by intro f; cases f <;> simp⟩

/-- Word columns of each candidate edge row. Its occupancy bit is emitted separately. -/
inductive Column | src | dst | width deriving DecidableEq
instance : Fintype Column := ⟨{.src,.dst,.width}, by intro f; cases f <;> simp⟩

/-- One fixed input block per candidate row. -/
abbrev Input (w : ℕ) := Flag ⊕ (Word × Fin w)

/-- Occupancy and three word-valued columns of one output row. -/
abbrev Output (w : ℕ) := Unit ⊕ (Column × Fin w)

/-- A tail and a residual band always remain in the old exterior. -/
def isPrefix {D : ℕ} : Band D → Bool
  | some (_,true) => true
  | _ => false

/-- Kind 0 is the old source hook, kind 1 the destination hook, kind 2 the retained cable. -/
def enabled (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) : Bool :=
  flag .occupied && (if kind.val = 2 then !(flag .charged && matchedBand) else flag .charged && matchedBand)

/-- Word columns of the physically occupied candidate, before the padding mux. -/
def activeWord (kind : Fin 3) (positive : Bool) (v : Word → ℕ) : Column → ℕ
  | .width => v .span
  | .src => if kind.val = 1 then v .oldDst else v .oldSrc
  | .dst => if kind.val = 2 then v .oldDst else
      if (if kind.val = 0 then positive else !positive) then v .terminalPos else v .terminalNeg

/-- Arithmetic specification of a serialized row, including all unused candidate holes. -/
def columnValue (kind : Fin 3) (matchedBand : Bool) (flag : Flag → Bool) (v : Word → ℕ) (column : Column) : ℕ :=
  if enabled kind matchedBand flag then activeWord kind (flag .positive) v column
  else if column = .width then 0 else v .pad

private def enableBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Expr (Input w) :=
  let matched := (.input (.inl .charged) : Expr (Input w)).and (.const matchedBand)
  (.input (.inl .occupied) : Expr (Input w)).and (if kind.val = 2 then matched.not else matched)

private def activeBit {w : ℕ} (kind : Fin 3) (column : Column) (i : Fin w) : Expr (Input w) :=
  let f (v : Word) : Expr (Input w) := .input (.inr (v,i))
  match column with
  | .width => f .span
  | .src => if kind.val = 1 then f .oldDst else f .oldSrc
  | .dst => if kind.val = 2 then f .oldDst else
      let flag : Expr (Input w) := .input (.inl .positive)
      mux (if kind.val = 0 then flag else flag.not) (f .terminalPos) (f .terminalNeg)

private def rowBit {w : ℕ} (kind : Fin 3) (matchedBand : Bool) : Output w → Expr (Input w)
  | .inl _ => enableBit kind matchedBand
  | .inr (c,i) => mux (enableBit kind matchedBand) (activeBit kind c i)
      (if c = .width then .const false else .input (.inr (.pad,i)))

private theorem enable_eval {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) :
    (enableBit kind matchedBand).eval z = enabled kind matchedBand (z ∘ Sum.inl) := by
  by_cases h : kind.val = 2 <;> simp [enableBit,enabled,h,StatementCircuit.Expr.eval]

private theorem active_eval {w : ℕ} (kind : Fin 3) (c : Column) (z : Input w → Bool) :
    value (fun i => (activeBit kind c i).eval z) =
      activeWord kind (z (.inl .positive)) (fun v => value (fun i => z (.inr (v,i)))) c := by
  cases c
  · by_cases hk : kind.val = 1 <;> simp [activeBit,activeWord,hk,StatementCircuit.Expr.eval]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₀ : kind.val = 0 <;> cases hpos : z (.inl .positive) <;>
      simp [activeBit,activeWord,h₂,h₀,hpos,mux_eval,StatementCircuit.Expr.eval]
  · rfl

private theorem row_value {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Input w → Bool) (c : Column) :
    value (fun i => (rowBit kind matchedBand (.inr (c,i))).eval z) =
      columnValue kind matchedBand (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  have hzero (n : ℕ) : value (fun _ : Fin n => false) = 0 := by
    induction n with | zero => rfl | succ n ih => simp [value, ih]
  cases hp : enabled kind matchedBand (z ∘ Sum.inl)
  · cases c <;> simp [rowBit,columnValue,mux_eval,enable_eval,hp,StatementCircuit.Expr.eval,hzero]
  · simpa only [rowBit,columnValue,mux_eval,enable_eval,hp,ite_true,Function.comp_apply] using active_eval kind c z

private theorem row_size {w : ℕ} (kind : Fin 3) (matchedBand : Bool) (z : Output w) :
    (rowBit kind matchedBand z).size ≤ 64 := by
  rcases z with _ | ⟨c,i⟩
  · by_cases h : kind.val = 2 <;> simp [rowBit,enableBit,h,StatementCircuit.Expr.size]
  · by_cases h₂ : kind.val = 2 <;> by_cases h₁ : kind.val = 1 <;> by_cases h₀ : kind.val = 0 <;>
      cases c <;> simp [rowBit,enableBit,activeBit,h₂,h₁,h₀,mux,StatementCircuit.Expr.size]

variable {R σ : Type*} [Fintype R] [Fintype σ] {w : ℕ}

/-- Emit all padded rows on shared input pins. No gate list is replicated across bits of a cable. -/
noncomputable def frame (kind : R → Fin 3) (matchedBand : R → Bool)
    (source : Frame σ (R × Input w)) : Frame σ (R × Output w) :=
  source.step fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)

/-- Linear row-count bound with only a linear word-bit multiplier for the final mux stage. -/
theorem frame_size (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w)) :
    (frame kind matchedBand source).size ≤ source.size + Fintype.card R * (64*(1+3*w)) := by
  unfold frame
  have he := Frame.step_size_le source
    (fun (z : R × Output w) => (rowBit (kind z.1) (matchedBand z.1) z.2).rename (Prod.mk z.1)) 64
    (fun z => by simpa using row_size (kind z.1) (matchedBand z.1) z.2)
  have hc : Fintype.card Column = 3 := by decide
  simpa [Output,hc,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using he

/-- The shared-gate circuit returns exactly the specified occupancy and all three field words. -/
theorem frame_eval (kind : R → Fin 3) (matchedBand : R → Bool) (source : Frame σ (R × Input w))
    (x : σ → Bool) (r : R) :
    let z := fun i => source.eval x (r,i)
    (frame kind matchedBand source).eval x (r,.inl ()) = enabled (kind r) (matchedBand r) (z ∘ Sum.inl) ∧
      ∀ c, value (fun i => (frame kind matchedBand source).eval x (r,.inr (c,i))) =
        columnValue (kind r) (matchedBand r) (z ∘ Sum.inl) (fun f => value (fun i => z (.inr (f,i)))) c := by
  simp only [frame,Frame.step_eval,StatementCircuit.Expr.eval_rename]
  exact ⟨enable_eval _ _ _, fun c => row_value _ _ _ c⟩

end Shortening.StaticRows.Serializer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStaticRowHoles

/-! # Reading unused positions in the three old-band rectangles

A public row is occupied exactly when its old cable exists and the band's
selection agrees with the rectangle. The padded presentation places every
other position at its reserved dummy site as a loop of width zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.StaticRows

open Crossing SeedIntervals CombiningStep
open scoped Classical

variable {D m nEdges nSeeds : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

private def withinBand (row : Fin nEdges) (b : Band D) : Fin (nEdges*(2*D+1)) :=
  finProdFinEquiv (row, bandRow D b)

private theorem withinBand_eq {r r' : Fin nEdges} {b b' : Band D}
    (h : (withinBand r b).val = (withinBand r' b').val) : r = r' ∧ b = b' := by
  have hp := finProdFinEquiv.injective (Fin.ext h : withinBand r b = withinBand r' b')
  exact ⟨congrArg Prod.fst hp, (bandRow D).injective (congrArg Prod.snd hp)⟩

/-- Candidate public row for an old band. Kinds zero and one name its two
hooks, and kind two names its retained cable. -/
def bandCandidate (nSeeds : ℕ) (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    Fin (edgeCapacity e nEdges nSeeds) :=
  ⟨kind.val*(nEdges*(2*D+1)) + (withinBand row b).val, by
    have h := (withinBand row b).isLt
    have hk : kind.val ≤ 2 := by omega
    have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) hk
    dsimp only [edgeCapacity]
    omega⟩

/-- The public candidate number uses only the old row, the band number and the fixed stride. -/
theorem bandCandidate_val (kind : Fin 3) (row : Fin nEdges) (b : Band D) :
    (bandCandidate e nSeeds kind row b).val =
      kind.val*(nEdges*(2*D+1)) + ((bandRow D b).val + (2*D+1)*row.val) := rfl

variable [NeZero D] {P : Type*} {bits : P → ℕ} (p : Pack D P bits K) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (old : p.layout.Edge ↪ Fin nEdges) (seed : A ↪ Fin nSeeds)

/-- The two hook names of every selected old band agree with their public candidates. -/
theorem hook_candidate (c : ↥((partition p.layout bin perm m).selected)) :
    edgeRows e p bin perm old seed (.inl (.inl c)) = bandCandidate e nSeeds 0 (old c.val.1) c.val.2 ∧
    edgeRows e p bin perm old seed (.inl (.inr c)) = bandCandidate e nSeeds 1 (old c.val.1) c.val.2 := by
  constructor <;> apply Fin.ext
  · simp only [bandCandidate, Fin.val_zero, zero_mul, zero_add]
    rfl
  · simp only [bandCandidate, Fin.val_one, one_mul]
    rfl

/-- Every unselected old band is named by its kind-two candidate. -/
theorem retained_candidate
    (c : {c : (layout p.layout bin perm m).Edge // c ∉ (partition p.layout bin perm m).selected}) :
    edgeRows e p bin perm old seed (.inr (.inl c)) = bandCandidate e nSeeds 2 (old c.val.1) c.val.2 := by
  apply Fin.ext
  rw [retainedRow, bandCandidate_val]
  simp only [bandAddress]
  omega

omit [NeZero D] in
private theorem candidate_inj {k k' : Fin 3} {r r' : Fin nEdges} {b b' : Band D}
    (hc : bandCandidate e nSeeds k r b = bandCandidate e nSeeds k' r' b') :
    k = k' ∧ r = r' ∧ b = b' := by
  have hval := congrArg Fin.val hc
  change k.val*(nEdges*(2*D+1)) + (withinBand r b).val =
    k'.val*(nEdges*(2*D+1)) + (withinBand r' b').val at hval
  have h := (withinBand r b).isLt
  have h' := (withinBand r' b').isLt
  have hk : k = k' := by
    fin_cases k <;> fin_cases k' <;> simp_all <;> omega
  subst k'
  exact ⟨rfl, withinBand_eq (Nat.add_left_cancel hval)⟩

/-- Occupancy of all three static rectangles, including old row names that
have no cable. The selected bands appear only in kinds zero and one. -/
theorem bandCandidate_mem_iff (k : Fin 3) (r : Fin nEdges) (b : Band D) :
    bandCandidate e nSeeds k r b ∈ Set.range (edgeRows e p bin perm old seed) ↔
      ∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2) := by
  constructor
  · rintro ⟨(u|u),hu⟩
    · rcases u with c | c
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).1.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((hook_candidate e p bin perm old seed c).2.symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_true c.property (by decide)⟩
    · rcases u with c | ⟨a,c⟩
      · obtain ⟨hk,hr,hb⟩ := candidate_inj e ((retained_candidate e p bin perm old seed c).symm.trans hu)
        exact ⟨c.val.1,hr, by rw [← hb, ← hk]; exact iff_of_false c.property (by decide)⟩
      · have hx := congrArg Fin.val hu
        rw [bankRow] at hx
        change _ = k.val*(nEdges*(2*D+1)) + (withinBand r b).val at hx
        have hr := (withinBand r b).isLt
        have hmul := Nat.mul_le_mul_right (nEdges*(2*D+1)) (show k.val ≤ 2 by omega)
        omega
  · rintro ⟨c,rfl,hc⟩
    fin_cases k
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inl v),(hook_candidate e p bin perm old seed v).1⟩
    · let v : ↥((partition p.layout bin perm m).selected) := ⟨(c,b),hc.mpr (by decide)⟩
      exact ⟨.inl (.inr v),(hook_candidate e p bin perm old seed v).2⟩
    · let v : {z : (layout p.layout bin perm m).Edge // z ∉ (partition p.layout bin perm m).selected} :=
        ⟨(c,b),fun h => (by decide : ¬(2 : Fin 3).val < 2) (hc.mp h)⟩
      exact ⟨.inr (.inl v),retained_candidate e p bin perm old seed v⟩

/-- A missing input cable leaves all three candidate rectangles unoccupied. -/
theorem bandCandidate_missing (k : Fin 3) (r : Fin nEdges) (b : Band D) (hr : r ∉ Set.range old) :
    bandCandidate e nSeeds k r b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨c,hc,_⟩ := (bandCandidate_mem_iff e p bin perm old seed k r b).mp h
  exact hr ⟨c,hc⟩

/-- At an occupied old row, a rectangle of the wrong kind stays empty. -/
theorem bandCandidate_wrong_kind (k : Fin 3) (c : p.layout.Edge) (b : Band D)
    (wrong : ¬((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    bandCandidate e nSeeds k (old c) b ∉ Set.range (edgeRows e p bin perm old seed) := by
  intro h
  obtain ⟨u,hu,hkind⟩ := (bandCandidate_mem_iff e p bin perm old seed k (old c) b).mp h
  exact wrong (old.injective hu ▸ hkind)

/-- The real padded output gives dummy endpoints and width zero exactly as
required when the old row is missing or its band belongs in another rectangle. -/
theorem bandCandidate_hole (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (dummy : Fin (edgeCapacity e nEdges nSeeds) → SiteShape e p A)
    (k : Fin 3) (r : Fin nEdges) (b : Band D)
    (hole : ¬∃ c : p.layout.Edge, old c = r ∧ ((c,b) ∈ (partition p.layout bin perm m).selected ↔ k.val < 2)) :
    let N := (output e p bin perm positive first q).layout
    let L := Packing.Names.layout N (outputRows e p bin perm positive first q old seed) dummy
    let i := Packing.Names.rowSlot (bandCandidate e nSeeds k r b)
    L.src i = dummy i ∧ L.dst i = dummy i ∧ L.width i = 0 :=
  Packing.Names.unused_row (output e p bin perm positive first q).layout
    (outputRows e p bin perm positive first q old seed) dummy (bandCandidate e nSeeds k r b)
    (fun h => hole ((bandCandidate_mem_iff e p bin perm old seed k r b).mp h))

end Shortening.StaticRows

end BorderVNP
end Computability
end OAI

end
