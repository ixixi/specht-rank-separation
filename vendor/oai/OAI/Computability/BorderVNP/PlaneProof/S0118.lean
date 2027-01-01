module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import OAI.Computability.BorderVNP.PlaneProof.S0055
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0089
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0110
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0102

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteChunk

/-! # Charged local instruction paths before the handoff

A local execution records each fetched action, its complete old-word and choice
payload, and the native sign at its successor. The processor keeps these data
private. Its two countdowns, incoming control, and exact outgoing control are
sufficient to concatenate the executions of successive blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape TeamRAM TeamTapeHandoff

variable {w p r : ℕ}

/-- Each physical instruction reads its guessed old words first, followed by its
own RAM or private choices. -/
def eventBits (e : Event w) : List Bool := TeamBurstProbe.choices e.old ++ e.choices

/-- Complete choice spelling of one local block, with empty deterministic events included. -/
def chunkBits (es : List (Event w)) : List Bool := es.flatMap eventBits

/-- Finite control spelling of each native sign. -/
def signBit : Sign → Option Bool
  | .zero => none
  | .plus => some false
  | .minus => some true

@[simp] theorem signBit_value (s : Sign) : TeamPrivateCall.sign (signBit s) = s := by cases s <;> rfl

/-- Accumulate the local instruction weights in physical finite control. -/
def chunkSign (sg : Option Bool) (es : List (Event w)) : Option Bool :=
  es.foldl (fun s e => Loop.times s (signBit e.sign)) sg

/-- The actual sign accumulator returns the product of all native event weights,
including a private call returning zero. -/
theorem chunkSign_value (sg : Option Bool) (es : List (Event w)) :
    (TeamPrivateCall.sign (chunkSign sg es)).value =
      (TeamPrivateCall.sign sg).value * (es.map (fun e => e.sign.value)).prod := by
  induction es generalizing sg with
  | nil => simp [chunkSign]
  | cons e es ih =>
    change (TeamPrivateCall.sign (chunkSign (Loop.times sg (signBit e.sign)) es)).value = _
    simp [ih, Loop.value_times, mul_assoc]

/-- A finite sequence of locally executed signed instructions inside one guarded
block. The countdown and burst bound are checked on every transition. -/
inductive Chunk (P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)) :
    TeamOpcode.State w p r → Window w → List (Event w) → TeamOpcode.State w p r → Window w → Prop
  | nil (s c) : Chunk P s c [] s c
  | cons {s c e next es last fin} (action : (P s).action = some e.action)
      (advance : (P s).advance e.choices e.old = some (next,e.sign))
      (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
      (rest : Chunk P next (c.charge e.action.extra) es last fin) :
      Chunk P s c (e::es) last fin

variable {P : TeamOpcode.State w p r → Instr w (TeamOpcode.State w p r)}
variable {s next last : TeamOpcode.State w p r} {c fin : Window w} {es : List (Event w)}

/-- A guarded segment can be followed by any locally valid accepting continuation. -/
theorem Chunk.append_local (h : Chunk P s c es last fin) {tail : List (Event w)}
    (rest : Local P last tail) : Local P s (es++tail) := by
  induction h with
  | nil => exact rest
  | cons action advance _ _ _ ih => exact ⟨action,_,advance,ih rest⟩

/-- Every processor segment has the same integer clock and countdowns as its summed
native charge. The cap remains the supplied read-only word. -/
theorem Chunk.clock (h : Chunk P s c es last fin) (safe : c.Safe) :
    cost es ≤ c.block.val ∧ cost es ≤ c.global.val ∧ fin.Safe ∧
      fin.block.val = c.block.val-cost es ∧ fin.global.val = c.global.val-cost es ∧
      fin.elapsed.val = c.elapsed.val+cost es ∧ fin.cap = c.cap := by
  induction h with
  | nil => simp [cost, RAMBuckets.cost, safe]
  | @cons s c e next es last fin act go fits cap tail ih =>
    obtain ⟨hb,hg,ht,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨rb,rg,rs,fb,fg,ft,fc⟩ := ih hs
    obtain ⟨lb,lg⟩ := fits
    rw [hb] at rb fb
    rw [hg] at rg fg
    rw [ht] at ft
    rw [show cost (e::es) = 1+e.action.extra+cost es from rfl]
    exact ⟨by omega, by omega, rs, by omega, by omega, by omega, fc⟩

/-- Form the maximal processor prefix of a complete locally valid path. Native
branch identities and all guessed values are preserved through the greedy split. -/
theorem chunk_of_prefix {front tail : List (Event w)}
    (valid : Local P s (front++tail)) (bound : ∀ e ∈ front, e.action.extra ≤ c.cap.val)
    (block : cost front ≤ c.block.val) (global : cost front ≤ c.global.val) (safe : c.Safe) :
    ∃ last fin, Chunk P s c front last fin ∧ Local P last tail := by
  induction front generalizing s c with
  | nil => exact ⟨s,c,.nil ..,valid⟩
  | cons e es ih =>
    obtain ⟨ha, next, hn, rest⟩ := valid
    have hcost : cost (e::es) = 1+e.action.extra+cost es := rfl
    rw [hcost] at block global
    have fits : c.Fits e.action.extra := ⟨by omega,by omega⟩
    obtain ⟨hb,hg,_,hs⟩ := c.charged_values e.action.extra safe fits
    obtain ⟨last, fin, run, rem⟩ := ih (s := next) (c := c.charge e.action.extra) rest
      (fun f hf => bound f (List.mem_cons_of_mem e hf)) (by rw [hb]; omega) (by rw [hg]; omega) hs
    exact ⟨last,fin,.cons ha hn fits (bound e (by simp)) run,rem⟩

end TeamSite

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteWorkBurst

/-! # Shared physical bank across a private-call burst and native return

The guarded burst reads its operands from the charged RAM, emits the timed
records in order, and passes the words to the native machine through their
shared private-input port. On return the private workspace is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Work

open VPVNP BurstRAM RAMTape TeamPrivateFragment
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {r k w p a d m g H : ℕ} {hw : 2 ≤ w+1}
variable {rs : List (WordRecord (w+1))}

/-- Replace only the physical ports accessible to the burst submachine. -/
def withBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) : Stacks (Port r k d)
  | .clock (.isa (.reg i)) => u (.reg i)
  | .clock .stamp => u .stamp
  | .clock .maxBurst => u .maxBurst
  | .burst j => u (.step j)
  | .guard j => u (.guard j)
  | .high => u .high
  | j => s j

/-- Mounting the complete burst leaves all private tape and non-register ISA stacks untouched. -/
theorem installBurst (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r)) :
    installStacks Loop.burstPort s u = withBurst s u := by
  apply installStacks_frame Loop.burstPort_injective
  · intro j; cases j <;> rfl
  · intro j hj
    cases j with
    | clock j =>
      cases j with
      | isa i =>
        cases i with
        | reg i => exact (hj (.reg i) rfl).elim
        | _ => rfl
      | stamp => exact (hj .stamp rfl).elim
      | maxBurst => exact (hj .maxBurst rfl).elim
      | _ => rfl
    | burst i => exact (hj (.step i) rfl).elim
    | guard i => exact (hj (.guard i) rfl).elim
    | high => exact (hj .high rfl).elim
    | _ => rfl

private theorem burstClock (s : Stacks (Port r k d)) (u : Stacks (TeamBurstCallbackSetup.Port r))
    (regs : ∀ i, u (.reg i) = s (isa (.reg i))) (stamp : u .stamp = s (.clock .stamp))
    (cap : u .maxBurst = s (.clock .maxBurst)) : withBurst s u ∘ Port.clock = s ∘ Port.clock := by
  funext j
  cases j with
  | isa j => cases j with
    | reg i => exact regs i
    | _ => rfl
  | stamp => exact stamp
  | maxBurst => exact cap
  | _ => rfl

/-- A valid physical burst produces the exact record suffix, fills the private
input in chronological order, and retains every clock and architectural port.
Its last transition already enters the real private loader. -/
theorem burst_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
        (.privateCall sg j pc (.load .start),suffix) out ∧
      Bank hw H (rs++TeamBurstProbe.records start tick vs) (TeamPrivateCall.inputBits vs) out ∧
      out ∘ Port.clock = s ∘ Port.clock := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  let base := s ∘ Loop.burstPort
  have ready := h.burstReady addr len address count stamp maxBurst
  obtain ⟨t,u,ht,run,step,raw,marks,width,saved,regs,st,cap',guard,high⟩ :=
    TeamBurstCallback.replay_callback (Loop.code P lib) Loop.burstPort Loop.burstPort_injective label resume
      (fun _ => rfl) s ready legal free vs hv suffix
  rw [installStacks_eq Loop.burstPort_injective s base (fun _ => rfl), installBurst] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++suffix) s
      (label (TeamBurstCallback.start addr len),TeamBurstProbe.choices vs++suffix) s := .cons (.goto rfl) (.nil ..)
  refine ⟨_,_,by omega,first.trans run,?_,burstClock s u regs st cap'⟩
  refine ⟨?_,step.scratch,step.lifted,step.buffer,step.fields,?_,
    raw.trans (TeamBurstProbe.bytes_eq_inputBits _),h.temp,h.tracks⟩
  · intro i
    cases i with
    | address => rw [show withBurst s u (probe (.operand .address)) = _ from step.address, length_wordBits]
    | tick => rw [show withBurst s u (probe (.operand .tick)) = _ from step.time, length_wordBits]
    | before => rw [show withBurst s u (probe (.operand .before)) = [] from step.before]; simp
    | after => rw [show withBurst s u (probe (.operand .after)) = [] from step.after]; simp
  · intro aux
    cases aux with
    | reverse => change (u (.step .privateReverse)).length ≤ w; rw [show u (.step .privateReverse) = [] from step.bytes]; simp
    | marks => change (u (.step .marks)).length ≤ w; simp [marks]
    | width => change (u (.step .width)).length ≤ w; simp [width]
    | saved => change (u (.step .saved)).length ≤ w; simp [saved]
    | high => change (u .high).length ≤ w; simp [high]
    | guard i =>
      change (u (.guard i)).length ≤ w; rw [guard]
      cases i with
      | length => change (s (isa (.reg len))).length ≤ w; simp [count]
      | address => exact h.aux (.guard .address)
      | cap => exact h.aux (.guard .cap)
      | _ => exact Nat.zero_le _

/-- An invalid burst takes a deterministic finite prefix to a genuine rejecting
halt in the site loop. No RAM-word or private choices are consumed. -/
theorem reject_burst_label (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1 + TeamBurstCallback.rejectCost w, ∃ b,
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s ((.burst sg j addr len pc (.entry TeamBurstEntry.rejection)),suffix) b ∧
      Loop.code P lib (.burst sg j addr len pc (.entry TeamBurstEntry.rejection)) = .halt false := by
  let label := Loop.Label.burst (P := P) (Q := Q) (m := m) (g := g) sg j addr len pc
  let resume := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc (.load .start)
  obtain ⟨t,ht,b,run,reject⟩ := TeamBurstCallback.start_invalid_label (Loop.code P lib) Loop.burstPort
    Loop.burstPort_injective label resume (fun _ => rfl) s
    (h.burstReady addr len address count stamp maxBurst) bad
  rw [installStacks_eq Loop.burstPort_injective s (s ∘ Loop.burstPort) (fun _ => rfl)] at run
  have first : StackRuns (replay (Loop.code P lib)) 1
      (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s
      (label (TeamBurstCallback.start addr len),suffix) s := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,_,first.trans (replay_segment run suffix),reject⟩

/-- An invalid private call halts with zero weight before any old-word guess. -/
theorem reject_burst (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (bad : ¬ (length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)) (suffix : List Bool) :
    ∃ t ≤ 1 + TeamBurstCallback.rejectCost w, ∃ q b,
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))),suffix) s (q,suffix) b ∧
      Loop.code P lib q = .halt false := by
  obtain ⟨t,ht,b,run,halt⟩ := reject_burst_label P lib sg j addr len pc h start length tick cap
    address count stamp maxBurst bad suffix
  exact ⟨t,ht,_,b,run,halt⟩

/-- The native compiler receives exactly one occupied stack, containing the shared
burst argument. Every loader and private tape scratch location is empty. -/
theorem Bank.privateInput {s : Stacks (Port r k (m*g))} {bits : List Bool}
    (h : Bank hw H rs bits s) : s ∘ privateTape = TeamPrivateInput.initial bits := by
  funext i
  rcases i with bit | i
  · cases bit <;> first | exact h.raw | exact h.temp
  · exact h.tracks i

/-- Native return clears precisely the private stack ports. -/
def clearPrivate (s : Stacks (Port r k d)) : Stacks (Port r k d)
  | .burst .privateInput | .privateTemp | .track _ => []
  | j => s j

/-- Framing the native interpreter's empty return bank clears its shared raw
input, temporary stack, and all its work tapes. -/
theorem installPrivate (s : Stacks (Port r k (m*g))) :
    installStacks privateTape s (fun _ => []) = clearPrivate s := by
  apply installStacks_frame privateTape_injective
  · rintro (b | i) <;> first | cases b <;> rfl | rfl
  · intro i hi
    cases i with
    | burst j => cases j with
      | privateInput => exact (hi (.inl false) rfl).elim
      | _ => rfl
    | privateTemp => exact (hi (.inl true) rfl).elim
    | track j => exact (hi (.inr j) rfl).elim
    | _ => rfl

/-- A native return preserves the completed physical record prefix. -/
theorem Bank.clearPrivate {s : Stacks (Port r k d)} {bits : List Bool} (h : Bank hw H rs bits s) :
    Ready hw H rs (clearPrivate s) := by
  refine ⟨h.short,h.scratch,h.lifted,h.buffer,h.fields,?_,rfl,rfl,fun _ => rfl⟩
  intro j; have hj := h.aux j; cases j <;> exact hj

/-- Execute the mounted signed native subroutine in the site loop, consume its true
choices, multiply the returned sign, and deliver the common resume label. -/
theorem native_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (pc : Fin p) (vs : List (Word w))
    {s : Stacks (Port r k (m*g))} (h : Bank hw H rs (TeamPrivateCall.inputBits vs) s)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t ≤ (2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6,
      StackRuns (replay (Loop.code P lib)) t (.privateCall sg j pc (.load .start),choices++suffix) s
        (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := by
  obtain ⟨t,ht,run⟩ := (lib j).run vs native suffix s h.privateInput
  let label := Loop.Label.privateCall (P := P) (Q := Q) (m := m) (g := g) sg j pc
  have lift := TeamLink.replay_lift run (Loop.code P lib) id Function.injective_id label s (by
    intro q hq; cases q <;> first | rfl | simp [Macro.rows,TeamPrivateCompiler.code] at hq)
  have hid (b : Stacks (Port r k (m*g))) : installStacks id s b = b :=
    funext (installStacks_at Function.injective_id s b)
  rw [hid,hid,installPrivate] at lift
  have last : StackRuns (replay (Loop.code P lib)) 1 (label (.result sign),suffix) (clearPrivate s)
      (Loop.resume (Loop.times sg sign) pc,suffix) (clearPrivate s) := .cons (.goto rfl) (.nil ..)
  exact ⟨_,by omega,lift.trans last⟩

/-- Exact joined execution of one valid private-call instruction on the common bank.
The physical record prefix, register/clock frame, chronological choice spelling,
and multiplied sign all survive return to the next instruction. -/
theorem private_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (j : Fin a) (addr len : Fin r) (pc : Fin p)
    {s : Stacks (Port r k (m*g))} (h : Ready hw H rs s) (start length tick cap : Word w)
    (address : s (isa (.reg addr)) = wordBits start) (count : s (isa (.reg len)) = wordBits length)
    (stamp : s (.clock .stamp) = wordBits tick) (maxBurst : s (.clock .maxBurst) = wordBits cap)
    (legal : length.val ≤ cap.val ∧ start.val+length.val ≤ 2^w)
    (free : rs.length+2*length.val ≤ 4*H) (vs : List (Word w)) (hv : vs.length = length.val)
    {n choices sign u} (native : Run (TeamPrivateTape.trackTable (lib j).alphabet (lib j).table)
      n (lib j).start ((lib j).initial vs) choices sign u) (suffix : List Bool) :
    ∃ t out, t ≤ 1 + TeamBurstCallback.entryCost w length.val + TeamBurstProbe.loopTime w length.val 0 +
        ((2*g+4)*(vs.length*w) + n*(3*(m*g)+2) + 2*(m*g)+6) ∧
      StackRuns (replay (Loop.code P lib)) t
        (.clock sg (.exit (.callback (.call j addr len pc))), TeamBurstProbe.choices vs++(choices++suffix)) s
        (Loop.resume (Loop.times sg sign) pc,suffix) out ∧
      Ready hw H (rs++TeamBurstProbe.records start tick vs) out ∧ out ∘ Port.clock = s ∘ Port.clock := by
  obtain ⟨t,b,ht,burst,ready,clock⟩ := burst_run P lib sg j addr len pc h start length tick cap
    address count stamp maxBurst legal free vs hv (choices++suffix)
  obtain ⟨t',ht',run⟩ := native_run P lib sg j pc vs ready native suffix
  exact ⟨_,_,Nat.add_le_add ht ht',burst.trans run,ready.clearPrivate,clock⟩

end TeamSite.Work

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInitialGrid

/-! # Tagged terms at the publicly addressed grid boxes

A private assignment of every fine in-cell wire gives one term on the uniform
grid. Padding of the public channels is a local zero-one test. Summing over all
private assignments gives the original fine contraction.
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
    {Q : Type} [Fintype Q] {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

section Uniform
variable {M : Network D P bits} {origin finish : Q → M.Site} {S : ℕ}
    (c : M.ChannelPacking origin finish S)

/-- Restrict a local public cable word to the private subword used by each
incident edge. The site reads only its own ends, even at a loop. -/
noncomputable def unpackFactor {A : Type*} (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => f v (fun e i => a ⟨c.channel e.val,
    e.property.imp ((c.src_eq e.val).trans) ((c.dst_eq e.val).trans)⟩ (c.address ⟨e.val,i⟩).2) x

/-- The per-box padding check at its actual public channel incidences. -/
def padOK : (M.uniformGrid origin finish S).Tables Prop :=
  fun _ a _ => ∀ q, c.ZeroPad q.val (a q)

/-- A private tagged term read from the public padded words, or zero at a failed pad check. -/
noncomputable def paddedFactor {A : Type*} [Zero A] (f : M.Tables A) :
    (M.uniformGrid origin finish S).Tables A :=
  fun v a x => if padOK c v a x then unpackFactor c f v a x else 0

variable {Param Gadget E : Type*} [CommSemiring E] (values : Gadget → E)

/-- Interpreting a single padded tagged term commutes with the public channel decoder. -/
theorem interpret_paddedFactor (f : M.Tables (Entry Param Gadget)) (v a x) :
    interpret values (paddedFactor c f v a x) =
      c.tables (fun i z y => interpret values (f i z y)) v a x := by
  by_cases h : padOK c v a x
  · rw [paddedFactor, ite_eq_left h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_left h]
    rfl
  · rw [paddedFactor, ite_eq_right h, Network.ChannelPacking.tables]
    unfold padOK at h
    rw [ite_eq_right h, map_zero]

end Uniform

variable {Param Gadget E : Type*} [CommSemiring E] (tags : N.Tables (Entry Param Gadget))
    (values : Gadget → E)

/-- For a whole vector of fixed private assignments the retained cell table
is one tagged local term in the actual physical, uniformly padded grid. -/
noncomputable def conditionedGridTags (hidden : ∀ i, N.InsideAssignment cell i) :
    ((N.cellNetwork cell position).uniformGrid src dst H).Tables (Entry Param Gadget) :=
  paddedFactor packing (conditionedCellTags cell position tags hidden)

/-- The packed polynomial entry at one public box sums only the hidden
assignments of that box. Other boxes' private wires need no guess here. -/
theorem gridTables_eq_local_sum (v : Cell) (a x) :
    packing.tables (N.cellTables cell position (fun i z y => interpret values (tags i z y))) v a x =
    ∑ h : N.InsideAssignment cell v, interpret values (conditionedGridTags cell position packing tags
      (Function.update (fun _ _ _ => false) v h) v a x) := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.tables]
  split
  · rw [cellTables_eq_local_sum]
    apply Finset.sum_congr rfl
    intro h _
    simp only [conditionedCellTags, Function.update_self]
  · simp

/-- Sum over the independent fine assignments of each box after fixing all
crossing words. There is one fine assignment for each such vector and boundary. -/
theorem sum_conditioned_cell_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, (N.cellNetwork cell position).value
      (fun v z y => interpret values (conditionedCellTags cell position tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  unfold Network.value
  rw [Finset.sum_comm]
  let term (q : N.CrossingAssignment cell × (∀ i, N.InsideAssignment cell i)) :=
    ∏ v, (N.cellNetwork cell position).read
      (fun u z y => interpret values (conditionedCellTags cell position tags q.2 u z y)) q.1 x v
  trans ∑ q, term q
  · rw [Fintype.sum_prod_type]
    exact Finset.sum_congr (Finset.ext fun _ => by simp) fun _ _ => rfl
  symm
  apply Fintype.sum_equiv (N.cellAssignmentEquiv cell)
  intro a
  change (∏ v, interpret values (N.read tags a x v)) = _
  rw [← map_prod (interpret values)]
  trans interpret values (∏ c, cellEntry N cell tags ((N.cellAssignmentEquiv cell a).1)
    ((N.cellAssignmentEquiv cell a).2) x c)
  · rw [prod_cellEntry, Equiv.symm_apply_apply]
    rfl
  · rw [map_prod]
    apply Finset.prod_congr rfl
    intro c _
    exact congrArg (interpret values) (conditionedCellTags_read cell position tags _ _ x c).symm

/-- Expanding all private cell assignments gives exactly the fine polynomial
network, with every public channel read from its assigned slot and every
unused position forced to zero. -/
theorem sum_conditioned_grid_value (x : Ports bits) :
    (∑ h : ∀ i, N.InsideAssignment cell i, ((N.cellNetwork cell position).uniformGrid src dst H).value
      (fun v z y => interpret values (conditionedGridTags cell position packing tags h v z y)) x) =
    N.value (fun v z y => interpret values (tags v z y)) x := by
  simp only [conditionedGridTags, interpret_paddedFactor, Network.ChannelPacking.value_uniformGrid]
  exact sum_conditioned_cell_value cell position tags values x

end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPowerCopies

/-! # Power words in repeated bottom boxes and parallel child packs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing Shortening MvPolynomial
open scoped Classical BigOperators

variable {D b c : ℕ} {P I : Type} [Fintype I] {bits : P → ℕ}
    {Team Param Gadget : Type*} [Fintype Team] [Fintype Param]

/-- One slice of the incident words at a repeated public grid box. Hidden
private variables can differ among the copies, so each slice has its own table. -/
def gridSlice {N : Network D P bits} {V : Type*} (i : Fin c) (table : N.Tables V) :
    (N.repeatGrid c).Tables V :=
  fun v z x => table v (fun e => Profile.blocks (z e) i)
    (fun p => x ⟨(i,p.val),p.property⟩)

/-- A public bottom site multiplies all conditioned copy terms in one box. -/
noncomputable def repeatedTags {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget)) : (N.repeatGrid c).Tables (Entry Param Gadget) :=
  fun v z x => ∏ i, gridSlice i (tags i) v z x

omit [Fintype Param] in
/-- The interpreted grouped box contracts exactly as the product of all the
conditioned copies on independent external words. -/
theorem value_repeatedTags {N : Network D P bits} {E : Type*} [CommSemiring E]
    (tags : Fin c → N.Tables (Entry Param Gadget)) (values : Gadget → E)
    (x : Ports (fun p : Fin c × P => bits p.2)) :
    (N.repeatGrid c).value (fun v z y => interpret values (repeatedTags tags v z y)) x =
      ∏ i, N.value (fun v z y => interpret values (tags i v z y)) (fun p => x (i,p)) := by
  unfold Network.value
  rw [Fintype.prod_sum]
  apply Fintype.sum_equiv (N.repeatWords c)
  intro a
  simp only [Network.read, repeatedTags, map_prod, gridSlice, Network.repeatWords]
  exact Finset.prod_comm

namespace PowerWords

/-- Keeping all copy numbers as part of the original batch labels makes
the single, repeated grid site account for each unary word precisely once. -/
noncomputable def repeated {N : Network D P bits}
    (tags : Fin c → N.Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b N (tags i)) :
    PowerWords (Fin c × Team) Param Gadget b (N.repeatGrid c) (repeatedTags tags) where
  site w := (words w.1.1).site (w.1.2, w.2)
  selected v z x w := if repeatedTags tags v z x = 0 then false else
    gridSlice w.1.1 (words w.1.1).selected v z x (w.1.2, w.2)
  located v z x w hb := by
    split at hb
    · contradiction
    · exact (words w.1.1).located v _ _ _ hb
  exact v z x := by
    by_cases hz : repeatedTags tags v z x = 0
    · simp only [hz, ite_true, slotPower_false, Finset.sum_const_zero]
      rfl
    · simp only [hz, ite_false]
      have allp := Finset.prod_ne_zero_iff.mp hz
      rw [repeatedTags, counters_prod (fun i => gridSlice i (tags i) v z x)
        (fun i => allp i (Finset.mem_univ i)), counters_passed]
      change (∑ i, (counters (tags i v _ _)).1) = _
      simp_rw [(words _).exact]
      simp only [PowerSlot, Fintype.sum_prod_type, gridSlice, slotPower]
      rfl

private theorem child_sum (i : I) (sel : PowerSlot Team Param b → Bool) :
    (∑ w, slotPower w (sel w)) =
      ∑ w : PowerSlot (I × Team) Param b, slotPower w
        (if w.1.1 = i then sel (w.1.2,w.2) else false) := by
  simp only [PowerSlot, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i]
  · simp only [ite_true]
    rfl
  · intro j _ hji
    simp [hji]
  · simp

/-- Parallel packs use the pair of the child index and its batch as their
new batch label. All seed and initial sites retain their own local tables. -/
noncomputable def parallel {N : I → Network D P bits}
    (tags : ∀ i, (N i).Tables (Entry Param Gadget))
    (words : ∀ i, PowerWords Team Param Gadget b (N i) (tags i)) :
    PowerWords (I × Team) Param Gadget b (Network.parallel N) (Network.parallelTables N tags) where
  site w := ⟨w.1.1, (words w.1.1).site (w.1.2, w.2)⟩
  selected v z x w := if w.1.1 = v.1 then
    Network.parallelTables N (fun i => (words i).selected) v z x (w.1.2, w.2) else false
  located v z x w hb := by
    rcases v with ⟨i,v⟩
    rcases w with ⟨⟨j,t⟩,p,k⟩
    split at hb
    · rename_i hj
      change j = i at hj
      subst j
      exact congrArg (Sigma.mk i) ((words i).located v _ _ (t,p,k) hb)
    · contradiction
  exact v z x := by
    rcases v with ⟨i,v⟩
    change (counters (tags i v _ _)).1 = _
    refine ((words i).exact v _ _).trans ?_
    exact child_sum i (Network.parallelTables N (fun i => (words i).selected) ⟨i,v⟩ z x)

end PowerWords
end Diagonal.CellEntries

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchInitialTags

/-! # Initial power and Boolean events on the physical batched query network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.VerifierNetwork MvPolynomial ParseBatch ParseBatchTrees
open Diagonal.CellEntries
open scoped Classical

variable {m g n r : ℕ} {Gadget E : Type*} [CommRing E]
variable (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit)

private abbrev Param (m g n : ℕ) := GrammarLabel (Fin m × Bool) (Fin g) n

/-- The checker sees a single power event at each designated unary vertex, and
a Boolean check at every other vertex. The site and the supplying wire are
the actual incidences of the shared Boolean verifier network. -/
noncomputable def initialLeaf : (queryLayout d trees).network.Tables (Leaf (Param m g n) Gadget) :=
  fun v a x => if hw : ∃ j : WeightSites m g r d,
        BooleanLayout.weightSite (verifier d trees) weightedPin j = v then
    let j := hw.choose
    let edge := BooleanLayout.weightEdge (verifier d trees) weightedPin j
    have atSite : (queryLayout d trees).network.dst edge = v :=
      (BooleanLayout.weightEdge_dst ..).trans hw.choose_spec
    .power j.1 j.2.val (a ⟨edge, Or.inr atSite⟩ 0)
  else
    .check (decide ((queryLayout d trees).tables
      (BooleanLayout.factor (verifier d trees) unaryWeight) v a x = 1))

/-- At a weight site, the supplied bit selects its parameter and its exponent.
There is no scalar-gadget event in this original, uncompressed batch. -/
theorem initialLeaf_at_weight (j : WeightSites m g r d) (a x) :
    initialLeaf (Gadget := Gadget) d trees
      (BooleanLayout.weightSite (verifier d trees) weightedPin j) a x =
    .power j.1 j.2.val (a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0) := by
  have hw : ∃ t : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin t =
      BooleanLayout.weightSite (verifier d trees) weightedPin j := ⟨j,rfl⟩
  have hj : hw.choose = j := (BooleanLayout.weightSite (verifier d trees) weightedPin).injective hw.choose_spec
  simp only [initialLeaf, dite_eq_left hw, hj]
  congr 1
  apply congrArg (fun e => a e 0)
  exact Subtype.ext (congrArg (BooleanLayout.weightEdge (verifier d trees) weightedPin) hj)

/-- The initial table of multiplicative counter entries. -/
noncomputable def initialTags : (queryLayout d trees).network.Tables (Diagonal.CellEntries.Entry (Param m g n) Gadget) :=
  fun v a x => (initialLeaf d trees v a x).entry

/-- Each tagged local entry interprets as the corresponding integral polynomial
table entry, specialized to any coefficient ring. This also holds at failed checks. -/
theorem interpret_initialTags (val : Gadget → E) (v : (queryLayout d trees).Site) (a x) :
    interpret val (initialTags d trees v a x) =
      map (Int.castRingHom E) ((queryLayout d trees).tables
        (BooleanLayout.factor (verifier d trees) unaryWeight) v a x) := by
  by_cases hw : ∃ j : WeightSites m g r d, BooleanLayout.weightSite (verifier d trees) weightedPin j = v
  · obtain ⟨j,rfl⟩ := hw
    rw [initialTags, initialLeaf_at_weight, Leaf.entry, interpret_unary, BooleanLayout.weight_table]
    cases a ⟨BooleanLayout.weightEdge (verifier d trees) weightedPin j,
      Or.inr (BooleanLayout.weightEdge_dst ..)⟩ 0 <;> simp [unaryWeight]
  · have hbool := BooleanLayout.other_tables_zero_one (verifier d trees) weightedPin
      unaryWeight v (fun j he => hw ⟨j,he.symm⟩) a x
    rcases hbool with h | h <;> simp [initialTags, initialLeaf, hw, h, Leaf.entry]

/-- Interpretation commutes with the whole physical contraction. Every passing
internal assignment contributes its original integral monomial after scalar extension. -/
theorem initialTags_contraction (val : Gadget → E) (x : Fin r → Fin m → Bool) :
    (queryLayout d trees).network.value (fun v a p => interpret val (initialTags d trees v a p))
      (fun ij _ => x ij.1 ij.2) =
    map (Int.castRingHom E) ((queryLayout d trees).network.value
      ((queryLayout d trees).tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2)) := by
  simp_rw [interpret_initialTags]
  exact Crossing.Network.value_mapTables _ _ _ _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochFramedSegments

/-!
# Framed segments and factor-permuting motions

Each oriented product segment is represented by one actual determinant-one
frame and one scalar speed per factor. A single factor permutation followed
by componentwise Möbius motions transforms both ends by acting on these
frames. The transformed geodesic uses exactly the physical angles of the
frame mixing argument and the permuted speeds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Cover.Frame UpperHalfPlane

variable {I : Type*} [Fintype I]

/-- Product segment formed by moving the reference horizontal geodesic
with an actual spin frame in each factor. -/
noncomputable def framePoint (speed : I → ℝ) (f : I → SL) (t : ℝ) : HyperbolicHost I :=
  WithLp.toLp 2 fun i => f i • tangentLine 1 (t * speed i)

/-- The physical tangent coordinate of a framed product segment, including speeds. -/
noncomputable def frameVelocity (speed : I → ℝ) (f : I → SL) : PiLp 2 fun _ : I => ℂ :=
  WithLp.toLp 2 fun i => speed i • (((spinCoordinate (f i) : Circle) : ℂ)^2)

omit [Fintype I] in
/-- Actual frame action on the reference geodesic agrees with the full
geodesic in the squared-angle chart used to choose the bins. -/
theorem framePoint_chart (speed : I → ℝ) (hs : ∀ i, 0 ≤ speed i) (f : I → SL) (t : ℝ) :
    framePoint speed f t = shiftTo (WithLp.toLp 2 fun i => f i • UpperHalfPlane.I)
      (productLine (frameVelocity speed f) t) := by
  ext1 i
  let u : ℂ := ((spinCoordinate (f i) : Circle) : ℂ)^2
  have hu : ‖u‖ = 1 := by simp [u, norm_pow]
  change f i • tangentLine 1 (t * speed i) = shiftFactor _
    (tangentLine (unitDirection (speed i • u)) (t * ‖speed i • u‖))
  rw [factor_speed _ hu (hs i), frame_smul_tangentLine, mul_one]

/-- The chosen spin frame of a specified center and tangent direction. Its square
recovers the physical angle, including the fixed angle used at zero speed. -/
noncomputable def frameOfTangent (c : UpperHalfPlane) (v : ℂ) : SL :=
  c.toSL2R * spin ((circle_square_surjective
    (⟨unitDirection v, mem_sphere_zero_iff_norm.mpr (unitDirection_norm v)⟩ : Circle)).choose)

omit [Fintype I] in
/-- The chosen frame follows exactly the geodesic specified by the product tangent,
with the norm of each component as its speed. -/
theorem framePoint_ofTangent (c : HyperbolicHost I) (v : PiLp 2 (fun _ : I => ℂ)) (t : ℝ) :
    framePoint (fun i => ‖v i‖) (fun i => frameOfTangent (c i) (v i)) t = shiftTo c (productLine v t) := by
  ext1 i
  let w : Circle := ⟨unitDirection (v i),mem_sphere_zero_iff_norm.mpr (unitDirection_norm _)⟩
  let root := (circle_square_surjective w).choose
  have hroot : root^2 = w := (circle_square_surjective w).choose_spec
  change ((c i).toSL2R * spin root) • tangentLine 1 (t*‖v i‖) =
    shiftFactor _ (tangentLine (unitDirection (v i)) (t*‖v i‖))
  rw [mul_smul,spin_tangentLine,section_smul_eq_shiftFactor,mul_one,← Circle.coe_pow,hroot]

/-- There is one tuple of frames and nonnegative component speeds for both
oppositely oriented endpoints of any nonzero-length product segment. -/
theorem exists_framed_segment (a b : HyperbolicHost I) (hab : a ≠ b) :
    ∃ (speed : I → ℝ) (f : I → SL), (∀ i, 0 ≤ speed i) ∧ (∑ i, (speed i)^2) = 1 ∧
      framePoint speed f (-(dist a b / 2)) = a ∧ framePoint speed f (dist a b / 2) = b := by
  obtain ⟨c,v,hv,ha,hb⟩ := exists_product_midpoint_line a b hab
  let f (i : I) := frameOfTangent (c i) (v i)
  let speed (i : I) := ‖v i‖
  have line (t : ℝ) : framePoint speed f t = shiftTo c (productLine v t) := framePoint_ofTangent c v t
  refine ⟨speed,f,fun i => norm_nonneg _,?_,(line _).trans ha,(line _).trans hb⟩
  rw [show (∑ i, (speed i)^2) = ‖v‖^2 from (PiLp.norm_sq_eq_of_L2 _ v).symm, hv,one_pow]

omit [Fintype I] in
/-- A factor permutation and independent frame motions act on both ends of
a whole network using the same choices, with exactly the permuted speeds. -/
theorem motion_framePoint (e : Equiv.Perm I) (g : I → SL) (speed : I → ℝ)
    (f : I → SL) (t : ℝ) :
    (WithLp.toLp 2 fun i => g i • framePoint speed f t (e i) : HyperbolicHost I) =
      framePoint (speed ∘ e) (fun i => g i * f (e i)) t := by
  ext1 i
  exact (mul_smul _ _ _).symm

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPackMotionMean

/-!
# The finite-motion law on the actual charged cables

The bin mean used to choose whole-pack motions equals the weighted sum of the
marginal laws of the original charged cables. Uncharged cables stay in the
network and contribute zero to all bin counts. A single motion acts on every
cable of a given pack; the identity uses linearity of the finite sums.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PackMotions

open Crossing Epoch SeedIntervals Packing
open scoped BigOperators Classical

variable {D copies : ℕ} {P : Type} {bits : P → ℕ} {K : Type*}
variable (input : Fin copies → Pack D P bits K) {A M : Type} [Fintype M]
variable (charged : ∀ i, (input i).layout.Edge → Bool)
variable (movedBin : ∀ i, M → (input i).layout.Edge → Option A)
variable (prob : Fin copies → M → ℝ)

/-- Charged input cables, tagged by the pack which moves them together. -/
abbrev Active := Σ i : Fin copies, {e : (input i).layout.Edge // charged i e = true}

/-- An active cable's actual bit width divided by the number of packs. -/
noncomputable def normalizedWidth (w : Active input charged) : ℝ :=
  ((input w.1).layout.width w.2.val : ℝ) / copies

/-- Marginal probability of one actual moved cable arriving in an address. -/
noncomputable def finiteWireLaw (w : Active input charged) (a : A) : ℝ :=
  ∑ m, if movedBin w.1 m w.2.val = some a then prob w.1 m else 0

private theorem sum_active {E R : Type*} [Fintype E] [AddCommMonoid R] (tag : E → Bool) (f : E → R)
    (hf : ∀ e, tag e ≠ true → f e = 0) :
    (∑ e, f e) = ∑ e : {e : E // tag e = true}, f e.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (p := fun e => tag e = true) f]
  have h : (∑ e : {e : E // ¬ tag e = true}, f e.val) = 0 :=
    Finset.sum_eq_zero fun e _ => hf e.val e.property
  rw [h, add_zero]

private theorem wire_mean (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (i : Fin copies) (a : A) :
    motionMean prob (fun l m b => (count (input l).layout (movedBin l m) b : ℝ)) i a =
      ∑ e : {e : (input i).layout.Edge // charged i e = true},
        ((input i).layout.width e.val : ℝ) * finiteWireLaw input charged movedBin prob ⟨i,e⟩ a := by
  unfold motionMean
  simp only [count_eq_sum, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  let f := fun e : (input i).layout.Edge => ∑ m, prob i m *
    (if movedBin i m e = some a then ((input i).layout.width e : ℝ) else 0)
  change ∑ e, f e = _
  rw [sum_active (charged i) f]
  · apply Finset.sum_congr rfl
    intro e _
    change (∑ m, prob i m * (if movedBin i m e.val = some a then _ else 0)) = _
    rw [finiteWireLaw, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro m _
    by_cases he : movedBin i m e.val = some a <;> simp [he, mul_comm]
  · intro e h
    apply Finset.sum_eq_zero
    intro m _
    have hn : movedBin i m e ≠ some a := by
      intro hsome
      apply h
      rw [← hmask i m e, hsome]
      rfl
    simp [hn]

/-- The actual mean of moved sorted bin populations is the sum of the normalized single-wire laws. -/
theorem binMean_eq_binCounts (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e) :
    binMean input movedBin prob =
      binCounts (normalizedWidth input charged) (finiteWireLaw input charged movedBin prob) := by
  funext a
  rw [binMean, Finset.sum_div, binCounts, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  rw [wire_mean input charged movedBin prob hmask, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  unfold normalizedWidth
  ring

/-- If a marginal probability is nonzero, at least one motion actually put that cable in the bin. -/
theorem finiteWireLaw_support (w : Active input charged) (a : A)
    (hw : finiteWireLaw input charged movedBin prob w a ≠ 0) :
    ∃ m, movedBin w.1 m w.2.val = some a := by
  by_contra! h
  apply hw
  simp [finiteWireLaw, h]

/-- The true marginal wire laws are probabilities when each active wire is assigned to a bin. -/
theorem finiteWireLaw_sum [Fintype A] (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hp : ∀ i, ∑ m, prob i m = 1) (w : Active input charged) :
    ∑ a, finiteWireLaw input charged movedBin prob w a = 1 := by
  unfold finiteWireLaw
  rw [Finset.sum_comm, ← hp w.1]
  apply Finset.sum_congr rfl
  intro m _
  have hm : (movedBin w.1 m w.2.val).isSome = true := (hmask _ _ _).trans w.2.property
  cases h : movedBin w.1 m w.2.val with
  | none => simp [h] at hm
  | some b => simp

variable {Q : Type*} [PseudoMetricSpace Q]
variable (place : ∀ i, M → (input i).layout.Site → Q)

omit [Fintype M] in
/-- Normalized charged length of the actual moved union is the sum over the original tagged
cables of their normalized widths times their motion-invariant lengths. -/
theorem normalized_joint_length (ω : Fin copies → M) (wireLength : Active input charged → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w) :
    chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies =
      ∑ w : Active input charged, normalizedWidth input charged w * wireLength w := by
  rw [joint_length input movedBin, Finset.sum_div, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  unfold chargedLength
  simp_rw [hmask]
  let f := fun e : (input i).layout.Edge => if charged i e then
    ((input i).layout.width e : ℝ) * dist (place i (ω i) ((input i).layout.src e))
      (place i (ω i) ((input i).layout.dst e)) else 0
  change (∑ e, f e) / copies = _
  rw [sum_active (charged i) f (fun e h => by simp [f,h]), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  simp only [f, e.property, ite_true]
  rw [hmove ⟨i,e⟩ (ω i)]
  unfold normalizedWidth
  ring

/-- The first half-mean inequality of (6.3) for the actual input union, proved from the finite
law's single-wire variation estimates and the ideal wire laws' symmetry and length support. -/
theorem half_binMean [NeZero D] [Fintype A] (ω : Fin copies → M) (perm : Fin D → Equiv.Perm A)
    (length : A → ℝ) (wireLength : Active input charged → ℝ) (ideal : Active input charged → A → ℝ)
    (hmask : ∀ i m e, (movedBin i m e).isSome = charged i e)
    (hmove : ∀ (w : Active input charged) m, dist (place w.1 m ((input w.1).layout.src w.2.val))
      (place w.1 m ((input w.1).layout.dst w.2.val)) = wireLength w)
    (hwire : ∀ w, 0 ≤ wireLength w) (hbin : ∀ a, 0 ≤ length a)
    (hlen : ∀ j a, length (perm j a) = length a)
    (htag : ∀ (w : Active input charged) m a, movedBin w.1 m w.2.val = some a → length a = wireLength w)
    (hprob : ∀ w, ∑ a, ideal w a = 1)
    (hsupp : ∀ w a, ideal w a ≠ 0 → length a = wireLength w)
    (hinv : ∀ w j a, ideal w (perm j a) = ideal w a)
    (hclose : ∀ w, ∑ a, |finiteWireLaw input charged movedBin prob w a - ideal w a| ≤ 1 / (2 * D)) :
    (chargedLength (parallelPacks input).layout (fun v => place v.1 (ω v.1) v.2)
        (fun c => (jointBin input movedBin ω c).isSome) / copies) / 2 ≤
      matchedLength perm length (binMean input movedBin prob) := by
  rw [normalized_joint_length input charged movedBin place ω wireLength hmask hmove,
    binMean_eq_binCounts input charged movedBin prob hmask]
  apply half_mean_length_of_wire_mixing perm (normalizedWidth input charged) wireLength length
    (finiteWireLaw input charged movedBin prob) ideal (fun w => by unfold normalizedWidth; positivity)
    hwire hbin hlen hprob _ hsupp hinv
  · simpa only [Fintype.card_fin] using hclose
  · intro w a h
    obtain ⟨m,hm⟩ := finiteWireLaw_support input charged movedBin prob w a h
    exact htag w m a hm

end Shortening.PackMotions

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochRecordCap

/-!
# Uniform local size of a physical combining step

Each donor bin is counted at most once. In expanded mode its entire width
can be paid by the cable-end data of a bounded neighborhood. Public mode
pays once per nearby seed, even if no blocks were matched at that seed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.CombiningStep

open Crossing Epoch SeedIntervals Finset
open scoped Classical

variable {D m : ℕ} [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ}
variable {K : Type*} [Field K] {A : Type} [Fintype A]
variable (p : Pack D P bits K) (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)

omit [Field K] [Fintype A] in
/-- Expanded costs of all matched blocks at the nearby seeds are paid by old
source-end records in the input neighborhood. -/
theorem nearby_blocks_le (hm : 0 < m) (prior payload : p.layout.Site → ℕ)
    (near : Finset A) (region : p.layout.Site → Prop)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → region (p.layout.src c)) :
    ∑ a ∈ near, blocks p.layout bin perm m a ≤ localRecords p.layout true prior payload region := by
  classical
  have hp (c : p.layout.Edge) : (∑ a ∈ near, if bin c = some (perm 0 a) then p.layout.width c else 0) ≤
      if region (p.layout.src c) then recordCost true (p.layout.width c) else 0 := by
    by_cases ex : ∃ a ∈ near, bin c = some (perm 0 a)
    · obtain ⟨a,ha,hc⟩ := ex
      have eq (b : A) : (bin c = some (perm 0 b)) ↔ b = a := by rw [hc]; simp [eq_comm]
      simp [eq,ha,hdonor c a ha hc,recordCost]
    · have hn (a) (ha : a ∈ near) : bin c ≠ some (perm 0 a) := fun he => ex ⟨a,ha,he⟩
      rw [sum_eq_zero (fun a ha => ite_eq_right (hn a ha))]; exact Nat.zero_le _
  have hsum : (∑ a ∈ near, count p.layout bin (perm 0 a)) ≤
      testedWidth (fun c => recordCost true (p.layout.width c)) (fun c => region (p.layout.src c)) := by
    simp_rw [count_eq_sum]
    rw [sum_comm]
    exact sum_le_sum fun c _ => hp c
  have h := (sum_le_sum (s := near) (fun a _ => blocks_le_donor p bin perm hm a)).trans hsum
  unfold localRecords
  omega

set_option maxHeartbeats 1000000 in
/-- Per-tile descriptor or expanded cost of the actual sorted, matched and sewn
pack. Both neighborhood cardinalities are independent of the old tile load,
histogram, and quotient depth. -/
theorem physical_records_le {T : Type*} (e : PaidIdentity K D m) (hm : 0 < m)
    (positive : p.layout.Edge → Bool) (q : Counts e p bin perm)
    (expanded : Bool) (prior payload : p.layout.Site → ℕ) (tile : p.layout.Site → T)
    (tiles : Finset T) (near : Finset A) (post : (physical p bin perm e positive q).Site → Prop)
    (M U V : ℕ) (hcap : ∀ o, localRecords p.layout expanded prior payload (fun v => tile v = o) ≤ M)
    (hu : tiles.card ≤ U) (hv : near.card ≤ V)
    (hold : ∀ v, post (.inl v) → tile v ∈ tiles)
    (hhook : ∀ k, post (.inr (((partition p.layout bin perm m).parallel
      (seedNetwork e _ (p := pieces (m := m) p bin perm) _ (bundle p.layout bin perm m positive) q)).attach k)) →
      tile (oldHookSite (layout p.layout bin perm m) _ k) ∈ tiles)
    (hnew : ∀ a v, post (.inr ⟨a,v⟩) → a ∈ near)
    (hdonor : ∀ c a, a ∈ near → bin c = some (perm 0 a) → tile (p.layout.src c) ∈ tiles) :
    let t := partition p.layout bin perm m
    let b := bundle p.layout bin perm m positive
    let j := blocks p.layout bin perm m
    1 + localRecords (physical p bin perm e positive q) expanded
      (sewnPrior e j (p := pieces (m := m) p bin perm) t b q prior) (sewnPayload e j (p := pieces (m := m) p bin perm) t b q payload) post ≤
      (1 + (3 * Fintype.card (Band D) + profilePayloadBound e) * U +
        V * profileDescriptorBound e) * (1 + M) := by
  classical
  let t := partition p.layout bin perm m
  let b := bundle p.layout bin perm m positive
  let j := blocks p.layout bin perm m
  let region (v : p.layout.Site) := tile v ∈ tiles
  let C := Fintype.card (Band D)
  have hreg : localRecords p.layout expanded prior payload region ≤ U * M := by
    rw [localRecords_near]
    exact (sum_le_sum (s := tiles) (fun o _ => hcap o)).trans (by simpa using Nat.mul_le_mul_right M hu)
  have hband := (bands_localRecords p.layout (label p.layout bin perm m) expanded prior payload region).trans
    (Nat.mul_le_mul_left C hreg)
  have hfixed : (∑ _a ∈ near, profileDescriptorBound e) ≤ V * profileDescriptorBound e := by
    simpa using Nat.mul_le_mul_right (profileDescriptorBound e) hv
  have huse : (∑ a ∈ near, if expanded then profilePayloadBound e * j a else 0) ≤
      profilePayloadBound e * (U * M) := by
    cases expanded with
    | false => simp
    | true =>
      have h := (nearby_blocks_le p bin perm hm prior payload near region hdonor).trans hreg
      simpa only [ite_true, ← mul_sum] using Nat.mul_le_mul_left (profilePayloadBound e) h
  have hs := sewnProfile_records_le e j (p := pieces (m := m) p bin perm) t b q expanded prior payload
    region near post hold hhook hnew
  rw [sum_add_distrib] at hs
  change localRecords (pieces (m := m) p bin perm).layout expanded prior payload region ≤ C * (U*M) at hband
  change 1 + localRecords (physical p bin perm e positive q) expanded _ _ post ≤
    (1 + (3*C + profilePayloadBound e)*U + V * profileDescriptorBound e)*(1+M)
  linarith only [hs,hband,hfixed,huse,Nat.zero_le M,Nat.zero_le ((3*C+profilePayloadBound e)*U),
    Nat.zero_le (V*profileDescriptorBound e*M)]

end Shortening.CombiningStep

end BorderVNP
end Computability
end OAI

end
