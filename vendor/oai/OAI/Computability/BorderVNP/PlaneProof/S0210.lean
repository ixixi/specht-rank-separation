module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0202
public import OAI.Computability.BorderVNP.PlaneProof.S0200
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0062
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0201

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowPrepare

/-! # Preparing an ordered pair for the native team traversal

The outer cursor already encodes both symbols in base `d`. Its linear index
also addresses the endpoint view emitted by the shared-row pass. The second
stream starts after the selector prefix in a strict row. A diagonal row has
an empty prefix and starts both cursors at the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowPrepare

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Public frame and secondary declaration fields needed by the team traversal. -/
structure Layout where
  /-- Base address of the public team frame. -/
  frame : ℕ
  /-- Base address of the declaration header, from frame field 63. -/
  header : ℕ
  /-- Alphabet size used to encode ordered symbol pairs. -/
  d : ℕ
  /-- Chosen coordinate of the cube. -/
  axis : ℕ
  /-- Number of selector bits preceding the crossing bits of a strict row. -/
  selectors : ℕ
  /-- Base address of the group-to-team owner table. -/
  ownerBase : ℕ
  /-- Base address of the ordered endpoint views. -/
  viewBase : ℕ
  /-- Spacing in words between consecutive endpoint views. -/
  stride : ℕ
  /-- Identifier of the team executing this traversal. -/
  teamID : ℕ

/-- The endpoint-view layout of the actual shared-row pass, for a given physical team. -/
def Layout.ofShared (l : SharedRows.Layout) (team : ℕ) : Layout :=
  ⟨l.frame,l.header,l.groups,l.axis,l.selectors,l.owners,l.banks,l.stride,team⟩

/-- The view addressed by a linear outer-loop cursor. -/
def Layout.view (l : Layout) (q : ℕ) := l.viewBase + l.stride*q

/-- The start of the crossing suffix, allowing the empty diagonal prefix. -/
def Layout.crossing (l : Layout) (q : ℕ) :=
  l.view q + if q/l.d = q%l.d then 0 else l.selectors

/-- The linear cursor addresses the same ordered buffer as the emitted descriptor. -/
theorem Layout.ofShared_view (l : SharedRows.Layout) (team q : ℕ) :
    (ofShared l team).view q = l.view (q/l.groups) (q%l.groups) := by
  simp [ofShared,view,SharedRows.Layout.view,Nat.div_add_mod']

/-- Actual memory values in the public and secondary frames. -/
structure Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop where
  team : m (l.frame+0) = l.teamID
  symbols : m (l.frame+59) = l.d
  declaration : m (l.frame+63) = l.header
  owners : m (l.frame+77) = l.ownerBase
  views : m (l.frame+85) = l.viewBase
  spacing : m (l.frame+86) = l.stride
  axis : m (l.header+5) = l.axis
  selectors : m (l.header+6) = l.selectors

/-- Recover the row-prepare frame from the descriptor frame and the public team word. -/
theorem Layout.Fields.ofShared {l : SharedRows.Layout} {team : ℕ} {m : ℕ → ℕ}
    (h : l.Fields m) (ht : m l.frame = team) : (Layout.ofShared l team).Fields m :=
  ⟨ht,h.shape.1,h.declaration,h.owners,h.views.1,h.views.2,h.header.2.1,h.header.2.2⟩

/-- Word bounds for the linear cursor, owner lookup, and the two stream cursors. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  frameFit : l.frame+86 < 2^w
  headerFit : l.header+6 < 2^w
  square : l.d*l.d < 2^w
  owners : l.ownerBase+l.d ≤ 2^w
  endFit : ∀ q < l.d*l.d, l.crossing q < 2^w

/-- The public descriptor allocation supplies the frame, owner, and square bounds.
The suffix cursor itself has to be representable as a word. -/
theorem Layout.Fits.ofShared {l : SharedRows.Layout} {w team : ℕ} {m : ℕ → ℕ}
    (h : l.Fits w m) (hend : ∀ q < l.groups*l.groups,
      (Layout.ofShared l team).crossing q < 2^w) : (Layout.ofShared l team).Fits w :=
  ⟨h.headers.1,h.headers.2,by simpa only [Layout.ofShared,pow_two] using h.square,h.ownersFit,hend⟩

/-- The descriptor allocation suffices even if the end of the bank is exactly
the word modulus. A strict row occurs before the last ordered pair, whose two
symbols coincide. For a zero stride the actual frame word represents the base. -/
theorem Layout.Fits.ofSharedFrame {l : SharedRows.Layout} {team w : ℕ} (m : Memory w)
    (h : l.Fits w (readings m)) (fields : l.Fields (readings m)) :
    (Layout.ofShared l team).Fits w := by
  apply Layout.Fits.ofShared h
  intro q hq
  have positive : 0 < l.groups := by
    by_contra! he
    rw [Nat.eq_zero_of_le_zero he] at hq
    simp at hq
  have a : q/l.groups < l.groups := (Nat.div_lt_iff_lt_mul positive).2 hq
  have b : q%l.groups < l.groups := Nat.mod_lt _ positive
  have bounds := h.viewsFit
  rw [pow_two] at bounds
  have baseFit : l.banks < 2^w := fields.views.1 ▸ (m (l.frame+85)).isLt
  change l.banks+l.stride*q+(if q/l.groups = q%l.groups then 0 else l.selectors) < 2^w
  by_cases eqn : q/l.groups = q%l.groups
  · simp only [eqn,ite_true,Nat.add_zero]
    by_cases zero : l.stride = 0
    · simpa [zero] using baseFit
    · exact (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hq (Nat.pos_of_ne_zero zero)) _).trans_le bounds
  · simp only [eqn,ite_false]
    have recode : q/l.groups*l.groups+q%l.groups = q := Nat.div_add_mod' q l.groups
    have spare : q+1 < l.groups*l.groups ∧ l.selectors ≤ l.stride := by
      rcases lt_or_gt_of_ne eqn with lt | gt
      · have below : q/l.groups+2 ≤ l.groups := by omega
        have pm := Nat.mul_le_mul_right l.groups below
        rw [Nat.add_mul,two_mul] at pm
        have width := h.widthFit _ b _ lt
        omega
      · have pm := Nat.mul_le_mul_right l.groups a
        change (q/l.groups+1)*l.groups ≤ l.groups*l.groups at pm
        rw [Nat.succ_mul] at pm
        have width := h.widthFit _ a _ gt
        omega
    by_cases zero : l.stride = 0
    · have noPrefix : l.selectors = 0 := by omega
      simpa [zero,noPrefix] using baseFit
    · have room := Nat.mul_lt_mul_of_pos_left spare.1 (Nat.pos_of_ne_zero zero)
      rw [Nat.mul_succ] at room
      omega

/-- Start the outer loop at zero and read the alphabet size before forming its square. -/
def setup : Code := .block [.constant 22 0, readFrame 23 62 63 59, .binary .mul 23 23 23]

private def loadFields : Code := .block [
  .constant 0 0,.constant 1 1,readFrame 47 62 63 0,readFrame 10 62 63 59,
  readFrame 27 62 63 63,readFrame 50 62 63 77,readFrame 31 62 63 85,readFrame 32 62 63 86,
  SharedRows.indirect 4 5,SharedRows.indirect 34 6]

private def decode : Code := .block [
  .binary .div 48 22 10,.binary .mod 49 22 10,.copy 3 48,.binary .add 46 50 48,.load 46 46,
  .binary .mul 36 32 22,.binary .add 36 31 36]

private def orderAndShift : Code := .block [
  .ifLt 48 49 (.block [.copy 14 48,.copy 15 49]) (.block [.copy 14 49,.copy 15 48]),
  .ifEq 48 49 (.copy 37 36) (.binary .add 37 36 34)]

/-- Load public fields, decode the owned endpoint first, and open its two streams. -/
def prepare : Code := .seq loadFields (.seq decode orderAndShift)

/-- Setup preserves the vertex table cursor. -/
theorem setup_keeps : setup.keeps 7 = true := by decide

/-- Preparing any ordered pair preserves the vertex table cursor. -/
theorem prepare_keeps : prepare.keeps 7 = true := by decide

/-- Complete register image needed to dispatch and process this ordered pair. -/
structure ReadyRow (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  localGroup : z.reg 3 = q/l.d
  axis : z.reg 4 = l.axis
  smaller : z.reg 14 = min (q/l.d) (q%l.d)
  larger : z.reg 15 = max (q/l.d) (q%l.d)
  selectorCursor : z.reg 36 = l.view q
  crossingCursor : z.reg 37 = l.crossing q
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  team : z.reg 47 = l.teamID
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Loaded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  axis : z.reg 4 = l.axis
  symbols : z.reg 10 = l.d
  views : z.reg 31 = l.viewBase
  stride : z.reg 32 = l.stride
  selectors : z.reg 34 = l.selectors
  team : z.reg 47 = l.teamID
  owners : z.reg 50 = l.ownerBase
  cursor : z.reg 22 = q
  bound : z.reg 23 = l.d*l.d
  mem : z.mem = m

private structure Decoded (l : Layout) (m : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop
    extends Loaded l m q z where
  localGroup : z.reg 3 = q/l.d
  left : z.reg 48 = q/l.d
  right : z.reg 49 = q%l.d
  owner : z.reg 46 = m (l.ownerBase+q/l.d)
  selectorCursor : z.reg 36 = l.view q

private theorem frame_safe {l : Layout} {w : ℕ} {pub : Arg → Word w} (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 86) :
    (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
  readFrame_fixedSafe d f _ _ _ (by rw [hf]; have := fit.frameFit; omega)

/-- The square loop bound is calculated from the public alphabet field. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots
      (fun z => z.reg 22 = 0 ∧ z.reg 23 = l.d*l.d ∧ z.mem = readings m) := by
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,hf,h.symbols]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,addressOpFits,NatState.ofWords,hf,h.symbols,
      frame_safe fit hf _ _ _ (by decide : (59 : Word 8).val ≤ 86), fit.square]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (SharedRows.indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

private theorem indirect_safe {l : Layout} {w : ℕ} (fit : l.Fits w) (dst : Reg) (f : Word 8)
    (p : Arg → ℕ) (z : NatState) (h : f.val ≤ 6) (hz : z.reg 27 = l.header) :
    (SharedRows.indirect dst f).fixedSafe w p z := by
  have room := fit.headerFit
  simp (config := {decide := true}) [SharedRows.indirect,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hz]
  omega

set_option maxHeartbeats 1600000 in
private theorem run_load {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m))
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros loadFields s m loadFields.slots (Loaded l (readings m) q) := by
  have ht : readings m l.frame = l.teamID := h.team
  have fs := frame_safe fit hf
  have is5 := fun z => indirect_safe fit 4 5 (readings pub) z (by decide)
  have is6 := fun z => indirect_safe fit 34 6 (readings pub) z (by decide)
  apply (loadFields.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [loadFields,Code.block,Code.fixedEval,readFrame_fixedEval,
        indirect_eval,Code.evalNat,NatState.ofWords,hf,ht,h.symbols,h.declaration,h.owners,h.views,
        h.spacing,h.axis,h.selectors,cur,bound]
  · simp (config := {decide := true}) [loadFields,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,readFrame_fixedEval,indirect_eval,NatState.ofWords,hf,h.declaration,
      fs _ _ _ (by decide : (0 : Word 8).val ≤ 86),fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),is5,is6]
    have := fit.frameFit
    by_contra he
    subst w
    simp at this

private theorem run_decode {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Loaded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros decode s m decode.slots (Decoded l m₀ q) := by
  have hd : 0 < l.d := by
    by_contra! hzero
    rw [Nat.eq_zero_of_le_zero hzero] at hq
    simp at hq
  have small : q/l.d < l.d := (Nat.div_lt_iff_lt_mul hd).2 hq
  have ha : l.ownerBase+q/l.d < 2^w := (Nat.add_lt_add_left small _).trans_le fit.owners
  have hb : l.view q < 2^w := (Nat.le_add_right ..).trans_lt (fit.endFit q hq)
  have hc : l.stride*q < 2^w := (Nat.le_add_left ..).trans_lt hb
  change l.viewBase + l.stride*q < 2^w at hb
  let z := NatState.ofWords s m
  have safe : decode.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [decode,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,h.symbols,h.cursor,h.owners,
      h.stride,h.views,hd,ha,hb,hc,z]
  apply (decode.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  constructor
  · constructor <;> simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
      h.zero,h.one,h.axis,h.symbols,h.views,h.stride,h.selectors,h.team,h.owners,h.cursor,h.bound,h.mem]
  all_goals simp (config := {decide := true}) [decode,Code.block,Code.fixedEval,Code.evalNat,
    addressOp,Layout.view,h.symbols,h.cursor,h.stride,h.views,h.owners,h.mem]

private theorem run_order {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w) (hq : q < l.d*l.d)
    (m₀ : ℕ → ℕ) (h : Decoded l m₀ q (.ofWords s m)) :
    BoundedRun pub macros orderAndShift s m orderAndShift.slots (ReadyRow l m₀ q) := by
  have endFit := fit.endFit q hq
  change l.view q + (if q/l.d = q%l.d then 0 else l.selectors) < 2^w at endFit
  by_cases hs : q/l.d < q%l.d <;> by_cases he : q/l.d = q%l.d
  all_goals
    have safe : orderAndShift.fixedSafe w (readings pub) (.ofWords s m) := by
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.safeReadOnly,Code.evalNat,addressOpFits,h.left,h.right,h.selectorCursor,h.selectors,hs,he] at endFit ⊢
      all_goals assumption
    apply (orderAndShift.runFixed pub macros s m safe).mono le_rfl
    rintro _ rfl
    constructor <;>
      simp (config := {decide := true}) [orderAndShift,Code.block,Code.fixedEval,Code.evalNat,addressOp,
        Layout.crossing,h.left,h.right,h.zero,h.one,h.localGroup,h.axis,h.selectorCursor,h.selectors,
        h.owner,h.team,h.cursor,h.bound,h.mem,hs,he,min_def,max_def] <;> omega

/-- The fixed native prepare program computes the ordered role, owner,
canonical row and both stream cursors from this physical frame. -/
theorem run_prepare {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (q : ℕ) (fit : l.Fits w)
    (hf : readings pub 0 = l.frame) (h : l.Fields (readings m)) (hq : q < l.d*l.d)
    (cur : readings s 22 = q) (bound : readings s 23 = l.d*l.d) :
    BoundedRun pub macros prepare s m prepare.slots (ReadyRow l (readings m) q) :=
  (run_load pub macros l s m q fit hf h cur bound).seq fun t mt hload =>
    (run_decode pub macros l t mt q fit hq (readings m) hload).seq fun u mu hdecode =>
      run_order pub macros l u mu q fit hq (readings m) hdecode

end Cube.TeamRowPrepare

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRegular

/-! # Replaying ordinary loop segments inside the trusted-clock processor

At the private loader boundary an ordinary segment stops. The next segment is
the separately installed, metered native call. All ordinary registers, record
ports and program counters retain their existing physical embeddings.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSite.Work
open RAMSerialization (WordRecord)
variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- Actual location of a local RAM work port, including the shared physical record buffer. -/
abbrev loopPort (q : TeamSite.Port r k ((m+1)*g)) : TeamClocked.Port (Layout.Port r k ((m+1)*g)) :=
  .user (Layout.site q)

theorem loopPort_injective : Function.Injective (loopPort (r:=r) (k:=k) (m:=m) (g:=g)) :=
  (fun _ _ h => Layout.site_injective (TeamClocked.Port.user.inj h))

/-- Genuine outer site label for a local RAM instruction. -/
abbrev loopLabel {P : TeamOpcode.Program p r k a} (last : Bool) (q : Loop.Label P Q (m+1) g) : Label P Q m g :=
  .site (.block (.loop last q))

/-- Elementary loop fragments are cut at entry to the separately metered macro. -/
noncomputable def regular (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    StackCode (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)
  | .privateCall _ _ _ (.load .start) => .halt false
  | q => Loop.code P (fun j => extend (lib j) (mark j)) q

variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)

private theorem regular_row (last : Bool) (q : Loop.Label P Q (m+1) g)
    (h : (regular P lib mark q).returns = false) :
    code P lib mark (loopLabel last q) = (regular P lib mark q).rename loopPort (loopLabel last) := by
  have away : ∀ sg j pc, q ≠ .privateCall sg j pc (.load .start) := by
    rintro sg j pc rfl
    contradiction
  rw [site_row P lib mark _ (fun _ _ _ _ eq => by
    cases eq
    exact away _ _ _ rfl)]
  have mount (op : StackOp (TeamSite.Port r k ((m+1)*g)) (Loop.Label P Q (m+1) g)) :
      (((op.rename Endpoint.Port.site (.loop last)).rename Processor.endpoint .block).rename
        TeamClocked.Port.user Label.site) = op.rename loopPort (loopLabel last) := by
    cases op <;> rfl
  cases q with
  | close sg live | reject => contradiction
  | privateCall sg j pc q =>
    cases q with
    | load t =>
      cases t <;> first | exact (away sg j pc rfl).elim | (simp only [Processor.code,Endpoint.code,regular]; exact mount _)
    | run _ | result _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _
  | _ => simp only [Processor.code,Endpoint.code,regular]; exact mount _

/-- An ordinary loop segment replays on the actual larger processor, preserving
all external ports, including the independent reusable timer. -/
theorem regular_lift (last : Bool) {t q bs q' rest out}
    (base : Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g))))
    (h : StackRuns (replay (regular P lib mark)) t (q,bs) (base ∘ loopPort) (q',rest) out) :
    StackRuns (replay (code P lib mark)) t (loopLabel last q,bs) base
      (loopLabel last q',rest) (installStacks loopPort base out) := by
  have x := TeamLink.replay_lift h (code P lib mark) loopPort loopPort_injective (loopLabel last) base
    (regular_row P lib mark last)
  rwa [installStacks_eq loopPort_injective base (base ∘ loopPort) (fun _ => rfl)] at x

/-- The guarded opcode fetch, charge, and transition to its callback are entirely
outside private invocation and consume no branch bits. -/
theorem regular_clock (sg : Option Bool) (pub : Fin k → Word w) (s : TeamOpcode.State w p r)
    (block left elapsed max : Word w) (safe : elapsed.val+left.val < 2^w)
    (base : Stacks (TeamSite.Port r k ((m+1)*g)))
    (hc : base ∘ TeamSite.Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (regular P lib mark)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks TeamSite.Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift TeamSite.Port.clock (fun _ _ h => TeamSite.Port.clock.inj h) (Loop.Label.clock sg) base
    (target := regular P lib mark) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ h => TeamSite.Port.clock.inj h) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- The shared timestamp clear runs after every admitted callback, including private zero. -/
theorem regular_reset (sg : Option Bool) (pc : Fin p) (s : Stacks (TeamSite.Port r k ((m+1)*g))) (bs : List Bool) :
    StackRuns (replay (regular P lib mark)) ((s (.clock .stamp)).length+1)
      (Loop.resume sg pc,bs) s (.clock sg (.enter pc),bs) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (regular P lib mark)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bs

/-- An ordinary adaptive read or write uses its actual old-word bits and emits the
canonical record pair while preserving the timer boundary. -/
theorem regular_memory (sg : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r)
    (old : Word w) (suffix : List Bool) {rs : List (WordRecord (w+1))}
    {s : Stacks (TeamSite.Port r k ((m+1)*g))} (h : Ready hw H rs s) (pub : Fin k → Word w)
    (state : TeamOpcode.State w p r) (meter : Fin 6 → Word w) (tick cap : Word w)
    (clock : s ∘ TeamSite.Port.clock = TeamLocalClock.banks pub state.logged meter cap (wordBits tick))
    (free : rs.length+2 ≤ 4*H) :
    ∃ t out, t ≤ 186*w+227 ∧ StackRuns (replay (regular P lib mark)) t
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (Loop.resume sg pc,suffix) out ∧ Ready hw H (rs ++ TeamMemoryCallback.pair op state.reg tick old) out ∧
      out ∘ TeamSite.Port.clock = TeamLocalClock.banks pub
        (TeamOpcode.State.logged ⟨pc,TeamMemoryCallback.registers op state.reg old⟩) meter cap (wordBits tick) := by
  have ready := h.memoryReady (pub := pub) (reg := state.reg) (tick := tick)
    (funext fun j => congrFun clock (.isa j)) (congrFun clock .stamp) (congrFun clock .copyScratch)
  obtain ⟨t,b,ht,run,out⟩ := TeamMemoryCallback.run op old suffix ready free
  let label := Loop.Label.memory (P := P) (Q := Q) (m := m+1) (g := g) sg pc op
  have path := TeamLink.replay_lift run (regular P lib mark) memory memory_injective label s (by
    intro j hj; cases j <;> first | rfl | simp [TeamMemoryCallback.code] at hj)
  have first : StackRuns (replay (regular P lib mark)) 1
      (.clock sg (.exit (.callback (memoryExit pc op))), (wordBits old).reverse ++ suffix) s
      (label (TeamMemoryCallback.entry op), (wordBits old).reverse ++ suffix) s := by
    cases op <;> exact .cons (.goto rfl) (.nil ..)
  have last : StackRuns (replay (regular P lib mark)) 1 (label .done,suffix) (withMemory s b)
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

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedNativeValue

/-! # Equality of the metered and original signed RAM values on every initialized header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Macro

open VPVNP BurstRAM TeamRAM TeamContraction
variable {w p r k a m g : ℕ} {Q Γ : Type}

/-- Substituting the trusted timed library in the actual ISA fetch preserves every
nonzero advance, including on old words guessed from a malformed interval. -/
theorem timedFetch_agreement (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ) (s : TeamOpcode.State w p r) :
    (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).NonzeroAgreement
      (P.fetch pub (TeamSiteEvents.macros lib (N+1)) s) := by
  rw [← TeamOpcode.prepare_action,← TeamOpcode.prepare_action]
  cases (TeamOpcode.prepare P pub s).1 with
  | native cb | sign b pc => exact ⟨Iff.rfl,rfl,fun _ _ _ _ _ => Iff.rfl⟩
  | call j addr len pc =>
    refine ⟨by simp [TeamOpcode.Exit.action],rfl,?_⟩
    intro bs vs next sign hn
    simp only [TeamOpcode.Exit.action,Instr.advance]
    split
    · simp only [Option.map_eq_some_iff,Prod.mk.injEq]
      constructor <;> rintro ⟨sg,hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mp hval,hnext,rfl⟩
      · exact ⟨sg,((lib j).timedEval_signed (mark j) (hmark j) N vs bs sg hn).mpr hval,hnext,rfl⟩
    · rfl

/-- For every common input, initial state and chronological resource cutoff, the actual
timed library has the original native value at the inclusive private deadline. -/
theorem nativeValue_timed (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (start : TeamOpcode.State w p r) (size : ℕ) (header : ℕ → Word w) (ticks burst clock : ℕ) :
    nativeValue ⟨P.fetch pub (fun j => (lib j).timedEval (mark j) N),start,size,header⟩ ticks burst clock =
      nativeValue ⟨P.fetch pub (TeamSiteEvents.macros lib (N+1)),start,size,header⟩ ticks burst clock := by
  apply nativeValue_congr_nonzero <;> try rfl
  exact timedFetch_agreement P pub lib mark hmark N

/-- Applied to the actual processor memory image, both sides use the same flattened
input rows and the same generated header, logical ticks, burst cap and private-choice bound. -/
theorem nativeValue_setup_timed {teams e : ℕ} (G : TeamSiteConsistency.Setup teams w p r k a e)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (mark : Fin a → Γ)
    (hmark : ∀ j, (lib j).alphabet.blank ≠ mark j) (N : ℕ)
    (hlib : G.lib = fun j => (lib j).timedEval (mark j) N) :
    nativeValue G.machine G.limit.val G.cap.val G.privateClock =
      nativeValue {G.machine with program := G.program.fetch G.pub (TeamSiteEvents.macros lib (N+1))}
        G.limit.val G.cap.val G.privateClock := by
  apply nativeValue_congr_nonzero <;> try rfl
  intro s
  change (G.program.fetch G.pub G.lib s).NonzeroAgreement _
  rw [hlib]
  exact timedFetch_agreement G.program G.pub lib mark hmark N s

end TeamSite.Macro

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowLabelPrefix

/-! # Memory below the public label and interval tables

The label chooser reads the sparse rows of the incoming frame. The interval
pass then uses the chosen labels and updates the two higher scratch arrays.
Their joint tick bound and untouched prefix apply without choosing a physical
enumeration of the sparse rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube VPVNP.BurstRAM

/-- Bounds on the input frame, compressed endpoints and allocated scratch for
the public label and directed-interval passes. -/
structure LabelPrefixFits (base w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- All sparse endpoint names lie in the public cell range. -/
  endpoints : LabelIndex.Endpoints (LabelIndex.layout base before) before
  /-- The chooser tables occupy their required disjoint spans. -/
  allocated : LabelIndex.Allocated (LabelIndex.layout base before)
  /-- There is at least one possible label. -/
  positive : 0 < (LabelIndex.layout base before).labels
  /-- Compressed cables are below the chooser's output. -/
  cables : let t := LabelIndex.layout base before
    t.cables+t.cableCount*3 ≤ before (base+48)
  /-- All frame fields read by either pass precede the chooser's output. -/
  frame : base+58 < before (base+48)
  /-- The output label vector precedes the chooser's incidence heads. -/
  heads : let t := LabelIndex.layout base before
    before (base+48)+t.cells ≤ t.heads
  /-- The last chooser subtotal fits shared memory. -/
  means : let t := LabelIndex.layout base before
    t.dataMean+t.labels ≤ 2^w
  /-- All chooser arithmetic on the incoming row widths fits a word. -/
  envelope : let t := LabelIndex.layout base before
    LabelIndex.wordEnvelope t.labels (LabelIndex.inputWidth t before) < 2^w
  /-- The directed width table is above the chooser's output. -/
  widths : before (base+48)+(LabelIndex.layout base before).cells ≤ before (base+57)
  /-- Every ordered-pair width precedes the cable prefix array. -/
  ordinals : before (base+57)+(LabelIndex.layout base before).labels^2 ≤ before (base+58)
  /-- Every cable prefix fits shared memory. -/
  space : before (base+58)+(LabelIndex.layout base before).cableCount ≤ 2^w

/-- Combined tick bound on the original sparse frame. -/
def labelPrefixCost (base : ℕ) (before : ℕ → ℕ) : ℕ :=
  let t := LabelIndex.layout base before
  LabelIndex.directoryTicks t (t.labels-1) before +
    (NativeIntervals.setup.slots + (4*t.labels^2+2) + (2+t.cableCount*(NativeIntervals.cableStep.slots+1)))

/-- Run both public passes on the incoming frame. Every memory word below the
actual label pointer has its original reading in the returned state. -/
theorem labelPrefix_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fit : LabelPrefixFits (pub 0).val w (readings m)) :
    BoundedRun pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) s m
      (labelPrefixCost (pub 0).val (readings m))
      (fun st => ∀ a < readings m ((pub 0).val+48), st.mem a = readings m a) := by
  let base := (pub 0).val
  let before := readings m
  let t := LabelIndex.layout base before
  let lab := before (base+48)
  let l := NativeIntervals.chooserLayout t base lab (before (base+57)) (before (base+58))
  have positive : 0 < t.labels := fit.positive
  have frame : base+58 < lab := fit.frame
  have heads : lab+t.cells ≤ t.heads := fit.heads
  have hz : t.labels = (t.labels-1)+1 := by omega
  obtain ⟨tr,u,mid,run,clock,_,codes,off⟩ := LabelIndex.native_table_codes pub mac (t.labels-1) s m
    fit.endpoints fit.allocated hz heads (show base+56 < t.heads by omega) fit.means fit.envelope
  have keep (a : ℕ) (ha : a < lab) : readings mid a = before a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings mid (lab+i.val) < t.labels := by
    change (mid (lab+i.val)).val < t.labels
    rw [codes i]
    exact (Physical.tableCodes t before fit.endpoints (t.labels-1) i).isLt.trans_le (by omega)
  have room := NativeIntervals.chooser_interval_fits t before (readings mid) base lab l.widths l.ordinals w
    fit.endpoints keep bound positive fit.cables frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (base+j) (by omega)
  have fields : l.Fields (readings mid) :=
    ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
      field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨fs,v,last,run',clock',_,img⟩ := NativeIntervals.run_prepare pub mac l u mid room rfl fields
  have finalImage : l.Image (readings mid) l.count (readings last) := img
  refine ⟨_,v,last,run.seq run',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add clock clock'),?_⟩
  intro a ha
  have h : a < lab := ha
  have widths : lab+t.cells ≤ l.widths := fit.widths
  have ordinals : l.widths+t.labels^2 ≤ l.ordinals := fit.ordinals
  exact (finalImage.outside a (by omega) (by omega)).trans (keep a h)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingWireSnapshots

/-! # Exterior multiplicity during a sequence of native checks

Scratch memory can change between the source, relay, and padding instructions.
Each snapshot records the currently initialized input and scheduling table. The
same exterior assignment is therefore read throughout all of these checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}

/-- In a finite sum over the actual processor-by-partner exterior variables, the
unique passing histories contribute the selected term once, in any additive monoid. -/
theorem sum_physical_snapshots {M : Type*} [AddCommMonoid M] (hw : 0 < w)
    (S : ∀ ext : Exterior R r link → Bool, WireSnapshots G pin ext L w)
    (b : Block (R+1)) (header : Fin L.header → Bool) (high payload : Fin (R+1) → Fin (R+1) → ℕ → Bool)
    (value : M) :
    (∑ ext : Exterior R r link → Bool, if (S ext).Passes b header high payload then value else 0) = value := by
  obtain ⟨chosen,pass,unique⟩ := L.existsUnique_exterior b header high payload
  have h (ext : Exterior R r link → Bool) : (S ext).Passes b header high payload ↔ ext = chosen :=
    ((S ext).passes_iff hw ..).trans ⟨unique ext, fun he => he ▸ pass⟩
  simp only [h]
  simp

/-- Summing over all original exterior assignments and over the fully assigned
expansion terms returns exactly the original sum. Each term may have its own
leg widths, broadcast payload, and scratch snapshots throughout the checks. -/
theorem sum_expansion_snapshots {M ι : Type*} [AddCommMonoid M] [Fintype ι] (hw : 0 < w)
    (layout : ι → WireLayout (R+1) r link)
    (S : ∀ i ext, WireSnapshots G pin ext (layout i) w)
    (b : ι → Block (R+1)) (header : ∀ i, Fin (layout i).header → Bool)
    (high payload : ι → Fin (R+1) → Fin (R+1) → ℕ → Bool) (value : ι → M) :
    (∑ ext : Exterior R r link → Bool, ∑ i : ι,
      if (S i ext).Passes (b i) (header i) (high i) (payload i) then value i else 0) = ∑ i, value i := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => sum_physical_snapshots hw (S i) (b i) (header i) (high i) (payload i) (value i)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupDirectoryWords

/-! # Physical group-weight inputs returned by the native cube directory

The directory computes both the winning label code and the sum of the widths
of the seven-word delivery rows for each packed cell. The group histogram
reads these two arrays at the public addresses in fields 48 and 51.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Physical RoutingISA RoutingISA.LabelTrial VPVNP.BurstRAM

/-- The two per-cell word arrays returned by the public label routine. -/
structure DirectoryWords (dir : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints dir before)
    (z labelBase : ℕ) (after : ℕ → ℕ) : Prop where
  /-- The winner of the actual sparse public scan. -/
  labels : ∀ c : Fin dir.cells, after (labelBase+c.val) = (tableCodes dir before ep z c).val
  /-- Incoming width from every actual seven-word delivery row. -/
  demands : ∀ c : Fin dir.cells, after (dir.data+c.val) = ∑ j : Fin dir.deliveryCount,
    if (LabelIndex.deliveryAt dir before j.val).1 = c.val then (LabelIndex.deliveryAt dir before j.val).2 else 0

/-- Subsequent header or schedule preparation preserves both arrays whenever its
writes avoid their addresses. -/
theorem DirectoryWords.congr {dir : LabelIndex.Layout} {before after next : ℕ → ℕ}
    {ep : LabelIndex.Endpoints dir before} {z labelBase : ℕ}
    (words : DirectoryWords dir before ep z labelBase after)
    (labels : ∀ c : Fin dir.cells, next (labelBase+c.val) = after (labelBase+c.val))
    (demands : ∀ c : Fin dir.cells, next (dir.data+c.val) = after (dir.data+c.val)) :
    DirectoryWords dir before ep z labelBase next :=
  ⟨fun c => (labels c).trans (words.labels c),fun c => (demands c).trans (words.demands c)⟩

/-- One physical execution computes all labels and incoming sums together.
The certificate counts the real initializer, scans, and winner commits. -/
theorem native_directory_words {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (s : Bank w) (m : Memory w) :
    let before := readings m
    let base := (pub 0).val
    let dir := LabelIndex.layout base before
    let labelBase := before (base+48)
    ∀ (ep : LabelIndex.Endpoints dir before), LabelIndex.Allocated dir → dir.labels = z+1 →
      labelBase+dir.cells ≤ dir.heads → base+56 < dir.heads → dir.dataMean+dir.labels ≤ 2^w →
      LabelIndex.wordEnvelope dir.labels (LabelIndex.inputWidth dir before) < 2^w →
      BoundedRun pub macros LabelIndex.directoryProgram s m (LabelIndex.directoryTicks dir z before)
        (fun state => DirectoryWords dir before ep z labelBase state.mem) := by
  intro before base dir labelBase ep allocated labels separate frame addresses envelope
  have fit := LabelIndex.Fits.of_envelope dir before ep w (labels ▸ Nat.zero_lt_succ _) addresses envelope
  have chooser := LabelIndex.fitted_tables dir before ep allocated labelBase z w labels separate addresses envelope
  have ah := allocated.heads
  have an := allocated.nodes
  have ad := allocated.data
  have ac := allocated.cableMean
  obtain ⟨tr,t,mt,run,cost,_,mem,_⟩ :=
    LabelIndex.directoryProgram_run pub macros z s m frame (by omega) allocated ep fit chooser
  let initial := LabelIndex.image dir before
  let p := dir.trialFrame labelBase
  change readings mt = p.prefix z (LabelIndex.directoryRows dir before) initial.mem dir.cells at mem
  have view := LabelIndex.image_view dir before allocated ep
  have last := stage_cache dir before ep allocated initial view labelBase z labels separate dir.cells le_rfl
  refine ⟨tr,t,mt,run,cost,?_,?_⟩
  · intro c
    change readings mt (labelBase+c.val) = _
    rw [mem,← stage_tables dir before ep z]
    exact last.labels c c.isLt
  · intro c
    change readings mt (dir.data+c.val) = _
    rw [mem]
    exact (last.inputs _ (by omega) (by have := c.isLt; omega)).trans
      ((view.data _ c.isLt).trans (LabelIndex.sumWidth_eq_fin _ _))

variable {l : Layout} {dir : LabelIndex.Layout} {before mem : ℕ → ℕ}
variable {ep : LabelIndex.Endpoints dir before} {n blocks b K h : ℕ}

/-- Product label decoded from the public chooser, using the numbering in the
group-weight layout. -/
def directoryLabel (cells : l.cells = dir.cells) (hd : 0 < l.groups)
    (ep : LabelIndex.Endpoints dir before) (n : ℕ) (c : Fin l.cells) :=
  decodeProduct n l.groups hd (tableCodes dir before ep (l.groups^(n+1)-1) (finCongr cells c))

/-- Destination group cell ordinal of a genuine seven-word row. -/
def directoryRecv (cells : l.cells = dir.cells) (ep : LabelIndex.Endpoints dir before) (j : Fin dir.deliveryCount) :
    Fin l.cells := ⟨(LabelIndex.deliveryAt dir before j.val).1,cells ▸ ep.deliveries _ j.isLt⟩

/-- Combine the actual returned directory words with the claimed row array,
its selector header, and the packet dimensions. This constructs all the
physical inputs to the native weight computation. -/
theorem DirectoryWords.toPhysicalImage (D : LengthDeclaration n l.groups)
    (hd : 0 < l.groups) (cells : l.cells = dir.cells) (demandBase : l.demands = dir.data)
    (words : DirectoryWords dir before ep (l.groups^(n+1)-1) l.labels mem)
    (axes : l.axes = n+1) (axis : l.axis = D.1.val)
    (rows : CubeLengths.StoredRows mem l.rows D.2)
    (selectors : l.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h)
    (alphabet : l.alphabet = l.groups^(n+1)) (blockCount : l.blocks = blocks) (blockWidth : l.blockWidth = h*b) :
    PhysicalImage l mem blocks b K h D (directoryLabel cells hd ep n) (directoryRecv cells ep)
      (fun j => (LabelIndex.deliveryAt dir before j.val).2) := by
  refine ⟨axes,axis,rows,selectors,alphabet,blockCount,blockWidth,?_,?_⟩
  · intro c
    have eq := words.labels (finCongr cells c)
    simpa only [directoryLabel,decodeProduct,Equiv.trans_apply,Equiv.apply_symm_apply,finCongr_apply_coe] using eq
  · intro c
    rw [demandBase]
    have eq := words.demands (finCongr cells c)
    simp only [finCongr_apply_coe] at eq
    rw [eq]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hit : (LabelIndex.deliveryAt dir before j.val).1 = c.val
    · have ok : directoryRecv cells ep j = c := Fin.ext hit
      simp [hit,ok]
    · have no : directoryRecv cells ep j ≠ c := fun e => hit (congrArg Fin.val e)
      simp [hit,no]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
