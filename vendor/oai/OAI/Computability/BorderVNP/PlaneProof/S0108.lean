module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0054
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import OAI.Computability.BorderVNP.PlaneProof.S0087

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteSite

/-! # A fully populated physical team sorting bank from the two retained bit streams

The public literal supplies the virtual identifier; the interior stream supplies the links.
The record array is the actual closed buffer on the real block and the all-empty encoding
on a padding block. The resulting bank is exactly the one on which the sorter's time and
count theorems apply.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape RAMLayout RAMSerialization RAMBoundary TeamTapeSorting
open RAMTape.Boundary (recordBytes blockBytes)

variable {d e w : ℕ}

/-- Bank of public sorter geometry immediately before the message fields are routed. -/
theorem installed_raw (lane : Bool) (H w : ℕ) (v : Word d) (tail : List Bool) (s : Stacks Port)
    (hz : ∀ i, s (.post lane i) = []) :
    installed lane w H v tail s ∘ Port.post lane =
      SitePost.rawBank d w (4*H) (wordBits v) (blockContents lane (s closedBlock)) [] [] [] [] := by
  funext i
  rcases i with (c | (((r|z)|o)|u)) | extra <;> cases lane <;>
    first | (cases c <;> first | rfl | exact hz _) | (cases r <;> first | rfl | exact hz _) |
      (cases z <;> first | rfl | exact hz _) | (cases o <;> first | rfl | exact hz _) |
      (cases u <;> rfl) | (cases extra <;> first | rfl | exact hz _)

/-- Stage one virtual bank, reading its index from the literal and its link bytes from
the interior tape. This is a single physical table shared by all widths and indices. -/
def site (lane : Bool) : FiniteRoutine Port := (geometry lane).followedBy (row lane)

/-- Physical poststate of one complete bank loader. -/
def siteOutput (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) : Stacks Port :=
  routed lane a v rest (installed lane w (2^e) v tail s)

/-- Both input pointers advance and no other public geometry or scratch changes. -/
theorem siteOutput_frame (lane : Bool) (a : Fields d e w) (v : Word d) (tail rest : List Bool)
    (s : Stacks Port) :
    let t := siteOutput lane a v tail rest s
    t metadata = tail ∧ t source = rest ∧ t widthSource = s widthSource ∧ t bucket = s bucket ∧
      t .suffixSize = s .suffixSize ∧ t closedBlock = s closedBlock ∧
      (∀ p, t (.work p) = s (.work p)) ∧ ∀ p, t (.post (!lane) p) = s (.post (!lane) p) := by
  intro t
  have hx := routed_frame lane a v rest (installed lane w (2^e) v tail s)
  refine ⟨?_,hx.1,hx.2.1,?_,hx.2.2.1,?_,fun p => hx.2.2.2 p,?_⟩
  · exact (routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)).trans
      (by simp [installed])
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · exact routed_other lane a v rest _ _ (by decide) (by simp) (by simp) (by simp)
  · intro p
    have h := routed_other lane a v rest (installed lane w (2^e) v tail s) (.post (!lane) p)
      (by simp) (by cases lane <;> simp) (by cases lane <;> simp) (by cases lane <;> simp)
    exact h.trans (by cases lane <;> simp [installed])

/-- Complete deterministic virtual-site loading, with the literal and interior inputs
still containing all their unused suffixes. -/
theorem site_runs (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port) (tail rest : List Bool)
    (hid : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ tail)
    (hin : s source = rowBits a v ++ rest) (hw : (s widthSource).length = w)
    (hH : (s bucket).length = 2^e) (hc : (s .suffixSize).length = comparisonSize d e w)
    (hcount : s (.work .count) = []) (ht : s (.work .tmp) = []) (hz : ∀ i, s (.post lane i) = []) :
    (site lane).Runs (geometryTime d w (2^e) (s closedBlock).length + rowTime w (comparisonSize d e w))
      s (siteOutput lane a v tail rest s) := by
  have geom := geometry_runs lane w (2^e) v s tail hid hw hH ht hz
  have links := row_runs lane a v (installed lane w (2^e) v tail s) rest hin hw hc hcount ht
  exact geom.followedBy links

/-- The two raw routed endpoint words and the complete padded block occupy the very ports
used by the original physical post-pass theorem. -/
theorem siteOutput_raw (lane : Bool) (a : Fields d e w) (v : Word d) (s : Stacks Port)
    (tail rest : List Bool) (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane = SitePost.rawBank d w (4*2^e)
      (wordBits v) (blockContents lane (s closedBlock)) (comparisonBits a v) []
      (recordBytes (incoming a v)) (recordBytes (outgoing a v)) :=
  routed_post_bank lane a v rest _ _ _ _ _ (installed_raw lane (2^e) w v tail s hz)

private theorem vacant_bytes (hw : 2 ≤ w) :
    blockBytes (List.ofFn (SortReplay.emittedBlock hw e [])) =
      List.replicate (blockBits (2^e) w) false := by
  rw [SortReplay.emittedBlock_bytes]
  apply List.ext_getElem
  · simp [blockBits]
  · intro i hi hj
    rw [List.getElem_ofFn, List.getElem_replicate]
    obtain ⟨⟨j,t⟩,he⟩ := finProdFinEquiv.surjective (⟨i,by simpa using hi⟩ : Fin ((4*2^e*5)*w))
    rw [← he, Format.encode, arrayBits_at]
    change RAMSerialization.wordBits w (0 : Word w) t = false
    exact wordBits_zero t

/-- The primary bank carries the physically closed input records. The padded virtual bank
contains canonical empty slots even when the primary block has nonzero records. -/
theorem siteOutput_prestate (hw : 2 ≤ w) (lane : Bool) (a : Fields d e w) (v : Word d)
    (s : Stacks Port) (tail rest : List Bool) (rs : List (WordRecord w))
    (hb : s closedBlock = List.ofFn ((blockFormat (2^e) hw).encode (RecordBuffer.slots (2^e) rs)))
    (hz : ∀ i, s (.post lane i) = []) :
    siteOutput lane a v tail rest s ∘ Port.post lane =
      SitePost.prestate v (incoming a v) (outgoing a v)
        (SortReplay.emittedBlock hw e (if lane then [] else rs), []) (comparisonBits a v) := by
  rw [siteOutput_raw _ _ _ _ _ _ hz, SitePost.prestate_eq_raw]
  refine congrArg₂ (fun slots bytes => SitePost.rawBank d w slots (wordBits v) bytes (comparisonBits a v) []
    (recordBytes (incoming a v)) (recordBytes (outgoing a v))) (record_width e).symm ?_
  cases lane with
  | false => simp [blockContents,hb,SortReplay.emittedBlock_bytes]
  | true => simp [blockContents,hb,vacant_bytes,blockBits]

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpoint

/-!
# Starting and finishing a physical processor block

The incident predecessor and successor frames occupy separate bit streams.
Startup, the signed RAM instruction loop and finish share one register bank
and one cumulative clock. A propagated halt bypasses the instruction loop,
whereas a live frame starts the loop with sign +1. Each processor returns
its own sign after checking its successor frame or the final halt.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Endpoint

open VPVNP RAMTape BurstRAM TeamLocalClock TeamPrivateFragment

variable {w p r k a d m g : ℕ} {Q Γ : Type}

/-- Shared physical stacks for a processor's incident frame and signed instruction loop. -/
inductive Port (r k d : ℕ) where
  | site (u : TeamSite.Port r k d)
  | incoming | outgoing | width | tag | pc | tmp | payload
  deriving DecidableEq, Fintype

/-- Startup consumes the incoming frame and fills the live loop's own registers. -/
def startup : Startup.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .wire => .incoming
  | .width => .width
  | .tmp => .tmp
  | .tag => .tag
  | .pc => .pc

/-- Finish reads the same physical register bank and consumes the candidate successor bits. -/
def finish : Finish.Port r k → Port r k d
  | .clock u => .site (.clock u)
  | .candidate => .outgoing
  | .tmp => .tmp
  | .payload => .payload

theorem startup_injective : Function.Injective (@startup r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [startup]

theorem finish_injective : Function.Injective (@finish r k d) := by
  intro i j h; cases i <;> cases j <;> simp_all [finish]

/-- Finite controller from public or predecessor startup to the signed block result. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | startup (last : Bool) (q : Startup.State p r)
  | loop (last : Bool) (q : TeamSite.Loop.Label P Q m g)
  | finish (sign : Option Bool) (q : Finish.Label p r k)
  | done (sign : Option Bool)
  | invalid

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) :=
  derive_fintype% _

/-- Transition from a checked startup. Local signs begin positive at each processor. -/
def afterStartup {P : TeamOpcode.Program p r k a} (last : Bool) :
    TeamLocalClockPC.Outcome p → Label P Q m g
  | .live pc => .loop last (.clock (some false) (.enter pc))
  | .accepted => .finish (some false) (.enter .accepted last)
  | .reject => .invalid

/-- The program counter lives in finite control; halt serializes canonical zero instruction fields. -/
def closeMode : Option (Fin p) → Finish.Mode p
  | none => .accepted
  | some pc => .live pc

/-- A successful zero-weight private path has a verified frame and a distinct terminal
from a malformed incident frame. The enclosing processor sends every successful
path to its record-buffer and sorting checks. -/
def finishLabel {P : TeamOpcode.Program p r k a} (sign : Option Bool) (ok : Bool) :
    Label P Q m g := if ok then .done sign else .invalid

/-- The processor's finite signed stack machine. The controls before and after the
instruction loop never introduce path choices or multiply the path weight. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .startup last (.done out) => .goto (afterStartup last out)
  | .startup last q => (Startup.code p r k q).rename startup (.startup last)
  | .loop last (.close sg live) => .goto (.finish sg (.enter (closeMode live) last))
  | .loop _ .reject => .goto .invalid
  | .loop last q => (TeamSite.Loop.code P lib q).rename Port.site (.loop last)
  | .finish sg (.done ok) => .goto (finishLabel sg ok)
  | .finish sg q => (Finish.rows q).rename finish (.finish sg)
  | .done sg => .halt sg.isSome
  | .invalid => .halt false

/-- The sign of an accepted endpoint execution. Rejection and absorbed zero halt with value zero. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .done (some true) => true
  | _ => false

/-- The signed value visible to a caller, including rejected frames and verified private zero. -/
def weight {P : TeamOpcode.Program p r k a} : Label P Q m g → ℤ
  | .done sign => (TeamPrivateCall.sign sign).value
  | _ => 0

/-- Failed validation has zero signed contribution; successful validation exposes the
unchanged local contribution and permits downstream sorting even when it is zero. -/
theorem weight_finishLabel {P : TeamOpcode.Program p r k a} (sg : Option Bool) (ok : Bool) :
    weight (finishLabel (P := P) (Q := Q) (m := m) (g := g) sg ok) =
      if ok then (TeamPrivateCall.sign sg).value else 0 := by cases ok <;> rfl

/-- Startup uses no choice bits and passes the complete suffix to the signed loop,
the propagated halt, or the rejecting exit. -/
theorem startup_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q s result out} (hr : StackRuns (Startup.code p r k) t q s (.done result) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ startup = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.startup last q,bits) base
      (afterStartup last result,bits) (installStacks startup base out) := by
  have h := hr.lift startup startup_injective (Label.startup last) base (target := code P lib) (by
    intro q h; cases q with
    | done res => cases res <;> contradiction
    | _ => rfl)
  rw [installStacks_eq startup_injective base s (congrFun ready)] at h
  have lastStep : StackRuns (code P lib) 1 (.startup last (.done result)) (installStacks startup base out)
      (afterStartup last result) (installStacks startup base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans lastStep) bits

/-- Install any finite signed-loop replay segment onto the shared physical site ports.
Every branch bit consumed by the installed segment is one consumed by the inner loop. -/
theorem loop_segment (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s q' rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (q',rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) t (.loop last q,bits) base (.loop last q',rest)
      (installStacks Port.site base out) := by
  have h := TeamLink.replay_lift hr (code P lib) Port.site (fun _ _ he => Port.site.inj he)
    (Label.loop last) base (by intro q h; cases q <;> first | rfl | simp [TeamSite.Loop.code] at h)
  rw [installStacks_eq (fun _ _ he => Port.site.inj he) base s (congrFun ready)] at h
  exact h

/-- Exact prefix of path choices consumed by the inner loop, including arbitrary private branches.
The frame checker receives the same local sign and live program counter as that loop. -/
theorem loop_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (last : Bool) {t q bits s sg live rest out}
    (hr : StackRuns (replay (TeamSite.Loop.code P lib)) t (q,bits) s (.close sg live,rest) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ Port.site = s) :
    StackRuns (replay (code P lib)) (t+1) (.loop last q,bits) base
      (.finish sg (.enter (closeMode live) last),rest) (installStacks Port.site base out) := by
  have h := loop_segment P lib last hr base ready
  have go : StackRuns (code P lib) 1 (.loop last (.close sg live)) (installStacks Port.site base out)
      (.finish sg (.enter (closeMode live) last)) (installStacks Port.site base out) := .cons (.goto rfl) (.nil ..)
  exact h.trans (replay_segment go rest)

/-- A rejecting instruction loop stops with weight zero before validating a successor frame. -/
theorem loop_reject (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (last : Bool)
    (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) 1 (.loop last .reject,bits) s (.invalid,bits) s :=
  replay_segment (C := code P lib) (.cons (.goto rfl) (.nil ..)) bits

/-- Finality or physical outgoing-frame comparison returns the accumulated local sign exactly
on success, with no consumption of choice bits. -/
theorem finish_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) {t q s ok out} (hr : StackRuns (Finish.rows (p := p)) t q s (.done ok) out)
    (base : Stacks (Port r k (m*g))) (ready : base ∘ finish = s) (bits : List Bool) :
    StackRuns (replay (code P lib)) (t+1) (.finish sg q,bits) base
      (finishLabel sg ok,bits) (installStacks finish base out) := by
  have h := hr.lift finish finish_injective (Label.finish sg) base (target := code P lib) (by
    intro q h; cases q <;> first | rfl | contradiction)
  rw [installStacks_eq finish_injective base s (congrFun ready)] at h
  have go : StackRuns (code P lib) 1 (.finish sg (.done ok)) (installStacks finish base out)
      (finishLabel sg ok) (installStacks finish base out) := .cons (.goto rfl) (.nil ..)
  exact replay_segment (h.trans go) bits

end TeamSite.Endpoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPins

/-!
# Preparing the live and substituted indices in §11

Frame fields 21 and 22 locate the substituted bit array and the live-column copy.
Field 23 gives the index width and field 24 locates the selected nonzero residue
coordinate. The second literal-sized field of each processor follows all its exterior
bits. The program never writes to these physical inputs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Address of bit `x` in the actual secondary pin fields, flattened in processor order. -/
def livePinAddress (teams literal link x : ℕ) : ℕ :=
  (x/literal)*(2*literal+(teams-1)*link) + (literal+(teams-1)*link) + x%literal

/-- Register initialization shared by the two branches. Registers 3, 4 and 5 contain
the literal width, the processor stride and the extra-field offset. Registers 6, 7
and 8 hold the flat cursor, its full limit, and the real index width. -/
def pinSetup : Code := .block [
  readFrame 0 62 63 0, .constant 1 1, .constant 2 0,
  readFrame 3 62 63 3, readFrame 17 62 63 1, readFrame 18 62 63 4,
  .binary .sub 17 17 1, .binary .mul 17 17 18,
  .binary .add 5 3 17, .binary .add 4 5 3,
  .copy 6 2, readFrame 7 62 63 2, .binary .mul 7 7 3,
  readFrame 8 62 63 23, readFrame 9 62 63 21, readFrame 10 62 63 22, readFrame 11 62 63 24]

/-- Read the live bit from the second field of its processor. -/
def fetchLivePin : Code := .block [
  .binary .div 12 6 3, .binary .mul 12 12 4, .binary .add 12 12 5,
  .binary .mod 13 6 3, .binary .add 12 12 13, .load 14 12]

/-- Copy a real live bit to H, then choose the independently substituted bit for I. -/
def chooseRealPin : Code := .block [
  fetchLivePin, .binary .add 16 10 6, .store 16 14,
  .choose (.copy 15 1) (.copy 15 2)]

/-- The loop writes each substituted position once. Only team zero may choose a bit,
and it does so only before the index width. -/
def preparePinStep : Code := .block [
  .ifEq 0 2 (.ifLt 6 8 chooseRealPin (.copy 15 2)) (.copy 15 2),
  .binary .add 16 9 6, .store 16 15, .binary .add 6 6 1]

/-- The evaluation branch's preparation of the entire substituted pin array. -/
def preparePins : Code := .seq pinSetup (.whileLt 6 7 preparePinStep)

/-- Compare one physical input bit with the corresponding bit of the advised H*. -/
def identityPinStep : Code := .block [
  fetchLivePin, .binary .add 16 11 6, .load 15 16, requireEq 14 15, .binary .add 6 6 1]

/-- Unit-branch check after `unitLinks`. The other teams skip the index comparison.
The team holding the index checks H=H* directly against the true input, without guesses. -/
def checkIdentityPins : Code := .seq pinSetup
  (.ifEq 0 2 (.whileLt 6 8 identityPinStep) .nop)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABroadcastModel

/-!
# Fitted data for the common-prefix reader

All fields below are read from the actual initialized scratch frame. The
processor input comes before that frame; the header copy comes after it.
Consequently copying even the last prefix bit preserves both the frame and
the original physical slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Seven natural parameters consumed by the finite common-prefix reader. -/
structure BroadcastFrame where
  /-- Number of the team running the evaluator. -/
  team : ℕ
  /-- Total number of teams. -/
  teams : ℕ
  /-- Processor count per team. -/
  processors : ℕ
  /-- Length of each literal and each extra pin field. -/
  literal : ℕ
  /-- Exterior field width per processor and other team. -/
  link : ℕ
  /-- Number of common prefix bits per unordered physical block. -/
  header : ℕ
  /-- Address of the private copy of the common header. -/
  dst : ℕ

/-- Number of input words belonging to one processor. -/
def BroadcastFrame.stride (f : BroadcastFrame) : ℕ := 2*f.literal + (f.teams-1)*f.link

/-- Capacity of one whole physical link block. -/
def BroadcastFrame.capacity (f : BroadcastFrame) : ℕ := f.link*f.processors

/-- Public reference partner for this team. -/
def BroadcastFrame.partner (f : BroadcastFrame) : ℕ := if f.team = 0 then 1 else 0

/-- The seven fields have the declared values in the addressed memory image. -/
def BroadcastFrame.At (f : BroadcastFrame) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop :=
  frameField pub mem 0 = f.team ∧ frameField pub mem 1 = f.teams ∧
  frameField pub mem 2 = f.processors ∧ frameField pub mem 3 = f.literal ∧
  frameField pub mem 4 = f.link ∧ frameField pub mem 5 = f.header ∧ frameField pub mem 25 = f.dst

/-- Numeric word, input, and allocation bounds used at startup. -/
structure BroadcastFrame.Fits (f : BroadcastFrame) (w frameBase : ℕ) : Prop where
  /-- The relay pool is nonempty. -/
  three : 2 < f.teams
  /-- The caller is a live team. -/
  own : f.team < f.teams
  /-- At least one physical processor. -/
  procs : 0 < f.processors
  /-- Positive exterior link width. -/
  width : 0 < f.link
  /-- A branch bit occurs in the common prefix. -/
  branch : 0 < f.header
  /-- The entire common prefix occurs in every block. -/
  cap : f.header ≤ f.capacity
  /-- The packed frame follows all processor input words. -/
  input : f.processors*f.stride ≤ frameBase
  /-- The broadcast copy does not overlap the frame. -/
  frame : frameBase+31 ≤ f.dst
  /-- All addresses, including the end sentinel, fit at the physical word width. -/
  out : f.dst+f.header < 2^w

/-- Registers initialized by `headerSetup` and retained throughout the scan. -/
def BroadcastFrame.Stable (f : BroadcastFrame) (s : Reg → ℕ) : Prop :=
  s 0 = 0 ∧ s 1 = 1 ∧ s 2 = f.team ∧ s 3 = f.teams ∧ s 4 = f.link ∧
  s 5 = f.processors ∧ s 6 = f.header ∧ s 7 = f.capacity ∧ s 8 = f.partner ∧
  s 9 = f.dst ∧ s 14 = 2

/-- Flat physical input address in this team's processor segment. -/
def BroadcastFrame.addr (f : BroadcastFrame) (partner bit : ℕ) : ℕ :=
  physicalBitAddress f.team f.teams f.literal f.link partner bit

/-- The reference partner differs from the caller and is a real team. -/
theorem BroadcastFrame.partner_spec (f : BroadcastFrame) (h : 2 < f.teams) :
    f.partner ≠ f.team ∧ f.partner < f.teams := by
  unfold partner
  split <;> omega

/-- Every allocated physical block bit precedes the scratch frame. -/
theorem BroadcastFrame.addr_lt_input (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    {v j : ℕ} (hv : v < f.teams) (hd : v ≠ f.team) (hj : j < f.capacity) :
    f.addr v j < f.processors*f.stride := by
  have hj' : j < f.processors * f.link := by simpa only [capacity, Nat.mul_comm] using hj
  obtain ⟨hdiv,_,hu⟩ := physicalBitAddress_bounds fit.own hv hd fit.width hj'
  have hh := Nat.mul_le_mul_right f.stride (Nat.succ_le_of_lt hdiv)
  rw [Nat.succ_mul] at hh
  change physicalBitAddress f.team f.teams f.literal f.link v j < _
  change _ < j/f.link*f.stride + f.literal + (f.teams-1)*f.link at hu
  have hls : f.literal + (f.teams-1)*f.link ≤ f.stride := by dsimp [stride]; omega
  omega

private theorem readFrameSafeFixed {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0+f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- The fixed header setup computes the capacity and the reference partner on
the true shared memory and satisfies all guards. -/
theorem headerSetup_run {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros headerSetup s m es t m ∧ traceCost es ≤ headerSetup.slots ∧
      f.Stable (readings t) := by
  obtain ⟨h0,h1,h2,_,h4,h5,h25⟩ := image
  have hframe : (pub 0).val+25 < 2^w := by have := fit.frame; have := fit.out; omega
  have hframe' : readings pub 0+25 < 2^w := hframe
  have hpair : f.link ≤ f.stride := by
    have h := Nat.le_mul_of_pos_left f.link (by have := fit.three; omega : 0 < f.teams-1)
    exact h.trans (Nat.le_add_left ..)
  have hcap : f.link*f.processors < 2^w := by
    calc
      _ = f.processors*f.link := Nat.mul_comm ..
      _ ≤ f.processors*f.stride := Nat.mul_le_mul_left _ hpair
      _ ≤ (pub 0).val := fit.input
      _ < 2^w := by omega
  have hraw := fit.cap
  change f.header ≤ f.link*f.processors at hraw
  have hteamPos : 0 < f.teams := by have := fit.three; omega
  have hw : w ≠ 0 := by rintro rfl; simp at hframe
  have hs : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    by_cases ht : f.team = 0 <;>
      simp (config := {decide := true}) [headerSetup, Code.block, Code.safeReadOnly, Code.evalNat,
        readFrameSafeFixed, readFrameFixed, requireLt, addressOpFits, addressOp, h0,h1,h2,h4,h5,h25,
        ht, fit.three, fit.own, hteamPos, fit.procs, fit.width, fit.branch, not_lt.mpr hraw, hcap, hw] <;> omega
  obtain ⟨es,t,run,cost,hr⟩ := headerSetup.runReadOnly pub macros m s hs
  refine ⟨es,t,run,cost,?_⟩
  rw [hr]
  by_cases ht : f.team = 0 <;>
    simp (config := {decide := true}) [headerSetup, Code.block, Code.evalNat, readFrameFixed, requireLt,
      addressOp, BroadcastFrame.Stable, BroadcastFrame.capacity, BroadcastFrame.partner, h0,h1,h2,h4,h5,
      h25, ht, fit.three, fit.own, fit.procs, fit.width, fit.branch, not_lt.mpr hraw]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACallModel

/-!
# Cell-call directory and signed call records

Three words describe each cell. Only its owner reads the argument address and length
and supplies the contiguous argument to private routine zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM

/-- The team number and bounds of the directory scan. -/
structure Frame where
  /-- Number identifying the current team. -/
  team : ℕ
  /-- First word of the three-word directory. -/
  base : ℕ
  /-- Number of directory rows. -/
  count : ℕ

/-- The three fields come from the live shared memory named by public operand zero. -/
def Frame.ofMemory {w : ℕ} (pub : Arg → Word w) (m : Memory w) : Frame :=
  ⟨(m (pub 0).val).val, (m ((pub 0).val + 14)).val, (m ((pub 0).val + 15)).val⟩

/-- The register invariant at row boundaries. -/
def Frame.Ready {w : ℕ} (f : Frame) (i : ℕ) (s : Bank w) : Prop :=
  (s 0).val = 0 ∧ (s 1).val = 1 ∧ (s 2).val = 3 ∧ (s 3).val = f.team ∧
    (s 4).val = f.base ∧ (s 5).val = f.count ∧ (s 6).val = i

/-- Address of the owner column of the indexed row. -/
def Frame.address (f : Frame) (i : ℕ) := i * 3 + f.base

/-- Chronological record of a genuine read from a directory word. -/
def loadEvent {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  ⟨.ordinary (some (a, none)), [m a], [], .plus⟩

/-- The fixed sixteen-instruction setup visits the three frame words in order. -/
def setupTrace {w : ℕ} (pub : Arg → Word w) (m : Memory w) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, tick w, tick w, tick w, loadEvent m (pub 0).val,
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 14),
   tick w, tick w, tick w, loadEvent m ((pub 0).val + 15), tick w]

/-- The two argument columns of row `i` determine the precise burst that is charged. -/
def Frame.burst {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) : TeamTranscript.Action (Word w) :=
  .burst (m (f.address i + 1)).val (m (f.address i + 2)).val

/-- A private path carries its complete choice string and its integer sign. -/
abbrev Outcome := List Bool × TeamRAM.Sign

/-- The native event carries the actual arguments as well as the choice string and sign. -/
def Frame.callEvent {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ) (o : Outcome) : TeamRAM.Event w :=
  ⟨f.burst m i, TeamRAM.previous m (f.burst m i), o.1, o.2⟩

/-- The row has either its owner's exact private path or the unique skipped outcome. -/
def Frame.Valid {w : ℕ} (f : Frame) (m : Memory w) (macros : TeamOpcode.Macros w 8)
    (i : ℕ) (result : Option Outcome) : Prop :=
  if (m (f.address i)).val = f.team then
    ∃ o, result = some o ∧ (m (f.address i + 1)).val + (m (f.address i + 2)).val ≤ 2^w ∧
      macros 0 (TeamRAM.previous m (f.burst m i)) o.1 = some o.2
  else result = none

/-- The exact directory history of one loop iteration, including its true guard. -/
def Frame.rowTrace {w : ℕ} (f : Frame) (m : Memory w) (i : ℕ)
    (result : Option Outcome) : List (TeamRAM.Event w) :=
  [tick w, tick w, tick w, loadEvent m (f.address i), tick w] ++
    (match result with
    | none => [tick w]
    | some o => [tick w, loadEvent m (f.address i + 1), tick w, loadEvent m (f.address i + 2),
        f.callEvent m i o]) ++ [tick w]

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMLoad

/-! # Preparing finite advice and verifying the two valuation scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- A bit scan changes only its own interval. -/
theorem putBits_outside (m : Memory w) (start : ℕ) (bs : List Bool) (j : ℕ)
    (hj : j < start ∨ start + bs.length ≤ j) : putBits m start bs j = m j := by
  induction bs generalizing m start with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.length_cons] at hj
    rw [putBits, ih _ _ (by omega), Function.update_of_ne (by omega : j ≠ start)]

/-- Every bit is stored in the designated word of the input interval. -/
theorem putBits_get (m : Memory w) (start : ℕ) (bs : List Bool) (i : Fin bs.length) :
    putBits m start bs (start+i.val) = wordBit w bs[i.val] := by
  induction bs generalizing m start with
  | nil => exact i.elim0
  | cons b bs ih =>
    rcases i with ⟨i,hi⟩
    cases i with
    | zero =>
      rw [putBits, putBits_outside _ _ _ _ (Or.inl (by simp))]
      simp
    | succ j =>
      have hj : j < bs.length := by simpa using hi
      simpa only [putBits, List.getElem_cons_succ, Nat.add_assoc, Nat.add_comm 1 j] using
        ih (Function.update m start (wordBit w b)) (start+1) ⟨j,hj⟩

/-- The memory initially contains both constant bits and the query. -/
def queryLoaded (m : Memory w) (base : ℕ) (x : Fin u → Bool) : Prop :=
  (∀ b : Bool, m (base+b.toNat) = wordBit w b) ∧
  ∀ i, m (base+2+i.val) = wordBit w (x i)

/-- Appending a complete private guess vector produces exactly the input
valuation expected by the shared gate evaluator. -/
theorem putBits_knows (m : Memory w) (base : ℕ) (x : Fin u → Bool) (y : Fin v → Bool)
    (hx : queryLoaded m base x) :
    Knows base x y Fin.elim0 (putBits m (base+2+u) (List.ofFn y)) := by
  intro r
  cases r with
  | const b =>
    change putBits m _ _ (base+b.toNat) = _
    rw [putBits_outside _ _ _ _ (Or.inl (by cases b <;> simp <;> omega))]
    exact hx.1 b
  | var t =>
    cases t with
    | inl i =>
      change putBits m _ _ (base+2+i.val) = _
      rw [putBits_outside _ _ _ _ (Or.inl (by omega))]
      exact hx.2 i
    | inr j =>
      have h := putBits_get m (base+2+u) (List.ofFn y) ⟨j.val, by simp⟩
      simpa [address, Ref.read] using h
  | gate i => exact i.elim0

/-- Gate writes change only their consecutive output cells. -/
theorem putRows_outside (m : Memory w) (start : ℕ) (rs : List Row) (a : ℕ)
    (h : a < start ∨ start+rs.length ≤ a) : putRows m start rs a = m a := by
  induction rs generalizing start m with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.length_cons] at h
    rw [putRows,ih _ _ (by omega),Function.update_of_ne (by omega)]

/-- Sequential scans can be split at any gate boundary. -/
theorem putRows_append (m : Memory w) (start : ℕ) (a b : List Row) :
    putRows m start (a++b) = putRows (putRows m start a) (start+a.length) b := by
  induction a generalizing m start with
  | nil => simp [putRows]
  | cons r rs ih => simp [putRows, ih, Nat.add_assoc, Nat.add_comm 1]

/-- Scanning the three-word advice for the given shared-gate program computes
the same memory as its typed, snoc-indexed execution. -/
theorem putRows_typed (m : Memory w) (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) :
    putRows m (gateBase base u v) (List.ofFn (rows base p)) = executeGates base m p := by
  induction p with
  | nil => simp [rows, putRows, executeGates]
  | snoc p r ih =>
    simp only [rows, List.ofFn_succ', Fin.snoc_castSucc, Fin.snoc_last, List.concat_eq_append,
      putRows_append, putRows, List.length_ofFn, ih, executeGates]

/-- All gates reference only cells within the finite valuation bank. -/
theorem rows_addresses (base : ℕ) (p : Program (Fin u ⊕ Fin v) k) (i : Fin k) :
    (rows base p i).left < gateBase base u v + k ∧
      (rows base p i).right < gateBase base u v + k := by
  induction p with
  | nil => exact i.elim0
  | @snoc k p g ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [rows, Fin.snoc_last]
      cases g with
      | and a b => exact ⟨(address_lt base a).trans (by omega), (address_lt base b).trans (by omega)⟩
      | not a => exact ⟨(address_lt base a).trans (by omega), (address_lt base a).trans (by omega)⟩
    · simp only [rows, Fin.snoc_castSucc]
      exact ⟨(ih j).1.trans (by omega),(ih j).2.trans (by omega)⟩

/-- Serialize the gate records as three words per gate. -/
def adviceData (rs : List Row) : List (Word w) :=
  rs.flatMap fun r => [word w r.left, word w r.right, wordBit w r.invert]

/-- The exact advice length contains three words per gate and no table of
the verifier's values on different queries. -/
theorem adviceData_length (rs : List Row) : (adviceData (w := w) rs).length = 3*rs.length := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [adviceData, Nat.mul_succ] at ih ⊢; omega

/-- A packed advice array supplies exactly the required sequential records. -/
theorem loadedRows_of_packed (m : Memory w) (a : ℕ) (rs : List Row)
    (hdata : ∀ i : Fin (adviceData (w := w) rs).length, m (a+i.val) = (adviceData rs)[i.val])
    (hfit : ∀ r ∈ rs, r.left < 2^w ∧ r.right < 2^w) : loadedRows m a rs := by
  induction rs generalizing a with
  | nil => trivial
  | cons r rs ih =>
    have hrow := hfit r (by simp)
    have get (i : ℕ) (hi : i < 3) := hdata ⟨i, by simp [adviceData]; omega⟩
    refine ⟨⟨?_,?_,?_⟩,hrow.1,hrow.2,ih (a+3) ?_ (fun z hz => hfit z (by simp [hz]))⟩
    · simpa [adviceData] using get 0 (by decide)
    · simpa [adviceData] using get 1 (by decide)
    · simpa [adviceData] using get 2 (by decide)
    · intro i
      have hi := i.isLt
      have h := hdata ⟨i.val+3, by simp [adviceData] at hi ⊢; omega⟩
      simpa [adviceData, Nat.add_assoc, Nat.add_comm 3] using h

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionStraight

/-! # Cost and register invariants for straight transmission paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A bounded single-bit fragment may branch and probe shared words, but has no loops
and no private burst. -/
def Code.unitCostPath : Code → Bool
  | .whileLt .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.unitCostPath && b.unitCostPath
  | _ => true

/-- The fixed opcode slot count bounds the charged ticks of every successful loop-free,
burst-free path. -/
theorem Runs.cost_le_slots {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.unitCostPath = true) :
    traceCost es ≤ c.slots := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.unitCostPath] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih ih' =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    rw [Transmission.cost_append,Code.slots]
    exact Nat.add_le_add (ih h) (ih' j)
  | ifEq hr ih | ifLt hr ih | choose _ hr ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    have e := ih (by split <;> assumption)
    change 1 + _ ≤ 1 + _ + _
    unfold traceCost at e
    split at e <;> omega
  | whileDone | whileStep => contradiction

/-- Syntactic protection of the low registers, also allowing stores and binary choices. -/
def Code.preservesRange : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (16 < d.val)
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b | .choose a b => a.preservesRange && b.preservesRange
  | .whileLt _ _ a => a.preservesRange
  | .call .. => false
  | _ => true

/-- A path whose only destinations are scratch registers preserves the range state,
including on a path with arbitrary loads, stores and private guesses. -/
theorem Runs.sameRange {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s t m mt es c} (run : Runs pub macros c s m es t mt) (hc : c.preservesRange = true) :
    Transmission.sameRange s t := by
  induction run with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom,Code.preservesRange] at atomic hc <;> try contradiction
    case binary op d x y =>
      simp only [Code.atom] at ha hb
      split at ha <;> rename_i he
      · simp [TeamRAM.Instr.action] at ha
      · simp [TeamRAM.Instr.action] at ha; subst a
        cases bits <;> simp [he,TeamRAM.Instr.advance,TeamRAM.previous] at hb
        rw [← hb.1]
        intro i hi
        exact Function.update_of_ne (by have hh : 16 < d.val := of_decide_eq_true hc; intro e; subst i; omega) ..
    all_goals simp [Code.atom,TeamRAM.Instr.action] at ha
    all_goals subst a
    all_goals cases bits <;> simp [Code.atom,TeamRAM.Instr.advance,TeamRAM.previous] at hb
    all_goals try (rw [← hb.1]; exact fun _ _ => rfl)
    all_goals rw [← hb.1]; intro i hi
    all_goals exact Function.update_of_ne (by have hh := of_decide_eq_true hc; intro e; subst i; omega) ..
  | seq _ _ ih jh =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact fun i hi => (jh j i hi).trans (ih h i hi)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨h,j⟩ := Bool.and_eq_true_iff.mp hc
    exact ih (by split <;> assumption)
  | whileDone => exact fun _ _ => rfl
  | whileStep _ _ _ ih jh => exact fun i hi => (jh hc i hi).trans (ih hc i hi)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDirectory

/-! # Actual public directory reads for the routed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM
open DiagonalResidueRAM (effect effect_runs)

/-- An interval in the directory. The type tag distinguishes data delivery from a
wire shared by two substituted tables. -/
structure Range (w : ℕ) where
  /-- Zero for a shared wire, one for delivery. -/
  kind : Word w
  /-- Origin or first wire endpoint. -/
  teamA : Word w
  /-- Recipient or second endpoint. -/
  teamB : Word w
  /-- Number of bits in this interval. -/
  width : Word w
  /-- Absolute address of the first source bit. -/
  source : Word w
  /-- Absolute address of the first endpoint slot. -/
  dstA : Word w
  /-- Absolute address of the second endpoint slot. -/
  dstB : Word w
  /-- First ordinal within the physical team pair. -/
  ordinal : Word w

variable {w : ℕ}

/-- Interpret seven successive directory words and the single base-ordinal word. -/
def rangeAt (m : Memory w) (base ord : Word w) : Range w :=
  ⟨m base.val, m (base+1).val, m (base+2).val, m (base+3).val, m (base+4).val,
    m (base+5).val, m (base+6).val, m ord.val⟩

/-- The seven words and their ordinal in the working bank. -/
def rangeBank (s : Bank w) : Range w := ⟨s 8,s 9,s 10,s 11,s 12,s 13,s 14,s 15⟩

/-- Register effect of one actual directory pop. -/
private def afterPop (m : Memory w) (s : Bank w) (d c : Reg) : Bank w :=
  Function.update (Function.update s d (m (s c).val)) c (s c + s 1)

private theorem pop_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (d c : Reg) (hcd : c ≠ d) (h1 : (1 : Reg) ≠ d) :
    ∃ es, Runs pub macros (popWord d c) s m es (afterPop m s d c) m ∧ traceCost es = 2 := by
  have hload := Runs.load pub macros d c s m
  refine ⟨_,.seq hload (Runs.localStep _ rfl ?_),rfl⟩
  simp [Code.atom, BinaryOp.eval, afterPop,hcd,h1]

private theorem afterPop_apply (m : Memory w) (s : Bank w) (d c i : Reg) :
    afterPop m s d c i = if i=c then s c+s 1 else if i=d then m (s c).val else s i := by
  simp [afterPop,Function.update_apply]

/-- Fetching a range performs precisely the prescribed eight reads, leaves memory
unchanged, advances both cursors, and clears the within-range offset. -/
theorem loadRange_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (h₁ : s 1 = 1) (h₀ : s 2 = 0) :
    ∃ es t, Runs pub macros loadRange s m es t m ∧ traceCost es = 17 ∧
      rangeBank t = rangeAt m (s 3) (s 6) ∧ t 3 = s 3 + 7 ∧ t 6 = s 6 + 1 ∧ t 16 = 0 ∧
      (∀ i : Reg, i.val ≤ 5 → i ≠ 3 → t i = s i) := by
  let s1 := afterPop m s 8 3
  obtain ⟨e0,r0,h0c⟩ := pop_runs pub macros m s 8 3 (by decide) (by decide)
  let s2 := afterPop m s1 9 3
  obtain ⟨e1,r1,h1c⟩ := pop_runs pub macros m s1 9 3 (by decide) (by decide)
  let s3 := afterPop m s2 10 3
  obtain ⟨e2,r2,h2c⟩ := pop_runs pub macros m s2 10 3 (by decide) (by decide)
  let s4 := afterPop m s3 11 3
  obtain ⟨e3,r3,h3c⟩ := pop_runs pub macros m s3 11 3 (by decide) (by decide)
  let s5 := afterPop m s4 12 3
  obtain ⟨e4,r4,h4c⟩ := pop_runs pub macros m s4 12 3 (by decide) (by decide)
  let s6 := afterPop m s5 13 3
  obtain ⟨e5,r5,h5c⟩ := pop_runs pub macros m s5 13 3 (by decide) (by decide)
  let s7 := afterPop m s6 14 3
  obtain ⟨e6,r6,h6c⟩ := pop_runs pub macros m s6 14 3 (by decide) (by decide)
  let s8 := afterPop m s7 15 6
  obtain ⟨e7,r7,h7c⟩ := pop_runs pub macros m s7 15 6 (by decide) (by decide)
  let t := Function.update s8 16 (s8 2)
  have rc : Runs pub macros (.copy 16 2) s8 m [tick w] t m := Runs.localStep _ rfl rfl
  refine ⟨_,t,r0.seq (r1.seq (r2.seq (r3.seq (r4.seq (r5.seq (r6.seq (r7.seq rc))))))),?_,?_,?_,?_,?_,?_⟩
  · simp only [cost_append,h0c,h1c,h2c,h3c,h4c,h5c,h6c,h7c]; rfl
  all_goals try
    intro i hi h3
    have above (a : Reg) (h : 5 < a.val) : i ≠ a := by intro e; subst i; omega
    simp (config := { decide := true }) [t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,above,h3]
  all_goals
    have addWord (i j : ℕ) : (Fin.ofNat _ i : Word w) + Fin.ofNat _ j = Fin.ofNat _ (i+j) :=
      Fin.ext (Nat.add_mod ..).symm
    have h2 : (1 : Word w) + 1 = 2 := addWord 1 1
    have h3 : (1 : Word w) + 2 = 3 := addWord 1 2
    have h4 : (1 : Word w) + 3 = 4 := addWord 1 3
    have h5 : (1 : Word w) + 4 = 5 := addWord 1 4
    have h6 : (1 : Word w) + 5 = 6 := addWord 1 5
    have h7 : (1 : Word w) + 6 = 7 := addWord 1 6
    simp (config := { decide := true }) [rangeBank,rangeAt,t,s8,s7,s6,s5,s4,s3,s2,s1,afterPop_apply,h₁,h₀,add_assoc]
    all_goals simp only [h2,h3,h4,h5,h6,h7] <;> trivial

/-- The start-of-directory frame in actual initialized shared memory. -/
def directoryFrame (pub : Arg → Word w) (m : Memory w) (i : Word w) := m (pub 0 + i).val

/-- The setup opcode table loads the relevant memory-frame words and sets both
loop constants independently of the incoming register bank. -/
theorem setup_runs (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) :
    ∃ es t, Runs pub macros setup s m es t m ∧ traceCost es ≤ setup.slots ∧
      t 0 = directoryFrame pub m 0 ∧ t 1 = 1 ∧ t 2 = 0 ∧ t 5 = 0 ∧
      t 3 = directoryFrame pub m 12 ∧ t 4 = directoryFrame pub m 13 ∧
      t 6 = directoryFrame pub m 20 := by
  let F (i : Word w) := m (pub 0 + i).val
  have read (d a scratch : Reg) (field : Word 8) (b : Bank w)
      (das : a ≠ scratch) :
      ∃ es u, Runs pub macros (readFrame d a scratch field) b m es u m ∧ traceCost es = 4 ∧
        u = Function.update (Function.update (Function.update b scratch (Fin.ofNat _ field.val))
          a (pub 0 + Fin.ofNat _ field.val)) d (F (Fin.ofNat _ field.val)) := by
    let s₁ := Function.update b a (pub 0)
    let s₂ := Function.update s₁ scratch (Fin.ofNat _ field.val)
    let s₃ := Function.update s₂ a (pub 0 + Fin.ofNat _ field.val)
    have eq : s₂ a = pub 0 := by simp [s₂,s₁,das]
    have eq₂ : s₂ scratch = Fin.ofNat _ field.val := Function.update_self ..
    have h3 : Runs pub macros (.binary .add a a scratch) s₂ m [tick w] s₃ m :=
      Runs.localStep _ rfl (by simp only [Code.atom, BinaryOp.eval, eq, eq₂]; rfl)
    have r₄ := Runs.load pub macros d a s₃ m
    refine ⟨_,_,Runs.seq (Runs.localStep _ rfl rfl) (.seq (Runs.localStep _ rfl rfl) (.seq h3 r₄)), rfl, ?_⟩
    simp [s₃,s₂,s₁,F,Function.update_comm das,Function.update_idem]
  obtain ⟨e0,s0,r0,h0,hs0⟩ := read 0 27 28 0 s (by decide)
  let s1 := Function.update s0 1 (1 : Word w)
  let s2 := Function.update s1 2 (0 : Word w)
  have r1 : Runs pub macros (.constant 1 1) s0 m [tick w] s1 m := Runs.localStep _ rfl rfl
  have r2 : Runs pub macros (.constant 2 0) s1 m [tick w] s2 m := Runs.localStep _ rfl rfl
  obtain ⟨e3,s3,r3,h3,hs3⟩ := read 3 27 28 12 s2 (by decide)
  obtain ⟨e4,s4,r4,h4,hs4⟩ := read 4 27 28 13 s3 (by decide)
  let s5 := Function.update s4 5 (s4 2)
  have r5 : Runs pub macros (.copy 5 2) s4 m [tick w] s5 m := Runs.localStep _ rfl rfl
  obtain ⟨e6,s6,r6,h6,hs6⟩ := read 6 27 28 20 s5 (by decide)
  refine ⟨_,s6,Runs.seq r0 (.seq r1 (.seq r2 (.seq r3 (.seq r4 (.seq r5 r6))))),?_,?_⟩
  · simp only [cost_append,h0,h3,h4,h6]; rfl
  · simp [hs6,s5,hs4,hs3,s2,s1,hs0,F,directoryFrame]

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyScatterLoop

/-! # Correctness and trace uniqueness of the native tally scatter loop -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyScatter

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open DiagonalResidueRAM (word word_val word_add TraceOK)

variable {w : ℕ}

private theorem recordsAt_congr (m m' : Memory w) (rs : List (ℕ × ℕ)) (p : ℕ)
    (h : RecordsAt m p rs) (he : ∀ a, p ≤ a → a < p+2*rs.length → m' a = m a) :
    RecordsAt m' p rs := by
  induction rs generalizing p with
  | nil => trivial
  | cons r rs ih =>
    obtain ⟨a,b,ht⟩ := h
    have hp := he p le_rfl (by simp)
    have hp' := he (p+1) (by omega) (by simp; omega)
    refine ⟨hp ▸ a, hp' ▸ b, ih (p+2) ht (fun j hj hbound => he j (by omega) ?_)⟩
    simp only [List.length_cons] at *
    omega

private theorem word_val_self (a : Word w) : word w a.val = a :=
  Fin.ext (word_val w a.val a.isLt)

private theorem after_cons (base i v p : ℕ) (m : Memory w) (rs : List (ℕ × ℕ))
    (hv : (m (p+1)).val = v) :
    after base rs (Function.update m (base+i) (m (base+i) + m (p+1))) = after base ((i,v)::rs) m := by
  have he : word w v = m (p+1) := hv ▸ word_val_self _
  funext a
  by_cases h : a = base+i
  · subst a
    simp [after, incrementAt, he, add_assoc]
  · simp [after, incrementAt, h, Ne.symm h]

/-- When the natural sum fits the word, reading the final physical tally returns
the integer subtotal without reduction modulo the word width. -/
theorem after_val (base a : ℕ) (rs : List (ℕ × ℕ)) (m : Memory w)
    (h : (m a).val + incrementAt base a rs < 2^w) :
    (after base rs m a).val = (m a).val + incrementAt base a rs := by
  have hi : incrementAt base a rs < 2^w := by omega
  simp only [after, Fin.val_add, word_val w _ hi, Nat.mod_eq_of_lt h]

/-- At tally coordinate `i` the increment is exactly the sum of every record
targeting that coordinate, including repeated visits. -/
theorem incrementAt_coordinate (base i : ℕ) (rs : List (ℕ × ℕ)) :
    incrementAt base (base+i) rs = ((rs.filter (fun r => decide (r.1 = i))).map Prod.snd).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.1 = i <;> simp [incrementAt, h, ih]

/-- The final memory equals the initial memory plus all increments at each address.
The only ticks other than the thirteen ticks per record are the final loop test. -/
theorem loop_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (rs : List (ℕ × ℕ)) {base dim p stop : ℕ}
    (hs : Loaded s base dim p stop) (hend : p+2*rs.length = stop)
    (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop) (hr : RecordsAt m p rs)
    (hcoords : ∀ r ∈ rs, r.1 < dim) (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac (.whileLt 50 51 body) s m es t (after base rs m) ∧
      Loaded t base dim stop stop ∧ Preserved s t ∧ TraceOK es [] (13*rs.length+1) := by
  induction rs generalizing s m p with
  | nil =>
    simp only [List.length_nil, Nat.mul_zero, Nat.add_zero] at hend
    subst stop
    have he : s 50 = s 51 := Fin.ext (hs.2.2.1.trans hs.2.2.2.1.symm)
    have hm : after base [] m = m := by ext; simp [after,incrementAt]
    rw [hm]
    refine ⟨_, s, .whileDone (by simp [he]), hs, (fun _ _ _ _ _ _ _ => rfl), ?_⟩
    simp [TraceOK,tick]
  | cons r rs ih =>
    obtain ⟨i,v⟩ := r
    have hh : p+2+2*rs.length = stop := by simpa [Nat.mul_succ, Nat.add_assoc, Nat.add_comm,
      Nat.add_left_comm] using hend
    have hi := hcoords (i,v) (List.mem_cons_self)
    change i < dim at hi
    have hguard : s 50 < s 51 := by
      change (s 50).val < (s 51).val
      rw [hs.2.2.1,hs.2.2.2.1]; omega
    obtain ⟨hcoord,hinc,hrest⟩ := hr
    have hv : (m (base+i)).val + v < 2^w := by
      have h := htally (base+i)
      simp [incrementAt] at h
      omega
    obtain ⟨es,t,hbody,hloaded,hpres,htrace⟩ := body_runs pub mac s m hs (by omega) hi (by omega)
      hv hcoord hinc
    let m' := Function.update m (base+i) (m (base+i)+m (p+1))
    have hdis := hsep i hi
    have hr' : RecordsAt m' (p+2) rs := recordsAt_congr m m' rs _ hrest (fun a ha hb => by
      have : a ≠ base+i := by omega
      simp [m',this])
    have hs' : Separate base dim (p+2) stop := by
      intro j hj
      have h := hsep j hj
      omega
    have ht' (a : ℕ) : (m' a).val + incrementAt base a rs < 2^w := by
      have h := htally a
      by_cases ha : a = base+i
      · subst a
        have hadd : (m (base+i)+m (p+1)).val = (m (base+i)).val + v := by
          rw [Fin.val_add, Nat.mod_eq_of_lt (by omega),hinc]
        simpa [m',hadd,incrementAt,Nat.add_assoc] using h
      · simpa [m',incrementAt,ha,Ne.symm ha] using h
    obtain ⟨fs,z,hloop,hz,hpz,hfz⟩ := ih t m' hloaded hh hs' hr' (fun j hj => hcoords _ (.tail _ hj)) ht'
    have run := Runs.whileStep hguard hbody hloop
    change Runs pub mac (.whileLt 50 51 body) s m _ z (after base rs m') at run
    rw [show after base rs m' = after base ((i,v)::rs) m from after_cons base i v p m rs hinc] at run
    refine ⟨_, z, run, hz, hpres.trans hpz, ?_⟩
    have he : 12+(13*rs.length+1)+1 = 13*((i,v)::rs).length+1 := by simp; omega
    simpa only [he, List.nil_append] using (htrace.append hfz).cons_tick

/-- The complete fragment returns after exactly `13 * rs.length + 3` native ticks.
Every address is updated by its natural subtotal, all private choices are empty and
all signs are positive. -/
theorem scatter_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (rs : List (ℕ × ℕ)) {base dim p stop : ℕ} (hs : Loaded s base dim p stop)
    (hend : p+2*rs.length = stop) (hbase : base+dim ≤ 2^w) (hsep : Separate base dim p stop)
    (hr : RecordsAt m p rs) (hcoords : ∀ r ∈ rs, r.1 < dim)
    (htally : ∀ a, (m a).val + incrementAt base a rs < 2^w) :
    ∃ es t, Runs pub mac scatter s m es t (after base rs m) ∧ Loaded t base dim stop stop ∧
      Preserved s t ∧ TraceOK es [] (13*rs.length+3) := by
  obtain ⟨es,t,run,hz,hpres,htrace⟩ := loop_runs pub mac s m rs hs hend hbase hsep hr hcoords htally
  have he : t 50 = t 51 := Fin.ext (hz.2.2.1.trans hz.2.2.2.1.symm)
  let mt := after base rs m
  have tail : Runs pub mac (.ifEq 50 51 .nop .reject) t mt [tick w,tick w] t mt :=
    .ifEq (by rw [ite_eq_left he]; exact Runs.localStep _ rfl rfl)
  have ht : TraceOK [tick w,tick w] [] 2 := by simp [TraceOK,tick]
  exact ⟨_,t,.seq run tail,hz,hpres,by simpa [Nat.add_assoc] using htrace.append ht⟩

/-- The emitted native table accepts exactly one trace and its choice tape for a
valid scatter execution. This uses the inverse instruction decoding theorem. -/
theorem scatter_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s m es t mt}
    (h : Runs pub mac scatter s m es t mt) (bits : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (scatter.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
      fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := scatter) (by decide)]
  constructor
  · rintro ⟨⟨z,mz,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := h.unique_of_deterministic (by decide) run
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨t,mt,h⟩,rfl⟩

end DiagonalTallyScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableEvents

/-! # Choice-free, positive traces of the native scheduling instructions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An ordinary unsigned fragment has no private calls, binary choices, or sign operations. -/
def Code.unsigned : Code → Bool
  | .sign .. | .call .. | .choose .. => false
  | .seq a b | .ifLt _ _ a b | .ifEq _ _ a b => a.unsigned && b.unsigned
  | .whileLt _ _ a => a.unsigned
  | _ => true

private theorem atom_positive {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {v : List (Word w)} {z : TeamRAM.Sign}
    (hc : c.unsigned = true) (ha : (c.atom pub macros s).advance bs v = some (t,z)) :
    bs = [] ∧ z = .plus := by
  cases c with
  | binary op d x y =>
    by_cases h : (op = .div ∨ op = .mod) ∧ s y = 0
    · simp only [Code.atom, ite_eq_left h, TeamRAM.Instr.advance, reduceCtorEq] at ha
    · simp only [Code.atom, ite_eq_right h] at ha
      cases bs <;> cases v <;> simp_all [TeamRAM.Instr.advance]
  | load | store =>
    cases bs <;> cases v with
    | nil => simp_all [Code.atom, TeamRAM.Instr.advance]
    | cons v vs => cases vs <;> simp_all [Code.atom, TeamRAM.Instr.advance]
  | _ => cases bs <;> cases v <;> simp_all [Code.unsigned, Code.atom, TeamRAM.Instr.advance]

/-- Every recorded event in a successfully executed unsigned program consumes no
choices and contributes positive sign. This includes all loop guards. -/
theorem Runs.unsigned_events {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (r : Runs pub macros c s m es t mt) (hc : c.unsigned = true) :
    ∀ e ∈ es, e.choices = [] ∧ e.sign = .plus := by
  induction r with
  | atom _ _ ha =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact atom_positive hc ha
  | seq _ _ ih ih' =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    exact fun e he => (List.mem_append.mp he).elim (ih hl e) (ih' hr e)
  | ifLt _ ih | ifEq _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp hc
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact ih (by split <;> assumption) e he
  | choose => contradiction
  | whileDone =>
    intro e he
    obtain rfl := List.mem_singleton.mp he
    exact ⟨rfl,rfl⟩
  | whileStep _ _ _ ih ih' =>
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl,rfl⟩
    · exact (List.mem_append.mp he).elim (ih hc e) (ih' hc e)

/-- The scheduling program has only deterministic unsigned opcodes. -/
theorem scheduleTable_unsigned : scheduleTable.unsigned = true := by decide

end RoutingISA

end BorderVNP
end Computability
end OAI

end
