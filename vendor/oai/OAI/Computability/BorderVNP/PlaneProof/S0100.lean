module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0086
public import OAI.Computability.BorderVNP.PlaneProof.S0079

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInputRouteGeometry

/-! # Physical preparation of each virtual sorting site's public data

The site index is a tagged fixed-width binary word in the saved literal. Its actual bit
length supplies the address-width tally. The original public word and bucket supply the
other tallies. The real block copies the closed record array; the virtual padding block
uses the same number of zero bits. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInputRoute

open VPVNP BurstRAM RAMTape

/-- The public metadata remainder saved by the input parser. -/
abbrev metadata : Port := .entry (.inl (.peek .input))
/-- Original public capacity in unary, retained through all record emissions. -/
abbrev bucket : Port := .entry (.inr .bucket)
/-- The sorted input is formed only after all initialization and instruction records have
been appended and the buffer closed. -/
abbrev closedBlock : Port := .entry (.inr (.emit (.buffer .output)))

private abbrev tmp := Port.work .tmp

private def taggedPorts (lane : Bool) : Option Unit → Port
  | none => metadata
  | some _ => .post lane SitePost.addressPort

private theorem tagged_inj (lane : Bool) : Function.Injective (taggedPorts lane) := by
  rintro (_ | ⟨⟩) (_ | ⟨⟩) h <;> simp_all [taggedPorts]

private def readId (lane : Bool) : FiniteRoutine Port :=
  (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).onPorts (taggedPorts lane)

private theorem readId_runs (lane : Bool) (s : Stacks Port) (bs rest : List Bool)
    (hi : s metadata = Evaluator.InputBank.fieldBits bs ++ rest)
    (hz : s (.post lane SitePost.addressPort) = []) :
    (readId lane).Runs (3*bs.length+1) s
      (Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) bs) := by
  apply (FiniteRoutine.ofRoutine (Evaluator.InputBank.readField ())).runs_onPorts_framed (tagged_inj lane)
    (Evaluator.InputBank.readField_runs () bs rest (fun _ => []))
  · rintro (_ | ⟨⟩) <;> assumption
  · rintro (_ | ⟨⟩) <;> simp [taggedPorts, Evaluator.InputBank.frame]
  · intro p hp
    have h₁ : p ≠ metadata := fun e => hp none e.symm
    have h₂ : p ≠ .post lane SitePost.addressPort := fun e => hp (some ()) e.symm
    simp [h₁,h₂]

private def marks (src dst : Port) : ℕ → FiniteRoutine Port
  | 0 => .ret
  | k+1 => (WordCopy.mapWord tmp dst (fun _ => true) src).followedBy (marks src dst k)

private theorem marks_run (src dst : Port) (k : ℕ) (s : Stacks Port) (hne : src ≠ dst)
    (h₁ : src ≠ tmp) (h₂ : tmp ≠ dst) (ht : s tmp = []) :
    (marks src dst k).Runs (k*(5*(s src).length+2)+1) s
      (Function.update s dst (List.replicate (k*(s src).length) true ++ s dst)) := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.zero_mul,Nat.zero_add,List.replicate_zero,List.nil_append,Function.update_eq_self]
    exact Routine.runs_ret s
  | succ k ih =>
    let L := (s src).length
    let mid := Function.update s dst (List.replicate L true ++ s dst)
    have run := WordCopy.mapWord_run tmp dst (fun _ => true) h₁ hne h₂ s ht
    simp only [List.map_const',List.reverse_replicate] at run
    have rest := ih mid (by simpa [mid,Function.update_of_ne h₂] using ht)
    have hsrc : mid src = s src := Function.update_of_ne hne ..
    rw [hsrc] at rest
    change (marks src dst (k+1)).Runs ((k+1)*(5*L+2)+1) s
      (Function.update s dst (List.replicate ((k+1)*L) true ++ s dst))
    rw [show (k+1)*(5*L+2)+1 = (5*L+2)+(k*(5*L+2)+1) by ring,Nat.succ_mul k L,List.replicate_add]
    simpa only [marks,mid,Function.update_self,Function.update_idem,List.append_assoc] using run.followedBy rest

private def block (lane : Bool) : FiniteRoutine Port :=
  if lane then WordCopy.mapWord tmp (.post lane SitePost.blockPort) (fun _ => false) closedBlock
  else SuccessorFields.prependCopy closedBlock (.post lane SitePost.blockPort) tmp

/-- Canonical bytes of the real or padded virtual array. -/
def blockContents (lane : Bool) (real : List Bool) : List Bool :=
  if lane then List.replicate real.length false else real

private theorem block_run (lane : Bool) (s : Stacks Port) (ht : s tmp = [])
    (hb : s (.post lane SitePost.blockPort) = []) :
    (block lane).Runs (5*(s closedBlock).length+2) s
      (Function.update s (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))) := by
  cases lane
  · simpa only [block,blockContents,Bool.false_eq_true,ite_false,hb,List.append_nil] using
      SuccessorFields.prependCopy_runs closedBlock (.post false SitePost.blockPort) tmp
        (by decide) (by decide) (by decide) s ht
  · exact WordCopy.zero_template tmp (.post true SitePost.blockPort) (by decide : closedBlock ≠ tmp)
      (by decide) (by decide) s ht hb

/-- A fixed virtual-site setup, starting at the tagged index. All sizes are read from
actual stack lengths rather than embedded in the finite control. -/
def geometry (lane : Bool) : FiniteRoutine Port :=
  ((((readId lane).followedBy (marks widthSource (.post lane SitePost.widthPort) 1)).followedBy
    (marks (.post lane SitePost.addressPort) (.post lane SitePost.addressWidthPort) 1)).followedBy
      (marks bucket (.post lane SitePost.slotsPort) 4)).followedBy (block lane)

/-- Exact time of the public setup and record-block staging. -/
def geometryTime (d w H bytes : ℕ) := 8*d + 5*w + 20*H + 5*bytes + 18

/-- Bank after staging the index, geometry tallies and real or empty physical record block. -/
def installed {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (rest : List Bool) (s : Stacks Port) :
    Stacks Port :=
  let a := Function.update (Function.update s metadata rest) (.post lane SitePost.addressPort) (wordBits v)
  let b := Function.update a (.post lane SitePost.widthPort) (List.replicate w true)
  let c := Function.update b (.post lane SitePost.addressWidthPort) (List.replicate d true)
  let f := Function.update c (.post lane SitePost.slotsPort) (List.replicate (4*H) true)
  Function.update f (.post lane SitePost.blockPort) (blockContents lane (s closedBlock))

/-- All of the sorter's initially vacant stacks are actually prepared from the parsed
public fields and the emitted physical block. -/
theorem geometry_runs {d : ℕ} (lane : Bool) (w H : ℕ) (v : Word d) (s : Stacks Port)
    (rest : List Bool) (hi : s metadata = Evaluator.InputBank.fieldBits (wordBits v) ++ rest)
    (hw : (s widthSource).length = w) (hH : (s bucket).length = H) (ht : s tmp = [])
    (hz : ∀ p, s (.post lane p) = []) :
    (geometry lane).Runs (geometryTime d w H (s closedBlock).length) s (installed lane w H v rest s) := by
  let addr := Port.post lane SitePost.addressPort
  let wid := Port.post lane SitePost.widthPort
  let dw := Port.post lane SitePost.addressWidthPort
  let slots := Port.post lane SitePost.slotsPort
  let x := Function.update (Function.update s metadata rest) addr (wordBits v)
  let y := Function.update x wid (List.replicate w true)
  let z := Function.update y dw (List.replicate d true)
  let u := Function.update z slots (List.replicate (4*H) true)
  have idRun := readId_runs lane s (wordBits v) rest hi (hz _)
  rw [length_wordBits] at idRun
  have widthRun := marks_run widthSource wid 1 x (by simp [wid]) (by decide) (by simp [wid]) (by simpa [x,addr] using ht)
  have adrRun := marks_run addr dw 1 y (by simp [addr,dw,SitePost.addressPort,SitePost.addressWidthPort])
    (by simp [addr]) (by simp [dw]) (by simpa [y,x,wid,addr] using ht)
  have slotRun := marks_run bucket slots 4 z (by simp [slots]) (by decide) (by simp [slots])
    (by simpa [z,y,x,wid,dw,addr] using ht)
  have blockRun := block_run lane u (by simpa [u,z,y,x,slots,dw,wid,addr] using ht)
    (by cases lane <;> exact hz _)
  have wx : x widthSource = s widthSource := rfl
  have wy : x wid = [] := by cases lane <;> exact hz _
  have ay : y addr = wordBits v := by cases lane <;> rfl
  have dy : y dw = [] := by cases lane <;> exact hz _
  have bz : z bucket = s bucket := rfl
  have sz : z slots = [] := by cases lane <;> exact hz _
  have bu : u closedBlock = s closedBlock := rfl
  rw [wx,hw,wy,one_mul,List.append_nil,one_mul] at widthRun
  rw [ay,length_wordBits,dy,one_mul,List.append_nil,one_mul] at adrRun
  rw [bz,hH,sz,List.append_nil] at slotRun
  rw [bu] at blockRun
  have total := (((idRun.followedBy widthRun).followedBy adrRun).followedBy slotRun).followedBy blockRun
  convert total using 1 <;> first | rfl | (unfold geometryTime; omega)

end TeamTapeInputRoute

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteLoop

/-! # The physical signed processor instruction loop

A successful clocked dispatch runs its typed callback, clears the previous probe
timestamp, and fetches its successor. The accumulated sign lives entirely in
finite control. Private rejects contribute zero and return to the outer loop.
A terminal block exposes its actual live or accepted state for handoff checking.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Loop

open VPVNP RAMTape BurstRAM TeamPrivateFragment TeamSiteChoices

variable {Q Γ : Type} {p r k a m g w : ℕ}

/-- The accepting sign multiplies in finite control, including absorbing zero. -/
def times : Option Bool → Option Bool → Option Bool
  | some b, some c => some (b ^^ c)
  | _, _ => none

/-- The stored sign represents the product of the signed integer path factors. -/
theorem value_times (b c : Option Bool) :
    (TeamPrivateCall.sign (times b c)).value = (TeamPrivateCall.sign b).value*(TeamPrivateCall.sign c).value := by
  rcases b with _ | (_ | _) <;> rcases c with _ | (_ | _) <;> decide

/-- Actual port map for the private burst, using the live clock stamp and the
same record buffer as an ordinary load or store. -/
def burstPort {d : ℕ} : TeamBurstCallbackSetup.Port r → Port r k d
  | .reg i => isa (.reg i)
  | .stamp => .clock .stamp
  | .maxBurst => .clock .maxBurst
  | .step q => .burst q
  | .guard q => .guard q
  | .high => .high

/-- The installed burst fragment preserves the distinct locations of all its operands. -/
theorem burstPort_injective {d : ℕ} : Function.Injective (burstPort (r := r) (k := k) (d := d)) := by
  intro i j h; cases i <;> cases j <;> simp_all [burstPort]

/-- Fixed control of the outer instruction loop. Each callback carries the program
continuation that it will resume, independent of the RAM word size. -/
inductive Label (P : TeamOpcode.Program p r k a) (Q : Type) (m g : ℕ) where
  | clock (sign : Option Bool) (q : TeamLocalClock.Loop.Label P)
  | memory (sign : Option Bool) (pc : Fin p) (op : TeamMemoryCallback.Op r) (q : TeamMemoryCallback.Label k op)
  | burst (sign : Option Bool) (routine : Fin a) (addr len : Fin r) (pc : Fin p) (q : TeamBurstCallback.State addr len)
  | privateCall (sign : Option Bool) (routine : Fin a) (pc : Fin p) (q : TeamPrivateCompiler.Control Q m g)
  | reset (sign : Option Bool) (pc : Fin p) (q : (SliceArithmetic.CallClear.clear
      (Port.clock .stamp : Port r k (m*g))).State)
  | close (sign : Option Bool) (live : Option (Fin p))
  | reject

noncomputable instance (P : TeamOpcode.Program p r k a) [Fintype Q] : Fintype (Label P Q m g) := derive_fintype% _

private abbrev clearStamp := SliceArithmetic.CallClear.clear (Port.clock .stamp : Port r k (m*g))

/-- Resume the next instruction after clearing the temporary first-probe timestamp. -/
def resume {P : TeamOpcode.Program p r k a} (sign : Option Bool) (pc : Fin p) : Label P Q m g :=
  .reset sign pc clearStamp.body.entry

private def callback {P : TeamOpcode.Program p r k a} (sg : Option Bool) :
    TeamOpcode.Exit p r a → StackOp (Port r k (m*g)) (Label P Q m g)
  | .sign b next => .goto (resume (times sg (some b)) next)
  | .call j addr len next => .goto (.burst sg j addr len next (TeamBurstCallback.start addr len))
  | .native (.next pc) => .goto (resume sg pc)
  | .native (.choose yes no) => .choose (resume sg no) (resume sg yes)
  | .native (.read dst addr pc) => .goto (.memory sg pc (.load dst addr) (TeamMemoryCallback.entry _))
  | .native (.write addr src pc) => .goto (.memory sg pc (.store addr src) (TeamMemoryCallback.entry _))
  | .native .accept => .goto (.close sg none)
  | .native .reject | .native (.returnState _) => .goto .reject

/-- One fixed finite signed validator for arbitrary admitted opcodes and native private
subroutines. Its internal clock and memory instructions operate on the same named stacks. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) :
    StackCode (Port r k (m*g)) (Label P Q m g)
  | .clock sg (.exit out) => match out with
    | .accepted => .goto (.close sg none)
    | .handoff pc => .goto (.close sg (some pc))
    | .reject => .goto .reject
    | .callback out => callback sg out
  | .clock sg q => (TeamLocalClock.Loop.rows P q).rename Port.clock (.clock sg)
  | .memory sg pc _ .done => .goto (resume sg pc)
  | .memory sg pc op q => (TeamMemoryCallback.code op q).rename TeamSite.memory (.memory sg pc op)
  | .burst sg j addr len pc q => TeamBurstCallback.rows addr len burstPort (.burst sg j addr len pc)
      (.privateCall sg j pc (.load .start)) q
  | .privateCall sg _ pc (.result out) => .goto (resume (times sg out) pc)
  | .privateCall sg j pc q => ((lib j).rows q).rename id (.privateCall sg j pc)
  | .reset sg pc q => (clearStamp.body.code q).rename id (fun next => next.elim (.clock sg (.enter pc)) (.reset sg pc))
  | .close sg _ => .halt sg.isSome
  | .reject => .halt false

/-- The terminal sign accompanies the real close label, including when the block hands
a live PC to a successor. -/
def negative {P : TeamOpcode.Program p r k a} : Label P Q m g → Bool
  | .close (some true) _ => true
  | _ => false

/-- The outer loop performs the complete guarded opcode preparation before consuming
any branch bit or modifying any record. -/
theorem clock_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (block left elapsed max : Word w)
    (safe : elapsed.val+left.val < 2^w) (base : Stacks (Port r k (m*g)))
    (hc : base ∘ Port.clock = TeamLocalClock.bank pub s block left elapsed max) (bits : List Bool) :
    let x := TeamLocalClock.Loop.result P pub s block left elapsed max
    ∃ n ≤ 1050*(w+1)^2, StackRuns (replay (code P lib)) n (.clock sg (.enter s.pc),bits) base
      (.clock sg (.exit x.1),bits) (installStacks Port.clock base x.2) := by
  intro x
  obtain ⟨n,hn,run⟩ := TeamLocalClock.Loop.step P pub s block left elapsed max safe
  have lift := run.lift Port.clock (fun _ _ he => Port.clock.inj he) (Label.clock sg) base
    (target := code P lib) (by intro q h; cases q <;> first | rfl | simp [TeamLocalClock.Loop.rows] at h)
  have he := installStacks_eq (fun _ _ he => Port.clock.inj he) base
    (TeamLocalClock.bank pub s block left elapsed max) (congrFun hc)
  exact ⟨n,hn,by simpa only [he] using replay_segment lift bits⟩

/-- Every successful callback clears its timestamp in exactly one stack pop per
remaining bit plus the final empty pop. The continuation receives all suffix choices. -/
theorem reset_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (s : Stacks (Port r k (m*g))) (bits : List Bool) :
    StackRuns (replay (code P lib)) ((s (.clock .stamp)).length+1) (resume sg pc,bits) s
      (.clock sg (.enter pc),bits) (Function.update s (.clock .stamp) []) :=
  replay_segment (TeamLink.routine_id (SliceArithmetic.CallClear.clear_runs _ s) (code P lib)
    (.reset sg pc) (.clock sg (.enter pc)) (fun _ => rfl)) bits

/-- Each binary RAM branch is realized by one literal binary row with the source's
false/true ordering, even when both branch PCs coincide. -/
theorem choose_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (yes no : Fin p) (b : Bool) (rest : List Bool) (s : Stacks (Port r k (m*g))) :
    StackRuns (replay (code P lib)) 1 (.clock sg (.exit (.callback (.native (.choose yes no)))),b::rest) s
      (resume sg (if b then yes else no),rest) s := by
  cases b <;> exact .cons (.goto rfl) (.nil ..)

end TeamSite.Loop

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAHeader

/-!
# Reading the common branch and checking physical relay bits

Each team checks its incident prefix words, each occupied relay position,
and every padding bit directly in its own input segment. The reference
partner is team zero except at team zero, which uses team one. The canonical
unit branch is encoded by zero and the evaluation branch by one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Load the common physical sizes and verify the positive divisor, available
reference partner, and nonempty prefix. -/
def headerSetup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 14 2,
  readFrame 2 62 63 0, readFrame 3 62 63 1, readFrame 4 62 63 4,
  readFrame 5 62 63 2, readFrame 6 62 63 5, readFrame 9 62 63 25,
  requireLt 14 3, requireLt 2 3, requireLt 0 4, requireLt 0 5, requireLt 0 6,
  .binary .mul 7 4 5, .ifLt 7 6 .reject .nop,
  .ifEq 2 0 (.copy 8 1) (.copy 8 0)]

/-- Read one physical block word using the partner and flat position registers. -/
def readPhysical (partner position dst : Reg) : Code :=
  .block [.copy 30 partner, .copy 31 position, physicalAddress, .load dst 48]

/-- Range-check and save a reference bit, then increment the bit cursor. -/
def saveHeaderBit : Code := .block [
  requireLt 12 14, .binary .add 13 9 10, .store 13 12, .binary .add 10 10 1]

/-- One iteration copying the common header, including its bit-range check. -/
def copyHeaderBit : Code := .seq (readPhysical 8 10 12) saveHeaderBit
/-- Copy the reference block's common header bit by bit into contiguous memory.
The live word is checked to encode a bit at every position. -/
def copyHeader : Code := .block [
  .copy 10 0, .whileLt 10 6 copyHeaderBit]

/-- Load the reference copy, compare the two bits, and advance the cursor. -/
def compareSavedBit : Code := .block [
  .binary .add 13 9 10, .load 15 13, requireEq 12 15, .binary .add 10 10 1]

/-- One equality test against a previously stored reference bit. -/
def compareHeaderBit : Code := .seq (readPhysical 11 10 12) compareSavedBit
/-- Process a complete incident prefix, skipping the absent self block. -/
def compareHeaderPartner : Code := .block [
  .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 6 compareHeaderBit]),
  .binary .add 11 11 1]

/-- Compare every other incident prefix against the reference copy. A
disagreement rejects before any evaluation instruction runs. -/
def compareHeaders : Code := .block [
  .copy 11 0, .whileLt 11 3 compareHeaderPartner]

/-- Obtain one common header before branching. -/
def readBroadcast : Code := .block [headerSetup, copyHeader, compareHeaders]

/-- Check all positions of the team's physical input blocks against zero on
the unit branch. There are no branch guesses or private macro calls. -/
def unitLinks : Code := .block [
  headerSetup, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [.copy 10 0, .whileLt 10 7 (.block [
      .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0, .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

/-- At a relay, compare the endpoint legs using their two actual addresses,
one check per occupied local quotient. Registers 21 and 23 are the endpoints,
22 is the current team (relay), and 28 is the count for this ordered list. -/
def compareRelayPositions : Code := .block [
  .copy 16 0, .whileLt 16 28 (.block [
    .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
    .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
    requireEq 17 14, requireLt 17 2, .binary .add 16 16 1])]

/-- Scan the sparse endpoint-pair table and expand only local relay positions.
A pair in which this team is an endpoint has scheduled length zero. -/
def checkRelays : Code := .block [
  tableSetup, readFrame 22 62 63 0, .copy 21 0,
  .whileLt 21 3 (.block [
    .binary .add 23 21 1, .whileLt 23 3 (.block [
      scheduledLengthWord, compareRelayPositions, .binary .add 23 23 1]),
    .binary .add 21 21 1])]

/-- Validate the sum of the header and both direction widths, then check all
unused physical positions to the end of each incident block. -/
def checkPadding : Code := .block [
  headerSetup, readFrame 19 62 63 18, .copy 11 0, .whileLt 11 3 (.block [
    .ifEq 11 2 .nop (.block [
      pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
      .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
      .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop,
      .whileLt 10 7 (.block [
        .copy 30 11, .copy 31 10, physicalAddress, .load 12 48, requireEq 12 0,
        .binary .add 10 10 1])]),
    .binary .add 11 11 1])]

namespace CellDispatch

/-- Load the team number and the base and length of the cell directory. -/
def setup : Code := .block [
  .constant 0 0, .constant 1 1, .constant 2 3, readFrame 3 62 63 0,
  readFrame 4 62 63 14, readFrame 5 62 63 15, .copy 6 0]

/-- Compute the next row address and read its owner. -/
def readOwner : Code := .block [.binary .mul 7 6 2, .binary .add 7 7 4, .load 8 7]

/-- Read the base and the length of the argument interval. -/
def readArgs : Code := .block [.binary .add 7 7 1, .load 9 7, .binary .add 7 7 1, .load 10 7]

/-- Advance one directory row. -/
def increment : Code := .binary .add 6 6 1

/-- Conditional private call for the row followed by the common cursor advance. -/
def body : Code := .seq readOwner (.seq
  (.ifEq 3 8 (.seq readArgs (.call 0 9 10)) .nop) increment)

end CellDispatch

/-- Visit the word-level public cell-call directory. Each row is (owner,
argument address, argument length), and only its assigned owner calls
private routine zero on that contiguous word interval. -/
def callOwnedCells : Code := .seq CellDispatch.setup (.whileLt 6 5 CellDispatch.body)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAddressProof

/-! # The addressed word returned by each routing fragment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Natural value stored at a field of the physically addressed input frame. -/
def frameField (pub : Arg → ℕ) (mem : ℕ → ℕ) (i : ℕ) : ℕ := mem (pub 0 + i)

private theorem readFrameNat {d a b : Reg} (ha : a ≠ b) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d a b f).evalNat pub mem s =
      Function.update (Function.update (Function.update s b f.val) a (pub 0 + f.val)) d
        (frameField pub mem f.val) := by
  simp [readFrame, Code.block, Code.evalNat, addressOp, frameField, Function.update_comm ha,
    ha]

/-- The evaluator scratch registers 62 and 63 hold the frame address and field offset. -/
theorem readFrameFixed (d : Reg) (f : Word 8) (pub : Arg → ℕ)
    (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).evalNat pub mem s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (pub 0 + f.val)) d
        (frameField pub mem f.val) :=
  readFrameNat (by decide) f pub mem s

/-- Symbolic calculation at the output of the physical-address fragment. -/
theorem physicalAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    physicalAddress.evalNat pub mem s 48 =
      physicalBitAddress (frameField pub mem 0) (frameField pub mem 1)
        (frameField pub mem 3) (frameField pub mem 4) (s 30) (s 31) := by
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, readFrameFixed, Code.evalNat,
      addressOp, physicalBitAddress, side, Nat.mul_comm, Nat.add_comm]

/-- Address of the beginning of the interval in the row-major triple table. -/
def tripleIndex (base teams a b c : ℕ) : ℕ := ((a*teams+b)*teams+c)+base

/-- Address of an ordered block total in the row-major pair table. -/
def pairIndex (base teams a b : ℕ) : ℕ := (a*teams+b)+base

/-- Position within the concatenated partner block of a bit with local quotient
`q`. The first positions are the common broadcast. The reverse-oriented data
follow the whole forward-oriented leg. -/
def legPosition (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let R := frameField pub mem 1
  let front := mem (tripleIndex (frameField pub mem 17) R endpoint relay other)
  let total := mem (pairIndex (frameField pub mem 18) R relay endpoint)
  (front + q + frameField pub mem 5) + (if relay < endpoint then total else 0)

/-- Address calculated at either end of an oriented physical leg. -/
def routedAddress (pub : Arg → ℕ) (mem : ℕ → ℕ) (endpoint relay other q : ℕ) : ℕ :=
  let team := frameField pub mem 0
  physicalBitAddress team (frameField pub mem 1) (frameField pub mem 3) (frameField pub mem 4)
    (if team = endpoint then relay else endpoint) (legPosition pub mem endpoint relay other q)

/-- The table address uses the true triple-prefix and oriented total read from
memory and then the physical layout at the calling end of the link. -/
theorem legAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    legAddress.evalNat pub mem s 48 = routedAddress pub mem (s 32) (s 33) (s 34) (s 35) := by
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameFixed, Code.evalNat,
      physicalAddress_evalNat, pairAddress, tripleAddress, addressOp, routedAddress, legPosition,
      pairIndex, tripleIndex, reverse, localEnd]

/-- The ordinal is assigned cyclically among the `R-2` relays after skipping the
two ends, in increasing order. -/
def endpointRelay (R first other j : ℕ) : ℕ :=
  Routing.skip (max first other) (Routing.skip (min first other) (j % (R-2)))

/-- The endpoint code chooses the scheduled relay and passes the quotient, with
both skipped endpoint numbers interpreted in increasing order. -/
theorem endpointAddress_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    endpointAddress.evalNat pub mem s 48 =
      routedAddress pub mem (frameField pub mem 0)
        (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31))
        (s 30) (s 31 / (frameField pub mem 1 - 2)) := by
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_left side.le, max_eq_right side.le,
        Routing.skip, side, first, second]
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameFixed, Code.evalNat,
        legAddress_evalNat, skipRegister, addressOp, endpointRelay, min_eq_right (le_of_not_gt side),
        max_eq_left (le_of_not_gt side), Routing.skip, side, first, second]

/-- The numeric endpoint calculation agrees with the order embedding of the
entire allowed relay pool. -/
theorem endpointRelay_eq {R : ℕ} (hR : 2 < R) {u other : Fin R} (h : u ≠ other) (j : ℕ) :
    endpointRelay R u other j = (Routing.relay hR h j).val := (Routing.relay_formula hR h j).symm

/-- The shared offset tables occupy the frame-designated regions and contain the
natural prefix and total of every list. -/
structure AddressTables {R : ℕ} (hR : 2 < R) (width : Fin R → Fin R → ℕ)
    (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Team count as read from frame field one. -/
  teams : frameField pub mem 1 = R
  /-- Row-major triple entries contain the prefix of the opposite endpoint. -/
  front (u v y : Fin R) :
    mem (tripleIndex (frameField pub mem 17) R u v y) = Routing.baseOffset width u v y
  /-- Row-major ordered-pair entries contain the complete oriented leg length. -/
  total (u v : Fin R) : mem (pairIndex (frameField pub mem 18) R u v) = Routing.legLoad hR width u v

/-- The physical position of a scheduled bit is its ordinal in the leg bijection,
following the header and the earlier orientation of the same block. -/
theorem AddressTables.legPosition_eq {R : ℕ} {hR : 2 < R} {width : Fin R → Fin R → ℕ}
    {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : AddressTables hR width pub mem) {u v : Fin R}
    (bit : Routing.Hop hR width u v) :
    legPosition pub mem u v bit.1 (bit.2.val / (R-2)) =
      (Routing.legEquiv hR width u v bit).val + frameField pub mem 5 +
      (if v < u then Routing.legLoad hR width v u else 0) := by
  simp only [legPosition, h.teams, h.front, h.total, Routing.lookup_address]
  rfl

variable {w : ℕ}

/-- A genuine read-only returned path, including the charged ticks, protected
registers and the native accepting execution of the assembled word table. -/
def AddressRun (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (c : Code) (result : ℕ) : Prop :=
  ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ c.slots ∧ (t 48).val = result ∧
    (∀ i : Reg, i.val < 30 → t i = s i) ∧
    TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m (es.map TeamRAM.Event.choices) = some es

private theorem addressRun_of_eval {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {m : Memory w} {s : Bank w} {c : Code} {result : ℕ}
    (safe : c.safeReadOnly w (readings pub) (readings m) (readings s)) (hc : c.protects 30 = true)
    (value : c.evalNat (readings pub) (readings m) (readings s) 48 = result) :
    AddressRun pub macros m s c result := by
  obtain ⟨es,t,run,cost,agree⟩ := c.runReadOnly pub macros m s safe
  exact ⟨es,t,run,cost,(congrFun agree 48).trans value,
    fun i hi => Fin.ext ((congrFun agree i).trans (c.evalNat_protected _ _ _ hc i hi)),run.execute⟩

/-- Native physical address computation returns the literal–exterior–pin layout address. -/
theorem physicalAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : physicalAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s physicalAddress
      (physicalBitAddress (field 0) (field 1) (field 3) (field 4) (s 30).val (s 31).val) :=
  addressRun_of_eval safe (by decide) (physicalAddress_evalNat ..)

/-- Native leg address computation uses the two physical schedule tables. -/
theorem legAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : legAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    AddressRun pub macros m s legAddress
      (routedAddress (readings pub) (readings m) (s 32).val (s 33).val (s 34).val (s 35).val) :=
  addressRun_of_eval safe (by decide) (legAddress_evalNat ..)

/-- Native endpoint address computation places the demand bit on its round-robin leg. -/
theorem endpointAddress_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (s : Bank w) (safe : endpointAddress.safeReadOnly w (readings pub) (readings m) (readings s)) :
    let field := frameField (readings pub) (readings m)
    AddressRun pub macros m s endpointAddress
      (routedAddress (readings pub) (readings m) (field 0)
        (endpointRelay (field 1) (field 0) (s 30).val (s 31).val) (s 30).val ((s 31).val / (field 1 - 2))) :=
  addressRun_of_eval safe (by decide) (endpointAddress_evalNat ..)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISABoot

/-!
# Initializing the evaluator's shared-memory frame

Initially only the prescribed literal, exterior and pin words occupy RAM.
Public operand zero names the scratch frame. The remaining 31 public words
are read from the pinned processor parameters and stored by actual RAM
instructions. Fields counting dynamic records can initially be zero and are
written by the descriptor stages after reconstruction from the common header.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Install one public operand at the corresponding scratch-frame index. -/
def bootStep (i : Fin 31) : Code := .block [
  .publicWord 59 ⟨i.val + 1, by omega⟩, .constant 63 (Fin.ofNat _ i.val),
  .binary .add 62 60 63, .store 62 59]

/-- The initializer is a statically unrolled sequence of genuine stores. -/
def bootRows : (n : ℕ) → n ≤ 31 → Code
  | 0, _ => .nop
  | n+1, h => .seq (bootRows n (by omega)) (bootStep ⟨n, by omega⟩)

/-- Copy the finite parameter tuple into previously uninitialized shared RAM. -/
def bootFrame : Code := .seq (.publicWord 60 0) (bootRows 31 le_rfl)

/-- The initialization image at an intermediate program boundary. -/
def bootMemory {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (count addr : ℕ) : Word w :=
  if h : (pub 0).val ≤ addr ∧ addr - (pub 0).val < count ∧ addr - (pub 0).val < 31 then
    pub ⟨addr - (pub 0).val + 1, by omega⟩
  else initial addr

private theorem bootMemory_zero {w : ℕ} (pub : Arg → Word w) (initial : Memory w) :
    bootMemory pub initial 0 = initial := by funext a; simp [bootMemory]

private theorem bootMemory_succ {w : ℕ} (pub : Arg → Word w) (initial : Memory w) (i : Fin 31) :
    Function.update (bootMemory pub initial i.val) ((pub 0).val + i.val)
      (pub ⟨i.val + 1, by omega⟩) = bootMemory pub initial (i.val+1) := by
  funext a
  by_cases ha : a = (pub 0).val+i.val
  · subst a
    simp [bootMemory, i.isLt]
  · rw [Function.update_of_ne ha]
    unfold bootMemory
    split_ifs with h₁ h₂ <;> first | rfl | omega

private theorem bootStep_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (i : Fin 31) (hs : s 60 = pub 0)
    (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros (bootStep i) s m es t
      (Function.update m ((pub 0).val+i.val) (pub ⟨i.val+1, by omega⟩)) ∧
      t 60 = pub 0 ∧ traceCost es = 4 := by
  let r₁ : Bank w := Function.update s 59 (pub ⟨i.val+1, by omega⟩)
  let imm : Word 8 := Fin.ofNat _ i.val
  let v : Word w := Fin.ofNat _ imm.val
  let r₂ : Bank w := Function.update r₁ 63 v
  let r₃ : Bank w := Function.update r₂ 62 (BinaryOp.add.eval (r₂ 60) (r₂ 63))
  have a : Runs pub macros (.publicWord 59 ⟨i.val+1,by omega⟩) s m [tick w] r₁ m :=
    Runs.localStep m rfl rfl
  have b : Runs pub macros (.constant 63 imm) r₁ m [tick w] r₂ m := Runs.localStep m rfl rfl
  have c : Runs pub macros (.binary .add 62 60 63) r₂ m [tick w] r₃ m := Runs.localStep m rfl rfl
  have d := Runs.store pub macros 62 59 r₃ m
  have addr : (r₃ 62).val = (pub 0).val + i.val := by
    have hi := i.isLt
    simp only [r₃, Function.update_self, BinaryOp.eval, r₂, Function.update_of_ne (by decide : (60:Reg) ≠ 63),
      r₁, Function.update_of_ne (by decide : (60:Reg) ≠ 59), hs, Fin.val_add,
      v, imm, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega : i.val < 2^8),
      Nat.mod_eq_of_lt (by omega : i.val < 2^w), Nat.mod_eq_of_lt (by omega : (pub 0).val+i.val < 2^w)]
  have val : r₃ 59 = pub ⟨i.val+1,by omega⟩ := by simp [r₃,r₂,r₁,Function.update]
  have final := a.seq (b.seq (c.seq d))
  rw [addr, val] at final
  refine ⟨_,r₃,final,?_,?_⟩
  · simp [r₃,r₂,r₁,Function.update,hs]
  · rfl

private theorem bootRows_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hs : s 60 = pub 0) (fits : (pub 0).val+31 ≤ 2^w)
    (n : ℕ) (hn : n ≤ 31) :
    ∃ es t, Runs pub macros (bootRows n hn) s m es t (bootMemory pub m n) ∧
      t 60 = pub 0 ∧ traceCost es = 1+4*n := by
  induction n with
  | zero =>
    rw [bootMemory_zero]
    exact ⟨_,s,Runs.localStep m rfl rfl,hs,rfl⟩
  | succ j ih =>
    obtain ⟨es,t,r,ht,he⟩ := ih (by omega)
    let i : Fin 31 := ⟨j,by omega⟩
    obtain ⟨fs,z,r',hz,hf⟩ := bootStep_run pub macros t (bootMemory pub m j) i ht fits
    rw [bootMemory_succ pub m i] at r'
    refine ⟨_,z,r.seq r',hz,?_⟩
    change VPVNP.RAMBuckets.cost _ (es++fs) = _
    rw [VPVNP.RAMBuckets.cost_append]
    change traceCost es + traceCost fs = _
    omega

/-- On true shared memory the fixed initializer writes exactly the declared
31 words, preserves every outside address, and uses 126 logical ticks. -/
theorem bootFrame_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (fits : (pub 0).val+31 ≤ 2^w) :
    ∃ es t, Runs pub macros bootFrame s m es t (bootMemory pub m 31) ∧ traceCost es = 126 := by
  let t := Function.update s 60 (pub 0)
  have first : Runs pub macros (.publicWord 60 0) s m [tick w] t m := Runs.localStep m rfl rfl
  obtain ⟨es,z,next,_,hcost⟩ := bootRows_run pub macros t m (Function.update_self ..) fits 31 le_rfl
  refine ⟨_,z,first.seq next,?_⟩
  change 1 + traceCost es = 126
  omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableState

/-! # Straight-line natural semantics for the scheduling table

The scheduler writes memory in its loop bodies. The pair of register and memory
functions here records the result of every store. The guard for each arithmetic
instruction checks its actual operands before using the unsigned word operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Unbounded natural readings of a register bank and its addressed shared memory. -/
structure NatState where
  /-- All 64 register values. -/
  reg : Reg → ℕ
  /-- Value at each shared-memory address. -/
  mem : ℕ → ℕ

/-- Read the physical words into the natural state. -/
def NatState.ofWords {w : ℕ} (s : Bank w) (m : Memory w) : NatState :=
  ⟨readings s, readings m⟩

/-- Natural state returned by a straight-line block with conditional branches and stores. -/
def Code.fixedEval (pub : Arg → ℕ) : Code → NatState → NatState
  | .seq a b, s => b.fixedEval pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedEval pub s else b.fixedEval pub s
  | .store a v, s => ⟨s.reg, Function.update s.mem (s.reg a) (s.reg v)⟩
  | c, s => ⟨c.evalNat pub s.mem s.reg, s.mem⟩

/-- Every register below the protected boundary survives all conditional paths, including
paths with writes to shared memory. -/
theorem Code.fixedEval_protected (c : Code) (pub : Arg → ℕ) (z : NatState) {lo : ℕ}
    (hc : c.protects lo = true) (j : Reg) (hj : j.val < lo) :
    (c.fixedEval pub z).reg j = z.reg j := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    exact (ihb _ hb).trans (iha z ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hc
    simp only [Code.fixedEval]
    split
    · exact iha _ ha
    · exact ihb _ hb
  | store => rfl
  | _ => exact Code.evalNat_protected _ pub z.mem z.reg hc j hj

/-- No rejection, overflow or unsupported instruction on the taken straight-line path. -/
def Code.fixedSafe (w : ℕ) (pub : Arg → ℕ) : Code → NatState → Prop
  | .seq a b, s => a.fixedSafe w pub s ∧ b.fixedSafe w pub (a.fixedEval pub s)
  | .ifLt x y a b, s => if s.reg x < s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .ifEq x y a b, s => if s.reg x = s.reg y then a.fixedSafe w pub s else b.fixedSafe w pub s
  | .store .., _ => True
  | c, s => c.safeReadOnly w pub s.mem s.reg

/-- Bounded native execution reaching a postcondition on the full physical state. -/
def BoundedRun {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (c : Code)
    (s : Bank w) (m : Memory w) (bound : ℕ) (post : NatState → Prop) : Prop :=
  ∃ es t mt, Runs pub macros c s m es t mt ∧ traceCost es ≤ bound ∧ post (.ofWords t mt)

private theorem ofWords_update_mem {w : ℕ} (s : Bank w) (m : Memory w) (a : ℕ) (v : Word w) :
    NatState.ofWords s (Function.update m a v) =
      ⟨readings s, Function.update (readings m) a v.val⟩ := by
  apply congrArg (NatState.mk (readings s))
  funext i
  by_cases h : i = a <;> simp [readings, h]

/-- Every safe straight-line path of the natural evaluator executes at word width
`w` with the exact final register and memory readings. -/
theorem Code.runFixed {w : ℕ} (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : c.fixedSafe w (readings pub) (.ofWords s m)) :
    BoundedRun pub macros c s m c.slots (· = c.fixedEval (readings pub) (.ofWords s m)) := by
  induction c generalizing s m with
  | seq a b iha ihb =>
    obtain ⟨es,t,mt,ra,ha,he⟩ := iha s m safe.1
    obtain ⟨fs,u,mu,rb,hb,hf⟩ := ihb t mt (he ▸ safe.2)
    refine ⟨_,u,mu,ra.seq rb,(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add ha hb),?_⟩
    simpa only [Code.fixedEval, ← he] using hf
  | ifLt x y a b iha ihb =>
    by_cases h : s x < s y
    · have h' : (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : ¬ (NatState.ofWords s m).reg x < (NatState.ofWords s m).reg y := h
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [Code.fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifLt (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | ifEq x y a b iha ihb =>
    by_cases h : s x = s y
    · have h' : (NatState.ofWords s m).reg x = (NatState.ofWords s m).reg y := congrArg Fin.val h
      obtain ⟨es,t,mt,r,hc,he⟩ := iha s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
    · have h' : (NatState.ofWords s m).reg x ≠ (NatState.ofWords s m).reg y := fun e => h (Fin.ext e)
      obtain ⟨es,t,mt,r,hc,he⟩ := ihb s m (by simpa [fixedSafe,h'] using safe)
      refine ⟨_,_,_,Runs.ifEq (by simpa [h] using r),?_,by simpa [fixedEval,h'] using he⟩
      change 1+traceCost es ≤ 1+a.slots+b.slots
      omega
  | store a v => exact ⟨_,_,_,Runs.store pub macros a v s m,le_rfl,ofWords_update_mem ..⟩
  | nop | constant | publicWord | copy | binary | load =>
    obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
    exact ⟨es,t,m,r,hc,congrArg (fun z => NatState.mk z (readings m)) he⟩
  | _ => exact safe.elim

/-- Sequencing bounded executions adds the two time allowances. -/
theorem BoundedRun.seq {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {a b : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (first : BoundedRun pub macros a s m v P)
    (next : ∀ u mu, P (.ofWords u mu) → BoundedRun pub macros b u mu t Q) :
    BoundedRun pub macros (.seq a b) s m (v+t) Q := by
  obtain ⟨es,u,mu,r,hr,hp⟩ := first
  obtain ⟨fs,z,mz,r',hr',hq⟩ := next u mu hp
  exact ⟨_,z,mz,r.seq r',(VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add hr hr'),hq⟩

/-- Weaken a postcondition or enlarge the allowed tick budget. -/
theorem BoundedRun.mono {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s : Bank w} {m : Memory w} {v t : ℕ} {P Q : NatState → Prop}
    (run : BoundedRun pub macros c s m v P) (hb : v ≤ t) (hq : ∀ z, P z → Q z) :
    BoundedRun pub macros c s m t Q := by
  obtain ⟨es,u,mu,r,hc,hp⟩ := run
  exact ⟨es,u,mu,r,hc.trans hb,hq _ hp⟩

/-- A native counted loop consumes one guard tick per iteration and one final guard tick.
The supplied invariant includes the actual counter and bound registers at every stage. -/
theorem run_counted_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (x y : Reg) (body : Code) (N cost : ℕ) (P : ℕ → NatState → Prop)
    (regs : ∀ i z, P i z → z.reg x = i ∧ z.reg y = N)
    (step : ∀ i < N, ∀ s m, P i (.ofWords s m) → BoundedRun pub macros body s m cost (P (i+1)))
    (i : ℕ) (hi : i ≤ N) (s : Bank w) (m : Memory w) (hp : P i (.ofWords s m)) :
    BoundedRun pub macros (.whileLt x y body) s m ((N-i)*(cost+1)+1) (P N) := by
  obtain ⟨hx,hy⟩ := regs i _ hp
  change (s x).val = i at hx
  change (s y).val = N at hy
  by_cases h : i = N
  · rw [h] at hp ⊢
    exact ⟨_,s,m,Runs.whileDone (show ¬ (s x).val < (s y).val by omega),by simp [traceCost,tick,
      VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],hp⟩
  · have hlt : i < N := by omega
    obtain ⟨es,u,mu,r,hc,hq⟩ := step i hlt s m hp
    obtain ⟨fs,z,mz,r',hc',hp'⟩ := run_counted_loop pub macros x y body N cost P regs step
      (i+1) hlt u mu hq
    refine ⟨_,z,mz,Runs.whileStep (show (s x).val < (s y).val by omega) r r',?_,hp'⟩
    change 1 + traceCost (es ++ fs) ≤ _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    have he : N-i = (N-(i+1))+1 := by omega
    rw [he, Nat.add_mul, one_mul]
    omega
termination_by N-i

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMScan

/-!
# Sequential scans of binary choices and shared gate records

The first scan consumes exactly one branch per private input bit. The second
scan is deterministic. Neither scans the exponential set of possible grid
points or uses a full pin as an address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP.BurstRAM RoutingISA
variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

/-- One complete structured execution with prescribed positive weight, binary
choices, clock and final memory. -/
def Exact (c : Code) (s : Bank w) (m : Memory w) (bs : List Bool) (k : ℕ)
    (z : Bank w) (mz : Memory w) : Prop :=
  ∃ es, Runs pub macros c s m es z mz ∧ TraceOK es bs k

variable {pub macros}

/-- Concatenation of positive-weight executions. -/
theorem Exact.seq {c d : Code} {s t z : Bank w} {m mt mz : Memory w} {bs cs : List Bool}
    {a b : ℕ} (h : Exact pub macros c s m bs a t mt)
    (j : Exact pub macros d t mt cs b z mz) :
    Exact pub macros (.seq c d) s m (bs++cs) (a+b) z mz := by
  obtain ⟨es,he,ke⟩ := h
  obtain ⟨fs,hf,kf⟩ := j
  exact ⟨es++fs,.seq he hf,ke.append kf⟩

/-- Sequentially store the guessed words at consecutive addresses. -/
def putBits (m : Memory w) (start : ℕ) : List Bool → Memory w
  | [] => m
  | b :: bs => putBits (Function.update m start (wordBit w b)) (start+1) bs

/-- Sequentially evaluate gate rows, assigning their fresh destinations. -/
def putRows (m : Memory w) (start : ℕ) : List Row → Memory w
  | [] => m
  | r :: rs => putRows (Function.update m start (r.value m)) (start+1) rs

/-- Advice records at the given start and all their source addresses fit. -/
def loadedRows (m : Memory w) (ip : ℕ) : List Row → Prop
  | [] => True
  | r :: rs => r.atAddress m ip ∧ r.left < 2^w ∧ r.right < 2^w ∧ loadedRows m (ip+3) rs

/-- Memory strictly below the first record is independent of all advice words. -/
theorem loadedRows_congr {m m' : Memory w} (ip : ℕ) (rs : List Row)
    (h : ∀ j ≥ ip, m' j = m j) (hs : loadedRows m ip rs) : loadedRows m' ip rs := by
  induction rs generalizing ip with
  | nil => trivial
  | cons r rs ih =>
    rcases hs with ⟨⟨h₀,h₁,h₂⟩, hl, hr, rest⟩
    exact ⟨⟨(h _ le_rfl).trans h₀, (h _ (by omega)).trans h₁, (h _ (by omega)).trans h₂⟩, hl, hr,
      ih _ (fun j hj => h _ (by omega)) rest⟩

variable (pub macros)

/-- The loop over private binary words has exactly one execution for the
specified choices, including its final guard test. -/
theorem guess_loop (d : Frame) (bs : List Bool) (s : Bank w) (m : Memory w) (i start : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start)
    (hn : i + bs.length = d.guesses) (hbound : d.guesses < 2^w)
    (hspace : start + bs.length < 2^w) :
    ∃ z, Exact pub macros (.whileLt 41 33 guessBody) s m bs (6 * bs.length + 1) z
      (putBits m start bs) ∧ d.stable z ∧ z 40 = word w (start+bs.length) := by
  induction bs generalizing s m i start with
  | nil =>
    have eq : i = d.guesses := by simpa using hn
    have endLoop : ¬s 41 < s 33 := by simp [hi,hs.1.2.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs, by simpa using hc⟩
  | cons b bs ih =>
    have hit : i < d.guesses := by simp at hn; omega
    have guard : s 41 < s 33 := by
      change (s 41).val < (s 33).val
      rw [hi,hs.1.2.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    let e := effect b s m guessBody
    obtain ⟨hs', hc', hi', hm', ht⟩ := guess_effect d s m b hs start i hc hi (by simp at hspace; omega)
    obtain ⟨z,⟨es,hr,he⟩,hstable,hcursor⟩ := ih e.bank e.mem (i+1) (start+1) hs' hi' hc'
      (by simp at hn; omega) (by simp at hspace; omega)
    have step := Runs.whileStep guard (guessBody_runs pub macros b s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable, ?_⟩
    · simpa only [putBits, ← hm'] using step
    · rw [show 6 * (b :: bs).length + 1 = 5 + (6*bs.length+1) + 1 by simp; omega]
      exact tr
    · simpa [Nat.add_assoc, Nat.add_comm 1] using hcursor

/-- The deterministic loop scans the actual three-word gate records.
Writes to the preceding valuation bank preserve the remaining advice. -/
theorem gate_loop (d : Frame) (rs : List Row) (s : Bank w) (m : Memory w) (i start ip : ℕ)
    (hs : d.stable s) (hi : s 41 = word w i) (hc : s 40 = word w start) (hp : s 42 = word w ip)
    (hn : i + rs.length = d.gates) (hbound : d.gates < 2^w)
    (hspace : start + rs.length ≤ ip) (hip : ip + 3 * rs.length < 2^w)
    (ha : loadedRows m ip rs) :
    ∃ z, Exact pub macros (.whileLt 41 32 gateBody) s m [] (14 * rs.length + 1) z
      (putRows m start rs) ∧ d.stable z := by
  induction rs generalizing s m i start ip with
  | nil =>
    have eq : i = d.gates := by simpa using hn
    have endLoop : ¬s 41 < s 32 := by simp [hi,hs.1.1,eq]
    exact ⟨s, ⟨[tick w], .whileDone endLoop, by simp [TraceOK,tick]⟩, hs⟩
  | cons r rs ih =>
    have hit : i < d.gates := by simp at hn; omega
    have guard : s 41 < s 32 := by
      change (s 41).val < (s 32).val
      rw [hi,hs.1.1,word_val _ _ (hit.trans hbound),word_val _ _ hbound]
      exact hit
    rcases ha with ⟨hrow, hl, hright, htail⟩
    let e := effect false s m gateBody
    obtain ⟨hs', hc', hi', hp', hm', ht⟩ := gate_effect d s m hs start i ip hc hi hp r hrow hl hright
      (by simp at hspace hip; omega) (by simp [Nat.mul_succ] at hip; omega)
    have ha' : loadedRows e.mem (ip+3) rs := by
      apply loadedRows_congr _ _ _ htail
      intro j hj
      rw [show e.mem = _ from hm', Function.update_of_ne (by simp at hspace; omega : j ≠ start)]
    obtain ⟨z,⟨es,hr,he⟩,hstable⟩ := ih e.bank e.mem (i+1) (start+1) (ip+3) hs' hi' hc' hp'
      (by simp at hn; omega) (by simp at hspace; omega) (by simp [Nat.mul_succ] at hip; omega) ha'
    have step := Runs.whileStep guard (gateBody_runs pub macros s m) hr
    have tr := (ht.append he).cons_tick
    refine ⟨z, ⟨tick w :: (e.trace ++ es), ?_, ?_⟩, hstable⟩
    · simpa only [putRows, ← hm'] using step
    · rw [show 14 * (r :: rs).length + 1 = 13 + (14*rs.length+1) + 1 by simp; omega]
      exact tr

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end
