module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0275
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0070

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedVertexRow

/-! # A full native directory of all vertices incident to one packet row

The candidate loop visits one strict unordered symbol row. On a selected
packet it validates the stored selector and appends the vertices at the
team's designated lower or upper group. The proof tracks the shared memory
after every counter, including skipped counter positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedVertex

open Cube Cube.Physical Cube.Physical.Owned Cube.Physical.VertexIndex VPVNP.BurstRAM
open RoutingISA.Owned

variable {n d blocks w : ℕ}

/-- Native vertex directory writer for a team endpoint of one strict row. -/
def vertexRow (n : ℕ) : Code := rowLoop (packetCandidate n) vertexCallback

private def At (orig : Reg → ℕ) (cursor : ℕ) (img : ℕ × (ℕ → ℕ)) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = orig j) ∧
  z.reg 7 = img.1 ∧ z.reg 18 = cursor ∧ z.mem = img.2

private theorem advanceAt {orig : Reg → ℕ} {k : ℕ} {img : ℕ × (ℕ → ℕ)} {z : NatState}
    (h : At orig k img z) : At orig (k+1) img (increment 18 z) := by
  obtain ⟨rest,out,cursor,mem⟩ := h
  refine ⟨fun j hj h7 h18 => (Function.update_of_ne h18 ..).trans (rest j hj h7 h18),?_,?_,mem⟩
  · simpa (config := {decide := true}) [increment] using out
  · simp [increment,cursor]

/-- The native row returns exactly for binary, in-range selectors on all its
physical packets. It outputs the full half-cube directory, preserving the
input bank, and advances by three words per emitted vertex. -/
theorem vertexRow_run (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (i : Fin (n+1)) (pair : Symbols d) (high : Bool) (base stride out width count : ℕ)
    (s : Bank w) (m : Memory w) (ready : packetReady (blocks := blocks) i pair stride base 0 (.ofWords s m))
    (group : readings s 3 = (if high then pair.val.2 else pair.val.1).val)
    (coord : readings s 4 = i.val) (dim : readings s 5 = n) (output : readings s 7 = out)
    (bits : readings s 8 = width) (choices : readings s 9 = count)
    (hs : 0 < stride) (word : width ≤ w) (widthFit : width ≤ stride)
    (bankRoom : base + (d*d)^(n+1)*2*blocks*stride ≤ out)
    (directoryRoom : out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w)
    (loopFit : packetTrials n d blocks < 2^w) (indices : 2^(n+1) ≤ 2^w) (small : 3 < 2^w) :
    TestRun pub macros (vertexRow n) s m
      ((∑ t : Fin (packetTrials n d blocks),
        (6*n+22 + if packetTrialValid t then 2+emitPacketCost n width else 1))+1)
      (∀ p : Packet n d blocks, p.1.1 i = pair →
        SelectorRead.Valid (readings m) (bankAt base stride p) width count) fun z =>
      z.mem = (rowImage (blocks := blocks) i pair high base stride width out (readings m) (packetTrials n d blocks)).2 ∧
      z.reg 7 = out+(2*blocks*(d.choose 2)^n)*(3*2^n) ∧
      z.reg 18 = packetTrials n d blocks ∧
      ∀ j : Reg, j.val < 24 → j ≠ 7 → j ≠ 18 → z.reg j = readings s j := by
  let N := packetTrials n d blocks
  let img := rowImage (blocks := blocks) i pair high base stride width out (readings m)
  let I k := At (readings s) k (img k)
  let addr (t : Fin N) := base + trialPacketIndex d ((d*d)^i.val) blocks pair.val.1.val pair.val.2.val t.val * stride
  let good (t : Fin N) := SelectorRead.Valid (readings m) (addr t) width count
  have outFit : out < 2^w := by omega
  have space (t : Fin N) : addr t + width ≤ out := by
    have b := Nat.mul_le_mul_right stride (trialPacketIndex_lt i pair t)
    rw [Nat.succ_mul] at b
    dsimp only [addr]
    omega
  have stable : stableLow I := by
    intro k z y ⟨rest,h7,h18,mem⟩ hl hm
    exact ⟨fun j hj a b => (hl j hj).trans (rest j hj a b), (hl 7 (by decide)).trans h7,
      (hl 18 (by decide)).trans h18, hm.trans mem⟩
  rcases ready with ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩
  have regs k z (hi : I k z) : packetReady (blocks := blocks) i pair stride base k z := by
    obtain ⟨keep,_,cursor,_⟩ := hi
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,cursor,?_⟩ <;>
      apply Eq.trans (keep _ (by decide) (by decide) (by decide)) <;> assumption
  have visit (t : Fin N) (h : packetTrialValid t) u mu (hi : I t.val (.ofWords u mu))
      (atPacket : packetAt i pair stride base t (.ofWords u mu)) :
      TestRun pub macros vertexCallback u mu (2+emitPacketCost n width) (good t) (nextAt I 18 t.val) := by
    obtain ⟨rest,outPtr,cursor,mem⟩ := hi
    let p := (packetRowEquiv i pair ⟨t,h⟩).val
    obtain ⟨found,row,orient,rank⟩ := selected_fields i pair t h
    change packetAtNat i pair t.val = some p at found
    have haddr : addr t = bankAt base stride p := congrArg (fun q => base+q*stride) rank
    obtain ⟨hb,ho,_⟩ := atPacket
    have frame := (rowImage_frame (blocks := blocks) i pair high base stride width out (readings m) t.val).2
    have agree (j : ℕ) (hj : j < width) : readings mu (addr t+j) = readings m (addr t+j) :=
      (congrFun mem _).trans (frame _ (by have := space t; omega))
    have congruence := selector_read_congr (count := count) agree
    have countFit := Nat.mul_le_mul_right (3*2^n) (selectedPrefix_capacity i pair t h)
    rw [Nat.add_mul,one_mul] at countFit
    have outputFit : (img t.val).1+3*2^n < 2^w := by
      dsimp only [img]
      rw [rowImage_cursor]
      omega
    have g : readings u 3 = (groupSymbol p i high).val := by
      rw [groupSymbol,row]
      exact (rest 3 (by decide) (by decide) (by decide)).trans group
    have upper : readings u 15 = (p.1.1 i).val.2.val := by
      rw [row]
      exact (rest 15 (by decide) (by decide) (by decide)).trans r15
    have run := vertexCallback_run (pub := pub) (macros := macros) p i high u mu upper (ho.trans orient.symm)
      g ((rest 4 (by decide) (by decide) (by decide)).trans coord)
      ((rest 5 (by decide) (by decide) (by decide)).trans dim) hb outPtr
      ((rest 8 (by decide) (by decide) (by decide)).trans bits)
      ((rest 9 (by decide) (by decide) (by decide)).trans choices) word ((space t).trans outFit.le)
      outputFit indices small
    apply run.mono le_rfl congruence.2
    rintro z ⟨newPtr,newMem,keep⟩
    have next : img (t.val+1) = appendPacket i high base stride width (readings m) p (img t.val) := by
      dsimp only [img]
      rw [rowImage,found]
    refine ⟨(keep 1 (by decide) (by decide)).trans ((rest 1 (by decide) (by decide) (by decide)).trans r1),
      (keep 18 (by decide) (by decide)).trans cursor, advanceAt ?_⟩
    refine ⟨fun j hj h7 h18 => (keep j hj h7).trans (rest j hj h7 h18), ?_,
      (keep 18 (by decide) (by decide)).trans cursor, ?_⟩
    · rw [next]; exact newPtr
    · rw [next]
      change z.mem = image _ _ _ _ _ _ _
      change z.mem = image (img t.val).1 (addr t) (SelectorRead.decoded (readings mu) (addr t) width).val
        (2^i.val) (ownerBit i p.1.2 high).toNat (readings mu) (2^n) at newMem
      change readings mu = (img t.val).2 at mem
      rw [congruence.1,mem,haddr] at newMem
      exact newMem
  have skip (t : Fin N) (h : ¬packetTrialValid t) z (hz : I t.val z) :
      I (t.val+1) (increment 18 z) := by
    have same : img (t.val+1) = img t.val := by simp [img,rowImage,packetAtNat,packetTrial,h]
    change At _ _ (img (t.val+1)) _
    rw [same]
    exact advanceAt hz
  have start : I 0 (.ofWords s m) := ⟨fun _ _ _ _ => rfl,output,r18,rfl⟩
  have run := packetRow_run pub macros i pair stride base vertexCallback (fun _ => 2+emitPacketCost n width)
    good I stable regs loopFit hs (fun t => (Nat.le_add_right _ _).trans_lt ((space t).trans_lt outFit)) visit skip s m start
  apply run.mono le_rfl ?_ ?_
  · constructor
    · intro chk p hp
      let t := (packetRowEquiv i pair).symm ⟨p,hp⟩
      have he : (packetRowEquiv i pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
      have k := trialPacketIndex_eq i pair t
      rw [he] at k
      simpa only [good,addr,k,bankAt] using chk t.val t.property
    · intro chk t ht
      let p := packetRowEquiv i pair ⟨t,ht⟩
      simpa only [good,addr,trialPacketIndex_eq i pair ⟨t,ht⟩,bankAt,p] using chk p.val p.property
  · rintro z ⟨rest,pointer,cursor,mem⟩
    exact ⟨mem,pointer.trans ((rowImage_cursor i pair high base stride width out (readings m) N).trans
      (congrArg (fun k => out+k*(3*2^n)) (selectedPrefix_end i pair))),cursor,rest⟩

end RoutingISA.OwnedVertex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISASingleTallyPhysical

/-! # Preparing one physical orientation and computing its subtotal

The ordered row traversal starts from two specified grouping symbols. Before
a scan the native code loads its radix powers and resets its candidate cursor.
The opposite orientation uses the same row array and swaps the two symbols.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SingleTally

open Cube Cube.Physical Cube.Physical.Owned VPVNP.BurstRAM

variable {n d : ℕ}

/-- Persistent row metadata shared by the scans of both orientations. -/
structure Config (i : Fin (n+1)) (a b : Fin d) (rowBase bits : ℕ) (z : NatState) : Prop where
  zero : z.reg 0 = 0
  one : z.reg 1 = 1
  dim : z.reg 5 = n
  tail : z.reg 6 = d^n
  place : z.reg 7 = d^i.val
  row : z.reg 9 = rowBase
  radix : z.reg 10 = d
  left : z.reg 14 = a.val
  right : z.reg 15 = b.val
  count : z.reg 21 = bits

/-- Carry the configuration across a fragment preserving its registers. -/
theorem Config.transfer {i : Fin (n+1)} {a b : Fin d} {base bits : ℕ} {x y : NatState}
    (hx : Config i a b base bits x) (keep : ∀ r : Reg, r.val < 24 → r ≠ 18 → r ≠ 20 → y.reg r = x.reg r) :
    Config i a b base bits y :=
  ⟨(keep 0 (by decide) (by decide) (by decide)).trans hx.zero,
   (keep 1 (by decide) (by decide) (by decide)).trans hx.one,
   (keep 5 (by decide) (by decide) (by decide)).trans hx.dim,
   (keep 6 (by decide) (by decide) (by decide)).trans hx.tail,
   (keep 7 (by decide) (by decide) (by decide)).trans hx.place,
   (keep 9 (by decide) (by decide) (by decide)).trans hx.row,
   (keep 10 (by decide) (by decide) (by decide)).trans hx.radix,
   (keep 14 (by decide) (by decide) (by decide)).trans hx.left,
   (keep 15 (by decide) (by decide) (by decide)).trans hx.right,
   (keep 21 (by decide) (by decide) (by decide)).trans hx.count⟩

/-- Restore the ordered label loop's radix and dimensions and reset its cursor. -/
def reset : Code := .block [.copy 11 6,.copy 12 7,.copy 18 0,.binary .mul 19 11 11]

/-- Swap the endpoint groups before running the second orientation of a strict row. -/
def swap : Code := .block [.copy 50 14,.copy 14 15,.copy 15 50]

/-- The complete ordered orientation starting with the common metadata. -/
def oriented (n : ℕ) : Code := .seq reset (row n)

/-- Mathematical width contributed at a cut by the physical slots in this orientation. -/
def countAt {blocks K h : ℕ} (B s : ℕ) (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a b : Fin d) (j : Fin (n+1)) : ℕ :=
  ∑ k : SingleScan blocks (h*B) i a b, crossCount B s select (.inr (singleOrderedEquiv blocks (h*B) i a b k).val) j

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)

/-- The actual orientation computes precisely the physical singleton subtotal. -/
theorem oriented_run {blocks K h : ℕ} (i : Fin (n+1)) (a b : Fin d) (base B s : ℕ)
    (select : Packet n d blocks → Selector n K h) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base (blocks*(h*B)) (.ofWords r m))
    (ctr : singlePairTrials n d < 2^w) (labelFit : d^(n+1) ≤ 2^w)
    (dim : n+1 < 2^w) (room : base+(n+1) ≤ 2^w)
    (cap : ∀ j : Fin (n+1), readings m (base+j.val)+countAt B s select i a b j < 2^w) :
    BoundedRun pub mac (oriented n) r m (4+rowCost i a b (blocks*(h*B))) fun z =>
      Config i a b base (blocks*(h*B)) z ∧
      (∀ j : Fin (n+1), z.mem (base+j.val) = readings m (base+j.val)+countAt B s select i a b j) ∧
      ∀ x, x < base ∨ base+(n+1) ≤ x → z.mem x = readings m x := by
  let st := NatState.ofWords r m
  have safe : reset.fixedSafe w (readings pub) st := by
    simpa (config := {decide := true}) [reset,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,Code.evalNat,addressOpFits,st,cfg.tail,singlePairTrials] using ctr
  apply (reset.runFixed pub mac r m safe).seq
  intro u mm hu
  have hu' : NatState.ofWords u mm = reset.fixedEval (readings pub) st := hu
  have hm : readings mm = readings m := congrArg NatState.mem hu'
  have c : Config i a b base (blocks*(h*B)) (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    constructor <;> simp (config := {decide := true}) [reset,Code.block,Code.fixedEval,Code.evalNat,st, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]
  have ready : Owned.singleReady i a b 0 (.ofWords u mm) := by
    rw [hu']
    rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
    simp (config := {decide := true}) [Owned.singleReady,reset,Code.block,Code.fixedEval,Code.evalNat,
      st,addressOp,singlePairTrials, h0,h1,h6,h7,h10,h14,h15]
  have wordfit (j : ℕ) (hj : j < n+1) :
      prefixImage i a b base (blocks*(h*B)) (readings mm) (singlePairTrials n d) (base+j) < 2^w := by
    exact (final_cut i a b base B s (readings mm) select ⟨j,hj⟩).trans_lt (hm ▸ cap ⟨j,hj⟩)
  apply ((row_run pub mac u mm i a b base (blocks*(h*B)) ready c.dim c.row c.count
    ctr labelFit dim room wordfit).complete trivial).mono le_rfl
  intro z hz
  refine ⟨c.transfer hz.2, fun j => ?_, fun x hx => ?_⟩
  · rw [hz.1,hm]
    exact final_cut i a b base B s (readings m) select j
  · rw [hz.1,hm]
    exact final_outside i a b base (blocks*(h*B)) (readings m) (singlePairTrials n d) x hx

/-- The reverse orientation reuses the same subtotal array and all numeric metadata. -/
theorem swap_run (i : Fin (n+1)) (a b : Fin d) (base bits : ℕ) (r : Bank w) (m : Memory w)
    (cfg : Config i a b base bits (.ofWords r m)) :
    BoundedRun pub mac swap r m 3 fun z => Config i b a base bits z ∧ z.mem = readings m := by
  apply (swap.runFixed pub mac r m (by simp [swap,Code.block,Code.fixedSafe,Code.safeReadOnly])).mono le_rfl
  rintro z rfl
  refine ⟨?_,rfl⟩
  rcases cfg with ⟨h0,h1,h5,h6,h7,h9,h10,h14,h15,h21⟩
  constructor <;> simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat, h0,h1,h5,h6,h7,h9,h10,h14,h15,h21]

end RoutingISA.SingleTally

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedEvent

/-! # One full timed native RAM instruction on the installed physical site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment
open RAMSerialization (WordRecord)
open TeamEventRecords (physicalSlots)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0137 (charged_result old_length_le)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}
local notation "FullBank" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- The true guarded RAM fetch, its actual native callback, and its timestamp reset
form one replay at the physical site. All burst and private choices occur exactly in
the native event's bit string. -/
theorem event_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
    (N : ℕ) (pub : Fin k → Word w) (last : Bool) (s next : TeamOpcode.State w p r) (c : Window w)
    (sg : Option Bool) (e : TeamRAM.Event w) (rs : List (WordRecord (w+1))) (base : FullBank) (rest : List Bool)
    (safe : c.Safe) (fits : c.Fits e.action.extra) (cap : e.action.extra ≤ c.cap.val)
    (act : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).action = some e.action)
    (go : (P.fetch pub (fun j => (lib j).timedEval (mark j) N) s).advance e.choices e.old = some (next,e.sign))
    (clock : base ∘ loopPort ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs (base ∘ loopPort))
    (meter : MeterReady base N) (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t out, t ≤ instructionBudget w m g (N+1) e.action.extra + TimedBudget.meterCoefficient m g*(N+1+e.action.extra*w) ∧
      StackRuns (replay (code P lib mark)) t (loopLabel last (.clock sg (.enter s.pc)),eventBits e++rest) base
        (loopLabel last (.clock (Loop.times sg (signBit e.sign)) (.enter next.pc)),rest) out ∧
      Work.Ready hw H (rs++physicalSlots (c.elapsed.val+1) e) (out ∘ loopPort) ∧
      out ∘ loopPort ∘ Port.clock = (c.charge e.action.extra).bank pub next ∧
      (rs++physicalSlots (c.elapsed.val+1) e).length + 2*(c.charge e.action.extra).block.val ≤ 4*H ∧
      Framed base out := by
  let M : TeamOpcode.Macros w a := fun j => (lib j).timedEval (mark j) N
  let prep := TeamOpcode.prepare P pub s
  let win := c.charge e.action.extra
  let tick := c.first
  let cb := win.callbackBank pub prep.2.reg tick
  let mid := installStacks Port.clock (base ∘ loopPort (m:=m) (g:=g)) cb
  let full := installStacks loopPort base mid
  have cr := charged_result P pub M s c e act cap fits
  obtain ⟨n,hn,guard⟩ := regular_clock P lib mark sg pub s c.block c.global c.elapsed c.cap safe (base ∘ loopPort)
    clock (eventBits e++rest)
  rw [cr] at guard
  have staged := regular_lift P lib mark last base guard
  have back : full ∘ loopPort = mid := loop_install base mid
  have cm : (full ∘ loopPort) ∘ Port.clock = cb := by
    rw [back]; exact funext fun u => installStacks_at (fun _ _ he => Port.clock.inj he) ..
  have frame := framed_install base mid
  have wr : Work.Ready hw H rs (full ∘ loopPort) := back ▸ ready.installClock cb
  rw [← TeamOpcode.prepare_action] at act go
  have first := c.first_val safe fits
  obtain ⟨hblock,_,htime,_⟩ := c.charged_values e.action.extra safe fits
  have tickBound : tick.val+e.action.extra ≤ 2^w := by
    have he := (c.charge e.action.extra).elapsed.isLt
    change c.first.val + _ ≤ _; rw [first]; omega
  have count := old_length_le _ _ _ act go
  have room := fits.1
  obtain ⟨t,b,ht,call,hr,cbank,fr⟩ := callback_run P lib mark N last sg prep.1 prep.2 e next win tick pub
    wr (frame.meter meter) cm act go cap tickBound (by omega) rest
  let clean := Function.update (b ∘ loopPort (m:=m) (g:=g)) (.clock .stamp) []
  let out := installStacks loopPort b clean
  have hc : out ∘ loopPort = clean := loop_install b clean
  have reset := regular_lift P lib mark last b
    (regular_reset P lib mark (Loop.times sg (signBit e.sign)) next.pc (b ∘ loopPort) rest)
  have tickLen : ((b ∘ loopPort) (.clock .stamp)).length = w :=
    (congrArg List.length (congrFun cbank .stamp)).trans (BurstRAM.length_wordBits _)
  rw [tickLen] at reset
  rw [show tick.val = c.elapsed.val+1 from first] at hr
  refine ⟨_,out,?_,(staged.trans call).trans reset,hc ▸ hr.reset,?_,?_,frame.trans (fr.trans (framed_install b clean))⟩
  · unfold instructionBudget
    omega
  · change (out ∘ loopPort) ∘ Port.clock = _
    rw [hc]
    exact reset_clock win pub next tick (b ∘ loopPort) cbank
  · rw [List.length_append,hblock]
    have hlen := slots_length_le (c.elapsed.val+1) e
    omega

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSingletonReadback

/-! # Reading back the singleton banks after an owned row scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open Physical Physical.Owned RoutingISA VPVNP.BurstRAM DiagonalResidueRAM

open scoped Classical

variable {n d len w : ℕ} (D : SingleRowData n d len)

private abbrev Pair (n d : ℕ) := Label (n+1) d × Label (n+1) d

private def key {n d : ℕ} (p : Pair n d) :=
  (finFunctionFinEquiv p.1).val*d^(n+1)+(finFunctionFinEquiv p.2).val

private theorem key_val {n d : ℕ} (p : Pair n d) :
    key p = (finProdFinEquiv (finFunctionFinEquiv p.1,finFunctionFinEquiv p.2)).val := by
  dsimp [key,finProdFinEquiv]
  ac_rfl

private theorem key_inj {n d : ℕ} : Function.Injective (key (n := n) (d := d)) := by
  intro p q he
  rw [key_val,key_val] at he
  have h := finProdFinEquiv.injective (Fin.ext he)
  exact Prod.ext (finFunctionFinEquiv.injective (congrArg Prod.fst h))
    (finFunctionFinEquiv.injective (congrArg Prod.snd h))

/-- Native word address of a particular bit in the singleton bank of an ordered pair of labels. -/
def slotAddress (p : Label (n+1) d × Label (n+1) d) (j : Fin len) : ℕ :=
  singleBase D.bank (d^(n+1)) len (finFunctionFinEquiv p.1).val (finFunctionFinEquiv p.2).val+j.val

private theorem positions_len (t : Fin (singlePairTrials n d)) : (D.positions t).length = len := by
  simp [positions,singlePositions,bits]

private theorem one_slot (m : Memory w) (t : Fin (singlePairTrials n d)) (j : Fin len) :
    image (D.positions t) (D.address t) m (D.slotAddress (D.pair t) j) =
      wordBit w (D.value (D.pair t) j) := by
  let k : Fin (D.positions t).length := ⟨j.val,(D.positions_len t).symm ▸ j.isLt⟩
  apply image_at _ _ _ k
  by_cases same : D.left = D.right <;>
    simp [k,positions,singlePositions,bits,same,Position.value]

private theorem other_slot (t : Fin (singlePairTrials n d)) (p : Pair n d) (j : Fin len)
    (ne : D.pair t ≠ p) :
    D.slotAddress p j < D.address t ∨ D.address t+(D.positions t).length ≤ D.slotAddress p j := by
  rw [D.positions_len]
  change D.bank+key p*len+j.val < D.bank+key (D.pair t)*len ∨
    D.bank+key (D.pair t)*len+len ≤ D.bank+key p*len+j.val
  rcases lt_or_gt_of_ne (key_inj.ne ne) with h | h
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    omega
  · have le := Nat.mul_le_mul_right len h
    rw [Nat.succ_mul] at le
    have := j.isLt
    omega

private def visited (k : ℕ) (p : Pair n d) : Prop :=
  ∃ t : Fin (singlePairTrials n d), t.val < k ∧ D.selected t ∧ D.pair t = p

private theorem visited_next (t : Fin (singlePairTrials n d)) (p : Pair n d) :
    D.visited (t.val+1) p ↔ D.visited t.val p ∨ (D.selected t ∧ D.pair t = p) := by
  constructor
  · rintro ⟨u,hu,hs,he⟩
    by_cases eq : u = t
    · subst u; exact Or.inr ⟨hs,he⟩
    · exact Or.inl ⟨u,by have := Fin.val_ne_of_ne eq; omega,hs,he⟩
  · rintro (⟨u,hu,hs,he⟩|⟨hs,he⟩)
    · exact ⟨u,by omega,hs,he⟩
    · exact ⟨t,Nat.lt_succ_self _,hs,he⟩

private theorem prefix_slot (m : Memory w) (k : ℕ) (hk : k ≤ singlePairTrials n d)
    (p : Pair n d) (j : Fin len) :
    (D.before m k).2 (D.slotAddress p j) = if D.visited k p then wordBit w (D.value p j)
      else m (D.slotAddress p j) := by
  classical
  induction k with
  | zero => simp [before,visited]
  | succ k ih =>
    let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
    change (D.before m (t.val+1)).2 _ = if D.visited (t.val+1) p then _ else _
    rw [D.visited_next]
    by_cases selected : D.selected t
    · rw [D.before_visit m t selected]
      by_cases same : D.pair t = p
      · subst p
        simpa only [selected,and_self,eq_self,true_and,or_true,ite_true] using D.one_slot (D.before m k).2 t j
      · dsimp only
        rw [image_outside _ _ _ (D.other_slot t p j same)]
        simpa only [same,and_false,or_false] using ih (by omega)
    · rw [D.before_skip m t selected]
      simpa only [selected,false_and,or_false] using ih (by omega)

/-- Every actual singleton whose two grouping symbols agree with this ordered row
has its prescribed word in the final bank, whether routed or locally guessed. -/
theorem final_slot {blocks width : ℕ} (D : SingleRowData n d (blocks*width)) (m : Memory w)
    (z : SingleSlot n d blocks width) (left : z.1.val.1 D.axis = D.left) (right : z.1.val.2 D.axis = D.right) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress z.1.val z.2) = wordBit w (D.value z.1.val z.2) := by
  let e := singleOrderedPairs D.axis D.left D.right
  let p : {p : Pair n d // p.1 D.axis = D.left ∧ p.2 D.axis = D.right} := ⟨z.1.val,left,right⟩
  let t := e.symm p
  have he : D.pair t = z.1.val := congrArg Subtype.val (e.apply_symm_apply p)
  have yes : D.selected t := by
    change ¬∀ i, (D.pair t).1 i ≠ (D.pair t).2 i
    rw [he]
    exact z.1.property
  rw [D.prefix_slot m _ le_rfl,ite_eq_left ⟨t,t.isLt,yes,he⟩]

/-- Another oriented grouping row leaves this singleton word exactly as it was. -/
theorem final_unrelated (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (other : ¬(p.1 D.axis = D.left ∧ p.2 D.axis = D.right)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = m (D.slotAddress p j) := by
  rw [D.prefix_slot m _ le_rfl,ite_eq_right]
  rintro ⟨t,_,_,rfl⟩
  exact other ((singleOrderedPairs D.axis D.left D.right t).property)

/-- Any already correct word survives another row scan, including a rescan of the same row. -/
theorem final_preserves_correct (m : Memory w) (p : Label (n+1) d × Label (n+1) d) (j : Fin len)
    (correct : m (D.slotAddress p j) = wordBit w (D.value p j)) :
    (D.before m (singlePairTrials n d)).2 (D.slotAddress p j) = wordBit w (D.value p j) := by
  rw [D.prefix_slot m _ le_rfl,correct]
  simp

/-- Every address outside the global ordered-pair singleton reservation retains
its original word, throughout the row and at the final memory. -/
theorem final_outside (m : Memory w) (k a : ℕ)
    (outside : a < D.bank ∨ D.bank+d^(n+1)*d^(n+1)*len ≤ a) : (D.before m k).2 a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k < singlePairTrials n d
    · let t : Fin (singlePairTrials n d) := ⟨k,hk⟩
      by_cases yes : D.selected t
      · rw [D.before_visit m t yes]
        apply (image_outside _ _ _ ?_).trans ih
        rw [D.positions_len]
        change a < D.bank + key (D.pair t)*len ∨ D.bank + key (D.pair t)*len + len ≤ a
        have hk' : key (D.pair t) < d^(n+1)*d^(n+1) := by
          rw [key_val]
          exact Fin.isLt _
        have lim := Nat.mul_le_mul_right len hk'
        rw [Nat.succ_mul] at lim
        omega
      · rw [D.before_skip m t yes]; exact ih
    · simpa only [before,hk,dite_false] using ih

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterAssignmentViews

/-! # Reading routed choices in the native singleton and packet banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment

open Physical Physical.VertexIndex Tally VPVNP.BurstRAM VPVNP.MotifBase
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0070 (vertex_iff)

variable {n d blocks b h K s : ℕ} {Team : Type*} {u : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The owner-side demand lookup reads the unique private bit assigned to that end. -/
def demands (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n) (j : Fin (h*b)) : Bool :=
  lookup bits (.inr (.inl (p,e,j)))

/-- The supply lookup reads the single common bit for a cut edge and the unique
private bit of its tail's team for each other edge. -/
def supplies (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (j : Fin (payload (onEdge s) (u p).2 e)) : Bool := lookup bits (.inr (.inr ⟨p,e,j⟩))

/-- The actual word on a locally selected side is a complete input to the vertex-table lookup. -/
theorem owned_vertexAt {w : ℕ} (hw : 0 < w) (base : ℕ) (m : Memory w)
    (bits : Choices b s u i owner) (p : Packet n d blocks) (high : Bool) (v : Vertex (n+1))
    (owned : vertexLabel p v i = groupSymbol p i high) :
    let sel := image (selectorPositions (u p)) base m
    let out := image (bodyPositions (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p))
      (base + selectorWidth n K h) sel
    VertexAt out base (u p) v (demands bits p) (supplies bits p) :=
  image_vertexAt hw base m (u p) i _ v ((vertex_iff ..).mp owned) _ _

/-- The singletons of a diagonal group consume private choices. Every strict row consumes
one shared bit, including when the two groups are assigned to the same executing team. -/
theorem singleton_view (bits : Choices b s u i owner) (k : SingleSlot n d blocks (h*b)) :
    let same := decide (k.1.val.1 i = k.1.val.2 i)
    let bit := lookup bits (.inl k)
    (singlePositions same [bit]).map Position.digit =
      [if same then Digit.privateBit bit else Digit.crossing] ∧
    route (b := b) (s := s) (u := u) i owner (.inl k) =
      if same then Sum.inr (owner (k.1.val.1 i)) else Sum.inl (itemRow i (.inr k)) := by
  by_cases eq : k.1.val.1 i = k.1.val.2 i <;> simp [singlePositions,route,eq,Position.digit]

/-- Two copies of the chosen-axis supply access the very same bit on their two physical sides. -/
theorem crossing_views (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (cut : e.2 = i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.crossing (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inl (itemRow (width := h*b) i (.inl p)) := by
  simp only [ownedPosition,route,dite_eq_left j.isLt,cut,ite_true, and_self]

/-- A demand lane occurs on the group symbol of its physical end. -/
theorem demand_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Ends n)
    (j : Fin (h*b)) (high : Bool) (owned : vertexLabel p (endVertex e) i = groupSymbol p i high) :
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inl (e,j)) =
        Position.localBit (demands bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inl (p,e,j))) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,← show endVertex e = (if e.2 then stop e.1 else start e.1) from rfl,
    eq,ite_true,route,owned,and_self]

/-- An internal supply lane occurs on the group symbol of its tail. -/
theorem internal_view (bits : Choices b s u i owner) (p : Packet n d blocks) (e : Edge (n+1))
    (internal : e.2 ≠ i) (j : Fin (payload (onEdge s) (u p).2 e)) (high : Bool)
    (owned : vertexLabel p e.1 i = groupSymbol p i high) :
    let lane : Fin (h*s) := ⟨j.val,j.isLt.trans_le (supplyWidth_le (u p) e s)⟩
    ownedPosition (u p) i (ownerBit i p.1.2 high) (demands bits p) (supplies bits p) (.inr (e,lane)) =
        Position.localBit (supplies bits p e j) ∧
      route (b := b) (s := s) (u := u) i owner (.inr (.inr ⟨p,e,j⟩)) =
        Sum.inr (owner (groupSymbol p i high)) := by
  have eq := (vertex_iff ..).mp owned
  simp only [ownedPosition,route,dite_eq_left j.isLt,ite_eq_right internal,eq,ite_true,owned,and_self]

end Cube.Scatter.Assignment

end BorderVNP
end Computability
end OAI

end
