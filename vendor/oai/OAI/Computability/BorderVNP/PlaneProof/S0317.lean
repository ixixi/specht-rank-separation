module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0307
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0231
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0244
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import Mathlib.Data.List.NodupEquivFin

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorRowValue

/-! # Field values of actual passing processor rows

A typed live row produces precisely its adaptive source field product after
frame and sorting verification. A propagated halted frame contributes one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape BurstRAM RAMSerialization TeamSite TeamPrivateFragment TeamSiteEvents
open TeamTapeHandoff TeamLocalClock RAMTape.PublicExprMachine TeamSite.SupplyRun
open scoped BigOperators Classical

variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {F : Type*} [Field F] [Fintype F]

omit [Fintype F] in
private theorem chunk_product (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : Fin a → Macro Q Γ m g)
    (weights : Returns Q Γ F m a) (fuel : ℕ) {s z : TeamOpcode.State w p r} {c fin : Window w} {es : List (TeamRAM.Event w)}
    (chunk : Chunk (P.fetch pub (macros lib fuel)) s c es z fin) :
    pathProduct P pub lib weights fuel s es =
      (TeamContraction.pathWeight es : F) * foldEvents P pub lib fuel (eventAdjustment lib weights fuel) s es := by
  induction chunk with
  | nil => simp [pathProduct,foldEvents,TeamContraction.pathWeight]
  | @cons s c e next es z fin act adv fits cap tail ih =>
    simp only [pathProduct,foldEvents,adv,TeamContraction.pathWeight,List.map_cons,List.prod_cons,Function.comp_apply,Int.cast_mul]
    rw [event_eq P pub lib weights fuel s next e adv]
    change foldEvents P pub lib fuel (eventWeight lib weights fuel) next es = _ at ih
    rw [ih]
    unfold TeamContraction.pathWeight
    ring

omit [Fintype F] in
private theorem signed_product (es : List (TeamRAM.Event w)) (nonzero : (chunkSign (some false) es).isSome = true) :
    (if (chunkSign (some false) es).getD false then -1 else 1 : F) = (TeamContraction.pathWeight es : F) := by
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp nonzero
  have eq := chunkSign_value (some false) es
  change (TeamPrivateCall.sign (chunkSign (some false) es)).value = 1 * TeamContraction.pathWeight es at eq
  rw [hb,one_mul] at eq
  rw [hb,← eq]
  cases b <;> simp [TeamPrivateCall.sign,TeamRAM.Sign.value]

/-- At a live input the real field processor's accepted leaf is the original
source field product. Every private and word-probe choice is exactly that row's
choice string. The bound is the signed processor's proved clock envelope. -/
theorem live_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (s z : TeamOpcode.State w p r) (elapsed : Word w)
    (frame : X.frame = .live (packed w s.pc.val) s.reg elapsed) (safe : elapsed ≤ X.limit)
    (es : List (TeamRAM.Event w)) (fin : Window w) (live : Option (Fin p))
    (chunk : Chunk (P.fetch X.pub (macros lib fuel)) s (X.window elapsed) es z fin) (closed : Closed P X.pub z fin live)
    (guard : X.guard (Finish.frame (Endpoint.closeMode live) z.reg fin.elapsed) = true) (sorted : X.sorted es)
    (nonzero : (chunkSign (some false) es).isSome = true) :
    (chunkBits es,pathProduct P X.pub lib weights fuel s es) ∈ FieldReplay.leaves (code P lib weights)
      (FieldStack.productOutput (factor lib weights) terminal) (X.cost (Processor.Row.nativeCost w m g fuel es) es)
      (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  let delta := foldEvents P X.pub lib fuel (eventAdjustment lib weights fuel) s es
  let sg := chunkSign (some false) es
  have sc := X.windowSafe elapsed safe
  obtain ⟨t,b,_,run,_,clock⟩ := close_complete P X.pub lib weights fuel chunk live closed (some false) 1 X.initial
    (X.loopBank s elapsed) [] sc (X.loopBank_clock ..) (X.loopBank_work ..) X.space
  rw [one_mul,List.append_nil] at run
  have fc : fin.cap = X.cap := (chunk.clock sc).2.2.2.2.2.2
  have view := X.startup
  rw [frame] at view
  obtain ⟨tt,_,out,ep,_⟩ := live_block P lib weights 1 delta X.last X.fits X.pub s z X.block X.limit
    elapsed X.cap fin.block fin.global fin.elapsed safe [] (chunkBits es) [] [] (X.base ∘ Processor.endpoint)
    (by simpa only [List.append_nil,Function.comp_assoc] using view) X.payload t sg live b run (fun i => by
      rw [← fc]; exact congrFun clock i)
  rw [X.guard_frame] at guard
  change Endpoint.valid (Endpoint.closeMode live) X.last z.reg fin.elapsed ((X.base ∘ Processor.endpoint) Endpoint.Port.outgoing) = true at guard
  rw [guard] at ep
  have full := (prelude_lift P lib weights 1 X.prelude (chunkBits es)).trans (endpoint_replay P lib weights ep X.base rfl)
  have model := X.live_model fuel s z elapsed frame safe es fin live chunk closed
  rw [X.guard_frame] at model
  have leaf := accepted_leaf P lib weights X (chunkBits es) sg _ _ model ⟨guard,sorted⟩ nonzero delta (by trivial) full
  have eq : delta * (if sg.getD false then -1 else 1) = pathProduct P X.pub lib weights fuel s es := by
    rw [signed_product es nonzero,chunk_product P X.pub lib weights fuel chunk]; exact mul_comm ..
  rwa [eq] at leaf

/-- The exact accepted leaf on a propagated halt has empty tape and unit field weight. -/
theorem halted_leaf (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (weights : Returns Q Γ F m a)
    (X : Processor.Row.Context P lib n d e w) (fuel : ℕ) (elapsed : Word w)
    (frame : X.frame = .accepted elapsed) (safe : elapsed ≤ X.limit) (guard : X.guard (.accepted elapsed) = true)
    (sorted : X.sorted []) :
    ([],(1:F)) ∈ FieldReplay.leaves (code P lib weights) (FieldStack.productOutput (factor lib weights) terminal)
      (X.cost (Processor.Row.nativeCost w m g fuel []) []) (Processor.start,Fintype.equivFin F 1) (StackCompiler.labeledInput Layout.input X.raw) := by
  have pre := prelude_lift P lib weights 1 X.prelude []
  have start := X.startup
  rw [frame] at start
  obtain ⟨_,_,ep⟩ := FieldProcessor.predecessor_run P lib weights 1 X.last X.fits X.pub (.accepted elapsed)
    X.block X.limit X.cap [] [] (X.base ∘ Processor.endpoint) (by simpa only [List.append_nil,Function.comp_assoc] using start)
  simp only [Startup.result,Frame.elapsed,safe,ite_true,Endpoint.afterStartup] at ep
  have full := pre.trans (endpoint_replay P lib weights ep X.base rfl)
  have cert : EndpointRow P X.pub (macros lib fuel) X.block X.limit X.cap X.frame [] (.accepted elapsed) := by
    rw [frame]; exact ⟨rfl,safe,rfl⟩
  have model := X.forward fuel [] (.accepted elapsed) cert
  have leaf := accepted_leaf P lib weights X [] (some false) _ _ model ⟨guard,sorted⟩ rfl 1 (by trivial) full
  simpa using leaf

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowSetupLiterals

/-! # Literal packet parameters for the owned row iterator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube Cube.Tally Constants

/-- Install the selector bit width, number of selectors and packet bank stride. -/
def parameters (n b h K s : ℕ) : Code := .block [
  .constant 57 1, literal (digits (selectorWidth n K h)), .copy 8 58,
  literal (digits (Fintype.card (Selector n K h))), .copy 9 58,
  literal (digits (bankWidth n b h K s)), .copy 16 58]

/-- The fixed parameters are synthesized by deterministic ordinary instructions. -/
theorem parameters_deterministic (n b h K s : ℕ) : (parameters n b h K s).deterministic = true := by
  have det (bits : List Bool) : (literal bits).deterministic = true := by
    induction bits with
    | nil => rfl
    | cons bit bits ih => cases bit <;> simp [literal, Code.deterministic, ih]
  simp [parameters, Code.block, Code.deterministic, det]

/-- Literal synthesis preserves the sign and consumes no branch choices. -/
theorem parameters_unsigned (n b h K s : ℕ) : (parameters n b h K s).unsigned = true := by
  simp [parameters, Code.block, Code.unsigned, (literal_unsigned _).1]

/-- Native synthesis supplies the three packet parameters, retaining all other
caller registers outside the two synthesis registers and preserving memory. -/
theorem parameters_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (n b h K s : ℕ)
    (widthFit : selectorWidth n K h < 2^w) (countFit : Fintype.card (Selector n K h) < 2^w)
    (strideFit : bankWidth n b h K s < 2^w) (hw : 1 < 2^w) :
    BoundedRun pub mac (parameters n b h K s) r m (parameters n b h K s).slots (fun z =>
      z.reg 8 = selectorWidth n K h ∧ z.reg 9 = Fintype.card (Selector n K h) ∧
      z.reg 16 = bankWidth n b h K s ∧
      (∀ j : Reg, j ≠ 8 → j ≠ 9 → j ≠ 16 → j ≠ 57 → j ≠ 58 → z.reg j = readings r j) ∧
      z.mem = readings m) := by
  simp at countFit
  have safe (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).1
  have value (x : ℕ) (z : NatState) (one : z.reg 57 = 1) (room : x < 2^w) :=
    (literal_word_effect x w (readings pub) z one room).2
  apply (Code.runFixed _ pub mac r m ?_).mono le_rfl
  · rintro _ rfl
    simp (config := {decide := true}) [parameters, Code.block, Code.fixedEval, Code.evalNat,
      NatState.ofWords, value, widthFit, countFit, strideFit]
    intro j h8 h9 h16 h57 h58
    simp [h8, h9, h16, h57, h58]
  · simp (config := {decide := true}) [parameters, Code.block, Code.fixedSafe, Code.safeReadOnly,
      Code.fixedEval, Code.evalNat, NatState.ofWords, value, safe, widthFit, countFit, strideFit, hw]

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedScatterRow

/-! # Native selected-packet scatter across a whole strict symbol row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.PacketRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned Physical.VertexIndex
open VPVNP.BurstRAM VPVNP.MotifBase DiagonalResidueRAM Tally Finset

variable {w n d blocks b h K s : ℕ} (D : PacketRowData n d blocks b h K s)

/-- Entry state of the physical strict-row packet loop. -/
structure Entry (r : Bank w) (m : Memory w) : Prop where
  /-- All fields of the ordinary mixed-radix trial iterator. -/
  scan : packetReady (blocks := blocks) D.axis D.pair D.stride D.base 0 (.ofWords r m)
  /-- Local side's grouping symbol. -/
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  /-- Grouping coordinate. -/
  axis : readings r 4 = D.axis.val
  /-- Number of remaining coordinates. -/
  dim : readings r 5 = n
  /-- Selector bit width. -/
  width : readings r 8 = selectorWidth n K h
  /-- Cardinality of the selector range. -/
  count : readings r 9 = Fintype.card (Selector n K h)
  /-- Next routed selector word. -/
  selector : r 36 = word w D.selector
  /-- Next routed crossing word. -/
  crossing : r 37 = word w D.crossing

/-- Full physical packet-row postcondition at a chronological trial prefix. -/
structure At (r₀ : Bank w) (m₀ : Memory w) (k : ℕ) (r : Bank w) (m : Memory w) : Prop where
  /-- Persistent low words, excluding the live trial cursor. -/
  low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j
  /-- Trial cursor. -/
  trial : readings r 18 = k
  /-- Routed selector cursor. -/
  selector : r 36 = word w (D.before m₀ k).sel
  /-- Routed crossing cursor. -/
  crossing : r 37 = word w (D.before m₀ k).cross
  /-- Actual complete memory image. -/
  memory : m = (D.before m₀ k).mem

private theorem bump {r₀ r : Bank w} {m₀ m : Memory w} {k : ℕ} (one : readings r 1 = 1)
    (trial : readings r 18 = k) (cap : k+1 < 2^w) (low : ∀ j : Reg, j.val < 24 → j ≠ 18 → r j = r₀ j)
    (sel : r 36 = word w (D.before m₀ (k+1)).sel) (cross : r 37 = word w (D.before m₀ (k+1)).cross)
    (hm : m = (D.before m₀ (k+1)).mem) : D.At r₀ m₀ (k+1) (bumpBank r 18) m := by
  have fits : (r 18).val + (r 1).val < 2^w := by
    change readings r 18 + readings r 1 < _
    rwa [trial,one]
  refine ⟨fun j hj hn => (Function.update_of_ne hn ..).trans (low j hj hn),?_,sel,cross,hm⟩
  change ((Function.update r 18 (r 18 + r 1)) 18).val = k+1
  rw [Function.update_self,Fin.val_add_eq_of_add_lt fits]
  exact congrArg₂ Nat.add trial one

/-- Actual trial preparation, selector copying and validation, owner dispatch, and private
or routed stores for every selected packet of the row. The only nondeterministic bits are
the assigned local demands and internal supplies, in their native chronological order. -/
theorem scatterRow_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r₀ : Bank w) (m₀ : Memory w) (entry : D.Entry r₀ m₀)
    (prepared : D.PreparedRow src m₀) (positive : 0 < D.stride)
    (width : selectorWidth n K h ≤ D.stride)
    (allocation : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ 2^w)
    (fit : max (Fintype.card (Selector n K h)) (2^(n+1)) < 2^w) :
    TraceRun pub mac (rowLoop (packetCandidate n) (ownedPacket n b h K s)) r₀ m₀
      (rowChoices packetTrialValid D.choices)
      ((∑ t : Fin (packetTrials n d blocks), (6*n+22 + if packetTrialValid t then ownedPacketCost n b h K s else 1))+1)
      (D.At r₀ m₀ (packetTrials n d blocks)) := by
  let N := packetTrials n d blocks
  let I := D.At r₀ m₀
  let addr (t : Fin N) := D.base + trialPacketIndex d ((d*d)^D.axis.val) blocks D.pair.val.1.val D.pair.val.2.val t.val * D.stride
  let P (t : Fin N) (r : Bank w) (m : Memory w) := I t.val r m ∧
    readings r 24 = addr t ∧ readings r 25 = t.val/blocks%2 ∧ readings r 40 = if packetTrialValid t then 1 else 0
  obtain ⟨r0,r1,r2,r10,r11,r12,r13,r14,r15,r16,r17,r18,r19⟩ := entry.scan
  have cap : N < 2^w := by change packetTrials n d blocks < _; rw [← r19]; exact (r₀ 19).isLt
  have regs k r m (hi : I k r m) : readings r 18 = k ∧ readings r 19 = N :=
    ⟨hi.trial,(congrArg Fin.val (hi.low 19 (by decide) (by decide))).trans r19⟩
  have space (t : Fin N) : addr t + D.stride ≤ 2^w := by
    have le := Nat.mul_le_mul_right D.stride (Nat.succ_le_of_lt (trialPacketIndex_lt D.axis D.pair t))
    rw [Nat.succ_mul] at le
    dsimp only [addr]
    omega
  have prepare (t : Fin N) r m (hi : I t.val r m) :
      TraceRun pub mac (packetCandidate n) r m [] (6*n+19) (P t) := by
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have prep := packetCandidate_run pub mac r m D.axis D.pair t
      ((low 0 (by decide) (by decide)).trans r0) ((low 1 (by decide) (by decide)).trans r1)
      ((low 2 (by decide) (by decide)).trans r2) ((low 10 (by decide) (by decide)).trans r10)
      ((low 11 (by decide) (by decide)).trans r11) ((low 12 (by decide) (by decide)).trans r12)
      ((low 13 (by decide) (by decide)).trans r13) ((low 14 (by decide) (by decide)).trans r14)
      ((low 15 (by decide) (by decide)).trans r15) ((low 16 (by decide) (by decide)).trans r16)
      ((low 17 (by decide) (by decide)).trans r17) hi.trial positive
      ((Nat.lt_add_of_pos_right positive).trans_le (space t))
    apply (packetCandidate_traced prep).mono le_rfl
    rintro y my ⟨⟨base,ori,_,flag,keep,mem⟩,sel,cross⟩
    exact ⟨⟨fun j hj hn => (Fin.ext (keep j hj)).trans (hi.low j hj hn),(keep 18 (by decide)).trans hi.trial,
      sel.trans hi.selector,cross.trans hi.crossing,(funext fun j => Fin.ext (congrFun mem j)).trans hi.memory⟩,base,ori,flag⟩
  have flag t r m (hp : P t r m) : r 40 = r 1 ↔ packetTrialValid t := by
    obtain ⟨hi,_,_,flag⟩ := hp
    have unit : readings r 1 = 1 := (congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1
    rw [Fin.ext_iff]
    change readings r 40 = readings r 1 ↔ _
    by_cases h : packetTrialValid t <;> simp [flag,unit,h]
  have visit (t : Fin N) (ok : packetTrialValid t) r m (hp : P t r m) :
      TraceRun pub mac (ownedPacket n b h K s) r m (D.choices t) (ownedPacketCost n b h K s)
        (fun y my => I (t.val+1) (bumpBank y 18) my) := by
    obtain ⟨hi,base,ori,_⟩ := hp
    let p := D.packet t ok
    let c := D.cursor p (D.before m₀ t.val)
    obtain ⟨_,row,orient,rank⟩ := OwnedVertex.selected_fields D.axis D.pair t ok
    have eqRow : p.1.1 D.axis = D.pair := row
    have eqBase : addr t = c.dest := congrArg (fun k => D.base+k*D.stride) rank
    have low (j : Reg) (hj : j.val < 24) (hn : j ≠ 18) := congrArg Fin.val (hi.low j hj hn)
    have grp : readings r 3 = (groupSymbol p D.axis D.high).val := by
      rw [groupSymbol,eqRow]
      exact (low 3 (by decide) (by decide)).trans entry.group
    have upper : readings r 15 = (p.1.1 D.axis).val.2.val :=
      (low 15 (by decide) (by decide)).trans (r15.trans ((congrArg (fun q : Symbols d => q.val.2.val) eqRow).symm))
    have fields : OwnerInput (K := K) (h := h) p D.axis D.high r :=
      ⟨upper,ori.trans orient.symm,grp,(low 4 (by decide) (by decide)).trans entry.axis,
        (low 5 (by decide) (by decide)).trans entry.dim,(low 8 (by decide) (by decide)).trans entry.width,
        (low 9 (by decide) (by decide)).trans entry.count⟩
    have ready := prepared_congr _ _ _ m
      (fun j hj => (congrFun hi.memory j).trans (D.before_source m₀ prepared t.val j hj)) (prepared t ok)
    obtain ⟨pre,after⟩ := ready.split
    have room : c.dest+selectorWidth n K h ≤ 2^w := eqBase ▸ (Nat.add_le_add_left width _).trans (space t)
    obtain ⟨y,es,run,trace,cost,final,keep⟩ := ownedPacket_run (pub := pub) (mac := mac) src p D.axis D.high (D.select p)
      c r m fields hi.selector hi.crossing (base.trans eqBase) fit room pre (D.demand p) (D.supply p) after
    rw [ownedPacket_advance] at final
    refine ⟨es,y,_,run,by simpa only [choices,ok,dite_true,body,p] using trace,cost,?_⟩
    apply D.bump ((congrArg Fin.val (keep 1 (by decide))).trans ((low 1 (by decide) (by decide)).trans r1))
      ((congrArg Fin.val (keep 18 (by decide))).trans hi.trial) ((Nat.succ_le_of_lt t.isLt).trans_lt cap)
      (fun j hj hn => (keep j (by omega)).trans (hi.low j hj hn))
    · rw [D.before_visit m₀ t ok]
      exact final.1
    · rw [D.before_visit m₀ t ok]
      exact final.2.1
    · rw [D.before_visit m₀ t ok,selectors_advance,hi.memory]
      rfl
  have skip (t : Fin N) (no : ¬packetTrialValid t) r m (hp : P t r m) : I (t.val+1) (bumpBank r 18) m := by
    have hi := hp.1
    apply D.bump ((congrArg Fin.val (hi.low 1 (by decide) (by decide))).trans r1) hi.trial
      ((Nat.succ_le_of_lt t.isLt).trans_lt cap) hi.low
    · simpa only [D.before_skip m₀ t no] using hi.selector
    · simpa only [D.before_skip m₀ t no] using hi.crossing
    · simpa only [D.before_skip m₀ t no] using hi.memory
  exact traceRow_run (packetCandidate n) (ownedPacket n b h K s) (6*n+19) packetTrialValid D.choices
    (fun _ => ownedPacketCost n b h K s) I P regs prepare flag visit skip r₀ m₀
    ⟨fun _ _ _ => rfl,r18,entry.selector,entry.crossing,rfl⟩

end Cube.Scatter.PacketRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedDoubleStage

/-! # Both oriented singleton scatters on an unordered group row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open VPVNP.BurstRAM DiagonalResidueRAM Cube.Scatter Owned Cube.Physical.Owned

/-- Reverse the symbol registers for the second pass and restore them before returning to the
outer pair loop. -/
def doubleStage (n : ℕ) : Code := .seq (singleStage n) (.seq OwnedRowSetup.swap (.seq (singleStage n) OwnedRowSetup.swap))

/-- Tick allowance of one fully addressed singleton scatter stage. -/
def singleStageCost {n d len : ℕ} (D : SingleRowData n d len) :=
  OwnedRowSetup.single.slots +
    ((∑ t : Fin (singlePairTrials n d), (6*n+20+if D.selected t then startSingle.slots+5*len+2 else 1))+1)

private structure Reversed {w : ℕ} (r t : Bank w) : Prop where
  left : t 14 = r 15
  right : t 15 = r 14
  keep : ∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → t j = r j

private theorem swapTrace {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w) :
    TraceRun pub mac OwnedRowSetup.swap r m [] 3 (fun t mt => Reversed r t ∧ mt = m) := by
  apply (traceRun_unsigned (OwnedRowSetup.swap_run pub mac r m) (by decide)).mono le_rfl
  rintro t mt ⟨a,b,kept,mem⟩
  exact ⟨⟨Fin.ext a,Fin.ext b,fun j h1 h2 h3 => Fin.ext (kept j h1 h2 h3)⟩,
    funext fun j => Fin.ext (congrFun mem j)⟩

private theorem reverseEntry {w n d : ℕ} {i : Fin (n+1)} {a b : Fin d} {r t : Bank w}
    (entry : Entry i a b r) (rev : Reversed r t) : Entry i b a t :=
  ⟨(congrArg Fin.val (rev.keep 0 (by decide) (by decide) (by decide))).trans entry.zero,
    (congrArg Fin.val (rev.keep 1 (by decide) (by decide) (by decide))).trans entry.one,
    (congrArg Fin.val (rev.keep 4 (by decide) (by decide) (by decide))).trans entry.axis,
    (congrArg Fin.val rev.left).trans entry.right,(congrArg Fin.val rev.right).trans entry.left⟩

private theorem reverse_twice {w : ℕ} {r a b c t : Bank w}
    (first : Keeps r a) (swapA : Reversed a b) (second : Keeps b c) (swapB : Reversed c t) : Keeps r t := by
  intro j hj
  by_cases left : j = 14
  · subst j
    exact swapB.left.trans ((second 15 (by decide)).trans (swapA.right.trans (first 14 (by decide))))
  by_cases right : j = 15
  · subst j
    exact swapB.right.trans ((second 14 (by decide)).trans (swapA.left.trans (first 15 (by decide))))
  have scratch : j ≠ 54 := (by decide : ∀ j : Reg, Control j → j ≠ 54) j hj
  exact (swapB.keep j left right scratch).trans
    ((second j hj).trans ((swapA.keep j left right scratch).trans (first j hj)))

/-- Both orientations of one group-pair row, starting from its real frame and current physical
memory. The shared cursors pass directly from one stage to the next, all caller control words
are restored, and the ending memory is the two successive native scatter images. -/
theorem doubleStage_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : OwnedRowSetup.Layout) (first second : SingleRowData n l.d (l.blocks*l.bc)) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (entry : Entry first.axis first.left first.right r)
    (axis : second.axis = first.axis) (left : second.left = first.right) (right : second.right = first.left)
    (sameBank : second.bank = first.bank) (sameSel : second.selector = first.selector)
    (nextCross : second.crossing = (first.before m (singlePairTrials n l.d)).1)
    (sel : r 36 = word w first.selector) (cross : r 37 = word w first.crossing)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (protect : Protected l n (pub 0).val src)
    (preparedA : first.PreparedRow src m) (preparedB : second.PreparedRow src (first.before m (singlePairTrials n l.d)).2)
    (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = first.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : l.d^(n+1)*l.d^(n+1) ≤ 2^w)
    (allocation : first.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w) :
    let endA := first.before m (singlePairTrials n l.d)
    let endB := second.before endA.2 (singlePairTrials n l.d)
    TraceRun pub mac (doubleStage n) r m
      (rowChoices first.selected first.localBits ++ rowChoices second.selected second.localBits)
      (singleStageCost first + (3 + (singleStageCost second + 3)))
      (fun t mt => Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2) := by
  intro endA endB
  let Q (t : Bank w) (mt : Memory w) := Keeps r t ∧ t 36 = word w first.selector ∧ t 37 = word w endB.1 ∧ mt = endB.2
  have source (j : ℕ) (hj : j ∈ src) : endA.2 j = m j := first.before_source m preparedA _ j hj
  have loadB := protect.loaded loaded source
  have zB := (congrArg Fin.val (source _ frameZ)).trans zAt
  have bankB := (congrArg Fin.val (source _ frameBank)).trans (bankAt.trans sameBank.symm)
  have allocB : second.bank+l.d^(n+1)*l.d^(n+1)*(l.blocks*l.bc) < 2^w := sameBank ▸ allocation
  have initial := singleStage_run pub mac l first src r m entry sel cross loaded fit preparedA frameZ frameBank
    zAt bankAt frameFit keys allocation
  have all := initial.seq (Q := Q) (cs := rowChoices second.selected second.localBits)
    (k := 3+(singleStageCost second+3)) (fun a ma ha => by
      obtain ⟨keepA,asel,across,memA⟩ := ha
      subst ma
      apply (swapTrace pub mac a endA.2).seq (cs := rowChoices second.selected second.localBits)
        (k := singleStageCost second+3)
      rintro b mb ⟨swA,rfl⟩
      have en : Entry second.axis second.left second.right b := by
        rw [axis,left,right]
        exact reverseEntry (entry.keep keepA) swA
      have bsel := (swA.keep 36 (by decide) (by decide) (by decide)).trans (asel.trans (congrArg (word w) sameSel.symm))
      have bcross := (swA.keep 37 (by decide) (by decide) (by decide)).trans (across.trans (congrArg (word w) nextCross.symm))
      have visitB := singleStage_run pub mac l second src b endA.2 en bsel bcross loadB fit preparedB frameZ frameBank
        zB bankB frameFit keys allocB
      have finish := visitB.seq (Q := Q) (cs := []) (k := 3) (fun c mc hc => by
        obtain ⟨keepB,csel,ccross,memB⟩ := hc
        apply (swapTrace pub mac c mc).mono le_rfl
        rintro t mt ⟨swB,rfl⟩
        exact ⟨reverse_twice keepA swA keepB swB,
          (swB.keep 36 (by decide) (by decide) (by decide)).trans (csel.trans (congrArg (word w) sameSel)),
          (swB.keep 37 (by decide) (by decide) (by decide)).trans ccross,memB⟩)
      simpa only [singleStageCost,List.append_nil] using finish)
  exact all

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTrialPrefix

/-! # Resident slices before and at a physical row trial -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open VPVNP.BurstRAM

/-- The data emitted by the first `k` trials, including the empty contributions
of rejected candidates. -/
def trialPrefix {α : Type*} {N : ℕ} (emit : Fin N → List α) (k : ℕ) : List α :=
  ((List.finRange N).take k).flatMap emit

/-- Including one more finite trial appends its whole local contribution. -/
theorem trialPrefix_step {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    trialPrefix emit (t.val+1) = trialPrefix emit t.val ++ emit t := by
  simp only [trialPrefix,List.take_succ_eq_append_getElem (i := t.val) (l := List.finRange N) (by simp),
    List.getElem_finRange,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
  rfl

/-- At the final counter the prefix contains the complete ordered stream. -/
theorem trialPrefix_full {α : Type*} {N : ℕ} (emit : Fin N → List α) :
    trialPrefix emit N = (List.finRange N).flatMap emit := by
  rw [trialPrefix,List.take_of_length_le (by simp)]

/-- The exact split at the native trial, with rejected trials contributing an empty list. -/
theorem trialPrefix_split {α : Type*} {N : ℕ} (emit : Fin N → List α) (t : Fin N) :
    (List.finRange N).flatMap emit = trialPrefix emit t.val ++ emit t ++ ((List.finRange N).drop (t.val+1)).flatMap emit := by
  rw [← trialPrefix_step,trialPrefix,← List.flatMap_append,List.take_append_drop]

/-- Bits at their concrete shared-memory addresses, with all reads inside the
protected source region and representable in the actual word width. -/
structure Resident {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) (xs : List Bool) : Prop where
  bits : BitsAt m base xs
  addresses : ∀ j < xs.length, base+j ∈ src ∧ base+j < 2^w

/-- The empty interval needs no memory reads. -/
theorem Resident.nil {w : ℕ} (src : Set ℕ) (m : Memory w) (base : ℕ) : Resident src m base [] :=
  ⟨fun j => Fin.elim0 j,fun _ h => (Nat.not_lt_zero _ h).elim⟩

/-- A constituent interval retains both its actual bits and the address bounds. -/
theorem Resident.slice {w : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ} (pre own post : List Bool)
    (h : Resident src m base (pre++own++post)) : Resident src m (base+pre.length) own := by
  refine ⟨BitsAt.slice pre own post h.bits,?_⟩
  intro j hj
  simpa only [Nat.add_assoc] using h.addresses (pre.length+j) (by simp; omega)

/-- Protected source words remain resident in every memory agreeing there. -/
theorem Resident.congr {w : ℕ} {src : Set ℕ} {m mt : Memory w} {base : ℕ} {xs : List Bool}
    (h : Resident src m base xs) (same : ∀ j ∈ src, mt j = m j) : Resident src mt base xs :=
  ⟨fun j => (same _ (h.addresses j.val j.isLt).1).trans (h.bits j),h.addresses⟩

/-- The trial at `t` is resident precisely at the base plus the length of all preceding emitted bits. -/
theorem Resident.atTrial {w N : ℕ} {src : Set ℕ} {m : Memory w} {base : ℕ}
    (emit : Fin N → List Bool) (t : Fin N) (h : Resident src m base ((List.finRange N).flatMap emit)) :
    Resident src m (base+(trialPrefix emit t.val).length) (emit t) :=
  Resident.slice _ _ _ ((trialPrefix_split emit t) ▸ h)

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSharedStreams

/-! # Canonical common words of each strict label-pair view

Both incident groups read the same selector stream. Its crossing suffix consists
of packet bits in the stable packet-counter order, then singleton bits in the two
orientations. These lists realize the exact widths of the declaration at its chosen cut.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Physical Physical.Owned VPVNP.MotifBase Tally

variable {n d blocks b h K s : ℕ}

/-- The selector prefix of one actual strict symbol-pair row. -/
def commonSelectors (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) : List Bool :=
  (packetVisits blocks i sym).flatMap (selectorStream ∘ select)

/-- The stable crossing suffix of one actual strict row. It visits both singleton orientations once. -/
def commonCrossings (b : ℕ) (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) : List Bool :=
  (packetVisits blocks i sym).flatMap (fun p => crossingStream b (select p) i (z p)) ++
    (singleVisits blocks (h*b) i sym.val.1 sym.val.2).map single ++
    (singleVisits blocks (h*b) i sym.val.2 sym.val.1).map single

/-- The public row descriptor reserves exactly the emitted little-endian selector words. -/
theorem commonSelectors_length (select : Packet n d blocks → Selector n K h) (i : Fin (n+1)) (sym : Symbols d) :
    (commonSelectors select i sym).length = rowSelectorBits n d blocks K h i (Sym2.mk sym.val.1 sym.val.2) := by
  simp only [commonSelectors,List.length_flatMap,Function.comp_def,selectorStream_length]
  rw [packetVisits_sum,strict_rowSelectorBits]
  simp [card_packets_row,selectorWidth,VPVNP.MotifWidths.selectorBits,Selector]

private theorem single_ones {n d blocks b h K s : ℕ} (select : Packet n d blocks → Selector n K h)
    (i : Fin (n+1)) (a t : Fin d) (neq : a ≠ t) :
    ((singleVisits blocks (h*b) i a t).map fun q => crossCount b s select (.inr q) i).sum =
      (singleVisits blocks (h*b) i a t).length := by
  have fixed : (singleVisits blocks (h*b) i a t).map (fun q => crossCount b s select (.inr q) i) =
      (singleVisits blocks (h*b) i a t).map (fun _ => (1 : ℕ)) := by
    apply List.map_congr_left
    intro q hq
    obtain ⟨ha,ht⟩ := (mem_singleVisits _ _ _ _ _ q).mp hq
    simp [crossCount,ha,ht,neq]
  rw [fixed]
  simp

/-- The shared bit list after the selector prefix has exactly the declared cut width. -/
theorem commonCrossings_length (i : Fin (n+1)) (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) :
    (commonCrossings b i sym select z single).length =
      subtotals itemRow (crossCount b s select) i (Sym2.mk sym.val.1 sym.val.2) i := by
  rw [← strictVisits_subtotal b s select i i sym,single_ones select i _ _ sym.property.ne,
    single_ones select i _ _ sym.property.ne']
  simp only [commonCrossings,List.length_append,List.length_map,List.length_flatMap,
    crossingStream_length,crossCount]

/-- If the binary declaration passes, its actual reserved selector-plus-crossing
length is exactly the number of words produced in canonical order. -/
theorem strictShared_length (sym : Symbols d)
    (select : Packet n d blocks → Selector n K h)
    (z : (p : Packet n d blocks) → (e : Edge (n+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot n d blocks (h*b) → Bool) (D : LengthDeclaration n d)
    (valid : passesLengths b s select D) :
    (commonSelectors select D.1 sym ++ commonCrossings b D.1 sym select z single).length =
      rowSelectorBits n d blocks K h D.1 (Sym2.mk sym.val.1 sym.val.2)+D.2 (Sym2.mk sym.val.1 sym.val.2) D.1 := by
  rw [List.length_append,commonSelectors_length,commonCrossings_length,valid.1]

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedRowBudget

/-! # Uniform clock for the installed timed endpoint and sorter row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor.Row

open VPVNP RAMTape BurstRAM TeamTapeHandoff Filter
variable {Q Γ : Type} {p r k a m g n d e w : ℕ} {P : TeamOpcode.Program p r k a}
variable {lib : Fin a → Macro Q Γ m g} {mark : Fin a → Γ}

/-- Each real timed endpoint respects the same local logical charge, including
a halted predecessor whose row is empty. -/
theorem charge_le (X : Site P lib mark n d e w) (N : ℕ) {es : List (TeamRAM.Event w)} {out : Frame w r}
    (row : Endpoint X N es out) : TeamTapeHandoff.cost es ≤ X.block.val := by
  change EndpointRow P X.pub _ X.block X.limit X.cap X.frame es out at row
  cases hf : X.frame with
  | accepted elapsed =>
    rw [hf] at row
    obtain ⟨rfl,_,_⟩ := row
    exact Nat.zero_le _
  | live pc regs elapsed =>
    rw [hf] at row
    obtain ⟨safe,pc,z,fin,_,chunk,_⟩ := row
    exact (chunk.clock (X.windowSafe elapsed safe)).1

/-- The actual complete physical row fits the remaining source clock after
the fixed input-measured private timer has been constructed. -/
theorem eventually_budget (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ) :
    ∀ᶠ n : ℕ in atTop, ∀ {d e w : ℕ} (X : Site P lib mark n d e w) (dataLength : ℕ),
      X.block.val ≤ n → 2+e+d ≤ n → dataLength ≤ n →
      X.preludeTicks ≤ Processor.Budget.inputCost n w (2^e) dataLength + Processor.Budget.prefixCost r k w X.last →
      ∀ es out, Endpoint X (n^25) es out → budget X (n^25) es ≤ n^36-TeamClocked.prepSteps 25 n := by
  filter_upwards [TimedBudget.eventually_row r k m g (TimedBudget.meterCoefficient m g)] with n bound
  intro d e w X dataLength block dim data pre es out row
  have cost := (charge_le X _ row).trans block
  have step := bound es (X.slots es).length X.last X.hw X.hB dim data cost
  have total := X.cost_le_total dataLength pre (TimedBudget.body m g (TimedBudget.meterCoefficient m g) (n^25) es) es
  change budget X (n^25) es ≤ _ at total
  omega

end TeamSite.TimedProcessor.Row

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteTimedPostlude

/-! # Transport of the physical frame checks and sorter after a timed RAM block -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.TimedProcessor

open VPVNP RAMTape BurstRAM TeamPrivateFragment TrustedClock
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0192 (all_successors successor_rename step_next step_lift_row)

variable {Q Γ : Type} {p r k a m g : ℕ}
variable (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (mark : Fin a → Γ)
local notation "old" => Processor.code P (fun j => extend (lib j) (mark j))
local notation "Full" => Stacks (TeamClocked.Port (Layout.Port r k ((m+1)*g)))

/-- Every processor phase reachable after the RAM exits to its outgoing frame. -/
def postlude : Processor.Label P Q (m+1) g → Prop
  | .block (.loop _ (.close ..)) | .block (.finish ..) | .block (.done _) | .block .invalid |
    .close .. | .sort .. | .reject => True
  | _ => False

private theorem finish_post (sg : Option Bool) (ok : Bool) :
    postlude (m:=m) (g:=g) P (.block (Endpoint.finishLabel (Q:=Q) sg ok)) := by
  cases ok <;> trivial

private theorem post_step (q : Processor.Label P Q (m+1) g) (post : postlude P q) :
    successors (postlude P) (old q) := by
  cases q with
  | block ep =>
    cases ep with
    | loop last x => cases x <;> first | contradiction | trivial
    | finish sg x =>
      rw [Processor.code,successor_rename] <;> try (intro z eq; cases eq)
      cases x <;> simp only [Endpoint.code] <;> first | apply finish_post | exact all_successors _ _ (fun _ => by trivial) _
    | done | invalid => trivial
    | startup => contradiction
  | close sg x =>
    apply all_successors
    rintro (_|_) <;> trivial
  | sort sg x => apply all_successors; intro; trivial
  | reject => trivial
  | _ => contradiction

private theorem replay_successors {K S : Type} (good : S → Prop) (op : StackOp K S) (bits : List Bool)
    (h : successors good op) :
    successors (fun z : S × List Bool => good z.1)
      (match op with
       | .choose l r => match bits with | [] => .halt false | b::bs => .goto ((if b then r else l),bs)
       | instr => instr.rename id (fun s => (s,bits))) := by
  cases op <;> first | exact h | (cases bits with | nil => trivial | cons b bs => cases b <;> first | exact h.1 | exact h.2)

/-- The real frame comparison, record closure and both virtual sort lanes can run
unchanged after a native timeout. The enclosing template and clock are preserved. -/
theorem postlude_run {t q bits s q' rest s'} (path : StackRuns (replay old) t (q,bits) s (q',rest) s')
    (start : postlude P q) (outer : Full) :
    StackRuns (replay (code P lib mark)) t (.site q,bits) (installStacks TeamClocked.Port.user outer s)
      (.site q',rest) (installStacks TeamClocked.Port.user outer s') := by
  let ports := TeamClocked.Port.user (K := Layout.Port r k ((m+1)*g))
  have inj : Function.Injective ports := fun _ _ => TeamClocked.Port.user.inj
  let labels := fun z : Processor.Label P Q (m+1) g × List Bool => (Label.site (m:=m) z.1,z.2)
  have all {t : ℕ} {z z' : Processor.Label P Q (m+1) g × List Bool} {b b'}
      (run : StackRuns (replay old) t z b z' b') (late : postlude P z.1) :
      StackRuns (replay (code P lib mark)) t (labels z) (installStacks ports outer b)
        (labels z') (installStacks ports outer b') := by
    induction run with
    | nil => exact .nil ..
    | @cons z b u v z' b' t step tail ih =>
      have nxt := step_next step (replay_successors (postlude P) (old z.1) z.2 (post_step P lib mark z.1 late))
      apply StackRuns.cons _ (ih nxt)
      apply step_lift_row step ports inj labels outer
      obtain ⟨q,bs⟩ := z
      have row := site_row P lib mark q fun last sg j pc eq => by subst q; exact late
      dsimp only [labels]
      rw [replay,row,replay]
      cases h : old q <;> simp only [StackOp.rename,Function.comp_def,id_eq,ports]
      cases bs <;> simp; split <;> rfl
  exact all path start

end TeamSite.TimedProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedSingleRowInverse

/-! # Recovering every singleton-row return from its actual private bit tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.SingleRowData

open RoutingISA RoutingISA.Owned Physical Physical.Owned VPVNP.BurstRAM DiagonalResidueRAM

variable {w n d len : ℕ} (D : SingleRowData n d len)

/-- All fetched singleton-row instructions, including the symbolic candidate guard, have
the ordinary native opcode tag. -/
theorem native_tags (n : ℕ) : ∀ pc, (rowLoop (singleCandidate n) scatterSingle).program.tag pc = .native := by
  apply Code.program_tag_native
  have cand := (singleCandidate n).nativeOnly_of_unsigned (singleCandidate_frame n).1
  have body : scatterSingle.nativeOnly = true := by decide
  simp only [rowLoop,Code.nativeOnly,cand,body,Bool.and_self]

/-- On every returning singleton row, zero-extension of its actual chronological choice word
reconstructs the selected diagonal bits. This yields the exact memory, cursors, private-choice
sequence, event signs and tick bound, retaining all original crossing and off-row values. -/
theorem recover (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (initial : Bank w) (m₀ : Memory w) (entry : D.Entry initial)
    (prepared : D.PreparedRow src m₀) (frameZ : (pub 0).val+56 ∈ src) (frameBank : (pub 0).val+88 ∈ src)
    (zAt : readings m₀ ((pub 0).val+56) = d^(n+1)) (bankAt : readings m₀ ((pub 0).val+88) = D.bank)
    (frameFit : (pub 0).val+88 < 2^w) (keys : d^(n+1)*d^(n+1) ≤ 2^w)
    (allocation : D.bank+d^(n+1)*d^(n+1)*len < 2^w)
    {es t mt} (run : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) initial m₀ es t mt) :
    let E := D.withTape (ChoiceTape.extend (es.flatMap TeamRAM.Event.choices))
    TraceOK es (rowChoices E.selected E.localBits) es.length ∧
      traceCost es ≤ (∑ t : Fin (singlePairTrials n d), (6*n+17+3 + if D.selected t then startSingle.slots+5*len+2 else 1))+1 ∧
      E.At initial m₀ (singlePairTrials n d) t mt := by
  intro E
  let bs := es.flatMap TeamRAM.Event.choices
  let tape := ChoiceTape.extend bs
  have start : E.Entry initial := ⟨entry.zero,entry.one,entry.radix,entry.tails,entry.place,entry.left,
    entry.right,entry.start,entry.bound,entry.width,entry.selector,entry.crossing⟩
  obtain ⟨fs,y,my,canon,tr,cost,state⟩ := E.scatterRow_run pub mac src initial m₀ start
    (D.prepared_withTape tape m₀ prepared) frameZ frameBank zAt bankAt frameFit keys allocation
  obtain ⟨a,a',compat⟩ := ChoiceTape.compatible bs (ChoiceTape.offset D.privateWidth (singlePairTrials n d))
  have agree := (congrArg (· ++ a) (tr.2.1.trans (D.withTape_choices tape))).trans compat
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (native_tags n) canon run agree
  exact ⟨tr,cost,state⟩

/-- Equal actual private bits determine a unique chronological singleton-row return. -/
theorem unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r m es t mt fs y my}
    (first : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m es t mt)
    (second : Runs pub mac (rowLoop (singleCandidate n) scatterSingle) r m fs y my)
    (eqn : es.flatMap TeamRAM.Event.choices = fs.flatMap TeamRAM.Event.choices) :
    es = fs ∧ t = y ∧ mt = my :=
  unique_returns (native_tags n) first second (tail := []) (tail' := []) (by simpa using eqn)

end Cube.Scatter.SingleRowData

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCrossKeys

/-! # Decoding arbitrary raw cut bits in physical packet order

A crossing stream visits every active bit in the chosen direction once. The
physical source order gives an equivalence between its raw positions and
its dependent cut lanes, including selectors with zero width on an edge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open Tally VPVNP.MotifBase

variable {n h K s : ℕ}

/-- One active bit of the chosen cut in a selected packet. -/
abbrev CrossLane (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :=
  Σ v : Vertex (n+1), Fin (payload (onEdge s) u.2 (v,i))

/-- The physical rectangular address of the cut lane. -/
def crossSlot (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) : BodySlot n b h s :=
  .inr ((q.1,i),⟨q.2.val,q.2.isLt.trans_le (supplyWidth_le u (q.1,i) s)⟩)

/-- Decode the finite slot only when it is a selected bit in the chosen direction. -/
def crossKey {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) : BodySlot n b h s → Option (CrossLane u i s)
  | .inl _ => none
  | .inr ((v,k),j) =>
    if k=i then if hj : j.val < payload (onEdge s) u.2 (v,i) then some ⟨v,⟨j.val,hj⟩⟩ else none else none

/-- The explicit slot map is the inverse of the successful key decoder. -/
theorem crossKey_iff {b : ℕ} (u : Selector n K h) (i : Fin (n+1)) (slot : BodySlot n b h s)
    (q : CrossLane u i s) : crossKey u i slot = some q ↔ slot = crossSlot b u i q := by
  constructor
  · cases slot with
    | inl _ => simp [crossKey]
    | inr a =>
      obtain ⟨⟨v,k⟩,j⟩ := a
      simp only [crossKey]
      split_ifs with hk hj
      · intro he
        obtain rfl := Option.some.inj he
        subst k
        rfl
      · simp
      · simp
  · rintro rfl
    cases q with
    | mk v j => simp [crossSlot,crossKey,j.isLt]

/-- The active cut lanes in the precise order in which the native body reads them. -/
def crossKeys (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) : List (CrossLane u i s) :=
  (List.finRange (bodyWidth n b h s)).filterMap fun j => crossKey u i ((bodyOrder n b h s).symm j)

/-- Every selected-axis lane occurs in the raw crossing stream. -/
theorem crossKeys_mem (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (q : CrossLane u i s) :
    q ∈ crossKeys b u i s := by
  refine List.mem_filterMap.mpr ⟨bodyOrder n b h s (crossSlot b u i q),List.mem_finRange _,?_⟩
  exact (crossKey_iff u i _ q).mpr (Equiv.symm_apply_apply ..)

/-- The traversal uses one raw position per cut lane, without duplicates. -/
theorem crossKeys_nodup (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).Nodup := by
  apply (List.pairwise_lt_finRange _).filterMap
  intro j k hj q hq q' hq' eq
  subst q'
  apply hj.ne
  apply (bodyOrder n b h s).symm.injective
  exact ((crossKey_iff u i _ q).mp hq).trans ((crossKey_iff u i _ q).mp hq').symm

/-- Reading the concrete supply assignment on the cut-lane list gives the exact native crossing stream. -/
theorem crossingStream_eq_keys (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    crossingStream b u i z = (crossKeys b u i s).map (fun q => z (q.1,i) q.2) := by
  rw [crossingStream,bodyPositions,List.ofFn_eq_map,List.filterMap_map,crossKeys,List.map_filterMap]
  apply List.filterMap_congr
  intro j _
  simp only [Function.comp_def]
  cases (bodyOrder n b h s).symm j with
  | inl q =>
    rcases q with ⟨e,k⟩
    simp only [ownedPosition,crossKey]
    split_ifs <;> rfl
  | inr q =>
    rcases q with ⟨⟨v,k⟩,a⟩
    by_cases hk : k=i
    · subst k
      simp only [ownedPosition,crossKey,ite_true]
      split_ifs <;> rfl
    · simp only [ownedPosition,crossKey,hk,ite_false]
      split_ifs <;> rfl

/-- The number of cut keys is exactly the selected payload. -/
theorem crossKeys_length (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (crossKeys b u i s).length = ∑ v : Vertex (n+1), payload (onEdge s) u.2 (v,i) := by
  have h := crossingStream_length (s := s) b u i (fun _ _ => false)
  rw [crossingStream_eq_keys,List.length_map] at h
  exact h

/-- A word of exactly the declared cut length has one and only one assignment
to the active cut bits. Its inverse reads the index of the lane in the native traversal. -/
noncomputable def crossingEquiv (b : ℕ) (u : Selector n K h) (i : Fin (n+1)) (s : ℕ) :
    (CrossLane u i s → Bool) ≃ {xs : List Bool // xs.length = (crossKeys b u i s).length} := by
  classical
  let ks := crossKeys b u i s
  let ord := List.Nodup.getEquivOfForallMemList ks (crossKeys_nodup ..) (crossKeys_mem b u i)
  refine ⟨fun f => ⟨ks.map f,by simp [ks]⟩,
    fun xs q => xs.val[(ord.symm q).val]'(by rw [xs.property]; exact (ord.symm q).isLt),?_,?_⟩
  · intro f
    funext q
    simp only [List.getElem_map]
    exact congrArg f (ord.apply_symm_apply q)
  · intro xs
    apply Subtype.ext
    apply List.ext_getElem (by simp [ks,xs.property])
    intro j hj _
    have hlt : j < ks.length := by simpa using hj
    have eq : ord.symm (ks[j]) = ⟨j,hlt⟩ := ord.symm_apply_apply ⟨j,hlt⟩
    simp [eq]

/-- Encoding in the cut-word equivalence preserves the actual table's crossing order. -/
theorem crossingEquiv_encode (b : ℕ) (u : Selector n K h) (i : Fin (n+1))
    (z : (e : Edge (n+1)) → Fin (payload (onEdge s) u.2 e) → Bool) :
    ((crossingEquiv b u i s) fun q => z (q.1,i) q.2).val = crossingStream b u i z :=
  (crossingStream_eq_keys ..).symm

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubeConstantArena

/-! # Placing the fixed cube lookup tables outside all routed input banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeConstants

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {n b h K s w : ℕ}

/-- Installing the fixed tables leaves every other input or scratch address intact. -/
theorem image_outside (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ) (old : ℕ → ℕ)
    (a : ℕ) (zero : a≠f.zeroAddr) (one : a≠f.oneAddr)
    (recipe : a<f.recipes ∨ f.recipes+(recipes n b h K s).length ≤ a)
    (numbers : a < idBase ∨ idBase+(ids id).length ≤ a) : image f idBase id old a = old a := by
  unfold image
  rw [Constants.image_outside _ _ _ _ numbers,Constants.image_outside _ _ _ _ recipe,
    Constants.image_outside _ _ _ _ (show a<f.oneAddr ∨ f.oneAddr+[1].length ≤ a by simp; omega),
    Constants.image_outside _ _ _ _ (show a<f.zeroAddr ∨ f.zeroAddr+[0].length ≤ a by simp; omega)]

/-- A routed bit held below the cube-constant arena survives the constant
initializer between transmission and the owned-group traversal. -/
theorem image_before (f : Frame) (idBase : ℕ) (id : TableEntry n b h K s → ℕ)
    (old : ℕ → ℕ) {base : ℕ} (fit : Fits f w base idBase id) (a : ℕ) (ha : a<f.zeroAddr) :
    image f idBase id old a = old a := by
  have h₁ := fit.zero
  have h₂ := fit.one
  have h₃ := fit.recipesRoom
  exact image_outside f idBase id old a (by omega) (by omega) (.inl (by omega)) (.inl (by omega))

/-- Four contiguous banks, followed by the first free word, with no padding
proportional to the processor length. -/
noncomputable def idBase (fresh n b h K s : ℕ) := fresh+2+(recipes n b h K s).length

/-- One-past address of all immutable finite cube tables. -/
noncomputable def arenaEnd (fresh : ℕ) (id : TableEntry n b h K s → ℕ) :=
  idBase fresh n b h K s+(ids id).length

/-- Preserve the dynamic descriptors and triples and set the fixed operands
to the actual chosen contiguous ranges. -/
noncomputable def inArena (f : Frame) (fresh n b h K s : ℕ) : Frame :=
  { f with
    zeroAddr := fresh
    oneAddr := fresh+1
    recipes := fresh+2
    width := argumentWidth n b h K s
    vertices := Fintype.card (Vertex (n+1)) }

/-- An input-length-independent bound on every immediate table value. -/
noncomputable def valueBound (id : TableEntry n b h K s → ℕ) :=
  (recipes n b h K s).sum+(ids id).sum

private theorem le_sum {x : ℕ} {xs : List ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    rw [List.mem_cons] at hx
    rw [List.sum_cons]
    rcases hx with rfl | hx
    · omega
    · exact (ih hx).trans (Nat.le_add_left _ _)

/-- The whole native installer fits once its end address and its fixed finite
maximum fit. The threshold on values is independent of processor length. -/
theorem inArena_fits (f : Frame) (fresh base : ℕ) (id : TableEntry n b h K s → ℕ)
    (frame : base+112 ≤ fresh) (address : arenaEnd fresh id < 2^w)
    (values : valueBound id < 2^w) :
    Fits (inArena f fresh n b h K s) w base (idBase fresh n b h K s) id := by
  refine ⟨frame,by simp [inArena],by simp [inArena],le_rfl,address,?_,?_⟩
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_right _ _)).trans_lt values
  · intro x hx
    exact ((le_sum hx).trans (Nat.le_add_left _ _)).trans_lt values

end RoutingISA.CubeConstants

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyCountChecked

/-! # Reindexing an accepted private count into the absolute external report bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyOperandArray

open VPVNP.TapeWord CellSparse DiagonalTallyCellReports

private theorem word_eq_value (bank : ℕ → Bool) (xs : List ℕ) :
    CellSparse.word bank xs=value (xs.map bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases e : bank a <;> simp [CellSparse.word,value,e,ih]

/-- The native count operand of a passing cell counts the corresponding observed
ID at its absolute external addresses. The cell check itself uses private-bank indices. -/
theorem Frame.count_pair_checked (f : Frame) (g : Fin f.gadgets) (base : ℕ) (bank : ℕ → Bool)
    (D : Directory) (fields : D.reportedCounts=countFields base f.gadgets f.width)
    (obs : List (Bool × Option ℕ)) (valid : countsValid bank D.reportedCounts obs) :
    (f.countRow g (fun j => bank (base+g.val*f.width+j.val))).pair =
      (f.parameters+g.val,(obs.filterMap Prod.snd).count g.val) := by
  rw [fields] at valid
  let a : Fin (countFields base f.gadgets f.width).length := ⟨g.val,by simp⟩
  have hg := valid.2 a
  simp [a,word_eq_value,countFields,List.map_ofFn,Function.comp_def] at hg
  rw [f.count_pair,hg]

end DiagonalTallyOperandArray

end BorderVNP
end Computability
end OAI

end
