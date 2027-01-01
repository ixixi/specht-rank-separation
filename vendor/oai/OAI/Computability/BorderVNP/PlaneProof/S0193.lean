module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0183
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0182
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0184
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0084

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeValue

/-! # The signed native evaluator on the true processor initialization

Returning traces can be counted using either structured execution or the fetched opcode
table whenever the code has no early accepting halt. The input to the charged machine
is the actual concatenation of literal, exterior and secondary-pin segments of the
processors, followed in memory by zeros. The bijections retain every instruction event.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM TeamContraction
open scoped BigOperators

variable {w : ℕ} (c : Code) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w)

/-- Structured returns and native acceptances indexed by their actual per-instruction
choice tapes are in bijection when success occurs at the fall-through halt. -/
noncomputable def returnAcceptEquiv (hc : c.withoutAccept = true) :
    Returns c pub mac s m ≃ NativeAccepts c pub mac s m := by
  let f (x : Returns c pub mac s m) : NativeAccepts c pub mac s m :=
    ⟨(x.val.1.map TeamRAM.Event.choices,x.val.1),x.property.execute⟩
  apply Equiv.ofBijective f
  constructor
  · intro x y eq
    have he : x.val.1 = y.val.1 := congrArg (fun z => z.val.2) eq
    obtain ⟨_,ht,hm⟩ := x.property.eq_of_shared_events y.property
      (tail := []) (tail' := []) (by simp only [List.append_nil,he])
    exact Subtype.ext (Prod.ext he (Prod.ext ht hm))
  · intro y
    obtain ⟨⟨z,mz,run⟩,ht⟩ := (Code.execute_iff_runs hc).mp y.property
    exact ⟨⟨(y.val.2,z,mz),run⟩,Subtype.ext (Prod.ext ht rfl)⟩

/-- The accepting history and its private choice tapes are exactly the recorded
history and its event-by-event choice projection. -/
theorem returnAcceptEquiv_val (hc : c.withoutAccept = true) (x : Returns c pub mac s m) :
    (returnAcceptEquiv c pub mac s m hc x).val = (x.val.1.map TeamRAM.Event.choices,x.val.1) := rfl

/-- Passing from returning traces with a final state to accepting traces preserves
the exact integer sum. -/
theorem nativeAccepts_eq_return_sum (hc : c.withoutAccept = true)
    [Fintype (Returns c pub mac s m)] [Fintype (NativeAccepts c pub mac s m)] :
    (∑ z : NativeAccepts c pub mac s m, pathWeight z.val.2) =
      ∑ x : Returns c pub mac s m, pathWeight x.val.1 := by
  rw [← (returnAcceptEquiv c pub mac s m hc).sum_comp (fun z => pathWeight z.val.2)]
  rfl

variable {L : Pins.Layout} (fields : Pins.ProcessorFields L)

/-- Initial shared memory on the literal, exterior and pin input of the processors. -/
def processorMemory (w : ℕ) : Memory w :=
  RAMMemory.initialMemory fields.header.length (TeamTapeInputEmit.headerWord w fields.header)

/-- The paper's charged machine input with the actual finite opcode table, entry PC
zero, live registers and full physical processor header. -/
def processorMachine : MachineInput w (TeamOpcode.State w (c.slots+1) 64) where
  program := c.program.fetch pub mac
  start := ⟨0,s⟩
  inputSize := fields.header.length
  header := TeamTapeInputEmit.headerWord w fields.header

variable (ticks burst clock : ℕ)

/-- The native paths at any cutoff are exactly the accepting traces that obey all
three physical budgets, even for a code with an early accepting instruction. -/
def boundedAcceptEquiv :
    {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock where
  toFun z := ⟨z.val.val.2,(TeamRAM.execute_spec z.val.property).2.2.symm ▸ z.val.property,z.property⟩
  invFun p := ⟨⟨(p.val.map TeamRAM.Event.choices,p.val),p.property.1⟩,p.property.2⟩
  left_inv z := Subtype.ext (Subtype.ext (Prod.ext (TeamRAM.execute_spec z.val.property).2.2 rfl))
  right_inv _ := rfl

variable (hc : c.withoutAccept = true)
    (budget : ∀ x : Returns c pub mac s (processorMemory fields w), Within ticks burst clock x.val.1)

/-- When each returning trace fits the charged budgets, dropping the redundant
tape and inserting its budget proof is an equivalence to the genuine RAM paths. -/
noncomputable def acceptNativePathEquiv :
    NativeAccepts c pub mac s (processorMemory fields w) ≃
      NativePath (processorMachine c pub mac s fields) ticks burst clock := by
  let e : NativeAccepts c pub mac s (processorMemory fields w) ≃
      {z : NativeAccepts c pub mac s (processorMemory fields w) // Within ticks burst clock z.val.2} :=
    { toFun z := ⟨z,by
        obtain ⟨⟨t,mt,run⟩,_⟩ := (Code.execute_iff_runs hc).mp z.property
        exact budget ⟨(z.val.2,t,mt),run⟩⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact e.trans (boundedAcceptEquiv c pub mac s fields ticks burst clock)

/-- The signed history itself is unchanged by passing to the native bounded path. -/
theorem acceptNativePathEquiv_events (z : NativeAccepts c pub mac s (processorMemory fields w)) :
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget z).val = z.val.2 := rfl

include hc budget

/-- The charged finite-path theorem also makes the unrestricted returning family
finite on this input once all of its traces satisfy the cutoff. -/
theorem processorReturns_finite : Finite (Returns c pub mac s (processorMemory fields w)) :=
  Finite.of_equiv _ ((returnAcceptEquiv c pub mac s (processorMemory fields w) hc).trans
    (acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget)).symm

/-- The actual charged native value equals the unrestricted signed sum over accepting
traces on the very same physical processor input. -/
theorem nativeValue_eq_accept_sum [Fintype (NativeAccepts c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ z : NativeAccepts c pub mac s (processorMemory fields w), pathWeight z.val.2 := by
  classical
  unfold nativeValue
  let := Fintype.ofFinite (NativePath (processorMachine c pub mac s fields) ticks burst clock)
  exact ((acceptNativePathEquiv c pub mac s fields ticks burst clock hc budget).sum_comp
    (fun z => pathWeight z.val)).symm

/-- The charged machine value is the signed sum of structured returns with their
true chronological trace, post-registers and post-memory. -/
theorem nativeValue_eq_return_sum [Fintype (Returns c pub mac s (processorMemory fields w))] :
    nativeValue (processorMachine c pub mac s fields) ticks burst clock =
      ∑ x : Returns c pub mac s (processorMemory fields w), pathWeight x.val.1 := by
  let := Fintype.ofEquiv _ (returnAcceptEquiv c pub mac s (processorMemory fields w) hc)
  exact (nativeValue_eq_accept_sum c pub mac s fields ticks burst clock hc budget).trans
    (nativeAccepts_eq_return_sum c pub mac s _ hc)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSelection

/-! # The signed path value of the native evaluator selector

The saved broadcast bit determines one branch. The selector preserves every accepted
choice tape, final outcome and path sign, charging only its load and conditional jump.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM TeamContraction
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem tape_eq {c : Code} {s : Bank w} {m : Memory w} (z : NativeAccepts c pub macros s m) :
    z.val.2.map TeamRAM.Event.choices = z.val.1 := (TeamRAM.execute_spec z.property).2.2

private theorem eq_of_events {c : Code} {s : Bank w} {m : Memory w}
    {a b : NativeAccepts c pub macros s m} (h : a.val.2 = b.val.2) : a = b :=
  Subtype.ext (Prod.ext ((tape_eq a).symm.trans (by rw [h, tape_eq b])) h)

/-- The body selected by the word actually read at the first position of the saved prefix. -/
def selected (f : BroadcastFrame) (eval : Code) (m : Memory w) : Code :=
  if (m f.dst).val = 0 then unit else eval

private theorem selected_fallsThrough (f : BroadcastFrame) {eval : Code} (m : Memory w)
    (he : eval.withoutAccept = true) : (selected f eval m).withoutAccept = true := by
  unfold selected
  split <;> first | decide | exact he

private theorem select_fallsThrough {eval : Code} (he : eval.withoutAccept = true) :
    (select eval).withoutAccept = true := by
  simp only [select,Code.withoutAccept,show unit.withoutAccept = true by decide,he,Bool.and_self]

/-- The actual two unsigned dispatch events followed by the original branch history. -/
def dispatchEvents (f : BroadcastFrame) (m : Memory w) (es : List (TeamRAM.Event w)) :
    List (TeamRAM.Event w) := branchRead f.dst m :: tick w :: es

private def enterSelector (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    NativeAccepts (select eval) pub macros s m := by
  let es := dispatchEvents f m z.val.2
  refine ⟨⟨es.map TeamRAM.Event.choices,es⟩,?_⟩
  obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (selected_fallsThrough f m he)).mp z.property
  exact ((select_iff f eval s m h).mpr ⟨_,rfl,r⟩).execute

/-- The complete selector and its genuinely chosen branch have the same accepting paths
including all private choice blocks. Only two initial deterministic events are added. -/
noncomputable def selectorEquiv (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true) :
    NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m ≃
      NativeAccepts (select eval) pub macros s m := by
  refine Equiv.ofBijective (enterSelector f h he) ⟨?_,?_⟩
  · intro a b eq
    apply eq_of_events
    have same : dispatchEvents f m a.val.2 = dispatchEvents f m b.val.2 :=
      congrArg (fun z => z.val.2) eq
    simpa only [dispatchEvents,List.cons.injEq,true_and] using same
  · intro z
    obtain ⟨⟨t,mt,r⟩,_⟩ := (Code.execute_iff_runs (select_fallsThrough he)).mp z.property
    obtain ⟨fs,eq,next⟩ := (select_iff f eval s m h).mp r
    exact ⟨⟨⟨_,fs⟩,next.execute⟩,eq_of_events eq.symm⟩

/-- The event-list projection of the dispatch bijection. -/
theorem selectorEquiv_events (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    (z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m) :
    ((selectorEquiv f h he) z).val.2 = dispatchEvents f m z.val.2 := rfl

/-- Dispatch preserves all per-path signs even if the selected branch contains private calls. -/
theorem selector_signed (f : BroadcastFrame) {eval : Code} {s : Bank w} {m : Memory w}
    (h : f.Stable (readings s)) (he : eval.withoutAccept = true)
    [Fintype (NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m)]
    [Fintype (NativeAccepts (select eval) pub macros s m)] :
    (∑ z : NativeAccepts (select eval) pub macros s m, pathWeight z.val.2) =
      ∑ z : NativeAccepts (selected f eval m) pub macros (Function.update s 10 (m f.dst)) m, pathWeight z.val.2 := by
  rw [← (selectorEquiv f h he).sum_comp (fun z => pathWeight z.val.2)]
  apply Finset.sum_congr rfl
  intro z _
  rw [selectorEquiv_events]
  simp [dispatchEvents,pathWeight,branchRead,tick,TeamRAM.Sign.value]

/-- Every actually accepted unit history has path weight one. -/
theorem unit_weight {s : Bank w} {m : Memory w} (z : NativeAccepts unit pub macros s m) :
    pathWeight z.val.2 = 1 := by
  obtain ⟨⟨_,_,r⟩,_⟩ := (Code.execute_iff_runs (c := unit) (by decide)).mp z.property
  have plus := (unit_trace r).2
  generalize he : z.val.2 = es at plus ⊢
  clear he
  induction es with
  | nil => rfl
  | cons a es ih =>
    change (a.sign.value * pathWeight es) = 1
    rw [plus a (by simp)]
    exact (one_mul _).trans (ih (fun e h => plus e (by simp [h])))

/-- The total signed unit contribution is the Boolean indicator of the physical test. -/
theorem unit_signed {s : Bank w} {m : Memory w} {bound : ℕ} {test : Prop} [Decidable test]
    (h : NativeLinkCheck pub macros unit s m bound test) [Fintype (NativeAccepts unit pub macros s m)] :
    (∑ z : NativeAccepts unit pub macros s m, pathWeight z.val.2) = if test then 1 else 0 := by
  simp only [unit_weight,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
  rw [← Nat.card_eq_fintype_card,native_check_card h (by decide) (by decide)]
  split <;> rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryOutputStaged

/-! # Complete native geometry frame evaluation

A single literal packet supplies the gate table, input addresses and all output
references. The machine evaluates the shared table once, checks its validity
wire, and packs every selected word. Geometry inputs are public, so the
returning execution is unique even on arbitrary ambient choice tapes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA
open GeometryFrameEncoding DiagonalResidueRAM

variable {w u o b : ℕ}

/-- Count the words encoding the header, program, input list, and output directory. -/
def packetCount (u k o b : ℕ) : ℕ := 6+3*k+u+(o*b+1)

/-- The whole geometry stage on the ordinary native ISA. -/
def staged : Code := .seq GeometryAdvicePrepare.stage code

/-- Exact cost including unpacking, shared gate evaluation, and output scatter. -/
def stagedTicks (w u k o b : ℕ) : ℕ :=
  GeometryAdvicePrepare.stageTicks u k (packetCount u k o b) w + ticks o b

/-- The instruction bound charges each literal bit, gate, query bit and output bit. -/
theorem stagedTicks_le (w u k o b : ℕ) : stagedTicks w u k o b ≤
    8*packetCount u k o b*(w+1) + 7*u + 14*k + 15*o*(b+1) + 97 := by
  have hp := DiagonalTallyBits.ticks_le (packetCount u k o b) w
  have hs := ticks_le o b
  unfold stagedTicks GeometryAdvicePrepare.stageTicks GeometryAdvicePrepare.prepareTicks
  omega

/-- The concrete placements used by the two stages. -/
structure Placement (pub : Arg → Word w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) : Prop where
  /-- All input and program bytes fit the staging layout. -/
  input : GeometryAdvicePrepare.Layout base start dense src t.size w (packetCount u t.size o b)
  /-- Output packing uses a bounded and disjoint workspace. -/
  output : l.Fits w
  /-- One result word for each requested output. -/
  count : l.count = o
  /-- The declared word width is the geometry pin width. -/
  width : l.width = b
  /-- The output references follow the ordinary gate and input packet. -/
  directory : l.refs = start+(6+3*t.size+u)
  /-- The temporary gather cannot overwrite any output source. -/
  temporary : l.temp+o*b ≤ base ∨ gateBase base u 0+t.size ≤ l.temp
  /-- The complete geometry header fits in physical address space. -/
  frameFit : (pub 0).val+108 < 2^w
  /-- Each output header field survives packet materialization and gate evaluation. -/
  frameOutside : ∀ i, 104 ≤ i → i ≤ 108 →
    ((pub 0).val+i < base ∨ gateBase base u 0+t.size ≤ (pub 0).val+i) ∧
    ((pub 0).val+i < start ∨ start+packetCount u t.size o b ≤ (pub 0).val+i)

/-- The packed gate and output advice and the input query exist at real memory addresses. -/
structure Input (pub : Arg → Word w) (m : Memory w) (l : Layout) (base start dense : ℕ)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- The first packer reads its four true frame words. -/
  packFrame : GeometryAdvicePrepare.frame98 pub m dense start (packetCount u t.size o b)
  /-- The output processor reads its five true frame words. -/
  outputFrame : l.loaded pub m
  /-- The delivered literal packet holds the gate records and the appended output directory. -/
  bits : DiagonalTallyBits.WordsAt m dense
    ((payload w base start t.circuit src ++ referenceWords w base t).map BurstRAM.wordBits)
  /-- The indirect input list points to the actual query bits. -/
  sources : ∀ i, m (src i) = wordBit w (x i)

/-- The complete output array and all memory outside the four writable intervals. -/
structure Result (m mz : Memory w) (l : Layout) (base start : ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool) : Prop where
  /-- Packed word values agree with the original high-to-low geometry bit numbering. -/
  words : ∀ i : Fin o, mz (l.dest+i.val) =
    word w (ParseBatchSort.value fun j => (t.bit i j).read id (Sum.elim x Fin.elim0)
      (t.program.run (Sum.elim x Fin.elim0)))
  /-- Valuations, packet words, gather bits and packed outputs are the sole mutable regions. -/
  outside : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
    (a < start ∨ start+packetCount u t.size o b ≤ a) →
    (a < l.temp ∨ l.temp+o*b ≤ a) → (a < l.dest ∨ l.dest+o ≤ a) → mz a = m a

private theorem stage_inputs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    ∃ z mz, Exact pub mac GeometryAdvicePrepare.stage s m []
      (GeometryAdvicePrepare.stageTicks u t.size (packetCount u t.size o b) w) z mz ∧
      l.loaded pub mz ∧ Words mz l.refs (referenceWords w base t) ∧
      Knows base x Fin.elim0 (t.program.run (Sum.elim x Fin.elim0)) mz ∧
      ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
  obtain ⟨z,mz,r,_,_,known,packet,keep⟩ := GeometryAdvicePrepare.stage_runs pub mac s m base start dense src
    t.circuit x (referenceWords w base t)
    (by simpa [packetCount] using L.input) (by have := L.frameFit; omega)
    (by simpa [packetCount] using h.packFrame) h.bits h.sources
  have keep' : ∀ a, (a < base ∨ gateBase base u 0+t.size ≤ a) →
        (a < start ∨ start+packetCount u t.size o b ≤ a) → mz a = m a := by
    simpa only [packetCount,referenceWords_length] using keep
  have field (i : ℕ) (lo : 104 ≤ i) (hi : i ≤ 108) : mz ((pub 0).val+i) = m ((pub 0).val+i) :=
    keep' _ (L.frameOutside i lo hi).1 (L.frameOutside i lo hi).2
  refine ⟨z,mz,by simpa only [packetCount,referenceWords_length] using r,?_,?_,known,keep'⟩
  · unfold Layout.loaded
    simp only [field 104 (by decide) (by decide),field 105 (by decide) (by decide),
      field 106 (by decide) (by decide),field 107 (by decide) (by decide),field 108 (by decide) (by decide)]
    exact h.outputFrame
  · simpa only [L.directory,payload_length] using (Words.append packet).2

/-- All geometrical words are obtained by native execution of the staged literal reader,
with no choices and a single gate scan for all result coordinates. -/
theorem staged_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (valid : validBit t (Sum.elim x Fin.elim0) = true) :
    ∃ z mz, Exact pub mac staged s m [] (stagedTicks w u t.size o b) z mz ∧ Result m mz l base start t x := by
  obtain ⟨a,ma,pre,frame,refs,knows,keep⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  obtain ⟨z,run⟩ := table_runs pub mac a ma l base t x Fin.elim0 L.count L.width L.output frame
    L.frameFit refs knows fit L.temporary valid
  let ys := chunks t (Sum.elim x Fin.elim0)
  refine ⟨z,resultMemory ma l ys,?_,?_⟩
  · simpa only [staged,stagedTicks,L.count,L.width,List.nil_append] using pre.seq run
  · constructor
    · intro i
      exact (resultMemory_word ma l ys ⟨i.val,by simp [ys]⟩).trans
        (congrArg (word w) (chunk_value t _ i))
    · intro j hv hp ht hd
      exact (resultMemory_outside ma l ys j (by simpa [ys] using hd)
        (by simpa only [ys,chunks_flatten_length] using ht)).trans (keep j hv hp)

/-- A false validity bit admits no execution through the complete geometry stage.
The shared gate evaluator consumes zero private guesses on its unique returning path. -/
theorem staged_invalid_no_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x)
    (invalid : validBit t (Sum.elim x Fin.elim0) = false) {es z mz} :
    ¬ Runs pub mac staged s m es z mz := by
  obtain ⟨a,ma,⟨ds,pre,tr⟩,frame,refs,knows,_⟩ := stage_inputs pub mac s m l base start dense src t x L h
  have fit : gateBase base u 0+t.size ≤ 2^w :=
    L.input.valuation.trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right ..) L.input.packed))
  intro r
  cases r with
  | atom atomic => cases atomic
  | seq first rest =>
    rename_i ds' z' m' fs
    obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c := GeometryAdvicePrepare.stage) (by decide) pre first
      (tail := ds'.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact table_invalid_no_run pub mac _ _ l base t x Fin.elim0 L.output frame
      L.frameFit refs knows fit invalid rest

set_option maxRecDepth 4000 in
/-- On a valid packet, native execution accepts exactly the unique chronological
trace supplied by the returning no-choice path, including the previous value of each store. -/
theorem staged_execute_iff {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz n} (r : Runs pub mac staged s m es z mz) (tr : TraceOK es [] n)
    (tape : List (List Bool)) (fs : List (TeamRAM.Event w)) :
    TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some fs ↔
      fs = es ∧ tape = es.map TeamRAM.Event.choices := by
  rw [Code.execute_iff_runs (c := staged) (by decide)]
  constructor
  · rintro ⟨⟨_,_,run⟩,rfl⟩
    obtain ⟨rfl,_,_⟩ := unique_returns (c := staged) (by decide) r run
      (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by rw [tr.2.1]; simp)
    exact ⟨rfl,rfl⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨⟨z,mz,r⟩,rfl⟩

/-- A native accepting event stream exists exactly when the circuit's validity
output is true, with all circuit inputs supplied by the shared placement. -/
theorem staged_accepts_iff (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (base start dense : ℕ) (src : Fin u → ℕ)
    (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (L : Placement pub l base start dense src t) (h : Input pub m l base start dense src t x) :
    (∃ tape es, TeamRAM.execute (staged.program.fetch pub mac) ⟨0,s⟩ m tape = some es) ↔
      validBit t (Sum.elim x Fin.elim0) = true := by
  constructor
  · rintro ⟨_,_,he⟩
    obtain ⟨⟨_,_,run⟩,_⟩ := (Code.execute_iff_runs (c := staged) (by decide)).mp he
    cases hflag : validBit t (Sum.elim x Fin.elim0) with
    | false => exact (staged_invalid_no_run pub mac s m l base start dense src t x L h hflag run).elim
    | true => rfl
  · intro hflag
    obtain ⟨_,_,⟨es,run,_⟩,_⟩ := staged_runs pub mac s m l base start dense src t x L h hflag
    exact ⟨_,es,run.execute⟩

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSafeAllocation

/-! # Read-only schedule allocation and the exact sender acceptance condition -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Exclusive upper bound on the routing frame, cubic offsets and oriented totals. -/
def scheduleCeiling (pub : Arg → ℕ) (mem : ℕ → ℕ) (R : ℕ) : ℕ :=
  max (pub 0+26) (max (frameField pub mem 17+R^3) (frameField pub mem 18+R^2))

private theorem two_digits_lt {a b R : ℕ} (ha : a < R) (hb : b < R) : a*R+b < R^2 :=
  calc a*R+b < a*R+R := Nat.add_lt_add_left hb _
       _ = (a+1)*R := (Nat.succ_mul ..).symm
       _ ≤ R^2 := by simpa only [pow_two] using Nat.mul_le_mul_right R ha

/-- All actually addressed schedule words lie below the aggregate allocation bound. -/
theorem scheduleRead_lt_ceiling {pub : Arg → ℕ} {mem : ℕ → ℕ} {R a : ℕ}
    (hr : scheduleRead pub mem R a) : a < scheduleCeiling pub mem R := by
  rcases hr with ⟨i,hi,rfl⟩ | ⟨u,v,j,rfl⟩ | ⟨u,v,rfl⟩
  · unfold scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    have span : (u.val*R+v.val)*R+j.val < R^3 :=
      calc (u.val*R+v.val)*R+j.val < (u.val*R+v.val)*R+R := Nat.add_lt_add_left j.isLt _
           _ = (u.val*R+v.val+1)*R := (Nat.succ_mul ..).symm
           _ ≤ R^3 := by simpa only [pow_succ R 2] using Nat.mul_le_mul_right R uv
    unfold tripleIndex scheduleCeiling
    omega
  · have uv := two_digits_lt u.isLt v.isLt
    unfold pairIndex scheduleCeiling
    omega

/-- Placing the written cell-input ranges after the routing tables establishes
disjointness for every intermediate lookup without any hypothesis about its execution. -/
theorem Range.scheduleSeparated_of_above (r : Range w) (self : Word w) (pub : Arg → Word w)
    (m : Memory w) (teams : ℕ)
    (bounds : ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
      scheduleCeiling (readings pub) (readings m) teams ≤ (r.bank self d).val ∧
        (r.bank self d).val+r.width.val ≤ 2^w) : r.scheduleSeparated self pub m teams := by
  intro mode sel d hd
  obtain ⟨lo, fit⟩ := bounds mode sel d hd
  exact ⟨fit, fun _ h => Or.inl ((scheduleRead_lt_ceiling h).trans_le lo)⟩

/-- Any accepted row forces the explicit physical sender checks, bit for bit. -/
theorem Range.senderMatches_of_allowed {r : Range w} {self : Word w} {pub : Arg → Word w}
    {m : Memory w} {bits : ℕ → Bool} (ok : r.allowed self pub m bits)
    (fit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w) :
    r.senderMatches self pub m := by
  intro hs j hj
  obtain ⟨role, sel, permits⟩ := ok
  have hr : role = some .sendData := Option.some.inj (sel.symm.trans hs)
  let t := Function.update (r.bank self) (16 : Reg) (Fin.ofNat _ j)
  have row : rangeBank t = r := by cases r; rfl
  have permit := permits .sendData hr j hj t row rfl rfl rfl (Function.update_self ..)
  rw [rangeMemory_send] at permit
  have matchBit := permit.2
  have ht : (t 16).val = j := by rw [show t 16 = Fin.ofNat _ j from Function.update_self ..,
    Fin.val_ofNat, Nat.mod_eq_of_lt (hj.trans r.width.isLt)]
  have h12 : (t 12).val = r.source.val := rfl
  have h10 : (t 10).val = r.teamB.val := rfl
  have h15 : (t 15).val = r.ordinal.val := rfl
  rw [Fin.val_add, h12, ht, Nat.mod_eq_of_lt (by have := fit hs; omega), endpointNat_eq] at matchBit
  simpa only [Range.senderAddress, h10, h15, ht] using matchBit

/-- Under the checked schedule and numeric allocations, the sole remaining acceptance
condition is comparison with the prescribed source bits on a transmitting team. -/
theorem Range.allowed_iff_senderMatches {f : BroadcastFrame} {width : Fin f.teams → Fin f.teams → ℕ}
    {pub : Arg → Word w} {m : Memory w} {r : Range w} (a : Schedule f width pub m)
    (span : ScheduledRange f width r) (self : Word w) (hs : self.val = f.team)
    (kind : r.kind = 0 ∨ r.kind = 1) (sep : r.scheduleSeparated self pub m f.teams)
    (sourceFit : r.selected self = some (some .sendData) → r.source.val+r.width.val ≤ 2^w)
    (bits : ℕ → Bool) : r.allowed self pub m bits ↔ r.senderMatches self pub m :=
  ⟨fun h => Range.senderMatches_of_allowed h sourceFit, fun h =>
    r.allowed_of_tables a span self hs kind sep sourceFit h bits⟩

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionImageDirectory

/-! # Reading the scheduler's physical directory throughout transmission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0184 (addFieldVal cursorVal)

variable {l : TableLayout} {row : ℕ → TableRow} {w : ℕ} {before : ℕ → ℕ} {m : Memory w}

private theorem frame_slot (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) {j : ℕ} (hj : j < 21) :
    (directoryFrame pub m (Fin.ofNat _ j)).val = before (l.frame + j) := by
  have inside := l.contains_offset (a := .frame) hj
  have hfit : l.frame + j < 2^w := al.address inside
  have addr := addFieldVal (pub 0) j (hf ▸ hfit)
  change readings m (pub 0 + Fin.ofNat _ j).val = _
  rw [addr,hf]
  exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
    (al.separate .frame .ordinals _ (by decide) inside)
    (al.separate .frame .offsets _ (by decide) inside) (al.separate .frame .used _ (by decide) inside)

/-- The count read by the transmission setup is the actual scheduler's record count. -/
theorem image_count (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    (directoryFrame pub m 13).val = l.count :=
  (frame_slot image al pub hf (j := 13) (by decide)).trans loaded.2.2.1

/-- The descriptor cursor starts at the base of the allocated seven-word records. -/
theorem image_records (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 12 = Fin.ofNat _ l.records := by
  have h : (directoryFrame pub m 12).val = l.records :=
    (frame_slot image al pub hf (j := 12) (by decide)).trans loaded.2.1
  rw [← h, Fin.ofNat_val_eq_self]

/-- The separate ordinal cursor starts at its allocated base. -/
theorem image_ordinals (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before) :
    directoryFrame pub m 20 = Fin.ofNat _ l.ordinals := by
  have h : (directoryFrame pub m 20).val = l.ordinals :=
    (frame_slot image al pub hf (j := 20) (by decide)).trans loaded.2.2.2.2.2.2
  rw [← h, Fin.ofNat_val_eq_self]

/-- Each local destination interval fits a machine word and excludes the descriptor
and ordinal arrays. A pure sender has no destination to check. -/
def Range.directorySeparated (r : Range w) (self : Word w) (l : TableLayout) : Prop :=
  ∀ mode, r.selected self = some (some mode) → ∀ d ∈ mode.destinations,
    (r.bank self d).val+r.width.val ≤ 2^w ∧ ∀ a, l.contains .records a ∨ l.contains .ordinals a →
      a < (r.bank self d).val ∨ (r.bank self d).val+r.width.val ≤ a

private theorem prefix_at (rows : ℕ → Range w) (self : Word w) (pub : Arg → Word w)
    (bits : ℕ → ℕ → Bool) (k : ℕ) (a : ℕ) (inside : l.contains .records a ∨ l.contains .ordinals a)
    (sep : ∀ i < k, (rows i).directorySeparated self l) :
    tableMemory rows self pub m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [tableMemory,Range.apply]
    have prior := ih (fun i hi => sep i (hi.trans k.lt_succ_self))
    cases sel : (rows k).selected self with
    | none => exact prior
    | some role =>
      cases role with
      | none => exact prior
      | some mode =>
        let r := rows k
        have h := sep k k.lt_succ_self mode sel
        exact (rangeMemory_eq_of_outside mode pub (r.bank self) _ _ r.width.val a
          (fun d hd => (h d hd).1) (fun d hd => (h d hd).2 a inside)).trans prior

/-- At every iteration the physical load from the current memory reads the original
seven record words and the ordinal installed by the scheduler. -/
theorem image_directory (image : l.Image row before (readings m)) (al : l.Allocated w)
    (pub : Arg → Word w) (hf : (pub 0).val = l.frame) (loaded : l.frameFields before)
    (sep : ∀ j < l.count, (tableRange l m j).directorySeparated (directoryFrame pub m 0) l)
    (bits : ℕ → ℕ → Bool) (i : ℕ) (hi : i < (directoryFrame pub m 13).val) :
    rangeAt (tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i)
      (cursorAt (directoryFrame pub m 12) 7 i) (cursorAt (directoryFrame pub m 20) 1 i) = tableRange l m i := by
  rw [image_count image al pub hf loaded] at hi
  rw [image_records image al pub hf loaded, image_ordinals image al pub hf loaded]
  let base : Word w := cursorAt (Fin.ofNat _ l.records) 7 i
  let ord : Word w := cursorAt (Fin.ofNat _ l.ordinals) 1 i
  let M := tableMemory (tableRange l m) (directoryFrame pub m 0) pub m bits i
  have stay (a : ℕ) (h : l.contains .records a ∨ l.contains .ordinals a) : M a = m a :=
    prefix_at _ _ _ bits i a h (fun j hj => sep j (hj.trans hi))
  have fieldAddr (k : Fin 7) : l.contains .records (7*i+l.records+k.val) := l.contains_record hi k.isLt
  have baseVal : base.val = 7*i+l.records := by
    have room := al.address (fieldAddr 0)
    have bound : l.records+i*7 < 2^w := by omega
    exact (cursorVal l.records 7 i bound).trans (by omega)
  have first : M base.val = m base.val := by
    rw [baseVal]
    exact stay _ (Or.inl (by simpa using fieldAddr 0))
  have field (k : Fin 7) : M (base + Fin.ofNat _ k.val).val = m (base + Fin.ofNat _ k.val).val := by
    have addr := fieldAddr k
    have bound := al.address addr
    rw [addFieldVal base k.val (baseVal ▸ bound),baseVal]
    exact stay _ (Or.inl addr)
  have ordinal : M ord.val = m ord.val := by
    have inside := l.contains_offset (a := .ordinals) hi
    have bound : l.ordinals+i*1 < 2^w := by simpa only [TableLayout.base, Nat.mul_one] using al.address inside
    have val : ord.val = l.ordinals+i := (cursorVal l.ordinals 1 i bound).trans (by rw [Nat.mul_one])
    rw [val]
    exact stay _ (Or.inr inside)
  change rangeAt M base ord = rangeAt m base ord
  unfold rangeAt
  congr 1
  · exact field 1
  · exact field 2
  · exact field 3
  · exact field 4
  · exact field 5
  · exact field 6

end RoutingISA.Transmission

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterLayout

/-! # Actual public pointers for restoring each cell's external cable inputs

The directed-bin prefix and the canonical pair metadata determine the source.
The supplied two-sided physical slot directory determines the destination.
A team touches a bit only at a crossing endpoint of a cell that it owns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Physical bases and sizes of the inputs to the final host-cable scatter. -/
structure Layout where
  /-- Common public frame. -/
  frame : ℕ
  /-- Three-word cable directory. -/
  cables : ℕ
  /-- Number of cable rows. -/
  count : ℕ
  /-- Per-cell chosen label. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Within-bin starting ordinal per cable. -/
  ordinals : ℕ
  /-- Two words per cell, its owner and external bit-bank base. -/
  cells : ℕ
  /-- Two relative external offsets per cable, in source/destination order. -/
  relative : ℕ
  /-- Kind, first packet and antipodal vertex number per ordered label pair. -/
  pairs : ℕ
  /-- Base of the padded singleton bit array. -/
  singles : ℕ
  /-- Base of the packet bit banks. -/
  packets : ℕ
  /-- Number of blocks per directed pair. -/
  blocks : ℕ
  /-- Fixed block width. -/
  bc : ℕ
  /-- Uniform packet bank width. -/
  bankWidth : ℕ
  /-- Number of selector bits before the demand-end slots. -/
  selectorWidth : ℕ
  /-- Executing physical team. -/
  team : ℕ

/-- Persistent native registers occupied by the public configuration. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => l.cables | 5 => l.count | 6 => l.labels
  | 7 => l.alphabet | 8 => l.ordinals | 9 => l.cells | 10 => l.relative | 11 => l.pairs | 12 => l.singles
  | 24 => l.packets | 25 => l.blocks | 26 => l.bc | 27 => l.bankWidth | 28 => l.selectorWidth | 29 => l.team
  | _ => 0

/-- Configuration words already loaded from the public frame. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, (j.val ≤ 12 ∨ 24 ≤ j.val ∧ j.val ≤ 29) → z.reg j = l.regValue j.val

/-- Endpoint cell in the real cable directory. -/
def Layout.cell (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cables+3*i+side.toNat)

/-- Width of the real cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- The directed ordered-label key read from the two chosen labels. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.cell m i false)*l.alphabet+m (l.labels+l.cell m i true)

/-- The corresponding endpoint's physical owner. -/
def Layout.owner (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) := m (l.cells+2*l.cell m i side)

/-- Test before entering the bit loop, retaining arbitrary padding rows and internal cell cables. -/
def Layout.Owned (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Prop :=
  l.width m i ≠ 0 ∧ l.cell m i false ≠ l.cell m i true ∧ l.owner m i side = l.team

instance (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : Decidable (l.Owned m i side) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The absolute start of this cable's exterior interval in its endpoint's cell. -/
def Layout.dest (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  m (l.cells+2*l.cell m i side+1) + m (l.relative+2*i+side.toNat)

/-- Read the appropriate singleton slot or packet's antipodal demand end, using the
within-pair ordinal, packet block division and the two public endpoint orientations. -/
def Layout.source (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) (j : ℕ) :=
  let k := l.key m i
  let a := l.pairs+3*k
  let ord := m (l.ordinals+i)+j
  if m a = 0 then l.singles + k*(l.blocks*l.bc) + ord else
    l.packets+(m (a+1)+ord/l.bc)*l.bankWidth+l.selectorWidth+
      (2*m (a+2)+side.toNat)*l.bc+ord%l.bc

/-- Header and metadata reads needed before the bit loop. -/
def Layout.rowReads (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) : List ℕ :=
  let c := l.cell m i side
  let a := l.pairs+3*l.key m i
  [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,l.cells+2*c,l.cells+2*c+1,
   l.relative+2*i+side.toNat,l.labels+l.cell m i false,l.labels+l.cell m i true,
   l.ordinals+i,a,a+1,a+2]

/-- Input metadata and source-bit addresses whose initial values are retained throughout the pass. -/
def Layout.Input (l : Layout) (m : ℕ → ℕ) (a : ℕ) : Prop :=
  ∃ i < l.count, ∃ side : Bool, a ∈ l.rowReads m i side ∨
    (l.Owned m i side ∧ ∃ j < l.width m i, a = l.source m i side j)

/-- Memory agrees with the input on all future directory and bit-source reads. -/
def Layout.Frozen (l : Layout) (before mem : ℕ → ℕ) : Prop :=
  ∀ a, l.Input before a → mem a = before a

/-- One endpoint pass copies only its actual contiguous interval. -/
def Layout.copyEnd (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) (side : Bool) (a : ℕ) :=
  if l.Owned before i side ∧ l.dest before i side ≤ a ∧ a < l.dest before i side+l.width before i
  then before (l.source before i side (a-l.dest before i side)) else mem a

/-- Entire memory after scanning the first `i` cables and visiting both endpoints. -/
def Layout.prefix (l : Layout) (before : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => before
  | i+1 => l.copyEnd before (l.copyEnd before (l.prefix before i) i false) i true

/-- Count of physical bit copies at an endpoint, including zero copies for nonowned or internal cables. -/
def Layout.bits (l : Layout) (m : ℕ → ℕ) (i : ℕ) (side : Bool) :=
  if l.Owned m i side then l.width m i else 0

/-- Total bit work is the incident width of crossing endpoints assigned to this team. -/
def Layout.incident (l : Layout) (m : ℕ → ℕ) :=
  ∑ i ∈ Finset.range l.count, (l.bits m i false + l.bits m i true)

/-- Finite word and separation conditions for the native cable pass. The source bits
and dynamic metadata avoid the written external interval of every owned endpoint. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Positive block and packet width allow the native division and products. -/
  positive : 0 < l.bc ∧ 0 < l.bankWidth
  /-- The loop's terminal counter fits. -/
  countFit : l.count < 2^w
  /-- The three-word directory fits. -/
  directory : l.cables+3*l.count ≤ 2^w
  /-- The selected owner's table is readable even for nonowned live endpoints. -/
  ownerFit : ∀ i < l.count, ∀ side, l.width m i ≠ 0 → l.cell m i false ≠ l.cell m i true →
    l.cells+2*l.cell m i side < 2^w
  /-- Metadata reads of owned endpoints fit. -/
  rowFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a ∈ l.rowReads m i side, a < 2^w
  /-- Absolute source address of every copied bit fits. -/
  sourceFit : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ j < l.width m i, l.source m i side j < 2^w
  /-- Padded bin stride and the starting-ordinal counter fit even at zero key. -/
  stride : l.blocks*l.bc < 2^w
  /-- Starting ordinal plus the occupied width stays in the padded interval. -/
  ordFit : ∀ i < l.count, ∀ side, l.Owned m i side → m (l.ordinals+i)+l.width m i ≤ l.blocks*l.bc
  /-- Each written interval is addressable. -/
  destFit : ∀ i < l.count, ∀ side, l.Owned m i side → l.dest m i side+l.width m i ≤ 2^w
  /-- All metadata and source bits lie outside every actual write interval. -/
  disjoint : ∀ i < l.count, ∀ side, l.Owned m i side → ∀ a, l.Input m a →
    a < l.dest m i side ∨ l.dest m i side+l.width m i ≤ a

/-- One copied destination interval preserves every immutable metadata and source word. -/
theorem Layout.Frozen.copyEnd {l : Layout} {w i : ℕ} {before mem : ℕ → ℕ} (h : l.Frozen before mem)
    (fit : l.Fits w before) (hi : i < l.count) (side : Bool) : l.Frozen before (l.copyEnd before mem i side) := by
  intro a ha
  by_cases ho : l.Owned before i side
  · have hx := fit.disjoint i hi side ho a ha
    simp only [Layout.copyEnd,ho,true_and]
    rw [ite_eq_right (by omega)]
    exact h a ha
  · simp only [Layout.copyEnd,ho,false_and,ite_false]
    exact h a ha

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRowsSetup

/-! # Reading the real group, declaration and bank frames before shared-row emission -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The actual public layout produced by the data, declaration and group-assignment passes. -/
structure Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop where
  /-- Record buffer and the number of already written data rows. -/
  records : mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.dataCount
  /-- Alphabet size and cube dimension. -/
  shape : mem (l.frame+59) = l.groups ∧ mem (l.frame+60) = l.axes
  /-- Declaration header pointer. -/
  declaration : mem (l.frame+63) = l.header
  /-- The public base of the owner map. -/
  owners : mem (l.frame+77) = l.owners
  /-- Ordered pair-bank base and address stride. -/
  views : mem (l.frame+85) = l.banks ∧ mem (l.frame+86) = l.stride
  /-- Crossing-width matrix, chosen coordinate and fixed selector length. -/
  header : mem (l.header+1) = l.lengths ∧ mem (l.header+5) = l.axis ∧ mem (l.header+6) = l.selectors

/-- Indirect lookup inside the declaration header, whose base is in register 27. -/
def indirect (dst : Reg) (field : Word 8) : Code :=
  .block [.constant 63 field,.binary .add 62 27 63,.load dst 62]

private theorem indirect_eval (dst : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (indirect dst f).fixedEval pub z =
      ⟨Function.update (Function.update (Function.update z.reg 63 f.val) 62 (z.reg 27+f.val))
        dst (z.mem (z.reg 27+f.val)),z.mem⟩ := by
  simp (config := {decide := true}) [indirect,Code.block,Code.fixedEval,Code.evalNat,addressOp]

/-- Load all twelve physical input registers, reading the variable declaration fields indirectly. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 7,
  readFrame 3 62 63 59,readFrame 4 62 63 60,readFrame 27 62 63 63,
  readFrame 6 62 63 77,readFrame 9 62 63 85,readFrame 10 62 63 86,
  readFrame 11 62 63 12,readFrame 12 62 63 13,indirect 5 5,indirect 7 1,indirect 8 6]

set_option maxHeartbeats 2000000 in
/-- The native setup obtains its actual declarations from RAM. Its cost is fixed and it leaves all memory intact. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (fit : l.Fits w (readings m))
    (hf : (pub 0).val = l.frame) (h : l.Fields (readings m)) :
    BoundedRun pub macros setup s m setup.slots (fun z => l.Ready z ∧ z.mem = readings m) := by
  have hp : readings pub 0 = l.frame := hf
  have fs (d : Reg) (f : Word 8) (z : NatState) (hh : f.val ≤ 86) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by rw [hp]; have := fit.headers.1; omega)
  have room : 7 < 2^w := by have := fit.headers.1; omega
  have safe : setup.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,readFrame_fixedEval,NatState.ofWords,hp,h.declaration,room,
      fs _ _ _ (by decide : (59 : Word 8).val ≤ 86),fs _ _ _ (by decide : (60 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (63 : Word 8).val ≤ 86),fs _ _ _ (by decide : (77 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (85 : Word 8).val ≤ 86),fs _ _ _ (by decide : (86 : Word 8).val ≤ 86),
      fs _ _ _ (by decide : (12 : Word 8).val ≤ 86),fs _ _ _ (by decide : (13 : Word 8).val ≤ 86),
      indirect, addressOpFits,addressOp]
    have := fit.headers.2
    have hn : w ≠ 0 := by rintro rfl; norm_num at room
    omega
  apply (setup.runFixed pub macros s m safe).mono le_rfl
  rintro z rfl
  constructor
  · intro j hj
    rcases j with ⟨j,hj'⟩
    change j ≤ 12 at hj
    interval_cases j <;> simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,Code.evalNat,
      readFrame_fixedEval,indirect_eval,NatState.ofWords,hp,h.declaration,h.records.1,h.records.2,
      h.owners,h.views.1,h.views.2,h.shape.1,h.shape.2,h.header.1,h.header.2.1,h.header.2.2,Layout.regValue]
  · simp [setup,Code.block,Code.fixedEval,readFrame_fixedEval,indirect_eval,NatState.ofWords]

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupWeightRead

/-! # Native reads of a declared shared row or receiving-cell demand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open RoutingISA VPVNP.BurstRAM

/-- Look up a strict pair in its sorted declaration row and add the fixed selector prefix. -/
def sharedWidth : Code := .block [
  .ifLt 21 22 (.block [.binary .mul 23 21 3,.binary .add 23 23 22])
    (.block [.binary .mul 23 22 3,.binary .add 23 23 21]),
  .binary .mul 23 23 4,.binary .add 23 6 23,.binary .add 23 23 5,
  .load 26 23,.binary .add 26 26 7]

/-- Read the target group into register 21 and the unscaled increment into 26. -/
def Phase.readRow : Phase → Code
  | .init => .nop
  | .shared => .block [.binary .div 21 20 3,.binary .mod 22 20 3,
      .ifEq 21 22 (.copy 26 0) sharedWidth]
  | .data => .block [.binary .add 22 10 20,.load 21 22,.binary .div 21 21 12,
      .binary .mod 21 21 3,.binary .add 22 11 20,.load 26 22]

private theorem pairKey_lt {d s t : ℕ} (hs : s < d) (ht : t < d) :
    s*d+t < d*d := calc
  _ < s*d+d := Nat.add_lt_add_left ht _
  _ = (s+1)*d := (Nat.succ_mul _ _).symm
  _ ≤ d*d := Nat.mul_le_mul_right _ hs

private theorem sharedWidth_run {l : Layout} {orig : ℕ → ℕ} {w : ℕ} (pub : Arg → ℕ)
    (z : NatState) (ready : l.Ready z) (fit : l.Fits w orig) {s t : ℕ} (hs : s < l.groups)
    (ht : t < l.groups) (h21 : z.reg 21 = s) (h22 : z.reg 22 = t)
    (he : z.mem (l.rowAddr s t) = orig (l.rowAddr s t))
    (hwidth : orig (l.rowAddr s t)+l.selectors < 2^w) :
    sharedWidth.fixedSafe w pub z ∧
      (sharedWidth.fixedEval pub z).reg 26 = orig (l.rowAddr s t)+l.selectors ∧
      (sharedWidth.fixedEval pub z).reg 21 = s ∧ (sharedWidth.fixedEval pub z).mem = z.mem := by
  have h3 : z.reg 3 = l.groups := ready 3 (by decide)
  have h4 : z.reg 4 = l.axes := ready 4 (by decide)
  have h5 : z.reg 5 = l.axis := ready 5 (by decide)
  have h6 : z.reg 6 = l.rows := ready 6 (by decide)
  have h7 : z.reg 7 = l.selectors := ready 7 (by decide)
  have ha := fit.rows s hs t ht
  have sq := fit.square
  by_cases hst : s < t
  · have key := pairKey_lt hs ht
    simp only [Layout.rowAddr,min_eq_left hst.le,max_eq_right hst.le] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega
  · have key := pairKey_lt ht hs
    have hts := le_of_not_gt hst
    simp only [Layout.rowAddr,min_eq_right hts,max_eq_left hts] at he hwidth ha ⊢
    simp (config := {decide := true}) [sharedWidth, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOp,addressOpFits,h3,h4,h5,h6,h7,h21,h22,hst,he,hwidth]
    omega

/-- With the actual memory image, every word operation in the physical read fits
and the target and charge coincide with the semantic histogram update. -/
theorem Phase.readRow_sound (p : Phase) (hp : p ≠ .init) {w : ℕ} (pub : Arg → ℕ)
    (l : Layout) (orig : ℕ → ℕ) (z : NatState) (i : ℕ) (hi : i < p.count l)
    (fit : l.Fits w orig) (ready : l.Ready z) (im : Image p l orig z.mem i) (hc : z.reg 20 = i) :
    p.readRow.fixedSafe w pub z ∧
      (p.readRow.fixedEval pub z).reg 21 = p.target l orig i ∧
      1000000*(p.readRow.fixedEval pub z).reg 26 = p.delta l orig i ∧
      (p.readRow.fixedEval pub z).mem = z.mem := by
  have r3 : z.reg 3 = l.groups := ready 3 (by decide)
  have hd := fit.positive
  cases p with
  | init => contradiction
  | data =>
    have r10 : z.reg 10 = l.labels := ready 10 (by decide)
    have r11 : z.reg 11 = l.demands := ready 11 (by decide)
    have r12 : z.reg 12 = l.place := ready 12 (by decide)
    have hplace : 0 < l.place := pow_pos hd _
    have hl := im.outside _ (fit.labelSep i hi)
    have hw := im.outside _ (fit.dataSep i hi)
    simp (config := {decide := true}) [Phase.readRow,Phase.target,Phase.delta,Layout.symbol,
      Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,
      r3,r10,r11,r12,hc,hd,hplace,hl,hw,fit.labels i hi,fit.demands i hi]
  | shared =>
    let s := i/l.groups
    let t := i%l.groups
    have hs : s < l.groups := (Nat.div_lt_iff_lt_mul hd).2 hi
    have ht : t < l.groups := Nat.mod_lt _ hd
    let before := Code.block [.binary .div 21 20 3,.binary .mod 22 20 3]
    let mid := before.fixedEval pub z
    have mid21 : mid.reg 21 = s := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,s]
    have mid22 : mid.reg 22 = t := by
      simp (config := {decide := true}) [mid,before,Code.block,Code.fixedEval,Code.evalNat,
        addressOp,hc,r3,t]
    have midready : l.Ready mid := fun a ha =>
      (before.fixedEval_protected _ _ (by decide) a ha).trans (ready a ha)
    have beforeSafe : before.fixedSafe w pub z := by
      simp (config := {decide := true}) [before,Code.block,Code.fixedSafe,Code.fixedEval,
        Code.evalNat,Code.safeReadOnly,addressOpFits,r3,hd]
    have he := im.outside _ (fit.rowSep s hs t ht)
    have hm : mid.mem = z.mem := rfl
    by_cases hs' : s = t
    · have r0 : mid.reg 0 = 0 := midready 0 (by decide)
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      exact ⟨⟨beforeSafe.1,beforeSafe.2,by simp [Code.fixedSafe,Code.safeReadOnly,mid21,mid22,hs']⟩,
        by simp (config := {decide := true}) [Code.fixedEval,Code.evalNat,mid21,mid22,hs'],
        by simp [Code.fixedEval,Code.evalNat,mid21,mid22,hs',r0,Phase.delta,Layout.rowCharge,
          show i/l.groups = i%l.groups from hs'],
        by simp [Code.fixedEval,mid21,mid22,hs',hm]⟩
    · have hwidth : orig (l.rowAddr s t)+l.selectors < 2^w := by
        have inc := im.incrementFits fit (by decide) hi
        change _ + 1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0) < _ at inc
        rw [ite_eq_left ⟨rfl,hs'⟩] at inc
        omega
      obtain ⟨safe,width,target,mem⟩ := sharedWidth_run pub mid midready fit hs ht mid21 mid22
        (hm ▸ he) hwidth
      change (_ ∧ _ ∧ (Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedSafe w pub mid) ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 21 = s ∧
        1000000*((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).reg 26 = _ ∧
        ((Code.ifEq 21 22 (.copy 26 0) sharedWidth).fixedEval pub mid).mem = _
      refine ⟨⟨beforeSafe.1,beforeSafe.2,?_⟩,?_,?_,?_⟩ <;>
        simp only [Code.fixedSafe,Code.fixedEval,mid21,mid22,ite_eq_right hs']
      · exact safe
      · exact target
      · change 1000000*(sharedWidth.fixedEval pub mid).reg 26 =
          1000000*(if s = s ∧ s ≠ t then orig (l.rowAddr s t)+l.selectors else 0)
        rw [width,ite_eq_left ⟨rfl,hs'⟩]
      · exact mem.trans hm

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end
