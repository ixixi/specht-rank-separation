module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0174
public import OAI.Computability.BorderVNP.PlaneProof.S0146
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0165
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0109
public import OAI.Computability.BorderVNP.PlaneProof.S0087
public import OAI.Computability.BorderVNP.PlaneProof.S0094

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TransmissionInputRecords

/-! # Physical initialization records emitted from the actual signed contraction tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP UniversalMachine BurstRAM RAMSerialization RAMTape TeamTapeInput
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0054 (emitPort_inj)

variable {R r a inner : ℕ} {Edge : Type}

/-- Parsing and then emitting at the assigned global starting address gives
the true time-zero read/write halves of this processor's complete row, while
leaving its interior links available for the sorting network. -/
theorem tapeWiring_emit {w H start : ℕ} (hw : 2 ≤ w) (p : UniversalMachine.Program)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (interior : Fin r → Fin inner → Option Edge)
    (d link n : ℕ) (fit : 2*((programPrefix p).length+(cutWidth n+a))+R*link+inner ≤ n)
    (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (int : Edge → Bool) (ibase hbase starbase : ℕ) (s : Stacks TeamTapeInputEmit.Port)
    (rs : List (WordRecord w)) (ready : TeamTapeInputEmit.Ready hw H start [] rs s) :
    let G := tapeWiring p free interior d link n fit
    let fields := G.processorFields u pin ext ibase hbase starbase
    let data := fields.row j
    let route := List.ofFn (fun i => (interior j i).elim false int)
    2*(start+data.length) ≤ 2^w → rs.length+2*data.length ≤ 4*H →
      ∃ k out, k ≤ 46*n+19+TeamTapeInputEmit.budget w data.length ∧
        parserAndEmitter.Runs k (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) out ∧
        TeamTapeInputEmit.Ready hw H (start+data.length) []
          (rs ++ TeamTapeInputEmit.records w start data) (out ∘ emitPort) ∧
        out (.inl (.cut .incident)) = route := by
  intro G fields data route room cap
  obtain ⟨k,hk,read⟩ := tapeWiring_parse p free interior d link n fit u j pin ext int ibase hbase starbase
  let pad := List.replicate (n-(2*((programPrefix p).length+(cutWidth n+a))+R*link+inner)) false
  let post := loaded (programPrefix p)
    (List.ofFn (free u j) ++ (fields.exterior j).flatten ++ fields.pins j ++ route ++ pad) data route
  let mid : Stacks InitPort := Sum.elim post s
  have parse : (program.onPorts Sum.inl).Runs k
      (Sum.elim (initial (List.ofFn (G.word pin ext int u j))) s) mid := by
    apply program.runs_onPorts_framed Sum.inl_injective read
    · exact fun _ => rfl
    · exact fun _ => rfl
    · rintro (i | i) hi
      · exact (hi i rfl).elim
      · rfl
  have stage : TeamTapeInputEmit.Ready hw H start data rs (mid ∘ emitPort) :=
    ⟨rfl,ready.cursor,ready.buffer,ready.fields⟩
  obtain ⟨ticks, next, cost, emit, after⟩ := TeamTapeInputEmit.runs stage room cap
  let out := installStacks emitPort mid next
  have embed := TeamTapeInputEmit.program.runs_onPorts emitPort_inj mid emit
  have source : installStacks emitPort mid (mid ∘ emitPort) = mid :=
    installStacks_eq emitPort_inj mid _ (fun _ => rfl)
  rw [source] at embed
  have same : out ∘ emitPort = next := funext (installStacks_at emitPort_inj mid next)
  exact ⟨_,out,Nat.add_le_add hk cost,parse.followedBy embed,same ▸ after,
    installStacks_outside mid next (fun k => by cases k <;> simp [emitPort])⟩

/-- Public row starts coincide with the processor-stride addresses used in the RAM. -/
theorem processor_rowStart {L : RoutingISA.Pins.Layout} (F : RoutingISA.Pins.ProcessorFields L)
    (i : Fin L.processors) : TeamTapeInputEmit.rowStart F.row i = i.val * L.stride := by
  let rows := (List.ofFn F.row).take i.val
  have widths : rows.map List.length = rows.map (fun _ => L.stride) := by
    apply List.map_congr_left
    intro row hrow
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (List.mem_of_mem_take hrow)
    exact F.row_length j
  change rows.flatten.length = _
  rw [List.length_flatten, widths, List.map_const']
  simp [rows]

/-- All per-processor records emitted at their assigned row starts give exactly the
chronological initialization of the same header used by the native live-pin proofs. -/
theorem Wiring.records_processorFields {R r t d link inner n : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase w : ℕ) :
    let F := G.processorFields u pin ext ibase hbase starbase
    2*F.header.length ≤ 2^w →
      ((List.ofFn fun i : Fin r => TeamTapeInputEmit.records w (i.val * (G.pinLayout u ibase hbase starbase).stride) (F.row i)).flatten).map
        WordRecord.record = (TeamRecords.transcript (fun _ => 0)
          (TeamRecords.initialization F.header.length (TeamTapeInputEmit.headerWord w F.header))).flatMap
            TeamRecords.pair := by
  intro F room
  have result := TeamTapeInputEmit.rows_decode F.row room
  simp only [processor_rowStart] at result
  exact result

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceLiteral

/-! # Installing the shared gate payload in the physical processor literals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A finite, canonical Boolean serialization of the descriptor words in low-bit-first
order, as expected by the ordinary physical word decoder. -/
def serialized {w : ℕ} (xs : List (Word w)) : List Bool := (xs.map wordBits).flatten

/-- Serialization has exactly the native word width times the payload word count. -/
theorem serialized_length {w : ℕ} (xs : List (Word w)) : (serialized xs).length = xs.length*w := by
  induction xs with
  | nil => simp [serialized]
  | cons x xs ih => simp [serialized,wordBits,List.length_cons,Nat.succ_mul] at ih ⊢; omega

/-- Fill the occupied part of a processor's literal stripe, retaining the original
literal outside that part. This permits the validator, public header, residue advice
and the private tail to be chosen independently. -/
def Stripe.literal (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) : List Bool :=
  List.ofFn fun j : Fin old.length =>
    let i := p*a.width+(j.val-a.offset)
    if h : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ i < bits.length then bits[i]'h.2.2 else old[j.val]

/-- Updating the geometry stripe preserves every processor's fixed literal length. -/
theorem Stripe.literal_length (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool) :
    (a.literal bits p old).length = old.length := List.length_ofFn

/-- Original bit reads outside the reserved stripe, including the residue advice
in the prefix and the bottom-bundle description in the literal suffix. -/
theorem Stripe.literal_outside (a : Stripe) (bits : List Bool) (p : ℕ) (old : List Bool)
    (j : Fin old.length) (out : j.val < a.offset ∨ a.offset+a.width ≤ j.val) :
    (a.literal bits p old)[j.val]? = old[j.val]? := by
  have h : ¬ (a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p*a.width+(j.val-a.offset)<bits.length) := by omega
  simp [literal,j.isLt,h]

/-- The physical geometry payload installs a literal of the same size on every actual
processor, preserving the separate exterior and secondary pin fields. -/
def Stripe.install (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L) (bits : List Bool) :
    Pins.ProcessorFields L :=
  { P with literal := fun p => a.literal bits p.val (P.literal p)
           literal_length := fun p => (a.literal_length ..).trans (P.literal_length p) }

/-- Each serialized bit can be read at its precise physical address in the RAM initialized
from the installed processor fields. The final processor may carry a partial stripe. -/
theorem Stripe.installed_bit {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (bits : List Bool) (m : Memory w) (image : (a.install P bits).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal)
    (capacity : bits.length ≤ L.processors*a.width) (i : Fin bits.length) :
    m (a.src L.stride i.val) = DiagonalResidueRAM.word w (bits[i.val].toNat) := by
  let p : Fin L.processors := ⟨i.val/a.width,(Nat.div_lt_iff_lt_mul widthPos).mpr (i.isLt.trans_le capacity)⟩
  have ht := Nat.mod_lt i.val widthPos
  let j : Fin L.literal := ⟨a.offset+i.val%a.width,by omega⟩
  have hp := image.literal p j
  rw [src,Nat.add_assoc]
  change m (p.val*L.stride+j.val) = _
  rw [hp]
  have hj : j.val < (P.literal p).length := (P.literal_length p).symm ▸ j.isLt
  have hindex : p.val*a.width+(j.val-a.offset) = i.val := by
    dsimp only [p,j]
    rw [Nat.add_sub_cancel_left,Nat.div_add_mod']
  have guard : a.offset ≤ j.val ∧ j.val < a.offset+a.width ∧ p.val*a.width+(j.val-a.offset)<bits.length :=
    ⟨Nat.le_add_right ..,Nat.add_lt_add_left ht _,hindex ▸ i.isLt⟩
  simp [TeamTapeInputEmit.headerWord,install,literal,hj,guard,hindex,i.isLt]
  rfl

/-- After the native deinterleaver, the contiguous bit words satisfy the exact
little-endian input relation of the physical payload decoder. -/
theorem Stripe.dense_words {w : ℕ} (a : Stripe) {L : Pins.Layout} (P : Pins.ProcessorFields L)
    (xs : List (Word w)) (m : Memory w) (installed : (a.install P (serialized xs)).ContainsInput m)
    (widthPos : 0<a.width) (headRoom : a.offset+a.width ≤ L.literal) (count : xs.length = a.words)
    (capacity : a.words*w ≤ L.processors*a.width) (hw : 0<w) :
    DiagonalTallyBits.WordsAt (a.image L.stride m (a.words*w)) a.dense (xs.map wordBits) := by
  apply GeometryOutput.wordsAt_of_get
  intro i
  have size : (serialized xs).length = a.words*w := (serialized_length xs).trans (congrArg (· *w) count)
  have hfit : i.val < a.words*w := size ▸ i.isLt
  rw [a.image_at m hfit]
  have hx := a.installed_bit P (serialized xs) m installed widthPos headRoom (size ▸ capacity) i
  rw [hx]
  apply DiagonalResidueRAM.word_val
  cases (serialized xs)[i.val] <;> simp [Nat.one_lt_two_pow hw.ne']

end GeometryAdvice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdvicePrepare

/-! # Full geometry-advice staging and gate valuation on physical RAM

The prefix of the bit stream encodes the ordinary six-word header, shared
AND/NOT program and input-address list. Any remaining words are packed in
the same loop and retained for the output reader. The evaluator makes no
private choices, since all geometry inputs are public.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA DiagonalResidueRAM

variable {w u k : ℕ}

/-- Native preparation produces the circuit register frame and query bank, preserves
the entire packed packet, and leaves all memory outside its two write intervals intact. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u (6+3*k+u+suffix.length) w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ base+2+u ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  let words := payload w base start c src ++ suffix
  let data := words.map BurstRAM.wordBits
  let count := 6+3*k+u+suffix.length
  have hlen : data.length = count := by simp [data,words,count,payload_length]
  have hp : start+count < 2^w := L.packed
  have hd : dense+count*w < 2^w := L.denseFit
  have hv : gateBase base u 0+k ≤ start := L.valuation
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start count hframe hpub
  obtain ⟨es,b,rb,tb,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro bits h; obtain ⟨_,_,rfl⟩ := List.mem_map.mp h; simp [BurstRAM.wordBits])
    (hlen ▸ hd) (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let packed := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks count w) b packed :=
    ⟨es,rb,hlen ▸ tb⟩
  have allWords : Words packed start words := words_after_pack m start words
  have headWords := (Words.append allWords).1
  have sources (i : Fin u) : packed (src i) = wordBit w (x i) :=
    (DiagonalTallyBits.outputMemory_outside m start _ data (hlen ▸ L.sourcePacked i)).trans (hsrc i)
  obtain ⟨z,rg,hload⟩ := headerGather_runs pub mac b packed base start src c x
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) hv
    (by dsimp [count] at hp; omega) L.sourceFit L.sourceQuery sources headWords
  refine ⟨z, queryMemory packed base x, ?_, hload, queryMemory_loaded .., ?_, ?_⟩
  · have run := rt.seq (packRun.seq rg)
    simpa only [prepare,prepareTicks,count,Nat.add_assoc,List.nil_append] using run
  · intro i
    rw [queryMemory_outside packed base x _ (.inr (by unfold gateBase at hv; omega))]
    exact allWords i
  · intro a hval hpack
    rw [queryMemory_outside packed base x a hval]
    exact DiagonalTallyBits.outputMemory_outside _ _ _ _ (hlen ▸ hpack)

/-- Running the staged geometry evaluator materializes every shared gate and returns
the validity bit. The packed references and all memory outside the valuation and
packed regions survive the whole run. -/
theorem stage_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin 0) k) (x : Fin u → Bool) (suffix : List (Word w))
    (L : Layout base start dense src k w (6+3*k+u+suffix.length))
    (hpub : (pub 0).val+101 < 2^w) (hframe : frame98 pub m dense start (6+3*k+u+suffix.length))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src ++ suffix).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac stage s m [] (stageTicks u k (6+3*k+u+suffix.length) w) z mz ∧
      z 42 = wordBit w (c.eval (Sum.elim x Fin.elim0)) ∧ z 38 = 1 ∧
      Knows base x Fin.elim0 (c.program.run (Sum.elim x Fin.elim0)) mz ∧
      Words mz start (payload w base start c src ++ suffix) ∧
      ∀ a, (a < base ∨ gateBase base u 0+k ≤ a) → (a < start ∨ start+(6+3*k+u+suffix.length) ≤ a) →
        mz a = m a := by
  obtain ⟨t,mt,rp,hload,hx,hw,hkeep⟩ := prepare_runs pub mac s m base start dense src c x suffix
    L hpub hframe hbits hsrc
  have hv := L.valuation
  have hp := L.packed
  have hf : (frame base (start+6) c).fits w := ⟨by change gateBase base u 0+k ≤ start+6; omega,
    by change start+6+3*k < _; omega⟩
  obtain ⟨z,mz,rv,hbit,hone,hknows,hstable⟩ :=
    evaluate_stores_preserves pub mac base (start+6) c x Fin.elim0 t mt hf hload hx
      (payload_parts (Words.append hw).1).2.1
  refine ⟨z,mz,?_,hbit,hone,hknows,?_,?_⟩
  · simpa [stage,stageTicks] using rp.seq rv
  · intro i
    rw [hstable _ (.inr (by omega))]
    exact hw i
  · intro a hval hpack
    rw [hstable a (by unfold gateBase at hval ⊢; omega)]
    exact hkeep a (by unfold gateBase at hval; omega) hpack

/-- Staging and evaluation cost linearly many ticks in the serialized bit count,
the query length, and the number of shared gates. -/
theorem stageTicks_le (u k count w : ℕ) :
    stageTicks u k count w ≤ 8*count*(w+1)+7*u+14*k+58 := by
  have h := DiagonalTallyBits.ticks_le count w
  unfold stageTicks prepareTicks
  omega

/-- An empty private tape in one returning geometry execution fixes the entire
native execution, including the final registers and memory. -/
theorem stage_unique {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es z mz fs t mt n} (run : Runs pub mac stage s m es z mz) (h : TraceOK es [] n)
    (other : Runs pub mac stage s m fs t mt) : es = fs ∧ z = t ∧ mz = mt :=
  unique_returns (c := stage) (by decide) run other
    (tail := fs.flatMap TeamRAM.Event.choices) (tail' := []) (by simp [h.2.1])

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyHistory

/-! # Actual finite processor histories and transmitted interior bits

The sites store their native instruction events, canonical typed successor state and
one assignment on all real frame and sort wires. Shared physical receive and send
checks identify the typed inputs from the predecessor, including an accepted idle site.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMTape.PublicExprMachine TeamRAM TeamTapeHandoff TeamContraction.Wires
open TeamTapeSorting TeamTapeInputRoute.Verify
open BurstRAM (Word)
variable {teams w p r k a e : ℕ}

/-- Fields of a complete one-team validator path. All physical interior wires occur once. -/
structure RawHistory (teams r w e : ℕ) where
  /-- The actual ordered events at each real site. -/
  blocks : Fin teams → List (Event w)
  /-- Complete outgoing register frame, with the accepted frame propagated across idle sites. -/
  frames : Fin teams → Frame w r
  /-- Every physical register, sorter-send and boundary field bit. -/
  links : Edge teams r w e (w+1) → Bool

/-- Actual typed inputs and raw frame wires are forced by the outgoing frames. -/
theorem frameChecks_iff {first : Frame w r} {ins out : Fin teams → Frame w r}
    {raw : Fin (teams-1) → Fin (frameWidth r w) → Bool} :
    FrameChecks raw first ins out ↔ raw = frameAssignment (internalFrames out) ∧ ins = predecessor first out := by
  constructor
  · intro check
    refine ⟨check.assignment,?_⟩
    funext j
    by_cases h : 0 < j.val
    · let i : Fin teams := ⟨j.val-1,by have := j.isLt; omega⟩
      have hij : j.val = i.val+1 := by dsimp [i]; omega
      simpa only [predecessor,dite_eq_left_iff,h,↓reduceDIte] using check.adjacent i j hij
    · simpa [predecessor,h] using check.initial j (by omega)
  · rintro ⟨rfl,rfl⟩
    exact native_frame_checks first out

/-- The finite-PC schedule checked on the physical path, including the mandatory
accepted frame on the final real processor. -/
def Scheduled (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w) (lib : TeamOpcode.Macros w a)
    (start : TeamOpcode.State w p r) (H limit cap : Word w) (es : List (Event w))
    (blocks : Fin teams → List (Event w)) (out : Fin teams → Frame w r) : Prop :=
  (List.ofFn blocks).flatten = es ∧ TeamSite.ChargedRows P pub lib H limit cap
    (initial (packed w start.pc.val) start.reg) (List.ofFn blocks) (List.ofFn out) ∧
    (List.ofFn out).getLast? = some (.accepted (packed w (cost es)))

/-- Both raw handoff checks and all actual real-owner memory checks, including the
secondary virtual lane when one is assigned to that owner. -/
def RawHistory.WireChecks (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) : Prop :=
  FrameChecks (edgeEquiv z.links).1 first (predecessor first z.frames) z.frames ∧
    ∀ j, ownerValid hw hc (edgeEquiv z.links).2 (array e input z.blocks) (primary j) (secondary j)

private theorem wireChecks_iff_owners (z : RawHistory teams r w e) (first : Frame w r) (input : Fin teams → List Bool)
    (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1)) :
    z.WireChecks first input hw hc ↔ OwnerChecks hw hc input z.blocks (internalFrames z.frames) z.links := by
  simp only [RawHistory.WireChecks,OwnerChecks,frameChecks_iff,eq_self,and_true]
  apply and_congr_left'
  constructor
  · intro eq j; rw [eq,frameAssignment_bits]
  · intro h; funext j; exact List.ofFn_injective ((h j).trans (frameAssignment_bits _ _).symm)

/-- The real sender/receiver conditions and paired buffer checks at each site recover
the native execution and force the actual bit assignment, for every proposed path. -/
theorem RawHistory.wireChecks_iff_execute (z : RawHistory teams r w e) (first : Frame w r)
    (input : Fin teams → List Bool) {S : Type*} {P : S → Instr w S} {start : S}
    (hr : 0 < teams) (hw : 2 ≤ w+1) (hc : 2^(Nat.clog 2 teams)*2^e < 2^(w+1))
    (loc : Local P start (List.ofFn z.blocks).flatten)
    (time : 1+cost (List.ofFn z.blocks).flatten ≤ 2^w)
    (header : (List.ofFn input).flatten.length ≤ 2^w)
    (size : ∀ j, (realRows input z.blocks j).length ≤ 4*2^e) :
    z.WireChecks first input hw hc ↔ z.links = canonicalLinks hw (internalFrames z.frames) (array e input z.blocks) ∧
      execute P start (inputMemory w input) ((List.ofFn z.blocks).flatten.map Event.choices) =
        some (List.ofFn z.blocks).flatten :=
  (wireChecks_iff_owners ..).trans (ownerChecks_iff_execute hr hw hc input z.blocks _ z.links loc time header size)

/-- Signed contribution of all actual per-processor event paths, including an absorbed zero. -/
def RawHistory.weight (z : RawHistory teams r w e) : ℤ :=
  ((List.ofFn z.blocks).map fun es => (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value).prod

theorem RawHistory.weight_eq (z : RawHistory teams r w e) :
    z.weight = ((List.ofFn z.blocks).flatten.map (Sign.value ∘ Event.sign)).prod := by
  unfold RawHistory.weight
  have weight (es : List (Event w)) : (TeamPrivateCall.sign (TeamSite.chunkSign (some false) es)).value =
      (es.map (Sign.value ∘ Event.sign)).prod := by
    rw [TeamSite.chunkSign_value]
    change 1 * _ = _
    exact one_mul _
  simp_rw [weight]
  exact Team.prod_block_weights (Sign.value ∘ Event.sign) rfl

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamContractionReadout

/-! # Signed contraction of the actual compiled team processor

The universal coefficients on the actual slot layout expand as a sum over the
true shared links and independent accepted finite replay scripts of the complete
processor table. Zero-weight native RAM executions may be discarded exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP RAMTape UniversalMachine Diagonal
open scoped BigOperators Classical

variable {R r t d link inner n p regs pub a m g : ℕ} {Edge Q Γ : Type}

/-- Genuine accepting replay choices at all processors of a team on one common physical
assignment, for the compiled initialization, endpoint, record closure and sorting table. -/
abbrev SiteWitness (G : Wiring R r t d link inner n Edge) (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
    (team : Fin (R+1)) :=
  Σ int : Edge → Bool, (j : Fin r) → ↥(physicalLeaves G TeamSite.Layout.input
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start 36 pin ext int team j)

/-- Product of the actual signed terminal values at every processor, after all physical
checks pass. -/
def siteWeight {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : ℤ :=
  ∏ j, TeamTape.haltWeight true (z.2 j).val.2

/-- An accepting physical leaf always has sign one or minus one, even when the RAM model
also permits a valid branch with absorbed zero weight. -/
theorem siteWeight_ne_zero {G : Wiring R r t d link inner n Edge} {P : TeamOpcode.Program p regs pub a}
    {lib : Fin a → TeamSite.Macro Q Γ m g} {pin ext team} (z : SiteWitness G P lib pin ext team) : siteWeight z ≠ 0 := by
  unfold siteWeight
  apply Finset.prod_ne_zero_iff.mpr
  intro j _
  cases (z.2 j).val.2 <;> decide

/-- One length threshold gives the actual signed finite-witness sum simultaneously on
every team, for the complete site processor's fixed literal program. -/
theorem eventually_processor_witnesses [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin ext team, G.value pin ext team = ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_replay_value TeamSite.Layout.input 36 (by decide) (by decide)
    (TeamSite.Processor.code P lib) TeamSite.Processor.negative TeamSite.Processor.start] with n he
  intro R r t d link inner Edge _ G h pin ext team
  exact (he R r t d link inner Edge G h pin ext team).trans (Fintype.sum_sigma' _).symm

/-- The full paper contraction over actual raw wire bits splits into true external
transmissions and one signed product of finite machine leaves per team. -/
theorem eventually_processor_contraction [Fintype Q] (P : TeamOpcode.Program p regs pub a)
    (lib : Fin a → TeamSite.Macro Q Γ m g) :
    ∀ᶠ n : ℕ in Filter.atTop, ∀ (R r t d link inner : ℕ) (Edge : Type) [Fintype Edge]
      (G : Wiring R r t d link inner n Edge),
      G.program = programPrefix (TeamSite.Processor.machine P lib) →
      ∀ pin, signedContraction G.slot pin =
        ∑ ext, ∏ team, ∑ z : SiteWitness G P lib pin ext team, siteWeight z := by
  filter_upwards [eventually_processor_witnesses P lib] with n he
  intro R r t d link inner Edge _ G h pin
  rw [G.contraction_eq]
  exact Finset.sum_congr rfl fun ext _ => Finset.prod_congr rfl fun team _ => he R r t d link inner Edge G h pin ext team

/-- Genuine native accepting paths of nonzero weight, retaining exact branch scripts,
all executed instructions and true old words. -/
abbrev NonzeroPath {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :=
  {p : NativePath M ticks burst privateClock // pathWeight p.val ≠ 0}

/-- Removing the genuine zero-weight paths gives exactly the same native integer signed
count. This is the source-side indexing used when matching actual accepting U* leaves. -/
theorem nativeValue_nonzero {w : ℕ} {S : Type*} (M : MachineInput w S) (ticks burst privateClock : ℕ) :
    letI := Fintype.ofFinite (NativePath M ticks burst privateClock)
    nativeValue M ticks burst privateClock = ∑ p : NonzeroPath M ticks burst privateClock, pathWeight p.val.val := by
  let := Fintype.ofFinite (NativePath M ticks burst privateClock)
  unfold nativeValue
  have he := Fintype.sum_subtype_add_sum_subtype (fun p : NativePath M ticks burst privateClock => pathWeight p.val ≠ 0)
    (fun p => pathWeight p.val)
  rw [← he]
  exact add_eq_left.mpr (Finset.sum_eq_zero fun p _ => not_ne_iff.mp p.property)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProcessorWeight

/-! # Finite-field weights on the actual team processor

The field accumulator changes only on a successful native private halt, where
the finite control still holds the routine number, native state and all scanned
symbols. The signed block subsequently incorporates that halt's sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldProcessor

open VPVNP RAMTape TeamSite TeamPrivateTape UniversalMachine Filter
variable {Q Γ : Type} {p r k a m g : ℕ} {F : Type*} [Field F] [Fintype F]

/-- Each routine's arbitrary field output depends on its true scanned symbols
and native terminal state and sign. -/
abbrev Returns (Q Γ F : Type*) (m a : ℕ) := Fin a → FieldSelect.Return Q Γ F m

/-- Decode the live finite-control head bits into the native symbol on every tape. -/
noncomputable def symbols (A : Alphabet Γ g) (bits : Fin (m*g) → Bool) : Fin m → Γ :=
  fun i => A.read (fun j => bits (finProdFinEquiv (i,j)))

omit [Field F] [Fintype F] in
/-- Decoding synchronized track heads reads precisely the original symbols. -/
theorem symbols_tracks (A : Alphabet Γ g) (ts : Fin m → SymbolTape Γ) :
    symbols A (heads (tracks A ts)) = fun i => (ts i).head := by
  funext i
  simpa only [symbols,heads,tracks,Equiv.symm_apply_apply,SymbolTape.track] using A.read_bits (ts i).head

/-- Compensate the original signed halt without dividing by any scalar. -/
def signed (sg : Bool) (z : F) : F := if sg then -z else z

omit [Fintype F] in
/-- The signed terminal multiplication converts the compensating field factor
back to the exact desired value, including zero in all characteristics. -/
theorem signed_cancel (sg : Bool) (z : F) :
    signed sg z * (if sg then -1 else 1) = z := by cases sg <;> simp [signed]

/-- The factor at a private stack control. Loading, sweeping and cleanup are neutral. -/
noncomputable def privateFactor (M : Macro Q Γ m g) (w : FieldSelect.Return Q Γ F m) :
    TeamPrivateCompiler.Control Q m g → F
  | .run (.inl (.ready q bs)) => match (trackTable M.alphabet M.table) q bs with
    | .halt true neg => signed neg (w q (symbols M.alphabet bs) neg)
    | _ => 1
  | _ => 1

/-- The actual processor's finite-control multiplier. Every preparation, probe,
handoff and sorting instruction is neutral. -/
noncomputable def factor {P : TeamOpcode.Program p r k a} (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : Processor.Label P Q m g → F
  | .block (.loop _ (.privateCall _ j _ q)) => privateFactor (lib j) (w j) q
  | _ => 1

/-- The signed endpoint value retained by the final sorter. -/
def terminal {P : TeamOpcode.Program p r k a} (q : Processor.Label P Q m g) : F :=
  if Processor.negative q then -1 else 1

/-- The unchanged processor instruction table with a finite field accumulator. -/
noncomputable def code (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (w : Returns Q Γ F m a) :=
  FieldStack.productCode (Processor.code P lib) (factor lib w)

/-- Literal field program carrying the ordinary local validator and the finite accumulator. -/
noncomputable def machine [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) : UniversalMachine.Program :=
  FieldStack.clockedMachine TeamSite.Layout.input 36 (code P lib w)
    (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)

/-- At the actual processor exponent 36, its field universal tensor on every
physical payload agrees with the weighted value of the original instruction table. -/
theorem eventually_value [Fintype Q] (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (w : Returns Q Γ F m a) :
    ∀ᶠ n : ℕ in atTop, ∀ payload : Word, let raw := programPrefix (machine P lib w) ++ payload
      raw.length = n → FPath.U F raw.get = FieldStack.productPaths (Processor.code P lib)
        (factor lib w) terminal (n^36) Processor.start (StackCompiler.labeledInput TeamSite.Layout.input raw) := by
  filter_upwards [FieldStack.eventually_prefix_value TeamSite.Layout.input 36 (by decide) (by decide)
    (code P lib w) (FieldStack.productOutput (factor lib w) terminal) (Processor.start,Fintype.equivFin F 1)] with n hn
  intro payload raw h
  simpa only [raw,machine,code,FieldStack.productCode_value,one_mul] using hn payload h

end FieldProcessor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorSort

/-! # Signed terminal validation of the actual emitted record buffer

Closing a processor's physical buffer and running the sorter preserves the incoming
path sign precisely when all of that owner's comparison and boundary checks succeed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape RAMSerialization Layout TeamTapeSorting
open scoped Classical

variable {Q Γ : Type} {p r k a m g d e w n : ℕ}

/-- Stream positions needed by the physical sorter, apart from the shared record buffer. -/
structure RouteReady (n : ℕ) (f : Fields d e w) (v : Word d) (other : Option (Word d))
    (s : Stacks (Layout.Port r k (m*g))) : Prop where
  literal : ∃ tail, s metadata = TeamTapeInputRoute.metadataBits n e w v other ++ tail
  wires : ∃ rest, s incident = TeamTapeInputRoute.ownerBits f v other ++ rest
  width : (s (.route (.inr TeamTapeInputRoute.widthSource))).length = w
  bucket : (s (.route (.inr TeamTapeInputRoute.bucket))).length = 2^e
  suffix : s (.route (.inr .suffixSize)) = []
  bits : s (entry (.inl .bits)) = []
  high : s (entry (.inl .high)) = []
  tmp : s (entry (.inl .scratch)) = []
  count : s (.route (.inr (.work .count))) = []
  scratch : s (.route (.inr (.work .tmp))) = []
  post : ∀ b i, s (.route (.inr (.post b i))) = []
  guard : ∀ i, s (.route (.inl i)) = []

/-- The router's fixed input fields are separate from all word-record destinations. -/
theorem RouteReady.installBuffer {f : Fields d e w} {v other}
    {s : Stacks (Layout.Port r k (m*g))} (ready : RouteReady n f v other s) (b : Stacks RecordBuffer.Port) :
    RouteReady n f v other (installStacks buffer s b) := by
  have eq {j : Layout.Port r k (m*g)} (h : ∀ i, buffer i ≠ j) :=
    installStacks_outside s b h
  rcases ready.literal with ⟨t,ht⟩; rcases ready.wires with ⟨z,hz⟩
  constructor
  · exact ⟨t,(eq (by simp)).trans ht⟩
  · exact ⟨z,(eq (by simp)).trans hz⟩
  · rw [eq (by simp)]; exact ready.width
  · rw [eq (by simp)]; exact ready.bucket
  · exact (eq (by simp)).trans ready.suffix
  · exact (eq (by simp)).trans ready.bits
  · exact (eq (by simp)).trans ready.high
  · exact (eq (by simp)).trans ready.tmp
  · exact (eq (by simp)).trans ready.count
  · exact (eq (by simp)).trans ready.scratch
  · exact fun j i => (eq (by simp)).trans (ready.post j i)
  · exact fun i => (eq (by simp)).trans (ready.guard i)

private theorem constant_paths {K S : Type} [DecidableEq K] (C : StackCode K S) (sg : Option Bool)
    (t : ℕ) (q : S) (s : Stacks K) :
    TeamStack.paths (withWeight sg C) (fun _ => sg.getD false) t q s = (TeamPrivateCall.sign sg).value * (stackPaths C t q s : ℤ) := by
  induction t generalizing q s with
  | zero => simp [TeamStack.paths,stackPaths]
  | succ t ih =>
    rw [TeamStack.paths,stackPaths]
    rw [show withWeight sg C q = (match C q with | .halt b => .halt (b && sg.isSome) | op => op) from rfl]
    cases C q with
    | halt b => rcases sg with _ | (_ | _) <;> cases b <;> rfl
    | choose l r => simp [ih,mul_add]
    | _ => exact ih ..

/-- With a closed canonical block, the actual two-lane terminal count is the sign times
the owner validity indicator. This checks arbitrary physical wire assignments. -/
theorem sort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (closed : s (buffer .output) = List.ofFn ((blockFormat (2^e) hw₂).encode (RecordBuffer.slots (2^e) (rows v))))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    TeamStack.paths (code P lib) negative fuel (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  let raw := s ∘ Layout.Port.route ∘ Sum.inr
  have eq : s ∘ Layout.Port.route = TeamTapeInputRoute.Verify.initial raw := by
    funext i; cases i with | inl i => exact ready.guard i | inr i => rfl
  rcases ready.literal with ⟨tail, hi⟩; rcases ready.wires with ⟨rest, hs⟩
  have sorter := (TeamTapeInputRoute.Verify.processor_spec n hw₂ cap f v other rows empty raw tail rest hd hw hc hL
    hi hs ready.width ready.bucket ready.suffix ready.bits ready.high ready.tmp ready.count
    ready.scratch ready.post closed fuel budget).1 (fun _ _ => 0)
  have lift := TeamGuard.paths_lift (src := withWeight sg TeamTapeInputRoute.Verify.processor.body.standalone) (target := code P lib)
    (neg := fun _ => sg.getD false) (neg' := negative) Layout.Port.route (fun _ _ h => Layout.Port.route.inj h)
    (.sort sg) s (fun _ => rfl) (fun _ => rfl) fuel (some TeamTapeInputRoute.Verify.processor.body.entry) (TeamTapeInputRoute.Verify.initial raw)
  rw [installStacks_eq (fun _ _ h => Layout.Port.route.inj h) s (TeamTapeInputRoute.Verify.initial raw) (congrFun eq)] at lift
  rw [lift,constant_paths,Routine.stackPaths_close]
  simp only [Bool.toNat_false,ite_self]
  refine (congrArg (fun z : ℕ => (TeamPrivateCall.sign sg).value*(z : ℤ)) sorter).trans ?_
  split <;> simp_all

/-- All of the shared records, with canonical padding, are sent to that same physical
terminal checker. The time spent closing is explicit. -/
theorem closeSort_value (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (n : ℕ) (hw₂ : 2 ≤ w) (cap : 2^d*2^e < 2^w) (f : Fields d e w) (v : Word d)
    (other : Option (Word d)) (rows : Word d → List (WordRecord w))
    (empty : ∀ u, other = some u → rows u = []) (s : Stacks (Layout.Port r k (m*g)))
    (ready : RouteReady n f v other s) (hd : d ≤ n) (hw : w ≤ n) (hc : 2^e ≤ n)
    (hL : TeamTapeInputRoute.comparisonSize d e w ≤ n)
    (records : RecordBuffer.Holds hw₂ (2^e) (rows v) (s ∘ buffer))
    (fuel : ℕ) (budget : 600*(n+1)^2+2*siteBudget d e w+1 ≤ fuel) :
    let t := (4*2^e-(rows v).length)*(25*w+12)+1+(2*(4*2^e*5*w)+1)
    TeamStack.paths (code P lib) negative (fuel+t) (.close sg RecordBuffer.close.body.entry) s =
      if TeamTapeInputRoute.Verify.ownerValid hw₂ cap f (rowInput e rows) v other then (TeamPrivateCall.sign sg).value else 0 := by
  intro t
  let out := Function.update (Function.update (Function.update (s ∘ buffer) .remaining []) .reverseBuffer [])
    .output (Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))))
  have hclose := SortReplay.close_emittedBlock records
  have inj : Function.Injective (buffer (r := r) (k := k) (d := m*g)) := by intro i j he; simpa using he
  have hr := TeamLink.routine hclose (code P lib) buffer inj (.close sg)
    (.sort sg (some TeamTapeInputRoute.Verify.processor.body.entry)) s (fun _ => rfl)
  rw [installStacks_eq inj s (s ∘ buffer) (fun _ => rfl)] at hr
  rw [TeamGuard.runs_paths hr negative fuel]
  apply sort_value P lib sg n hw₂ cap f v other rows empty (installStacks buffer s out)
    (ready.installBuffer _) hd hw hc hL _ fuel budget
  rw [installStacks_at inj]
  rw [show out .output = Boundary.blockBytes (List.ofFn (SortReplay.emittedBlock hw₂ e (rows v))) from Function.update_self ..]
  exact SortReplay.emittedBlock_bytes ..

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteProcessorRoles

/-! # Role and frame parsing at the common signed processor

Two public role bits select the frame sources. A processor always gets one incoming
frame. Only the first takes it from the literal, and only a nonfinal processor cuts a
candidate outgoing frame. In all four cases the owner sorter receives the unconsumed
literal and interior tails exactly.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Processor

open VPVNP BurstRAM RAMTape Layout

variable {Q Γ : Type} {p r k a m g w : ℕ}

local notation "Bank" => Stacks (Layout.Port r k (m*g))

/-- Public role flags, the initial frame only at the first processor, and the residual literal. -/
def roleBytes (first last : Bool) (incoming tail : List Bool) : List Bool :=
  first :: last :: ((if first then incoming else []) ++ tail)

/-- Interior frame fields followed by the physical sorter stream. A missing endpoint
consumes no wire variables. -/
def incidentBytes (first last : Bool) (incoming outgoing tail : List Bool) : List Bool :=
  (if first then [] else incoming) ++ (if last then [] else outgoing) ++ tail

/-- Full poststate of the actual frame cutter. -/
def staged (s : Bank) (literalTail wires incoming outgoing : List Bool) : Bank :=
  Function.update (Function.update (Function.update (Function.update s metadata literalTail) incident wires)
    .incoming incoming) .outgoing outgoing

/-- Deterministic cost of reading the two flags, one incoming frame, and any outgoing frame. -/
def roleTime (last : Bool) (size : ℕ) := 2+(6*size+2)+(if last then 0 else 6*size+2)

/-- Read both role flags from the actual public stream and leave the complete frame
contents untouched until the selected cutter begins. -/
theorem roleFlags_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (tail : List Bool) (hi : s metadata = first::last::tail) :
    StackRuns (code P lib) 2 .first s (.incoming first last (takeFrame (incomingSource first)).body.entry)
      (Function.update s metadata tail) := by
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject .last) rfl) ?_
  simp only [hi,List.head?_cons,Option.elim_some,List.tail_cons]
  refine .cons (.pop (k := metadata) (f := fun b => b.elim .reject (fun last =>
    .incoming first last (takeFrame (incomingSource first)).body.entry)) rfl) ?_
  simp only [Function.update_self,List.head?_cons,Option.elim_some,List.tail_cons,Function.update_idem]
  exact .nil ..

private theorem incoming_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (data tail : List Bool)
    (hi : s (incomingSource first).source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s (incomingSource first).dest = []) :
    StackRuns (code P lib) (6*data.length+2) (.incoming first last (takeFrame (incomingSource first)).body.entry)
      s (afterReceive last) (Function.update (Function.update s (incomingSource first).source tail) (incomingSource first).dest data) :=
  TeamLink.routine_id (takeFrame_runs (incomingSource first) s data tail hi hw ht he) (code P lib)
    (.incoming first last) (afterReceive last) (fun _ => rfl)

private theorem outgoing_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (data tail : List Bool) (hi : s incident = data ++ tail)
    (hw : s .frameWidth = List.replicate data.length true) (ht : s .tmp = []) (he : s .outgoing = []) :
    StackRuns (code P lib) (6*data.length+2) (.outgoing (takeFrame .next).body.entry) s (beginBlock false)
      (Function.update (Function.update s incident tail) .outgoing data) :=
  TeamLink.routine_id (takeFrame_runs .next s data tail hi hw ht he) (code P lib)
    .outgoing (beginBlock false) (fun _ => rfl)

/-- Fixed parser on arbitrary ingress and egress payloads. The endpoint checker receives
the original bits, and every unrelated port, including the record buffer, is preserved. -/
theorem roles_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (s : Bank) (first last : Bool) (incoming outgoing literalTail wires : List Bool)
    (literal : s metadata = roleBytes first last incoming literalTail)
    (route : s incident = incidentBytes first last incoming outgoing wires)
    (width : s .frameWidth = List.replicate incoming.length true)
    (outWidth : last = false → outgoing.length = incoming.length)
    (tmp : s .tmp = []) (emptyIn : s .incoming = []) (emptyOut : s .outgoing = []) :
    StackRuns (code P lib) (roleTime last incoming.length) .first s (beginBlock last)
      (staged s literalTail wires incoming (if last then [] else outgoing)) := by
  let prefixTail := (if first then incoming else []) ++ literalTail
  let wire := (if last then [] else outgoing) ++ wires
  let s₁ := Function.update s metadata prefixTail
  let src := incomingSource first
  let tail := if first then literalTail else wire
  let s₂ := Function.update (Function.update s₁ src.source tail) src.dest incoming
  have flags := roleFlags_run P lib s first last prefixTail literal
  have take := incoming_run P lib s₁ first last incoming tail (by
    cases first <;> simp_all [s₁,incomingSource,FrameSource.source,tail,prefixTail,wire,incidentBytes,List.append_assoc])
    (by simpa [s₁] using width) (by simpa [s₁] using tmp)
    (by cases first <;> simpa [s₁,incomingSource,FrameSource.dest] using emptyIn)
  have head : StackRuns (code P lib) (2+(6*incoming.length+2)) .first s (afterReceive last) s₂ :=
    flags.trans take
  have hm : s₂ metadata = literalTail := by cases first <;> simp [s₂,s₁,prefixTail,src,incomingSource,tail,FrameSource.source,FrameSource.dest]
  have hw : s₂ incident = wire := by
    cases first <;> simp_all [s₂,s₁,src,incomingSource,tail,wire,FrameSource.source,FrameSource.dest,incidentBytes]
  have hin : s₂ .incoming = incoming := by cases first <;> simp [s₂,src,incomingSource,FrameSource.dest]
  have hout : s₂ .outgoing = [] := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,emptyOut]
  have hs {j : Layout.Port r k (m*g)} (hneMeta : j ≠ metadata) (hneWire : j ≠ incident) (hneIn : j ≠ .incoming) :
      s₂ j = s j := by cases first <;> simp [s₂,s₁,src,incomingSource,FrameSource.source,FrameSource.dest,hneMeta,hneWire,hneIn]
  cases last with
  | true =>
    have he : s₂ = staged s literalTail wires incoming [] := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simpa [h₂,staged,wire] using hw
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simpa [h₄,staged] using hout
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,afterReceive,he] using head
  | false =>
    have second := outgoing_run P lib s₂ outgoing wires (by simpa [wire] using hw)
      (by rw [hs (j := .frameWidth) (by simp) (by simp) (by simp),outWidth rfl]; exact width)
      ((hs (j := .tmp) (by simp) (by simp) (by simp)).trans tmp) hout
    have he : Function.update (Function.update s₂ incident wires) .outgoing outgoing =
        staged s literalTail wires incoming outgoing := by
      funext j
      by_cases h₁ : j = metadata
      · simpa [h₁,staged] using hm
      by_cases h₂ : j = incident
      · simp [h₂,staged]
      by_cases h₃ : j = .incoming
      · simpa [h₃,staged] using hin
      by_cases h₄ : j = .outgoing
      · simp [h₄,staged]
      simpa [staged,h₁,h₂,h₃,h₄] using hs h₁ h₂ h₃
    simpa [roleTime,outWidth rfl,he] using head.trans second

end TeamSite.Processor

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteEndpointTimes

/-!
# Elapsed times recovered from the shared physical frame array

Each accepted local block spends exactly its cumulative native instruction and
burst charge. Summing the verified local transitions identifies the incoming
offset of every processor and fixes the final word-sized elapsed timestamp.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite

open VPVNP RAMTape BurstRAM RAMTape.PublicExprMachine TeamTapeHandoff TeamSiteConsistency

variable {w p r k a teams : ℕ}

/-- The clock recorded by a single independent physical endpoint is exactly the
incoming clock plus the charged local path, without wraparound. -/
theorem EndpointRow.elapsed_cost {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first out : Frame w r}
    {es : List (TeamRAM.Event w)} (row : EndpointRow P pub lib H limit cap first es out) :
    out.elapsed.val = first.elapsed.val + cost es ∧ out.elapsed ≤ limit := by
  cases first with
  | accepted t =>
    obtain ⟨rfl,ht,rfl⟩ := row
    exact ⟨by simp [Frame.elapsed,cost,RAMBuckets.cost],ht⟩
  | live word regs t =>
    obtain ⟨ht,pc,z,fin,_,run,endMode⟩ := row
    have tot := blockWindow_total H limit t cap ht
    have safe : (blockWindow H limit t cap).Safe := by unfold Window.Safe; rw [← tot]; exact limit.isLt
    obtain ⟨_,hg,_,_,_,hz,_⟩ := run.clock safe
    change limit.val = t.val+(blockWindow H limit t cap).global.val at tot
    change fin.elapsed.val = t.val+cost es at hz
    have bounded : fin.elapsed ≤ limit := show fin.elapsed.val ≤ limit.val by omega
    rcases endMode with ⟨_,rfl⟩ | ⟨_,rfl⟩ <;> exact ⟨hz,bounded⟩

private theorem offset_indices (teams : ℕ) (first : Frame w r) (input out : Fin teams → Frame w r)
    (blocks : Fin teams → List (TeamRAM.Event w)) (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val = i.val+1 → input j = out i)
    (time : ∀ j, (out j).elapsed.val = (input j).elapsed.val + cost (blocks j)) :
    ∀ j, (input j).elapsed.val = first.elapsed.val + blockOffset blocks j := by
  induction teams generalizing first with
  | zero => intro j; exact j.elim0
  | succ n ih =>
    refine Fin.cases ?_ ?_
    · simp [head 0 rfl,blockOffset,RAMBuckets.cost]
    · intro j
      have sub := ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => blocks j.succ)
        (fun j h => adj 0 j.succ (by simp [h]))
        (fun i j h => adj i.succ j.succ (by simp [h])) (fun j => time j.succ) j
      rw [sub,time 0,head 0 rfl]
      simp [blockOffset,cost,Nat.add_assoc]

/-- The physical incoming clock agrees with the timestamp used to lay out this
processor's sorter records. This holds even for empty trailing blocks after acceptance. -/
theorem EndpointRows.predecessor_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first : Frame w r}
    {blocks : Fin teams → List (TeamRAM.Event w)} {out : Fin teams → Frame w r}
    (rows : EndpointRows P pub lib H limit cap first (List.ofFn blocks) (List.ofFn out)) (j : Fin teams) :
    (predecessor first out j).elapsed.val = first.elapsed.val + blockOffset blocks j :=
  let checks := native_frame_checks first out
  offset_indices teams first _ out blocks checks.initial checks.adjacent
    (fun i => (((endpointRows_iff_pointwise ..).mp rows i).elapsed_cost).1) j

/-- The final elapsed word stores the total charge of the concatenated native path. -/
theorem EndpointRows.last_elapsed {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (last : out.getLast? = some final) :
    final.elapsed.val = first.elapsed.val + cost rows.flatten := by
  induction rows generalizing first out with
  | nil =>
    have eq : out = [] := checked
    simp [eq] at last
  | cons es rest ih =>
    cases out with
    | nil => simp at last
    | cons next fs =>
      have here := checked.1.elapsed_cost.1
      cases fs with
      | nil =>
        have e : next = final := by simpa using last
        subst final
        cases rest with
        | nil => simpa [cost] using here
        | cons => exact False.elim checked.2
      | cons f fs =>
        have hz := ih checked.2 (by simpa only [List.getLast?_cons_cons] using last)
        simp [hz,here,cost,Nat.add_assoc]

/-- Testing only the actual final halt bit recovers the complete canonical final frame
and exact total time when the initial public timestamp is zero. -/
theorem EndpointRows.final_frame {P : TeamOpcode.Program p r k a} {pub : Fin k → Word w}
    {lib : TeamOpcode.Macros w a} {H limit cap : Word w} {first final : Frame w r}
    {rows : List (List (TeamRAM.Event w))} {out : List (Frame w r)}
    (checked : EndpointRows P pub lib H limit cap first rows out) (zero : first.elapsed = 0)
    (last : out.getLast? = some final) (halt : final.halted = true) :
    out.getLast? = some (.accepted (packed w (cost rows.flatten))) := by
  have he := checked.last_elapsed last
  rw [zero,Fin.val_zero,Nat.zero_add] at he
  cases final with
  | live => contradiction
  | accepted t =>
    change t.val = cost rows.flatten at he
    have word : t = packed w (cost rows.flatten) := by
      apply Fin.ext
      rw [packed_val (he ▸ t.isLt),he]
    exact word ▸ last

end TeamSite

end BorderVNP
end Computability
end OAI

end
