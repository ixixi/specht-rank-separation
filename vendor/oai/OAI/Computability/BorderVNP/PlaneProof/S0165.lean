module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0147

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamSiteLayoutFrames

/-! # Cutting raw register handoffs from a signed processor tape

The first processor reads a pinned initial frame from the literal. Every later processor
reads its predecessor frame from the incident interior bits. Every processor with a
successor reads its proposed outgoing frame from the same stream. The sorter receives
the remaining bytes in their original order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.Layout

open VPVNP BurstRAM RAMTape

variable {r k d w : ℕ}

/-- One tag and one word each for the PC, the registers, and the elapsed clock. -/
def frameSize (r w : ℕ) := 1+(r+2)*w

local notation "P" => Port r k d

private def marks : ℕ → FiniteRoutine P
  | 0 => .ofRoutine { entry := (), code := fun _ => .push .frameWidth true none }
  | n+1 => (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).followedBy (marks n)

private theorem marks_runs (n : ℕ) (s : Stacks P) (ht : s .tmp = []) :
    (marks n).Runs (n*(5*(s .width).length+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+n*(s .width).length) true ++ s .frameWidth)) := by
  induction n generalizing s with
  | zero =>
    simp only [Nat.zero_mul, Nat.zero_add, Nat.add_zero, List.replicate_one, List.singleton_append]
    exact .cons (.push rfl) (.nil ..)
  | succ n ih =>
    let L := (s .width).length
    let mid := Function.update s .frameWidth (List.replicate L true ++ s .frameWidth)
    have h₁ : (WordCopy.mapWord .tmp .frameWidth (fun _ => true) .width).Runs (5*L+2) s mid := by
      simpa [mid,L,List.map_const'] using WordCopy.mapWord_run (.tmp : P) .frameWidth (fun _ => true)
        (show (Port.width : P) ≠ .tmp by intro e; cases e) (by intro e; cases e)
        (by intro e; cases e) s ht
    have h₂ := ih mid (by simpa [mid] using ht)
    change (marks n).Runs (n*(5*L+2)+1) mid
      (Function.update mid .frameWidth (List.replicate (1+n*L) true ++ mid .frameWidth)) at h₂
    change (marks (n+1)).Runs ((n+1)*(5*L+2)+1) s
      (Function.update s .frameWidth (List.replicate (1+(n+1)*L) true ++ s .frameWidth))
    rw [show (n+1)*(5*L+2)+1 = (5*L+2)+(n*(5*L+2)+1) by ring,
      show 1+(n+1)*L = (1+n*L)+L by ring, List.replicate_add, List.append_assoc]
    simpa only [marks,mid,Function.update_idem,Function.update_self] using h₁.followedBy h₂

/-- Prepare a reusable unary frame width from the measured logical word width. -/
def frameMarks : FiniteRoutine P := marks (r+2)

/-- The constructor uses one marker per tag or word bit, independent of all frame values. -/
theorem frameMarks_runs (s : Stacks P) (hw : (s .width).length = w)
    (hs : s .frameWidth = []) (ht : s .tmp = []) :
    frameMarks.Runs ((r+2)*(5*w+2)+1) s
      (Function.update s .frameWidth (List.replicate (frameSize r w) true)) := by
  simpa only [frameMarks,frameSize,hw,hs,List.append_nil] using marks_runs (r+2) s ht

/-- Whether a physical frame is supplied as public initialization, predecessor data,
or a candidate successor. -/
inductive FrameSource | literal | previous | next
  deriving DecidableEq

/-- The physical field supplying this frame. -/
def FrameSource.source : FrameSource → P
  | .literal => metadata
  | .previous | .next => incident

/-- The endpoint checker consumes predecessor and successor data on distinct stacks. -/
def FrameSource.dest : FrameSource → P
  | .literal | .previous => .incoming
  | .next => .outgoing

private def wordPorts (f : FrameSource) : SuccessorFields.WordPort → P
  | .input => f.source
  | .width => .frameWidth
  | .tmp => .tmp
  | .out => f.dest

private theorem wordPorts_injective (f : FrameSource) : Function.Injective (wordPorts (r := r) (k := k) (d := d) f) := by
  intro i j h; cases f <;> cases i <;> cases j <;> simp_all [wordPorts,FrameSource.source,FrameSource.dest]

/-- Consume exactly one fixed-size raw frame. Its tags and canonicality are checked by the
endpoint machine after extraction. -/
def takeFrame (f : FrameSource) : FiniteRoutine P :=
  FiniteRoutine.ofStackCode SuccessorFields.wordCode (wordPorts f) .collect (fun q => decide (q = .done))

/-- The extracted frame preserves every bit, including invalid payloads, and the route
stream now begins with the next field. -/
theorem takeFrame_runs (f : FrameSource) (s : Stacks P) (data tail : List Bool)
    (hin : s f.source = data ++ tail) (hw : s .frameWidth = List.replicate data.length true)
    (ht : s .tmp = []) (he : s f.dest = []) :
    (takeFrame f).Runs (6*data.length+2) s
      (Function.update (Function.update s f.source tail) f.dest data) := by
  let small := s ∘ wordPorts f
  unfold takeFrame
  apply FiniteRoutine.runs_ofStackCode_framed (wordPorts_injective f)
    (src := SuccessorFields.wordCode) (normal := fun q => decide (q = .done)) (entry := .collect)
    (exit := .done) rfl rfl (fun q h => by obtain rfl := of_decide_eq_true h; rfl)
    (SuccessorFields.word_runs small data tail hin hw ht) (fun _ => rfl)
  · intro q
    cases f <;> cases q <;> simp_all [small,wordPorts,FrameSource.source,FrameSource.dest]
  · intro p h
    have hi := Ne.symm (h .input)
    have ho := Ne.symm (h .out)
    simp only [wordPorts] at hi ho
    simp [hi,ho]

end TeamSite.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinSlots

/-! # The signed contraction's actual literal, exterior and pin memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA.Pins
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0073 (exteriorBit pinBit)

variable {R r t d link inner n : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)

/-- Dimensions and scratch bases for the pin reader on one team of the signed contraction. -/
def Wiring.pinLayout (u : Fin (R+1)) (ibase hbase starbase : ℕ) : Layout :=
  ⟨u.val, R+1, r, G.program.length+t, link, d, ibase, hbase, starbase⟩

/-- Concrete data read by the processor-tape parser when its symbolic inputs are the
actual contraction slots. The routing stack follows these initialized RAM fields. -/
def Wiring.processorFields (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    ProcessorFields (G.pinLayout u ibase hbase starbase) where
  literal j := G.program ++ List.ofFn (G.literal u j)
  exterior j := exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))
  pins j := List.ofFn (fun a : Fin (G.program.length+t) => pinBit pin u j a)
  literal_length _ := by simp [Wiring.pinLayout]
  exterior_count _ := exteriorRows_count ..
  link_length i := exteriorRows_width u i _
  pins_length _ := List.length_ofFn

/-- Actual bit occupying position `x` of the flattened secondary fields. Only
the first `d` positions of team zero carry a live index bit. -/
def liveBit (u : Fin (R+1)) (pin : Fin d → Bool) (x : ℕ) : Bool :=
  if u = 0 then if h : x < d then pin ⟨x,h⟩ else false else false

/-- Flattening the per-processor pin fields produces exactly the specified live
index and its clamped padding, in the contraction's processor order. -/
theorem Wiring.processorFields_pins (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) :
    (G.processorFields u pin ext ibase hbase starbase).pinBits =
      List.ofFn fun x : Fin (r*(G.program.length+t)) => liveBit u pin x.val := by
  rw [List.ofFn_mul]
  simp only [ProcessorFields.pinBits, Wiring.processorFields, Wiring.pinLayout]
  congr 1
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  simp only [pinBit, liveBit, finProdFinEquiv_apply_val, Nat.mul_comm (G.program.length+t),
    Nat.add_comm j.val]

/-- The complete signed input word splits into the actual parser initialization segment,
interior bits and canonical trailing zero padding. -/
theorem Wiring.word_processorFields (u : Fin (R+1)) (j : Fin r) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (int : Edge → Bool) (ibase hbase starbase : ℕ) :
    List.ofFn (G.word pin ext int u j) =
      (G.processorFields u pin ext ibase hbase starbase).row j ++
        List.ofFn (fun i => (G.interior j i).elim false int) ++
        List.replicate (n-(2*(G.program.length+t) + R*link + inner)) false := by
  calc
    _ = G.input pin ext int u j := G.read_bits pin ext (fun _ => int) u j
    _ = _ := ?_
  have he := flatten_exteriorRows u j (assignments ext (fun _ (_ : Edge) => false)) pin
  change (exteriorRows u j (assignments ext (fun _ (_ : Edge) => false))).flatten =
    List.ofFn (exteriorBit ext u j) at he
  simp only [Wiring.input, ProcessorFields.row, Wiring.processorFields, TeamTapeInput.inputData,
    List.append_assoc]
  rw [← he]
  rfl

/-- Reading the true secondary word returns its encoded contraction slot at each
position, both on team zero and on the teams with entirely clamped pin fields. -/
theorem Wiring.read_liveBit {w : ℕ} (u : Fin (R+1)) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (ibase hbase starbase : ℕ) (m : Memory w)
    (physical : (G.processorFields u pin ext ibase hbase starbase).ContainsInput m)
    (x : ℕ) (hx : x < r*(G.program.length+t)) :
    m (RoutingISA.livePinAddress (R+1) (G.program.length+t) link x) =
      TeamTapeInputEmit.word w (liveBit u pin x).toNat := by
  calc
    _ = TeamTapeInputEmit.headerWord w (G.processorFields u pin ext ibase hbase starbase).pinBits x :=
      physical.pin x hx
    _ = _ := by rw [G.processorFields_pins]; simp [TeamTapeInputEmit.headerWord, hx]

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionSources

/-!
# Literal and substituted-index sources in the seven-word delivery table

A literal row addresses the original processor input, including the program prefix and
private description suffix. A row for the extra field addresses the independently
prepared substitution array. Its source does not read the live matrix-column pin.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open BorderVNP.RoutingISA VPVNP.BurstRAM

/-- Absolute source base of a data transmission obtained from a public delivery row. -/
def Row.sourceBase (r : Row) (L : Pins.Layout) : ℕ :=
  if r.field = 0 then r.processor*L.stride + r.offset
  else L.ibase + r.processor*L.literal + r.offset

private theorem literal_address_lt (L : Pins.Layout) {p off : ℕ} (hp : p < L.processors)
    (ho : off < L.literal) : p * L.stride + off < L.processors * L.stride := by
  have h : L.literal ≤ L.stride := by unfold Pins.Layout.stride Pins.Layout.offset; omega
  exact (Nat.add_lt_add_left (ho.trans_le h) _).trans_le
    ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.stride hp)

/-- After pin preparation, reading a literal-row source at offset `e` still returns
the actual programmed input bit. This applies equally to code, scalar advice and private
site strings placed in the literal suffix. -/
theorem Row.literal_source {w : ℕ} (r : Row) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (guess : ℕ → Bool) (m : Memory w) (hm : P.ContainsInput m) (e : ℕ)
    (hf : r.field = 0) (hp : r.processor < L.processors) (ho : r.offset+e < L.literal)
    (hi : L.processors * L.stride ≤ L.ibase) (hh : L.processors * L.stride ≤ L.hbase) :
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      TeamTapeInputEmit.headerWord w (P.literal ⟨r.processor,hp⟩) (r.offset+e) := by
  have ha := literal_address_lt L hp ho
  simp only [Row.sourceBase,hf,ite_true,Nat.add_assoc]
  rw [Pins.preparedMemory_other]
  · exact hm.literal ⟨r.processor,hp⟩ ⟨r.offset+e,ho⟩
  · intro j _; omega
  · intro j _ _; omega

/-- An extra-field delivery returns the independently guessed substitution bit on the
index team, and returns zero for each padding position and each other team. -/
theorem Row.pin_source {w : ℕ} (r : Row) (L : Pins.Layout) (guess : ℕ → Bool) (m : Memory w)
    (sep : Pins.Separated L) (e : ℕ) (hf : r.field = 1) (hp : r.processor < L.processors)
    (ho : r.offset+e < L.literal) :
    let i := r.processor * L.literal + (r.offset+e)
    Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
      if L.active i then Fin.ofNat _ (guess i).toNat else 0 := by
  have hpos : r.processor * L.literal + (r.offset+e) < L.count :=
    (Nat.add_lt_add_left ho _).trans_le ((Nat.succ_mul _ _).symm ▸ Nat.mul_le_mul_right L.literal hp)
  simp only [Row.sourceBase,hf,Nat.one_ne_zero,ite_false,Nat.add_assoc]
  exact Pins.preparedMemory_substitute L guess m sep le_rfl hpos

/-- A bit in the ordinary literal appears in an enumerated directory row and that row's
actual addressed source word equals the original bit. -/
theorem Layout.deliver_literal_source {w : ℕ} (d : Layout) (pp lp : ℕ → ℕ × ℕ) (t : Fin d.teams)
    (p : Fin d.processors) (b : Fin d.literal) (hb : 0 < d.block) (hf : 0 < d.fields)
    (L : Pins.Layout) (P : Pins.ProcessorFields L) (hl : d.literal = L.literal)
    (hproc : d.processors = L.processors) (guess : ℕ → Bool) (m : Memory w)
    (hm : P.ContainsInput m) (hi : L.processors*L.stride ≤ L.ibase) (hh : L.processors*L.stride ≤ L.hbase) :
    let pos := p.val * d.stride + b.val
    let dst := lp (t.val * d.sites + pos/d.block)
    ∃ r ∈ d.directory pp lp, ∃ e < r.width, r.team = t.val ∧ r.cell = dst.1 ∧
      r.slot+e = dst.2+pos%d.block ∧
      Pins.preparedMemory L guess m L.count (r.sourceBase L + e) =
        TeamTapeInputEmit.headerWord w (P.literal (p.cast hproc)) b.val := by
  obtain ⟨r,hr,e,he,ht,hp,field,hoff,hcell,hslot⟩ := d.live_delivered pp lp t p ⟨0,hf⟩ hb b
  have hproc' : r.processor < L.processors := hp ▸ (hproc ▸ p.isLt)
  have ho : r.offset+e < L.literal := hoff ▸ (hl ▸ b.isLt)
  refine ⟨r,hr,e,he,ht,by simpa using hcell,by simpa using hslot,?_⟩
  rw [r.literal_source L P guess m hm e field hproc' ho hi hh,hoff]
  congr 2
  exact Fin.ext hp

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryOutputLoad

/-! # Load the output references of the geometry circuit

Five shared frame words locate the reference stream, temporary bit array,
packed result array, word count, and width. The first reference names the
validity bit. Remaining references are supplied in low-to-high bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryOutput

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- Shared output-frame operands, with the source pointer addressing the validity reference. -/
structure Layout where
  /-- Address of the validity reference followed by all word-bit references. -/
  refs : ℕ
  /-- Address of the temporary bit stream. -/
  temp : ℕ
  /-- First address of the result word array. -/
  dest : ℕ
  /-- Number of result words. -/
  count : ℕ
  /-- Number of significant bits in each result word. -/
  width : ℕ

/-- The five addresses and sizes are read from the public geometry frame. -/
def Layout.loaded {w : ℕ} (l : Layout) (pub : Arg → Word w) (m : Memory w) : Prop :=
  let b := (pub 0).val
  m (b+104) = word w l.refs ∧ m (b+105) = word w l.temp ∧
    m (b+106) = word w l.dest ∧ m (b+107) = word w l.count ∧ m (b+108) = word w l.width

/-- The gather loop's persistent registers also retain the operands for packing. -/
def Layout.gatherFrame (l : Layout) (valid : Bool) : Frame :=
  ⟨l.temp,l.count,l.width,l.dest,valid.toNat,l.count*l.width⟩

/-- Read the fields and dereference the validity wire, then advance past it. -/
def loadFields : Code := .block [
  readField 42 104, readField 32 105, readField 35 106, readField 33 107, readField 34 108,
  .constant 38 1, .constant 39 0, .copy 40 32, .copy 41 39,
  .binary .mul 37 33 34, .load 43 42, .load 36 43, .binary .add 42 42 38]

/-- Find the shared frame and load the output-stage operands. -/
def loadOutput : Code := .seq (.publicWord 47 0) loadFields

variable {w : ℕ}

/-- Native effects of the header reads, including a constant, input, or gate
selected by the first reference. The initial bank may be arbitrary. -/
theorem loadOutput_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (a : ℕ) (valid : Bool)
    (h : l.loaded pub m) (hb : (pub 0).val+108 < 2^w)
    (hr : l.refs < 2^w) (ha : a < 2^w)
    (href : m l.refs = word w a) (hv : m a = wordBit w valid) :
    ∃ z, Exact pub mac loadOutput s m [] 24 z m ∧
      (l.gatherFrame valid).stable z ∧ z 40 = word w l.temp ∧ z 41 = 0 ∧
      z 42 = word w (l.refs+1) := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m loadFields
  have first : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep m rfl rfl, by simp [TraceOK,tick]⟩
  have rest : Exact pub mac loadFields t m [] 23 e.bank m :=
    ⟨_,effect_runs pub mac false t m loadFields (by decide),
      by simp [loadFields,readField,Code.block,effect,TraceOK,tick]⟩
  refine ⟨e.bank,first.seq rest,?_⟩
  obtain ⟨h₀,h₁,h₂,h₃,h₄⟩ := h
  have val (n : ℕ) (hn : n ≤ 108) : ((pub 0)+word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val _ _ (by omega),Nat.mod_eq_of_lt (by omega)]
  simp only [e,loadFields,readField,Code.block,effect,Frame.stable,Frame.loaded,Layout.gatherFrame]
  simp [BinaryOp.eval,t,Function.update]
  change ((m ((pub 0)+word w 105).val = word w l.temp ∧
    m ((pub 0)+word w 107).val = word w l.count ∧
    m ((pub 0)+word w 108).val = word w l.width ∧
    m ((pub 0)+word w 106).val = word w l.dest ∧
    m (m (m ((pub 0)+word w 104).val).val).val = word w valid.toNat ∧
    m ((pub 0)+word w 107).val * m ((pub 0)+word w 108).val = word w (l.count*l.width)) ∧ (1 : Word w) = 1) ∧
    m ((pub 0)+word w 105).val = word w l.temp ∧ m ((pub 0)+word w 104).val + 1 = word w l.refs+1
  rw [val 104 (by decide),val 105 (by decide),val 106 (by decide),val 107 (by decide),
    val 108 (by decide),h₀,h₁,h₂,h₃,h₄,word_val _ _ hr,href,word_val _ _ ha,hv,word_mul]
  simp [wordBit,word]

end GeometryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMPrepare

/-!
# Complete physical staging from the delivered advice and source bits

The deterministic prefix performs the actual literal-bit packing, header
reads and indirect gathers. Its post-state has the exact circuit and query
required by the fixed reader, independently of all initial scratch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM

open VPVNP VPVNP.BurstRAM VPVNP.BooleanTranscript RoutingISA

variable {w u v k : ℕ}

/-- Separated physical source and destination regions for a fixed payload.
The locations may be before or after either writable interval. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (v k w : ℕ) : Prop where
  /-- All valuation words precede the decoded literal region. -/
  valuation : gateBase base u v + k ≤ start
  /-- End of the packed word region, including the gather list. -/
  packed : start+(6+3*k+u) < 2^w
  /-- End of the source bit stream in the physical memory. -/
  denseFit : dense+(6+3*k+u)*w < 2^w
  /-- Packed output words cannot overwrite unread literal bits. -/
  denseSeparate : dense+(6+3*k+u)*w ≤ start ∨ start+(6+3*k+u) ≤ dense
  /-- Query source addresses fit the actual address bank. -/
  sourceFit : ∀ i, src i < 2^w
  /-- The query gather never overwrites an unread query source. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- The advice unpack never overwrites a query source. -/
  sourcePacked : ∀ i, src i < start ∨ start+(6+3*k+u) ≤ src i

/-- Precise instruction cost before the first verifier instruction. -/
def prepareTicks (u k w : ℕ) := 15 + DiagonalTallyBits.ticks (6+3*k+u) w + 12 + 11 + 7*u + 1

private theorem setConstants_preserves {m : Memory w} {base a : ℕ} (h : a<base ∨ base+2 ≤ a) :
    setConstants m base a = m a := by
  simp [setConstants,Function.update_of_ne (by omega : a ≠ base+1),Function.update_of_ne (by omega : a ≠ base)]

private theorem gathered_query {m : Memory w} (base : ℕ) (x : Fin u → Bool) :
    queryLoaded (putBits (setConstants m base) (base+2) (List.ofFn x)) base x := by
  refine ⟨fun b => ?_,fun i => ?_⟩
  · rw [putBits_outside _ _ _ _ (.inl (by cases b <;> simp))]
    cases b <;> simp [setConstants,wordBit]
    rfl
  · simpa using putBits_get (setConstants m base) (base+2) (List.ofFn x) ⟨i.val, by simp⟩

set_option maxHeartbeats 1600000 in
/-- The deterministic native prefix constructs the entire input for the
residue evaluator from its delivered payload bits and shared source cells. -/
theorem prepare_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base start dense : ℕ) (src : Fin u → ℕ)
    (c : Circuit (Fin u ⊕ Fin v) k) (x : Fin u → Bool)
    (L : Layout base start dense src v k w) (hpub : (pub 0).val+30 < 2^w)
    (hframe : packFrame pub m dense start (6+3*k+u))
    (hbits : DiagonalTallyBits.WordsAt m dense ((payload w base start c src).map BurstRAM.wordBits))
    (hsrc : ∀ i, m (src i) = wordBit w (x i)) :
    ∃ z mz, Exact pub mac prepare s m [] (prepareTicks u k w) z mz ∧
      (frame base (start+6) c).loaded z ∧ queryLoaded mz base x ∧ hasAdvice mz base (start+6) c := by
  let words := payload w base start c src
  let data := words.map BurstRAM.wordBits
  let n := 6+3*k+u
  let d := frame base (start+6) c
  have hlen : data.length = n := by simp [data,words,n,payload_length]
  have hv : gateBase base u v + k ≤ start := L.valuation
  have hp : start+n < 2^w := L.packed
  have hd : dense+n*w < 2^w := L.denseFit
  have hW : w < 2^w := Nat.lt_pow_self (by decide)
  have hw₂ : 1 < 2^w := by omega
  obtain ⟨t,rt,hs₀,hs₁,hs₂,hs₃,hs₄,hs₅⟩ := beginPack_runs pub mac s m dense start n hframe hpub
  obtain ⟨es,z,rp,tp,keep,_,_⟩ := DiagonalTallyBits.pack_runs pub mac t m data
    (p := dense) (d := start) (width := w)
    (by rw [hs₀,word_val _ _ (by omega)]) (by rw [hs₁,word_val _ _ (by omega)])
    (by rw [hs₂,word_val _ _ (by omega),hlen]) (by rw [hs₃,word_val _ _ hW])
    (by rw [hs₄]; exact word_val _ _ hw₂) le_rfl
    (by intro b hb; obtain ⟨_,_,rfl⟩ := List.mem_map.mp hb; simp [BurstRAM.wordBits]) (hlen ▸ hd)
    (hlen ▸ hp) (hlen ▸ L.denseSeparate) hbits
  let m₀ := DiagonalTallyBits.outputMemory m start data
  have packRun : Exact pub mac DiagonalTallyBits.pack t m [] (DiagonalTallyBits.ticks n w) z m₀ :=
    ⟨es,rp,hlen ▸ tp⟩
  have packed := words_after_pack m start words
  obtain ⟨head,advised,whereAt⟩ := payload_parts (m := m₀) packed
  obtain ⟨q,rh,hload⟩ := loadHeader_runs pub mac z m₀ start d
    ((keep 48 (by decide)).trans hs₅) ((keep 63 (by decide)).trans hs₄) (by dsimp [n] at hp; omega) head
  have hbase : base+2+u ≤ start := by unfold gateBase at hv; omega
  let e := effect false q m₀ gatherSetup
  obtain ⟨hst,hc,hi,hip,hm,htr⟩ := gather_setup_effect d q m₀ hload (by change base+1 < _; omega)
  let m₁ := setConstants m₀ base
  have gsetup : Exact pub mac gatherSetup q m₀ [] 11 e.bank m₁ := by
    have eqm : (effect false q m₀ gatherSetup).mem = m₁ := hm
    exact ⟨e.trace,by simpa only [eqm,e] using effect_runs pub mac false q m₀ gatherSetup (by decide),htr⟩
  let xs := pairs src x
  have hxs : xs.length = u := by simp [xs,pairs]
  have hb : xs.map Prod.snd = List.ofFn x := by simp [xs,pairs,List.map_ofFn,Function.comp_def]
  have sources : sourcesAt m₁ (start+6+3*k) xs := by
    apply sourcesAt_of_words
    · intro i
      have lt : i.val < u := by simpa [xs,pairs] using i.isLt
      rw [show m₁ (start+6+3*k+i.val) = m₀ _ from setConstants_preserves (Or.inr (by omega))]
      simpa [xs,pairs,List.map_ofFn] using whereAt ⟨i.val,lt⟩
    · intro t ht
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      have qs := L.sourceQuery i
      have ps := L.sourcePacked i
      have unp : m₀ (src i) = m (src i) :=
        DiagonalTallyBits.outputMemory_outside _ _ _ _ (by rw [hlen]; exact ps)
      exact ⟨L.sourceFit i, (setConstants_preserves (by omega : src i < base ∨ base+2 ≤ src i)).trans
        (unp.trans (hsrc i))⟩
  obtain ⟨last,gl,hlast⟩ := gather_loop pub mac d e.bank m₁ (base+2) (start+6+3*k) 0 xs hst hc hi hip
    (by simpa [d,frame] using hxs) (by change u<_; dsimp [n] at hp; omega) sources
    (by rw [hxs]; omega) (by rw [hxs]; dsimp [n] at hp; omega)
    (fun t ht => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht; have hh := L.sourceQuery i; rw [hxs]; dsimp; omega)
  have run := rt.seq (packRun.seq (rh.seq (gsetup.seq gl)))
  rw [hb] at run
  refine ⟨last,putBits m₁ (base+2) (List.ofFn x),?_,hlast.1,gathered_query base x,?_⟩
  · rw [show prepareTicks u k w = 15+(DiagonalTallyBits.ticks n w+(12+(11+(7*xs.length+1)))) by
      dsimp only [prepareTicks,n]; rw [hxs]; omega]
    exact run
  · intro i
    rw [putBits_outside _ _ _ _ (Or.inr (by simp; omega))]
    change setConstants m₀ base (start+6+i.val) = _
    rw [setConstants_preserves (Or.inr (by omega))]
    exact advised i

end DiagonalResidueRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdvicePrepareFrame

/-! # Physical operands for unpacking a team's geometry circuit

Four public directory words specify the delivered bit array, the packed array,
its full length (including the output-reference directory), and the physical word
width. The packet uses the same six-word circuit header as the residue reader.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvicePrepare

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM VPVNP.BooleanTranscript RoutingISA
open DiagonalResidueRAM

variable {w u k : ℕ}

/-- Geometry advice directory fields for dense bits, packed words, word count and width. -/
def frame98 (pub : Arg → Word w) (m : Memory w) (dense start count : ℕ) : Prop :=
  let b := (pub 0).val
  m (b+98) = word w dense ∧ m (b+99) = word w start ∧
    m (b+100) = word w count ∧ m (b+101) = word w w

private def registers : Code := .block [
  readField 50 98, readField 53 99, readField 51 100, readField 52 101,
  .copy 48 53, .constant 63 1]

/-- Load the four geometry-frame operands and retain the header pointer. -/
def beginPack : Code := .seq (.publicWord 47 0) registers

/-- Fixed instruction sequence unpacking the entire payload and gathering the query. -/
def prepare : Code := .seq beginPack (.seq DiagonalTallyBits.pack (.seq loadHeader gather))

/-- Evaluate the packed Boolean gate table after its physical operands are ready. -/
def stage : Code := .seq prepare evaluate

/-- Instruction count through header loading and query gathering. -/
def prepareTicks (u count w : ℕ) : ℕ := 15 + DiagonalTallyBits.ticks count w + 12 + 11 + 7*u + 1

/-- Instruction count through the last shared gate and the validity load. -/
def stageTicks (u k count w : ℕ) : ℕ := prepareTicks u count w + (14*k+11)

/-- Memory layout for the whole packet and the gate valuation, including each query source. -/
structure Layout (base start dense : ℕ) (src : Fin u → ℕ) (k w count : ℕ) : Prop where
  /-- The gate valuation ends before the packed advice starts. -/
  valuation : gateBase base u 0 + k ≤ start
  /-- One past the packed advice fits in an address word. -/
  packed : start+count < 2^w
  /-- One past the source stream fits in an address word. -/
  denseFit : dense+count*w < 2^w
  /-- Packed stores preserve every unread advice bit. -/
  denseSeparate : dense+count*w ≤ start ∨ start+count ≤ dense
  /-- The public query addresses fit. -/
  sourceFit : ∀ i, src i < 2^w
  /-- Gathering query bits preserves the remaining query sources. -/
  sourceQuery : ∀ i, src i < base ∨ base+2+u ≤ src i
  /-- Unpacking the packet preserves all query sources. -/
  sourcePacked : ∀ i, src i < start ∨ start+count ≤ src i

/-- Reading the geometry directory sets all pack operands, without modifying memory. -/
theorem beginPack_runs (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (dense start count : ℕ) (h : frame98 pub m dense start count)
    (hb : (pub 0).val+101 < 2^w) :
    ∃ z, Exact pub mac beginPack s m [] 15 z m ∧ z 50 = word w dense ∧ z 53 = word w start ∧
      z 51 = word w count ∧ z 52 = word w w ∧ z 63 = 1 ∧ z 48 = word w start := by
  let t := Function.update s (47 : Reg) (pub 0)
  let e := effect false t m registers
  have rd : Exact pub mac (.publicWord 47 0) s m [] 1 t m :=
    ⟨[tick w], Runs.localStep _ rfl rfl, by simp [TraceOK,tick]⟩
  have tr : TraceOK e.trace [] 14 := by simp [e,registers,readField,Code.block,effect,TraceOK,tick]
  have rs : Exact pub mac registers t m [] 14 e.bank m :=
    ⟨_,effect_runs pub mac false t m registers (by decide),tr⟩
  refine ⟨e.bank,rd.seq rs,?_⟩
  rcases h with ⟨h₀,h₁,h₂,h₃⟩
  have val (n : ℕ) (hn : n ≤ 101) : ((pub 0) + word w n).val = (pub 0).val+n := by
    change ((pub 0).val + (word w n).val) % 2^w = _
    rw [word_val w n (by omega), Nat.mod_eq_of_lt (by omega)]
  simp only [e,registers,readField,Code.block,effect]
  simp [BinaryOp.eval,t,Function.update]
  change m ((pub 0)+word w 98).val = _ ∧ m ((pub 0)+word w 99).val = _ ∧
    m ((pub 0)+word w 100).val = _ ∧ m ((pub 0)+word w 101).val = _ ∧ _ ∧ _
  rw [val 98 (by decide),val 99 (by decide),val 100 (by decide),val 101 (by decide)]
  refine ⟨h₀,h₁,h₂,h₃,rfl,?_⟩
  change m ((pub 0)+word w 99).val = _
  rw [val 99 (by decide)]
  exact h₁

end GeometryAdvicePrepare

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyMemory

/-! # Native memory correctness of the actual per-site sorting rows

The full bit-level input is concatenated once in real-processor order. Initial writes
use time zero, and all later guesses are checked against that same mutable memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP RAMTape RAMSerialization TeamRAM TeamEventRecords
open BurstRAM (Word Memory)
open TeamProbeEmit (widen widenRecord widenAccess)
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
variable {w r k e : ℕ}

/-- All input words in chronological address order, including each processor's program
prefix and exterior pins. -/
def inputMemory (w : ℕ) (input : Fin r → List Bool) : Memory w :=
  let bits := (List.ofFn input).flatten
  RAMMemory.initialMemory bits.length (TeamTapeInputEmit.headerWord w bits)

/-- Actual native access sequence, zero-extended onto the doubled-phase sorter. -/
def actions (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    List (TeamRecords.Access (Word (w+1))) :=
  let bits := (List.ofFn input).flatten
  (TeamTranscript.accesses Event.action bits.length (TeamTapeInputEmit.headerWord w bits)
    (List.ofFn blocks).flatten).map widenAccess

private theorem widen_probes (hw : 0 < w) (a : ℕ) (bits : List Bool) :
    (TeamTapeInputEmit.probes w a bits).map widenRecord = TeamTapeInputEmit.probes (w+1) a bits := by
  have hh : 1 < 2^w := Nat.one_lt_two_pow hw.ne'
  have one (b : Bool) : widen (TeamTapeInputEmit.word w b.toNat) = TeamTapeInputEmit.word (w+1) b.toNat := by
    apply Fin.ext
    change b.toNat % 2^w = b.toNat % 2^(w+1)
    rw [Nat.mod_eq_of_lt (by have := b.toNat_le; omega), Nat.mod_eq_of_lt (by have := b.toNat_le; rw [pow_succ]; omega)]
  induction bits generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [TeamTapeInputEmit.probes,List.map_cons,ih]
    exact congrArg (· :: TeamTapeInputEmit.probes (w+1) (a+1) bs)
      (show widenRecord (TeamTapeInputEmit.probe w a b) = TeamTapeInputEmit.probe (w+1) a b from
        by exact congrArg (TeamRecords.Record.mk a 0 (0 : Word (w+1))) (one b))

private theorem chronological (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w)) :
    chronology input blocks =
      ((TeamTapeInputEmit.probes w 0 (List.ofFn input).flatten) ++ historyFields 1 (List.ofFn blocks).flatten).map widenRecord := by
  simp only [chronology,List.map_append,widen_probes hw]

/-- Every emitted field is an admissible claim for its own native access. The times of
the claims are exactly the ordered logical times, including all time-zero writes. -/
theorem chronology_spec {S : Type*} (hw : 0 < w) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    TeamRecords.Matches (actions input blocks) (chronology input blocks) ∧ TeamRecords.Timed (actions input blocks) := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw, actions]
  refine ⟨TeamProbeEmit.matches_widen ?_,(TeamProbeEmit.timed_widen_iff _).mpr (TeamTranscript.accesses_timed ..)⟩
  change TeamRecords.Matches (TeamRecords.initialization bits.length h ++ TeamTranscript.probes Event.action 1 es) _
  rw [TeamTapeInputEmit.probes_initialization]
  exact List.rel_append (TeamRecords.matches_transcript ..) (history_spec 1 es (arity_of_local loc)).1

/-- A full widened transcript agrees with the proposed physical fields exactly when
the register path used the actual RAM words initialized by the real raw input. -/
theorem chronology_eq_transcript_iff {S : Type*} (hw : 0 < w) (input : Fin r → List Bool)
    (blocks : Fin r → List (Event w)) {P : S → Instr w S} {s : S}
    (loc : Local P s (List.ofFn blocks).flatten) :
    chronology input blocks = TeamRecords.transcript (fun _ => 0) (actions input blocks) ↔
      Correct (inputMemory w input) (List.ofFn blocks).flatten := by
  let bits := (List.ofFn input).flatten
  let es := (List.ofFn blocks).flatten
  let h := TeamTapeInputEmit.headerWord w bits
  rw [chronological hw,actions,TeamProbeEmit.widen_transcript_iff,TeamTranscript.accesses,
    TeamTapeInputEmit.probes_initialization,TeamRecords.transcript_initialization]
  have start := TeamRecords.transcript_initialization bits.length h []
  simp only [List.append_nil,TeamRecords.transcript] at start
  rw [start,List.append_right_inj]
  exact history_eq_transcript_iff loc _ _

/-- The complete interior bit assignment is unique for each locally valid path on
true memory and a fixed handoff chain. This uses the actual initialized and appended
physical rows, and all virtual sort blocks are checked on their real owners. -/
theorem unique_links_iff_native {S : Type*} (hr : 0 < r) (hw : 2 ≤ w+1)
    (hc : 2^(Nat.clog 2 r)*2^e < 2^(w+1)) (input : Fin r → List Bool) (blocks : Fin r → List (Event w))
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (hi : ∀ j, 2*(TeamTapeInputEmit.rowStart input j + (input j).length) ≤ 2^(w+1))
    (hf : ∀ j, ∀ z ∈ rowFields input blocks j, ProbeFits z)
    (hfit : ∀ j, 2*(rowFields input blocks j).length ≤ 4*2^e)
    {P : S → Instr w S} {s : S} (loc : Local P s (List.ofFn blocks).flatten) :
    let x := rowInput e (padRows (realRows input blocks))
    (∃! links : Edge r k w e (w+1) → Bool,
      (∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
        ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      execute P s (inputMemory w input) ((List.ofFn blocks).flatten.map Event.choices) = some (List.ofFn blocks).flatten := by
  have positive : 0 < w := by omega
  have he : realRows input blocks = fun j => packRow (rowFields input blocks j) (hf j) := by
    funext j; exact realRows_eq_packRow _ _ _ (hi j) (hf j)
  obtain ⟨hm,ht⟩ := chronology_spec positive input blocks loc
  dsimp only
  have h := unique_interior_iff hr hw hc frames _ hf hfit hm ht (chronology_perm input blocks)
  dsimp only at h
  rw [he,h,
    chronology_eq_transcript_iff positive input blocks loc,execute_iff]
  exact ⟨fun correct => ⟨loc,correct,rfl⟩, fun h => h.2.1⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyLinks

/-! # Individual accepted assignments of physical sorter and handoff links

For a fixed path and its emitted records, even a single successful interior assignment
forces the native old-word transcript and the canonical register and sorting messages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP BurstRAM RAMTape RAMLayout RAMMemory RAMSerialization RAMSort RAMBoundary
open TeamContraction.Wires TeamTapeSorting TeamTapeInputRoute.Verify
open scoped Classical

variable {r k w e W : ℕ}

/-- The actual canonical transmitted bits for a fixed array of emitted words and the
computed register frames at the internal real-site boundaries. -/
def canonicalLinks (hw : 2 ≤ W) (frames : Fin (r-1) → TeamTapeHandoff.Frame w k)
    (x : ℕ → Option (WordRecord W)) : Edge r k w e W → Bool :=
  edgeEquiv.symm (frameAssignment frames,
    encodeFields hw (actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)) (actualFits x))

/-- For each individual raw interior assignment, acceptance at every real owner forces
the native memory history and every canonical register and sorting bit. Conversely
those canonical bits pass all local checks whenever the guesses are the native history. -/
theorem valid_links_iff (hr : 0 < r) (hw : 2 ≤ W) (hc : 2^(Nat.clog 2 r)*2^e < 2^W)
    (frames : Fin (r-1) → TeamTapeHandoff.Frame w k) (x : ℕ → Option (WordRecord W))
    {es : List (TeamRecords.Access (Word W))} {rs : List (TeamRecords.Record (Word W))}
    (he : TeamRecords.Matches es rs) (ht : TeamRecords.Timed es)
    (hp : (rs.flatMap TeamRecords.pair).Perm (occupied ((2+e)+Nat.clog 2 r) x))
    (links : Edge r k w e W → Bool) :
    ((∀ j, List.ofFn ((edgeEquiv links).1 j) = (frames j).bits) ∧
      ∀ j, ownerValid hw hc (edgeEquiv links).2 x (primary j) (secondary j)) ↔
      links = canonicalLinks hw frames x ∧ rs = TeamRecords.transcript (fun _ => 0) es := by
  let m := actualMemoryMessages (2+e) (Nat.clog 2 r) (wire x)
  have hf : m.FitsWord := actualFits x
  rw [allOwners_iff hr]
  simp only [valid,forall_and]
  rw [pairedMemory_iff_transcript x _ he ht hp]
  constructor
  · rintro ⟨f,fmt,mem,history⟩
    refine ⟨edgeEquiv.injective ?_,history⟩
    rw [canonicalLinks,Equiv.apply_symm_apply]
    apply Prod.ext
    · funext j; exact List.ofFn_injective ((f j).trans (frameAssignment_bits frames j).symm)
    · exact fields_eq_encode hw hc _ m hf fmt mem
  · rintro ⟨rfl,hist⟩
    simp only [canonicalLinks,Equiv.apply_symm_apply]
    exact ⟨frameAssignment_bits frames,format_encode hw hc m hf,memory_encode hw hc m hf,hist⟩

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteConsistencyHandoff

/-! # Gluing the physically shared handoff fields across all real sites

An internal sender and its successor inspect the identical raw bits in the actual wire
assignment. Canonical frame encoding is injective, so the decoded incoming control and
clock are the preceding outgoing control and clock. The final halt is checked locally and
adds no wire variable. All these checks also apply to a valid zero-weight path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSiteConsistency

open VPVNP TeamContraction.Wires TeamTapeHandoff
open BurstRAM (Word)
open TeamSite.Endpoint (closeMode)

variable {r k w : ℕ}

/-- The internal array consists of the non-final real processor outputs in index order. -/
def internalFrames (out : Fin r → Frame w k) (i : Fin (r-1)) : Frame w k :=
  out ⟨i.val,by have := i.isLt; omega⟩

/-- Register-link readout at the incoming and outgoing checks of the actual processors,
with the program's public first frame taking the place of a missing predecessor. -/
structure FrameChecks (raw : Fin (r-1) → Fin (frameWidth k w) → Bool) (first : Frame w k)
    (input out : Fin r → Frame w k) : Prop where
  /-- Public first-processor state. -/
  initial : ∀ j, j.val = 0 → input j = first
  /-- Decoded canonical predecessor at each real internal boundary. -/
  received : ∀ j, 0 < j.val → (input j).bits = frameInput raw true j
  /-- Actual transmitted canonical output at each real internal boundary. -/
  sent : ∀ j, j.val+1 < r → (out j).bits = frameInput raw false j

/-- The real finish table returns its successful label exactly for a correct frame.
This includes `sg = none`: the validity check precedes the signed zero contribution. -/
theorem finishLabel_done_iff {p a pub m g : ℕ} {P : TeamOpcode.Program p k pub a} {Q : Type}
    (sg : Option Bool) (live : Option (Fin p)) (last : Bool) (regs : Fin k → Word w)
    (elapsed : Word w) (candidate : List Bool) :
    TeamSite.Endpoint.finishLabel sg (TeamSite.Endpoint.valid (closeMode live) last regs elapsed candidate) =
      (TeamSite.Endpoint.Label.done sg : TeamSite.Endpoint.Label P Q m g) ↔
      if last then live = none else (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate := by
  cases last with
  | false =>
    by_cases h : (TeamLocalClock.Finish.frame (closeMode live) regs elapsed).bits = candidate <;>
      simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,h]
  | true =>
    cases live <;> simp [TeamSite.Endpoint.finishLabel,TeamSite.Endpoint.valid,closeMode,TeamLocalClock.Finish.Mode.halted]

/-- Raw slot agreement forces exact equality of the two neighboring typed frames. -/
theorem FrameChecks.adjacent {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (i j : Fin r) (h : j.val = i.val+1) : input j = out i := by
  have hi := i.isLt
  have hj := j.isLt
  let b : Fin (r-1) := ⟨i.val,by omega⟩
  have ei : i = ⟨b.val,by have := b.isLt; omega⟩ := rfl
  have ej : j = ⟨b.val+1,by have := b.isLt; omega⟩ := Fin.ext h
  have same := adjacent_frame b
  rw [← ei,← ej] at same
  apply Frame.bits_injective
  rw [checks.received _ (by omega),checks.sent _ (by omega),frameInput,frameInput,same]

/-- Internal output bits uniquely determine every actual raw frame wire, even when the
first processor also happens to be the final processor. -/
theorem FrameChecks.assignment {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) : raw = frameAssignment (internalFrames out) := by
  funext i
  apply List.ofFn_injective
  rw [frameAssignment_bits]
  let j : Fin r := ⟨i.val,by have := i.isLt; omega⟩
  have hj : j.val+1 < r := by have := i.isLt; dsimp [j]; omega
  have he := checks.sent j hj
  simpa [frameInput,frameIndex,j,internalFrames,show i.val+1 < r from hj] using he.symm

private theorem chain_indices (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) := by
  induction r generalizing first with
  | zero => simp [Chain]
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ]
    refine ⟨(head 0 rfl ▸ step 0),?_⟩
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ)
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]
    · intro j; exact step j.succ

/-- Canonical physical predecessor decoding and sender equality join the local transition
tables to the original sequential register chain, without a further link assumption. -/
theorem FrameChecks.chain {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    Chain P limit first (List.ofFn chunks) (List.ofFn out) :=
  chain_indices P limit r first input out chunks checks.initial checks.adjacent step

/-- A native sequential chain and any locally validated physical chain yield the same
complete frame list and the same canonical interior register-link bits. -/
theorem FrameChecks.native_frames {raw first input out} (checks : FrameChecks (r := r) (k := k) (w := w)
    raw first input out) (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (chunks : Fin r → List (TeamRAM.Event w)) (frames : Fin r → Frame w k)
    (native : Chain P limit first (List.ofFn chunks) (List.ofFn frames))
    (step : ∀ j, nextFrame P limit (input j) (chunks j) = some (out j)) :
    out = frames ∧ raw = frameAssignment (internalFrames frames) := by
  have he := List.ofFn_injective (chain_unique P limit (checks.chain P limit chunks step) native)
  exact ⟨he, he ▸ checks.assignment⟩

/-- Input to site zero is public; later sites receive the exact preceding native output. -/
def predecessor (first : Frame w k) (out : Fin r → Frame w k) (j : Fin r) : Frame w k :=
  if h : 0 < j.val then out ⟨j.val-1,by have := j.isLt; omega⟩ else first

/-- Conversely, the native frames fill the true handoff wires once and pass the receiver
and sender tests at every endpoint. -/
theorem native_frame_checks (first : Frame w k) (out : Fin r → Frame w k) :
    FrameChecks (frameAssignment (internalFrames out)) first (predecessor first out) out := by
  constructor
  · intro j h; simp [predecessor,h]
  · intro j h; simp [predecessor,frameInput,frameIndex,h,frameAssignment_bits,internalFrames]
  · intro j h; simp [frameInput,frameIndex,h,frameAssignment_bits,internalFrames]

private theorem indexed_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (r : ℕ) (first : Frame w k) (input out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (head : ∀ j, j.val = 0 → input j = first)
    (adj : ∀ i j, j.val=i.val+1 → input j = out i)
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) :
    ∀ j, nextFrame P limit (input j) (chunks j) = some (out j) := by
  induction r generalizing first with
  | zero => intro j; exact j.elim0
  | succ r ih =>
    rw [List.ofFn_succ,List.ofFn_succ] at chain
    refine Fin.cases (head 0 rfl ▸ chain.1) ?_
    apply ih (out 0) (fun j => input j.succ) (fun j => out j.succ) (fun j => chunks j.succ) _ _ chain.2
    · intro j h; apply adj 0 j.succ; simp [h]
    · intro i j h; apply adj i.succ j.succ; simp [h]

/-- Each physical owner's predecessor in the canonical native assignment realizes exactly
the next-frame equation of the global native register chain. -/
theorem native_step (P : Control w k → TeamRAM.Instr w (Control w k)) (limit : Word w)
    (first : Frame w k) (out : Fin r → Frame w k) (chunks : Fin r → List (TeamRAM.Event w))
    (chain : Chain P limit first (List.ofFn chunks) (List.ofFn out)) (j : Fin r) :
    nextFrame P limit (predecessor first out j) (chunks j) = some (out j) :=
  let checks := native_frame_checks first out
  indexed_step P limit r first _ out chunks checks.initial checks.adjacent chain j

end TeamSiteConsistency

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamSiteStop

/-! # Exact physical outcomes of a stopped processor instruction loop

The clock guard preserves the bank on a live handoff or an accepted halt. An
admitted but out-of-range read interval stops at the range check's rejecting
label before any old-word guess. These failures remain distinguishable from
a valid chunk of signed weight zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamSite.SupplyRun

open VPVNP RAMTape TeamPrivateFragment TeamSiteChoices
open BurstRAM (Word wordBits)
open TeamRAM (Event)
open RAMSerialization (WordRecord)

variable {Q Γ : Type} {w p r k a m g H : ℕ} {hw : 2 ≤ w+1}

/-- A genuine local close, or an invalid halt outside all local close labels. -/
def Outcome (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g) (sg : Option Bool)
    (pc : Fin p) (label : Loop.Label P Q m g) : Verdict → Prop
  | .accepted => label = .close sg none
  | .handoff => label = .close sg (some pc)
  | .reject => Loop.code P lib label = .halt false ∧ ∀ z live, label ≠ .close z live

private theorem noncallback_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (pub : Fin k → Word w) (s : TeamOpcode.State w p r) (c : Window w) (sg : Option Bool)
    (ex : TeamLocalClock.Loop.Exit p r a) (q : Loop.Label P Q m g)
    (guard : exit P pub s c = ex) (terminal : ∀ out, ex ≠ .callback out)
    (row : Loop.code P lib (.clock sg (.exit ex)) = .goto q) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) :
    ∃ n ≤ Work.closeBudget w, StackRuns (replay (Loop.code P lib)) n
      (.clock sg (.enter s.pc),suffix) base (q,suffix) base := by
  obtain ⟨t,ht,run⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
  change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at run
  rw [guard, noncallback_bank P pub s c (fun o => guard ▸ terminal o),
    installStacks_eq (fun _ _ he => Port.clock.inj he) base _ (congrFun clock)] at run
  have go : StackRuns (replay (Loop.code P lib)) 1 (.clock sg (.exit ex),suffix) base (q,suffix) base :=
    replay_segment (.cons (.goto row) (.nil ..)) suffix
  exact ⟨t+1,by unfold Work.closeBudget; omega,run.trans go⟩

private theorem invalid_run (P : TeamOpcode.Program p r k a) (lib : Fin a → Macro Q Γ m g)
    (sg : Option Bool) (pc : Fin p) (bank : BurstRAM.PrivateRAM.LogConfig w p r)
    (out : TeamOpcode.Exit p r a) (bad : Invalid bank out) (win : Window w) (tick : Word w)
    (pub : Fin k → Word w) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g)))
    (ready : Work.Ready hw H rs base) (clock : base ∘ Port.clock = win.callbackBank pub bank.reg tick)
    (suffix : List Bool) :
    ∃ t q b, t ≤ 1+TeamBurstCallback.rejectCost w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.exit (.callback out)),suffix) base (q,suffix) b ∧
      Outcome P lib sg pc q .reject := by
  cases bad with
  | nativeReject | nativeReturn =>
    exact ⟨1,.reject,base,Nat.le_add_right ..,.cons (.goto rfl) (.nil ..),rfl,fun _ _ => by simp⟩
  | badAddress j addr len next overflow =>
    obtain ⟨t,ht,b,run,halt⟩ := Work.reject_burst_label P lib sg j addr len next ready
      (bank.reg addr) (bank.reg len) tick win.cap (congrFun clock (.isa (.reg addr)))
      (congrFun clock (.isa (.reg len))) (congrFun clock .stamp) (congrFun clock .maxBurst)
      (fun h => Nat.not_le_of_lt overflow h.2) suffix
    exact ⟨t,_,b,ht,run,halt,fun _ _ => by simp⟩

/-- Every stopping case of the source loop has its exact physical path on the unchanged
remaining choice stream. Successful terminal cases leave all machine data intact. -/
theorem stop_run (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) (s : TeamOpcode.State w p r) (c : Window w)
    (supply : Supply) (v : Verdict) (halt : Run P pub lib fuel s c supply [] s c v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base) :
    ∃ t q b, t ≤ Work.closeBudget w ∧
      StackRuns (replay (Loop.code P lib)) t (.clock sg (.enter s.pc),suffix) base (q,suffix) b ∧
      Outcome P lib sg s.pc q v ∧ (v ≠ .reject → b = base) := by
  cases halt with
  | accept h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg none) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | handoff h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ (.close sg (some s.pc)) h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,rfl,fun _ => rfl⟩
  | rejectGuard h =>
    obtain ⟨t,ht,run⟩ := noncallback_run P lib pub s c sg _ .reject h (fun _ => by simp) rfl base suffix safe clock
    exact ⟨t,_,base,ht,run,⟨rfl,fun _ _ => by simp⟩,fun _ => rfl⟩
  | rejectCallback admit _ reason =>
    let win := c.charge (opcodeBurst P s).val
    let cb := win.callbackBank pub (TeamOpcode.prepare P pub s).2.reg c.first
    let mid := installStacks Port.clock base cb
    obtain ⟨t,ht,guard⟩ := Loop.clock_run P lib sg pub s c.block c.global c.elapsed c.cap safe base clock suffix
    change StackRuns (replay (Loop.code P lib)) _ _ _ (.clock sg (.exit (exit P pub s c)),suffix) (installStacks Port.clock base (outputBank P pub s c)) at guard
    rw [admit, callback_bank P pub s c _ admit] at guard
    have hb : mid ∘ Port.clock = cb := funext fun j => installStacks_at (fun _ _ he => Port.clock.inj he) ..
    obtain ⟨u,q,b,hu,run,failed⟩ := invalid_run P lib sg s.pc _ _ reason win c.first pub rs mid (ready.installClock cb) hb suffix
    exact ⟨t+u,q,b,by unfold Work.closeBudget; omega,guard.trans run,failed,fun h => (h rfl).elim⟩

/-- Every complete source execution, including any rejected one, consumes its precise
choice spelling in the actual site loop. A successful closure retains the full record
and clock output for the physical outgoing frame and sorting tests. -/
theorem Run.replay (P : TeamOpcode.Program p r k a) (pub : Fin k → Word w)
    (lib : Fin a → Macro Q Γ m g) (fuel : ℕ) {s last : TeamOpcode.State w p r} {c fin : Window w}
    {supply : Supply} {es : List (Event w)} {v : Verdict} (run : Run P pub lib fuel s c supply es last fin v)
    (sg : Option Bool) (rs : List (WordRecord (w+1))) (base : Stacks (Port r k (m*g))) (suffix : List Bool)
    (safe : c.Safe) (clock : base ∘ Port.clock = c.bank pub s) (ready : Work.Ready hw H rs base)
    (space : rs.length+2*c.block.val ≤ 4*H) :
    ∃ t q b, t ≤ Work.chunkBudget w m g fuel es + Work.closeBudget w ∧
      StackRuns (TeamPrivateFragment.replay (Loop.code P lib)) t (.clock sg (.enter s.pc),chunkBits es++suffix) base (q,suffix) b ∧
      Outcome P lib (chunkSign sg es) last.pc q v ∧ (v ≠ .reject →
        Work.Ready hw H (rs++chunkSlots (c.elapsed.val+1) es) b ∧ b ∘ Port.clock = fin.bank pub last) := by
  have ch := run.chunk
  obtain ⟨n,mid,hn,body,hwork,hclock,_⟩ := ch.run P lib fuel pub sg rs base suffix safe clock ready space
  obtain ⟨t,q,b,ht,stop,ok,steady⟩ := stop_run P pub lib fuel last fin _ v run.stopped (chunkSign sg es)
    _ mid suffix (ch.clock safe).2.2.1 hclock hwork
  exact ⟨n+t,q,b,Nat.add_le_add hn ht,body.trans stop,ok,fun h => steady h ▸ ⟨hwork,hclock⟩⟩

end TeamSite.SupplyRun

end BorderVNP
end Computability
end OAI

end
