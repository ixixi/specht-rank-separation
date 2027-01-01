module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0278
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0156
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBundleCopy

/-! # Native copying of scalar bundle-directory sections -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BundleDirectory

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket
open BottomReports.Writer (write write_outside)

/-- Copy one scalar and advance both physical addresses. -/
def copyStep : Code := .block [.load 53 50,.store 52 53,.binary .add 50 50 63,.binary .add 52 52 63]

/-- Copy the half-open sorted section, omitting its markers. -/
def copySection : Code := .whileLt 50 51 copyStep

/-- Only the two cursors and the scalar temporary are changed by the copy loop. -/
theorem copy_keeps {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (h : Runs pub mac copySection s m es t mt)
    (r : Reg) (h50 : r ≠ 50) (h52 : r ≠ 52) (h53 : r ≠ 53) : t r = s r := by
  exact h.keepsReg (by simp [copySection,copyStep,Code.block,Code.keeps,h50,h52,h53])

/-- Exact chronological word copy, including the guard on an empty range and
both possible orders of the two disjoint allocations. -/
theorem copy_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a d : ℕ) (xs : List ℕ)
    (src : (s 50).val = a) (stop : (s 51).val = a+xs.length) (dst : (s 52).val = d)
    (one : (s 63).val = 1) (stored : WordsAt (readings m) a xs)
    (apart : a+xs.length ≤ d ∨ d+xs.length ≤ a) (fit : d+xs.length < 2^w) :
    BoundedRun pub mac copySection s m (5*xs.length+1) (fun z =>
      z.reg 50 = a+xs.length ∧ z.reg 52 = d+xs.length ∧ z.mem = write (readings m) d xs) := by
  induction xs generalizing a d s m with
  | nil =>
    simp only [List.length_nil,Nat.add_zero] at stop ⊢
    exact ⟨_,s,m,.whileDone (show ¬(s 50).val<(s 51).val by omega),le_rfl,src,dst,rfl⟩
  | cons x xs ih =>
    simp only [List.length_cons] at stop apart fit
    have hstop := (s 51).isLt
    have val : readings m a = x := by simpa using stored ⟨0,by simp⟩
    have safe : copyStep.fixedSafe w (readings pub) (.ofWords s m) := by
      simp [copyStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
        addressOpFits,NatState.ofWords,readings,Function.update,src,dst,one]; omega
    obtain ⟨es,t,mt,step,hc,hr⟩ := copyStep.runFixed pub mac s m safe
    have reg (i : Reg) := congrFun (congrArg NatState.reg hr) i
    have hm := congrArg NatState.mem hr
    have next : readings mt = Function.update (readings m) d x := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,Function.update,NatState.ofWords,
        src,dst,readings,show (m a).val=x from val] using hm
    have ha : (t 50).val = a+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,src,one] using reg 50
    have hd : (t 52).val = d+1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,addressOp,NatState.ofWords,
        Function.update,readings,dst,one] using reg 52
    have hn : (t 51).val = a+1+xs.length := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,
        readings,stop,Nat.add_assoc,Nat.add_comm 1] using reg 51
    have hu : (t 63).val = 1 := by
      simpa [copyStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,Function.update,readings,one]
        using reg 63
    have ht : WordsAt (readings mt) (a+1) xs := by
      intro i
      have := i.isLt
      rw [next,Function.update_of_ne (by rcases apart with h | h <;> omega : a+1+i.val ≠ d)]
      simpa [Nat.add_assoc,Nat.add_comm 1] using stored i.succ
    obtain ⟨fs,u,mu,tail,hf,us,ud,um⟩ := ih t mt (a+1) (d+1) ha hn hd hu ht
      (by rcases apart with h | h <;> omega) (by omega)
    refine ⟨_,u,mu,.whileStep (show (s 50).val < (s 51).val by omega) step tail,?_,?_,?_,?_⟩
    · change 1+traceCost (es++fs) ≤ 5*(xs.length+1)+1
      rw [show traceCost (es++fs) = traceCost es+traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost es ≤ 4 at hc
      omega
    · simpa [Nat.add_assoc,Nat.add_comm 1] using us
    · simpa [Nat.add_assoc,Nat.add_comm 1] using ud
    · rw [write,←next]; exact um

end Packing.BundleDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallExtension

/-! # Pinned operands for the cube's secondary-header constructor

The additional three scalar words in the ordinary 81-word extension hold
the block count, the length of the geometry profile, and the physical
declaration cap. The cube uses its existing alphabet, dimension, block
width and header-pointer words. The geometry reader installs its own
disjoint fields on the same extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeHeaderInstall

open VPVNP.BurstRAM DiagonalResidueRAM TeamContraction.JointHeader
open TeamContraction.ProcessorSlots

/-- Scalar values used by the secondary header bootstrap, indexed by their
absolute primary frame field. -/
def operand (header d a bc blocks profile cap field : ℕ) : Option ℕ :=
  match field with
  | 59 => some d
  | 60 => some a
  | 61 => some bc
  | 63 => some header
  | 109 => some blocks
  | 110 => some profile
  | 111 => some cap
  | _ => none

/-- Fill the seven cube scalar fields, retaining all other physical operands
including the power table in field 62. -/
def pinFields {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) : Word w :=
  match operand header d a bc blocks profile cap (j.val+31) with
  | some v => word w v
  | none => old j

/-- All other extension slots, including the power table and placement arrays,
retain the values supplied by the caller. -/
theorem pinFields_other {w : ℕ} (old : Fin 81 → Word w) (header d a bc blocks profile cap : ℕ)
    (j : Fin 81) (outside : j.val+31 ∉ [59,60,61,63,109,110,111]) :
    pinFields old header d a bc blocks profile cap j = old j := by
  have h : operand header d a bc blocks profile cap (j.val+31) = none := by
    unfold operand
    split <;> simp_all
  simp [pinFields,h]

/-- Put the secondary header immediately after the geometry allocation and
fill both parts of the actual processor's extended frame. -/
def jointFields {w : ℕ} (old : Fin 81 → Word w) (fresh profile gates outputs width off ell : ℕ)
    (d n blocks b h s : ℕ) : Fin 81 → Word w :=
  GeometryAdvice.Allocation.fields
    (pinFields old (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s))
    fresh profile gates outputs width off ell

/-- Any resident copy of the chosen joint extension supplies the prescribed cube scalars. -/
theorem resident_operand_at {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    {field value : ℕ}
    (installed : ∀ j : Fin 81, 31+j.val=field → m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  have hfield : field ∈ [59,60,61,63,109,110,111] := by
    unfold operand at chosen
    split at chosen <;> simp_all
  have fieldBounds : 31 ≤ field ∧ field ≤ 111 := by simp at hfield; omega
  let j : Fin 81 := ⟨field-31,by omega⟩
  have e : j.val+31 = field := by dsimp [j]; omega
  have hgeo : j.val+31 ∉ [96,97,98,99,100,101,104,105,106,107,108] := by
    simp [e] at hfield ⊢
    omega
  have raw := installed j (by omega)
  unfold jointFields at raw
  rw [GeometryAdvice.Allocation.fields_other _ _ _ _ _ _ _ _ j hgeo] at raw
  simp only [pinFields,e,chosen] at raw
  have eqn : (pub 0).val+31+j.val = (pub 0).val+field := by omega
  rw [eqn] at raw
  exact (congrArg Fin.val raw).trans (word_val w value fit)

/-- Read from a complete freshly installed extension. -/
theorem resident_operand {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (installed : ∀ j : Fin 81, m ((pub 0).val+31+j.val) =
      jointFields old fresh profile gates outputs width off ell d n blocks b h s j)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value :=
  resident_operand_at pub m old fresh profile gates outputs width off ell d n blocks b h s (fun j _ => installed j) chosen fit

/-- Readback of any pinned cube scalar from the real processor startup,
after the residue, reference and geometry extensions have been jointly installed. -/
theorem boot_operand {w D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {f : BroadcastFrame} {A : AdviceLayout} {p : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {reg : Bank w} {m : Memory w}
    (boot : BootHeaderState F f A p pub bits reg m)
    (old : Fin 81 → Word w) (fresh profile gates outputs width off ell d n blocks b h s : ℕ)
    (pins : p.extension = jointFields old fresh profile gates outputs width off ell d n blocks b h s)
    {field value : ℕ} (chosen : operand (GeometryAdvice.Allocation.stop fresh profile gates outputs width w)
      d (n+1) (h*b) blocks profile (Cube.Physical.declarationCap n d blocks b h s) field = some value)
    (fit : value < 2^w) : readings m ((pub 0).val+field) = value := by
  exact resident_operand pub m old fresh profile gates outputs width off ell d n blocks b h s
    (fun j => (boot.extension j).trans (congrFun pins j)) chosen fit

end RoutingISA.CubeHeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryPreparedInput

/-! # Geometry input survives the substituted-index choices at evaluation startup

The pin stage writes the substituted-index interval and the live copy on the lead team. The
geometry evaluator reads the original processor fields, the common copied header and the boot
frame. Separation of those three intervals preserves the geometry input for every guessed index.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA TeamContraction ProcessorSlots JointHeader

/-- The boot state words read by the geometry evaluator, independent of transient registers. -/
structure ProfileOperands {w d : ℕ} {L : Pins.Layout} (P : Pins.ProcessorFields L) (f : BroadcastFrame)
    (A : AdviceLayout) (rp : ReferencePacket w d) (pub : Arg → Word w) (bits : List Bool) (mem : Memory w) : Prop where
  /-- Original time-zero words on the physical processor tapes. -/
  input : P.ContainsInput mem
  /-- Ordinary scalar frame supplying the broadcast dimensions. -/
  frame : PacketFrame L f A rp.entry.length w (readings pub) (readings mem)
  /-- Extension fields decoded from the reader's actual reference packet. -/
  extension : ∀ i : Fin 81, mem ((pub 0).val+31+i.val) = rp.extension i
  /-- The common exterior header copied word by word. -/
  header : FlatAt mem f.dst bits

/-- The ordinary boot and broadcast-copy postcondition supplies exactly these inputs. -/
theorem ProfileOperands.from_boot {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L} {f A rp pub bits bank mem}
    (h : BootHeaderState (w := w) (d := d) P f A rp pub bits bank mem) : ProfileOperands P f A rp pub bits mem :=
  ⟨h.input,h.frame,h.extension,h.header⟩

/-- A physical interval is disjoint from the two writable pin banks. The live-copy bank
needs only the number of genuine pin positions, even if a literal has unused positions. -/
def PinClear (L : Pins.Layout) (start count : ℕ) : Prop :=
  (start+count ≤ L.ibase ∨ L.ibase+L.count ≤ start) ∧
    (start+count ≤ L.hbase ∨ L.hbase+L.width ≤ start)

private theorem PinClear.read {w : ℕ} {L : Pins.Layout} {start count : ℕ} (clear : PinClear L start count)
    (guess : ℕ → Bool) (m : Memory w) (i : ℕ) (hi : i < count) :
    Pins.preparedMemory L guess m L.count (start+i) = m (start+i) := by
  apply Pins.preparedMemory_other
  · intro x hx; obtain ⟨ha,_⟩ := clear; omega
  · intro x _ active; have hwidth := active.2; obtain ⟨_,hb⟩ := clear; omega

/-- Every possible true pin assignment produces the same profile, advice and geometry
operands on the real post-preparation memory. -/
theorem ProfileOperands.prepared {w d : ℕ} {L : Pins.Layout} {P : Pins.ProcessorFields L}
    {f A} {rp : ReferencePacket w d} {pub bits mem} (h : ProfileOperands P f A rp pub bits mem)
    (guess : ℕ → Bool) (input : PinClear L 0 P.header.length) (frame : PinClear L (pub 0).val 112)
    (header : PinClear L f.dst bits.length) : ProfileOperands P f A rp pub bits (Pins.preparedMemory L guess mem L.count) := by
  refine ⟨fun a ha => ?_,h.frame.congr (fun i hi => ?_),fun i => ?_,fun i => ?_⟩
  · have eq := input.read guess mem a ha
    rw [Nat.zero_add] at eq
    exact eq.trans (h.input a ha)
  · exact congrArg Fin.val (frame.read guess mem i (by omega))
  · simpa only [Nat.add_assoc] using (frame.read guess mem (31+i.val) (by have := i.isLt; omega)).trans
      (by simpa only [Nat.add_assoc] using h.extension i)
  · exact (header.read guess mem i i.isLt).trans (h.header i)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalBatchTyped

/-! # Reading each patched typed initializer from the completed supplemental batch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM

/-- A physical chunk stays readable when every address in its source interval is preserved. -/
theorem Chunk.Stored.congr {c : Chunk} {old new : ℕ → ℕ} (src : c.Stored old)
    (keep : ∀ a, c.base ≤ a → a < c.endSource → new a = old a) : c.Stored new := by
  cases c with
  | words a xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    intro j
    rw [keep _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt a)]
    exact src j
  | box a H xs =>
    dsimp only [Chunk.base,Chunk.endSource] at keep
    refine ⟨src.1,fun j => ?_,fun j => ?_⟩
    · rw [keep _ (Nat.le_add_right ..) (by have := j.isLt; omega)]
      exact src.2.1 j
    · rw [keep _ (by omega) (Nat.add_lt_add_left j.isLt _)]
      exact src.2.2 j

/-- Transfer a typed initializer through a physical memory update preserving the
same source addresses used by the genuine seven-word task scanner. -/
theorem Task.Stored.congr_sources {w table i : ℕ} {t : TypedBatch.Task} {m mt : Memory w}
    (src : t.cell.Stored m) (keep : ∀ a, t.SourceAt table i a → mt a = m a) : t.cell.Stored mt := by
  have value (a : ℕ) (h : t.SourceAt table i a) : readings mt a = readings m a := congrArg Fin.val (keep a h)
  constructor
  · intro j
    have len := j.isLt.trans_eq (descriptors_length t.cell.chunks)
    rw [value _ (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left len _⟩))]
    exact src.descriptors j
  · intro c hc
    exact (src.chunks c hc).congr (fun a lo hi => value a (.inr (.inr (.inr ⟨c,hc,lo,hi⟩))))
  · intro j hj
    rw [keep _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))]
    exact src.external j hj

namespace Supplement.Batch

open CellSparse CellSparse.Packet

variable {w i count tasks controls : ℕ} {Site : Type}

/-- The five original arrays consumed by the one-cell proof, before any supplemental
writes. Prefix chunks include actual length-delimited private boxes. -/
structure Original (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (m : Memory w) : Prop where
  prefixRows : WordsAt (readings m) p.descriptorBase (CellPacket.descriptors (prefixChunks p))
  boxes : ∀ c ∈ prefixChunks p, c.Stored (readings m)
  geom : WordsAt (readings m) base (fieldList record p.rows++fieldList vector p.reports)
  supp : WordsAt (readings m) l.supplement (extra.flatMap record)
  ext : CompactWrite.Source m p.externalBase p.external

/-- The true prepass needs these original typed source intervals only up to and
including this row's own descriptor patch. -/
def originalSource (p : Placed Site) (l : Layout) (base : ℕ) (extra : List Record) (a : ℕ) : Prop :=
  (p.descriptorBase ≤ a ∧ a < p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length) ∨
  (∃ c ∈ prefixChunks p, c.base ≤ a ∧ a < c.endSource) ∨
  (base ≤ a ∧ a < base+(fieldList record p.rows++fieldList vector p.reports).length) ∨
  (l.supplement ≤ a ∧ a < l.supplement+(extra.flatMap record).length) ∨
  (p.externalBase ≤ a ∧ a < p.externalBase+p.external.length)

private theorem Stored.desc_fit {c : Cell} {m : Memory w} (row : Stored c tasks controls i m) (room : Room c w) :
    ∀ x ∈ Supplement.descriptors c.layout c.data, x < 2^w := by
  have merged := row.merged.symm.trans_lt (m (controls+4*i+2)).isLt
  have source := row.source.symm.trans_lt (m (controls+4*i)).isLt
  have words := row.suppWords.symm.trans_lt (m (c.layout.counters+1)).isLt
  have reports := row.report.symm.trans_lt (m (controls+4*i+3)).isLt
  have tail := room.tail
  have base := room.base
  intro x hx
  simp only [Supplement.descriptors,List.mem_cons,List.not_mem_nil,or_false] at hx
  omega

/-- The task-table endpoint used by the actual batch loader is exactly twelve words
past the first tail descriptor, as there are four consecutive three-word chunks. -/
theorem tailEnd_of_taskRow (m : Memory w) (p : Placed Site) (l : Layout) (base callRow : ℕ) (extra : List Record)
    (prefixEnd : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = l.tail)
    (row : (⟨Supplement.task l p base extra,callRow⟩ : TypedBatch.Task).Stored m tasks i) :
    readings m (tasks+7*i+1) = l.tail+12 := by
  have value := row.2.1
  change readings m (tasks+7*i+1) = p.descriptorBase+3*(prefixChunks p++tailChunks l p base extra).length at value
  rw [CellPacket.descriptors_length] at prefixEnd
  rw [List.length_append,show (tailChunks l p base extra).length = 4 from rfl] at value
  omega

/-- All seven scalar fields of a typed task are still present after the supplemental
prepass, even though the descriptors to which they point have been rewritten. -/
theorem task_row (m : Memory w) (cells : ℕ → Cell) (t : TypedBatch.Task)
    (row : t.Stored m tasks i) (apart : ∀ k < count, ∀ j < 7, (cells k).Outside (tasks+7*i+j)) :
    t.Stored (written m cells count) tasks i := by
  have keep (j : ℕ) (hj : j < 7) : written m cells count (tasks+7*i+j) = m (tasks+7*i+j) :=
    preserve m cells (i := 0) (Nat.zero_le _) _ fun k _ hk => apart k hk j hj
  unfold TypedBatch.Task.Stored
  simp only [show written m cells count (tasks+7*i) = m (tasks+7*i) from keep 0 (by decide),
    keep 1 (by decide),keep 2 (by decide),keep 3 (by decide),keep 4 (by decide),keep 5 (by decide),keep 6 (by decide)]
  exact row

set_option maxRecDepth 2000 in
/-- The actual typed initializer for an owned cell can read its merged argument in the
completed batch. Before its patch all original inputs are protected. Afterward the
seven-word task's reads, including the new merged count and descriptors, are protected. -/
theorem typed_stored (m : Memory w) (cells : ℕ → Cell) (hi : i < count) (p : Placed Site)
    (base callRow : ℕ) (extra : List Record) (measures : (cells i).data = measured base p.rows extra)
    (report : (cells i).layout.reportWords = (fieldList vector p.reports).length)
    (endPrefix : p.descriptorBase+(CellPacket.descriptors (prefixChunks p)).length = (cells i).layout.tail)
    (row : Stored (cells i) tasks controls i m) (room : Room (cells i) w)
    (original : Original p (cells i).layout base extra m)
    (self : (cells i).layout.merged < (cells i).layout.tail ∨ (cells i).layout.tail+12 ≤ (cells i).layout.merged)
    (early : ∀ k ≤ i, ∀ a, originalSource p (cells i).layout base extra a → (cells k).Outside a)
    (later : ∀ k, i < k → k < count → ∀ a,
      (⟨Supplement.task (cells i).layout p base extra,callRow⟩ : TypedBatch.Task).SourceAt tasks i a →
        (cells k).Outside a) :
    (Supplement.task (cells i).layout p base extra).Stored (written m cells count) := by
  let l := (cells i).layout
  let t : TypedBatch.Task := ⟨Supplement.task l p base extra,callRow⟩
  have keep (a : ℕ) (h : originalSource p l base extra a) : written m cells i a = m a :=
    preserve m cells (i := 0) (Nat.zero_le _) a fun k _ hk => early k hk.le a h
  have take (a : ℕ) (xs : List ℕ) (before : WordsAt (readings m) a xs)
      (included : ∀ b, a ≤ b → b < a+xs.length → originalSource p l base extra b) :
      WordsAt (readings (written m cells i)) a xs := by
    intro j
    change (written m cells i (a+j.val)).val = _
    rw [keep _ (included _ (Nat.le_add_right ..) (Nat.add_lt_add_left j.isLt _))]
    exact before j
  have pref := take _ _ original.prefixRows fun _ lo up => Or.inl ⟨lo,up⟩
  have geo := take _ _ original.geom fun _ lo up => Or.inr (.inr (.inl ⟨lo,up⟩))
  have supp := take _ _ original.supp fun _ lo up => Or.inr (.inr (.inr (.inl ⟨lo,up⟩)))
  have boxes (c : Chunk) (hc : c ∈ prefixChunks p) : c.Stored (readings (written m cells i)) :=
    Chunk.Stored.congr (original.boxes c hc) fun a lo up => congrArg Fin.val (keep a (.inr (.inl ⟨c,hc,lo,up⟩)))
  have ext : CompactWrite.Source (written m cells i) p.externalBase p.external := by
    intro j hj
    rw [keep _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))]
    exact original.ext j hj
  have countFit : p.rows.length+extra.length < 2^w := by
    have sumFit := room.count
    rw [measures] at sumFit
    exact sumFit
  have fits : ∀ x ∈ Supplement.descriptors l (measured base p.rows extra), x < 2^w := measures ▸ row.desc_fit room
  have now : t.cell.Stored (written m cells (i+1)) := by
    rw [written,measures]
    exact Supplement.stored p l base extra _ report endPrefix pref boxes geo supp ext
      (fun j hj => early i le_rfl _ (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))
      (fun c hc a lo up => early i le_rfl a (.inr (.inl ⟨c,hc,lo,up⟩)))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      (fun j hj => early i le_rfl _ (.inr (.inr (.inr (.inr ⟨Nat.le_add_right ..,Nat.add_lt_add_left hj _⟩)))))
      self countFit fits
  exact now.congr_sources (t := t) fun a ha => preserve m cells (i := i+1) hi a (fun k hk hc => later k hk hc a ha)

end Supplement.Batch
end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeModes

/-! # Agreement of the physical branch tag in the global signed contraction -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator ProcessorSlots
open scoped BigOperators Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (args : Fin (R+1) → UnitAddresses) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool)

/-- Original input image at the team, before the common prefix is copied. -/
noncomputable abbrev modeMemory (u : Fin (R+1)) : Memory w :=
  processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w

/-- Tag read from the team's designated reference partner. -/
noncomputable def modeTag (u : Fin (R+1)) : ℕ :=
  let f := G.transferFrame u (args u).header (args u).dst
  readings (modeMemory (w := w) G args pin ext u) (f.addr f.partner 0)

/-- If two teams have both accepted the common-prefix guard, their native
branch instructions necessarily read the same tag on the shared link. -/
theorem modeTag_eq {u v : Fin (R+1)} {bu bv : ℕ}
    (fu : (G.transferFrame u (args u).header (args u).dst).Fits w bu)
    (fv : (G.transferFrame v (args v).header (args v).dst).Fits w bv)
    (hu : (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)))
    (hv : (G.transferFrame v (args v).header (args v).dst).Agrees (readings (modeMemory (w := w) G args pin ext v))) :
    modeTag (w := w) G args pin ext u = modeTag (w := w) G args pin ext v := by
  by_cases same : u = v
  · exact congrArg (modeTag (w := w) G args pin ext) same
  let zero : Fin (r*link) := ⟨0,Nat.mul_pos fu.procs fu.width⟩
  let A := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let B := G.processorFields v pin ext (args v).ibase (args v).hbase (args v).starbase
  have cross := G.read_exterior_swap u v same pin ext _ _ _ _ _ _
    (processorMemory A w) (processorMemory B w) (A.containsInput_initial w) (B.containsInput_initial w) zero
  exact (hu v v.isLt (fun eq => same (Fin.ext eq.symm)) 0 fu.branch).symm.trans
    ((congrArg Fin.val cross).trans (hv u u.isLt (fun eq => same (Fin.ext eq)) 0 fv.branch))

/-- Every incident block checked by a successful unit computation is zero
at every prefix position, so the broadcast guard has accepted. -/
theorem mode_agrees_of_unit {u : Fin (R+1)} {base : ℕ} (advised : Fin d → Bool)
    (fit : (G.transferFrame u (args u).header (args u).dst).Fits w base)
    (unit : LocalUnit u pin advised ext) :
    (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u)) := by
  let f := G.transferFrame u (args u).header (args u).dst
  let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  have hw : 0 < w := by
    by_contra! hz
    obtain rfl := Nat.eq_zero_of_le_zero hz
    have := fit.frame
    have := fit.out
    simp at *; omega
  have zero (v j : ℕ) (hv : v < f.teams) (hne : v ≠ f.team) (hj : j < f.header) :
      readings (modeMemory (w := w) G args pin ext u) (f.addr v j) = 0 := by
    let v' : Fin (R+1) := ⟨v,hv⟩
    have ne : u ≠ v' := fun eq => hne (congrArg Fin.val eq.symm)
    let i : Fin (r*link) := ⟨j,by simpa only [BroadcastFrame.capacity,Wiring.transferFrame,Nat.mul_comm] using hj.trans_le fit.cap⟩
    have eq := G.read_exterior_val hw u v' ne pin ext _ _ _ (processorMemory F w) (F.containsInput_initial w) i
    exact eq.trans (by rw [unit.1 v' ne i.divNat i.modNat]; rfl)
  intro v hv ne j hj
  exact (zero v j hv ne hj).trans (zero f.partner j (f.partner_spec fit.three).2 (f.partner_spec fit.three).1 hj).symm

private theorem product_modes (tag : Fin (R+1) → ℕ) (v : Fin (R+1) → ℤ)
    (agree : ∀ i j, v i ≠ 0 → v j ≠ 0 → tag i = tag j) :
    (∏ i, v i) = (∏ i, if tag i = 0 then v i else 0) + (∏ i, if tag i = 0 then 0 else v i) := by
  by_cases zero : ∃ i, v i = 0
  · obtain ⟨i,hi⟩ := zero
    have a : (if tag i = 0 then v i else 0) = 0 := by simp [hi]
    have b : (if tag i = 0 then 0 else v i) = 0 := by simp [hi]
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hi,Finset.prod_eq_zero (Finset.mem_univ i) a,
      Finset.prod_eq_zero (Finset.mem_univ i) b,zero_add]
  · have live : ∀ i, v i ≠ 0 := not_exists.mp zero
    have same (i : Fin (R+1)) : tag i = tag 0 := agree i 0 (live i) (live 0)
    by_cases unit : tag 0 = 0
    · simp [same,unit]
    · simp [same,unit]

/-- Split the complete exterior contraction into its all-unit and all-evaluation
products. A mixed tuple has a zero team contribution by the actual link reads,
even when the proposed exterior assignment disagrees between different blocks. -/
theorem sum_mode_products (args : Fin (R+1) → UnitAddresses)
    (base : Fin (R+1) → ℕ) (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (value : (Exterior R r link → Bool) → Fin (R+1) → ℤ)
    (guarded : ∀ ext u, value ext u ≠ 0 →
      (G.transferFrame u (args u).header (args u).dst).Agrees (readings (modeMemory (w := w) G args pin ext u))) :
    (∑ ext, ∏ u, value ext u) =
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then value ext u else 0) +
      (∑ ext, ∏ u, if modeTag (w := w) G args pin ext u = 0 then 0 else value ext u) := by
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro ext _
  exact product_modes _ _ fun u v hu hv =>
    modeTag_eq G args pin ext (fit u) (fit v) (guarded ext u hu) (guarded ext v hv)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChosenStartup

/-! # The chosen finite-branch reader in the real signed site and its RAM startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins

/-- All local addresses of a chosen reader installation. The row and column addresses
are the actual substituted and live pin arrays; totals is the real summed exponent bank. -/
structure ReaderPlacement (w : ℕ) where
  /-- Beginning of the shared gate valuation bank. -/
  valuation : ℕ
  /-- Destination of the decoded entry program. -/
  entry : ℕ
  /-- Substituted row index. -/
  row : ℕ
  /-- Copy of the actual column index. -/
  column : ℕ
  /-- Summed exponent and multiplicity bank. -/
  totals : ℕ
  /-- Ordinary and extended scalar frame base. -/
  frame : ℕ
  /-- Contiguous residue-entry, extended-frame and H* bit packet. -/
  dense : ℕ
  /-- Destination of the common broadcast read from the actual exterior blocks. -/
  broadcast : ℕ
  /-- Exact 81 runtime extended-frame fields. -/
  extension : Fin 81 → Word w

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "indexWidth" => (pairedTableParameters (k+1) s + 2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (places : Fin (teams+1) → ReaderPlacement W)
variable (fit : Fits P lib r W a teams link n e)

/-- The native packet, with source addresses taken from this particular physical team's
three pin/subtotal arrays and its reference taken from the chosen reader on the curve. -/
noncomputable def ChosenReader.packetAt (loc : ReaderPlacement W) : ReferencePacket W indexWidth :=
  reader.nativePacket loc.valuation loc.entry loc.row loc.column loc.totals loc.extension

/-- Concrete ordinary operand bank which points to precisely the chosen reader's packet,
actual pin arrays and the real layout of its processor tapes. -/
noncomputable def ChosenReader.siteOperands (header : ℕ) (u : Fin (teams+1)) : PacketOperands :=
  let p := reader.packetAt (places u)
  let G := wiring P lib S indexWidth link n e fit
  let A : AdviceLayout := ⟨adviceOffset P lib r W n,p.bits.length,(places u).dense⟩
  operandsAtSite G u (places u).row (places u).column (A.dst+p.offset)
    (places u).frame header (places u).broadcast A p

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "packs" => fun v : Fin (teams+1) => reader.packetAt (places v)
local notation "operands" => reader.siteOperands P lib S places fit

/-- Install all ordinary operands, the chosen reader packet, the two wider advice stripes
and the actual original private descriptions in a single signed wiring. -/
noncomputable def ChosenReader.startupSites (header : ℕ) : SiteData teams r reg 32 W a :=
  (S.withOperands (operands header)).joint D start packs boot geom bootBits geomBits strings

local notation "sites" => reader.startupSites P lib S places fit D boot geom bootBits geomBits strings
local notation "distinguished" =>
  PinCodec.encode (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits) reader.star

set_option maxRecDepth 3500 in
/-- Every real processor decodes the chosen team-specific bank from its actual signed
input word. The finite scalar bank discharges the public-frame premise at the same time. -/
theorem ChosenReader.site_operand_run (header : ℕ) (u : Fin (teams+1)) (j : Fin r)
    (pin : Fin indexWidth → Bool) (ext : Exterior teams r link → Bool)
    (int : Wires.Edge r reg W e (W+1) → Bool) (hw : 0 < W) (hH : 2^e ≤ n) :
    let B := operands header
    let G := wiring P lib (sites header) indexWidth link n e fit
    let F := G.processorFields u pin ext (B u).layout.ibase (B u).layout.hbase (B u).layout.starbase
    let stride := entryStride (TeamSite.Processor.machine P lib) (W+1) n (prefixCapacity r 32 reg W n+1+a) teams link
    (B u).Fits W → 2*(j.val*stride+(F.row j).length) ≤ 2^(W+1) → 2*(F.row j).length ≤ 4*(2^e) →
      ∃ ticks bank, ticks ≤ TeamSite.Processor.preludeTime (entryBudget W n e (F.row j).length)
          reg 32 W (last j) ∧
        StackRuns (TeamSite.Processor.code P lib) ticks TeamSite.Processor.start
          (StackCompiler.labeledInput TeamSite.Layout.input (List.ofFn (G.word pin ext int u j)))
          (TeamSite.Processor.beginBlock (last j)) bank ∧
        (∀ i : Arg, bank (TeamSite.Layout.site (.clock (.isa (.pub i)))) = wordBits ((B u).bank (S.publicWords u) i)) ∧
        PacketFrame (B u).layout (B u).broadcast (B u).advice (B u).entryWords W
          (fun _ => 0) (operand ((sites header).publicWords u)) := by
  intro B G F stride room address count
  let T := S.joint D start packs boot geom bootBits geomBits strings
  exact site_operands_loaded P lib T B packs link n e fit hw hH u j pin ext int
    (B u).layout.ibase (B u).layout.hbase (B u).layout.starbase room address count

set_option maxRecDepth 3500 in
/-- From the literal-initialized RAM on *every* team and every exterior assignment,
the native startup installs the chosen board's entry program, curve reference and extended
frame. The two jointly pinned stripes and original private input slots are still present. -/
theorem ChosenReader.joint_startup (header : ℕ) (u : Fin (teams+1)) (pin : Fin indexWidth → Bool)
    (ext : Exterior teams r link → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) :
    let T := sites header
    let B := operands header u
    let p := reader.packetAt (places u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let L := B.layout
    let F := G.processorFields u pin ext L.ibase L.hbase L.starbase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    B.Fits W → B.broadcast.Fits W B.frameBase → B.advice.Fits B.broadcast W B.frameBase →
    ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length →
    ∃ es z mz, Runs pub mac Evaluator.unitStartup bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W ∧ (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      F.ContainsInput mz ∧ PacketFrame L B.broadcast B.advice p.entry.length W (readings pub) (readings mz) ∧
      (∀ i : Fin 81, mz (B.frameBase+31+i.val) = (places u).extension i) ∧
      DiagonalTallyBits.WordsAt mz B.advice.dst (p.entry.map wordBits) ∧
      (∀ i : Fin indexWidth, mz (L.starbase+i.val) = TeamTapeInputEmit.word W (distinguished i).toNat) ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T B p pub G L F initial bounds space adviceRoom frameRoom
  have scalar := B.packetFrame (S.publicWords u) bounds
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds
  obtain ⟨es,z,mz,run,cost,events,input,installed,extension,entry,ref⟩ :=
    jointPacket_run P lib T packs link n e fit u pin ext L.ibase L.hbase L.starbase pub mac bank B.broadcast B.advice
      scalar (base.symm ▸ space) (base.symm ▸ adviceRoom) (base.symm ▸ frameRoom) rfl le_rfl rfl
  exact ⟨es,z,mz,run,cost,events,input,installed,base ▸ extension,entry,ref,
    signed_joint_image P lib (S.withOperands (operands header)) D packs boot geom bootBits geomBits strings fit
      u pin ext L.ibase L.hbase L.starbase regions⟩

set_option maxRecDepth 3500 in
/-- On the canonical exterior assignment the same jointly wired chosen-reader site also
executes the full native broadcast. Its copied header, original private strings, H* and
entry data all inhabit one final physical memory. -/
theorem ChosenReader.joint_header_startup (L : Routing.WireLayout (teams+1) r link) (bits : List Bool)
    (length : bits.length = L.header) (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool)
    (u : Fin (teams+1)) (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) :
    let T := sites L.header
    let B := operands L.header u
    let p := reader.packetAt (places u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    B.Fits W → f.Fits W B.frameBase → B.advice.Fits f W B.frameBase →
    ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length →
    B.frameBase+112 ≤ B.broadcastBase →
    (B.advice.dst+p.bits.length ≤ B.broadcastBase ∨ B.broadcastBase+L.header ≤ B.advice.dst) →
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T B p pub G ext F f initial bounds space adviceRoom frameRoom above apart
  have scalar := B.packetFrame (S.publicWords u) bounds
  have base : (pub 0).val = B.frameBase := B.frameBase_word (S.publicWords u) bounds
  obtain ⟨es,z,mz,run,cost,events,post⟩ := JointHeader.packet_header_run P lib T packs link n e fit
    u pin L bits length payload B.layout.ibase B.layout.hbase B.layout.starbase B.broadcastBase
    pub mac bank B.advice scalar (base.symm ▸ space) (base.symm ▸ adviceRoom) (base.symm ▸ frameRoom)
    rfl le_rfl rfl (base.symm ▸ above) apart
  exact ⟨es,z,mz,run,cost,events,post,
    signed_joint_image P lib (S.withOperands (operands L.header)) D packs boot geom bootBits geomBits strings fit
      u pin ext B.layout.ibase B.layout.hbase B.layout.starbase regions⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionStartupRate

/-! # Word bounds for the physically allocated startup regions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.StartupArena

open Filter TeamScales

/-- At the manuscript widths the entire startup uses less than one processor-length
per processor and leaves another full such region below the word modulus. This estimate
is uniform even at the minimum logarithmic word width, with no restriction on the
number of processors. The second, wide boot copy may use one local block per processor. -/
theorem eventually_fits {ξ α : ℝ} (hx : 0 < ξ) (hxa : ξ ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (r teams header copied w : ℕ),
      0 < r → 2 < teams → header ≤ r*TeamScales.link ξ teams n → copied ≤ r*block ξ n →
      logWidth r n ≤ w →
      let arena : StartupArena := ⟨teams,r,TeamScales.literal α n,TeamScales.link ξ teams n,header,copied⟩
      arena.next < r*n ∧ arena.next+r*n < 2^w := by
  have large := eventually_rpow_gap (by linarith : 1-ξ/3 < 1) 20
  filter_upwards [large,eventually_ge_atTop 226] with n room hn
  intro r teams header copied w hr three hc cp wide arena
  have input := input_fields_le (by omega : 1 ≤ n) hx.le hxa teams
  let H := block ξ n
  have small : 20*H ≤ n := by
    have floor : (H : ℝ) ≤ (n : ℝ)^(1-ξ/3) := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
    rw [Real.rpow_one] at room
    exact_mod_cast (show 20*(H:ℝ) ≤ (n:ℝ) by linarith)
  have nativeInput : r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n) ≤ r*(3*H) := Nat.mul_le_mul_left _ input
  have pins : 2*(r*TeamScales.literal α n) ≤ r*(3*H) := by
    rw [←Nat.mul_left_comm]
    apply Nat.mul_le_mul_left
    omega
  have maxLink : TeamScales.link ξ teams n ≤ 3*H := (Nat.le_mul_of_pos_left _ (by omega : 0<teams-1)).trans (by omega)
  have hdr := hc.trans (Nat.mul_le_mul_left r maxLink)
  have blockRoom : 10*H+112 < n := by omega
  have per : r*(10*H+112) < r*n := Nat.mul_lt_mul_of_pos_left blockRoom hr
  have constant : 112 ≤ r*112 := Nat.le_mul_of_pos_left _ hr
  have start : arena.next < r*n := by
    rw [StartupArena.next_eq]
    change r*(2*TeamScales.literal α n+(teams-1)*TeamScales.link ξ teams n)+112+copied+header+2*(r*TeamScales.literal α n) < r*n
    change copied ≤ r*H at cp
    calc
      _ ≤ r*(3*H)+r*112+r*H+r*(3*H)+r*(3*H) := by omega
      _ = r*(10*H+112) := by ring
      _ < r*n := per
  have log : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  have fit : 2*n*r ≤ 2^w := (Nat.le_pow_clog (by decide) _).trans
    (Nat.pow_le_pow_right (by decide) (log ▸ wide))
  exact ⟨start, (Nat.add_lt_add_right start (r*n)).trans_le (by rw [show r*n+r*n = 2*n*r by ring]; exact fit)⟩

end TeamContraction.ProcessorSlots.StartupArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointCellProducts

/-! # Expansion of the actual per-team preparations and owned sparse cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator
open scoped BigOperators Classical

variable {teams w n : ℕ} {gen : Fragment IO}
    {Prefix : Fin teams → Type} [∀ u, Fintype (Prefix u)]
    (pub : Fin teams → Arg → Word w) (mem : ∀ u, Prefix u → Memory w)
    (rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a))

/-- Physical cell IDs for one tuple of completed preparations. Each team
sees its actual directory and executes exactly the rows of its own group. -/
structure JoinedCells (a : ∀ u, Prefix u) where
  /-- The cell names of this profile's attained network. -/
  Cell : Type
  [finite : Fintype Cell]
  /-- Native row enumeration at each team. -/
  order : ∀ u, Fin (Frame.ofMemory (pub u) (mem u (a u))).count ≃ Cell
  /-- Chosen owner of each cell, after the true selector-length declaration. -/
  owner : Cell → Fin teams
  /-- Exact sparse private cell input at its owning team. -/
  cells : Cell → CellInput
  /-- The stored team number equals the running team. -/
  teamAt : ∀ u, (Frame.ofMemory (pub u) (mem u (a u))).team = u.val
  /-- The native ownership test sees the actual group owner's number. -/
  ownerAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    (mem u (a u) ((Frame.ofMemory (pub u) (mem u (a u))).address i.val)).val = (owner (order u i)).val
  /-- The physically supplied generated input on each owned row is this cell's input. -/
  cellAt : ∀ u (i : Fin (Frame.ofMemory (pub u) (mem u (a u))).count),
    owner (order u i) = u → (rows u (a u)).cell i.val = cells (order u i)

attribute [instance] JoinedCells.finite

section

variable {pub mem rows}

/-- The actual guessed interior bit vectors in every cell of this prepared
profile, in the order consumed by its generated sparse statement. -/
abbrev JoinedCells.Private {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a) :=
  (c : J.Cell) → Fin (J.cells c).privateWires → Bool

/-- Signed output of the private cell programs on those precise guessed
bits followed by the true external argument wires. -/
noncomputable def JoinedCells.privateWeight {a : ∀ u, Prefix u} (J : JoinedCells pub mem rows a)
    (z : J.Private) : ℤ :=
  ∏ c, (J.cells c).directory.weight (CellSparse.lookup (List.ofFn (z c) ++ (J.cells c).external))

end

/-- All true preparation rows and their private cell inputs can be summed
globally before evaluating the tally continuation. Each cell contributes
once regardless of the number of teams and of its current public owner. -/
theorem joint_private_sum (state : ∀ u, Prefix u → ℤ) (reader : ∀ u, Prefix u → ℤ)
    (joint : ∀ a : ∀ u, Prefix u, JoinedCells pub mem rows a) :
    (∏ u : Fin teams, ∑ a : Prefix u, state u a * ((rows u a).product * reader u a)) =
    ∑ a : ∀ u, Prefix u, ∑ z : (joint a).Private,
      (∏ u, state u (a u)) * (joint a).privateWeight z * (∏ u, reader u (a u)) := by
  rw [Fintype.prod_sum]
  apply Finset.sum_congr (congrArg (@Fintype.elems _) (Subsingleton.elim _ _))
  intro a _
  rw [Finset.prod_mul_distrib,Finset.prod_mul_distrib]
  let J := joint a
  have cell := all_ownedRows_private_sum (fun u => Frame.ofMemory (pub u) (mem u (a u)))
    (fun u => mem u (a u)) J.order J.owner (fun u => (rows u (a u)).cell) J.cells J.teamAt J.ownerAt J.cellAt
  change _ * ((∏ u, (rows u (a u)).product) * _) = _
  change (∏ u, (rows u (a u)).product) = ∑ z : J.Private, J.privateWeight z at cell
  rw [cell,← mul_assoc,Finset.mul_sum,Finset.sum_mul]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridWitnessUse

/-! # Reading a named exponent bit at its actual prewired seed-grid cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.GridBoxes

open Crossing CellSparse Diagonal.CellEntries
open scoped Classical
variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}

/-- Read one named local wire or external lane from its actual site incidence. -/
def readLane (v : N.Site) (a : ∀ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // N.attach p = v}, Fin (bits p.val) → Bool) : CellBox.Lane N v → Bool
  | .inl ⟨e,k⟩ => a e k
  | .inr ⟨p,k⟩ => x p k

/-- The Boolean table tested by a sparse rule at each fine site. -/
def guard (rules : ∀ v, Rule N v) (use : Port → Bool) : N.Tables Bool :=
  fun v a x => (rules v).passes (readLane v a x) use

/-- Changing embedding dimension preserves every truth table and unary lane. -/
def Rule.inDimension (D' : ℕ) {v : N.Site} : Rule N v → Rule (N.inDimension D') v
  | .truth f => .truth f
  | .unary l p => .unary l p

/-- At the same physical assignment, the dimension change preserves successful checks. -/
theorem Rule.passes_inDimension (D' : ℕ) {v : N.Site} (r : Rule N v) (read use) :
    (r.inDimension D').passes read use = r.passes read use := by cases r <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Read an arbitrary fine table at its true owner, restricting the hidden and
public wires to those incident to that fine site. -/
noncomputable def ownerRead {A : Type*} (table : N.Tables A) (v : N.Site)
    (a : {q : Q // src q = cell v ∨ dst q = cell v} → Fin H → Bool)
    (x : ∀ p : {p : P // cell (N.attach p) = cell v}, Fin (bits p.val) → Bool) : A :=
  fineFactor cell table (cell v) (hidden _) ⟨v,rfl⟩
    (fun e i => a ⟨packing.channel e.val, e.property.imp
      ((packing.src_eq e.val).trans) ((packing.dst_eq e.val).trans)⟩ (packing.address ⟨e.val,i⟩).2) x

variable {b : ℕ} {Team Param Gadget : Type} [Fintype Team] [Fintype Param]
    {tags : N.Tables (Entry Param Gadget)} (words : PowerWords Team Param Gadget b N tags)

/-- A passing check on the restricted fine assignment identifies the reported
bit with the public table's selected bit at the corresponding cell. -/
theorem report_at_grid_owner (slot : PowerSlot Team Param b) (check : N.Tables Bool)
    (reported : Bool) (original : ∀ a x, check (words.site slot) a x = true →
      reported = words.selected (words.site slot) a x slot) (a x)
    (hp : conditionedGridTags cell position packing tags hidden (cell (words.site slot)) a x ≠ 0)
    (ok : ownerRead cell position hidden packing check (words.site slot) a x = true) :
    reported = (words.gridWords cell position hidden packing).selected (cell (words.site slot)) a x slot := by
  rw [PowerWords.grid_owner_selected words cell position hidden packing slot a x hp]
  exact original _ _ ok

end Packing.GridBoxes

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (report : WeightSites n g r d → Port)

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessUseDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- The sparse rule at an original site of the actual prewired witness. -/
noncomputable def originalRule (v : (wiredFine G d D W.trees).Site) : Rule (wiredFine G d D W.trees) v :=
  (verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report v).inDimension D

/-- Every actual prewired unary report whose fine-site check passes agrees with
the precise selected bit of the chosen private seed term, for both Boolean values. -/
theorem seed_report (z : W.Hidden position) (j : WeightSites n g r d) (use : Port → Bool) (a x)
    (hp : W.seedTags (Gadget := Gadget) position z ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ≠ 0)
    (ok : ownerRead (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
      (guard (routedRule (wiredFine G d D W.trees) (wireRoutes position W.route) (W.originalRule report)) use)
      (.inl ((W.finePowerSites (Gadget := Gadget)).site ((),j))) a x = true) :
    use (report j) = (W.seedWords (Gadget := Gadget) position z).selected ((W.seedWords (Gadget := Gadget) position z).site ((),j)) a x ((),j) := by
  let M := wiredFine G d D W.trees
  let paths := wireRoutes position W.route
  let sites := W.finePowerSites (Gadget := Gadget)
  apply report_at_grid_owner (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (sites.subdivision paths).toWords ((),j) _ (use (report j)) _ a x hp ok
  intro wire port passing
  let read : CellBox.Lane (M.subdivide paths) (.inl (sites.site ((),j))) → Bool :=
    readLane _ wire port
  apply report_at_routed_source M paths sites (W.originalRule report) ((),j) (report j) use _ read passing
  intro old good
  let vr := verifierRule (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) BooleanLayout.powerWeight report
    (BooleanLayout.weightSite (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) j)
  have good' : vr.passes old use = true := (Rule.passes_inDimension D vr old use).symm.trans good
  have hn := reported_selected (Gadget := Gadget) (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d) report j
    (fun e k => old (.inl ⟨e,k⟩)) (fun p k => old (.inr ⟨p,k⟩)) use
  apply hn
  change vr.passes _ use = true
  convert! good' using 1
  apply congrArg (fun read => vr.passes read use)
  funext l
  rcases l with ⟨e,k⟩ | ⟨p,k⟩ <;> rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
