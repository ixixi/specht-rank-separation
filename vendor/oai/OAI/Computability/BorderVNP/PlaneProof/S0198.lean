module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0173
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0011
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.QuantumFactoring.BitStackAdder
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.QuantumFactoring.BitStackListFlatten
public import OAI.Computability.QuantumFactoring.BitStackListLength
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.QuantumFactoring.BitStackListOps

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalNative

/-! # Inserting records whose count is decoded from the private site sidecars -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

/-- Public pointers for the post-sidecar cell prepass. The original geometry tail
and two sidecar-produced counters are fetched from team RAM. -/
structure Layout where
  /-- First of the four reserved tail descriptors. -/
  tail : ℕ
  /-- First natural word of the sidecar-derived supplemental record stream. -/
  supplement : ℕ
  /-- Consecutive record-count and word-count cells written by the sidecar reader. -/
  counters : ℕ
  /-- Scratch cell containing the merged public and private row count. -/
  merged : ℕ
  /-- Number of words of the public report section, including its count. -/
  reportWords : ℕ

/-- Concrete runtime record and word counts. These are measurements of stored
arrays, rather than public advice about the original site tables. -/
structure Data where
  /-- Geometry address of the count before its row and report arrays. -/
  geomBase : ℕ
  /-- Number of public geometry records. -/
  geomCount : ℕ
  /-- Public record words following the count, excluding report words. -/
  geomWords : ℕ
  /-- Actual private supplemental record count. -/
  suppCount : ℕ
  /-- Actual private supplemental natural word count. -/
  suppWords : ℕ

/-- The prepass reads six concrete scalar words in the two producer arrays. -/
structure Input (l : Layout) (d : Data) {w : ℕ} (s : Bank w) (m : Memory w) : Prop where
  tail : readings s 2 = l.tail
  source : readings s 3 = l.supplement
  counters : readings s 4 = l.counters
  merged : readings s 5 = l.merged
  report : readings s 6 = l.reportWords
  base : readings m (l.tail+1) = d.geomBase
  tailLen : readings m (l.tail+2) = 1+d.geomWords+l.reportWords
  geomCount : readings m d.geomBase = d.geomCount
  suppCount : readings m l.counters = d.suppCount
  suppWords : readings m (l.counters+1) = d.suppWords

/-- Four actual natural-word source triples replacing the reserved static tail. -/
def descriptors (l : Layout) (d : Data) : List ℕ :=
  [0,l.merged,1,0,d.geomBase+1,d.geomWords,0,l.supplement,d.suppWords,
    0,d.geomBase+1+d.geomWords,l.reportWords]

/-- Compute the row-count sum, the start of the public reports and both stream
lengths. All sidecar-dependent words come from the physical counter bank. -/
def prepare : Code := .block [.constant 0 0,.constant 1 1,
  .binary .add 7 2 1,.load 8 7,.binary .add 7 7 1,.load 9 7,
  .load 10 8,.load 11 4,.binary .add 7 4 1,.load 12 7,
  .binary .add 13 10 11,.binary .add 14 8 1,.binary .sub 15 9 1,
  .binary .sub 15 15 6,.binary .add 16 14 15,.store 5 13,.copy 20 2]

/-- Register sequence for the four triples written by the fixed descriptor emitter. -/
def fields : List Reg := [0,5,1,0,14,15,0,3,12,0,16,6]

/-- Fixed public machine instructions for changing the record count and the
four source intervals. No public instruction varies with the private site data. -/
def code : Code := .seq prepare (pushWords fields)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Actual memory effect of the record-count prepass. -/
def image (l : Layout) (d : Data) (m : Memory w) : Memory w :=
  putWords (Function.update m l.merged (word w (d.geomCount+d.suppCount))) l.tail
    ((descriptors l d).map (word w))

set_option maxRecDepth 3000 in
/-- Execute the native count merge and four descriptor writes. It reads only the
two counters and the existing geometry-tail header, so its cost is constant even
when the supplemental stream contains many sparse records. -/
theorem run (l : Layout) (d : Data) (s : Bank w) (m : Memory w) (input : Input l d s m)
    (tailFit : l.tail+12 < 2^w) (counterFit : l.counters+1 < 2^w)
    (baseFit : d.geomBase+1+d.geomWords < 2^w) (countFit : d.geomCount+d.suppCount < 2^w) :
    BoundedRun pub mac code s m 42 (fun z => z.mem = readings (image l d m)) := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at tailFit
  have oneFit : 1 < 2^w := by omega
  have one : (Fin.ofNat (2^w) 1).val = 1 := Nat.mod_eq_of_lt oneFit
  have safe : prepare.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [prepare,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOpFits,addressOp,NatState.ofWords,input.tail,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount]
    omega
  obtain ⟨es,t,mt,first,cost,he⟩ := prepare.runFixed pub mac s m safe
  have reg := congrArg NatState.reg he
  have memory := congrArg NatState.mem he
  have computed (j : Reg) := congrFun reg j
  have cur : readings t 20 = l.tail := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,input.tail] using computed 20
  have unit : readings t 1 = 1 := by
    simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,one] using computed 1
  have vs : fields.map (readings t) = descriptors l d := by
    have equal := congrArg (fun f => fields.map f) reg
    simpa (config := {decide := true}) [fields,descriptors,prepare,Code.block,Code.fixedEval,Code.evalNat,
      NatState.ofWords,addressOp,one,input.tail,input.source,input.merged,input.counters,input.report,
      input.base,input.tailLen,input.geomCount,input.suppCount,input.suppWords,Nat.add_assoc,Nat.add_comm 1] using equal
  have exactMem : mt = Function.update m l.merged (word w (d.geomCount+d.suppCount)) := by
    funext j
    have atJ := congrFun memory j
    apply Fin.ext
    by_cases eq : j=l.merged
    · subst j
      rw [Function.update_self,word_val _ _ countFit]
      change readings mt l.merged = _
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        addressOp,one,input.tail,input.merged,input.counters,input.base,input.geomCount,input.suppCount] using atJ
    · rw [Function.update_of_ne eq]
      change readings mt j = readings m j
      simpa (config := {decide := true}) [prepare,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
        input.merged,Function.update_of_ne eq] using atJ
  have physical : fields.map t = (descriptors l d).map (word w) := by
    rw [←vs,List.map_map]
    exact List.map_congr_left fun i _ => Fin.ext (Nat.mod_eq_of_lt (t i).isLt).symm
  obtain ⟨fs,write,budget⟩ := pushWords_runs pub mac fields t mt l.tail
    (Fin.ext (cur.trans (word_val _ _ (by omega)).symm)) (Fin.ext (unit.trans one.symm))
    (by simpa [fields] using tailFit) (by decide)
  refine ⟨_,_,_,first.seq write,?_,?_⟩
  · rw [show traceCost (es++fs) = traceCost es + traceCost fs from VPVNP.RAMBuckets.cost_append ..,budget]
    have steps : prepare.slots = 17 := by decide
    rw [steps] at cost
    change traceCost es+(2*12+1) ≤ 42
    omega
  · change readings (putWords mt l.tail (fields.map t)) = readings (image l d m)
    rw [physical,exactMem]; rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSourceSize

/-! # Word, bit and instruction budgets for a mixed public and private packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket

/-- Each scheduled part emits one chunk descriptor, regardless of its source length. -/
theorem chunks_length {Site : Type} (slot : Site → ℕ) (H : ℕ) (fs : Site → List Factor)
    (parts : List (Part Site)) (base : ℕ) :
    (chunks slot H fs base parts).length = parts.length := by
  induction parts generalizing base with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [chunks, ih]

/-- Public words are charged at their physical width. Every private body is charged
once to the width of the padded site description. -/
theorem chunks_bits_length_le {Site : Type} {w : ℕ} (m : Memory w) (slot : Site → ℕ)
    (H description : ℕ) (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description)
    (pub : WordsAt (readings m) base (parts.flatMap Part.publicBuffer)) :
    ((chunks slot H fs base parts).flatMap Chunk.bits).length ≤
      (2*w+2)*(parts.flatMap Part.publicBuffer).length + description*(privateKeys parts).length := by
  induction parts generalizing base with
  | nil => simp [chunks, privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      change WordsAt (readings m) base (xs ++ ps.flatMap Part.publicBuffer) at pub
      have bounded (x : ℕ) (hx : x ∈ xs) : x < 2^w := by
        obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem hx
        have h := pub.left ⟨i,hi⟩
        exact h.symm.trans_lt (m (base+i)).isLt
      have head := CellPacketEncode.packet_length_le xs bounded
      have tail := ih _ pub.right
      change (CellPacketEncode.packet xs ++
        (chunks slot H fs (base+xs.length) ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(xs ++ ps.flatMap Part.publicBuffer).length + description*(privateKeys ps).length
      rw [List.length_append,List.length_append,Nat.mul_add,Nat.add_assoc]
      exact Nat.add_le_add (by simpa only [Nat.mul_comm] using head) tail
    | original j =>
      have tail := ih base pub
      change (boxBody (fs j) ++ (chunks slot H fs base ps).flatMap Chunk.bits).length ≤
        (2*w+2)*(ps.flatMap Part.publicBuffer).length + description*((privateKeys ps).length+1)
      rw [List.length_append,Nat.mul_add,Nat.mul_one]
      have head := room j
      omega

/-- Total reader work from the public word mass, the number of chunks and the
number of separately delivered private descriptions. -/
theorem chunks_work_total_le {Site : Type} (slot : Site → ℕ) (H description w : ℕ)
    (fs : Site → List Factor) (parts : List (Part Site)) (base : ℕ)
    (room : ∀ j, H + (boxBody (fs j)).length ≤ description) :
    ((chunks slot H fs base parts).map (Chunk.work w)).sum ≤
      60*((w+1)*((parts.flatMap Part.publicBuffer).length+parts.length) +
        (description+1)*(privateKeys parts).length) := by
  apply (chunks_work_le slot H description w fs parts base room).trans
  induction parts with
  | nil => simp [privateKeys]
  | cons p ps ih =>
    cases p with
    | publicWords xs =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.length_append,
        List.length_cons]
      change 60*(xs.length+1)*(w+1) + _ ≤
        60*((w+1)*(xs.length + (ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*(privateKeys ps).length)
      nlinarith only [ih]
    | original j =>
      simp only [List.map_cons,List.sum_cons,List.flatMap_cons,Part.publicBuffer,List.nil_append,
        List.length_cons]
      change 60*(description+1) + _ ≤
        60*((w+1)*((ps.flatMap Part.publicBuffer).length+(ps.length+1)) +
          (description+1)*((privateKeys ps).length+1))
      nlinarith only [ih,Nat.zero_le w]

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactBatchModel

/-! # Batch preparation of signed private cell arguments

Each five-word task descriptor names the live boundary inputs, the scratch region with its
private program suffix, and the output word interval. The fixed loop reads those fields,
materializes the boundary literal records, then packs the complete descriptor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactBatch

open VPVNP.BurstRAM Packing.Directory.ISA

/-- One cell's live external wires, serialized suffix, and placement addresses. -/
structure Task where
  /-- Address of the first live external wire. -/
  extBase : ℕ
  /-- Base of the one-bit-per-word temporary payload. -/
  scratch : ℕ
  /-- Address of the compact word burst. -/
  dest : ℕ
  /-- Boundary wire bits in their stack order. -/
  external : List Bool
  /-- The generator's previously placed serialized body. -/
  suffix : List Bool

/-- Complete compact-generator payload. -/
def Task.payload (t : Task) := CompactMachine.externalRecords t.external ++ t.suffix

/-- Result of the native boundary prefix stores. -/
def Task.seed {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords m t.scratch ((CompactMachine.externalRecords t.external).map (fun b => DiagonalResidueRAM.word w b.toNat))

/-- Result of the two actual consecutive output stages for this cell. -/
def Task.write {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  putWords (t.seed m) t.dest (CompactFrame.pack w t.payload)

/-- Physical memory after the prefix of the cell task table. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | i+1 => (tasks i).write (written original tasks i)

/-- Live public pointer and length fields of one fixed-format task. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (table i : ℕ) : Prop :=
  (m (table+5*i)).val = t.extBase ∧ (m (table+5*i+1)).val = t.external.length ∧
    (m (table+5*i+2)).val = t.scratch ∧ (m (table+5*i+3)).val = t.payload.length ∧
    (m (table+5*i+4)).val = t.dest

/-- Both the actual external bits and the serialized body suffix are present at row entry. -/
def Task.Input {w : ℕ} (t : Task) (m : Memory w) : Prop :=
  CompactWrite.Source m t.extBase t.external ∧
    CompactWrite.Source m (t.scratch + 12*t.external.length) t.suffix

/-- Numeric and separation bounds for the two single-cell native writers. -/
structure Task.Fits (t : Task) (w : ℕ) : Prop where
  /-- All external wire addresses fit. -/
  ext : t.extBase + t.external.length ≤ 2^w
  /-- The prefix writer's final address increment fits. -/
  prefixFit : t.scratch + 12*t.external.length < 2^w
  /-- The complete source payload fits in the address space. -/
  scratch : t.scratch + t.payload.length ≤ 2^w
  /-- The compact output words fit. -/
  dest : t.dest + (CompactFrame.pack w t.payload).length ≤ 2^w
  /-- Source wires survive all prefix writes. -/
  extSeparate : CompactWrite.Disjoint t.extBase t.external.length t.scratch (12*t.external.length)
  /-- The serializer's input survives its packed output stores. -/
  packSeparate : CompactWrite.Disjoint t.scratch t.payload.length t.dest (CompactFrame.pack w t.payload).length

/-- Initialize the scan cursor and the constant row stride. -/
def setup : Code := .block [.constant 39 1, .constant 34 0, .constant 35 5]

/-- Fetch the five words of the live task descriptor. -/
def fetch : Code := .block [.binary .mul 36 35 34, .binary .add 36 32 36, .load 3 36,
  .binary .add 36 36 39, .load 4 36, .binary .add 36 36 39, .load 5 36,
  .binary .add 36 36 39, .load 37 36, .binary .add 36 36 39, .load 38 36]

/-- After seed writes, prepare the source, full length and destination of the packer. -/
def move : Code := .block [.copy 3 5, .copy 4 37, .copy 5 38]

/-- One native row, from fetch to completed packed burst. -/
def body : Code := .block [fetch, ExternalSeed.writer, move, CompactWrite.writer, .binary .add 34 34 39]

/-- The fixed batch table, returning after the last descriptor. -/
def scan : Code := .seq setup (.whileLt 34 33 body)

/-- Per-row instruction allowance excluding its loop guard. -/
def Task.cost (t : Task) := fetch.slots + ExternalSeed.setup.slots +
  (ExternalSeed.step.slots+1)*t.external.length+2 + move.slots + CompactWrite.setup.slots +
  (CompactWrite.step.slots+1)*t.payload.length+2 + 1

/-- Width, table base, row count, cursor and stride maintained across the two writers. -/
def Ready {w : ℕ} (table count i : ℕ) (s : Bank w) : Prop :=
  (s 39).val = 1 ∧ (s 2).val = w ∧ (s 32).val = table ∧ (s 33).val = count ∧
  (s 34).val = i ∧ (s 35).val = 5

end RoutingISA.CompactBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAExternalSeedRead

/-! # Checked reverse-addressed boundary word reads -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ExternalSeed

open VPVNP.BurstRAM DiagonalResidueRAM Packing.Directory.ISA

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

/-- Caller registers preserved across the complete prefix preparation. -/
def Preserved (r : Reg) : Prop := (2 ≤ r.val ∧ r.val ≤ 5) ∨ 10 ≤ r.val

/-- Persistent frame, including the caller's saved store cursor and all untouched registers. -/
structure Frame (initial : Bank w) (src n : ℕ) (z : NatState) : Prop where
  /-- Zero word. -/
  zero : z.reg 0 = 0
  /-- Unit word. -/
  one : z.reg 1 = 1
  /-- Address-ordered external bank. -/
  source : z.reg 3 = src
  /-- Number of external bits. -/
  length : z.reg 4 = n
  /-- Saved caller store cursor. -/
  saved : z.reg 7 = (initial 20).val
  /-- Other stable registers retain their original values. -/
  keep : ∀ r, Preserved r → r ≠ 20 → z.reg r = (initial r).val

/-- These registers are untouched by the checked read. -/
private theorem Frame.transport {initial : Bank w} {src n : ℕ} {z y : NatState}
    (f : Frame initial src n z)
    (keep : ∀ r : Reg, r ≠ 6 → r ≠ 8 → r ≠ 9 → y.reg r = z.reg r) :
    Frame initial src n y := by
  constructor
  · exact (keep 0 (by decide) (by decide) (by decide)).trans f.zero
  · exact (keep 1 (by decide) (by decide) (by decide)).trans f.one
  · exact (keep 3 (by decide) (by decide) (by decide)).trans f.source
  · exact (keep 4 (by decide) (by decide) (by decide)).trans f.length
  · exact (keep 7 (by decide) (by decide) (by decide)).trans f.saved
  · intro r hr h20
    have diff (k : Reg) (hk : ¬ Preserved k) : r ≠ k := fun e => hk (e ▸ hr)
    exact (keep r (diff 6 (by unfold Preserved; decide)) (diff 8 (by unfold Preserved; decide))
      (diff 9 (by unfold Preserved; decide))).trans (f.keep r hr h20)

/-- Read one actual boundary bit, with the checked address and increment evaluated without wrap. -/
theorem read_run {initial s : Bank w} {m : Memory w} {src n i : ℕ} (b : Bool)
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) (value : (m (src+(n-i-1))).val = b.toNat) :
    ∃ es t, Runs pub macros read s m es t m ∧ traceCost es ≤ read.slots ∧
      Frame initial src n (.ofWords t m) ∧ (t 6).val = i+1 ∧ t 9 = word w b.toNat ∧ t 20 = s 20 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have hb : readings m (src+(n-i-1)) = b.toNat := value
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  let reg := Function.update (Function.update (Function.update (readings s) 8 (src+(n-i-1)))
    9 b.toNat) 6 (i+1)
  have eval : read.evalNat (readings pub) (readings m) (readings s) = reg := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      hz, ho, hs, hn, hi', hb, reg]
  have safe : read.safeReadOnly w (readings pub) (readings m) (readings s) := by
    cases b <;> simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', hb] <;> omega
  obtain ⟨es,t,r,ct,eq⟩ := read.runReadOnly pub macros m s safe
  rw [eval] at eq
  have atReg (j : Reg) : (t j).val = reg j := congrFun eq j
  have keep (j : Reg) (j6 : j ≠ 6) (j8 : j ≠ 8) (j9 : j ≠ 9) : (t j).val = (s j).val := by
    simpa [reg, Function.update_of_ne, j6, j8, j9, readings] using atReg j
  refine ⟨es,t,r,ct,h.transport keep,?_,?_,Fin.ext (keep 20 (by decide) (by decide) (by decide))⟩
  · simpa [reg] using atReg 6
  · apply Fin.ext
    rw [word_val _ _ (value ▸ (m (src+(n-i-1))).isLt)]
    simpa (config := {decide := true}) [reg] using atReg 9

/-- The rejecting guard is enforced by the real word machine: successful reads require
zero or one at the addressed source position. -/
theorem read_binary {initial s : Bank w} {m : Memory w} {src n i : ℕ}
    (h : Frame initial src n (.ofWords s m)) (hi : i < n) (index : (s 6).val = i)
    (room : src+n ≤ 2^w) {es t mt} (r : Runs pub macros read s m es t mt) :
    (m (src+(n-i-1))).val ≤ 1 := by
  have hz : readings s 0 = 0 := h.zero
  have ho : readings s 1 = 1 := h.one
  have hs : readings s 3 = src := h.source
  have hn : readings s 4 = n := h.length
  have hi' : readings s 6 = i := index
  have fit : n < 2^w := hn.symm.trans_lt (s 4).isLt
  by_contra! bad
  have bad' : 1 < readings m (src+(n-i-1)) := bad
  have h0 : readings m (src+(n-i-1)) ≠ 0 := by omega
  have h1 : readings m (src+(n-i-1)) ≠ 1 := by omega
  have safe : read.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
      Code.relaxReject, Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', h0, h1]
    omega
  have checked := r.checked (by decide) safe
  simp (config := {decide := true}) [read, requireEq, Code.block, Code.evalNat, addressOp,
    Code.safeReadOnly, addressOpFits, hz, ho, hs, hn, hi', show readings m (src+(n-i-1)) ≠ 0 by omega,
    show readings m (src+(n-i-1)) ≠ 1 by omega] at checked

end RoutingISA.ExternalSeed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileEmitAddress

/-! # Native descriptors for physical profile ports and scratch rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}

/-- Encode one port's affine address from the three supplied binary fields. -/
noncomputable def portAddr {p : α → Port} {i k : α → NatExpr}
    (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => (p x).expr (i x) (k x)) := by
  let z := ProfileData.portFields.comp hp
  let b := (Procedure.first ..).comp z
  let strides := (Procedure.second ..).comp z
  let c := (Procedure.first ..).comp strides
  let l := (Procedure.second ..).comp strides
  exact addAddr (addAddr (litAddr b) (mulAddr hi (litAddr c))) (mulAddr hk (litAddr l))

/-- Prefix the affine port address by the number of locally allocated private flags. -/
noncomputable def shiftedPortAddr {off : α → ℕ} {p : α → Port} {i k : α → NatExpr}
    (ho : Procedure ea Nat.bits off) (hp : Procedure ea Typed.port p) (hi : Address ea i) (hk : Address ea k) :
    Address ea (fun x => Profile.portExpr (off x) (p x) (i x) (k x)) :=
  addAddr (litAddr ho) (portAddr hp hi hk)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitStatement

/-! # Physically printing sparse statement constructors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open CellMacro.Generator (serialized wire exprBits)
open ExactQuantumFactoring.BitStackProgram
open RationalHitting.StackLanguage (codeWord)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {s t : α → Stmt}

/-- Emit a constant command or subprogram. -/
noncomputable def constStmt (ea : α → List Bool) (s : Stmt) : Statement ea (fun _ => s) :=
  constWord (serialized 8 s)

/-- Adjacent blocks are physically concatenated with no recursive sequence overhead. -/
noncomputable def seqStmt (p : Statement ea s) (q : Statement ea t) :
    Statement ea (fun x => .seq (s x) (t x)) :=
  (wordAppend p q).congrFun (fun x => by simp [serialized,wire,records_append])

/-- Emit a physical stack read with a computed sparse address. -/
noncomputable def readStmt (p : Address ea a) : Statement ea (fun x => .read (a x)) :=
  singleRecord (wordPrepend [false,false,true] (p 8))

/-- Emit the instruction that extracts one bit of a computed parameter. -/
noncomputable def bitStmt (p : Address ea a) (q : Address ea b) :
    Statement ea (fun x => .bit (a x) (b x)) :=
  singleRecord (wordPrepend [false,true] (wordAppend (framed (p 8)) (q 8)))

/-- Store a loop body once, with its dynamic iteration count in a separate binary field. -/
noncomputable def loopStmt (p : Address ea a) (q : Statement ea s) :
    Statement ea (fun x => .loop (a x) (s x)) :=
  singleRecord (wordPrepend [true,false] (wordAppend (framed (p 8)) q))

/-- Store both alternative sparse blocks and the native arithmetic equality test. -/
noncomputable def ifEqStmt (p : Address ea a) (q : Address ea b) (yes : Statement ea s)
    (no : Statement ea t) : Statement ea (fun x => .ifEq (a x) (b x) (s x) (t x)) :=
  let delta := addAddr (subAddr p q) (subAddr q p)
  singleRecord (wordPrepend [true,true] (wordAppend (framed (delta 8)) (wordAppend (framed yes) no)))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellProfileTermEmit

/-! # Uniform cell descriptor procedures for Boolean folds

The list count is supplied in unary. Each visit supplies its binary index and the
number of live temporary stack entries to the child emitter. The output is the
framed generator input, including the NAND and temporary-read fragments.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram CellMacro.Generator
open ExactQuantumFactoring.BitStackProgram.Procedure (boolCode)

variable {α : Type} {ea : α → List Bool} {n : α → ℕ} {t : α → ℕ → Term}

/-- Form the indexed child input together with its live temporary-stack depth. -/
noncomputable def foldInput (ea : α → List Bool) :
    Procedure (prodCode (prodCode ea Nat.bits) Nat.bits) (prodCode (prodCode ea Nat.bits) Nat.bits)
      (fun x => ((x.1.1,x.2),x.1.2+x.2)) := by
  let env := Procedure.first (prodCode ea Nat.bits) Nat.bits
  let i := Procedure.second (prodCode ea Nat.bits) Nat.bits
  let tmp := (Procedure.second ea Nat.bits).comp env
  exact (((Procedure.first ea Nat.bits).comp env).pair i).pair (Procedure.binaryAdd.comp (tmp.pair i))

/-- Emit the left operand and the command fragment that precedes the right operand. -/
noncomputable def foldBefore (disj : Bool)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Word (prodCode (prodCode ea Nat.bits) Nat.bits) (fun x =>
      serialized 8 ((t x.1.1 x.2).emit (x.1.2+x.2)) ++ TermFold.between 8 disj) :=
  wordAppend (ht.comp (foldInput ea)) (constWord (TermFold.between 8 disj))

/-- Count visits on the source input, dropping the temporary-stack depth. -/
noncomputable def foldVisits (hn : Procedure ea unaryCode n) :
    Procedure (prodCode ea Nat.bits) unaryCode (fun x => n x.1) :=
  hn.comp (Procedure.first ea Nat.bits)

/-- Emit the terminal bit at the center of the two passes. -/
noncomputable def foldMiddle {terminal : α → Bool} (hz : Procedure ea boolCode terminal) :
    Word (prodCode ea Nat.bits) (fun x => serialized 8 (.fixed (.literal (terminal x.1)))) :=
  (Procedure.ofBool id (fun b => serialized 8 (.fixed (.literal b)))).comp
    (hz.comp (Procedure.first ea Nat.bits))

/-- A right fold may end with a data-dependent bit, as required for the upper
digits of a selector word. -/
noncomputable def foldRange (disj : Bool) {terminal : α → Bool}
    (hn : Procedure ea unaryCode n) (hz : Procedure ea boolCode terminal)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => ((List.range (n x)).map (t x)).foldr (TermFold.join disj)
      (.lit (terminal x))) := by
  let visits := foldVisits hn
  let left := flatRange (f := fun (x : α × ℕ) i => serialized 8 ((t x.1 i).emit (x.2+i)) ++
    TermFold.between 8 disj) visits (foldBefore disj ht)
  let right := flatRange (f := fun _ _ => TermFold.finish 8 disj) visits
    (constWord (TermFold.finish 8 disj))
  exact (wordAppend (wordAppend left (foldMiddle hz)) right).congrFun
    (fun x => (TermFold.emit_range 8 x.2 (n x.1) disj (terminal x.1) (t x.1)).symm)

/-- Compile the finite disjunction over all labels, carrying the exact scratch
offset for every operand. -/
noncomputable def anyRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.any ((List.range (n x)).map (t x))) :=
  foldRange true hn (Procedure.constant ea boolCode false) ht

/-- Compile the finite conjunction in the same operand order. -/
noncomputable def allRange (hn : Procedure ea unaryCode n)
    (ht : Boolean (prodCode ea Nat.bits) (fun x => t x.1 x.2)) :
    Boolean ea (fun x => Term.all ((List.range (n x)).map (t x))) :=
  foldRange false hn (Procedure.constant ea boolCode true) ht

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitBoxes

/-! # Resolving private box references on actual bit stacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Stored field encodings for the three sections of a sparse directory. -/
abbrev boxesCode := listCode (listCode Typed.factor)
/-- Stored list of public records. -/
abbrev recordsCode := listCode Typed.record
/-- Stored reported subtotal bit addresses. -/
abbrev reportsCode := listCode Typed.naturals

/-- Recover the table directory from the complete typed packet. -/
noncomputable def getBoxes : Procedure Typed.directory boxesCode Directory.boxes :=
  (Procedure.first boxesCode (prodCode recordsCode reportsCode)).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the public record list. -/
noncomputable def getRecords : Procedure Typed.directory recordsCode Directory.records :=
  ((Procedure.first recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Recover the report vector. -/
noncomputable def getReports : Procedure Typed.directory reportsCode Directory.reportedCounts :=
  ((Procedure.second recordsCode reportsCode).comp (Procedure.second boxesCode (prodCode recordsCode reportsCode))).precompose
    (fun D : Directory => (D.boxes,D.records,D.reportedCounts))

/-- Identifier, base, multiplicity and stride of a site-box reference. -/
abbrev Ref := ℕ × ℕ × ℕ × ℕ

/-- Encoding of a public box reference. -/
abbrev refCode := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits Nat.bits))

/-- A box reference or the empty list for another row kind. -/
def refOf : Record → List Ref
  | .box id base c stride => [(id,base,c,stride)]
  | _ => []

/-- A tagged native dispatcher extracts public box rows in order. -/
noncomputable def getRef : Procedure Typed.record (listCode refCode) refOf := by
  let once : Procedure refCode (listCode refCode) (fun x => [x]) :=
    (Procedure.listCons refCode).comp ((Procedure.identity refCode).pair (Procedure.constant _ _ []))
  let zero := prodCode Nat.bits (prodCode Nat.bits Typed.port)
  let equal := prodCode Nat.bits (prodCode Nat.bits (prodCode Typed.port Typed.port))
  let profile := prodCode Nat.bits (prodCode Typed.port (prodCode Nat.bits (prodCode Typed.naturals (listCode Typed.route))))
  let get := Procedure.casesSum (Procedure.constant zero (listCode refCode) ([] : List Ref))
    (Procedure.casesSum (Procedure.constant equal (listCode refCode) [])
      (Procedure.casesSum once (Procedure.constant profile (listCode refCode) [])))
  exact (get.precompose Typed.recordFields).congrFun (by intro r; cases r <;> rfl)

/-- Physical computation of the complete compact reference sequence. -/
noncomputable def getRefs : Procedure Typed.directory (listCode refCode) (fun D => D.records.flatMap refOf) :=
  ((Procedure.listFlatten refCode (0,0,0,0)).comp ((Procedure.listMap (.box 0 0 0 0) [] getRef).comp getRecords)).congrFun
    (fun _ => List.flatMap_def.symm)

/-- Internal encoding of one resolved box, preserving a single copy of its factor list. -/
def blockCode (b : BoxBlock) := prodCode Nat.bits (prodCode Nat.bits (prodCode Nat.bits (listCode Typed.factor)))
  (b.base,b.copies,b.stride,b.factors)

private def resolve (boxes : List (List Factor)) (r : Ref) : BoxBlock :=
  ⟨r.2.1,r.2.2.1,r.2.2.2,boxes.getD r.1 []⟩

private theorem drop_headD {α : Type} (xs : List α) (i : ℕ) (d : α) :
    (xs.drop i).headD d = xs.getD i d := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih => cases i with
    | zero => rfl
    | succ i => exact ih i

private noncomputable def resolveP :
    Procedure (prodCode boxesCode refCode) blockCode (fun x => resolve x.1 x.2) := by
  let boxes := Procedure.first boxesCode refCode
  let r := Procedure.second boxesCode refCode
  let id := (Procedure.first Nat.bits _).comp r
  let args := (Procedure.second Nat.bits _).comp r
  let base := (Procedure.first Nat.bits _).comp args
  let rest := (Procedure.second Nat.bits _).comp args
  let copies := (Procedure.first Nat.bits Nat.bits).comp rest
  let stride := (Procedure.second Nat.bits Nat.bits).comp rest
  let factors := (Procedure.listGet (listCode Typed.factor) []).comp (id.pair boxes)
  exact (base.pair (copies.pair (stride.pair factors))).result (by
    rintro ⟨tables,r⟩
    change prodCode _ _ (r.2.1,r.2.2.1,r.2.2.2,(tables.drop r.1).headD []) = _
    rw [drop_headD]
    rfl)

private theorem blocks_eq (D : Directory) :
    (D.records.flatMap refOf).map (resolve D.boxes) = D.blocks := by
  rcases D with ⟨boxes,rs,counts⟩
  induction rs with
  | nil => rfl
  | cons r rs ih => cases r <;> simp [Directory.blocks,refOf,resolve] at ih ⊢ <;> exact ih

/-- The real stack compiler performs every private table lookup needed for the
compact repeated-site scan, even when several public references name one site. -/
noncomputable def getBlocks : Procedure Typed.directory (listCode blockCode) Directory.blocks :=
  (((Procedure.listMapWith (0,0,0,0) ⟨0,0,0,[]⟩ resolveP).comp (getBoxes.pair getRefs))).congrFun blocks_eq

/-- Read each of the four encoded fields of a resolved box. -/
def blockFields (b : BoxBlock) := (b.base,b.copies,b.stride,b.factors)

/-- Native access to a resolved base address. -/
noncomputable def blockBase : Procedure blockCode Nat.bits BoxBlock.base :=
  (Procedure.first Nat.bits _).precompose blockFields

/-- Native access to the repeated box multiplicity. -/
noncomputable def blockCopies : Procedure blockCode Nat.bits BoxBlock.copies :=
  ((Procedure.first Nat.bits _).comp (Procedure.second Nat.bits _)).precompose blockFields

/-- Native access to the stride between copies. -/
noncomputable def blockStride : Procedure blockCode Nat.bits BoxBlock.stride :=
  ((Procedure.first Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

/-- Access the actual one-copy table descriptions. -/
noncomputable def blockFactors : Procedure blockCode (listCode Typed.factor) BoxBlock.factors :=
  ((Procedure.second Nat.bits _).comp ((Procedure.second Nat.bits _).comp (Procedure.second Nat.bits _))).precompose blockFields

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketTypedDecoder

/-! # Physical decoder from the team packet to the private compiler's typed input

Ports, routes, factor and record tags, tables and repeated directories are read in their
actual transport order. The three list-counter stacks are reused sequentially and never
alias a live outer list. Final reversal returns the canonical CQF tuple on one clean stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Native

open ExactQuantumFactoring.BitStackProgram

private abbrev natRaw (n : ℕ) : List ℕ := [n]

private def natR : TypedReader natRaw Nat.bits ∅ := scalarReader

private theorem wire_pos_cons (n : ℕ) (ns : List ℕ) : 0 < (wire (n::ns)).length := by simp

private def portR : TypedReader port Typed.port ∅ := by
  let p := typedPair natR (typedPair natR natR)
  exact typedReserve (typedOn p Typed.portFields (src' := port) (dst' := Typed.port)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private def routeR : TypedReader route Typed.route ∅ := by
  let p := typedPair natR (typedPair natR (typedPair portR portR))
  exact typedReserve (typedOn p Typed.routeFields (src' := route) (dst' := Typed.route)
    (fun _ => rfl) (fun _ => rfl)) (by simp)

private abbrev inner : Finset (Fin 3) := {2}
private abbrev mid : Finset (Fin 3) := {1,2}

private def vectorR : TypedReader vector Typed.naturals inner := by
  let p := typedList 2 (binaryCountRoutine 2) natR (by simp) (fun n => wire_pos_cons n [])
  exact typedOn p id (fun xs => by simp [fieldList,vector]) (fun _ => rfl)

private def boolVectorR : TypedReader (fun xs : List Bool => vector (xs.map Bool.toNat)) Typed.booleans inner := by
  let p := typedList 2 (binaryCountRoutine 2) typedBoolean (by simp) (fun b => wire_pos_cons _ [])
  exact typedOn p id (fun xs => by
    simp only [fieldList, vector, List.length_map, List.cons.injEq, true_and, id_eq]
    induction xs with | nil => rfl | cons b bs ih => simp [ih]) (fun _ => rfl)

private def factorR : TypedReader factor Typed.factor inner := by
  let a := typedReserve (typedPair vectorR boolVectorR) (L := inner) (by simp)
  let c := typedReserve (typedPair vectorR vectorR) (L := inner) (by simp)
  let d := typedReserve (typedPair natR portR) (L := inner) (by simp)
  exact typedOn (typedTagged4 a a c d) Typed.factorFields
    (fun f => by cases f <;> simp [Typed.factorFields,tagFields,factor,natRaw])
    (fun _ => rfl)

private def routesR : TypedReader (fieldList route) (listCode Typed.route) inner :=
  typedList 2 (binaryCountRoutine 2) routeR (by simp) (fun r => wire_pos_cons _ _)

private def recordR : TypedReader record Typed.record inner := by
  let a := typedReserve (typedPair natR (typedPair natR portR)) (L := inner) (by simp)
  let b := typedReserve (typedPair natR (typedPair natR (typedPair portR portR))) (L := inner) (by simp)
  let c := typedReserve (typedPair natR (typedPair natR (typedPair natR natR))) (L := inner) (by simp)
  let d := typedReserve (typedPair natR (typedPair portR (typedPair natR (typedPair vectorR routesR))))
    (L := inner) (by simp)
  exact typedOn (typedTagged4 a b c d) Typed.recordFields
    (fun r => by cases r <;> simp [Typed.recordFields,tagFields,record,natRaw,List.append_assoc])
    (fun _ => rfl)

private def boxR : TypedReader (fieldList factor) (listCode Typed.factor) mid :=
  typedList 1 (binaryCountRoutine 1) factorR (by decide) (fun f => by cases f <;> exact wire_pos_cons _ _)

private def boxesR : TypedReader (fieldList (fieldList factor)) (listCode (listCode Typed.factor)) {0,1,2} :=
  typedList 0 (binaryCountRoutine 0) boxR (by decide) (fun fs => wire_pos_cons _ _)

private def recordsR : TypedReader (fieldList record) (listCode Typed.record) mid :=
  typedList 1 (binaryCountRoutine 1) recordR (by decide) (fun r => by cases r <;> exact wire_pos_cons _ _)

private def reportsR : TypedReader (fieldList vector) (listCode Typed.naturals) mid :=
  typedList 1 (binaryCountRoutine 1) vectorR (by decide) (fun ws => wire_pos_cons _ _)

private def directoryFields (d : Directory) :=
  fieldList (fieldList factor) d.boxes ++ fieldList record d.records ++ fieldList vector d.reportedCounts

private def directoryR : TypedReader directoryFields Typed.directory Finset.univ := by
  let p := typedPair boxesR (typedPair recordsR reportsR)
  exact typedReserve (typedOn p (fun d : Directory => (d.boxes,d.records,d.reportedCounts))
    (src' := directoryFields) (dst' := Typed.directory) (fun _ => by simp [directoryFields,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

/-- The full packet is read in its literal word order. The output is the canonical typed pair
of private-wire count and directory; all temporary counters are clear after the last field. -/
def packetReader : TypedReader (fun x : ℕ × Directory => words x.2 x.1) Typed.input Finset.univ :=
  typedReserve (typedOn (typedPair natR directoryR) id (src' := fun x : ℕ × Directory => words x.2 x.1)
    (dst' := Typed.input) (fun x => by simp [directoryFields,words,natRaw,List.append_assoc]) (fun _ => rfl))
    (Finset.subset_univ _)

private def physicalReader : Reader (fun x : ℕ × Directory => bits x.2 x.1) Typed.input Finset.univ :=
  (packetReader (fun b => [b])).castCode (fun _ => rfl) (fun _ => by simp)

/-- Explicit quadratic-clock clean-stack decoder, using a single final output reversal. -/
noncomputable def decoder : Procedure (fun x : ℕ × Directory => bits x.2 x.1) Typed.input id where
  K := Register
  finiteK := inferInstance
  decideK := inferInstance
  input := .input
  output := .input
  program := .seq physicalReader.program (reverseMove .output .input)
  bound := Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2
  runs x := by
    let src := bits x.2 x.1
    let out := Typed.input x
    let ct : Fin 3 → List Bool := fun _ => []
    obtain ⟨c,hc,hr⟩ := physicalReader.runs x [] [] ct (fun _ _ => rfl)
    simp only [List.append_nil] at hr
    change Runs _ (bank src [] ct) (bank [] out.reverse ct) c at hr
    have hlen := hr.length_le .output
    change out.reverse.length ≤ 0+c at hlen
    simp only [List.length_reverse, Nat.zero_add] at hlen
    have hfinish := reverseMove_runs (Register.output) Register.input (by decide) (bank [] out.reverse ct)
    have h₀ : bank src [] ct = singletonStore Register.input src := by funext k; cases k <;> rfl
    have h₁ : Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
        (out.reverse.reverse ++ []) = singletonStore Register.input out := by
      rw [List.reverse_reverse,List.append_nil]
      funext k; cases k <;> rfl
    change Runs _ _ (Function.update (Function.update (bank [] out.reverse ct) Register.output []) Register.input
      (out.reverse.reverse ++ [])) (2*out.reverse.length+1) at hfinish
    rw [h₁,List.length_reverse] at hfinish
    rw [h₀] at hr
    refine ⟨2*out.length+1+c,?_,Runs.seq hr hfinish⟩
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
      Polynomial.eval_X,Polynomial.eval_one]
    change _ ≤ (3*physicalReader.scale+1)*(src.length+1)^2
    change c ≤ physicalReader.scale*(src.length+1)^2 at hc
    have hp := Nat.one_le_pow 2 (src.length+1) (by omega)
    rw [Nat.add_mul, Nat.one_mul,Nat.mul_assoc]
    omega

/-- The native private parser has a quadratic time polynomial in the public packet length. -/
theorem decoder_quadratic : ∃ C : ℕ, ∀ n : ℕ, decoder.bound.eval n = C*(n+1)^2 := by
  refine ⟨3*physicalReader.scale+1, fun n => ?_⟩
  change (Polynomial.C (3*physicalReader.scale+1)*(Polynomial.X+1)^2).eval n = _
  simp

end CellSparse.Packet.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitAddressCost

/-! # Sharp clocks for construction of private arithmetic-address templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram
open CellMacro.Generator (exprBits)
open RationalHitting.StackLanguage (codeWord)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0189 (binAddr litHead)

variable {α : Type} {ea : α → List Bool} {a b : α → NatExpr} {n : α → ℕ}

/-- Largest actual charge among the nine address layouts used by the fixed
depth-eight generator. -/
noncomputable def addrMeter (p : Address ea a) (x : α) : ℕ :=
  (Finset.range 9).sup (fun d => (p d).meter x)

/-- Every layout read by the native generator lies in this common maximum. -/
theorem meter_le_addrMeter (p : Address ea a) (x : α) {d : ℕ} (hd : d ≤ 8) :
    (p d).meter x ≤ addrMeter p x := by
  unfold addrMeter
  exact Finset.le_sup (f := fun k => (p k).meter x) (Finset.mem_range.mpr (by omega))

/-- Size of a fixed address template at every possible arithmetic depth. -/
def layoutSize (e : NatExpr) : ℕ := (Finset.range 9).sup (fun d => (exprBits d e).length)

private theorem layout_le (e : NatExpr) {d : ℕ} (h : d ≤ 8) : (exprBits d e).length ≤ layoutSize e :=
  Finset.le_sup (f := fun k => (exprBits k e).length) (Finset.mem_range.mpr (by omega))

/-- A fixed address layout charges its stored bits and the source argument once. -/
theorem meter_constAddr (ea : α → List Bool) (e : NatExpr) (x : α) :
    addrMeter (constAddr ea e) x ≤ 3*((ea x).length+layoutSize e+1) := by
  apply Finset.sup_le
  intro d hd
  exact (meter_constWord ea (exprBits d e) x).trans (by
    have := layout_le e (show d ≤ 8 by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hd)
    omega)

private theorem meter_litHead (p : Procedure ea Nat.bits n) (x : α) :
    (litAddr p 0).meter x ≤ 5000*p.meter x := by
  let raw : Word ea (fun z => (n z).bits) := p.result (fun _ => rfl)
  let tag := codeWord [false] ++ codeWord [false] ++ codeWord [false]
  have h := meter_wordPrepend tag (framed raw) x
  have hf := meter_framed raw x
  have hw := p.words_le_meter x
  have hraw : raw.meter x = p.meter x := Procedure.meter_result ..
  have ht : tag.length = 9 := rfl
  rw [ht] at h
  simp only [litAddr,litHead,Procedure.meter_congrFun]
  change (wordPrepend tag (framed raw)).meter x ≤ _
  omega

/-- Even a padded dynamic literal is printed with only linear overhead in the
input-specific numeric procedure and the fixed padding word. -/
theorem meter_litAddr (p : Procedure ea Nat.bits n) (x : α) :
    addrMeter (litAddr p) x ≤ 10^19*(p.meter x+layoutSize (.lit 0)+1) := by
  apply Finset.sup_le
  intro d hd
  have h₀ := meter_litHead p x
  cases d with
  | zero => omega
  | succ d =>
    let pad := codeWord (exprBits d (.lit 0)) ++ exprBits d (.lit 0)
    have ha := meter_wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad) x
    have hf := meter_framed (litAddr p 0) x
    have hc := meter_constWord ea pad x
    have hw := p.words_le_meter x
    have hl := layout_le (.lit 0) (d:=d) (by simp only [Finset.mem_range] at hd; omega)
    have hpad : pad.length = 3*(exprBits d (.lit 0)).length+1 := by
      simp only [pad,List.length_append,RationalHitting.StackLanguage.codeWord_length]; omega
    rw [hpad] at hc
    simp only [litAddr]
    change (wordAppend (framed (litAddr p 0)) (constWord (ea:=ea) pad)).meter x ≤ _
    omega

private theorem meter_binAddr (op : NatExpr → NatExpr → NatExpr) (h0 hs) (p : Address ea a)
    (q : Address ea b) (x : α) :
    addrMeter (binAddr op h0 hs p q) x ≤
      10^17*(addrMeter p x+addrMeter q x+(exprBits 0 (op (.lit 0) (.lit 0))).length+1) := by
  apply Finset.sup_le
  intro d hd
  let head := exprBits 0 (op (.lit 0) (.lit 0))
  cases d with
  | zero =>
    have hw := (p 0).words_le_meter x
    have hp := meter_le_addrMeter p x (d:=0) (by decide)
    have hc := meter_constWord ea head x
    simp only [binAddr,Procedure.meter_congrFun]
    change (constWord (ea:=ea) head).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega
  | succ d =>
    have hle : d ≤ 8 := by simp only [Finset.mem_range] at hd; omega
    have hp := meter_le_addrMeter p x hle
    have hq := meter_le_addrMeter q x hle
    have hf := meter_framed (p d) x
    have ha := meter_wordAppend (framed (p d)) (q d) x
    have hh := meter_wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d)) x
    rw [RationalHitting.StackLanguage.codeWord_length] at hh
    simp only [binAddr,Procedure.meter_congrFun]
    change (wordPrepend (codeWord head) (wordAppend (framed (p d)) (q d))).meter x ≤ 10^17*(addrMeter p x+addrMeter q x+head.length+1)
    omega

/-- Printing an addition layout has linear input-specific charge in the child printers. -/
theorem meter_addAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (addAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.add (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.add (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Multiplication layouts have the same charge. -/
theorem meter_mulAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (mulAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.mul (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.mul (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

/-- Truncated subtraction layouts have the same charge. -/
theorem meter_subAddr (p : Address ea a) (q : Address ea b) (x : α) :
    addrMeter (subAddr p q) x ≤ 10^19*(addrMeter p x+addrMeter q x+1) := by
  have h := meter_binAddr NatExpr.sub (fun _ _ => rfl) (fun _ _ _ => rfl) p q x
  have hl : (exprBits 0 (.sub (.lit 0) (.lit 0))).length ≤ 32 := by decide
  exact h.trans (by omega)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTypedRecordSize

/-! # Encoded size of one isolated public wiring record

The variable integer fields cost their binary widths. The number of fields is
the true scalar count in the transport format, including the advertised
histogram values and the routes in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

/-- The raw scalar count of a profile header includes two list counts and eight
fields per route. -/
theorem record_profile_length (c : ℕ) (p : Port) (w : ℕ) (hs : List ℕ) (rs : List Route) :
    (record (.profile c p w hs rs)).length = 8 + hs.length + 8*rs.length := by
  have hr : (rs.flatMap route).length = 8*rs.length := by
    induction rs with
    | nil => rfl
    | cons r rs ih => simp [route,port] at ih ⊢; omega
  simp [record,port,vector,fieldList,hr]; omega

private theorem list_length_le {T : Type} (e : T → List Bool) (xs : List T) (L : ℕ)
    (h : ∀ x ∈ xs, (e x).length ≤ L) : (listCode e xs).length ≤ xs.length*(2*L+2)+1 := by
  simpa using listCode_length_map_bound e id xs L h

private theorem port_length_le (p : Port) {U : ℕ} (hp : Profile.PortBound U p) :
    (Typed.port p).length ≤ 5*U.size+2 := by
  obtain ⟨hb,hc,hl⟩ := hp
  have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hl
  simp only [Typed.port,Typed.portFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

private theorem route_length_le (r : Route) {U : ℕ}
    (hr : r.term ≤ U ∧ r.lanes ≤ U ∧ Profile.PortBound U r.original ∧ Profile.PortBound U r.compact) :
    (Typed.route r).length ≤ 24*(U.size+1) := by
  have ht := Nat.size_le_size hr.1
  have hl := Nat.size_le_size hr.2.1
  have ho := port_length_le r.original hr.2.2.1
  have hc := port_length_le r.compact hr.2.2.2
  simp only [Typed.route,Typed.routeFields,prodCode,pairBits_length,Nat.size_eq_bits_len]
  omega

/-- One record in the CQF procedure encoding has length linear in its actual
number of transported scalars and the maximum binary field width. -/
theorem typed_record_length (r : Record) {U : ℕ} (hu : RecordFields r U) :
    (Typed.record r).length ≤ 64*(record r).length*(U.size+1) := by
  cases r with
  | zero c l p =>
    obtain ⟨⟨hc,hl,hp⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*6*(U.size+1); omega
  | equal c l p q =>
    obtain ⟨⟨hc,hl,hp,hq⟩,_⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hl; have := port_length_le p hp; have := port_length_le q hq
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*9*(U.size+1); omega
  | box i b c s =>
    obtain ⟨_,hi,hb,hc,hs⟩ := hu
    have := Nat.size_le_size hi; have := Nat.size_le_size hb; have := Nat.size_le_size hc; have := Nat.size_le_size hs
    simp only [Typed.record,Typed.recordFields,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    change _ ≤ 64*5*(U.size+1); omega
  | profile c p w hist rs =>
    obtain ⟨⟨hc,hw,_,_,hp,hr⟩,hh⟩ := hu
    have := Nat.size_le_size hc; have := Nat.size_le_size hw; have := port_length_le p hp
    have hx := list_length_le Nat.bits hist U.size (fun x h => by simpa only [Nat.size_eq_bits_len] using Nat.size_le_size (hh x h))
    have hz := list_length_le Typed.route rs (24*(U.size+1)) (fun r h => route_length_le r (hr r h))
    rw [record_profile_length]
    simp only [Typed.record,Typed.recordFields,Typed.naturals,sumCode,List.length_cons,prodCode,pairBits_length,Nat.size_eq_bits_len]
    nlinarith only [hx,hz,Nat.size_le_size hc,Nat.size_le_size hw,port_length_le p hp,
      Nat.zero_le (hist.length*U.size),Nat.zero_le (rs.length*U.size),Nat.zero_le U.size,Nat.zero_le hist.length,Nat.zero_le rs.length]

/-- For a fixed number of fields in each source record, only a logarithmic input
reaches the individual leaf serializer on that record. -/
theorem typed_record_length_of_field_count (D : Directory) (p : ℕ) {U B : ℕ}
    (h : RawFields D p U) (hrows : ∀ r ∈ D.records, (record r).length ≤ B) :
    ∀ r ∈ D.records, (Typed.record r).length ≤ 64*B*(U.size+1) := fun r hr =>
  (typed_record_length r (h.records r hr)).trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (hrows _ hr)))

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end
