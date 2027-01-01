module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0198
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0206
public import OAI.Computability.BorderVNP.PlaneProof.S0236
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0212
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0189
public import OAI.Computability.BorderVNP.PlaneProof.S0030

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellPacketSupplementalTyped

/-! # Combining public geometry records with original-site supplemental checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement

open VPVNP.BurstRAM CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketEncode (packet)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0188 (chunks_bits box_parts frame_append)

variable {Site : Type}

/-- The compact typed counts used by the fixed prepass. -/
def measured (geomBase : ℕ) (geom extra : List Record) : Data :=
  ⟨geomBase,geom.length,(geom.flatMap record).length,extra.length,(extra.flatMap record).length⟩

/-- Geometry-supplied header words and one-copy boxes, ending before the record count. -/
def prefixParts (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  .publicWords [p.privateWires,p.boxes.length] :: p.boxes.map boxPart

/-- The fixed prefix keeps the same raw descriptor addresses when the number of
private supplemental rows varies. -/
def prefixChunks (p : Placed Site) : List Chunk :=
  chunks p.slot p.headerWidth p.factors p.publicBase (prefixParts p)

/-- The four native source intervals for the combined record count, ordinary rows,
supplemental rows and public report words, in private generator order. -/
def tailChunks (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : List Chunk :=
  [.words l.merged [p.rows.length+extra.length],
   .words (geomBase+1) (p.rows.flatMap record),.words l.supplement (extra.flatMap record),
   .words (geomBase+1+(p.rows.flatMap record).length) (fieldList vector p.reports)]

/-- The initializer ABI stays fixed. Only the four reserved final source intervals
change after the true sidecar measurements become available. -/
def task (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) : Task :=
  {p.task with chunks := prefixChunks p ++ tailChunks l p geomBase extra}

/-- The actual four descriptors emitted by the native arithmetic routine select
the required typed data intervals. -/
theorem tail_descriptors (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record)
    (reports : l.reportWords = (fieldList vector p.reports).length) :
    CellPacket.descriptors (tailChunks l p geomBase extra) = descriptors l (measured geomBase p.rows extra) := by
  simp [CellPacket.descriptors,tailChunks,Chunk.descriptor,descriptors,measured,reports]

/-- The complete spliced argument is the exact typed private program with all
site-dependent checks after the geometry records. In particular the true merged
record count is encoded even when the sidecar has variable length. -/
theorem payload_eq (l : Layout) (p : Placed Site) (geomBase : ℕ) (extra : List Record) :
    (task l p geomBase extra).payload =
      CellSparse.Packet.input {p.directory with records := p.rows++extra} p.privateWires p.external := by
  apply congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external)
  change ((prefixChunks p ++ tailChunks l p geomBase extra).flatMap Chunk.bits) = _
  rw [List.flatMap_append,prefixChunks,chunks_bits]
  simp only [prefixParts,List.flatMap_cons,Part.denote,box_parts,tailChunks,List.flatMap_nil,List.append_nil,Chunk.bits]
  simp only [←frame_append,CellSparse.Packet.bits,CellSparse.Packet.words,fieldList,Placed.directory,
    List.length_append,List.flatMap_append,List.length_map,List.cons_append,List.nil_append,List.append_assoc]
  rfl

end RoutingISA.CellPacket.Supplement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketInitializerCost

/-! # Sparse resource bounds for the physical private-cell initializer

The geometry contributes one machine word per public field. Each original site
contributes its length header and a single bounded description, independently of
the number of times the private macro refers to it. The external assignment
contributes one bit per wire. These quantities bound the native ticks, scratch
addresses, and physical words passed to the private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source RationalHitting.StackLanguage

variable {Site : Type} {w : ℕ}

/-- Public word scans, descriptor visits, original descriptions (including their header),
and the actual number of external inputs, in the schedule of a placed cell. -/
def Placed.units (p : Placed Site) (w description : ℕ) : ℕ :=
  (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.parts.length+1) +
    (description+1)*(privateKeys p.parts).length + p.external.length

/-- In the concrete plan there are two fixed public blocks and one part per box ordinal.
Only original-site box ordinals contribute private descriptions. -/
theorem Placed.units_plan (p : Placed Site) (w description : ℕ) :
    p.units w description =
      (w+1)*((p.parts.flatMap Part.publicBuffer).length+p.boxes.length+3) +
        (description+1)*(p.boxes.filterMap Sum.getRight?).length + p.external.length := by
  have h : p.parts.length = p.boxes.length+2 := by simp [Placed.parts,plan]
  have k := privateKeys_plan p.privateWires p.boxes p.rows p.reports
  change privateKeys p.parts = p.boxes.filterMap Sum.getRight? at k
  rw [Placed.units,h,k]
  ring

/-- The encoded sparse packet itself, before the external bank and enclosing field markers.
All public scalar magnitudes are bounded by their actual physical word values. -/
theorem Placed.packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.packet.length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length :=
  chunks_bits_length_le m p.slot p.headerWidth description p.factors p.parts p.publicBase room words

/-- The same estimate on the generator's actual typed input packet. -/
theorem Placed.typed_packet_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (CellSparse.Packet.bits p.directory p.privateWires).length ≤
      (2*w+2)*(p.parts.flatMap Part.publicBuffer).length + description*(privateKeys p.parts).length := by
  have eq : p.task.packet = CellSparse.Packet.bits p.directory p.privateWires :=
    packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  rw [←eq]
  exact p.packet_length_le m description room words

/-- The actual native initializer fits 300 ticks per sparse resource unit. -/
theorem Placed.cost_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.cost w ≤ 300*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  have work := chunks_work_total_le p.slot p.headerWidth description w p.factors p.parts p.publicBase room
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  change (p.task.chunks.map (Chunk.work w)).sum ≤ _ at work
  have f := finishCost_le p.task.packet p.external
  change chunksCost w p.task.chunks + finishCost p.task.packet p.external ≤ _
  rw [chunksCost_eq,n]
  unfold Placed.units
  nlinarith only [work, f, packetBound, Nat.zero_le (w*(p.parts.flatMap Part.publicBuffer).length),
    Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- One scratch word holds one enclosing-field or external bit. -/
theorem Placed.scratch_length_le (p : Placed Site) (m : Memory w) (description : ℕ)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    p.task.payload.length ≤ 4*p.units w description := by
  have packetBound := p.packet_length_le m description room words
  change (codeWord p.task.packet ++ p.external).length ≤ _
  rw [List.length_append,codeWord_length]
  unfold Placed.units
  nlinarith only [packetBound, Nat.zero_le (w*p.parts.length), Nat.zero_le (description*(privateKeys p.parts).length)]

/-- The burst occupies the quotient of the framed payload size by machine width, plus
one final word containing its terminator and padding. -/
theorem Placed.burst_length_le (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (room : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer)) :
    (p.task.burst w).length ≤ (8*p.units w description)/w+1 := by
  have size := p.scratch_length_le m description room words
  rw [Task.burst, CompactFrame.length_pack, ← CompactFrame.wordCount, CompactFrame.wordCount_terminator hw]
  exact Nat.succ_le_succ (Nat.div_le_div_right (by omega))

/-- Publicly reserved scratch and burst intervals imply the exact room assumptions of the
physical initializer, uniformly over all private descriptions of the stated size. -/
theorem Placed.room_of_reservation (p : Placed Site) (m : Memory w) (description : ℕ) (hw : 0 < w)
    (body : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (chunkEnd : ∀ c ∈ p.task.chunks, c.endSource ≤ p.scratchBase)
    (tableEnd : p.descriptorBase+3*p.parts.length ≤ p.scratchBase)
    (externalApart : CompactWrite.Disjoint p.externalBase p.external.length p.scratchBase (4*p.units w description))
    (burstApart : CompactWrite.Disjoint p.scratchBase (4*p.units w description) p.burstBase ((8*p.units w description)/w+1))
    (sourceFit : p.externalBase+p.external.length < 2^w)
    (scratchFit : p.scratchBase+4*p.units w description < 2^w)
    (burstFit : p.burstBase+((8*p.units w description)/w+1) ≤ 2^w)
    (countFit : (8*p.units w description)/w+1 < 2^w) : p.task.Room w := by
  have scratch := p.scratch_length_le m description body words
  have burst := p.burst_length_le m description hw body words
  have n : p.task.chunks.length = p.parts.length := chunks_length p.slot p.headerWidth p.factors p.parts p.publicBase
  refine ⟨hw,chunkEnd,?_,?_,?_,sourceFit,?_,?_,burst.trans_lt countFit⟩
  · rw [n]; exact tableEnd
  · change p.externalBase+p.external.length ≤ p.scratchBase ∨ p.scratchBase+p.task.payload.length ≤ p.externalBase
    rcases externalApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length ≤ p.burstBase ∨ p.burstBase+(p.task.burst w).length ≤ p.scratchBase
    rcases burstApart with h | h <;> omega
  · change p.scratchBase+p.task.payload.length < 2^w; omega
  · change p.burstBase+(p.task.burst w).length ≤ 2^w; omega

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBatchRow

/-! # Fetch, initialize and publish one typed cell in the native team RAM -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem keepReady {base count i : ℕ} {s m es t mt c}
    (r : Runs pub macros c s m es t mt) (ready : Ready base count i s)
    (keep : c.keeps 40=true ∧ c.keeps 41=true ∧ c.keeps 42=true ∧ c.keeps 43=true ∧ c.keeps 44=true ∧ c.keeps 47=true) :
    Ready base count i t := by
  obtain ⟨h40,h41,h42,h43,h44,h47⟩ := keep
  simpa only [Ready,r.keepsReg h40,r.keepsReg h41,r.keepsReg h42,r.keepsReg h43,r.keepsReg h44,
    r.keepsReg h47] using ready

/-- Load the seven real initializer parameters from this local task row. -/
theorem fetch_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (row : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) :
    ∃ es t, Runs pub macros fetch s m es t m ∧ traceCost es ≤ fetch.slots ∧
      Ready base count i t ∧ a.cell.Registers t ∧ (t 46).val = a.callRow := by
  have ⟨width,b0,_,ix,stride,one⟩ := ready
  have two : 2 < 2^w := by have h := (s 44).isLt; rw [stride] at h; omega
  have positive : w ≠ 0 := by rintro rfl; simp at two
  change readings s 40 = w at width
  change readings s 41 = base at b0
  change readings s 43 = i at ix
  change readings s 44 = 7 at stride
  change readings s 47 = 1 at one
  have safe : fetch.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [fetch,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,
      b0,ix,stride,one]
    omega
  obtain ⟨es,t,r,c,hr⟩ := fetch.runReadOnly pub macros m s safe
  obtain ⟨a0,a1,a2,a3,a4,a5,a6⟩ := row
  refine ⟨es,t,r,c,keepReady r ready (by decide),?_⟩
  have fields : readings t 0=0 ∧ readings t 1=1 ∧ readings t 18=2 ∧
      readings t 2=a.cell.descriptorBase ∧ readings t 3=a.cell.descriptorBase+3*a.cell.chunks.length ∧
      readings t 4=a.cell.externalBase ∧ readings t 5=a.cell.external.length ∧
      readings t 6=a.cell.scratchBase ∧ readings t 7=a.cell.burstBase ∧ readings t 8=w ∧
      readings t 20=a.cell.scratchBase ∧ readings t 46=a.callRow := by
    rw [hr]
    simp (config := {decide := true}) [fetch,Code.block,Code.evalNat,addressOp,
      b0,ix,stride,one,width,Nat.add_assoc,Nat.mul_comm] at a0 a1 a2 a3 a4 a5 a6 ⊢
    exact ⟨a0,a1,a2,a3,a4,a5,a4,a6⟩
  obtain ⟨h0,h1,h18,h2,h3,h4,h5,h6,h7,h8,h20,h46⟩ := fields
  exact ⟨⟨⟨h0,h1,h18⟩,h2,h3,h4,h5,h6,h7,h8,h20⟩,h46⟩

private theorem publish_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (hi : i < count) (fit : a.callRow+2 < 2^w)
    (row : (s 46).val=a.callRow) (dst : (s 5).val=a.cell.burstBase)
    (num : (s 15).val=(a.cell.burst w).length) :
    ∃ es t, Runs pub macros publish s m es t (a.publish m) ∧ traceCost es ≤ publish.slots ∧
      Ready base count (i+1) t := by
  obtain ⟨width,bas,ct,ix,stride,one⟩ := ready
  let u := Function.update s (45 : Reg) (BinaryOp.add.eval (s 46) (s 47))
  let z := Function.update u (45 : Reg) (BinaryOp.add.eval (u 45) (u 47))
  let last := Function.update z (43 : Reg) (BinaryOp.add.eval (z 43) (z 47))
  have a1 : (u 45).val = a.callRow+1 := by
    simp only [u,Function.update_self,BinaryOp.eval,Fin.val_add,row,one,Nat.mod_eq_of_lt (by omega : a.callRow+1 < 2^w)]
  have a2 : (z 45).val = a.callRow+2 := by
    have oneU : (u 47).val = 1 := (congrArg Fin.val (Function.update_of_ne (by decide : (47:Reg) ≠ 45) ..)).trans one
    simp only [z,Function.update_self,BinaryOp.eval,Fin.val_add,a1,oneU,Nat.mod_eq_of_lt fit]
  have v1 : u 5 = DiagonalResidueRAM.word w a.cell.burstBase := by
    rw [← dst]
    apply Fin.ext
    simp (config := {decide := true}) [u,DiagonalResidueRAM.word]
  have v2 : z 15 = DiagonalResidueRAM.word w (a.cell.burst w).length := by
    rw [← num]
    apply Fin.ext
    simp (config := {decide := true}) [u,z,DiagonalResidueRAM.word]
  have add₁ : Runs pub macros (.binary .add 45 46 47) s m [tick w] u m := .localStep m rfl rfl
  have store₁ := Runs.store pub macros 45 5 u m
  rw [a1,v1] at store₁
  let m₁ := Function.update m (a.callRow+1) (DiagonalResidueRAM.word w a.cell.burstBase)
  have add₂ : Runs pub macros (.binary .add 45 45 47) u m₁ [tick w] z m₁ := .localStep m₁ rfl rfl
  have store₂ := Runs.store pub macros 45 15 z m₁
  rw [a2,v2] at store₂
  have advance : Runs pub macros (.binary .add 43 43 47) z (a.publish m) [tick w] last (a.publish m) :=
    .localStep _ rfl rfl
  refine ⟨_,last,add₁.seq (store₁.seq (add₂.seq (store₂.seq advance))),le_rfl,?_⟩
  have room := ct ▸ (s 42).isLt
  simp (config := {decide := true}) [Ready,last,z,u,BinaryOp.eval,Fin.val_add,width,bas,ct,ix,stride,one,
    Nat.mod_eq_of_lt (by omega : i+1 < 2^w)]

/-- Execute a real directory read, a genuine fixed private-packet initializer and the
stores publishing its actual output registers. No argument pointer or count is guessed. -/
theorem body_run {base count i : ℕ} (a : Task) (s : Bank w) (m : Memory w)
    (ready : Ready base count i s) (stored : a.Stored m base i) (hi : i < count)
    (space : base+7*count ≤ 2^w) (fit : a.callRow+2 < 2^w) (data : a.cell.Stored m)
    (room : a.cell.Room w) :
    ∃ es t, Runs pub macros body s m es t (a.publish (a.cell.image m)) ∧
      traceCost es ≤ fetch.slots+a.cell.cost w+publish.slots ∧ Ready base count (i+1) t := by
  obtain ⟨gs,x,rx,cx,hx,entry,row⟩ := fetch_run (pub := pub) (macros := macros) a s m ready stored hi space
  obtain ⟨hs,y,mt,ry,cy,dst,num,mem⟩ := CellPacket.initializer_run pub macros a.cell x m entry data room
  have he : mt = a.cell.image m := funext fun k => Fin.ext (congrFun mem k)
  subst mt
  obtain ⟨fs,z,rz,cz,hz⟩ := publish_run (pub := pub) (macros := macros) a y (a.cell.image m)
    (keepReady ry hx (by decide)) hi fit
    ((congrArg Fin.val (ry.keepsReg (by decide : CellPacket.initializer.keeps 46=true))).trans row) dst num
  refine ⟨_,z,rx.seq (ry.seq rz),?_,hz⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append] at *
  omega

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellGadgetEmit

/-! # Compiling all reported gadget subtotals on the private bit stacks

Each report visits all box factors in their physical order, checks the resulting
prefix-count rectangle, and consumes the rectangle before the next report.
The finite compiler only materializes a single body per repeated copy loop.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α : Type} {ea : α → List Bool}
variable {dir : α → Directory} {label : α → ℕ} {bits : α → List ℕ}

/-- Fixed binary scalar procedure for the local prefix rectangle size. -/
noncomputable def gadgetRectangle : Procedure Nat.bits Nat.bits (fun n => (n+1)*(n+1)) :=
  Procedure.binaryMul.comp ((prefixSucc (Procedure.identity Nat.bits)).pair
    (prefixSucc (Procedure.identity Nat.bits)))

/-- Fixed initialization printer on the binary cap alone. -/
noncomputable def gadgetInit : Statement Nat.bits (fun n => Prefix.initGen 0 n) :=
  prefixInit (Procedure.constant Nat.bits Nat.bits 0) (Procedure.identity Nat.bits)

private noncomputable def rectangle {cap : α → ℕ} (hc : Procedure ea Nat.bits cap) :
    Procedure ea Nat.bits (fun x => (cap x+1)*(cap x+1)) :=
  gadgetRectangle.comp hc

/-- Emit the initialization, all globally indexed transitions, and the terminal
candidate test for one original reported subtotal. -/
noncomputable def gadgetCheckerStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.checker (dir x) (label x) (bits x)) := by
  let cap := getVisitCount.comp hd
  let aux := rectangle cap
  let zero := Procedure.constant ea Nat.bits 0
  let sweep := Local.sweepStmt .gadget hd (cap.pair (aux.pair hi))
  exact seqStmt (gadgetInit.comp cap) (seqStmt sweep (Finish.localStmt zero aux cap hs))

/-- Emit one subtotal check inside its unique local flag rectangle. -/
noncomputable def gadgetRowStmt (hd : Procedure ea Typed.directory dir)
    (hi : Procedure ea Nat.bits label) (hs : Procedure ea Typed.naturals bits) :
    Statement ea (fun x => Gadget.row (dir x) (label x) (bits x)) :=
  scopedFlags (rectangle (getVisitCount.comp hd)) (gadgetCheckerStmt hd hi hs)

/-- Emit each report in the original list order, using its zero-based position
as the gadget identifier and its actual binary count wires. -/
noncomputable def subtotalGuardsStmt (hd : Procedure ea Typed.directory dir) :
    Statement ea (fun x => (dir x).subtotalGuards) := by
  let env := Procedure.first ea (prodCode Nat.bits Typed.naturals)
  let entry := Procedure.second ea (prodCode Nat.bits Typed.naturals)
  let i := (Procedure.first Nat.bits Typed.naturals).comp entry
  let wires := (Procedure.second Nat.bits Typed.naturals).comp entry
  let row := gadgetRowStmt (hd.comp env) i wires
  exact sequenceMapIdx (f := fun x i bs => Gadget.row (dir x) i bs) [] (getReports.comp hd) row

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTypedDirectorySize

/-! # Physical size of the private compiler's typed directory

Each nested list quotes its elements and contributes one empty-list tag.
The scalar transport has one count field per list. Charging those tags against
the transported fields controls the real compiler input even for empty boxes
and empty reported words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet

open ExactQuantumFactoring.BitStackProgram

private theorem list_charge {α : Type} (raw : α → List ℕ) (enc : α → List Bool) (xs : List α)
    {C W : ℕ} (hW : 0 < W) (hr : ∀ x ∈ xs, 0 < (raw x).length)
    (he : ∀ x ∈ xs, (enc x).length ≤ C*(raw x).length*W) :
    (listCode enc xs).length ≤ (2*C+2)*(fieldList raw xs).length*W := by
  induction xs with
  | nil =>
    change 1 ≤ (2*C+2)*1*W
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  | cons x xs ih =>
    have hx := he x List.mem_cons_self
    have hpos := hr x List.mem_cons_self
    have htail := ih (fun z hz => hr z (.tail _ hz)) (fun z hz => he z (.tail _ hz))
    have hlen : (fieldList raw (x::xs)).length = (raw x).length + (fieldList raw xs).length := by
      simp only [fieldList,List.flatMap_cons,List.length_cons,List.length_append,Nat.add_assoc]
    rw [listCode_length_cons,hlen,Nat.mul_add,Nat.add_mul]
    apply Nat.add_le_add _ htail
    calc 2*(enc x).length+2 ≤ 2*(C*(raw x).length*W)+2*((raw x).length*W) := by
           have h := Nat.mul_pos hpos hW
           omega
         _ = _ := by ring

private theorem typed_vector (bs : List ℕ) {U : ℕ} (h : ∀ i ∈ bs, i ≤ U) :
    (Typed.naturals bs).length ≤ 4*(vector bs).length*(U.size+1) := by
  have hh := list_charge (fun i : ℕ => [i]) Nat.bits bs (C := 1) (W := U.size+1)
    (by omega) (fun _ _ => by simp)
    (fun i hi => by simp only [List.length_singleton,Nat.size_eq_bits_len,Nat.one_mul]; have := Nat.size_le_size (h i hi); omega)
  have hv : fieldList (fun i : ℕ => [i]) bs = vector bs := by simp [fieldList,vector]
  simpa only [hv] using hh

/-- The complete typed CQF directory has length linear in its scalar count and largest
field width. Every stored factor is charged, including factors in unreferenced boxes. -/
theorem typed_directory_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.directory D).length ≤ 300*(words D p).length*(U.size+1) := by
  let W := U.size+1
  have hW : 0 < W := by dsimp [W]; omega
  have hf (f : Factor) : 0 < (factor f).length := by cases f <;> simp [factor,port,vector]
  have hr (r : Record) : 0 < (record r).length := by cases r <;> simp [record,port,vector,fieldList]
  have hbox (fs : List Factor) (hm : fs ∈ D.boxes) :
      (listCode Typed.factor fs).length ≤ 66*(fieldList factor fs).length*W :=
    list_charge factor Typed.factor fs (C := 32) hW (fun f _ => hf f)
      (fun f hf' => typed_factor_length f ((h.boxes fs hm).2 f hf'))
  have hb := list_charge (fieldList factor) (listCode Typed.factor) D.boxes (C := 66) hW
    (fun fs _ => by simp [fieldList]) hbox
  have hrec := list_charge record Typed.record D.records (C := 64) hW (fun r _ => hr r)
    (fun r hm => typed_record_length r (h.records r hm))
  have hrep := list_charge vector Typed.naturals D.reportedCounts (C := 4) hW
    (fun bs _ => by simp [vector]) (fun bs hm => typed_vector bs ((h.reports bs hm).2))
  simp only [Typed.directory,prodCode,pairBits_length,words,List.length_append,List.length_singleton]
  change _ ≤ 300*(1+_+_+_)*W
  rw [show 300*(1+(fieldList (fieldList factor) D.boxes).length+(fieldList record D.records).length+
      (fieldList vector D.reportedCounts).length)*W =
      300*W+300*((fieldList (fieldList factor) D.boxes).length*W)+300*((fieldList record D.records).length*W)+
      300*((fieldList vector D.reportedCounts).length*W) by ring]
  rw [Nat.mul_assoc] at hb hrec hrep
  omega

/-- The private-wire count precedes the directory as one canonical quoted scalar. -/
theorem typed_input_length (D : Directory) (p : ℕ) {U : ℕ} (h : RawFields D p U) :
    (Typed.input (p,D)).length ≤ 320*(words D p).length*(U.size+1) := by
  have hd := typed_directory_length D p h
  have hp := Nat.size_le_size h.privateWires
  have hw : 0 < (words D p).length := by simp [words]
  have hW := Nat.le_mul_of_pos_left (U.size+1) hw
  simp only [Typed.input,prodCode,pairBits_length,Nat.size_eq_bits_len]
  rw [Nat.mul_assoc] at hd ⊢
  omega

private theorem static_size (D : Directory) (p : ℕ) {A M U B j n C T : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (hu : U ≤ B*(n+2)^j)
    (hT : T ≤ C*(words D p).length*(U.size+1)) :
    T ≤ C*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) := by
  have h₁ := words_length_from_static D p hs hstore
  have h₂ := CellMacro.Generator.size_of_polynomial_field hu
  have hw : U.size+1 ≤ (B.size+j+1)*(n.size+1) := by
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    have := Nat.le_mul_of_pos_right B.size (by omega : 0 < n.size+1)
    omega
  calc T ≤ C*(words D p).length*(U.size+1) := hT
       _ ≤ C*((8*A+4)*(M+1)^2)*((B.size+j+1)*(n.size+1)) :=
         Nat.mul_le_mul (Nat.mul_le_mul_left C h₁) hw
       _ = _ := by ring

/-- The complete typed directory occupies quadratic local-load space times one binary-width factor. -/
theorem typed_directory_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.directory D).length ≤ 300*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_directory_length D p h)

/-- The same static scale bounds the complete typed input to the finite compiler. -/
theorem typed_input_length_static (D : Directory) (p : ℕ) {A M U B j n : ℕ}
    (hs : D.StaticBounds A M) (hstore : storedMass D ≤ A*(M+1)^2) (h : RawFields D p U)
    (hu : U ≤ B*(n+2)^j) :
    (Typed.input (p,D)).length ≤ 320*(8*A+4)*(B.size+j+1)*(M+1)^2*(n.size+1) :=
  static_size D p hs hstore hu (typed_input_length D p h)

end CellSparse.Packet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTypedBlockSize

/-! # Bit length of the resolved one-copy block directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

/-- Field widths of resolved references are inherited from the original public records
and the actual referenced private tables. A missing private table has no factors. -/
theorem resolved_fields (D : Directory) {p U : ℕ} (h : RawFields D p U) (b : BoxBlock)
    (hb : b ∈ D.blocks) : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧
      ∀ f ∈ b.factors, FactorFields f U := by
  obtain ⟨r,hr,he⟩ := List.mem_filterMap.mp hb
  cases r with
  | zero | equal | profile => contradiction
  | box id base c stride =>
    change some (⟨base,c,stride,D.boxes.getD id []⟩ : BoxBlock) = some b at he
    obtain rfl := Option.some.inj he
    obtain ⟨_,_,hbase,hc,hs⟩ := h.records (.box id base c stride) hr
    refine ⟨hbase,hc,hs,?_⟩
    intro f hf
    by_cases hi : id < D.boxes.length
    · exact (h.boxes D.boxes[id] (List.getElem_mem hi)).2 f
        (by simpa only [List.getD,List.getElem?_eq_getElem hi,Option.getD_some] using hf)
    · simp only [List.getD,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none,List.not_mem_nil] at hf

private def factorMass (fs : List Factor) := (fs.map fun f => 10000*f.staticMass).sum

private theorem factor_list_length (fs : List Factor) {U : ℕ}
    (h : ∀ f ∈ fs, FactorFields f U) :
    (listCode Typed.factor fs).length ≤ 2*(fs.length+factorMass fs)*(U.size+1)+1 := by
  induction fs with
  | nil => simp [listCode,factorMass]
  | cons f fs ih =>
    have hx := typed_factor_length_of_mass f (h f List.mem_cons_self)
    have hi := ih (fun x hx => h x (.tail _ hx))
    simp only [factorMass,List.map_cons,List.sum_cons,List.length_cons,listCode_length_cons] at hi ⊢
    nlinarith only [hx,hi,Nat.zero_le (f.staticMass*(U.size+1)),Nat.zero_le U.size]

private theorem block_entry_length (b : BoxBlock) {U : ℕ}
    (h : b.base ≤ U ∧ b.copies ≤ U ∧ b.stride ≤ U ∧ ∀ f ∈ b.factors, FactorFields f U) :
    2*(blockCode b).length+2 ≤
      8*(4+b.factors.length+factorMass b.factors)*(U.size+1) := by
  have hl := factor_list_length b.factors h.2.2.2
  have hb := Nat.size_le_size h.1
  have hc := Nat.size_le_size h.2.1
  have hs := Nat.size_le_size h.2.2.1
  simp only [blockCode,prodCode,pairBits_length,Nat.size_eq_bits_len]
  nlinarith only [hl,hb,hc,hs,Nat.zero_le (b.factors.length*(U.size+1)),
    Nat.zero_le (factorMass b.factors*(U.size+1)),Nat.zero_le U.size]

/-- Resolving repeated private references increases stored data only according to the
actual one-copy sweep mass and the widths of the original scalar fields. -/
theorem resolved_length_le (D : Directory) {p U : ℕ} (h : RawFields D p U) :
    (listCode blockCode D.blocks).length ≤ 8*D.boxMass*(U.size+1) := by
  have gen (bs : List BoxBlock) (hh : ∀ b ∈ bs, b ∈ D.blocks) :
      (listCode blockCode bs).length ≤
        8*((bs.map fun b => 4+b.factors.length+factorMass b.factors).sum+1)*(U.size+1) := by
    induction bs with
    | nil => simp [listCode]; omega
    | cons b bs ih =>
      have hi := ih (fun z hz => hh z (.tail _ hz))
      have hx := block_entry_length b (resolved_fields D h b (hh b List.mem_cons_self))
      simp only [listCode_length_cons,List.map_cons,List.sum_cons]
      nlinarith only [hi,hx]
  exact gen D.blocks (fun _ hx => hx)

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalVisitMeter

/-! # Preparing a resolved box with its original global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0206 (sum_length)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0221 (weights_le)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

/-- Physical size of the prepared sweep parameters and its compact directory. -/
def sweepSpan (x : SweepInput) := (paramsCode x.1).length+blockSpan x.2

/-- The additional input of a particular indexed visit contains one ordinal and block. -/
def visitSpan (x : SweepInput × ℕ × BoxBlock) :=
  sweepSpan x.1+x.2.1.bits.length+(blockCode x.2.2).length

/-- The actual local packet used by the indexed visit. -/
def visit (x : SweepInput) (i : ℕ) (b : BoxBlock) : BlockArg :=
  (x.1,((x.2.blocks.take i).map fun z => z.copies*z.factors.length).sum,b)

private theorem visit_code_size (x : SweepInput × ℕ × BoxBlock) :
    (visitCode x).length+1 ≤ 8*(visitSpan x+1) := by
  have hd : (Typed.directory x.1.2).length ≤ blockSpan x.1.2 := Nat.le_add_right ..
  change (prodCode (prodCode paramsCode Typed.directory) (prodCode Nat.bits blockCode) x).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visitSpan,sweepSpan]
  omega

/-- The binary starting ordinal has length bounded by the encoded list of compact
block multiplicities, including when a block's repeat count is extremely large. -/
theorem start_bits_le (D : Directory) (i : ℕ) :
    ((D.blocks.take i).map fun b : BoxBlock => b.copies*b.factors.length).sum.bits.length ≤ blockSpan D := by
  let ws := D.blocks.map fun b => b.copies*b.factors.length
  have h := sum_length (ws.take i) 0
  have hc := (listCode_length_take_le Nat.bits i ws).trans (weights_le D.blocks)
  rw [List.map_take]
  change (ws.take i).sum.bits.length ≤ blockSpan D
  change ((ws.take i).sum+0).bits.length ≤ (listCode Nat.bits (ws.take i)).length+0 at h
  simp only [blockSpan,Nat.add_zero] at h ⊢
  omega

/-- The visited local argument contains no copy of the full private directory. -/
theorem visit_arg_size (x : SweepInput) (i : ℕ) (b : BoxBlock) (hb : b ∈ x.2.blocks) :
    (blockArgCode (visit x i b)).length+1 ≤ 5*(sweepSpan x+1) := by
  have h := start_bits_le x.2 i
  have hh := code_le_of_mem blockCode hb
  have hw : (listCode blockCode x.2.blocks).length ≤ blockSpan x.2 := Nat.le_add_left ..
  change (prodCode paramsCode (prodCode Nat.bits blockCode) (visit x i b)).length+1 ≤ _
  rw [prodCode,pairBits_length,prodCode,pairBits_length]
  simp only [visit,sweepSpan]
  omega

/-- Project the sweep directory once and recover the resolved one-copy list. -/
theorem measured_sweepBlocks : Procedure.Measured sweepSpan 30
    (getBlocks.comp (Procedure.second paramsCode Typed.directory)) id := by
  apply Procedure.Measured.comp
  · apply Procedure.Measured.of_degree _ 30 (by decide) _ _ (by cqf_degree) (H:=3)
    intro x
    simp only [id_eq,prodCode,pairBits_length,sweepSpan,blockSpan]
    omega
  · apply Procedure.Measured.reparam measured_getBlocks _ (H:=1)
    simp [sweepSpan]

/-- The physical subroutine computing the globally correct block start costs at most
degree thirty in the true directory, sweep parameters, block and index. -/
theorem measured_visitPacket : Procedure.Measured visitSpan 30 visitPacket id := by
  let owner := Procedure.first sweepCode (prodCode Nat.bits blockCode)
  let item := Procedure.second sweepCode (prodCode Nat.bits blockCode)
  let p := (Procedure.first paramsCode Typed.directory).comp owner
  let d := (Procedure.second paramsCode Typed.directory).comp owner
  let i := (Procedure.first Nat.bits blockCode).comp item
  let b := (Procedure.second Nat.bits blockCode).comp item
  have hp : Procedure.Measured visitSpan 30 p id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hd : Procedure.Measured visitSpan 30 d id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hi : Procedure.Measured visitSpan 30 i id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  have hb : Procedure.Measured visitSpan 30 b id :=
    Procedure.Measured.of_degree _ _ (by decide) _ _ (by cqf_degree) (H:=8) visit_code_size
  unfold visitPacket
  apply Procedure.Measured.pair _ _ _ hp
  apply Procedure.Measured.pair _ _ _ _ hb
  apply Procedure.Measured.comp _ _ _ (Procedure.Measured.pair _ _ _ hd hi)
  apply Procedure.Measured.reparam measured_getBlockStart _ (H:=1)
  intro x
  simp only [visitSpan,sweepSpan,Nat.one_mul,id_eq,Function.comp_apply]
  omega

/-- An actual visit to an indexed block fits the entire sweep size within a fixed factor. -/
theorem visitSpan_le (x : SweepInput) (i : Fin x.2.blocks.length) :
    visitSpan (x,i.val,x.2.blocks[i])+1 ≤ 3*(sweepSpan x+1) := by
  have hi : i.val.bits.length ≤ i.val := by
    rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr Nat.lt_two_pow_self
  have hn := list_length_le_code blockCode x.2.blocks
  have hb := code_le_of_mem blockCode (List.getElem_mem i.isLt)
  change (blockCode x.2.blocks[i]).length ≤ _ at hb
  have hh := i.isLt
  simp only [visitSpan,sweepSpan,blockSpan]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLocalPrepareCost

/-! # Actual cost of preparing a block and extracting its short per-factor packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit.Local

open ExactQuantumFactoring.BitStackProgram

/-- Computing the factor-list length is the only counting operation in block preparation.
The concrete projection, pairing, and length programs have a fourth-degree clock here. -/
theorem prepareBlock_measured : Procedure.Measured (fun x => (blockArgCode x).length) 4 prepareBlock id :=
  Procedure.Measured.of_degree _ 4 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Projecting a single precomputed header and a single table is a linear cost, independent
of the subsequent local table-printing time. -/
theorem itemPacket_measured :
    Procedure.Measured (fun x => (prodCode blockDataCode (prodCode Nat.bits Typed.factor) x).length) 1 itemPacket id :=
  Procedure.Measured.of_degree _ 1 (by decide) _ _ (by cqf_degree) (H := 1) (by simp)

/-- Materializing the block header retains one copy of the factor list. The binary factor
count consumes at most the length of that list's encoding. -/
theorem prepare_length (b : BlockArg) :
    (blockDataCode (prepare b)).length+1 ≤ 8*((blockArgCode b).length+1) := by
  have h : b.2.2.factors.length.bits.length ≤ b.2.2.factors.length := by
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr Nat.lt_two_pow_self
  have count := h.trans (list_length_le_code Typed.factor b.2.2.factors)
  simp only [blockDataCode,blockArgCode,prepare,fieldsCode,blockCode,prodCode,pairBits_length]
  omega

end CellSparse.Packet.Emit.Local

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeometryAdviceAllocatedInput

/-! # Geometry operands in the actual extended-frame initialization image -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace GeometryAdvice.Allocation

open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding

variable {w u o b : ℕ}

/-- Initializing the extended frame preserves all seven core broadcast fields. -/
theorem broadcast_installed (m : Memory w) (pub : Arg → Word w) (fs : Fin 81 → Word w)
    (f : BroadcastFrame) (frame : f.At (readings pub) (readings m)) :
    f.At (readings pub) (readings (ExtendedFrame.installed m (pub 0).val fs)) := by
  have field (i : ℕ) (hi : i < 31) : frameField (readings pub)
      (readings (ExtendedFrame.installed m (pub 0).val fs)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (ExtendedFrame.installed_outside m _ fs _ (Or.inl (Nat.add_lt_add_left hi _)))
  simpa only [BroadcastFrame.At,field 0 (by decide),field 1 (by decide),field 2 (by decide),
    field 3 (by decide),field 4 (by decide),field 5 (by decide),field 25 (by decide)] using frame

/-- Placing the advised packet in physical processor literals and installing the fixed
extended frame produces the entire input to the placement circuit. All valuation, packed
descriptor, gather, and output banks can contain arbitrary scratch on entry. -/
theorem physicalInput (pub : Arg → Word w) (m : Memory w) (old : Fin 81 → Word w)
    (fresh off ell : ℕ) (f : BroadcastFrame) (L : Pins.Layout) (P : Pins.ProcessorFields L)
    (src : Fin u → ℕ) (t : Table (Fin u ⊕ Fin 0) o b) (x : Fin u → Bool)
    (dims : L.processors = f.processors ∧ L.literal = f.literal ∧ L.stride = f.stride)
    (frame : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (srcBefore : ∀ i, src i < fresh)
    (srcClear : ∀ i, src i < (pub 0).val+31 ∨ (pub 0).val+112 ≤ src i)
    (source : ∀ i, m (src i) = wordBit w (x i))
    (ho : off < 2^w) (he : ell < 2^w) (room : stop fresh u t.size o b w < 2^w) :
    let a := stripe fresh u t.size o b off ell
    let start := packed fresh u t.size o b w
    let l := output fresh u t.size o b w
    let fs := fields old fresh u t.size o b off ell
    let pins := a.install P (serialized (packet (w := w) fresh start t src))
    pins.ContainsInput m →
      PhysicalInput pub (ExtendedFrame.installed m (pub 0).val fs) f a L P l fresh start src t x := by
  intro a start l fs pins h
  obtain ⟨st,hpack,hoFrame⟩ := installed m pub old fresh u t.size o b off ell ho he room
  refine ⟨dims,?_,broadcast_installed m pub fs f frame,st,rfl,hpack,hoFrame,?_,?_⟩
  · intro j hj
    change j < pins.header.length at hj
    rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2] at hj
    exact (ExtendedFrame.installed_outside m _ fs _ (Or.inl (by have := fit.input; omega))).trans
      (h j (by rw [Pins.ProcessorFields.header_length,dims.1,dims.2.2]; exact hj))
  · intro i
    exact (ExtendedFrame.installed_outside m _ fs _ (srcClear i)).trans (source i)
  · intro i
    left
    change src i < dense fresh u t.size o b
    unfold dense dest temp
    have := srcBefore i
    omega

end GeometryAdvice.Allocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSegmentBudget

/-!
# Sparse work bound for the public endpoint join and geometric reader

Each of the two endpoint requests per cable is paid for once. The normalized
point tag is a fixed catalog field, the quaternion tile words are linear in
the depth, and optional public payloads may add polynomially many address
bits. The gate bound stays linear in the padded site and cable capacities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicSegments

open Cover Cover.AddressCircuit Epoch Catalog PublicPopulation TeamScales Filter
open scoped Classical

/-- Exact number of wires holding a public catalogued position. -/
theorem card_fieldBit (T I : Type*) [Fintype T] [Fintype I] (l : ℕ) :
    Fintype.card (FieldBit T I l) = Fintype.card T + 90*Fintype.card I*(l+1) := by
  simp [FieldBit,StackFrame.Slots,AddressCircuit.width]
  ring

/-- The endpoint join and tag reader use linear work in the number of stored
rows up to a polynomial in the binary-field widths and congruence depth. -/
theorem readCost_polylog (A a T : ℕ) :
    ∃ C e : ℕ, ∀ V E k l data L : ℕ, 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(l+1)^a+2*T+3)) ≤
        (V+E+1)*C*L^e := by
  refine ⟨600+A+2*T+4,max 3 a,?_⟩
  intro V E k l data L hL hdepth hword
  let N := V+E+1
  let p := max 3 a
  have lanes : V+2*E+1 ≤ 2*N := by dsimp [N]; omega
  have eN : E ≤ N := by dsimp [N]; omega
  have oneN : 1 ≤ N := by dsimp [N]; omega
  have one : 1 ≤ L^p := Nat.one_le_pow _ _ hL
  have hsort := Nat.mul_le_mul (Nat.mul_le_mul_left 300 lanes)
    ((Nat.pow_le_pow_left hword 3).trans (Nat.pow_le_pow_right hL (le_max_left 3 a)))
  have hrow := Nat.mul_le_mul eN (Nat.mul_le_mul_left A
    ((Nat.pow_le_pow_left hdepth a).trans (Nat.pow_le_pow_right hL (le_max_right 3 a))))
  have hpad : E*(2*T+3) ≤ N*(2*T+3)*L^p :=
    (Nat.mul_le_mul_right _ eN).trans (Nat.le_mul_of_pos_right _ one)
  have hone : 1 ≤ N*L^p := Nat.mul_pos oneN one
  change _ ≤ N*(600+A+2*T+4)*L^p
  nlinarith only [hsort,hrow,hpad,hone]

/-- The moved-row emission and full allocator histogram fit the same linear
row-volume bound as the public join. The sort term includes one query for
each legal tile and each relative bin. -/
theorem histogramCost_polylog (A a C c H b T bins : ℕ) :
    ∃ F e : ℕ, ∀ V E k d deep data tiles key w L : ℕ, 1 ≤ L → deep+1 ≤ L → d+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+data+1 ≤ L →
      let v := E+tiles*bins
      let r := Nat.clog 2 bins
      Nat.clog 2 v+(r+key)+w+1 ≤ L →
      (300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+k+data+1)^3 + (1+E*(A*(deep+1)^a+2*T+3))) +
        ((1+E*(H*(d+1)^b)) + (1+E*(C*(d+1)^c) +
          (E*r*(2*bins+1)+2*(v+1)*laneCost (Nat.clog 2 v) (r+key) w))) ≤ (V+E+tiles+1)*F*L^e := by
  obtain ⟨F,e,read⟩ := readCost_polylog A a T
  let r := Nat.clog 2 bins
  let p := max (max e 3) (max b c)
  refine ⟨F+2+H+C+r*(2*bins+1)+400*(bins+1),p,?_⟩
  intro V E k d deep data tiles key w L hL hdeep hd hr v _ hw
  let N := V+E+tiles+1
  have en : E ≤ N := by dsimp [N]; omega
  have hbase : V+E+1 ≤ N := by dsimp [N]; omega
  have hn : 1 ≤ N := by dsimp [N]; omega
  have h1 := Nat.one_le_pow p L hL
  have hOne : 1 ≤ N*L^p := Nat.mul_pos hn h1
  have hpow (u : ℕ) (hu : u ≤ p) := Nat.pow_le_pow_right hL hu
  have hread := (read V E k deep data L hL hdeep hr).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_right F hbase) (hpow e (by dsimp [p]; omega)))
  have row (Q u : ℕ) (hu : u ≤ p) : E*(Q*(d+1)^u) ≤ N*Q*L^p := by
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul en (Nat.mul_le_mul_left Q ((Nat.pow_le_pow_left hd u).trans (hpow u hu)))
  have hH := row H b (by dsimp [p]; omega)
  have hC := row C c (by dsimp [p]; omega)
  have ht : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))*L^p :=
    (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_right _ en : E*r*(2*bins+1) ≤ N*(r*(2*bins+1))).trans
      (Nat.le_mul_of_pos_right _ h1)
  have vv : v+1 ≤ N*(bins+1) := by dsimp [v,N]; nlinarith
  have lc := (laneCost_le (Nat.clog 2 v) (r+key) w).trans
    (Nat.mul_le_mul_left 200 ((Nat.pow_le_pow_left hw 3).trans (hpow 3 (by dsimp [p]; omega))))
  have hs := Nat.mul_le_mul (Nat.mul_le_mul_left 2 vv) lc
  change _ ≤ N*(F+2+H+C+r*(2*bins+1)+400*(bins+1))*L^p
  nlinarith only [hread,hH,hC,ht,hs,hOne]

variable {D q : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)
variable (enum : Fin q ≃ Cube D)

/-- A common threshold and work polynomial apply at every one of a finite
family of stages, even when the catalogs are recursively prepared. -/
theorem finite_reconstruction_cost {J : Type*} [Fintype J] (S : J → Finset (HyperbolicHost (Cube D)))
    (B : ∀ j, PreparedBins D (S j) h η) :
    ∃ cut C e : ℕ, ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data]
      (V E k w L : ℕ), V ≤ 2^k → 1 ≤ L → l+1 ≤ L →
      Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ L →
      ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
      ∃ g, g.size ≤ (V+E+1)*C*L^e ∧ Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g := by
  choose cut A a g using fun j => reconstruct_frames (B j) enum
  choose C e cost using fun j => readCost_polylog (A j) (a j) (Fintype.card (B j).types)
  refine ⟨Finset.univ.sup cut,Finset.univ.sup C,Finset.univ.sup e,?_⟩
  intro j l hl hcut Data inst V E k w L fit hL hd hw field
  obtain ⟨f,hf,sem⟩ := g j l hl ((Finset.le_sup (Finset.mem_univ j)).trans hcut) Data V E k w fit field
  exact ⟨f,hf.trans ((cost j V E k l (Fintype.card Data) L hL hd hw).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Finset.le_sup (Finset.mem_univ j)))
      (Nat.pow_le_pow_right hL (Finset.le_sup (Finset.mem_univ j))))),sem⟩

/-- The actual circuit fits the public reconstruction exponent over all teams
and epochs, under the sparse row caps and binary field widths. -/
theorem eventually_reconstruction_work {J : Type*} [Fintype J]
    (S : J → Finset (HyperbolicHost (Cube D))) (B : ∀ j, PreparedBins D (S j) h η)
    {α τ growth : ℝ} {fan : ℕ} (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100)
    (hfan : 1 ≤ fan) (hteams : τ*Real.logb 2 fan ≤ α) (hg : 1 ≤ growth)
    (hsmall : τ*Real.logb 2 growth ≤ α/10) (u : ℕ) :
    ∃ cut : ℕ, ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ Z : ℕ,
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ j l (hl : 0 < l), cut ≤ l → ∀ (Data : Type*) [Fintype Data] (V E k w : ℕ),
        V ≤ 2^k → (V+E+1 : ℝ) ≤ A*(r*(n : ℝ)^(9/10 : ℝ))*(growth^epochs τ n * width n α) →
        l+1 ≤ Z*logWidth r n^u → Nat.clog 2 (V+2*E)+k+Fintype.card Data+1 ≤ Z*logWidth r n^u →
        ∀ field : FieldBit (↥(S j)) (Cube D) l → Data,
          ∃ g, Reconstructs (B j) enum hl field (V := V) (E := E) (k := k) (w := w) g ∧
            (epochs τ n : ℝ)*teams α τ fan n*g.size < r*(n : ℝ)^(93/100 : ℝ) := by
  obtain ⟨cut,C,e,frames⟩ := finite_reconstruction_cost enum S B
  obtain ⟨ω,hω,resources⟩ := Packing.eventually_sparse_resources hα hτ hτ' hfan hteams hg hsmall (u*e)
  refine ⟨cut,ω,hω,?_⟩
  intro A hA Z
  filter_upwards [resources 1 (by norm_num),resources (A*C*(Z:ℝ)^e) (by positivity)] with n hlocal htotal
  intro r hr hmax j l hl hcut Data inst V E k w fit hcap hd hw field
  let L := Z*logWidth r n^u
  obtain ⟨f,hs,sem⟩ := frames j l hl hcut Data V E k w L fit (by dsimp [L]; omega) hd hw field
  refine ⟨f,sem,?_⟩
  have hrw := (hlocal r hr hmax).2.1
  simp only [one_mul] at hrw
  have hvol : growth^epochs τ n*(width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    hrw.trans (Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) _))
  have hsz : (f.size : ℝ) ≤ (V+E+1 : ℝ)*C*((Z : ℝ)*(logWidth r n : ℝ)^u)^e := by
    exact_mod_cast hs
  calc
    _ ≤ (epochs τ n : ℝ)*teams α τ fan n*((A*(r*(n : ℝ)^(9/10 : ℝ))*(n : ℝ)^(1/100 : ℝ))*C*
        ((Z : ℝ)*(logWidth r n : ℝ)^u)^e) := by
      have cap := hcap.trans (mul_le_mul_of_nonneg_left hvol (by positivity))
      gcongr
      exact hsz.trans (by gcongr)
    _ = (A*C*(Z : ℝ)^e)*(epochs τ n : ℝ)*teams α τ fan n*(r*(n : ℝ)^(9/10 : ℝ))*
        (n : ℝ)^(1/100 : ℝ)*(logWidth r n : ℝ)^(u*e) := by rw [mul_pow,←pow_mul]; ring
    _ < _ := (htotal r hr hmax).2.2

end Shortening.PublicSegments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOwnedProduct

/-! # The full native evaluation sum in terms of owned sparse cells

Each fresh substituted index gives one initial pin preparation. Every subsequent
successful argument preparation determines the true cell directory in memory.
Its signed contribution is the owned sparse product times the checked tally
and matrix-entry continuation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CellDispatch CompactMachine CellMacro.Generator Pins
open scoped BigOperators Classical

variable {w d h n : ℕ}

/-- Actual sparse inputs for the private directory after argument materialization.
Each owned burst contains the canonical serialized statement and meets its two clocks. -/
structure PreparedCells (d h n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- Local sparse statement and boundary bits per physical row. -/
  cell : ℕ → CellInput
  /-- The burst's end address fits in the machine address space. -/
  span : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+1)).val+(m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ 2^w
  /-- The burst fits the team's square-root allowance. -/
  cap : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    (m ((CellDispatch.Frame.ofMemory pub m).address i+2)).val ≤ TeamScales.width n (1/2)
  /-- The actual words fetched by each owned call decode to the stated local sparse input. -/
  words : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    TeamRAM.previous m ((CellDispatch.Frame.ofMemory pub m).burst m i) = CompactFrame.pack w (serialized d (cell i).stmt)
  /-- The compiled cell statement fits the fixed generator's stack depth. -/
  depth : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    ((cell i).directory.program (cell i).privateWires).FitsDepth d h
  /-- The complete private tape generator and validator fit the allowed private steps. -/
  clock : ∀ i < (CellDispatch.Frame.ofMemory pub m).count,
    (m ((CellDispatch.Frame.ofMemory pub m).address i)).val = (CellDispatch.Frame.ofMemory pub m).team →
    2*(cell i).allowance w d ≤ n^25

/-- Integer product of the actual sparse directories' private signed sums on this team. -/
noncomputable def PreparedCells.product {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) : ℤ :=
  let f := CellDispatch.Frame.ofMemory pub m
  ((f.ownedRows m 0 f.count).map (fun i => (C.cell i).weight)).prod

/-- The finite private native outcomes on the prepared physical argument banks have
the same signed sum as their exact sparse cell product. -/
theorem PreparedCells.histories {pub : Arg → Word w} {m : Memory w} (C : PreparedCells d h n pub m) (hw : 0 < w) :
    (∑ es ∈ (CellDispatch.Frame.ofMemory pub m).histories pub m (choices (generate d h) n), pathWeight es) = C.product :=
  sparse_directory_sum pub C.cell hw C.span C.cap C.words C.depth C.clock

variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (d h n : ℕ) (epochs groups arguments occurrences : Code)

local notation "mac" => install (generate d h) n routines

/-- Exact end-to-end evaluation-branch sum. The local clocks and addressing hypotheses
concern the physical cell inputs, and no assertion about the final polynomial is needed. -/
theorem evaluate_owned_product {k : ℕ} (pins : (Fin k → Bool) ≃ Pins.Return pub mac s m)
    (hd : occurrences.deterministic = true) (hw : 0 < w) (hf : (pub 0).val+15 < 2^w)
    (room : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2),
      let f := CellDispatch.Frame.ofMemory pub p.val.2.2
      f.base+3*f.count ≤ 2^w)
    (C : ∀ (b : Fin k → Bool) (p : Returns (prepareExpansion epochs groups arguments) pub mac
      (pins b).val.2.1 (pins b).val.2.2), PreparedCells d h n pub p.val.2.2)
    [Fintype (Returns (evaluate epochs groups arguments occurrences) pub mac s m)]
    [∀ b : Fin k → Bool, Fintype (Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ b : Fin k → Bool, Fintype (Returns (expansionBody epochs groups arguments occurrences) pub mac (pins b).val.2.1 (pins b).val.2.2)]
    [∀ (b : Fin k → Bool) (z : Returns (expansionBody epochs groups arguments occurrences) pub mac
      (pins b).val.2.1 (pins b).val.2.2), Fintype (Returns leadEntry pub mac z.val.2.1 z.val.2.2)] :
    (∑ z : Returns (evaluate epochs groups arguments occurrences) pub mac s m, pathWeight z.val.1) =
    ∑ b : Fin k → Bool, ∑ p : Returns (prepareExpansion epochs groups arguments) pub mac (pins b).val.2.1 (pins b).val.2.2,
      pathWeight p.val.1 * ((C b p).product * tallyValue pub mac
        (cellBank pub mac p.val.2.1 p.val.2.2) p.val.2.2 occurrences hd) := by
  rw [evaluate_sum pub mac epochs groups arguments occurrences s m pins]
  apply Finset.sum_congr rfl
  intro b _
  rw [expansion_signed_sum pub mac _ _ epochs groups arguments occurrences hd (choices (generate d h) n)
    (mem_choices (generate d h) n routines) hf (room b)]
  apply Finset.sum_congr rfl
  intro p _
  dsimp only
  rw [(C b p).histories hw]

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
