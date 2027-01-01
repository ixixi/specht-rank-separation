module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0434B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0421B
public import OAI.Computability.BorderVNP.PlaneProof.S0282

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedReportFrame

/-! # Installing and consuming the concrete report and lookup pointer fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyAllocation

open VPVNP.BurstRAM RoutingISA DiagonalTallyCellReports

/-- The genuine owned-cell scanner layout for the two scratch partitions. -/
def reportLayout (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr : ℕ) : ReportLayout :=
  ⟨frame,control,pre.six,pre.bundleTable,h,post.bound.gadgets,post.bound.countWidth,H,body,zeroAddr,
    pre.tailWidths,pre.supplement,pre.bound.supplementStride,pre.counters⟩

/-- The initial scan always writes to the first free words of the three reserved report banks. -/
def AfterTasks.reportCursor (a : AfterTasks) : ReportCursor := ⟨a.packed,a.descriptors,a.refs,0⟩

/-- The report program reads exactly the concrete control values installed from length-only
parameters and the genuine owned count emitted by the independent header scan. -/
theorem report_seed (pre : BeforeTasks) (post : AfterTasks) (frame control h H body zeroAddr owned : ℕ)
    (m previous : ℕ → ℕ)
    (p92 : m (frame+92)=control) (p90 : m (frame+90)=owned) (p95 : m (frame+95)=h)
    (p81 : m (frame+81)=zeroAddr) (p44 : m (frame+44)=post.frameFields previous 44)
    (ctl : ∀ i < 28, m (control+i)=post.controls H body (pre.controls previous) i) :
    (reportLayout pre post frame control h H body zeroAddr).seed post.reportCursor owned m :=
  ⟨p92,p90,p95,p81,p44,ctl 17 (by decide),ctl 19 (by decide),ctl 22 (by decide),
    ctl 23 (by decide),ctl 24 (by decide),ctl 25 (by decide),ctl 26 (by decide),ctl 27 (by decide)⟩

/-- Reconstruct the concrete lookup frame from the initialized dynamic pointers and the
earlier producer's true owned count and triples base. The static finite tables and literal
words have the same addresses across all processor inputs. -/
theorem AfterTasks.packet_resident (a : AfterTasks) (pub : Arg → ℕ) (m previous : ℕ → ℕ)
    (count triples recipes zeroAddr oneAddr vertices : ℕ)
    (p46 : m (pub 0+46)=count) (p78 : m (pub 0+78)=triples) (p79 : m (pub 0+79)=recipes)
    (p80 : m (pub 0+80)=a.frameFields previous 80) (p45 : m (pub 0+45)=a.frameFields previous 45)
    (p81 : m (pub 0+81)=zeroAddr) (p82 : m (pub 0+82)=oneAddr)
    (p83 : m (pub 0+83)=a.bound.cubeWidth) (p84 : m (pub 0+84)=vertices) :
    (a.packetFrame count triples recipes zeroAddr oneAddr vertices).resident pub m :=
  ⟨p46,p78,p79,p80,p45,p81,p82,p83,p84⟩

/-- The right-aligned subtotal start installed in frame 34 is the exact endpoint needed by the
count-dependent native aligner, including counts strictly below the length ceiling. -/
theorem AfterTasks.aligned_seed {w : ℕ} (a : AfterTasks) (pub : Arg → Word w) (m : Memory w)
    (raw dim teams team width count : ℕ) (hc : count ≤ a.bound.operands)
    (p33 : (m ((pub 0).val+33)).val=dim) (p34 : (m ((pub 0).val+34)).val=a.localBase)
    (p35 : (m ((pub 0).val+35)).val=count) (p36 : (m ((pub 0).val+36)).val=raw)
    (p38 : (m ((pub 0).val+38)).val=teams) (p39 : (m ((pub 0).val+39)).val=team)
    (p40 : (m ((pub 0).val+40)).val=width) (p44 : (m ((pub 0).val+44)).val=a.descriptors)
    (p101 : (m ((pub 0).val+101)).val=w) :
    (a.arenaFor count raw dim teams team width).alignedSeed pub m a.descriptors := by
  have bound : 2*count ≤ a.localBase := by unfold localBase; omega
  refine ⟨p33,?_,p35,p36,p38,p39,p40,p44,p101⟩
  change (m ((pub 0).val+34)).val=a.localBase-2*count+2*count
  rwa [Nat.sub_add_cancel bound]

end DiagonalTallyAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteScheduledWriters

/-! # The two descriptor writers reached by the actual signed schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open BorderVNP.Cube RoutingISA.Transmission VPVNP.BurstRAM

/-- The native schedule preceding the two transmission writers, through the installation of the pair directory. -/
def beforeWriters (n bits : ℕ) : List Code := [LabelIndex.directoryProgram, NativeIntervals.prepare, CubePowers.install,
  CubeHeaderInstall.install n bits, HeaderDecode.program, CubeLengths.minimum, GroupWeights.checkedSchedule,
  CellBanks.install, PairDirectory.directory]

variable {w n bits : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- A decomposition of the actual signed schedule at the two writer entry states. -/
structure WriterHistory (n bits : ℕ) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (es : List (TeamRAM.Event w)) (t : Bank w) (mt : Memory w) where
  /-- Registers on entering the data-demand writer. -/
  dataRegs : Bank w
  /-- RAM after installation of the receiving-cell and label-pair directories. -/
  dataInput : Memory w
  /-- Registers after publishing the data prefix. -/
  sharedRegs : Bank w
  /-- RAM containing the seven-word data records before appending shared rows. -/
  sharedInput : Memory w
  /-- Events through the final pair-directory installation. -/
  prefixTrace : List (TeamRAM.Event w)
  /-- Events that lower and publish the data-demand prefix. -/
  dataTrace : List (TeamRAM.Event w)
  /-- Events that append the strict-pair records and publish the total count. -/
  sharedTrace : List (TeamRAM.Event w)
  prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m prefixTrace dataRegs dataInput
  dataRun : Runs pub mac DataWriter.program dataRegs dataInput dataTrace sharedRegs sharedInput
  sharedRun : Runs pub mac SharedRows.program sharedRegs sharedInput sharedTrace t mt
  chronological : es = prefixTrace ++ (dataTrace ++ sharedTrace)

/-- Any real return of the entire scheduling program decomposes at these actual boundaries. -/
theorem scheduleGroups_writerHistory (run : Runs pub mac (scheduleGroups n bits) r m es t mt) :
    Nonempty (WriterHistory n bits pub mac r m es t mt) := by
  change Runs pub mac (.block ((beforeWriters n bits) ++ [DataWriter.program,SharedRows.program])) r m es t mt at run
  obtain ⟨u,mu,fs,gs,et,prefixRun,tail⟩ := Runs.seq_iff.mp
    ((Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mp run)
  obtain ⟨v,mv,ds,ss,ts,dataRun,sharedRun⟩ := Runs.seq_iff.mp tail
  exact ⟨⟨u,mu,v,mv,fs,ds,ss,prefixRun,dataRun,sharedRun,ts ▸ et⟩⟩

/-- Conversely these native returns give the return of the entire public schedule with its exact trace. -/
theorem WriterHistory.runs (H : WriterHistory n bits pub mac r m es t mt) : Runs pub mac (scheduleGroups n bits) r m es t mt := by
  rw [H.chronological]
  apply (Runs.block_append_iff (List.cons_ne_nil _ _ : beforeWriters n bits ≠ []) (by decide : [DataWriter.program,SharedRows.program] ≠ [])).mpr
  exact H.prefixRun.seq (H.dataRun.seq H.sharedRun)

/-- The native data compiler's address and width constraints on its genuine input image. -/
structure DataReady (pub : Arg → Word w) (m : Memory w) : Prop where
  frame : (pub 0).val+72 < 2^w
  teams : 0 < (DataWriter.layout (readings pub) (readings m)).pins.teams
  stride : (DataWriter.layout (readings pub) (readings m)).pins.stride < 2^w
  output : let d := DataWriter.layout (readings pub) (readings m)
           d.output+d.count*7 < 2^w
  separate : DataWriter.Separate (DataWriter.layout (readings pub) (readings m)) (readings m)
  rows : let d := DataWriter.layout (readings pub) (readings m)
         ∀ i < d.count, DataWriter.RowFits w d (readings m) i

/-- The actual compiler return is the complete seven-word record prefix, plus its published row count. -/
theorem WriterHistory.dataImage (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput) :
    H.sharedInput = DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput := by
  obtain ⟨_,_,run,_⟩ := DataWriter.program_runs pub mac H.dataRegs H.dataInput ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  exact (H.dataRun.unique_of_deterministic (by decide) run).2.2

/-- The real completed schedule contains the shared suffix written directly after the populated data prefix. -/
theorem WriterHistory.emitted (H : WriterHistory n bits pub mac r m es t mt) (ok : DataReady pub H.dataInput)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput))) :
    g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings H.dataInput)) pub H.dataInput)) (readings mt) := by
  have eqn := H.dataImage ok
  rw [← eqn] at fit fields ⊢
  exact (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fit base fields).asTest (by decide)).sound H.sharedRun).2

/-- The matching forward construction. The inputs are measured at the real return of the prefix;
both descriptor writers then run with no additional choices. -/
theorem scheduleGroups_complete_writers {u : Bank w} {mu : Memory w} {ps : List (TeamRAM.Event w)}
    (prefixRun : Runs pub mac (.block (beforeWriters n bits)) r m ps u mu) (ok : DataReady pub mu)
    (g : SharedRows.Layout) (base : (pub 0).val = g.frame)
    (fit : g.Fits w (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)))
    (fields : g.Fields (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu))) :
    ∃ es t mt, Runs pub mac (scheduleGroups n bits) r m es t mt ∧
      g.Emitted (readings (DataWriter.publish (DataWriter.layout (readings pub) (readings mu)) pub mu)) (readings mt) := by
  obtain ⟨ds,v,rd,_⟩ := DataWriter.program_runs pub mac u mu ok.frame ok.teams ok.stride ok.output ok.separate ok.rows
  obtain ⟨ss,t,mt,rs,_,image⟩ := SharedRows.run_program pub mac g v _ fit base fields
  exact ⟨_,t,mt,(WriterHistory.mk u mu v _ ps ds ss prefixRun rd rs rfl).runs,image⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteProfileControls

/-! # Secondary cell-bank controls in the published demand directory

The geometry circuit emits the control vector past its original and live placement
tables. The private slot writer touches only earlier counters and slots. Compaction
writes into the demand workspace reserved before the geometry output. Thus the
bank and stride read through frame 92 are the selected task arena's actual words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM VerifierNetwork RoutingISA GeometryFrameEncoding DiagonalResidueRAM ParseBatchSort
open Packing Packing.RoutingOutputs Diagonal.ExternalSew.FieldExport

variable {W frame origin edges cells entries desc gap live next : ℕ} {before placed : Memory W}

/-- Every addressed secondary control survives private-slot assignment and publication
of the positive-width directory in its reserved interval before the geometry output. -/
theorem directoryPublished_control (rows : List Directory.Row)
    (place : (privateLayout frame origin edges cells entries desc gap).Image (readings before) entries (readings placed))
    (lower : frame+112 ≤ next) (room : next+7*rows.length ≤ origin) (j : ℕ) :
    let c := controlsBase origin edges cells entries live+j
    Directory.ISA.publish placed frame next rows c = before c := by
  intro c
  have large : origin ≤ c := by dsimp [c,controlsBase,bases]; omega
  rw [CableTriples.published_outside placed frame next rows c (by omega) (Or.inr (by omega))]
  apply Fin.ext
  apply place.outside
  · intro j' hj
    dsimp [c,controlsBase,privateLayout,bases]
    omega
  · right
    dsimp [c,controlsBase,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
    omega

/-- The original indirect pointer and every physical control word at the actual
pre-schedule memory, including both cell-bank controls. -/
theorem directoryPublished_controls (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (values : Fin 28 → ℕ) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (words : ∀ j : Fin 28, readings before (controlsBase origin edges cells D.entries (D.teams*D.sites)+j.val) = values j) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) ∧
      ∀ j : Fin 28, mem (mem (frame+92)+j.val) = values j := by
  intro mem
  have p := (congrArg Fin.val (directoryPublished_low (D.directory pp lp) place (by omega : next ≤ origin)
    (frame+92) (by omega) (by omega))).trans pointer
  change mem (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites) at p
  refine ⟨p,fun j => ?_⟩
  rw [p]
  have size := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  exact (congrArg Fin.val (directoryPublished_control (live := D.teams*D.sites) (D.directory pp lp) place lower
    (by omega) j.val)).trans (words j)

/-- The selected task allocator supplies the actual finite words referenced by the
geometry control emitter. -/
noncomputable def taskControlVector (task : SignedTaskArena.Layout) (bits : ℕ)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^bits) (i : Fin 28) : Fin (2^bits) :=
  ⟨task.controls i.val,fits i⟩

/-- With the real geometry evaluator's terminal words, the published directory exposes
frame 92 and its two cell-bank operands at their original physical addresses. -/
theorem profile_cellBank_controls {S Z : Type*} [Fintype S] [Fintype Z] {s n d k b o : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (task : SignedTaskArena.Layout)
    (fits : ∀ i : Fin 28, task.controls i.val < 2^b)
    (F : CellAddressCircuit.Fields s edges n cells d k b (S ⊕ Bool)) (hk : k ≤ b)
    (old : Fin D.entries → Fin s) (ports : Fin (D.teams*D.sites) → Fin n)
    (rest : VerifierNetwork.Frame (S ⊕ Bool) (Outputs o b)) (source : VerifierNetwork.Frame Z S) (input : Z → Bool)
    (width : b ≤ W) (lower : frame+112 ≤ next) (room : next+7*D.candidates ≤ origin)
    (place : (privateLayout frame origin edges cells D.entries D.description gap).Image
      (readings before) D.entries (readings placed))
    (pointer : readings before (frame+92) = controlsBase origin edges cells D.entries (D.teams*D.sites))
    (out : ∀ i, readings before (origin+i.val) =
      value (fun j => (controlEmitter F hk old ports rest source (taskControlVector task b fits)).eval input (i,j))) :
    let mem := readings (Directory.ISA.publish placed frame next (D.directory pp lp))
    let addr := controlsBase origin edges cells D.entries (D.teams*D.sites)
    mem (frame+92) = addr ∧ mem (addr+9) = task.cube.cellBank ∧ mem (addr+10) = task.cube.cellStride := by
  intro mem addr
  have words := (profile_controls F hk old ports rest source (taskControlVector task b fits) input origin before width out).2.2
  obtain ⟨ptr,read⟩ := directoryPublished_controls D pp lp (fun i => task.controls i.val) lower room place pointer words
  change ∀ i : Fin 28, mem (mem (frame+92)+i.val) = _ at read
  change mem (frame+92) = addr at ptr
  rw [ptr] at read
  exact ⟨ptr,(read 9).trans task.consumer_words.2.2.1,(read 10).trans task.consumer_words.2.2.2.1⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportOperandBounds

/-! # Arithmetic of every emitted count and shifted-use operand -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyMaterialize DiagonalTallyRAM DiagonalTallyOperandArray

private theorem bundle_digits_end (bs : List ReportBundle) (q : ReportCursor) (external : ℕ)
    (o : Operand) (mem : o∈bundleOperands bs q external) : o.digitsAddr+o.digits.length ≤ q.refs+weightedCopies bs := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands] at mem
  | cons b bs ih =>
    rw [bundleOperands,List.mem_append] at mem
    change _ ≤ q.refs+(b.useCount+weightedCopies bs)
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      change q.refs+i.val+1 ≤ q.refs+(b.useCount+weightedCopies bs)
      have hi := i.isLt
      omega
    · have later := ih (q.afterBundle b) (external+b.useCount) rest
      change _ ≤ q.refs+b.useCount+weightedCopies bs at later
      omega

/-- This bound includes the empty indirect digit array of a zero-width count. -/
theorem cell_digits_end {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor)
    (o : Operand) (mem : o∈cellOperands cs q) :
    o.digitsAddr+o.digits.length ≤ (cs.foldl (fun a c => c.after a) q).refs := by
  induction cs generalizing q with
  | nil => simp [cellOperands] at mem
  | cons c cs ih =>
    rw [cellOperands,List.mem_append] at mem
    dsimp only [List.foldl_cons]
    rcases mem with first|rest
    · obtain ⟨_,next,_⟩ := cell_after_fields c q
      obtain ⟨_,last,_⟩ := cells_fold_fields cs (c.after q)
      rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        have gi := g.isLt
        change g.val<l.gadgets at gi
        have mult := Nat.mul_le_mul_right l.countWidth gi
        rw [Nat.succ_mul] at mult
        simp only [Frame.countRow,Frame.countDigits,List.length_reverse,List.length_ofFn,ReportCell.countFrame]
        omega
      · have h := bundle_digits_end _ _ _ _ use
        change _ ≤ q.refs+l.gadgets*l.countWidth+weightedCopies c.bundles at h
        omega
    · exact ih (c.after q) rest

private theorem read_member {o : Operand} (p : ℕ) (os : List Operand) (mem : o∈os) (a : ℕ)
    (indirect : a=o.offsetAddr ∨ a=o.placeAddr ∨ ∃ r∈o.digits,r.1=a) : operandReads p os a := by
  induction os generalizing p with
  | nil => simp at mem
  | cons x xs ih =>
    rcases List.mem_cons.mp mem with rfl|hx
    · rcases indirect with h|h|h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (.inr (.inl h))))
    · exact .inr (.inr (.inr (.inr (.inr (ih (p+5) hx)))))

/-- The actual reached words and terminal reference cursor suffice for the full physical
address bound, even when an individual reference range is empty. -/
theorem before_of_read_extent {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (limit : ℕ)
    (reads : ∀ a, operandReads q.descriptors (cellOperands cs q) a → a<limit)
    (refEnd : (cs.foldl (fun a c => c.after a) q).refs ≤ limit) :
    ∀ o∈cellOperands cs q,o.before limit := by
  intro o mem
  exact ⟨reads _ (read_member _ _ mem _ (.inl rfl)),reads _ (read_member _ _ mem _ (.inr (.inl rfl))),
    (cell_digits_end cs q o mem).trans refEnd,fun r hr => reads _ (read_member _ _ mem _ (.inr (.inr ⟨r,hr,rfl⟩)))⟩

private theorem bundle_fits (bs : List ReportBundle) (q : ReportCursor) (external w : ℕ)
    (source : ∀ b∈bs,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈bundleOperands bs q external,o.fits w := by
  induction bs generalizing q external with
  | nil => simp [bundleOperands]
  | cons b bs ih =>
    intro o mem
    rw [bundleOperands,List.mem_append] at mem
    rcases mem with first|rest
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp first
      have hi := source b List.mem_cons_self (b.source i) (List.getElem_mem ..)
      simp only [ReportBundle.operand,Operand.fits,unaryOperand_pair]
      refine ⟨hi.1,hi.2,?_⟩
      split
      · exact Nat.pow_lt_pow_right (by decide) hi.2
      · positivity
    · exact ih (q.afterBundle b) (external+b.useCount) (fun x hx => source x (.tail _ hx)) o rest

/-- The machine shift width and count width come from the actual one-copy records and
length controls. Each native increment fits even for an arbitrary guessed report stream. -/
theorem cell_fits {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (w : ℕ)
    (wpos : 0<w) (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs,∀ b∈c.bundles,∀ p∈b.positions,p.parameter<2^w ∧ p.place<w) :
    ∀ o∈cellOperands cs q,o.fits w := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih =>
    intro o mem
    rw [cellOperands,List.mem_append] at mem
    rcases mem with first|rest
    · rw [ReportCell.operands,List.mem_append] at first
      rcases first with count|use
      · obtain ⟨g,rfl⟩ := List.mem_ofFn.mp count
        rw [Operand.fits,(c.countFrame q).count_pair g (c.counts g)]
        have gi := g.isLt
        change g.val<l.gadgets at gi
        change l.parameters+g.val<2^w ∧ 0<w ∧ VPVNP.TapeWord.value (List.ofFn (c.counts g))<2^w
        have h := VPVNP.TapeWord.value_lt (List.ofFn (c.counts g))
        rw [List.length_ofFn] at h
        exact ⟨by omega,wpos,h.trans_le (Nat.pow_le_pow_right (by decide) width)⟩
      · exact bundle_fits _ _ _ w (source c List.mem_cons_self) o use
    · exact ih (c.after q) (fun z hz => source z (.tail _ hz)) o rest

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalAlignedClaims

/-! # Common tally claims at the length-only native output address

The runtime descriptor count determines the beginning of the temporary records.
The machine aligns frame word 34 there before running its real allocator. Every
accepting trace therefore checks the same original operand words and forces the
same global broadcast at the length-only entry query address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0192 (force_field)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AlignedAllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.alignedSeed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q ∧ q ≠ (pub 0).val+34
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- The actual single-pointer write converts all the supplied pre-alignment evidence
into the ordinary allocator's input conditions on its genuine new memory. -/
theorem AlignedAllocationInput.after_align {a : Arena} {pub : Arg → Word w} {m mu : Memory w}
    {os : List Operand} {xs : List (List Bool)} {p : ℕ} (h : AlignedAllocationInput a pub m os xs p)
    (image : readings mu = Function.update (readings m) ((pub 0).val+34) a.fresh) :
    AllocationInput a pub mu os xs p := by
  have keep (j : ℕ) (hj : j ≠ (pub 0).val+34) : mu j = m j := by
    apply Fin.ext
    change readings mu j = readings m j
    rw [image,Function.update_of_ne hj]
  refine ⟨a.seed_after_align pub m mu p h.seed image,h.fit,h.frameFit,?_,
    fun j hj => (h.operandsDisjoint j hj).1,fun j h₁ h₂ => (h.broadcastDisjoint j h₁ h₂).1,
    h.count,h.coords,h.sums,?_,h.number,h.lengths⟩
  · exact supplied_unchanged m mu p a.fresh os h.operands (fun j hj => keep j (h.operandsDisjoint j hj).2)
  · apply DiagonalTallyBits.words_congr m mu a.raw a.width xs h.raw h.lengths
    intro j hlo hhi
    rw [h.number] at hhi
    exact keep j (h.broadcastDisjoint j hlo hhi).2

/-- Every accepting aligned native path checks the row of the actual team's natural
increments. The temporary record pointer comes from this path's true operand count. -/
theorem alignedAllocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AlignedAllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  have room : (pub 0).val+35 < 2^w := (Nat.add_lt_add_left (by decide : 35<101) _).trans h.frameFit
  obtain ⟨_,u,mu,first,_,image,_⟩ := alignTallies_runs pub mac s m _ _ h.seed.2.1 h.seed.2.2.1 room
    (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  obtain ⟨v,mv,_,_,_,align,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := align.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact allocateAndEvaluate_sound a pub mac u mu os xs p (h.after_align image) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_aligned_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := alignedAllocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- Aligned evaluation and the actual native finish expansion preserve the entire chronological
event tape and final state, including the preliminary frame-pointer update. -/
theorem alignedAllocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac alignedAllocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq alignTallies (.seq allocateTallies prepareTallies))) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,first,_,rfl,align,other⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,middle,last,rfl,prepare,done⟩ := Runs.seq_iff.mp (allocateAndEvaluate_iff_finish.mp other)
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (align.seq prepare).seq done
  · intro r
    obtain ⟨_,_,_,last,rfl,both,done⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,first,middle,rfl,align,prepare⟩ := Runs.seq_iff.mp both
    simpa only [alignedAllocateAndEvaluate,List.append_assoc] using align.seq
      (allocateAndEvaluate_iff_finish.mpr (prepare.seq done))

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end
