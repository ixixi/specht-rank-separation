module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0398
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0310
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0259

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportBatch

/-! # Complete native report preparation over the true owned-cell array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM

/-- Physical memory after preparing the actual owned cells, in their stable order. -/
def cellImages {l : ReportLayout} : List (ReportCell l) → ReportCursor → (ℕ → ℕ) → ℕ → ℕ
  | [],_,m => m
  | c::cs,q,m => cellImages cs (c.after q) (c.image q m)

/-- Numeric and address conditions on the actual chronological intermediate memory,
including every private site literal and the checker's supplemental arena. -/
def cellInputs {l : ReportLayout} (w description : ℕ) :
    List (ReportCell l) → ReportCursor → ℕ → (ℕ → ℕ) → Prop
  | [],_,_,_ => True
  | c::cs,q,p,m => c.Input q w p description m ∧ cellInputs w description cs (c.after q) (p+6) (c.image q m)

/-- Sum of the actual variable cell charges and loop tests. -/
def cellTicks {l : ReportLayout} : List (ReportCell l) → ReportCursor → ℕ
  | [],_ => 1
  | c::cs,q => 1+c.work q+cellTicks cs (c.after q)

/-- Chronological order of the private report-bit choices. -/
def reportBits {l : ReportLayout} (cs : List (ReportCell l)) : List Bool := cs.flatMap ReportCell.bits

/-- The descriptor pointer and count advance together over all weighted copies. -/
theorem bundleOperands_length (bs : List ReportBundle) (q : ReportCursor) (p : ℕ) :
    (bundleOperands bs q p).length=weightedCopies bs := by
  induction bs generalizing q p with
  | nil => rfl
  | cons b bs ih => simp [bundleOperands,weightedCopies,ih]

private theorem fold_prior (bs : List ReportBundle) (q : ReportCursor) :
    (bs.foldl ReportCursor.afterBundle q).prior=q.prior+weightedCopies bs := by
  induction bs generalizing q with
  | nil => simp [weightedCopies]
  | cons b bs ih => simp [List.foldl_cons,ih,ReportCursor.afterBundle,weightedCopies,Nat.add_assoc]

/-- Number of five-word descriptors at the end of one cell. -/
theorem ReportCell.after_prior {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :
    (c.after q).prior=q.prior+(c.operands q).length := by
  simp [after,fold_prior,operands,ReportCursor.afterCounts,bundleOperands_length,Nat.add_assoc,countFrame]

/-- The aggregate count passed in frame slot 35 is the true emitted list length. -/
theorem cellOperands_count {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :
    (cs.foldl (fun a c => c.after a) q).prior=q.prior+(cellOperands cs q).length := by
  induction cs generalizing q with
  | nil => simp [cellOperands]
  | cons c cs ih => simp [cellOperands,List.foldl_cons,ih,c.after_prior,Nat.add_assoc]

private theorem cells_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor) (p description : ℕ) (s : Bank w) (m : Memory w)
    (stable : l.stable (readings s)) (loaded : q.loaded (readings s)) (ptr : (s 0).val=p)
    (stop : (s 1).val=p+6*cs.length) (input : cellInputs w description cs q p (readings m)) :
    ∃ es t mt, Runs pub mac (.whileLt 0 1 cellReports) s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ cellTicks cs q ∧ (cs.foldl (fun a c => c.after a) q).loaded (readings t) ∧
      readings mt=cellImages cs q (readings m) := by
  induction cs generalizing q p s m with
  | nil =>
    simp only [List.length_nil,Nat.mul_zero,Nat.add_zero] at stop
    have guard : ¬s 0<s 1 := by change ¬(s 0).val<(s 1).val; rw [ptr,stop]; omega
    exact ⟨_,s,m,.whileDone guard,by simp [TraceOK,tick,reportBits],
      by simp [cellTicks,traceCost,tick,VPVNP.RAMBuckets.cost,TeamTranscript.Action.extra],loaded,rfl⟩
  | cons c cs ih =>
    have endAddr : p+6*(c::cs).length=(p+6)+6*cs.length := by simp; omega
    have guard : s 0<s 1 := by change (s 0).val<(s 1).val; rw [ptr,stop,endAddr]; omega
    obtain ⟨a,u,mu,r₁,tr₁,c₁,st,ld,p',m₁⟩ := c.runs pub mac s m l q p description stable loaded ptr input.1
    have stp : (u 1).val=(p+6)+6*cs.length := (congrArg Fin.val (r₁.keepsReg (by decide))).trans (stop.trans endAddr)
    obtain ⟨b,t,mt,r₂,tr₂,c₂,final,image⟩ := ih (c.after q) (p+6) u mu st ld p' stp (m₁ ▸ input.2)
    refine ⟨_,t,mt,.whileStep guard r₁ r₂,?_,?_,final,?_⟩
    · simpa only [reportBits,List.flatMap_cons,List.length_cons,List.length_append] using (tr₁.append tr₂).cons_tick
    · change 1+traceCost (a++b) ≤ 1+c.work q+cellTicks cs (c.after q)
      rw [show traceCost (a++b)=traceCost a+traceCost b from VPVNP.RAMBuckets.cost_append ..]; omega
    · rw [image,m₁,cellImages]

/-- The actual pre-call owner traversal installs the true operand count and every physically
addressed report bit, private checker binding and tally descriptor. Only the represented
cell bits are guessed. All arithmetic and delivery preconditions refer to real input words
and the explicitly given intermediate memory writes. -/
theorem prepareCellReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (description : ℕ) (fp : (pub 0).val=l.frame) (zero : q.prior=0)
    (seed : l.seed q cs.length (readings m)) (frame : l.frame+95<2^w) (ctl : l.control+27<2^w)
    (headerRoom : l.headers+6*cs.length<2^w) (raw : l.fieldWidth+l.bodyCap<2^w)
    (input : cellInputs w description cs q l.headers (readings m)) :
    ∃ es t mt, Runs pub mac prepareCellReports s m es t mt ∧ TraceOK es (reportBits cs) es.length ∧
      traceCost es ≤ prepareSetup.slots+cellTicks cs q+(writeFrame 32 60 61 35).slots ∧
      readings mt=Function.update (cellImages cs q (readings m)) (l.frame+35) (cellOperands cs q).length := by
  obtain ⟨a,u,r₁,c₁,st,ld,ptr,stop⟩ := prepareSetup_runs pub mac s m l q cs.length fp zero seed frame ctl headerRoom raw
  obtain ⟨b,y,my,r₂,tr₂,c₂,final,img⟩ := cells_run pub mac l cs q l.headers description u m st ld ptr stop input
  let z := NatState.ofWords y my
  have count : z.reg 32=(cellOperands cs q).length := by
    have he := final.2.2.2
    change readings y 32=(cellOperands cs q).length
    simpa [cellOperands_count,zero] using he
  have safe : (writeFrame 32 60 61 35).fixedSafe w (readings pub) z := by
    simp [writeFrame,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,Code.evalNat,
      Function.update,addressOpFits,readings,fp]; omega
  obtain ⟨d,t,mt,r₃,c₃,e₃⟩ := (writeFrame 32 60 61 35).runFixed pub mac y my safe
  have plain {code : Code} {s₀ m₀ xs s₁ m₁} (r : Runs pub mac code s₀ m₀ xs s₁ m₁) (h : code.unsigned=true) :
      TraceOK xs [] xs.length :=
    ⟨rfl,List.flatMap_eq_nil_iff.mpr fun e he => (r.unsigned_events h e he).1,fun e he => (r.unsigned_events h e he).2⟩
  refine ⟨_,t,mt,r₁.seq (r₂.seq r₃),?_,?_,?_⟩
  · simpa only [List.length_append,List.nil_append,List.append_nil] using
      (plain r₁ (by decide)).append (tr₂.append (plain r₃ (by decide)))
  · unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+traceCost d) ≤ _
    omega
  · have he := congrArg NatState.mem e₃
    change readings mt=((writeFrame 32 60 61 35).fixedEval (readings pub) z).mem at he
    rw [he]
    have hm : z.mem=cellImages cs q (readings m) := img
    simp [writeFrame,Code.block,Code.fixedEval,Code.evalNat,Function.update,addressOp,readings,fp,count,hm]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
/-- Once the actual report stream is fixed, two native returns are identical in every
event, register and shared-memory word, including all original load/store histories. -/
theorem prepareCellReports_unique {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m a t mt b u mu} (ra : Runs pub mac prepareCellReports s m a t mt)
    (rb : Runs pub mac prepareCellReports s m b u mu)
    (choice : a.flatMap TeamRAM.Event.choices=b.flatMap TeamRAM.Event.choices) :
    a=b ∧ t=u ∧ mt=mu :=
  unique_returns (c := prepareCellReports) (by decide) ra rb
    (tail := []) (tail' := []) (by simpa using choice)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamSupplementalClock

/-! # Native clock of the complete owned supplemental task preparation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CellSparse CellSparse.Packet CellMacro.Generator CompactMachine

variable {w count table controls : ℕ} {Site : Type}

/-- The true task data resulting from all the preceding owned supplemental writes. -/
theorem patchedSource (m : Memory w) (owned : ℕ → Owned Site) (frame : ℕ)
    (init : ∀ i < count, Initial (owned i) table controls i m) (alloc : Allocation frame table controls count w owned)
    (i : ℕ) (hi : i < count) : (owned i).typed.cell.Stored (written m (fun j => (owned j).cell) count) := by
  have h := init i hi
  exact typed_stored m (fun j => (owned j).cell) hi (owned i).placed (owned i).geometry
    (owned i).callRow (owned i).extra rfl h.report h.prefixEnd h.stored h.mergeRoom h.original
    h.separateCount (alloc.originals i hi) (alloc.patched i hi)

/-- The actual prepass, seven-word initializer and three-word call-directory allowances,
including the probes of the words published by the initializer. -/
def nativeCharge (owned : ℕ → Owned Site) (f : Frame) (mt : Memory w) (count : ℕ) :=
  17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+
      (∑ j ∈ Finset.range count, TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+
      ∑ j ∈ Finset.range count, ((owned j).typed.cell.burst w).length)

/-- The charge uses the initializer's actual source memory and the dispatch frame
read after initialization. This also applies when a native pass repoints the exterior. -/
theorem nativeCharge_of_stored (m : Memory w) (owned : ℕ → Owned Site) (description : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (stored : ∀ i < count, (owned i).typed.cell.Stored m)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) := by
  let q (i : ℕ) := ((owned i).typed.cell.burst w).length
  let charge (i : ℕ) := TypedBatch.rowCharge (fun k => (owned k).typed.cell.cost w) i
  have each (i : ℕ) (hi : i < count) :
      charge i+q i ≤ TypedBatch.fetch.slots+TypedBatch.publish.slots+2+308*units (owned i).placed (owned i).extra w description := by
    obtain ⟨c,_,b⟩ := limits (owned i).placed (owned i).layout (owned i).geometry (owned i).extra
      m description hw (stored i hi) (body i hi)
    have div := Nat.div_le_self (8*units (owned i).placed (owned i).extra w description) w
    change (owned i).typed.cell.cost w ≤ _ at c
    change q i ≤ _ at b
    dsimp only [charge,TypedBatch.rowCharge]
    omega
  have total := Finset.sum_le_sum (s:=Finset.range count) fun i hi => each i (Finset.mem_range.mp hi)
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at total
  have length : (f.ownedRows mt 0 f.count).length ≤ f.count := (List.length_filter_le ..).trans_eq (List.length_range' ..)
  change 17+62*count+TypedBatch.loadDirectory.slots+TypedBatch.setup.slots+(∑ j ∈ Finset.range count,charge j)+1+
    (17+7*f.count+4*(f.ownedRows mt 0 f.count).length+∑ j ∈ Finset.range count,q j) ≤ _
  norm_num [TypedBatch.loadDirectory,TypedBatch.setup,TypedBatch.fetch,TypedBatch.publish,Code.block,Code.slots,
    readFrame] at total ⊢
  omega

/-- Charge the true sized bursts resulting from the exclusive supplemental tail
patches, using the source image produced by that prepass. -/
theorem nativeCharge_le (m : Memory w) (owned : ℕ → Owned Site) (description frame : ℕ)
    (f : Frame) (mt : Memory w) (hw : 0 < w) (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation frame table controls count w owned)
    (body : ∀ i < count, ∀ j, (owned i).placed.headerWidth+(Source.boxBody ((owned i).placed.factors j)).length ≤ description) :
    nativeCharge owned f mt count ≤ 64+11*f.count+100*count+
      308*(∑ i ∈ Finset.range count, units (owned i).placed (owned i).extra w description) :=
  nativeCharge_of_stored (written m (fun j => (owned j).cell) count) owned description f mt hw
    (patchedSource m owned frame init alloc) body

/-- The true compact row order in the produced tasks charges precisely the same
sum as the all-cell filtered geometry bound. Absolute relocations do not affect lengths. -/
theorem produced_units (l : CellControlRows.Layout) (mem : ℕ → ℕ) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (w description : ℕ) :
    (∑ i ∈ Finset.range (l.before mem l.cells),
      units (produced l mem p geom extra i).placed (produced l mem p geom extra i).extra w description) =
    Cube.TeamRowClock.assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team
      (fun c => units (p c.val) (extra c.val) w description) := by
  rw [← Fin.sum_univ_eq_sum_range]
  exact TypedTaskBuilder.sum_owned l.toLayout mem (fun c => units (p c) (extra c) w description)

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTimedScaleModes

/-! # Broadcast-mode decomposition at the diagonal's actual resource scales -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamScales TeamSite Filter
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators

/-- At one true physical geometry, all installed packet and literal assignments
have the reference contribution and the charged evaluator contribution. The initial
RAM ticks, burst bound and private cutoff are the manuscript's actual rounded values. -/
def PacketModesAtScale {Q Γ : Type} [Fintype Q] {m g r n R w e : ℕ} {α ξ : ℝ}
    (eval : Code) (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ)
    (geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r n R w e) : Prop :=
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  ∀ (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (advice : Fin (R+1) → Fin r → Bool)
    (free : Fin (R+1) → Fin r → Fin (freeWidth physical α 32 64 r w n) → Bool)
    {d : ℕ} (pack : Fin (R+1) → ReferencePacket w d) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool),
    let S := TimedProcessor.scaleData P lib mark geo pub reg advice free
    let G := wiringWith physical P (S.withPacket pack) d (link ξ (R+1) n) n e geo.fits
    (∀ u, (args u).Fitted G u (pack u) (pub u) (adviceOffsetWith physical r 32 64 w n)) →
    Diagonal.signedContraction G.slot pin =
      (if pin=(pack 0).reference then 1 else 0) +
      ∑ ext, ∏ u, positiveMaskedNativeValue G eval (TeamSiteEvents.macros lib (n^25+1))
        pub reg args pin (ticks ξ r n) (width n (1/2)) (n^25) ext u

/-- Any calibrated geometry for this timed executable gives the packet identity,
using a threshold independent of its team counts, word width and sorter depth. -/
theorem eventually_modes_of_geometry {Q Γ : Type} [Fintype Q] {m g : ℕ} {ξ η : ℝ}
    (hξ : 0 < ξ) (small : ξ ≤ 1) (eta : η ≤ 1-ξ) (eval : Code) (he : eval.withoutAccept = true)
    (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ) (distinct : ∀ j, (lib j).alphabet.blank ≠ mark j) :
    ∀ᶠ t : ℕ in atTop, ∀ (α : ℝ) (R r w e : ℕ), 0 < r → R+1 ≤ width (t+1) η →
    ∀ geo : Scale (TimedProcessor.machine (withStartup eval).program lib mark)
      ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e, PacketModesAtScale eval lib mark geo := by
  filter_upwards [eventually_sewn_packet_modes hξ small eta eval he lib mark distinct] with t modes
  intro α R r w e hr exterior geo pub reg advice free d pack args pin S G fitted
  have hH : block ξ (t+1) ≤ t+1 := by
    have localCap := geo.baseline.rowCapacity
    have fit := geo.baseline.localSort
    omega
  exact modes R r w _ d e S pack geo.fits hr geo.baseline geo.widened geo.dimensions
    geo.comparators hH exterior le_rfl args pin fitted (fun ext u j =>
      TimedProcessor.scaleInput (withStartup eval).program lib mark geo (S.withPacket pack) u j pin ext
        (args u).ibase (args u).hbase (args u).starbase)

/-- The common admissible exponent is chosen before the evaluator and the native
library. Every sufficiently large dimension simultaneously supports the actual timed
program, sorter and signed mode decomposition for all admitted team geometries. -/
theorem eventually_packetModesAtScale (D : ℕ) {α ξ η : ℝ}
    (hα : α < 3) (hξ : 0 < ξ) (small : ξ ≤ 1) (order : ξ ≤ α) (eta : η ≤ 1-ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ {Q Γ : Type} [Fintype Q] {m g : ℕ} (eval : Code),
      eval.withoutAccept = true → ∀ (lib : Fin 8 → Macro Q Γ m g) (mark : Fin 8 → Γ),
      (∀ j, (lib j).alphabet.blank ≠ mark j) → ∀ᶠ t : ℕ in atTop, ∀ r : ℕ,
      0 < r → (r : ℝ) ≤ (2 : ℝ)^(((t+1 : ℕ) : ℝ)^ω) → ∀ R : ℕ, R+1 ≤ width (t+1) η →
      let P := (withStartup eval).program
      let w := logWidth r (t+1)^(D+1)
      let e := Wires.sortExponent (block ξ (t+1))
      ∃ geo : Scale (TimedProcessor.machine P lib mark) ((withStartup eval).slots+1) 64 32 α ξ r (t+1) R w e,
        PacketModesAtScale eval lib mark geo := by
  obtain ⟨ω,positive,scale⟩ := FieldProcessor.eventually_programGeometry D hα hξ (by linarith) order
  refine ⟨ω,positive,?_⟩
  intro Q Γ inst m g eval he lib mark distinct
  let P := (withStartup eval).program
  let physical := TimedProcessor.machine P lib mark
  filter_upwards [(tendsto_add_atTop_nat 1).eventually (scale P lib physical),
    eventually_modes_of_geometry hξ small eta eval he lib mark distinct] with t geometry modes
  intro r hr admissible R exterior _ w e
  have geo := geometry r hr admissible R
  exact ⟨geo,modes α R r w e hr exterior geo⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointLength

/-! # Simultaneous room on the actual stretched sequence of lengths

The rounded output offset is one below the terminal site depth. This
identifies each program's input cover with the preceding epoch's output.
The chart is selected only after the processor length and ground field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover Epoch Packing PackedHistoryCircuit.Normalized TeamScales
open VPVNP MvPolynomial Branch

universe u v

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The parse network fits at the largest admitted candidate size. The
geometric estimates use the exact rounded initial and terminal covers. -/
structure LengthBudget (b : JointSchedule.{u} s E d Q A B j) (cut n : ℕ) : Prop where
  replication : (n + stretch b.σ n + 2)^24 ≤ stretch b.ρ n
  parse : ((180000000*(n*stretch b.ρ n)*(Nat.clog 2 (2*n*stretch b.ρ n)+3)^3 : ℕ):ℝ) ≤
    volume s.τ (stretch b.ρ n) n
  teams : 3 ≤ b.physical.teamsPred n+1 ∧ (b.physical.teamsPred n+1:ℕ) ≤ (n:ℝ)^(2*(s.α:ℝ))
  cover : let r := stretch b.ρ n
    let start := CoverScale.initialDepth (Cube D) r n
    let finish := start-S.drop*epochs s.τ n
    S.floor+1 ≤ finish ∧ finish+S.drop*epochs s.τ n = start ∧
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) start ∧
    (CoverScale.sites (Cube D) start:ℝ) ≤ (r:ℝ)*(n:ℝ)^(9/10:ℝ) ∧
    (r:ℝ)*(n:ℝ)^(9/10-(s.α:ℝ)/10)/CoverScale.factor (Cube D) < CoverScale.sites (Cube D) finish
  offsets : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
  levels : let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    let word := fun i => (S.source.pattern i).word
    (∀ t i, Shortening.PublicCapacity.seedDepth word S.last start t i ≤ start+1) ∧
    ∀ t < epochs s.τ n, ∀ i, ∃ z : ℕ, 1 ≤ z ∧
      z+2*word i = Shortening.PublicCapacity.seedDepth word S.last start t i ∧
      cut ≤ z+2*word i+2*word i ∧
      z+2*word i+2*word i =
        Shortening.Adaptive.Levels.level word (Shortening.PublicCapacity.terminalDepth word S.last start t) S.last i.val+1
  localCall : PacketBudgetAt A B j n (stretch b.ρ n)
  logs : (logWidth (stretch b.ρ n) n:ℝ)^d ≤ (n:ℝ)^((s.τ:ℝ)/2000)

theorem JointSchedule.eventually_lengths (b : JointSchedule.{u} s E d Q A B j) (cut : ℕ) :
    ∀ᶠ n : ℕ in atTop, LengthBudget b cut n := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have τ0 : 0 < (s.τ:ℝ) := by exact_mod_cast s.tau_pos
  have cov := s.rate (epochCoverLoss_pos S) (epochGrowth_bounds S extra).2.2.1
  have he : (s.τ:ℝ)*Real.logb 2 ((CoverScale.factor (Cube D):ℝ)^S.drop) ≤ (s.α:ℝ)/10 := by
    simpa only [epochCoverLoss,Nat.cast_pow] using cov
  have small : (s.α:ℝ)/10 < 9/10 := by linarith [s.alpha_small]
  have cover := CoverScale.eventually_depths (Cube D) S.drop S.floor τ0.le he small
  have seeds := Shortening.PublicCapacity.eventually_schedule_levels (fun i => (S.source.pattern i).word) S.last
    (Cube D) cut τ0.le he small
  filter_upwards [ParseBatchVerifier.eventually_replication b.sigma_pos b.sigma_rho,
    ParseBatchVerifier.eventually_parse_volume (b.sigma_pos.trans b.sigma_rho) b.parse_gap,
    eventually_many_teams α0 (s.τ:ℝ) (epochCopies_pos S) 3,cover,seeds,
    b.machine.packet.stretched b.rho_omega.le,b.machine.log.stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n rep parse many sites ranges packet logs hn
  let r := stretch b.ρ n
  let start := CoverScale.initialDepth (Cube D) r n
  have hc := sites r (stretch_one ..)
  refine ⟨rep,parse,?_,hc,?_,ranges r (stretch_one ..),packet,logs⟩
  · rw [(b.sizes hn).1]
    exact ⟨many,teams_le (epochCopies_pos S) hn τ0.le s.copy_rate⟩
  · change ∀ t < epochs s.τ n, ∃ low ≥ S.floor,
      low+1 = start-S.drop*(t+1) ∧ S.high low = start-S.drop*t
    intro t ht
    let T := epochs s.τ n
    have cap : S.drop*T ≤ start := by
      have q : start-S.drop*T+S.drop*T=start := hc.2.1
      omega
    have ht' : t+1 ≤ T := ht
    have used := Nat.mul_le_mul_left S.drop ht'
    have floor : S.floor+1 ≤ start-S.drop*T := hc.1
    have hi : S.drop*(t+1) = S.drop*t+S.drop := Nat.mul_succ ..
    have hu : S.drop*t+S.drop ≤ start := hi ▸ used.trans cap
    have back : start-S.drop*(t+1)-1+1 = start-S.drop*(t+1) := by omega
    refine ⟨start-S.drop*(t+1)-1,by omega,by omega,?_⟩
    change (start-S.drop*(t+1)-1+1)+S.drop = start-S.drop*t
    rw [back,hi]
    omega

/-- Every rounded execution in this common range has its genuine calibrated
enriched state program, leaves and terminal bounds at the required absolute level. -/
theorem LengthBudget.epochs {b : JointSchedule.{u} s E d Q A B j} {cut n : ℕ}
    (h : LengthBudget b cut n)
    (run : ∀ z ≥ S.floor, S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z) :
    let start := CoverScale.initialDepth (Cube D) (stretch b.ρ n) n
    ∀ t < TeamScales.epochs s.τ n, ∃ z, S.high z = start-S.drop*t ∧
      z+1 = start-S.drop*(t+1) ∧ S.FitsLevels z ∧ S.HasLeaves z ∧ S.RunsEnriched.{v} z := by
  intro start t ht
  obtain ⟨z,good,finish,initial⟩ := h.offsets t ht
  exact ⟨z,initial,finish,run z good⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointWords

/-! # Word capacities on the stretched schedule

All counts of polynomial size in the full batch and length, including the
public tallies and private entry multiplicities, fit the selected word power.
The actual sorter-port estimate bounds that word by the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales Crossing PackedHistoryCircuit.Normalized

universe u

/-- A squared logarithmic word transports all fixed polynomials in the
combined input and batch size, with one threshold for every positive batch. -/
theorem eventually_polynomial_words (C d E : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      C*(r*n+1)^d < 2^((logWidth r n)^(E+2)) := by
  filter_upwards [eventually_ge_atTop (2^(C+d+2)),eventually_ge_atTop 1] with n threshold hn
  intro r hr
  let L := logWidth r n
  have logEq : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have wide : 2^(C+d+2) ≤ 2*n*r :=
    threshold.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr))
  have lower : C+d+2 ≤ L := by
    rw [logEq,← Nat.clog_pow 2 (C+d+2) (by decide)]
    exact Nat.clog_mono_right 2 wide
  have rn : r*n+1 ≤ 2*n*r := by
    rw [Nat.mul_comm r n]
    nlinarith only [Nat.mul_pos hn hr]
  have field : r*n+1 ≤ 2^L := rn.trans (logEq ▸ Nat.le_pow_clog (by decide) _)
  have widen : d*L+2*L ≤ L^2 := by
    have h := Nat.mul_le_mul_right L (show d+2 ≤ L by omega)
    simpa only [Nat.add_mul,pow_two] using h
  have square : C+L*d < L^2 := by rw [Nat.mul_comm L d]; omega
  have width : L^2 ≤ L^(E+2) := Nat.pow_le_pow_right (by omega) (by omega)
  calc
    C*(r*n+1)^d ≤ 2^C*(2^L)^d :=
      Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.pow_le_pow_left field _)
    _ = 2^(C+L*d) := by rw [pow_add,pow_mul]
    _ < 2^(L^(E+2)) := Nat.pow_lt_pow_right (by decide) (square.trans_le width)

variable {D m : ℕ} [NeZero D] {F : Type*} [Field F] {e : PaidIdentity F D m}
variable {S : SiteSchedule e} {a extra : ℕ} {s : EpochScales S a extra} {E d Q A B j : ℕ}

/-- The machine, tally, and private-multiplicity words fit their fields and
the true processor ceiling simultaneously. -/
theorem JointSchedule.eventually_word_capacity (b : JointSchedule.{u} s (E+1) d Q A B j) (C k : ℕ) :
    ∀ᶠ n : ℕ in atTop, let r := stretch b.ρ n
      let value := C*(r*n+1)^k
      logWidth r n ≤ b.physical.word n ∧ b.physical.word n ≤ n ∧
        value < 2^b.physical.word n ∧ value < 2^b.physical.tally n ∧
        value < 2^b.physical.multBits n := by
  filter_upwards [eventually_polynomial_words C k E,(b.machine.ports 1).stretched b.rho_omega.le,
    eventually_ge_atTop 1] with n words ports hn
  let r := stretch b.ρ n
  let L := logWidth r n
  have hr := stretch_one b.ρ n
  have hl : 1 ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from Shortening.PublicCapacity.public_logWidth n r]
    exact (show 1 ≤ Nat.clog 2 2 by decide).trans
      (Nat.clog_mono_right _ (by nlinarith only [Nat.mul_le_mul hn hr] : 2 ≤ 2*n*r))
  have cap : L^(E+2) ≤ n := by
    change 1*TeamContraction.Wires.innerWidth r 64 (L^(E+2)) _ (L^(E+2)+1) ≤ n at ports
    unfold TeamContraction.Wires.innerWidth at ports
    omega
  have fit := words r hr
  exact ⟨Nat.le_self_pow (by omega) _,cap,fit,fit,fit⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
