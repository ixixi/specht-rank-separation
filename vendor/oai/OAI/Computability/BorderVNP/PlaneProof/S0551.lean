module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0536B
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0520
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0483B
public import OAI.Computability.BorderVNP.PlaneProof.S0539B
public import OAI.Computability.BorderVNP.PlaneProof.S0455

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedCompletedPacket

/-! # The actual accepted route supplies the lead packet of its own completion -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 950000
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin
local notation "dim" => par+Fintype.card J

variable {axes box lanes selectors symbols n sites time link inner length : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena)
    (W : Wiring T sites time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)

variable {X Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
  {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
  {digits reserve groups cap : ℕ}
  (S : X → Fin (T+1) → PositiveTeam id gen n w)
  (joined : ∀ x (p : (u : Fin (T+1)) → (S x u).Prefix),
    JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)

variable (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
  (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
  {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
  (rows : PreparedCellRows S joined prep banks i hist v)
  (fields : PositiveFields reserve axes groups cap (T+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
  (H : rows.candidate.Completion fields)

/-- The canonical report and subtotal of this completion select a unique
original pre-call prefix. Its physical pinned Fourier packet yields the
post-call packet required for the column proof on that same candidate. -/
noncomputable def ChosenReader.completedPacketAtPrepared
    (col : Fin bits → Bool) (ib hb sb : Fin (T+1) → ℕ)
    (pdim : l.p.parameters=par) (gdim : Fintype.card J=l.p.report.gadgets) (teamCount : l.cube.teams=T+1)
    (protectedWords : ∀ u, H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) u l A)
    (lead : ∀ z : JointBeforeCells S, (row : Fin bits → Bool) ×
      reader.LeadPacketAt l A W (S z.1 0) (z.2 0) row col)
    (guessed : ∀ z : JointBeforeCells S, List.ofFn (lead z).1=List.ofFn (z.2 0).1)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((W.jointGuess ib hb sb).symm f.1 0)) :
    reader.CompletedPacket W rows.candidate H i col := by
  let claim := PositiveFields.canonicalSubtotals digits H.rows
  let reported := canonicalReports rows.candidate.assigned H.core
  let f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
    (Fin ((T+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report := ⟨i,hist,v.1,claim,rows.order.symm reported⟩
  let z := prep.symm f
  have packet := ChosenReader.LeadPacketAt.decodedRow reader (lead z).2 ib hb sb ((guessed z).trans (decoded f))
  exact ⟨fun _ => l,fun _ => A,protectedWords,pdim,gdim,teamCount,packet⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedArgumentReadback

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Saved operands across the six signed cell argument writers -/

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM TypedTaskBuilder CellPacket.Supplement.Batch
open DiagonalTallyAllocation

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {Site : Type} (a : SignedTaskArena.Layout) (team offsets ctl live ports : ℕ)
set_option quotPrecheck false
local notation "head" => (pub 0).val
local notation "rows" => a.controlRows team head offsets ctl live ports
local notation "task" => a.tasks team head offsets ctl
local notation "fr" => FragmentRows.Layout.fromFrame head (readings m)

private theorem outside_after_tasks {l : Layout} {raw : ℕ → ℕ} {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas raw w tasks) {i addr : ℕ} (hi : i<l.before raw l.cells)
    (high : l.bursts+l.burstStride*l.cells ≤ addr) : (tasks i).Outside w addr := by
  obtain ⟨cr,sr,br⟩ := ar.starts i hi
  obtain ⟨p,b⟩ := ar.widths i hi
  have hc := (global_spec l raw hi).1
  have srEnd := Nat.mul_le_mul_left l.scratchStride hc
  have brEnd := Nat.mul_le_mul_left l.burstStride hc
  rw [Nat.mul_succ] at srEnd brEnd
  have cs := ar.calls
  have bs := ar.scratch
  simp only [TypedBatch.Task.Outside,cr,sr,br,Layout.call]
  exact ⟨Or.inr (by omega),Or.inr (by omega),by omega,by omega⟩

/-- The actual sparse argument return keeps both the earlier packet/ID
words and the later operand ledger. The two fixed frame writes and the
short sorted-descriptor patches are excluded at their true addresses. -/
theorem arguments_saved_word {u v k : ℕ} (res : Returns SignedPrep.arguments pub mac s m)
    (place : a.SparsePlacement head ctl) (fit : (fr).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (nc : (fr).host.count=a.cube.cables) (nr : readings m (head+9)≤a.cube.maxRows)
    (cc : readings m (head+11)=a.cube.cells) (space : a.endAddress w u v k<2^w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let parts := (argumentVisitsEquiv pub mac s m).symm res
    let old := readings parts.1.val.2.2
    ∀ src : SparseCallInput pub parts.2.1.val.2.2, ProducedRoster a rows old placed geom extra src →
    ∀ addr, addr≠ctl+29 → addr≠head+90 → (addr<(rows).sorted ∨ (rows).sorted+(rows).padded≤addr) →
      (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨ a.after.start≤addr) → res.val.2.2 addr=m addr := by
  intro parts old src data addr ctl29 frame90 sorted region
  let t := (rows).toLayout
  have taskBefore := a.task_bounds team head offsets ctl
  change a.before.merged ≤ t.calls ∧ a.before.merged ≤ t.tasks ∧
    t.bursts+t.burstStride*t.cells=a.after.start ∧ t.frame=head at taskBefore
  have taskRoom : t.Arenas old w src.tasks := data.taskArena
  have sc := taskRoom.calls
  have tbl := taskRoom.table
  have bs := taskRoom.scratch
  have merged : a.before.start ≤ a.before.merged := by
    unfold BeforeTasks.merged BeforeTasks.counters BeforeTasks.supplement BeforeTasks.tailWidths; omega
  have cm : (rows).merged+t.cells ≤ t.calls := data.callsHigh.2
  have frag : a.fragments.start ≤ a.fragments.limit := by rw [a.fragments.footprint]; omega
  have external : a.fragments.start ≤ a.fragments.external := by
    unfold FragmentArena.Layout.external FragmentArena.Layout.cursors FragmentArena.Layout.triples
      FragmentArena.Layout.pairs FragmentArena.Layout.quads
    omega
  have floor : a.fragments.limit=a.before.start := rfl
  have merged₀ : (rows).merged=a.before.merged := rfl
  have control₀ : (rows).control=ctl := rfl
  have low₀ : a.fragments.start≤t.calls := by omega
  have ptr₀ : t.frame=head := rfl
  obtain ⟨callLo,tableLo,burstEnd,_⟩ := taskBefore
  have quiet : t.scratch ≤ t.bursts := (Nat.le_add_right ..).trans bs
  have burstUpper : t.bursts ≤ a.after.start := (Nat.le_add_right ..).trans burstEnd.le
  have endCall := sc.trans (quiet.trans burstUpper)
  have endTable := tbl.trans (quiet.trans burstUpper)
  have endFrag := floor.le.trans (merged.trans (callLo.trans ((Nat.le_add_right ..).trans endCall)))
  have ctrl : (fr).control=ctl := pointer
  have emit := FragmentRows.emission_of_return pub mac s m a fit pointer controls place.beforeControl
    (place.beforeBank.trans ((a.sparse_order place.cells).1.trans (a.sparse_order place.cells).2.1))
    nc nr cc space parts.1.property
  obtain ⟨e,_,emission⟩ := emit
  have orig : old addr=readings m addr := by
    change readings parts.1.val.2.2 addr=_
    rw [←emission]
    exact e.original addr (by change addr≠(fr).control+29; rw [ctrl]; exact ctl29) (region.imp_right fun high => high.elim And.left (fun h => endFrag.trans h))
  obtain ⟨es,z,mt,run,_,image⟩ := program_run pub mac parts.1.val.2.1 parts.1.val.2.2 t rfl data.fields data.room
  have actual : readings parts.2.1.val.2.2=t.published old := by
    rw [(parts.2.1.property.unique_of_deterministic (by decide) run).2.2]
    exact image
  let patch : SignedTaskArena.SparsePatch Site rows old :=
    ⟨parts.2.1.val.2.2,placed,geom,extra,data.room,actual,data.span⟩
  have no : ¬t.outputAt addr := by
    rintro (h|⟨c,hc,eqn⟩|eqn)
    · rcases region with low|mid|hi <;> omega
    · change addr=t.calls+3*c at eqn
      rcases region with low|mid|hi <;> omega
    · exact frame90 (ptr₀ ▸ eqn)
  have outsideMerge : addr<(rows).merged ∨ (rows).merged+t.cells≤addr := by
    rcases region with lo|mid|hi <;> omega
  have saved := patch.original addr sorted outsideMerge no
  have comp : readings src.compressed addr=old addr := by
    rw [src.image]
    rw [SparseExterior.written_preserve _ _ _ (i:=0) (Nat.zero_le _) addr]
    · change readings (written _ _ _) addr=_
      rw [data.merge,data.count]
      exact saved
    · intro i _ hi
      rw [data.layout] at hi ⊢
      apply SparseExterior.inputRegion_outside a (rows).frame (rows).control src.count src.owned data.globals data.widths hi
      change addr<a.fragments.external ∨ _ ∨ (a.tasks 0 0 0 0).tasks+7*src.count≤addr
      have countMax : src.count≤t.cells := data.count.trans_le (t.before_le old t.cells)
      change addr<a.fragments.external ∨ (a.fragments.limit≤addr ∧ addr<t.tasks) ∨ t.tasks+7*src.count≤addr
      rcases region with h|h|h <;> omega
  have final := congrArg (fun z : Returns SignedPrep.arguments pub mac s m => z.val.2.2)
    ((argumentVisitsEquiv pub mac s m).apply_symm_apply res)
  change parts.2.2.val.2.2=res.val.2.2 at final
  rw [←final,src.return_memory parts.2.2]
  apply Fin.ext
  rw [TypedBatch.preserve src.compressed src.tasks (i:=0) (Nat.zero_le _) addr]
  · exact comp.trans orig
  · intro i _ hi
    rw [data.count] at hi
    rcases region with lo|mid|high
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact below t old taskRoom hi (by omega) (.inl (by omega))
    · exact outside_after_tasks taskRoom hi (by omega)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReturnedInputs

/-! # Fitted inputs on the observed control and report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyCellReports ScheduleClock

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s t : Bank w} {m v : Memory w} {l : ReportLayout} {ds : List (ReportCell l)}

/-- The fitted report scanner and argument writer on the same reached states,
together with the actual values of all the report choices. -/
structure ReportArgumentCut (actual : Returns prepareCellReports pub mac t v)
    (src : ReportAssignments ds) (q : ReportCursor) (description : ℕ) where
  /-- The scanner starts at the actual control memory. -/
  seed : PreparedReportInput pub v ds q description
  /-- Its chronological private tape agrees with the original assignment. -/
  chosen : (reportAssignmentEquiv ds).symm src = (reportReturnEquiv seed mac t).symm actual
  /-- The sparse argument program reads the observed report bank and memory. -/
  argument : ArgumentInput pub mac actual.val.2.1 actual.val.2.2

/-- Use equality of the native return values to put both fitted programs
on the observed execution. The source and physical report directories
may differ in all their sampled fields. -/
noncomputable def LocalReportData.observedCut (data : LocalReportData pub mac s m)
    (ctl : Returns controls pub mac s m) (same : SameReportCells data.cells ds)
    (src : ReportAssignments ds) (actual : Returns prepareCellReports pub mac t v)
    (start : (t,v)=ctl.val.2)
    (returned : actual.val=(assignedReportReturnEquiv (data.seed ctl) mac ctl.val.2.1 (same.equiv.symm src)).val) :
    ReportArgumentCut actual src data.cursor data.description := by
  have eqReg : t=ctl.val.2.1 := congrArg Prod.fst start
  have eqMem : v=ctl.val.2.2 := congrArg Prod.snd start
  subst t v
  have run := Subtype.ext returned
  let fit := data.argumentsFit ctl (same.equiv.symm src)
  exact ⟨same.source_seed (data.seed ctl), (same.returned_source_tape (data.seed ctl) mac ctl.val.2.1 src run).symm,
    (congrArg (fun z => ArgumentInput pub mac z.2.1 z.2.2) returned).mpr fit⟩

/-- The typed-task memory seen on the true sparse suffix is the builder's
published image. In particular the writer's fitted sparse source can be
evaluated on this very memory. -/
theorem ArgumentInput.visited_publication (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    readings parts.2.1.val.2.2=fit.tasks.published (readings parts.1.val.2.2) := by
  intro parts
  obtain ⟨_,_,_,run,_,image⟩ := TypedTaskBuilder.program_run pub mac parts.1.val.2.1 parts.1.val.2.2
    fit.tasks fit.frame (fit.fields parts.1) (fit.room parts.1)
  exact (congrArg readings (parts.2.1.property.unique_of_deterministic (by decide) run).2.2).trans image

/-- The sparse launcher selected by the checked local builder on the
attained argument history. -/
noncomputable def ArgumentInput.visitedSource (fit : ArgumentInput pub mac s m) (args : Returns arguments pub mac s m) :
    let parts := (argumentVisitsEquiv pub mac s m).symm args
    SparseCallInput pub parts.2.1.val.2.2 :=
  fit.sparse _ _ (fit.visited_publication args)

/-- The fragment emitter's fitted layout is exactly the one loaded from
the observed post-report memory. -/
theorem ReportArgumentCut.fragment_fit {actual : Returns prepareCellReports pub mac t v} {src : ReportAssignments ds}
    {q : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual src q description) :
    (FragmentRows.Layout.fromFrame (pub 0).val (readings actual.val.2.2)).Fits w (readings actual.val.2.2) :=
  cut.argument.fragments.loaded ▸ cut.argument.fragments.fit

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGuardedReportTransport

/-! # Report passing and native finish receipts indexed by the received rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM CompactMachine CellMacro.Generator
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader DiagonalTallyCellReports
open BorderVNP.Cube
open scoped Classical BigOperators

/-- The common layout and typed cell lists identify every pre-call passing
proof with the corresponding proof for the assigned row. -/
theorem passing_of_same_rows {T n w : ℕ} {a b : Fin T → ReportLayout}
    {xs : ∀ t,List (AssignedCell (a t))} {ys : ∀ t,List (AssignedCell (b t))}
    (sameLayout : a=b) (sameRows : HEq xs ys)
    (pass : ∀ t c, c∈ys t → c.Passing w n) : ∀ t c, c∈xs t → c.Passing w n := by
  subst b
  obtain rfl := eq_of_heq sameRows
  exact pass

/-- The concrete prepared candidate installed these typed rows and their
report layout. Both identities are definitional on the genuine prepared
source, including the layout of each receiving team. -/
def UncheckedCandidate.UsesRows {axes box lanes selectors symbols n w teams dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) {chart : Fin teams → ReportLayout}
    (cells : ∀ u, List (AssignedCell (chart u))) : Prop :=
  X.layout=chart ∧ HEq X.assigned cells

/-- The actual selected-operand return for every subtotal proposal on one
given original assignment, including the preserved low memory and the
placement of the processor's startup arena. -/
def UncheckedCandidate.ReturnedFinish {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena) : Prop :=
  ∀ (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) raw t, let rr := canonicalReports X.assigned pass
    let team := X.team rr raw t
    let a := (X.candidate rr raw).1 t
    let mac := install gen n team.routines
    ∃ receipt : PositiveFields.FinishInput t rows width team.pub mac (cellBank team.pub mac a.2.val.2.1 a.2.val.2.2)
      a.2.val.2.2 (p.withSubtotals raw).tallyWords,
      receipt.post=(layout t).after ∧ (∀ j<(layout t).after.start, j≠(team.pub 0).val+35 →
        receipt.selected j=a.2.val.2.2 j) ∧ (team.pub 0).val=(arena t).frame ∧ (arena t).next≤(layout t).cube.header.header


/-- Choose each actual selected-operand return once and retain its protected
low words together with the checked numerical row it reported. -/
theorem UncheckedCandidate.completeReturned {axes box lanes selectors symbols n w teams dim width reserve groups cap : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen n w teams dim width) (p : PositiveFields reserve axes groups cap teams dim width)
    (rows : Fin teams → Fin dim → ℕ) (layout : Fin teams → SignedTaskArena.Layout) (arena : Fin teams → StartupArena)
    (pass : ∀ t c, c ∈ X.assigned t → c.Passing w n) (received : X.ReturnedFinish p rows layout arena)
    (room : width ≤ w) (rowBounds : ∀ t c, rows t c < 2^width) (sumBounds : ∀ c, ∑ t,rows t c < 2^w) :
    ∃ H : X.Completion p, H.rows=rows ∧ ∀ raw t,H.Protected X raw t (layout t) (arena t) := by
  choose start evidence using received pass
  let H : X.Completion p := ⟨pass,rows,start,room,rowBounds,sumBounds⟩
  refine ⟨H,rfl,?_⟩
  intro raw t
  obtain ⟨post,retained,frame,place⟩ := evidence raw t
  exact ⟨post,retained,frame,place⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReportVisitWords

/-! # Source reports on the returned control memory and the native cell stream -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open VPVNP.BurstRAM Packing RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator.OpenSuffix
open DiagonalTallyAllocation

variable {l k : ReportLayout} {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {mem : Memory w} {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {q : ReportCursor}

/-- Read the actual grouped headers and delivered one-copy words after the
four native controls, on every proposed assignment in the reindexed source
directory. The report assignment can change every selectable bit. -/
theorem received_source_after_controls (d : BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (sortWidth : ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (ret : Returns controls pub mac s mem) (src : List (ReportCell k)) :
    let H : Inputs := ⟨d,BundleDirectory.groups owner fun j => (source j).header,sortWidth,rows⟩
    let raw := hostImage (pub 0).val (readings mem)
    let cs := directoryCells d rows l owner source (grouped d owner source raw) counts
    H.ReturnImage ret → Bindings pre d rows l → rows.Room w → l.ScannerControls raw →
    l.control+28 ≤ banks.bankStart → (l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control) →
    (∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered l description raw ∧ (source j).SiteRoom l w description) →
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride → SameReportCells cs src →
    ∀ z : ReportAssignments src, ∀ c ∈ z.val, c.Received w description (readings ret.val.2.2) := by
  intro H raw cs image bind room words before separate delivered alloc intervals same z
  have original := physicalInput_owned d rows l owner source bind w description raw counts room words before separate
    delivered alloc intervals
  exact same.source_received _ (fun c hc => image.2.2.symm ▸ original.received c hc) z

end DiagonalTallyCellReports.ReportDirectory

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports

variable {T C : ℕ} {l : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)
    (src : (u : Fin T) → ReportAssignments (R.cells u))

/-- Per-team finite tapes for the proposed source rows, extended by false
beyond the reserved report stream. -/
noncomputable def sourceReportStream (u : Fin T) (p : ℕ) : Bool :=
  if h : p < (reportBits (R.cells u)).length then
    (reportAssignmentEquiv (R.cells u)).symm (src u) ⟨p,h⟩ else false

/-- At the true native owner and compact ordinal, the report chosen on the
entire global stream is the concrete cell of this team's proposal. -/
theorem reportedWithTape_source (u : Fin T) (i : Fin (R.cells u).length) :
    R.reportedWithTape (R.sourceReportStream src) (fun _ => 0) (R.order ⟨u,i⟩) =
      (src u).val.get (Fin.cast (src u).length.symm i) := by
  have same : cellsOfTape (R.cells u) ((reportAssignmentEquiv (R.cells u)).symm (src u))=(src u).val :=
    congrArg Subtype.val ((reportAssignmentEquiv (R.cells u)).apply_symm_apply (src u))
  let get (j : (u : Fin T) × Fin (R.cells u).length) :=
    (tapeCells (R.sourceReportStream src j.1) 0 (R.cells j.1)).get (Fin.cast (tapeCells_length ..).symm j.2)
  refine (congrArg get (R.order.symm_apply_apply ⟨u,i⟩)).trans ?_
  have equalGet : ∀ {xs ys : List (ReportCell l)}, xs=ys →
      ∀ (a : Fin xs.length) (b : Fin ys.length), a.val=b.val → xs.get a=ys.get b := by
    rintro xs _ rfl a b hv
    exact congrArg xs.get (Fin.ext hv)
  exact equalGet same _ _ rfl


end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end
