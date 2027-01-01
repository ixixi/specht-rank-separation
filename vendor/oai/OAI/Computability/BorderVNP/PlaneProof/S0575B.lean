module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0567B
public import OAI.Computability.BorderVNP.PlaneProof.S0561
public import OAI.Computability.BorderVNP.PlaneProof.S0490
public import OAI.Computability.BorderVNP.PlaneProof.S0566B
public import OAI.Computability.BorderVNP.PlaneProof.S0504
public import OAI.Computability.BorderVNP.PlaneProof.S0521
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0493B
public import OAI.Computability.BorderVNP.PlaneProof.S0510
public import OAI.Computability.BorderVNP.PlaneProof.S0418B
public import OAI.Computability.BorderVNP.PlaneProof.S0568B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReachedSparseInputs

/-! # Sparse packet submission on the exact reached public preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine BorderVNP.Cube ScheduleClock CellMacro.Generator
open CellDispatch CellPacket CellSparse
open scoped Classical

variable {R n w axes b h K s : ℕ} (id : TableEntry axes b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) {u : Fin (R+1)} (p : (U u).Prefix id)

local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "v" => visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv (U u).pub mac
  (v).reports.val.2.1 (v).reports.val.2.2).symm (v).arguments

/-- The patched memory and returned typed arguments are those of the
genuine preparation; both the originating logical row and its physical
compressed bits survive relocation along the stated native return. -/
theorem source_of_launched {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload := by
  change built=sparseMemory id U p at address
  subst built
  let data : SparseSource id U p := ⟨arg,decoded⟩
  exact ⟨data,rows,bits⟩

/-- The ownership, allocation, and sparse operand facts of the issued
native task survive the same memory identification. The clock can therefore
be checked on the very source used to reconstruct the private cell. -/
theorem source_of_recorded_launch {built : Memory w}
    (address : built=(stages).2.1.val.2.2)
    (arg : SparseCallInput (U u).pub built) (decoded : SparseArgumentCells n arg)
    (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    {Site : Type} (arena : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (places : ℕ → Placed Site) (geometry : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : ProducedRoster arena l raw places geometry extra arg)
    (saved : (m : Memory w) → SparseCallInput (U u).pub m → Prop) (more : saved built arg) :
    ∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload ∧
      ProducedRoster arena l raw places geometry extra data.source ∧ saved _ data.source := by
  change built=sparseMemory id U p at address
  subst built
  exact ⟨⟨arg,decoded⟩,rows,bits,roster,more⟩

/-- The suffix returned by the real argument patch ends at precisely the
final state of the positive prefix, even if that prefix's subsequent
private checks or reader entry reject. -/
theorem argument_returned_state : (v).arguments.val.2 = p.2.val.2 := by
  let F := SignedPrep.visitsEquiv id (U u).pub mac ((U u).pins p.1).val.2.1 ((U u).pins p.1).val.2.2
  calc
    _ = (F (F.symm p.2)).val.2 := (SignedPrep.visitsEquiv_outState id (U u).pub mac (v)).symm
    _ = _ := congrArg (fun z => z.val.2) (F.apply_symm_apply p.2)

/-- The same sparse physical submission already yields generated private
cells on the terminal prefix memory. The canonical report and sparse-word
readbacks are available before any independent private bank is selected. -/
theorem submitted_source_and_calls {built : Memory w} {bank : Bank w}
    (address : built=(stages).2.1.val.2.2) (arg : SparseCallInput (U u).pub built)
    (decoded : SparseArgumentCells n arg) (input : ℕ → CellInput) (payload : ℕ → List Bool)
    (rows : decoded.rows.cells=input) (bits : decoded.rows.payload=payload)
    (last : Returns (.block [Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) (U u).pub mac bank built)
    (returned : last.val.2=(v).arguments.val.2)
    (generated : ∃ c : GeneratedCells SparseExterior.driver n (U u).pub last.val.2.2,
      c.cell=input ∧ c.payload=decoded.rows.payload) :
    (∃ data : SparseSource id U p, data.logicalAt=input ∧ data.bytesAt=payload) ∧
    ∃ c : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2,
      c.cell=input ∧ c.payload=payload := by
  refine ⟨source_of_launched id U p address arg decoded input payload rows bits,?_⟩
  have ending := congrArg Prod.snd (returned.trans (argument_returned_state id U p))
  rw [←ending]
  obtain ⟨c,read,raw⟩ := generated
  exact ⟨c,read,raw.trans bits⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProducerMergeRows

/-! # The two real task headers on a returning signed report and fragment scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w description team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}
    {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

/-- Both the four supplemental control words and the seven typed task words
are the physical rows for the same compact owned ordinal after an arbitrary
signed report, real fragment sort, and native task builder. -/
theorem signed_producer_merge_rows {Site : Type} (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (patch : SparsePatch (w:=w) Site (R) (readings e.output))
    (controls : (R).Room w) (image : readings m=(R).published source)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (place : a.SparsePlacement frame ctl) (geomPhysical : SparseGeometry a f offsets ctl)
    {i : ℕ} (member : i<(R).before (readings e.output) (R).cells) :
    let raw := readings e.output
    let c := globalCell (R).toLayout raw i
    let o := Batch.produced (R) raw patch.placed patch.geometry patch.extra i
    raw ((R).offsets+2*(R).cables+c)+raw ((R).tails+c)=(patch.placed c).external.length →
      o.typed.Stored patch.built (R).tasks i ∧
      WordsAt (readings patch.built) ((R).four+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords] ∧
      o.placed.descriptorBase+(CellPacket.descriptors (prefixChunks o.placed)).length=o.layout.tail := by
  intro src c o wires
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r, prepareWrites_image] at returned
  have lowRead (z : ℕ) (below : z<banks.bankStart) (away : z≠rl.frame+35) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    exact (alloc.tape _ _).prepare_geometry_word _ _ below away
  have midRead (z : ℕ) (lower : a.before.merged≤z) (upper : z<a.before.limit) : readings r.val.2.2 z=readings m z := by
    rw [returned]
    apply writes_outside
    intro x hx
    rw [prepareWrites,List.mem_append] at hx
    rcases hx with yes|yes
    · rcases (alloc.tape _ _).outsideMiddle x yes with lo|hi
      · exact .inr (lo.trans lower)
      · have above : a.after.start≤a.after.packed := by
          simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
        exact .inl (upper.trans_le (alloc.preBefore.trans (above.trans hi)))
    · obtain rfl := List.mem_singleton.mp yes
      have frameLo := alloc.frameBefore
      have bank := alloc.bankBefore
      have middle : a.before.start≤a.before.merged := by
        simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
      exact .inr (by change rl.frame+35+1≤z; omega)
  have writer := a.cube.writer_order
  have order := a.sparse_order place.cells
  have base := place.beforeControl
  have below := place.beforeBank
  have above : a.cube.pairBase≤a.cube.cellBank := Nat.le_add_right ..
  have owners (j : ℕ) (hj : j<(R).cells) : (R).owner src j=(R).owner source j := by
    let addr := (R).banks+2*j
    have jlt : j<a.cube.cells := hj
    have start : addr < banks.bankStart := by dsimp only [addr]; change a.cube.hostDirectory+2*j<banks.bankStart; rw [physical]; omega
    have hi : addr < a.fragments.start := (physical ▸ start).trans_le (order.1.trans order.2.1)
    have after : a.cube.header.header ≤ addr := by dsimp only [addr]; change _ ≤ a.cube.hostDirectory+2*j; omega
    have clear : addr ≠ (f).control+29 := by
      have bound := geomPhysical.controller
      rw [geomPhysical.control]
      omega
    have beforeRow : readings m addr=source addr := by
      rw [image,CellControlRows.Layout.published]
      have away := controls.inputApart j hj addr (.inl rfl)
      rw [Function.update_of_ne (fun eq => away (.inr (.inr eq))),CellControlRows.image_outside _ _ le_rfl away]
    have earlier := geomPhysical.controller
    change src addr=source addr
    exact (e.original addr clear (Or.inl hi)).trans ((lowRead addr start (by rw [frameEq]; omega)).trans beforeRow)
  have lower : a.fragments.limit≤a.before.four := by
    have off : a.fragments.limit=a.before.tailWidths := rfl
    have bounds := a.before.ordered
    omega
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have held (j : ℕ) (hj : j<(R).before source (R).cells) (k : ℕ) (hk : k<4) :
      src ((R).four+4*j+k)=(R).published source ((R).four+4*j+k) := by
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le source (R).cells)
    have enough : a.cube.cells≤a.before.bound.cells := place.cells
    have bound := a.before.ordered.2.2.2.2.1
    let addr := (R).four+4*j+k
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have clear : addr ≠ (f).control+29 := by rw [geomPhysical.control]; omega
    change src addr=(R).published source addr
    rw [←image]
    exact (e.original addr clear (Or.inr (lower.trans lo))).trans (midRead addr (by have := a.before.ordered; omega) (by change a.before.four+4*j+k<a.before.limit; omega))
  have apart (j : ℕ) (hj : j<(R).before src (R).cells) (k : ℕ) (hk : k<4) : ¬(R).outputAt ((R).four+4*j+k) := by
    let addr := (R).four+4*j+k
    have jl : j<a.cube.cells := hj.trans_le ((R).before_le src (R).cells)
    have pay := a.before.ordered.2.2.2.2.1
    have num : a.cube.cells ≤ a.before.bound.cells := place.cells
    have lo : a.before.four≤addr := by change _ ≤ a.before.four+4*j+k; omega
    have high : addr < a.before.limit := by change a.before.four+4*j+k < _; omega
    change ¬(R).outputAt addr
    rintro (⟨x,_⟩|⟨idx,_,eqn⟩|eqn)
    · change a.before.limit+3*a.cube.cells ≤ addr at x
      omega
    · change addr=a.before.limit+3*idx at eqn
      omega
    · change addr=frame+90 at eqn
      omega
  have cellRange := (global_spec (R).toLayout src member).1
  have span : src ((R).sorted+(R).padded+((R).stops+c))-src ((R).sorted+(R).padded+c)-1=
      3*((patch.placed c).parts.length+3) := patch.span c cellRange
  exact Batch.producer_rows (R) source src patch.built patch.placed patch.geometry patch.extra controls patch.room
    patch.image owners held apart member (by change src ((R).sorted+(R).padded+c)<src ((R).sorted+(R).padded+((R).stops+c)); omega) span wires

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledVisitFinish

/-! # Source-sized finish of the actual signed native visits -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields Evaluator.ScheduleClock Crossing
open TeamScales CellPacketGeometry
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (tape_map)
set_option quotPrecheck false

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) {R : ℕ} (teamCount : a.cube.teams=R+1) (team : Fin a.cube.teams)
    (offsets ctl live ports : ℕ) (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
    (V : SignedPrep.Visits a.id pub mac s m)
    {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description p d B : ℕ}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {assigned : ℕ → ℕ}
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
local notation3 (prettyPrint := false) "X" => gadgetLookup a pub owner team.val demand A
local notation "head" => (pub 0).val
local notation3 (prettyPrint := false) "ctrl" => a.controlRows team.val head offsets ctl live ports
variable (src : SparseCallInput pub ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).2.1.val.2.2)
    {f : FragmentRows.Layout} {routed : ℕ → ℕ}
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned team.val description p d
      a.cube.teams a.p.parameters B src f routed (a.controlRows team.val (pub 0).val offsets ctl live ports)
      (readings ((argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments).1.val.2.2))
local notation3 (prettyPrint := false) "rs" => S.reportRows (team := Fin.cast teamCount team)
local notation3 (prettyPrint := false) "L" => S.layout
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube head A.axis.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

set_option maxHeartbeats 2100000 in
/-- At any supported return the physical ID scan and both actual sparse report
loops fit their selected phase charges. All counts are derived from the
same concrete task source and the original checked group-owner table. -/
theorem physicalPost_on_scheduled_visits {q : ReportCursor} {banks : CellBanks.Layout} {initialMem : ℕ → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams initialMem assigned)
    (image : GroupWeights.PhysicalImage weights initialMem a.cube.header.blocks a.cube.b a.cube.K a.cube.h
      decl label recv incoming) (stored : ∀ i : Fin a.cube.header.d, owner i = assigned ((teams).owners+i.val))
    (X₀ : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    (pass : (TeamBudget.Layout.mk (R+1) X₀ (teams).totals).Passes assigned)
    (seed : PreparedReportInput pub V.controls.val.2.2 rs q description)
    (alloc : ReportAllocation a.before a.after banks (L) rs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : (L).zeroAddr=a.cube.stop) (wpos : 0<w) (dim : (L).parameters+(L).gadgets≤2^w) (width : (L).countWidth≤w)
    (source : ∀ c∈rs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(ctrl).sorted) (sortedHi : (ctrl).sorted+(ctrl).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    (production : ProducedRoster a ctrl (readings (parts).1.val.2.2) S.places S.geometry S.extra src)
    {reserve axes groups hdrCap subt : ℕ} (startup : StartupArena)
    (fields : PositiveFields reserve axes groups hdrCap a.cube.teams a.dim subt)
    (initial : HeaderSeed a fields pub (rawAddress startup reserve axes groups hdrCap) team.val V.arguments.val.2.2)
    (headEq : head=startup.frame) (layout : (L).parameters=a.p.parameters ∧ (L).gadgets=a.p.report.gadgets)
    (vertices : (X).frame.count ≤ a.p.report.vertices)
    (digits : argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s ≤ a.p.report.cubeWidth)
    (ids : ∀ i,a.id (((X).visits i).entry demand)<(L).gadgets)
    (header : startup.header=PositiveFields.width reserve axes groups hdrCap a.cube.teams a.dim subt)
    (position : startup.next≤a.cube.header.header) (teamFit : a.cube.teams<2^w) (subtWidth : subt≤w)
    (call : Returns callOwnedCells pub mac V.arguments.val.2.1 V.arguments.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w p d B X₀
      ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊ readerTicks) :
    let P₀ := ⌈publicWork (a.cube.n+1) α batch length a.cube.teams⌉₊
    let L₀ := ⌈localWork (a.cube.n+1) logPower α ξ batch length a.cube.teams⌉₊
    let W := argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    let F := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s W
    let H₀ := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) team a P₀ L₀ F H₀
      pub mac call.val.2.1 call.val.2.2 z) := by
  intro P₀ L₀ W F H₀
  let units := (a.cube.header.d^(a.cube.n+1))^2+X₀+1
  let powers := a.cube.teams*(a.p.parameters*B)
  obtain ⟨_,_,_,_,clock⟩ := finish_on_supported_visits a team offsets ctl live ports owner demand A V
    seed alloc deck H openPlace openReady packet start count stride zero wpos dim width source sortedLo sortedHi ctlLo ctlHi
    place fit pointer controls nc nr cc space S.places S.geometry S.extra ⟨src,production⟩ startup fields initial
    headEq layout vertices digits ids header position teamFit subtWidth call z
  have measured := S.finish_sizes (team:=Fin.cast teamCount team)
  let bits := (reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports
  let tape := fun i => if h : i<(reportBits rs).length then bits ⟨i,h⟩ else false
  have same : teamWeighted (cellsOfTape rs bits)=teamWeighted rs := by
    change ((tapeCells tape 0 rs).map _).sum=_
    rw [tape_map tape (fun c => weightedCopies c.bundles) (fun c j => by simp [ReportCell.withTape,weightedCopies]) rs 0]
    rfl
  have nvisit := gadgetLookup_visited_le a pub owner R (Fin.cast teamCount team) demand A initialMem assigned
    scheduled image stored X₀ positive alphabet pass
  exact (clock (2^p+2^d) powers units (by simpa only [cellsOfTape,tapeCells_length] using measured.1)
    (same.le.trans measured.2) (Nat.succ_pos _)
    (nvisit.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)))).2 P₀ L₀ windows.sorts windows.powers windows.units

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedRawWriterInput

/-! # The raw schedule input of the signed seven-word publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open scoped Classical

set_option maxRecDepth 5500
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  (R X : ℕ) (start mid : Memory w)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  {ad : AdviceLayout} {f : BroadcastFrame} {z : Bank w} {saved : Memory w} (guess : ℕ → Bool)

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "pub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "loc" => privateLayout a.frame origin (ar).cables (ar).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (loc).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (tabs).livePairs
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad
local notation3 (prettyPrint := false) "result" => Directory.ISA.publish mid a.frame a.next (dir.directory pp lp)

/-- The actual signed boot, geometry, scalar controls and attained directory
supply the raw guard on any header declaration. No execution of the group
scheduler is needed to obtain its input. -/
theorem signed_raw_writer_input
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {I : Type*} [Fintype I] {host : I → Fin (ar).cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir pp lp (B).layout pub mid a.next host id size)
    {field : Pins.ProcessorFields (B).layout}
    (boot : BootHeaderState field f ad packet pub copy z saved)
    (resident : ∀ j<a.next, start j=Pins.preparedMemory (B).layout guess saved (B).layout.count j)
    (installed : packet.extension=ext) (dst : f.dst=a.broadcastBase) (len : (copy).length=a.header)
    (after : BootPins pub f packet.extension copy result) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (gapControl : ∀ i : Fin 28, readings start (control+i.val)=task.controls i.val)
    (placed : (loc).Image (readings start) dir.entries (readings mid)) (fit : (loc).Fits w (readings start))
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (count : f.teams=R+1) (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} {n link : ℕ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    SignedPrep.PinnedRawInput («ar» := ar) (D:=dir) («pp» := pp) («lp» := lp) («pub» := pub) (slotted:=mid) (base:=a.next)
      f prev fresh gates outputs width off ell control profile claims pad word R X := by
  have base : (pub 0).val=a.frame := (B).frameBase_word _ operands
  have before := signed_profile_pins a u slot packet guess base boot resident dst len
  have low : a.frame+112 ≤ a.broadcastBase := by unfold StartupArena.broadcastBase StartupArena.dense; omega
  have through : a.broadcastBase+a.header ≤ a.next := by unfold StartupArena.next StartupArena.hbase StartupArena.ibase; omega
  have controls : control+8<2^w :=
    (by omega : control+8 < (ar).header.header).trans
      ((LocalRow.header_le_publicBase ar).trans_lt (by have order := (ar).writer_order; omega))
  obtain ⟨header,pointer,dirHead,_⟩ := signed_publication_fields task dir a u slot packet other old
    origin raw team subtotal fresh profile.length gates outputs width off ell (ar).cellStride guess installed controls
    (by omega : 1<2^w) bounds.fields replay.stopFit room operands boot resident
  have small : Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride < 2^w := by
    let v := Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride
    change 32*(v+1)^4 < 2^w at room
    nlinarith only [room,Nat.zero_le (v^4),Nat.zero_le (v^3),Nat.zero_le (v^2)]
  have nc : dir.candidates < 2^w := by dsimp only [Directory.ISA.placementBound] at small; omega
  have tFit : dir.teams ≤ 2^w := dimension.1 ▸ (operands (B).layout.teams (by simp [PacketOperands.values])).le
  have pFit : dir.processors ≤ 2^w := dimension.2.1 ▸ (operands (B).layout.processors (by simp [PacketOperands.values])).le
  have lit : dir.literal < 2^w := dimension.2.2.1 ▸ operands (B).layout.literal (by simp [PacketOperands.values])
  have nd : a.next < 2^w := by
    have o : origin ≤ control := by dsimp only [controlsBase,bases]; omega
    omega
  obtain ⟨_,demand⟩ := decoded_demand_header dir B (task.routeBank a.frame other) a.next origin (ar).cables (ar).cells
    start dimension operands nd fields (resident_frames a u slot packet guess base boot resident).1 (base ▸ dirHead)
  have border : origin+(ar).cables*3 ≤ (ar).publicBase := by
    have bound : origin+(ar).cables*3 ≤ control := by dsimp only [controlsBase,bases]; omega
    exact bound.trans ((Nat.le_add_right _ _).trans (controlLo.trans (LocalRow.header_le_publicBase ar)))
  rw [installed] at before after
  apply writer.signed_pinned_input task old dir fresh gates outputs width off ell raw team subtotal profile claims pad word R X
    origin a.next gap start mid N cell aux siteID edgeID portID F original live net ids wireFit hk hb positive liveWidth
    bounds fields tail before
  · simpa only [base] using after
  · exact img
  · simpa only [base] using header
  · exact demand
  · simpa only [base] using pointer
  · exact gapControl
  · rw [base]; omega
  · rw [base,dst]; exact low
  · rw [dst,len]; exact through
  · exact span
  · exact border
  · simpa only [base] using placed
  · simpa only [base] using fit
  · exact ⟨tFit,pFit,(by have h := bounds.fields; omega),lit,(by have h:=replay.stopFit; have h' := (ar).writer_order; dsimp only [CubeArena.Layout.stop] at h; omega),
      (by dsimp only [Directory.ISA.placementBound] at small; omega)⟩
  · exact (dir.directory_length_le ..).trans_lt nc
  · exact sh
  · omega
  · exact two
  · simpa only [base] using replay
  · exact count
  · exact teams
  · exact budget
  · exact million
  · exact scaled
  · exact proc
  · exact bounds.block
  · exact bounds.fields
  · exact rawSpace
  · apply (route.tables ..).1
  · exact envelope

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
