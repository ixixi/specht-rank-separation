module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0514B
public import OAI.Computability.BorderVNP.PlaneProof.S0459B
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0340

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedLookupReports

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Signed table IDs survive every actual local report assignment -/

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- A cell publishes its guessed tail inside its receive bank. All remaining
report writes start in the pre-task or later descriptor allocation. -/
theorem ReportAllocation.bank_or_pre (h : ReportAllocation pre post banks l cs q)
    (seg : ReportWrite) (hs : seg ∈ cellWrites cs q) :
    seg.address+seg.data.length ≤ banks.bankStart+banks.cells*banks.stride ∨ pre.start ≤ seg.address := by
  rcases cellWrites_range cs q seg hs with streams|⟨c,hc,r⟩
  · right
    have a : pre.start ≤ pre.limit := by rw [pre.footprint]; omega
    have b := h.preBefore
    have p : post.start ≤ post.packed := by
      simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
    have t : post.packed ≤ post.refs := by unfold AfterTasks.refs; omega
    have u : post.refs ≤ post.descriptors := by unfold AfterTasks.descriptors; omega
    simp only [cursorRange,h.initial,ReportWrite.within] at streams
    omega
  · obtain ⟨base,room⟩ := h.receiving c hc
    have ordinal := Nat.mul_le_mul_right banks.stride (h.bankNumber c hc)
    rw [Nat.succ_mul] at ordinal
    change c.external = banks.bankStart+c.number*banks.stride at base
    simp only [cellRange,ReportWrite.within,h.widths,h.supplement,h.counters,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths] at r
    omega

/-- All reported assignments, including rows later rejected by their cells,
preserve each protected primary, incoming packet or fixed-deck operand. -/
theorem ReportAllocation.read_before_tasks (h : ReportAllocation pre post banks l cs q)
    {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (r : Returns prepareCellReports pub mac s m) (addr : ℕ)
    (clear : addr ≠ l.frame+35) (early : addr<banks.bankStart ∨
      (banks.bankStart+banks.cells*banks.stride ≤ addr ∧ addr<pre.start)) :
    r.val.2.2 addr=m addr := by
  let E := assignedReportReturnEquiv seed mac s
  let rows := E.symm r
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape = rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have actual : ReportAllocation pre post banks l rows.val q := same ▸ h.tape _ _
  have image := (assignedReportReturnEquiv_spec seed mac s rows).2
  change readings (E (E.symm r)).val.2.2=_ at image
  rw [E.apply_symm_apply,prepareWrites_image] at image
  apply Fin.ext
  change readings r.val.2.2 addr=readings m addr
  rw [image]
  apply writes_outside
  intro seg hs
  rcases List.mem_append.mp hs with cell|last
  · have lo := actual.aboveBankStart seg cell
    have gap := actual.bank_or_pre seg cell
    omega
  · rcases List.mem_singleton.mp last with rfl
    change addr<l.frame+35 ∨ l.frame+35+1 ≤ addr
    omega

end DiagonalTallyCellReports

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open RoutingISA.Evaluator BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (owner : Fin a.cube.header.d → ℕ) (team demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
local notation "X" => gadgetLookup a pub owner team demand A
local notation "deckEnd" => CubeConstants.arenaEnd a.cube.stop a.id

/-- At every actual report return the fixed cube ID, selected references, and
all their source words are the ones recovered on the original owned return. -/
theorem wordPrepared_on_reports (V : SignedPrep.Visits a.id pub mac s m)
    (H : OpenSuffix.Inputs)
    (prepared : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (packet : A.packetBase=a.cube.header.packetBase)
    (primary : (pub 0).val+112 ≤ a.cube.header.packetBase)
    (placement : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (frame : l.frame=(pub 0).val) (start : banks.bankStart=a.cube.cellBank)
    (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride) :
    CubePacket.WordPrepared X a.id pub V.reports.val.2.2 := by
  have past : a.cube.stop ≤ deckEnd := by simp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have locus {j : ℕ} (read : CubePacket.ReadAt X pub j) := gadgetLookup_readAt a pub owner team demand A packet read
  have controls := OpenSuffix.placed_words H a.cube a.before deckEnd X ready placement V.controls.property
    primary past a.constants_le_before (fun _ => locus)
  apply CubePacket.WordPrepared.transfer X prepared
  intro addr read
  refine Eq.trans (alloc.read_before_tasks seed mac _ V.reports addr ?_ ?_) (controls addr read)
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · have headEnd := alloc.frameBefore
      have banksEnd := a.literal_bounds.1
      omega
  · rcases locus read with ⟨j,hj,rfl⟩ | h | h
    · left
      have hr := alloc.frameBefore
      simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · exact Or.inl (start ▸ h.2)
    · right
      rw [start,count,stride,a.literal_bounds.1]
      exact ⟨h.1,h.2.trans_le a.constants_le_before⟩

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyMaterialize DiagonalTallyRAM

variable {w : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {a : SignedTaskArena.Layout} {banks : CellBanks.Layout}
    (alloc : ReportAllocation a.before a.after banks l cs q)

include alloc

/-- Reads of a report operand occupy a receive bank, an allocated supplement
word, or a post-task descriptor word. None intersects the fragment tables. -/
theorem ReportAllocation.signedOperand_region (addr : ℕ) (read : operandReads q.descriptors (cellOperands cs q) addr)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) :
    a.cube.cellBank ≤ addr ∧ (addr<a.fragments.start ∨ (a.fragments.limit≤addr ∧ addr<a.before.merged) ∨
      a.after.start≤addr) := by
  have cubeEnd := a.literal_bounds
  have zeroLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zero,cubeEnd.1]
  have zeroHi : l.zeroAddr<a.before.start := by rw [zero]; omega
  have loc := alloc.read_extent zeroLo zeroHi read
  have pp : a.after.start ≤ a.after.packed := by
    simp only [AfterTasks.packed,AfterTasks.ids,AfterTasks.lookupRefs,AfterTasks.lookupRows]; omega
  have base : a.fragments.limit=a.before.start := rfl
  have low : a.cube.stop < a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  refine ⟨start ▸ loc.1,?_⟩
  rcases cell_reads_covered cs q addr read with ⟨seg,hs,lo,hi⟩|rfl
  · have disjoint := alloc.bank_or_pre seg hs
    rw [start,count,stride,cubeEnd.1] at disjoint
    rcases loc.2.1 with small|big <;> omega
  · omega

variable {m : Memory w} {pub : Arg → Word w} {description : ℕ}
    (seed : PreparedReportInput pub m cs q description) (mac : TeamOpcode.Macros w 8) (s : Bank w)

/-- The true guessed owned-cell report supplies the exact descriptor inputs
and their count on its returning memory, for every possible proposed report. -/
theorem receivedOperands (r : Returns prepareCellReports pub mac s m)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zeroAddr : l.zeroAddr=a.cube.stop) (zero : (m l.zeroAddr).val=0) (wpos : 0<w)
    (dim : l.parameters+l.gadgets ≤ 2^w) (width : l.countWidth ≤ w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w) :
    let rr := cellsOfTape cs ((reportReturnEquiv seed mac s).symm r)
    supplied r.val.2.2 (cellEnd rr q) q.descriptors (cellOperands rr q) ∧
      (r.val.2.2 ((pub 0).val+35)).val=(cellOperands rr q).length := by
  let E := reportReturnEquiv seed mac s
  intro rr
  have lo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by rw [start,count,stride,zeroAddr,a.literal_bounds.1]
  have hi : l.zeroAddr<a.before.start := zeroAddr ▸ (Nat.le_add_right a.cube.stop 1).trans_lt a.literal_bounds.2
  have got := reportReturnEquiv_supplied alloc seed mac s (E.symm r) lo hi zero wpos dim width source
  have post := (reportReturnEquiv_spec seed mac s (E.symm r)).2.2
  change supplied (E (E.symm r)).val.2.2 _ _ _ at got
  change readings (E (E.symm r)).val.2.2=_ at post
  rw [E.apply_symm_apply] at got post
  refine ⟨got,?_⟩
  change readings r.val.2.2 ((pub 0).val+35)=_
  rw [seed.framePointer,post,Function.update_self]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedReportReconstruction

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The actual control, returned report and typed-argument suffix of a reconstructed source path -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports

variable {w dim b h K s : ℕ} (id : TableEntry dim b h K s → ℕ)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {start : Bank w} {initial : Memory w}

/-- The inverse of the fitted report traversal preserves the actual full
return at all three final cuts, including its chosen report stream. -/
theorem visits_rebuilt_tail (sched : Returns (schedule dim K h) pub mac start initial)
    (empty : sched.val.1.flatMap TeamRAM.Event.choices=[])
    (r : Returns route pub mac sched.val.2.1 sched.val.2.2)
    (c : Returns (CubeConstants.install id) pub mac r.val.2.1 r.val.2.2)
    (o : Returns (TeamRows.ownedGroups dim b h K s) pub mac c.val.2.1 c.val.2.2)
    (ctl : Returns controls pub mac o.val.2.1 o.val.2.2)
    (d : LocalReportData pub mac o.val.2.1 o.val.2.2) (rows : ReportAssignments d.cells) :
    let report := assignedReportReturnEquiv (d.seed ctl) mac ctl.val.2.1 rows
    let args := (arguments_returns (d.argumentsFit ctl rows)).some
    let tail := (fittedReportTailEquiv ctl (d.seed ctl) (d.argumentsFit ctl)).symm rows
    let full := (fixedScheduleEquiv id sched empty) ⟨r,(inputCut id pub mac c).symm ⟨o,tail⟩⟩
    let v := (visitsEquiv id pub mac start initial).symm full
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro report args tail full v
  have eqn := visits_rebuilt id sched empty r c o tail
  exact congrArg (fun x : Visits id pub mac start initial => (x.controls.val,x.reports.val,x.arguments.val)) eqn

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenSourceParameters

/-! # Scalar and directory parameters of the original selected source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- The five geometry directories that were serialized into the physical
signed-task parameters. -/
def Parameters.sourceDirectories (p : Parameters) : GeometryDirectories :=
  ⟨p.sorted,p.padded,p.stops,p.bundlePayload,p.bundleInverse⟩

end RoutingISA.SignedTaskArena

namespace Diagonal

open Branch Crossing Cover Packing ExternalSew PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamScales Filter DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins VPVNP VPVNP.BurstRAM
open RoutingISA RoutingISA.SignedTaskArena RoutingISA.CubeArena TeamContraction TeamContraction.JointHeader
open TeamContraction.ProcessorSlots GeometryAdvice _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- Recovering the directory and counts from the deployed layout yields
the very physical parameters used by the canonical report source. -/
theorem JointSchedule.frozenSignedTask_sourceParameters (l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) :
    let sa := b.frozenSignedTask cube (l+1) l size headerFactor initial dir profile ceiling outputs field dirs
    physicalParameters sa.cube sa.p.sourceDirectories (l+1) sa.p.report.bundles sa.p.report.marked
      (pairedTableParameters (l+1) size) (Nat.clog 2 (stretch b.ρ (l+1)*(2*l+1)+1))
      (Fintype.card (G.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.word (l+1)) sa.p.siteWidth sa.p.bodyCap = sa.p := rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportArena

/-! # Identifying the issued signed report arena with the frozen task's cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Cover Crossing Epoch PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Packing RoutingISA TeamScales _root_.OAI.Computability.BorderVNP.Cube GeometryAdvice TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m} {S : SiteSchedule G}
    {extra E dlog Q A B j : ℕ} (cube : FixedCube K) {s : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The finite numbering of the attained geometry and the frozen physical
lengths define the same routed packet, vertex and receiving-cell banks. -/
theorem JointSchedule.frozenSignedTask_reportCube (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    (b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs).cube =
      (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

/-- The complete signed task also agrees. Both forms use the very same
finite scalar numbering and length-only report reservation. -/
theorem JointSchedule.frozenSignedTask_reportLayout (k size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (reserve ceiling outputs field : ℕ) (dirs : SignedTaskArena.GeometryDirectories)
    {r R d T cells : ℕ} (length : r=stretch b.ρ (k+1))
    (level : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=d+1)
    (epochsEq : T=epochs s.τ (k+1)) (teams : R=b.physical.teamsPred (k+1))
    (number : (Epoch.Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells) :
    let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling outputs field (b.physical.word (k+1))
    let frozen := b.frozenSignedTask cube (k+1) k size headerFactor initial dir reserve ceiling outputs field dirs
    let reported := (CubeArena.selectedSizes base (alphabet s.α (k+1)) ((R+1)*exterior ((s.τ:ℝ)/5) r (k+1))
        cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Epoch.Cube D) (d+1)))
        dir.candidates (R+1) r (k+1) reserve).selected cube.pred cube.b cube.h cube.copies cube.width
    frozen=⟨reported,cube.cubeID G,frozen.p⟩ := by
  have count : cells=CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d+1) T) := by
    simpa only [CoverScale.sites,Fintype.card_fin] using (Fintype.card_congr number).symm
  dsimp only [frozenSignedTask]
  rw [←length,level,←epochsEq,←teams,count]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedGeometryProfile

/-! # The actual full geometry return for a fixed booted private pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

/-- The full return consumed by the frozen packet verifier uses this exact
private pin and reconstructs exactly this native register/memory pair. Its
clock, output row and saved data are read on that same trace. -/
theorem BootedPinStart.profileReturnAt {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
      run.val.2=geo.val.2 ∧ run.val.1.flatMap TeamRAM.Event.choices=List.ofFn g ∧
      traceCost run.val.1=B.used+traceCost (B.pins g).val.1+traceCost geo.val.1 ∧
      traceCost run.val.1≤time ∧ signedWeight run.val.1=1 ∧ resident g geo.val.2.2 ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨full,_⟩ := B.fullGeometryReturn g geo
  obtain ⟨choice,obs⟩ := paths.outputs (paths.passes.mp ⟨full⟩)
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨same,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) choice (fun a => (obs a).1) g geo
  have kept := paths.memory (choice g) g (obs g).1
  exact ⟨choice g,same,(obs g).1,cost,(obs g).2.1,(obs g).2.2.1,same ▸ kept,same ▸ (obs g).2.2.2⟩

/-- Read a proved property of all complete startup returns on the particular
physical geometry return. The same private digits still witness the profile's
resident input, even when the property depends on the returned registers. -/
theorem BootedPinStart.allReturns_on_pin {o time dest : ℕ} {ok : Prop} {words : Fin o → ℕ}
    {resident : (Fin (L).guessWidth → Bool) → Memory w → Prop}
    (paths : ProfilePaths (withStartup pinGeometry) (L).guessWidth (pub u) installed (regs u) initial ok
      time dest words resident) (Q : Bank w → Memory w → Prop)
    (every : ∀ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, Q run.val.2.1 run.val.2.2)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    Q geo.val.2.1 geo.val.2.2 ∧ resident g geo.val.2.2 ∧
      B.used+traceCost (B.pins g).val.1+traceCost geo.val.1≤time ∧
      ∀ i, readings geo.val.2.2 (dest+i.val)=words i := by
  obtain ⟨run,same,_,cost,clock,_,saved,read⟩ := B.profileReturnAt paths g geo
  exact ⟨same ▸ every run,saved,cost ▸ clock,read⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
