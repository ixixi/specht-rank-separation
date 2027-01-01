module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0443
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0264
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0458
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0434B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0439B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeTraversalLow

/-! # Original geometry through the complete native field traversal

Every actual private role trace preserves the packed words below its subtotal.
The complete owned-group program writes the physical vertex count at frame
slot 46. The preceding fixed deck installer writes above the entire input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks
open BorderVNP.Cube.TeamRowSources BorderVNP.Cube.Tally VPVNP.BurstRAM RoutingISA
open DiagonalTallyPacketEmit (Frame)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0443 (low_banks)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0458B (setup_transfer)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {w n blocks b h K s : ℕ} {l : TeamRowPrepare.Layout} {A : Data n l.d blocks b h K s}
variable {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ} {rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {original mt : Memory w} {r t : Bank w} {es : List (TeamRAM.Event w)}
variable (P : PhysicalSetup A owner power base stop actual claimed rows pub original)

include P in
/-- Every returning traversal retains all original geometry below its local
subtotal, except the genuine final store of the vertex count. -/
theorem native_return_low (run : Runs pub mac (ownedGroups n b h K s) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  let J (mem : Memory w) := ∀ a < actual, mem a=original a
  obtain ⟨H,_,_,before,finish⟩ := native_return_induction P J (fun _ _ => rfl)
    (fun v _ _ _ _ _ own same cur prep role old a low => (role_low P v own same cur prep role a low).trans (old a low)) run
  intro a low distinct
  rw [finish]
  exact (publishVertexCount_other _ _ _ _ distinct).trans (before a low)

variable {F : Type*} [Fintype F] (table : TableEntry n b h K s → F) (f : Frame) (fresh : ℕ)
local notation "ptr" => CubeConstants.idBase fresh n b h K s

include P in
/-- The original geometric word is unchanged through both the fixed table
initializer and the entire variable-length private traversal on every return. -/
theorem install_groups_low
    (place : deckStart l power n stop ≤ fresh)
    (address : CubeConstants.arenaEnd fresh (CubeDeck.entry table)<2^w)
    (wide : CubeDeck.minimumWidth F n b h K s ≤ w)
    (fields : CubeConstants.Fields (CubeConstants.inArena f fresh n b h K s) (pub 0).val ptr (readings original))
    (run : Runs pub mac (installGroups table) r original es t mt) :
    ∀ a < actual, a ≠ l.frame+46 → mt a=original a := by
  obtain ⟨_,_,u,start,_,_,installed,⟨groups⟩,_,same⟩ := install_groups_sound P table f fresh place address wide fields run
  have across := native_return_low (setup_transfer P same) groups.runs
  obtain ⟨low,pack,single⟩ := low_banks P
  have stopLe : stop ≤ fresh := (le_max_left ..).trans place
  have baseLe : base ≤ stop := (Nat.le_add_right ..).trans P.capacity
  have room : (pub 0).val+112 ≤ fresh := by
    change readings pub 0+112 ≤ fresh
    rw [P.seed.frame]
    exact P.allocation.frame.trans (pack.trans (single.trans (baseLe.trans stopLe)))
  obtain ⟨_,_,_,boot,_,_,keep,_⟩ := CubeDeck.install_run table f fresh pub mac r original room address wide fields
  obtain ⟨_,_,rfl⟩ := installed.unique_of_deterministic (detOfUnsigned _ (CubeConstants.install_unsigned _).1) boot
  intro a ha ne
  exact (across a ha ne).trans (keep a (ha.trans_le (low.trans (pack.trans (single.trans (baseLe.trans stopLe))))))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenSuffix

/-! # Physical cube operands across the four instructions following ownership

The padding test reads memory without changing it. The host scatter writes
only its owned cable intervals. The stable bundle directory writes ranges and
bundle rows. The control producer writes the four- and six-word owned tables
and frame word 90. These actual images leave the cube operands available
before the subsequent private report preparation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OpenSuffix

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube Packing

/-- The four fixed instructions following the completed native vertex scan. -/
def code : Code := .block [Padding.verify,HostScatter.program,BundleDirectory.program,CellControlRows.program]

/-- Actual marker-sorted bundle groups and the true tables addressed by the suffix. -/
structure Inputs where
  /-- The stable producer's input and output addresses. -/
  bundles : BundleDirectory.Layout
  /-- Original six-word headers in each cell's sorted order. -/
  groups : ℕ → List BottomReports.BundleHeader
  /-- Width of the physical sorted array. -/
  sortWidth : ℕ
  /-- Addresses of the six-word and four-word per-owned-cell control rows. -/
  control : CellControlRows.Layout

variable {w : ℕ} (H : Inputs) (base : ℕ) (initial : ℕ → ℕ)

/-- The real cable copy into the endpoint cells, after the read-only padding test. -/
def hostImage :=
  let host := HostScatter.Layout.fromFrame base initial
  host.prefix initial host.count

/-- The marker-free bundle table and range stores occur after the cable copies. -/
def Inputs.bundleImage := H.bundles.image H.groups (hostImage base initial) H.bundles.cells

/-- Final image includes the common owned-cell count published in frame word 90. -/
def Inputs.image := H.control.published (H.bundleImage base initial)

/-- Numerical and physical input premises of the four native subroutines, using
the actual preceding writer's image at each boundary. -/
structure Ready (w : ℕ) : Prop where
  paddingHeader : Padding.HeaderFits w base initial
  padding : (Padding.Layout.fromFrame base initial).Fits w initial
  host : (HostScatter.Layout.fromFrame base initial).Fits w initial
  frameRoom : base+94 < 2^w
  headerRoom : initial (base+63)+8 < 2^w
  bundleLoaded : H.bundles.loaded base (hostImage base initial)
  bundleFit : H.bundles.Fits w H.sortWidth
  sections : H.bundles.Sections H.groups H.sortWidth (hostImage base initial)
  total : BundleDirectory.«prefix» H.groups H.bundles.cells=H.bundles.bundles
  controlBase : H.control.frame=base
  fields : H.control.Fields (H.bundleImage base initial)
  controls : H.control.Room w

/-- Chronological bound on this suffix, charging the true local widths and group counts. -/
def Inputs.cost :=
  let p := Padding.Layout.fromFrame base initial
  let h := HostScatter.Layout.fromFrame base initial
  p.budget initial + (68+82*h.count+22*h.incident initial +
    (BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1 +
      (CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots)))

variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

/-- The four actual programs return exactly when the checked padding is valid,
and every successful chronology produces the same computed word image. -/
theorem run (ready : Ready H (pub 0).val (readings mem) w) :
    TestRun pub mac code s mem (H.cost (pub 0).val (readings mem))
      ((Padding.Layout.fromFrame (pub 0).val (readings mem)).Valid (readings mem))
      (fun z => z.mem=H.image (pub 0).val (readings mem)) := by
  let init := readings mem
  let pos := (pub 0).val
  let host := HostScatter.Layout.fromFrame pos init
  let bound := 68+82*host.count+22*host.incident init
  let bundleCost := BundleDirectory.setup.slots+16*H.bundles.cells+30*H.bundles.bundles+1
  let ctlCost := CellControlRows.setup.slots+H.control.cells*(CellControlRows.body.slots+1)+1+CellControlRows.finish.slots
  let write (t : Bank w) (mt : Memory w) (eq : readings mt=H.bundleImage pos init) :
      BoundedRun pub mac CellControlRows.program t mt ctlCost (fun z => z.mem=H.image pos init) := by
    have r := CellControlRows.program_run pub mac t mt H.control ready.controlBase.symm (eq ▸ ready.fields) ready.controls
    exact r.mono le_rfl (fun _ hz => hz.trans (congrArg H.control.published eq))
  have next (t : Bank w) (mt : Memory w) (eq : readings mt=hostImage pos init) :
      BoundedRun pub mac (.seq BundleDirectory.program CellControlRows.program) t mt (bundleCost+ctlCost)
        (fun z => z.mem=H.image pos init) := by
    have r := BundleDirectory.program_runs pub mac t mt H.bundles H.groups (eq ▸ ready.bundleLoaded)
      ready.bundleFit (eq ▸ ready.sections) ready.total
    exact r.seq (fun u mu he => write u mu (he.trans (congrArg (fun x => H.bundles.image H.groups x H.bundles.cells) eq)))
  have cable (t : Bank w) (mt : Memory w) (eq : readings mt=init) :
      BoundedRun pub mac (.seq HostScatter.program (.seq BundleDirectory.program CellControlRows.program)) t mt
        (bound+(bundleCost+ctlCost)) (fun z => z.mem=H.image pos init) := by
    have r := HostScatter.run_fromFrame pub mac t mt (eq ▸ ready.host) ready.frameRoom (eq ▸ ready.headerRoom)
    rw [eq] at r
    exact r.seq (fun u mu he => next u mu he.2.2)
  have pad := Padding.test_verify pub mac s mem pos rfl ready.paddingHeader ready.padding
  apply (pad.seq (fun t mt h => (cable t mt h).asTest (by decide))).mono le_rfl (by simp only [and_true,pos]) (fun _ h => h)

/-- An address outside the actual host-cable intervals, both bundle tables and
both control tables plus the published count survives the entire suffix. -/
theorem image_outside (a : ℕ)
    (cables : let h := HostScatter.Layout.fromFrame base initial
      ∀ i < h.count, ∀ side, h.Owned initial i side → a < h.dest initial i side ∨ h.dest initial i side+h.width initial i ≤ a)
    (ranges : a < H.bundles.ranges ∨ H.bundles.ranges+2*H.bundles.cells ≤ a)
    (rows : a < H.bundles.output ∨ H.bundles.output+6*BundleDirectory.«prefix» H.groups H.bundles.cells ≤ a)
    (ctrl : ¬H.control.outputs a) : H.image base initial a=initial a := by
  have count : a≠H.control.frame+90 := fun eq => ctrl (.inr (.inr eq))
  rw [Inputs.image,CellControlRows.Layout.published,Function.update_of_ne count,CellControlRows.image_outside H.control _ le_rfl ctrl,
    Inputs.bundleImage,H.bundles.image_outside H.groups _ H.bundles.cells a ranges rows]
  exact HostScatter.Layout.prefix_outside _ _ _ _ cables

/-- The four actual output arrays of the bundle and control producers begin
at or above the end of the immutable cube deck. -/
structure AfterDeck (deckEnd : ℕ) : Prop where
  ranges : deckEnd ≤ H.bundles.ranges
  bundles : deckEnd ≤ H.bundles.output
  four : deckEnd ≤ H.control.four
  six : deckEnd ≤ H.control.six

/-- The length-only report and task allocation places these four arrays after
the installed cube deck, for all possible reached local lengths. -/
theorem afterDeck_of_allocation {deckEnd : ℕ} (a : DiagonalTallyAllocation.BeforeTasks)
    (allocated : deckEnd ≤ a.start) (range : H.bundles.ranges=a.ranges) (bundle : H.bundles.output=a.bundleTable)
    (four : H.control.four=a.four) (six : H.control.six=a.six) : AfterDeck H deckEnd := by
  constructor
  all_goals
    simp only [range,bundle,four,six,DiagonalTallyAllocation.BeforeTasks.bundleTable,
    DiagonalTallyAllocation.BeforeTasks.ranges,DiagonalTallyAllocation.BeforeTasks.six,
    DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
    DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
    DiagonalTallyAllocation.BeforeTasks.tailWidths]
    omega

variable {F : Type*} [Fintype F] {n b h K d : ℕ}
variable (P : CubePacket.Inputs n b h K d F) (a : CubeArena.Layout) (deckEnd : ℕ)

omit [Fintype F] in
/-- Every genuine returning path of the four-stage suffix preserves the cube's
actual addressed words. The host writes only inside its assigned receiving cells.
The two row producers write above the deck and publish only frame word 90. -/
theorem cube_words (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : ∀ x, CubePacket.ReadAt P pub x → mt x=mem x := by
  have image : readings mt = H.image (pub 0).val (readings mem) := ((run H ready).sound returned).2
  have first : a.header.packetBase ≤ a.cellBank := by
    have p : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right ..
    have row := a.separated
    have last : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
    omega
  have cellsEnd : a.cellBank ≤ a.stop := Nat.le_add_right ..
  intro x hx
  have marked := location x hx
  have whereAt : (x<a.cellBank ∨ a.stop ≤ x) ∧ x<deckEnd ∧ x ≠ (pub 0).val+90 := by
    rcases marked with ⟨j,hj,rfl⟩ | ⟨lo,hi⟩ | ⟨lo,hi⟩
    · simp [CubePacket.frameWords] at hj; omega
    · omega
    · omega
  apply Fin.ext
  change readings mt x = readings mem x
  rw [image]
  apply image_outside H (pub 0).val (readings mem) x
  · dsimp only
    intro i hi side own
    obtain ⟨start,endAt⟩ := hostDest i hi side own
    rcases whereAt.1 with lt|le
    · exact .inl (lt.trans_le start)
    · exact .inr (endAt.trans le)
  · exact .inl (whereAt.2.1.trans_le allocated.ranges)
  · exact .inl (whereAt.2.1.trans_le allocated.bundles)
  · have four := allocated.four
    have six := allocated.six
    have eq := ready.controlBase
    simp only [CellControlRows.Layout.outputs,eq]
    omega

/-- The lookup precondition produced by the genuine owned-group return still
holds after padding, cable scatter, stable bundle compaction and cell controls. -/
theorem preserve (original : CubePacket.Prepared P pub mem) (ready : Ready H (pub 0).val (readings mem) w)
    {es t mt} (returned : Runs pub mac code s mem es t mt)
    (low : (pub 0).val+112 ≤ a.header.packetBase) (past : a.stop ≤ deckEnd)
    (location : ∀ x, CubePacket.ReadAt P pub x →
      (∃ j ∈ CubePacket.frameWords, x=(pub 0).val+j) ∨
        (a.header.packetBase ≤ x ∧ x<a.cellBank) ∨ (a.stop ≤ x ∧ x<deckEnd))
    (hostDest : let host := HostScatter.Layout.fromFrame (pub 0).val (readings mem)
      ∀ i < host.count, ∀ side, host.Owned (readings mem) i side →
        a.cellBank ≤ host.dest (readings mem) i side ∧ host.dest (readings mem) i side+host.width (readings mem) i ≤ a.stop)
    (allocated : AfterDeck H deckEnd) : CubePacket.Prepared P pub mt :=
  original.transfer P (cube_words H P a deckEnd ready returned low past location hostDest allocated)

end FiniteEvaluator.OpenSuffix

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedTaskSource

/-! # Persistent report operands through the actual signed-task allocation and calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports DiagonalTallyMaterialize
open CellPacket.Supplement.Batch TypedTaskBuilder

/-- The actual zero and one literal addresses are the first two words after the last
host bank. Both precede every pre-task header, counter and supplement. -/
theorem Layout.literal_bounds (a : Layout) :
    a.cube.cellBank+a.cube.cells*a.cube.cellStride=a.cube.stop ∧ a.cube.stop+1<a.before.start := by
  refine ⟨rfl,?_⟩
  apply lt_of_lt_of_le _ a.constants_le_before
  simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
  omega

/-- The three-word global calls and seven-word compact tasks begin above the merged
counters. The last burst window ends exactly at the post-task partition. -/
theorem Layout.task_bounds (a : Layout) (team frame offsets control : ℕ) :
    let task := a.tasks team frame offsets control
    a.before.merged ≤ task.calls ∧ a.before.merged ≤ task.tasks ∧
      task.bursts+task.burstStride*task.cells=a.after.start ∧ task.frame=frame := by
  have e : a.before.merged ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  exact ⟨e,e.trans (Nat.le_add_right ..),rfl,rfl⟩

/-- The native producer's exclusive descriptor endpoint is the actual sorted stop
marker. Its four reserved triples start exactly twelve words earlier, and the
merged-count output is indexed by the same global cell as the true task row. -/
theorem produced_addresses {Site : Type} {w : ℕ} (rows : CellControlRows.Layout)
    (mem : ℕ → ℕ) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room mem w) {i : ℕ} (hi : i < rows.before mem rows.cells)
    (span : ∀ c < rows.cells, mem (rows.sorted+rows.padded+(rows.stops+c))-mem (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3)) :
    let c := globalCell rows.toLayout mem i
    let o := produced rows mem p geom extra i
    o.layout.merged=rows.merged+c ∧ o.layout.tail+12=rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c)) ∧
      o.layout.tail+12 < rows.sorted+rows.padded ∧ rows.sorted ≤ o.layout.tail := by
  intro c o
  have cn : c < rows.cells := (global_spec rows.toLayout mem hi).1
  have len := span c cn
  have atLeast : 1 ≤ (p c).parts.length := by simp [CellPacket.Placed.parts,CellSparse.Packet.Source.plan]
  have rank := (room.ranks c cn).2
  change mem (rows.sorted+rows.padded+(rows.stops+c)) < rows.padded at rank
  change rows.merged+c=rows.merged+c ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12=_ ∧
    rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12+12<_ ∧
    rows.sorted ≤ rows.sorted+mem (rows.sorted+rows.padded+(rows.stops+c))-12
  omega

/-- The concrete producer's merged-count word and all twelve patched descriptor
words are outside the persistent cell operands. Frame 14 and 15 also survive both
prepasses, so the subsequent signed call run uses its real, bounded global directory. -/
theorem Layout.supplied_after_calls {w : ℕ} {Site : Type} (a : Layout) (team frame offsets control : ℕ)
    (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (l : ReportLayout) (cs : List (ReportCell l)) (q : ReportCursor)
    (alloc : ReportAllocation a.before a.after banks l cs q) (taskLayout : rows.toLayout=a.tasks team frame offsets control)
    (reportFrame : l.frame=frame) (reportZero : l.zeroAddr=a.cube.stop)
    (bankStart : banks.bankStart=a.cube.cellBank) (bankCount : banks.cells=a.cube.cells)
    (bankStride : banks.stride=a.cube.cellStride) (merged : rows.merged=a.before.merged)
    (sortedLo : rows.frame+16 ≤ rows.sorted) (sortedHi : rows.sorted+rows.padded ≤ banks.bankStart)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (fp : (pub 0).val=rows.frame)
    (m m₁ : Memory w) (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (fields : rows.toLayout.Fields (readings m))
    (published : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((p c).parts.length+3))
    (old : supplied m (cellEnd cs q) q.descriptors (cellOperands cs q)) :
    let owned := produced rows (readings m) p geom extra
    let count := rows.before (readings m) rows.cells
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    rows.toLayout.Arenas (readings m) w (fun i => (owned i).typed) →
      ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf →
        supplied mf (cellEnd cs q) q.descriptors (cellOperands cs q) := by
  intro owned count patched mt ar s es t mf run
  have bounds := a.task_bounds team frame offsets control
  rw [←taskLayout] at bounds
  have frameEq : rows.frame=l.frame := bounds.2.2.2.trans reportFrame.symm
  have cellEq : rows.cells=a.cube.cells := by
    rw [taskLayout]
    rfl
  have below := a.literal_bounds
  have oldLo : banks.bankStart+banks.cells*banks.stride ≤ l.zeroAddr := by
    rw [reportZero,bankStart,bankCount,bankStride,below.1]
  have oldHi : l.zeroAddr<a.before.start := by rw [reportZero]; omega
  have head := alloc.frameBefore
  have bank := alloc.bankBefore
  have lower : a.before.start ≤ a.before.merged := by
    simp only [BeforeTasks.merged,BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  have mergedEnd : a.before.merged+a.before.bound.cells ≤ a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four]; omega
  have post := alloc.preBefore
  have bankCells := alloc.bankCells
  have addresses (i : ℕ) (hi : i < count) := produced_addresses rows (readings m) p geom extra room hi span
  have fix (j : ℕ) (hj : j<16) : mt ((pub 0).val+j)=m₁ ((pub 0).val+j) := by
    let z := (pub 0).val+j
    have limit : z<rows.calls := by have h := room.outputs.1; change rows.frame+112 ≤ rows.calls at h; dsimp [z]; omega
    have scr : z<rows.scratch := by have h := ar.calls; change rows.calls+3*rows.cells ≤ rows.scratch at h; omega
    have hp : patched z=m₁ z := preserve m₁ _ (i:=0) (Nat.zero_le count) z (fun k _ hk => by
      obtain ⟨mrg,_,_,tail⟩ := addresses k hk
      change z≠(owned k).layout.merged ∧ (z<(owned k).layout.tail ∨ (owned k).layout.tail+12 ≤ z)
      change (owned k).layout.merged=rows.merged+_ at mrg
      change rows.sorted ≤ (owned k).layout.tail at tail
      rw [merged] at mrg
      dsimp only [z]
      omega)
    have ht : mt z=patched z := TypedBatch.preserve patched _ (i:=0) (Nat.zero_le count) z
      (fun k _ hk => TypedTaskBuilder.below rows.toLayout (readings m) ar hk scr (.inl limit))
    exact ht.trans hp
  have frameAfter : CellDispatch.Frame.ofMemory pub mt=CellDispatch.Frame.ofMemory pub m₁ := by
    simp only [CellDispatch.Frame.ofMemory,show mt (pub 0).val=m₁ (pub 0).val from fix 0 (by decide),
      fix 14 (by decide),fix 15 (by decide)]
  have actual := dispatch_frame rows.toLayout (readings m) pub m₁ fp fields room published
  have fr := room.frame
  have callRoom := room.calls
  refine alloc.supplied_after_calls pub mac m m₁ rows.toLayout owned oldLo oldHi old published ar
    bounds.1 bounds.2.1 bounds.2.2.1.le frameEq ?_ (by rw [fp]; omega) ?_ run
  · intro i hi
    obtain ⟨eqn,_,cap,_⟩ := addresses i hi
    have hc := (global_spec rows.toLayout (readings m) hi).1
    change globalCell rows.toLayout (readings m) i < rows.cells at hc
    change (owned i).layout.merged=rows.merged+globalCell rows.toLayout (readings m) i at eqn
    rw [merged] at eqn
    exact ⟨by omega,by omega,cap.le.trans sortedHi⟩
  · change (CellDispatch.Frame.ofMemory pub mt).base+3*(CellDispatch.Frame.ofMemory pub mt).count ≤ 2^w
    rw [frameAfter,actual]
    exact callRoom.le

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteDirectoryPass

/-! # Native assignment of each receiving cell followed by the complete label-pair directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open BorderVNP.Cube VPVNP.BurstRAM LocalRow

variable (ar : Layout) (frame controls : ℕ) (axis : Fin (ar.n+1)) (R : ℕ)
local notation "banks" => ar.cellWriter frame controls axis
local notation "pairs" => ar.pairWriter frame
local notation "wl" => LocalRow.weightLayout ar frame axis.val
local notation "tl" => LocalRow.teamLayout ar R

/-- Select the first least-loaded physical team for the grouping digit of this cell's real label. -/
def Layout.receivingOwner (input : ℕ → ℕ) (c : ℕ) : Fin (R+1) :=
  TeamNative.owner R ((wl).weight input) ((wl).symbol input c)

/-- The postcondition of the two native directory stages, with all raw demand and pin words retained. -/
structure DirectoryImage (input scheduled after : ℕ → ℕ) : Prop where
  /-- The three-word label-pair directory, including all of its outside words. -/
  pairRows : PairDirectory.Image pairs ((banks).written scheduled (banks).cells) (pairs).count after
  /-- The physical owner and bank address for every placed cell. -/
  hostRows : ∀ c < ar.cells, after (ar.hostDirectory+c*2) = (ar.receivingOwner frame axis R input c).val ∧
    after (ar.hostDirectory+c*2+1) = ar.cellBank+c*ar.cellStride
  /-- All words below the secondary header remain as they were at the grouping exit. -/
  beforeHeader : ∀ j < ar.header.header, after j=scheduled j

private theorem Layout.pair_fields_after_cells (m : ℕ → ℕ)
    (old : (pairs).Fields m) (low : frame+112 ≤ ar.header.header) : (pairs).Fields ((banks).written m (banks).cells) := by
  obtain ⟨head,lab,grp,own,pair,host,rec,stop⟩ := ar.writer_order
  have earlier (j : ℕ) (h : j < ar.hostDirectory) :=
    (banks).written_outside m (banks).cells j (Or.inl h)
  constructor <;> first | exact (earlier _ (by change frame+56 < _; omega)).trans old.alphabet |
    exact (earlier _ (by change frame+59 < _; omega)).trans old.symbols |
    exact (earlier _ (by change frame+60 < _; omega)).trans old.axes |
    exact (earlier _ (by change frame+63 < _; omega)).trans old.header |
    exact (earlier _ (by change ar.header.header+7 < _; omega)).trans old.blocks |
    exact (earlier _ (by change frame+91 < _; omega)).trans old.table

/-- The group assignment's stored owners and actual chosen label words determine every receiving-team lookup. -/
theorem Layout.receivingOwner_eq (input scheduled : ℕ → ℕ)
    (res : GroupWeights.ScheduleResult wl tl input scheduled) (pos : 0 < ar.header.d)
    (c : ℕ) (hc : c < ar.cells) : (banks).owner scheduled c = (ar.receivingOwner frame axis R input c).val := by
  obtain ⟨_,lab,grp,_,_,_,_,_⟩ := ar.writer_order
  have ts : ar.groupWeights ≤ ar.teamTotals := Nat.le_add_right ..
  have keep := res.other (ar.publicBase+c)
    (fun _ _ => by change _ ≠ ar.groupWeights+_; omega)
    (fun _ => by change _ ≠ ar.teamTotals+_; omega)
    (fun _ _ => by change _ ≠ ar.ownerBase+_; omega)
  change scheduled (ar.ownerBase+(scheduled (ar.publicBase+c)/ar.header.d^axis.val)%ar.header.d) = _
  rw [keep]
  exact res.owners ((wl).symbol input c) (Nat.mod_lt _ pos)

/-- A true run of the cell-bank installer and the pair writer. Its cost is linear in the
number of cells plus the number of ordered label pairs times their dimension. -/
theorem Layout.directoryPass_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (input : ℕ → ℕ) (res : GroupWeights.ScheduleResult wl tl input (readings m))
    (base : (pub 0).val = frame) (cf : (banks).Fields (readings m)) (pf : (pairs).Fields (readings m))
    (two : 2 ≤ ar.header.d) (bank : 0 < Cube.Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (low : frame+112 ≤ ar.header.header) (ctl : controls+10 < ar.header.header) (room : ar.stop < 2^w) :
    BoundedRun pub mac (.seq CellBanks.install PairDirectory.directory) s m
      ((CellBanks.setup.slots+ar.cells*15+1)+(30+(pairs).count*(24+27*(ar.n+1))))
      (fun z => DirectoryImage ar frame controls axis R input (readings m) z.mem) := by
  have pos : 0 < ar.header.d := by omega
  have pairFit := ar.pairWriter_fits frame two bank low room
  have first := CellBanks.install_run pub mac banks s m base cf (ar.cellWriter_fits frame controls axis pos low ctl room)
  apply first.seq
  intro t mt hm
  change readings mt = (banks).written (readings m) (banks).cells at hm
  have fs := ar.pair_fields_after_cells frame controls axis (readings m) pf low
  rw [← hm] at fs
  obtain ⟨es,u,mu,run,_,_⟩ := PairDirectory.run_directory pub mac pairs t mt pairFit base fs
  obtain ⟨cost,im⟩ := PairDirectory.directory_image_of_run pub mac pairs pairFit base fs run
  have image := im.image
  change PairDirectory.Image pairs (readings mt) (pairs).count (readings mu) at image
  rw [hm] at image
  refine ⟨es,u,mu,run,cost,image,?_,?_⟩
  · intro c hc
    have h := (banks).written_at (readings m) (i:=(banks).cells) (c:=c) hc
    have start : (pairs).table+3*(pairs).count = ar.hostDirectory := by
      change ar.pairDirectory+3*(ar.alphabet*ar.alphabet) = ar.pairDirectory+3*ar.alphabet^2
      rw [pow_two]
    have word₀ := image.outside (ar.hostDirectory+c*2) (.inr (by omega))
    have word₁ := image.outside (ar.hostDirectory+c*2+1) (.inr (by omega))
    rw [Nat.mul_comm c 2] at word₀ word₁ ⊢
    exact ⟨word₀.trans (h.1.trans (ar.receivingOwner_eq frame controls axis R input _ res pos c hc)),word₁.trans h.2⟩
  · intro j hj
    obtain ⟨hh,lab,grp,own,pair,_,_,_⟩ := ar.writer_order
    exact (image.outside j (.inl (by change j < ar.pairDirectory; omega))).trans
      ((banks).written_outside _ _ j (.inl (by change j < ar.hostDirectory; omega)))

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end
