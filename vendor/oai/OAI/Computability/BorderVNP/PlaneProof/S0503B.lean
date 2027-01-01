module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0455B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0497
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0203
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0499
public import OAI.Computability.BorderVNP.PlaneProof.S0326

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCalibratedTable

/-! # Physical table widths and link capacity from the native group-prefix return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.RouteRecords

open Physical VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator

variable {l : GroupWeights.Layout} {teams : TeamNative.Layout} {orig : ℕ → ℕ}
variable {a blocks b K h w : ℕ} {decl : LengthDeclaration a l.groups}
variable {A : Type*} [Fintype A] {label : Fin l.cells → Label (a+1) l.groups} {recv : A → Fin l.cells} {width : A → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w}
variable {m mt : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual group guard in the native prefix bounds the total width of the physical records
and both directions of every routed link. No second execution of the guard is required. -/
theorem groupPrefix_table_room {α ξ : ℝ} {scale bits : ℕ} (calibrated : FitsLinksAt α ξ scale)
    (f : BroadcastFrame) (base : (pub 0).val = l.frame)
    (setup : GroupWeights.CheckedFrame l teams orig w (TeamScales.exterior ξ f.processors scale))
    (prefixRun : Runs pub mac (LocalRow.groupPrefix a bits) r m events t mt)
    (sched : GroupWeights.ScheduleResult l teams orig (readings mt))
    (image : GroupWeights.PhysicalImage l orig blocks b K h decl label recv width)
    (dir : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (order : Fin (dir.directory pp lp).length ≃ A)
    (sizes : ∀ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width = width (order i))
    (owner : ℕ → Fin (teams.r+1)) (group : Fin l.groups → Fin (teams.r+1))
    (cells : ∀ i : Fin (dir.directory pp lp).length, owner (dir.directory pp lp)[i.val].cell = group (label (recv (order i)) decl.1))
    (owners : ∀ x : Fin l.groups, readings mt (teams.owners+x.val) = (group x).val)
    (tab : TableLayout) (total : tab.count = (dir.directory pp lp).length+l.groups.choose 2)
    (teamCount : teams.r+1 = tab.teams) (hR : 2 < tab.teams) (senders : dir.teams = teams.r+1)
    (storage : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    (procs : 0 < dir.processors) (fields : 0 < dir.fields) (fields_le : dir.fields ≤ 2) (block : 0 < dir.block)
    (procEq : dir.processors = f.processors) (literal : dir.literal ≤ TeamScales.literal α scale)
    (teamRoom : (tab.teams : ℝ) ≤ (scale:ℝ)^(2*α)) (headerRoom : (f.header : ℝ) ≤ f.processors*(scale:ℝ)^(24/25:ℝ))
    (link : f.link = TeamScales.link ξ tab.teams scale) :
    let rows := combinedRow (dir.directory pp lp) owner blocks K h decl group
    tab.RowsFit w rows ∧ ∀ u v, f.header+Routing.legLoad hR (tab.widthMatrix rows) u v+
      Routing.legLoad hR (tab.widthMatrix rows) v u ≤ f.capacity := by
  intro rows
  obtain ⟨_,_,reg,_,guard⟩ := groupPrefix_budget_return prefixRun
  obtain ⟨inputs,fits⟩ := scheduled_budget_frame setup sched base
  let budget : TeamBudget.Layout := ⟨teams.r+1,TeamScales.exterior ξ f.processors scale,teams.totals⟩
  have passed := ((TeamBudget.check_test pub mac budget reg mt inputs fits).sound guard).1
  have volume : (∑ i : Fin (dir.directory pp lp).length, (dir.directory pp lp)[i.val].width) = ∑ x, width x := by
    simp_rw [sizes]
    exact order.sum_comp width
  have good := rowsFit_of_schedule dir pp lp procs fields storage owner group image sched passed (budgetLimit_fit fits)
    volume tab total teamCount senders
  exact ⟨good,capacity_of_budget_return calibrated pub mac reg mt sched image dir pp lp order sizes owner group cells owners
    tab total teamCount hR f procs fields fields_le block procEq literal teamRoom headerRoom link good inputs fits guard⟩

end Cube.RouteRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCanonicalWriters

/-! # Identifying native writer receipts across the physical teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical Transmission Packing.Directory

variable {w R : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout}
variable {pp lp pp' lp' : ℕ → ℕ × ℕ} {owner owner' : ℕ → Fin (R+1)}
variable {decl : LengthDeclaration a.n a.header.d} {group group' : Fin a.header.d → Fin (R+1)}
variable {pins : Pins.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}
variable {H : WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) pub mac r m es t mt}

/-- Receipts use only the genuine compacted delivery rows, the physical cells and the
greedy symbol owners. They transport to a common representative across all teams. -/
theorem ReturnedWriters.congr_tables (src : ReturnedWriters a D pp lp owner decl group pins H)
    (directory : D.directory pp lp = D.directory pp' lp')
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (placement : BankPlacement D pp' lp' I cell id width) (bounds : D.DestinationBounds)
    (same : ∀ c < a.cells, owner c = owner' c) (symbols : group = group') :
    ReturnedWriters a D pp' lp' owner' decl group' pins H := by
  subst group'
  have demand := DemandInput.congr_owner a R (src.emission.demand.congr_directory directory) placement bounds same
  have size := congrArg List.length directory
  refine ⟨⟨demand,src.emission.pinLayout,?_,?_,?_⟩,src.low,?_⟩
  · simpa only [← size] using src.emission.sharedFields
  · simpa only [← size] using src.emission.sharedFit
  · simpa only [← size] using src.emission.symbols
  · simpa only [← size] using src.written

/-- Every admitted local public schedule has a concrete return, with its own native entry
memories, precise choice of receiving cells and chronological clock. -/
theorem PublicSchedule.joint_forward {Team : Type*} {pp lp : Team → ℕ → ℕ × ℕ}
    {owner : Team → ℕ → Fin (R+1)} {group : Team → Fin a.header.d → Fin (R+1)} {pins : Team → Pins.Layout}
    {pub : Team → Arg → Word w} {mac : Team → TeamOpcode.Macros w 8} {reg : Team → Bank w} {mem : Team → Memory w}
    {ticks : Team → ℕ} {pass : Team → Prop}
    (schedule : ∀ u, PublicSchedule a D (pp u) (lp u) (owner u) decl (group u) (pins u) (pub u) (mac u)
      (reg u) (mem u) (ticks u) (pass u)) (allowed : ∀ u, pass u) :
    ∃ (log : Team → List (TeamRAM.Event w)) (regs : Team → Bank w) (final : Team → Memory w),
      ∃ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (reg u) (mem u) (log u) (regs u) (final u),
      ∀ u, ReturnedWriters a D (pp u) (lp u) (owner u) decl (group u) (pins u) (H u) ∧ traceCost (log u) ≤ ticks u := by
  choose logs regs final histories result using fun u => (schedule u).1 (allowed u)
  exact ⟨logs,regs,final,histories,result⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedClaimClock

/-! # Signed tally time and serialized words on every returning shared claim -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalTallyMaterialize DiagonalResidueRAM

/-- A single team's returning aligned program writes the bits of the sum
of the actual claims in the header. Other teams may have guessed arbitrary
rows and the sum is taken at the physical machine word width. -/
theorem aligned_return_claim {w : ℕ} (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (input : AlignedAllocationInput a pub m os xs p) {es t mt}
    (run : Runs pub mac alignedAllocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, ∀ j<w, mt ((a.bitFrame w).dst+(c*w+j)) =
      word w (((∑ i : Fin a.teams,claimWord (w:=w) a.frame xs i.val c).val.testBit j).toNat) := by
  obtain ⟨_,u,mu,align,_,image,_⟩ := alignTallies_runs pub mac s m _ _ input.seed.2.1 input.seed.2.2.1
    (by have := input.frameFit; omega) (Nat.le_add_left _ _)
  change readings mu = Function.update (readings m) ((pub 0).val+34) (a.fresh+2*a.count-2*a.count) at image
  rw [Nat.add_sub_cancel] at image
  have h := input.after_align image
  obtain ⟨v,mv,_,_,_,first,rest⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) align
  subst v
  subst mv
  obtain ⟨_,q,mq,alloc,_,out,dir,frame,ptr⟩ := allocateTallies_runs a pub mac u mu p h.seed h.fit h.frameFit
  obtain ⟨z,mz,_,_,_,first,ev⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,eq,mem⟩ := first.unique_of_deterministic (by decide) alloc
  subst z
  subst mz
  have source := a.source_after_allocation pub mu mq os xs p h.fit out dir frame ptr h.operands
    h.operandsDisjoint h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths
  have same := evaluateTallies_sound a pub mac q mq os xs p source ev
  obtain ⟨_,_,_,canonical,_,_,bits⟩ := evaluateTallies_runs a pub mac q mq os xs p source same
  obtain ⟨_,_,rfl⟩ := ev.unique_of_deterministic (by decide) canonical
  exact bits

end DiagonalTallyRAM

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyRAM DiagonalResidueRAM

/-- The real ID and cube-operand writer followed by the signed allocator has a
uniformly charged returning trace, even prior to checking the other teams. Its
serializer always writes the low bits of its own physically asserted column. -/
theorem FinishInput.returned {T dim width w : ℕ} {t : Fin T} {rows : Fin T → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w}
    {fields : List (List Bool)} (h : FinishInput t rows width pub mac state mem fields)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) :
    let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
    traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i : Fin T,claimWord (w:=w) a.frame fields i.val c.val).val.testBit j).toNat) := by
  intro a
  obtain ⟨u,mu,ps,tail,order,first,aligned⟩ := Runs.seq_iff.mp (signedFinish_split.mp z.property)
  obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) h.prepare
  have ticks := aligned_return_cost a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  have bits := aligned_return_claim a pub mac h.bank h.selected h.operands fields h.post.descriptors h.allocation aligned
  refine ⟨?_,fun c j hj => ?_⟩
  · rw [order,show traceCost (h.earlier++tail)=traceCost h.earlier+traceCost tail from VPVNP.RAMBuckets.cost_append ..]
    exact Nat.add_le_add_left ticks _
  · exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ bits c.val c.isLt j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfilePublishedLabels

/-! # The actual label chooser on a published finite-field directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open PackedHistoryCircuit Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

variable {w : ℕ}

/-- Every occupied natural descriptor from the slotted writer is encoded
without wrapping, by its own real key and the size of that key's cell. -/
theorem slotted_row_words {a : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {mid : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (write : SlottedWriter a D pp lp pins pub mid base cell id width)
    (teams : D.teams ≤ 2^w) (procs : D.processors ≤ 2^w) (fields : D.fields ≤ 2^w)
    (literal : D.literal<2^w) (cells : a.cells ≤ 2^w) (stride : a.cellStride ≤ 2^w) :
    ∀ i : Fin (D.directory pp lp).length,∀ j ∈ (D.directory pp lp)[i.val].words,j<2^w := by
  apply D.populated_words_fit_of_slabs pp lp write.destinations write.fields write.tailRoom teams procs fields literal
  · intro key
    rw [write.placement.entry]
    exact (cell (write.placement.key key)).isLt.trans_le cells
  · intro key
    rw [write.placement.entry,←write.placement.width_eq]
    exact (DataSlabs.base_end_le cell id width (write.placement.key key)).trans ((write.slabs _).trans stride)

/-- The public cells, cable endpoints and receiving rows read by the
actual chooser after publication. The equivalence of cell IDs is the
canonical cast by the computed count, so separate exterior runs can use it. -/
theorem slotted_label_placement {D s t d k b : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin t)
    (F : Fields s a.cables t a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (widthFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w) :
    let head := (pub 0).val
    let h := privateLayout head origin a.cables a.cells dir.entries dir.description gap
    let tables := bases origin a.cables a.cells dir.entries
    let pp := ISA.placement (readings mid) h.raw
    let lp := ISA.placement (readings mid) tables.livePairs
    let rows := dir.directory pp lp
    let m := readings (ISA.publish mid head base rows)
    let l := LabelIndex.layout head m
    ∀ {I : Type*} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins},
    SlottedWriter a dir pp lp pins pub mid base sc sid sw →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before) →
    h.Image (readings before) dir.entries (readings mid) → h.Fits w (readings before) →
    Header head origin a.cables a.cells dir.entries (readings before) →
    base+7*dir.candidates ≤ origin → origin < 2^w →
    dir.teams ≤ 2^w → dir.processors ≤ 2^w → dir.fields ≤ 2^w → dir.literal<2^w →
    a.cells ≤ 2^w → a.cellStride ≤ 2^w →
    ∃ (count : l.cells=a.cells) (ep : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (del : Fin rows.length ≃ Fin l.deliveryCount) (recv : Fin rows.length → Fin a.cells),
      (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables l m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding) := by
  intro head h tables pp lp rows m l I _ sc sid sw pins write img placed fit headWords span hi
    teams procs fields literal cells stride
  have num : rows.length ≤ dir.candidates := dir.directory_length_le pp lp
  have low := write.rawStart
  change head+112 ≤ base at low
  have early : head+11 < origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows headWords src early (by omega) placed (by omega)
  change l.cables=origin at ca
  change l.cableCount=a.cables at cc
  change l.deliveries=base at de
  change l.deliveryCount=rows.length at rc
  change l.cells=a.cells at cn
  let named : LabelIndex.Layout := {l with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=rows.length,cells:=a.cells}
  have same : named=l := by dsimp only [named]; rw [←ca,←cc,←de,←rc,←cn]
  obtain ⟨recv,atCell,ep,del,matchRows⟩ := after_private_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk widthFit positive dir original live liveWidth write.destinations head gap (readings before) mid
    img placed fit rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr (by change base+7*rows.length ≤ origin; omega)) (slotted_row_words write teams procs fields literal cells stride)
  let witness (v : LabelIndex.Layout) := ∃ (count : v.cells=a.cells) (ep : Endpoints v m)
    (edges : N.CrossingEdge cell ↪ Fin v.cableCount) (del : Fin rows.length ≃ Fin v.deliveryCount)
    (recv : Fin rows.length → Fin a.cells), (∀ i, (recv i).val=rows[i.val].cell) ∧
      RowPlacement (networkRows N cell recv (fun i => rows[i.val].width)) (fromTables v m ep)
        (finCongr count.symm) (edges.sumMap del.toEmbedding)
  exact (congrArg witness same).mp ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,del,recv,atCell,matchRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentDirectoryInputPublication

/-! # The argument clock input of a genuine routing geometry publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Packing Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open GeometryAdvice

variable {W w J A s n d k D : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (pub : Arg → Word W) (m : Memory W)
    (a : SignedTaskArena.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cube.cables n a.cube.cells d k w σ) {x : σ → Bool}
    {old : Fin J → Fin s} {ports : Fin A → Fin n}
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fits : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (stride : ∀ c, suppliedSize N cell c ≤ a.cube.cellStride)
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (raw profile gates words width tail : ℕ)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "firstFree" => raw+7*dir.candidates
local notation "origin" => Allocation.dest firstFree profile gates words width
local notation "geoEnd" => Allocation.stop firstFree profile gates words width W
local notation "ctl" => controlsBase origin a.cube.cables a.cube.cells J A

include rep codes fits stride in
/-- The geometric representation, preserved native output columns and published
cell banks determine the entire argument-stage fragment input at the current
physical memory. Its dynamic row count comes from the compacted directory. -/
noncomputable def FragmentDirectoryInput.ofPublication {geo input scheduled written : ℕ → ℕ}
    {readerIn readerGuess readerGates teams : ℕ} (high : a.endAddress W readerIn readerGuess readerGates < 2^W)
    (cube : a.cube.header.header=geoEnd)
    (complete : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+tail))) ≤ words)
    (header : Header head origin a.cube.cables a.cube.cells J mem)
    (ctrl : mem (head+92)=ctl) (controls : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (base : head+112 ≤ raw) (rawAt : mem (head+8)=raw)
    (count : mem (head+9)=(dir.directory pp lp).length) (capacity : (dir.directory pp lp).length ≤ a.cube.maxRows)
    (host : mem (head+72)=a.cube.hostDirectory) (image : RoutingOutputs.Image F old ports x origin geo)
    (keep : ∀ z, origin ≤ z → z<origin+5*a.cube.cables+a.cube.cells → mem z=geo z)
    (axis : Fin (a.cube.n+1)) (assigned : CubeArena.DirectoryImage a.cube head ctl axis teams input scheduled written)
    (banks : ∀ c<a.cube.cells, mem (a.cube.hostDirectory+c*2+1) = written (a.cube.hostDirectory+c*2+1))
    (endpoints : LabelIndex.Endpoints (LabelIndex.layout head mem) mem) : FragmentDirectoryInput pub m := by
  have fitting := FragmentRows.fits_of_publication a N cell aux siteID edgeID portID F rep codes fits stride dir pp lp
    raw profile gates words width W tail high cube complete header ctrl (controls ⟨28,by decide⟩) base rawAt count
    capacity host image keep axis assigned banks endpoints
  have low : head+112 ≤ ctl := by
    dsimp only [controlsBase,bases,Allocation.dest,Allocation.temp]
    omega
  have geom := FragmentRows.controls_before_header (fresh := firstFree) (u := profile) (k := gates) (b := width) (w := W) complete
  have within : ctl+37 ≤ a.cube.header.header := cube ▸ geom
  have before := within.trans (FragmentRows.arena_order a).1
  exact ofArena pub m a fitting ctrl controls low before header.edges (count ▸ capacity) header.cells high

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenProfile

/-! # Original signed bundle headers and controls at the native data-writer entry

The signed geometry output gives both marked sort banks. The physical placement
of the private originals and the native receiving-bank writer give the actual
six fields of each header at data-writer entry. The emitter's controls, sort
and required frame fields all survive into that same memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP BurstRAM VerifierNetwork GeometryFrameEncoding ParseBatchSort Packing PackedHistoryCircuit
open BottomReports BundleSort RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport

variable {S Z : Type*} [Fintype S] [Fintype Z] {W r s n d k bits b q o frame origin next gap team R : ℕ}
variable {P : Type} [Fintype P] {len : P → ℕ} {N M : Network r P len}
variable (t : SignedTaskArena.Layout) (D : Directory.Layout) (axis : Fin (t.cube.n+1))
variable (pp lp : ℕ → ℕ × ℕ) (retain : Retains N M) (cell : M.Site → Fin t.cube.cells)
variable (aux : M.Site → ℕ) (siteID : M.Site ↪ Fin s) (edgeID : M.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin n)
variable (original : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
variable (F : Fields s t.cube.cables n t.cube.cells d k bits (S ⊕ Bool)) (hk : k ≤ bits)
variable (shape : Fin D.entries → Shape) (valid : Frame (S ⊕ Bool) Unit)
variable (first : Frame (S ⊕ Bool) (Fin q × Fin bits)) (rest : Frame (S ⊕ Bool) (Outputs o bits))
variable (sewn : Frame Z S) (input : Z → Bool) (profile placed : Memory W) (entry : ℕ → ℕ)

local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "tables" => bases origin t.cube.cables t.cube.cells D.entries
local notation "l" => privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap
local notation "banks" => t.cube.cellWriter frame ctrl axis
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))

/-- All three pre-writer sources on the genuine checked-group return, with
the absolute bundle fields read from the returned physical RAM. The global
signed frame can be supplied by the chosen-profile boot and the output bounds
by the signed arena's length ceiling. -/
theorem NativeEntry.open_sources_of_profile {inputMem : ℕ → ℕ}
    (native : NativeEntry t.cube frame ctrl axis R inputMem pubMem entry)
    (room : t.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^b) W)
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (payload : t.p.bundlePayload=ctrl+37+q) (rank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (fitControls : ∀ i : Fin 37, t.controls i.val < 2^bits)
    (frameWords : t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (readings profile))
    (place : (l).Image (readings profile) D.entries (readings placed))
    (positive : 0<t.cube.header.d) (word : bits ≤ W) (keysFit : t.cube.cells < 2^k)
    (descFit : D.description < 2^bits) (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^bits)
    (copies : ∀ i, (shape i).copies < 2^bits)
    (stride : ∀ i, bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^bits)
    (codes : ∀ c, (F.cells c).val=c.val)
    (cellFit : ∀ c, guessedSize M cell c+siteSize M cell c aux+suppliedSize M cell c < 2^bits)
    (capacity : ∀ c, suppliedSize M cell c+gap+Directory.DataSlabs.size (cell ∘ retain.site ∘ original)
      (fun _ => D.description) c ≤ t.cube.cellStride) :
    let x := (withSewnFields sewn).eval input
    let host := fun i => retain.site (original i)
    let old := siteID ∘ host
    let header := fun i => geometryHeader retain siteID F (x:=x) (l) entry t.cube.hostDirectory original i
      (shape i).copies (shape i).fine (shape i).incoming (shape i).cap
    let vector := allTaskControls t bits fitControls
    let head := fun i : Fin 28 => vector (i.castAdd 9)
    let tail := fun i : Fin 9 => vector (Fin.natAdd 28 i)
    let headers := withHeaderBanks (banks) F b old D.description gap shape valid rest
    let suffix := GeometryOutput.prepend first headers
    let emit := controlEmitter F hk old (portID ∘ live) (withControls tail suffix) sewn head
    CellAddressPhysical.Represents M cell aux siteID edgeID portID F x →
    (∀ i, readings profile (origin+i.val)=value (fun j => emit.eval input (i,j))) →
      t.OpenFields team frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries entry ∧ (∀ i : Fin 37, entry (ctrl+i.val)=t.controls i.val) ∧
        SectionSpec room.markers (cell ∘ host) header entry t.p.bundlePayload := by
  intro x host old header vector head tail headers suffix emit net words
  have bound := room.controlEnd
  have start : origin ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have firstWord : frame+112 ≤ t.cube.header.header := by omega
  have fitBanks := signed_cellWriter_fit t axis positive firstWord bound (fitControls 11)
  have fitWord : t.before.four < 2^bits := fitControls 11
  have before : t.before.start ≤ t.before.four := by
    dsimp only [DiagonalTallyAllocation.BeforeTasks.four,DiagonalTallyAllocation.BeforeTasks.merged,
      DiagonalTallyAllocation.BeforeTasks.counters,DiagonalTallyAllocation.BeforeTasks.supplement,
      DiagonalTallyAllocation.BeforeTasks.tailWidths]; omega
  have headerFit := (t.open_table_order.1.trans (t.open_table_order.2.2.trans before)).trans_lt fitWord
  have liveEnd : (tables).livePairs ≤ ctrl := by dsimp only [controlsBase,bases]; omega
  have geo := (profile_headerBanks (banks) F hk old (portID ∘ live) D.description gap shape valid first rest sewn
    head tail input origin profile word words).1
  have loc := frameWords.controlWord
  have layoutFit := geo.privateFit_of_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap (by omega) (by rw [loc]; omega) (by omega) (fitControls 10) capacity
  obtain ⟨separate,scheduled,keep,same⟩ := native.open_placement axis pp lp place layoutFit low reserve bound
  have positioned : 2^b ≤ 2^bits := by have := room.payloadEnd; omega
  have fitsCell c := (geo.private_census M cell aux siteID edgeID portID F net codes cellFit host live
    frame origin D.description gap c).trans_le (capacity c)
  have h := profile_header_sections (banks) F hk D.description gap shape valid first rest sewn head tail input
    origin profile word retain cell aux siteID edgeID portID original live frame (readings placed) scheduled
    room.markers keysFit positioned fitBanks descFit scanFit copies stride codes cellFit net place layoutFit
    keep (.inl separate) fitsCell words
  have originalSort : SectionSpec room.markers (cell ∘ host) header (readings profile) t.p.bundlePayload := by
    rw [payload]
    apply Eq.mp _ h
    congr 1
    funext i
    exact same i _ _ _ _ _
  have ctl := profile_open_controlWords t fitControls F hk old (portID ∘ live) suffix sewn input word profile words
  obtain ⟨f,actual,sort⟩ := open_directory_published pp lp (cell ∘ host) header room.markers place low reserve
    frameWords ctl originalSort (by omega)
  refine ⟨f.transfer t (fun i hi => native.low _ (by simp at hi; omega)),fun i => ?_,
    sort.transfer (fun a _ hi => native.low a (by have := room.rankEnd; omega))⟩
  · exact (native.low _ (by have := i.isLt; omega)).trans (actual i)

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
