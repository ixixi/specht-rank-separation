module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0502B
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0503

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostRetention

/-! # Original geometry and true cell banks at the returned host memory

The data writer appends its real records and publishes their count. The
shared routing, deck installation and arbitrary owned-group return preserve
the earlier geometry and the true directory columns. This transports whole
profile bank regions as well as each scalar word that the host scatter needs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open RoutingISA Packing VPVNP.BurstRAM

/-- Returned physical words on the two public regions of the host pass. -/
structure HostRetention (a : CubeArena.Layout) (frame : ℕ) (initial written returned : ℕ → ℕ) : Prop where
  primary : frame+112 ≤ a.header.header
  lower : ∀ x < a.header.header, x≠frame+13 → x≠frame+46 → returned x=initial x
  tables : ∀ x, a.publicBase ≤ x → x<a.records → returned x=written x

variable {a : CubeArena.Layout} {frame : ℕ} {initial written returned : ℕ → ℕ}
variable (h : HostRetention a frame initial written returned)
include h

/-- The same retention starts at the genuine native directory output when
the immutable lower region is read there. Thus the bundle headers may use
the actual receiving bank written by the directory program. -/
theorem HostRetention.from_written (low : ∀ x<a.header.header, written x=initial x) :
    HostRetention a frame written written returned :=
  ⟨h.primary,fun x hx ne13 ne46 => (h.lower x hx ne13 ne46).trans (low x hx).symm,h.tables⟩

/-- The ten public frame fields of the signed post-ownership suffix. -/
theorem HostRetention.open_frame : ∀ j ∈ ([0,1,7,15,65,66,67,72,87,92] : List ℕ),
    returned (frame+j)=initial (frame+j) := by
  intro j hj
  have base := h.primary
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
  apply h.lower <;> omega

/-- Every profile or packed cable word above the complete boot frame and below
the secondary header survives all the native programs. -/
theorem HostRetention.geometry {start : ℕ} (low : frame+112 ≤ start) : ∀ x, start ≤ x → x<a.header.header → returned x=initial x :=
  fun x hx high => h.lower x high (by omega) (by omega)

/-- Every routing-header pointer used at the host pass is still the real geometry pointer. -/
theorem HostRetention.header {origin J : ℕ} (hdr : RoutingOutputs.Header frame origin a.cables a.cells J initial) :
    RoutingOutputs.Header frame origin a.cables a.cells J returned := by
  have keep (j : ℕ) (hj : j<112) (n13 : j≠13) (n46 : j≠46) : returned (frame+j)=initial (frame+j) :=
    h.lower _ ((Nat.add_lt_add_left hj frame).trans_le h.primary) (by omega) (by omega)
  exact ⟨(keep 6 (by decide) (by decide) (by decide)).trans hdr.cables,
    (keep 7 (by decide) (by decide) (by decide)).trans hdr.edges,
    (keep 11 (by decide) (by decide) (by decide)).trans hdr.cells,
    (keep 64 (by decide) (by decide) (by decide)).trans hdr.privatePairs,
    (keep 65 (by decide) (by decide) (by decide)).trans hdr.livePairs,
    (keep 87 (by decide) (by decide) (by decide)).trans hdr.ends⟩

/-- All second words of the native two-word cell directory are still available. -/
theorem HostRetention.banks : ∀ c<a.cells, returned (a.hostDirectory+c*2+1)=written (a.hostDirectory+c*2+1) := by
  intro c hc
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.writer_order
  apply h.tables <;> omega

end FiniteEvaluator.CubeAllocation

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

/-- Read the earlier geometry and actual native directory image through the
observed transmission and arbitrary return of the owned program. -/
theorem SharedWriters.owned_host_retention (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ)
    (entry : NativeEntry ar (readings (H u).pub 0) controls decl.1 R profile (readings initial) (readings W.dataInput)) :
    CubeAllocation.HostRetention ar (readings (F.pub u) 0) (readings initial) (readings W.dataInput) (readings (F.output u)) := by
  let frame := readings (H u).pub 0
  have base : readings (F.pub u) 0=frame := congrFun (congrArg readings (handoff.pub u)) 0
  have primary := (handoff.room u).primary
  change frame+112 ≤ ar.header.header at primary
  have keep := writer.owned_data_input_static symbols handoff receipt u W ready records source
  rw [base]
  obtain ⟨header,labels,weights,owners,pair,host,_,_⟩ := ar.writer_order
  refine ⟨primary,fun x lo ne13 ne46 => (keep x (by omega) (.inl (by omega)) ne13 ne46).trans (entry.low x lo),?_⟩
  intro x low high
  exact keep x high (.inr low) (by omega) (by omega)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockProducedInput

/-! # The private preparation source of the native owned-row producer

Each compact row indexes the original host cell chosen by the native owner
scan. The real report and sidecar sections give the supplemental input,
the occupied span and tail arrays give the encoder input, and the actual
fixed arenas give the later typed and call allocations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "count" => l.before raw l.cells
local notation "src" => produced l raw p geom extra
local notation "merge" => (fun i => (src i).cell)
local notation "patched" => written m merge count
local notation "old" => (fun i => (src i).typed)
local notation "os" => (fun i => cells (globalCell l.toLayout raw i))
local notation "sl" => SparseExterior.batchLayout a l.frame l.control count
local notation "tasks" => (fun i => (os i).typed sl (old i))

/-- Register the actual native builder output on the owning team as the source for the three
argument passes. The packed extent and word inequalities concern real arrays
and live intervals. The sparse memory itself is obtained by execution. -/
noncomputable def SparseCallInput.ofOwned (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, l.owner raw c=l.team → (cells c).global=c)
    (extent : ∀ c < l.cells, l.owner raw c=l.team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, l.owner raw c=l.team → (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, l.owner raw c=l.team → (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, l.owner raw c=l.team → ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m := by
  have loaded := produced_headers l raw p geom extra m room span a fields image word table four controller frameLow
    controlLo controlHi ctrlSorted ctrlMerged
  have ptr := loaded.1
  have base := loaded.2.1
  have len := loaded.2.2.1
  have control := loaded.2.2.2.1
  have load := loaded.2.2.2.2.1
  have width := loaded.2.2.2.2.2
  have tableEq : (sl).tasks=l.tasks := table.symm
  have countFit : count≤l.cells := l.before_le raw l.cells
  have bounds := room.frame
  change l.frame+112 < 2^w at bounds
  have tbl := room.tasks
  change l.tasks+7*l.cells < 2^w at tbl
  have taskRoom : (sl).tasks+7*(sl).count ≤ 2^w := by change _+7*count≤_; rw [tableEq]; omega
  have selected (i : ℕ) (hi : i<count) : globalCell l.toLayout raw i<l.cells := (global_spec l.toLayout raw hi).1
  have mine (i : ℕ) (hi : i<count) : l.owner raw (globalCell l.toLayout raw i)=l.team := (global_spec l.toLayout raw hi).2.1
  have numbers (i : ℕ) (hi : i<count) : (os i).global=globalCell l.toLayout raw i := global _ (selected i hi) (mine i hi)
  have ids (i : ℕ) (hi : i<count) : (os i).global<a.fragments.cells := by
    rw [numbers i hi]; change _<a.cube.cells; exact cellCount ▸ selected i hi
  have lengths (i : ℕ) (hi : i<count) := extent _ (selected i hi) (mine i hi)
  have independent := SparseExterior.batch_independent a l.frame l.control count os (countFit.trans reportCount) ids
    (fun i hi => spans _ (selected i hi) (mine i hi)) lengths (fun i hi => tails _ (selected i hi) (mine i hi)) (fun i hi => inputs _ (selected i hi) (mine i hi))
  have distinct : Function.Injective (fun i : Fin count => (os i.val).global) := by
    apply StrictMono.injective
    intro i j lt
    change (os i.val).global<(os j.val).global
    rw [numbers _ i.isLt,numbers _ j.isLt]
    exact global_strict l.toLayout raw lt j.isLt
  have protect := SparseExterior.protected_from_arena a l.frame l.control count os old ids lengths distinct chunkRegion
  have roster := ownerTable_supplemented l raw p geom extra fp fields room image span
    (show l.frame+16≤l.sorted ∧ l.frame+16≤l.merged by omega) callsHigh
  have callPtr : (Frame.ofMemory pub patched).base=a.before.limit := (congrArg Frame.base roster.frame).trans callBase
  have total : (Frame.ofMemory pub patched).count≤a.cube.cells := (congrArg Frame.count roster.frame).le.trans cellCount.le
  have held := SparseExterior.frame_owners_outside a l.frame l.control count os
    (Frame.ofMemory pub patched) ids lengths early callPtr total
  have frameKept := held.1
  have ownerKept := held.2
  have allocation := TypedTaskBuilder.allocated l.toLayout raw room arenas
  have fits (i : ℕ) (hi : i<count) : (tasks i).callRow+2<2^w ∧ (tasks i).cell.Room w := by
    have addr := (arenas.starts i hi).1
    have hc := selected i hi
    have high := room.calls
    change l.calls+3*l.cells<2^w at high
    exact ⟨by rw [addr]; change l.calls+3*(globalCell l.toLayout raw i)+2<_; omega,
      TypedTaskBuilder.task_room l.toLayout raw room arenas hi⟩
  have controls := TypedTaskBuilder.control l.toLayout raw room arenas fp roster.frame
  let logical := TypedTaskBuilder.augmentedInput l.toLayout raw p extra
  apply SparseCallInput.ofNative (n:=n) pub mac s m l.four merge sl os old (fun i => (logical i).directory)
    (fun i => (logical i).privateWires) (fun i => (cells i).field) fp (by change l.frame+92<_; omega)
    (by change readings m (l.frame+92)+11<_; rw [ptr]; omega) len base
    (by change readings m (readings m (l.frame+92)+11)=_; rw [ptr]; exact control) taskRoom
    (by change l.four+4*count≤_; omega)
  · rw [tableEq]; exact fun i hi => ⟨(mergeFields i hi).scalar,(mergeFields i hi).room⟩
  · rw [tableEq]; exact ranges.scanReads
  · exact header
  · exact load
  · exact intervals
  · exact independent
  · exact protect
  · exact width
  · rw [tableEq]; exact ranges.sources m mergeFields
  · intro i hi k hk
    have small : k<112 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    exact frameKept i hi k small
  · exact ownerKept
  · rw [tableEq]; exact allocation
  · exact fits
  · exact controls
  · exact produced_ordinals pub patched l raw cells p geom extra roster
  · exact cap

/-- A full array of bounded sparse sources can also be used by the owned scan. -/
noncomputable def SparseCallInput.ofProduced (fp : (pub 0).val=l.frame) (fields : l.toLayout.Fields raw)
    (room : l.toLayout.Room raw w) (image : readings m=l.toLayout.published raw)
    (word : raw (l.frame+30)=w) (header : l.control+36<2^w) (fourRoom : l.four+4*l.cells≤2^w)
    (table : l.tasks=(a.tasks 0 0 0 0).tasks) (four : l.four=a.before.four)
    (callBase : l.calls=a.before.limit) (cellCount : l.cells=a.cube.cells) (reportCount : l.cells≤a.p.report.cells)
    (controller : ∀ k ∈ [11,17,31,32,34,35,36], raw (l.control+k)=a.controls k)
    (span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3))
    (frameLow : l.frame+112≤l.sorted ∧ l.frame+112≤l.merged)
    (callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls)
    (controlLo : l.frame+112≤l.control) (controlHi : l.control+37≤l.calls ∧ l.control+37≤l.tasks)
    (ctrlSorted : l.control+37≤l.sorted ∨ l.sorted+l.padded≤l.control)
    (ctrlMerged : l.control+37≤l.merged ∨ l.merged+l.cells≤l.control)
    (early : l.frame+112≤a.fragments.external)
    (mergeFields : ∀ i < count, MergeFields (src i) l.tasks l.four i m)
    (ranges : MergeRanges src count l.tasks l.four)
    (global : ∀ c < l.cells, (cells c).global=c)
    (extent : ∀ c < l.cells, (cells c).field.bytes.length ≤ a.fragments.stride)
    (spans : ∀ c < l.cells, (cells c).first+(cells c).field.spans.length≤a.fragments.capacity)
    (tails : ∀ c < l.cells, (cells c).dense+(cells c).field.width+(cells c).field.tail.length≤a.fragments.start)
    (inputs : ∀ c < l.cells, ∀ r ∈ (cells c).field.spans, r.source+r.bits.length≤a.fragments.start)
    (intervals : ∀ i < count, (os i).Initial sl i patched)
    (chunkRegion : ∀ i < count, ∀ x, SparseExterior.TypedSources (old i) x → SparseExterior.inputRegion a count x)
    (arenas : l.toLayout.Arenas raw w tasks)
    (cap : ∀ i < count, ((tasks i).cell.burst w).length≤TeamScales.width n (1/2)) : SparseCallInput pub m :=
  SparseCallInput.ofOwned pub mac s m a l raw p geom extra cells fp fields room image word header fourRoom table four
    callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted ctrlMerged early
    mergeFields ranges (fun c hc _ => global c hc) (fun c hc _ => extent c hc) (fun c hc _ => spans c hc)
    (fun c hc _ => tails c hc) (fun c hc _ => inputs c hc) intervals chunkRegion arenas cap

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
