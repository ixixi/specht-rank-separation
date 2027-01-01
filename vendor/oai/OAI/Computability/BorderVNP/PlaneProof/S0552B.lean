module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public import OAI.Computability.BorderVNP.PlaneProof.S0411B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointWriterProfile

/-! # The reference writer on the physical profile of a joint signed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open Routing RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0460 (schedule_native)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
variable {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w} {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w} {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (a : PinStart.JointPrefix id (fun i => (B i).start))
local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
variable (installed : ∀ u, mac x u=install SparseExterior.driver n (B u).start.routines)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2)

include installed start in
/-- On its own substituted pins, the chronological joint return executes the
frame's silent schedule with exactly the same trace, registers, and memory. -/
theorem PreparationFrame.jointProfile (u : Fin (R+1)) :
    (F.schedule x u).val=(vst(u)).profile.val := by
  let actual : Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u) :=
    ⟨(vst(u)).profile.val,by
      have regs : reg x u=((B u).pins (a u).1).val.2.1 := congrArg Prod.fst (start u)
      have ram : mem x u=((B u).pins (a u).1).val.2.2 := congrArg Prod.snd (start u)
      rw [installed u,regs,ram]
      exact (vst(u)).profile.property⟩
  exact congrArg Subtype.val (SignedPrep.return_eq_of_empty (pub x u) (mac x u) (schedule_native ..)
    (F.schedule x u) actual (F.empty x u))

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {endReg : HeaderExterior wire header → Fin (R+1) → Bank w} {out : HeaderExterior wire header → Fin (R+1) → Memory w}
    {events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ y u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub y u) (mac y u)
      (published y u).val.2.1 (published y u).val.2.2 (events y u) (endReg y u) (out y u)}
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W F)

local notation "entries" => List.length (D.directory pp lp)
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "shared" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries

include chosen installed start in
/-- The reference frame's physical table is ready on the actual memory seen
by every team in this joint prefix. Its emitted shared words come from the
original writer, with the same records and source pointers. -/
theorem PreparationFrame.WriterProjection.jointInitialized :
    SharedRoutePrepared G pin x.val wire D pp lp owner ar.cellBank ar.cellStride tab row (pub x)
      (fun u => (vst(u)).profile.val.2.2) dst ib hb sb guess ∧
    ∀ u, (vst(u)).profile.val.2=(endReg x u,out x u) ∧
      (shared).Emitted (readings (W x u).sharedInput) (readings (vst(u)).profile.val.2.2) := by
  have profile := F.jointProfile x B id a installed start
  have memory := funext fun u => congrArg (fun z => z.2.2) (profile u)
  constructor
  · simpa only [chosen.directory,chosen.privatePairs,chosen.livePairs,chosen.owned,chosen.origin,chosen.stride,
      chosen.table,chosen.slot,chosen.destination,chosen.input,chosen.column,chosen.reference,chosen.guesses,memory]
      using F.initialized x
  · intro u
    constructor
    · rw [←profile u,chosen.stages]
      rfl
    · simpa only [chosen.shared,chosen.image,profile] using F.emitted x u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedWriterReceipt

/-! # The physical return attached to a chosen signed header and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing Packing.Directory VPVNP.BurstRAM TeamContraction JointHeader
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.GroupWeights Cube.LabelIndex Cube.MeanChoice Cube.Tally LocalRow
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)
open scoped Classical

/-- One actual signed-prefix execution, including the measured label pass inside the schedule and the
complete writer at this team's own memory. The owners used by its directory are common on live cells. -/
structure HeaderWriterReceipt (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    {R w : ℕ} (representative : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (pins : Pins.Layout) (f : BroadcastFrame)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w) where
  /-- The actual label-index and interval pass before the group scheduler. -/
  labeling : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg mem
  labelCost : traceCost labeling.val.1 ≤ labelPrefixCost (pub 0).val (readings mem)
  kept : ∀ j < ar.publicBase,readings labeling.val.2.2 j=readings mem j
  groups : ∀ j : Fin ar.header.d,TeamNative.owner R
    ((weightLayout ar (pub 0).val decl.1.val).weight (powerHeaderImage ar f.dst (readings labeling.val.2.2))) j.val=group j
  owners : ∀ c : Fin ar.cells,ar.receivingOwner (pub 0).val decl.1 R
    (powerHeaderImage ar f.dst (readings labeling.val.2.2)) c.val=representative c.val
  /-- The events of the entire native eleven-stage writer. -/
  events : List (TeamRAM.Event w)
  /-- Registers after the last shared-row writer. -/
  endReg : Bank w
  /-- The physical output RAM at that return. -/
  out : Memory w
  /-- The ordered decomposition of these events into the actual writer stages. -/
  history : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg mem events endReg out
  done : ReturnedWriters ar D pp lp representative decl group pins history
  cost : traceCost events ≤ ScheduleClock.rawScheduleTicks ar (pub 0).val f.dst decl.1.val R (D.directory pp lp).length
    (readings mem)

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin ar.cells}
  {id : I ↪ ℕ} {width : I → ℕ} (writer : SlottedWriter ar D pp lp pins pub slotted base host id width)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)
  (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
    f old fresh gates outputs bitWidth off ell controls G claims pad word R X)
  {dim : ℕ} {P A : Type*} [Fintype A] {bits : P → ℕ}
  (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (recv : A → Fin ar.cells) (size : A → ℕ)
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "dir" => LabelIndex.layout (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) =>
  readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "hd" => (Nat.zero_lt_of_lt room.alphabet : 0 < ar.header.d)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange ar.cells) ar.n ar.header.d hd
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "input" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings ram)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "charge" => declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv size
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R charge j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h : c < ar.cells then group (label ⟨c,h⟩ axis) else 0

set_option maxHeartbeats 1500000 in
/-- Execute the common broadcast on the true directory-published memory and retain the returned writer. -/
noncomputable def geometricHeaderReceipt {edgeOrd : N.CrossingEdge cell ↪ Fin (dir).cableCount}
    {dataOrd : A ↪ Fin (dir).deliveryCount}
    (placed : RowPlacement (networkRows N cell recv size) (fromTables dir (readings ram) room.labels.endpoints)
      (finCongr room.cells.symm) (edgeOrd.sumMap dataOrd))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    (ref : BankPlacement D pp' lp' I host id width) (same : ∀ k,writer.placement.key k=ref.key k)
    (published : Memory w) (after : published=ram) :
    HeaderWriterReceipt ar D pp' lp' owner decl group pins f pub mac reg published := Classical.choice <| by
  subst published
  obtain ⟨ev,lb,selected,run,cost,kept,groups,owners,log,r,mt,W,done,paid⟩ :=
    geometric_header_writers writer f old fresh gates outputs bitWidth off ell controls G claims pad word room
      N cell recv size placed valid allowed ref same
  have ixEq : (axis).val=ix := Nat.mod_eq_of_lt valid.1
  exact ⟨{ labeling := ⟨(ev,lb,selected),run⟩
           labelCost := cost
           kept := kept
           groups := by simpa only [ixEq] using groups
           owners := owners
           events := log
           endReg := r
           out := mt
           history := W
           done := done
           cost := by simpa only [ScheduleClock.rawScheduleTicks,ixEq] using paid }⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProducedSafety

/-! # Disjoint signed task ranges on the native owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock CellPacket CellPacket.Supplement CellSparse
open CellSparse.Packet CellSparse.Packet.Source DiagonalTallyAllocation TypedTaskBuilder SparseExterior

variable {Site : Type} {w : ℕ} (a : Layout) (team frame offsets ctl live ports : ℕ)
    (raw : ℕ → ℕ) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (m : Memory w) (cells : ℕ → SparseExterior.Owned)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "num" => (R).before raw (R).cells
local notation "src" => Batch.produced R raw p geom extra
local notation "sl" => batchLayout a frame ctl num
local notation "cell" => fun i => cells (globalCell (R).toLayout raw i)
local notation "task" => fun i => ((cell) i).typed sl (src i).typed

/-- The true seven-word task row, the occupied source intervals and two real
allocator strides supply all three memory-disjointness premises of the signed
argument serializer. Rows may be empty and the same cell's two private
bursts retain their original source addresses. -/
theorem Layout.produced_sparse_safety (place : a.SparsePlacement frame ctl) (room : (R).toLayout.Room raw w)
    (image : readings m=(R).toLayout.published raw)
    (span : ∀ c < (R).cells, raw ((R).sorted+(R).padded+((R).stops+c))-raw ((R).sorted+(R).padded+c)-1=
      3*((p c).parts.length+3))
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (sections : MergeSections R p geom extra)
    (rows : ∀ i < num, MergeFields (src i) (R).tasks (R).four i m)
    (bounds : ∀ i < num, a.CellSections (src i))
    (globals : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).global=c)
    (bytes : ∀ c < (R).cells, (R).owner raw c=(R).team → (cells c).field.bytes.length ≤ a.fragments.stride)
    (fits : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride) :
    MergeRanges src num (R).tasks (R).four ∧
    (∀ i < num, ∀ addr, TypedSources (src i).typed addr → inputRegion a num addr) ∧
    (R).toLayout.Arenas raw w task := by
  have arena := MergeArena.of_signed_layout R a team frame offsets ctl rfl place.cells place.sortedBank rfl rfl rfl rfl rfl
  have merge := MergeRanges.of_sections R raw p geom extra arena sections room span rank (fun i hi => (rows i hi).prefixEnd)
  have global (i : ℕ) (hi : i < num) : ((cell) i).global<a.fragments.cells := by
    have hc := (global_spec (R).toLayout raw hi).1
    exact (globals _ hc (global_spec (R).toLayout raw hi).2.1) ▸ hc
  have lengths (i : ℕ) (hi : i < num) := bytes _ (global_spec (R).toLayout raw hi).1 (global_spec (R).toLayout raw hi).2.1
  have rectangles := a.compressed_arenas team frame offsets ctl num w raw cell src m room image rfl
    (fun i hi => (rows i hi).task) global lengths
    (fun i hi => (bounds i hi).ranges.1) (fun i hi => (bounds i hi).ranges.2) fits
  refine ⟨merge,?_,rectangles.1⟩
  intro i hi addr touched
  let b := bounds i hi
  exact supplemental_inputRegion a num (src i) b.prefixEnd b.descriptors b.inputs b.geometry b.merged b.supplement touched

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocalSparseReportLaunch

/-! # The sparse and report clocks on one actual native report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry FragmentRows TypedTaskBuilder CellDispatch
open Packing.BundleDirectory DiagonalTallyCellReports.ReportDirectory

variable {E I P A : Type} [Fintype P] [Fintype A] {w n : ℕ}
    {arena : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {ncells : arena.fragments.cells=f.cells}
    (e : SparseEmission arena f orig fit ncells) {r : ℕ} (u : Fin (r+1)) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((arena.controlRows u.val frame offsets ctl live ports).toLayout.before (readings e.output) arena.cube.cells)) →
       SparseCell arena f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (arena.controlRows u.val frame offsets ctl live ports).toLayout (readings e.output) i.val)
    (pub : Arg → Word w) (built : Memory w)
    (dir : Packing.Directory.Layout)
    (places : ℕ → Placed (Fin dir.entries)) (geom : ℕ → ℕ) (extra : ℕ → List Record)
set_option quotPrecheck false
local notation "a" => arena.cube
local notation "rows₀" => arena.controlRows u.val frame offsets ctl live ports
local notation "mem" => readings e.output
local notation "bank" => readings orig
local notation "cells" => e.globalCells (team:=u.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

variable {p d R H B : ℕ}
    (D : LengthDeclaration arena.cube.n arena.cube.header.d)
    (label : Fin arena.cube.cells → Label (arena.cube.n+1) arena.cube.header.d)
    (recv : A → Fin arena.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
local notation "owner" => scheduledCellOwner arena.cube D label assigned

variable {J : ℕ} (L : ReportLayout) (home : Fin J → Fin arena.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (tape : ℕ → Bool) (position : ℕ → ℕ)
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "sample" => fun c : Fin arena.cube.cells => (baseRow c.val).withTape tape (position c.val)

include ownerOrder in
omit [Fintype A] in
set_option maxHeartbeats 1800000 in
/-- On this particular native report proposal, the physical private-entry table
pays for the placed opaque boxes and the source report rows. The same increasing
global owner scan supplies the scanner input, for all sampled count and use
bits and the corresponding per-cell tape positions. -/
theorem SparseReportSources.localLaunch
    (src : SparseCallInput pub built) (roster : ProducedRoster arena rows₀ mem places geom extra src)
    (fp : (pub 0).val=frame) (image : readings built=(rows₀).toLayout.published mem)
    (ownedRows : src.owned=fun j => cells (globalCell (rows₀).toLayout mem j))
    (typed : src.tasks=fun j => (SparseExterior.supplementalRow rows₀ mem src.layout cells places geom extra j).typed)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin arena.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host bank)
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row bank)=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin arena.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin arena.cube.cells => places c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ arena.cube.header.blocks*(arena.cube.h*arena.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (arena.cube.cells+1))
    (site : Fin ns → Fin (arena.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg emit))
    (pubRoom : (arena.cube.cells+1)+template.atoms.length+(arena.cube.cells+1) ≤ 2^p)
    (descRoom : (arena.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(arena.cube.cells+1) ≤ 2^d)
    (cursor : Fin arena.cube.cells → LocalReportCursor)
    (base : Fin arena.cube.cells → ℕ) (source : Fin arena.cube.cells → ℕ → ℕ)
    (rowTail : ∀ j, (rows j).tail.length=(baseRow (rows j).number.val).tailWidth)
    (counts : ∀ c : Fin arena.cube.cells, (places c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin arena.cube.cells, ∀ g ∈ (places c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (rows₀).cells, (rows₀).owner mem c=(rows₀).team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin arena.cube.cells, (rows₀).owner mem c.val=owner c)
    (bind : ∀ c, owner c=u.val → extra c.val=bindingRows (((sample) c).bundles) (cursor c))
    (bundles : ∀ c, owner c=u.val → bundleInputs w L dir.description (((sample) c).bundles) (cursor c) (base c) (source c))
    (marked : ((c : {c : Fin arena.cube.cells // owner c=u.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B)
    {buf : Memory w} {q : ReportCursor}
    (seed : PreparedReportInput pub buf
      (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) q dir.description) :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a D label recv incoming assigned u.val dir.description p d R H B src f bank rows₀ mem,
      S.LocalReadback (team:=u) geom places extra cells (sample)
        (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits)
        (((List.range arena.cube.cells).filter (fun c => decide ((rows₀).owner mem c=u.val))).map
          (fun c => (baseRow c).withTape tape (position c))) ∧
      PreparedReportInput pub buf (S.reportRows (team:=u)) q dir.description := by
  let hidden := dir.privateBitDelivery pp lp _ boxRows.entry Fin.valEmbedding recv incoming located boxRows.received literal descriptionFits
  have groupCount (c : Fin arena.cube.cells) : (((sample) c).bundles).length=(sourceRows home c.val).length := by
    simp only [ReportCell.withTape,tapeBundles_length,sourceCell,List.length_map]
  let reports := dir.reportBitDelivery pp lp home _ groupCount bundleEntry sentTo recv incoming located literal descriptionFits
  have tails (j) : (rows j).tail.length=(((sample) (rows j).number).tailWidth) :=
    (rowTail j).trans (ReportCell.withTape_tailWidth ..).symm
  let S := SparseReportSources.ofEmitted e rows ownerOrder pub built places geom extra D label recv incoming assigned
    src roster fp image ownedRows typed N host edge port ord cables (physicalRows ▸ located) pairBound template site arg emit
    shape pubRoom descRoom L (sample) cursor base source tails counts fieldDigits hidden reports body owners bind bundles marked
  let atCell := fun c => (baseRow c).withTape tape (position c)
  have scanned := S.reportRows_scan (team:=u) atCell ((rows₀).owner mem) owners (fun _ _ => rfl)
  have shape : eraseReportBits (sourceCells L home payload u.val ((rows₀).owner mem) eb supply privateWidth digits) =
      eraseReportBits (S.reportRows (team:=u)) := by
    rw [scanned]
    exact (eraseReportBits_localTapes _ baseRow (fun _ => tape) position).symm
  refine ⟨S,⟨rfl,rfl,rfl,rfl,rfl,heq_of_eq rfl,heq_of_eq scanned,heq_of_eq shape⟩,?_⟩
  exact S.preparedAtLocalTapes (team:=u) baseRow ((rows₀).owner mem) owners seed (fun _ => tape) position (fun _ _ => rfl)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
