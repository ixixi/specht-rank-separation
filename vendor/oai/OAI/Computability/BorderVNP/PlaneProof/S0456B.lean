module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0411
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0448B
public import OAI.Computability.BorderVNP.PlaneProof.S0436B
public import OAI.Computability.BorderVNP.PlaneProof.S0333
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0355
public import OAI.Computability.BorderVNP.PlaneProof.S0447

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSewnBirthInputs

/-! # The old native checker input on one exterior-sewn routed host

The last private stage forces every old incidence lane to its new cable or
free position, or to zero. Its ordered physical birth vector agrees with
the same reconstructed terminal input used to evaluate the original power slot.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing Inherited Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0277 (extendWires)
open scoped Classical

variable {D n d blocks b h K s : ℕ} {A Cell : Type} [DecidableEq Cell] {bits : A → ℕ}
    (N : Network D A bits) {cell : N.Site → Cell} (slot : LiveBit N cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path N cell n d blocks b h K s) (bank : Ports bits) (v : N.Site)

/-- Keep this site's actual routed cable endpoints and the complete supplied
free bank. All extensions away from the site are immaterial to its checker. -/
noncomputable def atPathHost : PowerInput N :=
  ⟨extendWires N v (pathEdges slot a v),bank⟩

/-- Restricting the path-host input to its incidence cables recovers each original
path half-edge bit, including at loops. -/
theorem atPathHost_edges (e : Incident N v) :
    (atPathHost N slot a bank v).edges e.val = pathEdges slot a v e := by
  funext j
  simp only [atPathHost,extendWires,dite_eq_left e.property]

end Diagonal.ExternalSew

namespace Packing.SewnField

open Crossing Inherited Inherited.Site.Lineage Inherited.Site.Programs
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Cube BorderVNP.Cube.Physical
open scoped Classical
set_option maxHeartbeats 1800000

variable {D ae ap be bp n d blocks b h K s : ℕ} {A P U Free Cable Cell : Type}
    [Fintype A] [Fintype P] [Fintype U] [Fintype Cable] [DecidableEq Cell]
    {bits : A → ℕ} (N : Network D A bits) (lane : P ↪ Σ a, Fin (bits a))
    {cw : Cable → ℕ} (B : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = B.layout.attach f)
    (oldEdge : N.Edge ↪ Fin ae) (oldPort : A ↪ Fin ap)
    (edge : (N.Edge ⊕ Cable) ↪ Fin be) (port : U ↪ Fin bp) (progs : Site.Programs N)
    {cell : N.Site → Cell}

local notation "out" => Network.packExternal (Bundle.layout B) gw owner

/-- The actual zero/copy interval stage restores the original native birth
word, even on a cube path whose two halves of a cut cable disagree. -/
theorem sewnPath_birthInput (slot : LiveBit out cell ↪ Slot n d blocks (h*b))
    (a : Physical.Path out cell n d blocks b h K s) (bank : Ports gw) (v : N.Site) :
    birthInput out edge port v (sewnPrograms N lane B gw freeLane owner aligned oldEdge oldPort edge port progs v)
      (atPathHost out slot a bank v) =
      birthInput N oldEdge oldPort v (progs v) (sewnPathPowerInput N lane B gw freeLane owner slot a bank v) := by
  let w := atPathHost out slot a bank v
  let field : N.Tables (ℕ → Bool) := fun u z x =>
    extendWork ((progs u).retention.readInput (inputWords N oldEdge oldPort u z x ∘ Fin.cast (progs u).size))
  obtain ⟨physical,table⟩ := sewnRead_table N lane B gw freeLane owner aligned oldEdge oldPort edge port field v
    (fun i => w.edges i.val) (fun p => bank p.val)
  have old := B.read (FineView.tables N lane field) w.edges (Network.readExternal gw freeLane bank) v
  exact (congrArg (fun bits => extendWork ((progs v).retention.readInput bits))
    (funext fun j => physical (Fin.cast (progs v).size j))).trans (table.symm.trans old)

end Packing.SewnField

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


open BorderVNP.Cube BorderVNP.Cube.Physical Inherited.Site.Lineage Epoch.Round
attribute [local instance] portFintype

variable (rows : ∀ n hn, (M n hn).F.SiteRows) (number : e.Entry → ℕ)
    (seed : Site.Programs bottom.val.pack.layout) {np : ℕ}
    (ports : Port (fan S) (Fin (GridHosts.tileCount axes gridDepth)) T ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
    {cn cd blocks cb ch ck cs : ℕ} {Cell : Type} [DecidableEq Cell]
    {cell : (enrichedSewnLayout G axes gridDepth order position count M bottom installed q).Site → Cell}
    (slot : LiveBit (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell ↪ Slot cn cd blocks (ch*cb))
    (a : Physical.Path (enrichedSewnLayout G axes gridDepth order position count M bottom installed q) cell cn cd blocks cb ch ck cs)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth))

/-- The actual sewn private program reads the same original birth input as the
chosen enriched history on its reconstructed terminal words, in the same ordered
edge and port rows used to evaluate the terminal power slot. -/
theorem enrichedSewn_path_birthInput (v : ((packHistory bottom M.epoch T).term q).val.pack.layout.Site) :
    let state := ((packHistory bottom M.epoch T).term q).val
    let sewn := enrichedSewnLayout G axes gridDepth order position count M bottom installed q
    let last := M.terminalPrivatePrograms rows number bottom seed q
    let progs := enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T ports) hp q last
    birthInput sewn (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge) finProdFinEquiv.toEmbedding
      v (progs v) (atPathHost sewn slot a bank v) =
      birthInput state.pack.layout state.rows.edge ports v (M.historyPrivatePrograms rows number bottom seed T le_rfl q v)
        (enrichedPathPowerInput G axes gridDepth order position count M bottom installed hp.block q slot a bank v) := by
  intro state sewn last progs
  let L := (flattenPack T state.pack).layout
  let h := enrichedBlockHosts G axes gridDepth order position count M bottom installed q
  let fine := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos ((fan S)^T) copies count
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  have direct := SewnField.sewnPath_birthInput L fine h.bundle (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room)
    state.rows.edge (Flat.portRows T ports) (FieldExport.mergedEdges (fieldSewParams G axes gridDepth) hp state.rows.edge)
    finProdFinEquiv.toEmbedding last slot a bank v
  exact direct.trans (birthInput_flat T state.pack state.rows.edge ports v
    (M.historyPrivatePrograms rows number bottom seed T le_rfl q v) _)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePublishedPointers

/-! # Pinned scheduler pointers after the actual delivery-directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction TeamContraction.ProcessorSlots Packing RoutingOutputs

variable {w d : ℕ} (task : SignedTaskArena.Layout) (start : StartupArena) (team : Fin start.teams)
variable (slot : ℕ) (p : ReferencePacket w d)

/-- The true time-zero public scalar choices are still the routing table pointers at the
entry of the group schedule, after private placement and publishing the compacted delivery rows. -/
theorem BootResidence.demandPointers {k entries desc gap : ℕ} (count : ℕ) (other : Arg → Word w)
    (origin edges cells : ℕ) {f : BroadcastFrame} {advice : AdviceLayout} {mac : TeamOpcode.Macros w 8}
    {bits : List Bool} {bank : Bank w} {initial after placed : Memory w} {g : Fin k → Bool}
    (room : task.cube.stop < 2^w) :
    let B := start.operands team slot p
    let pub := B.bank (core (task.routeBank start.frame other) origin edges cells)
    B.Fits w → ∀ {F : Pins.ProcessorFields B.layout},
      BootResidence (F := F) start team slot p f advice pub mac bits initial bank g after →
      (privateLayout start.frame origin edges cells entries desc gap).Image (readings after) entries (readings placed) →
      start.next ≤ origin → ∀ rows : List Directory.Row,
      TablePointers (task.cube.table start.frame count) (readings (Directory.ISA.publish placed start.frame start.next rows)) := by
  intro B pub fits F history placement reserve rows
  obtain ⟨_,_,_,_,boot,resident⟩ := history
  have old := pinnedTablePointers_of_profile task start team slot count p other origin edges cells
    (Pins.extendGuess g) room fits boot resident
  apply old.transfer
  intro j hj
  have small : j < 112 ∧ j ≠ 9 := by simp at hj; omega
  have low : start.frame+j < start.next := by
    dsimp only [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  exact congrArg Fin.val (directoryPublished_low rows placement reserve (start.frame+j) low (fun eq => small.2 (Nat.add_left_cancel eq)))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedReportRows

/-! # Actual compact scalar-report rows of the native control publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalTallyAllocation

/-- The zero bit string fixes the public shape of one row. The report
interpreter fills these positions from its own chronological guesses. -/
noncomputable def controlRows (ctl : CellControlRows.Layout) (source : ℕ → ℕ) (scalars digits : ℕ) : List Row :=
  List.ofFn fun j : Fin (ctl.before source ctl.cells) =>
    let c := TypedTaskBuilder.globalCell ctl.toLayout source j.val
    ⟨c,source (ctl.banks+2*c+1),source (ctl.offsets+2*ctl.cables+c),List.replicate (scalars*digits) false⟩

variable {ctl : CellControlRows.Layout} {source : ℕ → ℕ} {scalars digits w : ℕ} {pre : BeforeTasks} {banks : CellBanks.Layout}
local notation "rows" => controlRows ctl source scalars digits

/-- Physical numbering, original receive base and canonical width at each
true compact index. The last three header fields remain in the same six-word row. -/
theorem controlRow_at (i : Fin (rows).length) :
    let c := TypedTaskBuilder.globalCell ctl.toLayout source i.val
    rows[i.val].number=c ∧ rows[i.val].base=source (ctl.banks+2*c+1) ∧
      rows[i.val].canonical=source (ctl.offsets+2*ctl.cables+c) ∧ rows[i.val].bits.length=scalars*digits := by
  simp only [controlRows,List.getElem_ofFn,List.length_replicate,and_self]

/-- Different compact ordinals name different globally owned cells. -/
theorem controlRow_injective : Function.Injective (fun i : Fin (rows).length => rows[i.val].number) := by
  intro i j eq
  have hi : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have hj : j.val < ctl.before source ctl.cells := by simpa [controlRows] using j.isLt
  change rows[i.val].number = rows[j.val].number at eq
  rw [(controlRow_at i).1,(controlRow_at j).1] at eq
  exact Fin.ext ((TypedTaskBuilder.global_spec ctl.toLayout source hi).2.2.symm.trans
    ((congrArg (ctl.before source) eq).trans (TypedTaskBuilder.global_spec ctl.toLayout source hj).2.2))

/-- All compact rows use the allocated bank of their actual global cell. -/
theorem controlRow_bank (cells : ctl.cells=banks.cells)
    (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (i : Fin (rows).length) : rows[i.val].InBank banks := by
  have valid : i.val < ctl.before source ctl.cells := by simpa [controlRows] using i.isLt
  have c := (TypedTaskBuilder.global_spec ctl.toLayout source valid).1
  obtain ⟨number,base,canonical,length⟩ := controlRow_at i
  exact ⟨number ▸ cells ▸ c,base.trans ((bases _ c).trans (congrArg banks.bank number.symm)),
    by rw [canonical,length]; exact widths _ c⟩

/-- Complete report-start ABI at the output of the six-word controller. The
public allocation can reserve more cells than the actual directory contains. -/
theorem controlRows_start (pub : Arg → Word w) (m : Memory w)
    (same : readings m=ctl.published source) (ptr : (pub 0).val=ctl.frame)
    (six : ctl.six=pre.six) (room : ctl.Room w) (count : banks.cells ≤ pre.bound.cells)
    (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start) (top : pre.limit < 2^w)
    (cells : ctl.cells=banks.cells) (bases : ∀ c < ctl.cells, source (ctl.banks+2*c+1)=banks.bank c)
    (widths : ∀ c < ctl.cells, source (ctl.offsets+2*ctl.cables+c)+scalars*digits ≤ banks.stride)
    (seed : (allocatedLayout pre ctl.frame ctl.control scalars digits).Seed (ctl.before source ctl.cells) (readings m))
    (control : ctl.control+27 < 2^w) :
    Start pub m (allocatedLayout pre ctl.frame ctl.control scalars digits) rows := by
  have len : (rows).length=ctl.before source ctl.cells := List.length_ofFn
  have bound : (rows).length ≤ ctl.cells := len ▸ ctl.toLayout.before_le source ctl.cells
  have fit := room.frame.1
  have endRows := room.result.2
  rw [six] at endRows
  have inBank := controlRow_bank cells bases widths
  refine ⟨ptr,len ▸ seed,by change ctl.frame+92 < 2^w; omega,control,by change pre.six+6*(rows).length < 2^w; omega,?_,?_,?_⟩
  · intro i
    have valid : i.val < ctl.before source ctl.cells := i.isLt.trans_eq len
    have stored := controller_header ctl source room valid (List.replicate (scalars*digits) false)
    change rows[i.val].Stored (pre.six+6*i.val) (readings m)
    simpa only [same,allocatedLayout,controlRows,List.getElem_ofFn,six] using stored
  · intro i
    exact row_fits_of_allocation (inBank i) count bankBefore top (i.isLt.trans_le ((bound.trans cells.le).trans count)) (controlRow_at i).2.2.2
  · intro i j _ k
    apply beyond_four_outside_le (inBank i) count bankBefore
    change pre.four ≤ pre.six+6*j.val+k.val
    have e : pre.four+4*pre.bound.cells=pre.six := rfl
    omega

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSparseOriginals

/-! # Genuine descriptor and private-body sources remain outside the RLE stores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellPacket CellSparse CellSparse.Packet

/-- The original task's descriptor prefix, opaque boxes, geometry rows and reported
count words lie in the low source region. The patched merged count and supplemental
records live between the fragment output and the call table. These bounds prove the
entire read-footprint condition of the physical sparse serializer. -/
theorem supplemental_inputRegion {Site : Type} (a : SignedTaskArena.Layout) (count : ℕ)
    (o : Supplement.Batch.Owned Site)
    (prefixEnd : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (tailEnd : o.layout.tail+12 ≤ a.fragments.external)
    (inputs : ∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external)
    (geometry : o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external)
    (merged : a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit)
    (supplement : a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)
    {addr : ℕ} (source : TypedSources o.typed addr) : inputRegion a count addr := by
  have calls : a.before.limit ≤ (a.tasks 0 0 0 0).tasks := Nat.le_add_right _ _
  rcases source with ⟨_,hi⟩ | ⟨c,member,lo,hi⟩
  · change addr < o.placed.descriptorBase+3*(Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra).length at hi
    rw [CellPacket.descriptors_length] at prefixEnd
    rw [List.length_append,show (Supplement.tailChunks o.layout o.placed o.geometry o.extra).length=4 from rfl,Nat.mul_add] at hi
    exact Or.inl (by omega)
  · change c ∈ Supplement.prefixChunks o.placed++Supplement.tailChunks o.layout o.placed o.geometry o.extra at member
    rcases List.mem_append.mp member with first | last
    · exact Or.inl (hi.trans_le (inputs c first))
    · simp only [Supplement.tailChunks,List.mem_cons,List.not_mem_nil,or_false] at last
      rcases last with rfl | rfl | rfl | rfl <;> simp only [Chunk.base,Chunk.endSource,List.length_cons,List.length_nil] at lo hi
      · exact Or.inr (Or.inl ⟨merged.1.trans lo,hi.trans_le (merged.2.trans calls)⟩)
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl ⟨supplement.1.trans lo,hi.trans_le (supplement.2.trans calls)⟩)
      · exact Or.inl (by omega)

/-- Distinct compact global-cell ordinals and the actual original-site windows imply
every independent typed task pointer, descriptor and data chunk survives publication. -/
theorem protected_supplemented {Site : Type} (a : SignedTaskArena.Layout) (frame ctl count : ℕ)
    (owned : ℕ → Owned) (old : ℕ → Supplement.Batch.Owned Site)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (placed : ∀ i < count, let o := old i
      o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail ∧
      o.layout.tail+12 ≤ a.fragments.external ∧
      (∀ c ∈ Supplement.prefixChunks o.placed, c.endSource ≤ a.fragments.external) ∧
      o.geometry+1+(o.placed.rows.flatMap record).length+(fieldList vector o.placed.reports).length ≤ a.fragments.external ∧
      (a.fragments.limit ≤ o.layout.merged ∧ o.layout.merged+1 ≤ a.before.limit) ∧
      (a.fragments.limit ≤ o.layout.supplement ∧ o.layout.supplement+(o.extra.flatMap record).length ≤ a.before.limit)) :
    Protected (batchLayout a frame ctl count) owned (fun i => (old i).typed) := by
  apply protected_from_arena a frame ctl count owned _ global width distinct
  intro i hi addr reads
  obtain ⟨first,last,boxes,geometry,merged,extra⟩ := placed i hi
  exact supplemental_inputRegion a count (old i) first last boxes geometry merged extra reads

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyAllocatedInputsPlacement

/-! # The true one-copy private placement supplies each allocated scanner site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open RoutingISA Packing.BottomReports Packing.BundleDirectory

/-- The site intervals follow from the actual slot writes of the private placement pass.
The original supplied count and fixed report gap precede the cumulative private string
volume of this cell, including descriptions with identical six-word headers. -/
theorem siteIntervals_of_placement {w : ℕ} {l : ReportLayout} (cs : List (ReportCell l))
    (place : PrivatePlacement.Layout) (before placed : ℕ → ℕ) (img : place.Image before place.entries placed)
    (fit : place.Fits w before) (receive stride : ℕ) {C : ℕ}
    (owner : Fin place.entries → Fin C) (src : Fin place.entries → ReportBundle)
    (owns : ∀ j, place.owner before j.val=(owner j).val)
    (grouped : ∀ c∈cs, c.bundles=(sourceRows owner c.number).map src)
    (physical : ∀ j, (src j).header.siteSlot =
      placed (receive+2*placed (place.raw+2*j.val)+1)+placed (place.raw+2*j.val+1))
    (banks : ∀ c∈cs, c.external=placed (receive+2*c.number+1) ∧ c.supplied=before (place.supplied+c.number))
    (tailGap : ∀ c∈cs, c.tailWidth ≤ place.gap)
    (volume : ∀ c∈cs, c.supplied+place.gap+placed (place.scratch+c.number) ≤ stride) :
    SiteIntervals cs place.desc stride := by
  intro c hc b hb
  rw [grouped c hc,List.mem_map] at hb
  obtain ⟨j,hj,rfl⟩ := hb
  have realOwner := (owns j).trans (mem_sourceRows.mp hj)
  have hn : c.number < place.cells := realOwner ▸ fit.owners j.val j.isLt
  have addr := physical j
  rw [img.owner_eq fit j.isLt,img.slots _ j.isLt,realOwner] at addr
  obtain ⟨bank,supplied⟩ := banks c hc
  rw [←bank,←supplied] at addr
  let cnt := fun i => PrivatePlacement.prefixCounts (place.owner before) place.desc i c.number
  have mono : Monotone cnt := monotone_nat_of_le_succ fun i => by
    simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ]
  have succ : cnt (j.val+1)=cnt j.val+place.desc := by simp [cnt,PrivatePlacement.prefixCounts,Finset.sum_range_succ,realOwner]
  have bound := mono j.isLt
  rw [succ] at bound
  have total := img.counters c.number hn
  change placed (place.scratch+c.number)=cnt place.entries at total
  change (src j).header.siteSlot=c.external+(c.supplied+place.gap+cnt j.val) at addr
  have gap := tailGap c hc
  have endAddr := volume c hc
  omega

/-- A physical bottom bundle, including the padded grid's reportBundle, has the
native private-row arithmetic bounds from its actual original marked sources and
reserved one-copy lane capacity. -/
theorem physicalBundle_siteRoom (h : BundleHeader) (body original : List CellSparse.Factor) (bank : ℕ → Bool)
    (l : ReportLayout) (w description : ℕ)
    (bodyRoom : (CellSparse.Packet.Source.boxBody body).length ≤ l.bodyCap)
    (descriptionRoom : l.fieldWidth+l.bodyCap+(TallySidecar.bits l.fieldWidth (positions h.orig original)).length ≤ description)
    (values : TallySidecar.Fits l.fieldWidth (positions h.orig original))
    (capacity : count original ≤ h.cap) (endAddr : h.boxBase+(h.orig+h.cap)<2^w) :
    (physicalBundle h body original bank).SiteRoom l w description := by
  refine ⟨bodyRoom,descriptionRoom,values,?_,?_,?_⟩
  · simpa only [physicalBundle,positions_length] using capacity
  · simp only [physicalBundle,positions_length]
    omega
  · intro i hi
    change i < (positions h.orig original).length at hi
    have hcount : i<count original := (positions_length h.orig original) ▸ hi
    have entry := congrArg (fun xs : List ℕ => xs[i]?) (positions_ranks h.orig original)
    have hg : i < (List.range' h.orig (count original)).length := by simpa using hcount
    simp only [List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hg,Option.map_some,
      Option.some.injEq,List.getElem_range'] at entry
    simp only [ReportBundle.relative,physicalBundle,List.getElem?_eq_getElem hi,Option.map_some,Option.getD_some,entry]
    omega

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDemandFreeOwner

/-! # A real free lane reads its own emitting directory's receiver -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Packing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission BorderVNP.Cube VPVNP.BurstRAM

variable {D R r K link V g m n C w entries desc : ℕ} (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (hg : 0<g) (room : r*(2*K+R*link)≤V*g) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r K link V g entries desc

private theorem free_source_row (z : FreePort R r K) :
    let a := freeLane hg room z
    ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
      (lp (a.1.1.val*V+a.1.2.val)).1 := by
  have row (u : Fin (R+1)) (p : Fin r) (f : Fin 2) (j : Fin K) :
      let a := freeLane hg room (fromField u p f j)
      ∃ i : Fin ((dir).directory pp lp).length, ((dir).directory pp lp)[i.val].cell=
        (lp (a.1.1.val*V+a.1.2.val)).1 := by
    obtain ⟨r,mem,_,_,_,_,_,_,same,_⟩ := freeLane_delivered hg room entries desc pp lp u p f j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp mem
    exact ⟨i,by simpa only [List.get_eq_getElem] using (congrArg Directory.Row.cell hi).trans same⟩
  rcases z with ⟨u,p,j|j⟩
  · exact row u p 0 j
  · exact row u p 1 j

/-- The physical descriptor writer's actual owner word agrees with its routing destination
at every live literal or private input lane, including cells that have just one such lane. -/
theorem free_owner_on_writer {ar : CubeArena.Layout} {pub : Arg → Word w} {mem : Memory w} {owner : ℕ → Fin (R+1)}
    (demand : DemandInput ar dir pp lp owner pub mem) (placement : LivePlacement N cell edgeID portID lp)
    (z : FreePort R r K) :
    let c := cell (N.attach (freeLane hg room z).1)
    readings mem ((DataWriter.layout (readings pub) (readings mem)).owners+2*c.val)=(owner c.val).val := by
  intro c
  obtain ⟨i,h⟩ := free_source_row hg room pp lp z (entries:=entries) (desc:=desc)
  have atCell : ((dir).directory pp lp)[i.val].cell=c.val :=
    h.trans (congrArg Prod.fst (placement (freeLane hg room z).1))
  simpa only [atCell,Nat.mul_comm 2] using (demand.cells i).1

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end
