module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0461B
public import OAI.Computability.BorderVNP.PlaneProof.S0476B
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part10

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeHostFits

/-! # Address space of the actual host cable scatter

Every cable-table read, including a padded sparse row, lies below the
receiving-cell banks. The native physical-source readback places live bit
sources below the vertex directory. The external bit intervals lie wholly
inside receiving cells, so no copy can change any read of a later row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA Packing
open RoutingOutputs

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ)

local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Static public words and table pointers for the physical host copy. -/
structure HostWords : Prop where
  labels : (H).labels = a.publicBase
  alphabet : (H).alphabet = a.alphabet
  ordinals : (H).ordinals = a.ordinalBase
  cells : (H).cells = a.hostDirectory
  pairs : (H).pairs = a.pairDirectory
  blocks : (H).blocks = a.header.blocks
  width : (H).bc = a.h*a.b
  packetWidth : (H).bankWidth = Tally.bankWidth a.n a.b a.h a.K a.s

private theorem host_order :
    a.header.header ≤ a.cellBank ∧ a.publicBase+a.cells ≤ a.cellBank ∧
      a.ordinalBase+a.cables ≤ a.cellBank ∧ a.hostDirectory+2*a.cells ≤ a.cellBank ∧
      a.pairDirectory+3*a.alphabet^2 ≤ a.cellBank ∧ a.vertexBase ≤ a.cellBank := by
  obtain ⟨_,cells,owners,pair,host,records,pairBase,_⟩ := a.writer_order
  have group := a.group_order
  have power : a.ordinalBase+a.cables=a.powerBase := rfl
  have later : a.pairBase ≤ a.cellBank := Nat.le_add_right ..
  have vertex : a.vertexBase ≤ a.publicBase := Nat.le_add_right ..
  omega

private theorem metadata_low {origin J : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet) {i x : ℕ} (hi : i<(H).count) (side : Bool)
    (cells : ∀ s, (H).cell mem i s < a.cells) (read : x ∈ (H).rowReads mem i side) : x < a.cellBank := by
  obtain ⟨hs,labelsEnd,ord,host,pair,_⟩ := host_order a
  have src := cells false
  have dst := cells true
  have own := cells side
  have cable : (H).cables=origin := header.cables
  have count : (H).count=a.cables := header.edges
  have relative : (H).relative=origin+a.cables*3 := header.ends
  have bound : (H).key mem i < a.alphabet^2 := by
    rw [HostScatter.Layout.key,words.alphabet,pow_two]
    have le := Nat.mul_le_mul_right a.alphabet (Nat.succ_le_of_lt (names i hi false src))
    rw [Nat.succ_mul] at le
    exact (Nat.add_lt_add_left (names i hi true dst) _).trans_le le
  have bit : side.toNat ≤ 1 := by cases side <;> decide
  simp only [HostScatter.Layout.rowReads, List.mem_cons,List.not_mem_nil,or_false,
    words.cells,words.labels,words.pairs,words.ordinals,cable,relative] at read
  omega

/-- Every numerical side condition and the full immutable-read separation
of the host scatter follow from the physical layout, bounded real sources
and assigned endpoint intervals. Zero-width sparse rows are included. -/
theorem host_fits_of_arena {origin J w : ℕ} (header : Header frame origin a.cables a.cells J mem)
    (before : origin+5*a.cables ≤ a.header.header) (words : HostWords a frame mem)
    (radix : 0 < a.header.d) (width : 0 < a.h*a.b) (room : a.stop < 2^w)
    (names : ∀ i < (H).count, ∀ side, (H).cell mem i side < a.cells → mem ((H).labels+(H).cell mem i side)<a.alphabet)
    (allCells : 0<a.cells → ∀ i < (H).count, ∀ side, (H).cell mem i side<a.cells)
    (positiveCells : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 → (H).cell mem i side<a.cells)
    (bank : ∀ c < a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride)
    (slots : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride)
    (ordinals : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
      mem ((H).ordinals+i)+(H).width mem i ≤ a.header.blocks*(a.h*a.b))
    (bits : ∀ i < (H).count, ∀ side, (H).Owned mem i side → ∀ j < (H).width mem i, (H).source mem i side j < a.vertexBase) :
    (H).Fits w mem := by
  obtain ⟨secondary,_,_,host,_,vertex⟩ := host_order a
  have bankTop : a.cellBank ≤ a.stop := Nat.le_add_right ..
  have cnt : (H).count = a.cables := header.edges
  have cable : (H).cables = origin := header.cables
  have posBank : 0<Tally.bankWidth a.n a.b a.h a.K a.s := by
    have digit := (Tally.demandOffset_range (K:=a.K) ((0 : Vertex a.n),false) (⟨0,width⟩ : Fin (a.h*a.b))).2
    unfold Tally.bankWidth
    omega
  have stride := (Padding.physicalRoom_of_arena a frame 0 0 radix room).stride
  have dest := host_dest a frame mem words.cells bank
    (fun i hi side owned => ⟨positiveCells i hi side owned.1,slots i hi side owned⟩)
  refine ⟨⟨words.width ▸ width,words.packetWidth ▸ posBank⟩,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · omega
  · omega
  · intro i hi side nz _
    have bound := positiveCells i hi side nz
    rw [words.cells]; omega
  · intro i hi side owns x read
    exact ((metadata_low a frame mem header before words names hi side
      (fun s => positiveCells i hi s owns.1) read).trans_le bankTop).trans room
  · intro i hi side owns j hj
    exact ((bits i hi side owns j hj).trans_le (vertex.trans bankTop)).trans room
  · simpa only [words.blocks,words.width] using stride
  · simpa only [words.blocks,words.width] using ordinals
  · intro i hi side own
    exact (dest i hi side own).2.trans room.le
  · intro i hi side owns x input
    have positive := Nat.zero_lt_of_lt (positiveCells i hi side owns.1)
    obtain ⟨k,hk,s,metadata | ⟨live,j,hj,rfl⟩⟩ := input
    · exact .inl ((metadata_low a frame mem header before words names hk s (allCells positive k hk) metadata).trans_le (dest i hi side owns).1)
    · exact .inl ((bits k hk s live j hj).trans_le (vertex.trans (dest i hi side owns).1))

end FiniteEvaluator.CubeAllocation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenControls

/-! # Reading the two marked sort banks and the signed controls after host scatter

Only the physical endpoint cells are written by the host copy. The compact
bundle producer then writes the allocated range and row tables. Consequently
the geometry's stable-sort certificate and the signed controls supply the
actual subroutine inputs at both boundaries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open CellPacketGeometry RoutingISA.CellPacket

/-- Reading the same two physical banks preserves the complete stable bundle
certificate, including the exact range and source words for each global cell. -/
theorem SectionSpec.transfer {C N b dest : ℕ} {owner : Fin N → Fin C} {header : Fin N → BundleHeader}
    {rect : C+6*N+C ≤ 2^b} {m m' : ℕ → ℕ} (h : SectionSpec rect owner header m dest)
    (keep : ∀ a, dest ≤ a → a < dest+2^b+2^b → m' a=m a) : SectionSpec rect owner header m' dest := by
  have rank (i : Fin (2^b)) : m' (dest+(2^b+i.val)) = m (dest+(2^b+i.val)) := by
    have hi := i.isLt
    exact keep _ (by omega) (by omega)
  refine ⟨fun i => (rank i).trans_lt (h.rankBound i),fun c => ?_,fun c => ?_⟩
  · simpa only [rank] using h.markerOrder c
  · obtain ⟨len,words⟩ := h.cell c
    simp only [sectionRange] at len words
    simp only [sectionRange,rank]
    refine ⟨len,fun i => ?_⟩
    have hi := i.isLt
    have ordered := h.markerOrder c
    have stop := h.rankBound (Markers.stop rect c)
    change m' (dest+m (dest+(2^b+(Markers.start rect c).val))+1+i.val) = _
    rw [keep _ (by omega) (by omega)]
    exact words i

end Packing.BottomReports.BundleSort

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}

/-- The ten ordinary frame locations consumed by the two physical producers. -/
structure Layout.OpenFields (t : Layout) (team frame offsets control live ports bundles : ℕ) (m : ℕ → ℕ) : Prop where
  teamWord : m frame=team
  cells : m (frame+15)=t.cube.cells
  bundlesWord : m (frame+66)=bundles
  banks : m (frame+72)=t.cube.hostDirectory
  offsetsWord : m (frame+87)=offsets
  cables : m (frame+7)=t.cube.cables
  liveWord : m (frame+65)=live
  portsWord : m (frame+1)*m (frame+67)=ports
  controlWord : m (frame+92)=control

/-- The routing header gives the cable, offset and live pointers. The remaining
operands are the processor team, cell and bundle counts, physical bank and
secondary-control pointers from the signed frame. -/
theorem Layout.OpenFields.of_header {origin : ℕ} {m : ℕ → ℕ}
    (hdr : RoutingOutputs.Header frame origin t.cube.cables t.cube.cells bundles m)
    (teamWord : m frame=team) (cells : m (frame+15)=t.cube.cells) (bundle : m (frame+66)=bundles)
    (bank : m (frame+72)=t.cube.hostDirectory) (portsWord : m (frame+1)*m (frame+67)=ports)
    (ctrl : m (frame+92)=control) :
    t.OpenFields team frame (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).ends control
      (RoutingOutputs.bases origin t.cube.cables t.cube.cells bundles).livePairs ports bundles m :=
  ⟨teamWord,cells,bundle,bank,hdr.ends,hdr.edges,hdr.livePairs,portsWord,ctrl⟩

/-- The raw frame remains sufficient on any later image preserving its actually
addressed words. In particular the private count at index 46 is unrestricted. -/
theorem Layout.OpenFields.transfer {m m' : ℕ → ℕ} (h : t.OpenFields team frame offsets control live ports bundles m)
    (keep : ∀ i ∈ [0,1,7,15,65,66,67,72,87,92], m' (frame+i)=m (frame+i)) :
    t.OpenFields team frame offsets control live ports bundles m' := by
  have first := keep 0 (by decide)
  simp only [Nat.add_zero] at first
  exact ⟨first.trans h.teamWord,(keep 15 (by decide)).trans h.cells,(keep 66 (by decide)).trans h.bundlesWord,
    (keep 72 (by decide)).trans h.banks,(keep 87 (by decide)).trans h.offsetsWord,
    (keep 7 (by decide)).trans h.cables,(keep 65 (by decide)).trans h.liveWord,
    by rw [keep 1 (by decide),keep 67 (by decide),h.portsWord],(keep 92 (by decide)).trans h.controlWord⟩

/-- The four directory words and eight row-control operands are the actual
published signed vector, for every team and every number of retained bundles. -/
theorem Layout.OpenFields.inputs {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val) :
    (t.bundleLayout frame control bundles).loaded frame m ∧ (t.controlRows team frame offsets control live ports).Fields m := by
  exact ⟨⟨rfl,f.cells,f.bundlesWord,f.controlWord,ctl 18,ctl 19,ctl 20,ctl 21⟩,
    ⟨⟨f.teamWord,f.cells,f.banks,f.offsetsWord,f.cables,f.liveWord,f.portsWord,f.controlWord⟩,
      ⟨ctl 11,ctl 12,ctl 13,ctl 14,ctl 15,ctl 16,ctl 17,ctl 18⟩⟩⟩

variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BundleHeader)

local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- Geometry and signed frame at the entry of the suffix imply all memory
preconditions of both directory writers on their actual intermediate images. -/
theorem Layout.open_inputs_read {m : ℕ → ℕ} (f : t.OpenFields team frame offsets control live ports bundles m)
    (ctl : ∀ i : Fin 37, m (control+i.val)=t.controls i.val)
    (rect : t.cube.cells+6*bundles+t.cube.cells ≤ 2^b)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec rect owner header m t.p.bundlePayload)
    (primary : frame+112 ≤ t.cube.cellBank) (directory : control+37 ≤ t.cube.cellBank)
    (sorted : t.p.bundleInverse+2^b ≤ t.cube.cellBank)
    (hostDest : let h := HostScatter.Layout.fromFrame frame m
      ∀ i < h.count, ∀ side, h.Owned m i side → t.cube.cellBank ≤ h.dest m i side) :
    (H).bundles.loaded frame (OpenSuffix.hostImage frame m) ∧
      (H).bundles.Sections (H).groups (H).sortWidth (OpenSuffix.hostImage frame m) ∧
      BundleDirectory.«prefix» (H).groups (H).bundles.cells=(H).bundles.bundles ∧
      (H).control.Fields ((H).bundleImage frame m) := by
  have host (a : ℕ) (lo : a<t.cube.cellBank) : OpenSuffix.hostImage frame m a=m a :=
    HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own => .inl (lo.trans_le (hostDest i hi side own)))
  have retained := sort.transfer (m':=OpenSuffix.hostImage frame m) (fun a _ hi => host a (by omega))
  have loaded := (f.transfer t (fun i hi => host _ (by simp at hi; omega))).inputs t
    (fun i => (host _ (by have := i.isLt; omega)).trans (ctl i))
  have deck := t.constants_le_before
  have cell := t.cube.separated.2.2.2.2.2
  have base : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase; omega
  have clear := OpenSuffix.afterDeck_of_allocation (H) t.before le_rfl rfl rfl rfl rfl
  have after (a : ℕ) (lo : a<t.cube.cellBank) : (H).bundleImage frame m a=m a :=
    ((H).bundles.image_outside _ _ _ _ (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.ranges)))))
      (.inl (lo.trans_le (cell.trans (base.trans (deck.trans clear.bundles)))))).trans (host a lo)
  have fields := (f.transfer t (fun i hi => after _ (by simp at hi; omega))).inputs t
    (fun i => (after _ (by have := i.isLt; omega)).trans (ctl i))
  exact ⟨loaded.1,(H).bundles.sections_of_sort owner header rect _ bank retained,
    BundleDirectory.prefix_groups owner header,fields.2⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedControlReportSetup

/-! # Preparing actual signed report guesses after a returning owned-control program

The compact owned rows come from the stable bundle and control producers. The
physical cell assignments are attached to those rows in that order. The signed
report setup follows from the true returned memory image and the address bounds
and delivered original-site words of the native directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open scoped Classical

/-- The report instruction and the positive native fiber use the same public
frame, seed, word bounds and genuine source reads at every possible tape. -/
theorem PreparedReportInput.reportSetup {l : ReportLayout} {w : ℕ} {pub : Arg → Word w} {m : Memory w}
    {q : ReportCursor} {description : ℕ} (ss : List (AssignedCell l))
    (setup : PreparedReportInput pub m (ss.map AssignedCell.report) q description) :
    ReportSetup pub m q description ss :=
  ⟨setup.framePointer,setup.first,by simpa only [List.length_map] using setup.seeded,setup.frameRoom,setup.controlRoom,
    by simpa only [List.length_map] using setup.headerRoom,setup.rawRoom,setup.inputs⟩

namespace ReportDirectory

open Crossing Packing Packing.Inherited Packing.CellAddresses CellSparse
open FiniteEvaluator.OpenSuffix DiagonalTallyAllocation
open RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {D ns ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne)
variable (portID : P ↪ Fin np) (siteOwner : Fin ns → ℕ) (state : N.Site → Site)
variable (g : ∀ c, Fin (guessedSize N cell c) → Bool)
variable (a : ∀ c, Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
variable (x : ∀ c, Fin (suppliedSize N cell c) → Bool)
variable (bottom : ℕ → List BottomReports.Bundle) (observed : ℕ → List (Bool × Option ℕ))

/-- Attach the actual private wire choices, supplied words and original box
inventory to each compact row at its own global cell. -/
noncomputable def assigned {l : ReportLayout} (cs : List (ReportCell l)) :=
  cs.map fun r => FinalCell.assignedReport N cell r.number siteID edgeID portID siteOwner state r
    (g r.number) (a r.number) (x r.number) (bottom r.number) (observed r.number)

/-- Erasing the private assignment leaves the native producer's original rows. -/
theorem assigned_report {l : ReportLayout} (cs : List (ReportCell l)) :
    (assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs).map AssignedCell.report = cs := by
  simp [assigned,FinalCell.assignedReport,List.map_map,Function.comp_def]

variable {w : ℕ} {p : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout} {l : ReportLayout} {q : ReportCursor}

/-- Every actual four-stage control return with its proved image enters signed
report preparation on the compact directory's real header, source and count
tables. No prior report choices are used in the source-read certification. -/
theorem setup_after_controls (d : BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (sortWidth description : ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)
    (ret : Returns controls p mac s m) :
    let H : Inputs := ⟨d,BundleDirectory.groups owner fun j => (source j).header,sortWidth,rows⟩
    let raw := hostImage (p 0).val (readings m)
    let middle := grouped d owner source raw
    let cs := directoryCells d rows l owner source middle counts
    let ss := assigned N cell siteID edgeID portID siteOwner state g a x bottom observed cs
    H.ReturnImage ret → Bindings pre d rows l → (p 0).val=l.frame → l.seed q (raw (l.frame+90)) raw →
    rows.Room w → l.ScannerControls raw → l.control+28 ≤ banks.bankStart →
    (l.control+28 ≤ l.frame ∨ l.frame+96 ≤ l.control) →
    (∀ j, (∃ c∈cs, (owner j).val=c.number) → (source j).delivered l description raw ∧ (source j).SiteRoom l w description) →
    l.fieldWidth ≤ w → l.parameters+l.gadgets < 2^w → l.fieldWidth+l.bodyCap < 2^w → post.fresh < 2^w →
    ReportAllocation pre post banks l cs q → SiteIntervals cs description banks.stride →
    (∀ c∈cs, c.privateWires+c.supplied+c.tailWidth<2^w) → ReportSetup p ret.val.2.2 q description ss := by
  intro H raw middle cs ss actual bind fp seed room ctrl controlBefore apart delivered width coord rawRoom space alloc slots endFit
  have image : readings ret.val.2.2=rows.published middle := actual.2.2
  have real := preparedInput_owned d rows owner source raw counts bind fp seed room ctrl controlBefore apart
    delivered width coord rawRoom space alloc slots endFit image
  have original := assigned_report N cell siteID edgeID portID siteOwner state g a x bottom observed cs
  exact PreparedReportInput.reportSetup ss (original.symm ▸ real)

end ReportDirectory
end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenNativeReturn

/-! # Returning the physical endpoint and occupancy columns from a named shortening step -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

open Cover Crossing Shortening Shortening.Adaptive Shortening.PublicParallel Shortening.PublicDenseReceipt
open Shortening.StaticRows Epoch Epoch.Round Packing Packing.DirectoryCircuit Packing.CellAddressCircuit
open Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1600000

variable {D m b k last high w np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {path : SourcePath b e h H ν} {V E cap : ℕ → ℕ}
    {Extra : ℕ → Type*} {keep : ∀ j,path.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b,path.Node last high V E w k i} (r : path.NamedRun last high V E w cap keep hk nodes)
    (i : Fin b) (S : Format) (header : WorkWords.Ports np) (leaf : P ↪ Fin np)
local notation3 (prettyPrint := false) "A" i => Shortening.PublicDenseReceipt.Seed (path.pattern i).bins
  (path.asPath.depth last high (Fin.val i+1))
local notation3 (prettyPrint := false) "geo" j => path.StatePins last high V E w j
local notation3 (prettyPrint := false) "ww" j => WithWidths (geo j) (V j) w
local notation3 (prettyPrint := false) "child" => S.Output (geo i.val) (V i.val) w w
local notation3 (prettyPrint := false) "input" => ((Fin k × child) ⊕ Words (A i) e.count w)
local notation3 (prettyPrint := false) "O" => r.operands i
local notation3 (prettyPrint := false) "ctx" => Shared.Context input (O).Pin (ww (i.val+1)) (k*E i.val) w
local notation3 (prettyPrint := false) "oldHeader" => header.nested k V i.val
local notation3 (prettyPrint := false) "nextHeader" => (oldHeader).parallel k (V i.val)
variable (rect : ∀ j : Fin b,V (j.val+1)=siteCapacity e (k*V j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (edgeRect : ∀ j : Fin b,E (j.val+1)=edgeCapacity e (k*E j.val)
    (Fintype.card (ProgramSchemas.Seeds path last high j)))
variable (fits : ∀ j : Fin b,V (j.val+1) ≤ 2^w) (hm : 0 < m)
variable (c : Fin k → NamedState.Admissible (path.NamedGood last high V E w cap keep) i.val)
    (q : (r.program.stage i c).Index e) (old : ∀ j,Site.Programs (c j).val.placed.pack.layout)
    (y : Fin k → S.Output (path.StatePins last high V E w i.val) (V i.val) w w → Bool)
    (next : Frame ((Fin k × S.Output (path.StatePins last high V E w i.val) (V i.val) w w) ⊕
      Words (ProgramSchemas.Seeds path last high i) e.count w)
      (WithWidths (path.StatePins last high V E w (i.val+1)) (V (i.val+1)) w ⊕ Unit))
    (names : ∀ j : Fin b, ProgramSchemas.Seeds path last high j → ℕ) (position : e.Entry → ℕ)
    (bound : ℕ → ℕ) (previous : ∀ j, Read header leaf bound i.val S (c j) (old j) (y j))
local notation3 (prettyPrint := false) "st" => r.program.stage i c
local notation3 (prettyPrint := false) "p" => raw (fun j => (c j).val.placed)
local notation3 (prettyPrint := false) "site" => parallelName (fun j => (c j).val.names.sites)
local notation3 (prettyPrint := false) "slot" => (st).slot.trans (finCongr (r.installed i c).capacity).toEmbedding
local notation3 (prettyPrint := false) "port" => Parallel.nestedPorts k leaf (i.val+1)
local notation3 (prettyPrint := false) "words" => (fun z : Fin k × geo i.val => (c z.1).val.words z.2)
local notation3 (prettyPrint := false) "basePin" => geoPin (path := path) (last := last) (high := high)
  (V := V) (E := E) (w := w) (k := k) i S

local notation3 (prettyPrint := false) "a₀" => assignment r i S c q y
local notation3 (prettyPrint := false) "x" => (sourceWith r i S next).eval a₀
local notation3 (prettyPrint := false) "current" => r.program.advance i c q
local notation3 (prettyPrint := false) "pr" => r.program.savePrivatePrograms r.saveNames (r.privateSiteRows leaf names)
  position i c q old
local notation3 (prettyPrint := false) "sID" => siteRows e (st).input site (r.directorySeed i).toEmbedding
local notation3 (prettyPrint := false) "geom" => (nodes i).eval (Sum.elim words (NamedReceipt.word (st) (r.fits i c) q)) ∘ Sum.inl
/-- The successor's checked routed fields and the two constant references
are exactly the corresponding pins in the shared gate list. -/
theorem returned_wires (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    x ∘ resultPin r i S = (Diagonal.ExternalSew.FieldExport.constants _).eval geom := by
  funext z
  rcases z with z|z
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact (Shared.source_widths (O) basePin next a₀ (.inl z)).trans
      ((congrFun returned.geometry z).trans (congrFun (r.geometry_words i c q).symm z))
  · rw [Diagonal.ExternalSew.FieldExport.constants_eval]
    exact Shared.source_literal (O) basePin next a₀ z

include previous in
/-- Every live cable and external port of the returned stage has its true
endpoint and width in the chosen source. Empty cable and port slots read zero. -/
theorem new_endpoints (base : (PortTable.mk np leaf header).Widths bits w)
    (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl)) :
    Views.EndpointData ((st).result e q).pack.layout (newFields r i S header rect edgeRect fits)
      sID (r.resultCableRows i c q) port x := by
  have wires := returned_wires r i S header leaf c q old y next names position bound returned
  have small := header.nested_widths leaf k V base i.val
  exact r.sharedResultEndpoints i c q oldHeader (Parallel.nestedPorts k leaf i.val)
    (fun j => (previous j).widths.ports) small (fits i) (rect i) (edgeRect i) (resultPin r i S) x wires

/-- An enabled slot is exactly one of the physical output cables before
the second dense save of the selected stage. -/
theorem new_occupied (returned : WidthRead header leaf bound (i.val+1) current pr (next.eval a₀ ∘ Sum.inl))
    (a : Fin (edgeCapacity e (k*E i.val) (Fintype.card (A i)))) :
    x (newOccupied r i S edgeRect a) = true ↔ a ∈ Set.range (r.resultCableRows i c q) :=
  r.sharedResultOccupied i c q (edgeRect i) (resultPin r i S) x
    (returned_wires r i S header leaf c q old y next names position bound returned) a

/-- The actual returned owner code uses the site's scheduled numeric row. -/
theorem site_keys :
    (sID).trans ((newFields r i S header rect edgeRect fits).sites.trans Fin.valEmbedding) =
      (sID).trans Fin.valEmbedding := by
  apply DFunLike.ext
  intro v
  exact Ports.sharedResultSite ..

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun.NativeTape

end BorderVNP
end Computability
end OAI

end
