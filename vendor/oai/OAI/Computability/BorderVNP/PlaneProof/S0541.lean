module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0532B
public import OAI.Computability.BorderVNP.PlaneProof.S0521B
public import OAI.Computability.BorderVNP.PlaneProof.S0531
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0533
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0498B
public import OAI.Computability.BorderVNP.PlaneProof.S0530
public import OAI.Computability.BorderVNP.PlaneProof.S0391
public import OAI.Computability.BorderVNP.PlaneProof.S0310

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPhysicalReportData

/-! # Physical local report rows and the sparse continuation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing FiniteEvaluator BorderVNP.Cube DiagonalTallyAllocation DiagonalTallyCellReports
open ReportDirectory TeamContraction.JointHeader DiagonalResidueRAM Crossing Packing.Inherited Packing.CellAddresses CellSparse
open RoutingISA.Evaluator

variable (t : Layout) {w team frame offsets control live ports bundles b : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (source : Fin bundles → ReportBundle)
variable (counts : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {mem : Memory w}

local notation "r" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "d" => t.bundleLayout frame control bundles
local notation "rows" => t.controlRows team frame offsets control live ports
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner (ReportBundle.header ∘ source)
local notation "host" => OpenSuffix.hostImage frame (readings mem)
local notation "cs" => directoryCells d rows r owner source (grouped d owner source host) counts

/-- The returned controls supply a fitted report scan and the true allocation
before the private report digits or the sparse argument have been chosen. -/
theorem Layout.signedReportPreparation (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    : ReportAllocation t.before t.after (t.cube.cellWriter frame control axis) r cs t.after.reportCursor ∧
      ∀ ret : Returns SignedPrep.controls pub mac s mem,
        PreparedReportInput pub ret.val.2.2 cs t.after.reportCursor description := by
  classical
  have alloc := t.signedDirectoryAllocation owner source place room axis counts receive supp marks expanded
  refine ⟨alloc,?_⟩
  intro ret
  obtain ⟨seed,controls⟩ := t.signedReportSeed owner source place room ctrlAt inputs ctl
  have controlBound := room.controlEnd.trans t.open_table_order.1
  have space : t.after.fresh<2^w ∧ t.dim<2^w := by
    unfold Layout.endAddress Layout.entry gateBase Layout.valuation Layout.tallyBits AfterTasks.localBase at endFit
    omega
  have image := (OpenSuffix.control_return_facts H ready ret).2.2.2
  change readings ret.val.2.2=(rows).published (grouped d owner source (OpenSuffix.hostImage (pub 0).val (readings mem))) at image
  rw [base] at image
  exact ReportDirectory.preparedInput_owned (banks:=t.cube.cellWriter frame control axis) (pre:=t.before) (post:=t.after)
    (l:=r) (q:=t.after.reportCursor) d rows owner source host counts (t.signedReportBindings room) base seed
    (room.controls_fit team) controls (by change control+28≤t.cube.cellBank; omega)
    (.inr (by change frame+96≤control; omega)) delivered widthFit space.2 sourceFit space.1
    alloc intervals privateFit image

/-- Construct the genuine per-team report directory immediately after its own
control scans. The original bundles and all received header widths determine
the cell list before any report digits or sparse calls have been sampled. -/
noncomputable def Layout.signedLocalReportData (axis : Fin (t.cube.n+1)) (description : ℕ)
    (ready : OpenSuffix.Ready H (pub 0).val (readings mem) w)
    (place : OpenSuffix.Placement H t.cube t.before frame (readings mem))
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (base : (pub 0).val=frame) (ctrlAt : readings mem (frame+92)=control)
    (inputs : readings mem (frame+44)=t.after.descriptors ∧ readings mem (frame+81)=t.cube.stop ∧
      readings mem (frame+95)=t.p.parameters)
    (ctl : ∀ i : Fin 37, readings mem (control+i.val)=t.controls i.val) (frameEnd : frame+112 ≤ control)
    (receive : ∀ c : Fin t.cube.cells, readings mem (offsets+2*t.cube.cables+c.val)+
      (t.p.report.gadgets*t.p.report.countWidth+weightedCopies ((BundleDirectory.sourceRows owner c.val).map source))
        ≤ t.cube.cellStride)
    (supp : ∀ c : Fin t.cube.cells, supplementWords ((BundleDirectory.sourceRows owner c.val).map source) ≤ t.p.report.supplementStride)
    (marks : ∀ j,(source j).positions.length ≤ t.p.report.marked)
    (expanded : (∑ j,(source j).useCount) ≤ t.p.report.uses)
    (delivered : ∀ j,(∃ c∈cs,(owner j).val=c.number) → (source j).delivered r description host ∧
      (source j).SiteRoom r w description)
    (intervals : SiteIntervals cs description t.cube.cellStride)
    (privateFit : ∀ c∈cs,c.privateWires+c.supplied+c.tailWidth<2^w)
    (widthFit : t.p.siteWidth ≤ w) (sourceFit : t.p.siteWidth+t.p.bodyCap<2^w)
    {u v k : ℕ} (endFit : t.endAddress w u v k<2^w)
    (arguments : ∀ (ret : Returns SignedPrep.controls pub mac s mem)
      (report : Returns prepareCellReports pub mac ret.val.2.1 ret.val.2.2),
      Nonempty (SignedPrep.ArgumentInput pub mac report.val.2.1 report.val.2.2)) :
    SignedPrep.LocalReportData pub mac s mem := by
  classical
  have prepared := (t.signedReportPreparation (mac:=mac) (s:=s) owner source counts axis description ready place room base ctrlAt inputs
    ctl frameEnd receive supp marks expanded delivered intervals privateFit widthFit sourceFit endFit).2
  exact ⟨r,cs,t.after.reportCursor,description,prepared,fun ret choices =>
    (arguments ret (assignedReportReturnEquiv (prepared ret) mac ret.val.2.1 choices)).some⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedSlottedReadback

/-! # Recovering the native slotted writer on the returned directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

/-- Recover the actual placement, room, and native slotted writer from a
profile's physical publication, even when the candidate stores the common
mathematical placement for its later scheduler. -/
theorem PublishedPin.actual_slotted
    (sources : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields
      pub mac v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) :
    let mid := epoch.val.2.2
    let pp := Directory.ISA.placement (readings mid) (loc).raw
    let lp := Directory.ISA.placement (readings mid) (tabs).livePairs
    published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory pp lp) ∧
    (loc).Fits w (readings prePlace) ∧ (loc).Image (readings prePlace) dir.entries (readings mid) ∧
    Nonempty (SlottedWriter task.cube dir pp lp (a.operands u slot packet).layout pub mid a.next
      (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
        (cell ∘ original))
      (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
      (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  obtain ⟨e,p,mid,last,placed,atPub,empty,empty₂,_,written,fit,image,_,_,_,_,⟨writer,_⟩,_⟩ := sources
  have first := SignedPrep.return_eq_of_empty pub mac (show epochPlacement.nativeOnly=true by decide) e epoch empty
  subst epoch
  have second := SignedPrep.return_eq_of_empty pub mac (show Directory.ISA.program.nativeOnly=true by decide) p published empty₂
  subst published
  subst mid
  subst last
  exact ⟨written,fit,image,⟨writer⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedChooserLayout

/-! # A common physical interval layout on all native returns of the signed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing BorderVNP.Cube Cube.Physical Cube.NativeIntervals LocalRow CubeArena CubeHeaderInstall
open TeamContraction.JointHeader VPVNP.BurstRAM

/-- The single absolute interval directory for the selected sparse cable slots. -/
def signedChooserLayout (a : CubeArena.Layout) (frame origin : ℕ) : Cube.NativeIntervals.Layout :=
  ⟨frame,origin,a.cables,a.publicBase,a.alphabet,a.widthBase,a.ordinalBase⟩

variable {w R X : ℕ} {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {slotted : Memory w} {base : ℕ} {pub : Arg → Word w} {f : BroadcastFrame} {old : Fin 81 → Word w}
    {fresh gates outputs width off ell controls : ℕ} {G : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
include room

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "image" => readings (Packing.Directory.ISA.publish slotted head base (D.directory pp lp))
local notation3 (prettyPrint := false) "t" => LabelIndex.layout head image

/-- Control words 48, 56, 57 and 58, together with the two occupied cable
fields published by the signed directory writer, give exactly the same
interval layout at every calling team. -/
theorem PinnedRawInput.signed_chooser_layout (origin : ℕ) (start : (t).cables=origin) (count : (t).cableCount=a.cables) :
    NativeIntervals.chooserLayout t head (image (head+48)) (image (head+57)) (image (head+58)) =
      signedChooserLayout a head origin := by
  have bound := room.arena
  have pos : 0<a.header.d := (Nat.succ_pos 1).trans_le room.alphabet
  have square : a.alphabet ≤ a.alphabet^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (pow_pos pos _)
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  obtain ⟨_,_,_,_,_⟩ := arena_label_arrays a
  have growth : a.powerBase+a.n+1=a.groupWeights := by simp only [Layout.groupWeights,Nat.add_assoc]
  have prior : a.ordinalBase≤a.powerBase := by
    dsimp only [Layout.powerBase]
    omega
  have f48 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 48) (value := a.publicBase) rfl (by omega)
  have f56 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 56) (value := a.alphabet) rfl (by omega)
  have f57 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 57) (value := a.widthBase) rfl (by omega)
  have f58 := room.boot.arenaOperand a old fresh G.length gates outputs width off ell
    (k := 58) (value := a.ordinalBase) rfl (by omega)
  change image (head+48)=a.publicBase at f48
  change (t).labels=a.alphabet at f56
  change image (head+57)=a.widthBase at f57
  change image (head+58)=a.ordinalBase at f58
  unfold NativeIntervals.chooserLayout signedChooserLayout
  rw [start,count,f48,f56,f57,f58]

/-- The genuine joint header also contains the pair directory and the two
static row widths read by the cable-host writer. -/
theorem PinnedRawInput.signed_host_operands :
    image (head+91)=a.pairDirectory ∧ image (head+93)=Tally.bankWidth a.n a.b a.h a.K a.s ∧
      image (head+94)=Tally.selectorWidth a.n a.K a.h := by
  have fit := room.arena
  have symbols := room.alphabet
  have base : 0<a.header.d*a.header.d := Nat.mul_pos (by omega) (by omega)
  have times : 0<(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks := by
    have positive := room.blocks
    positivity
  have words := Nat.le_mul_of_pos_left (Tally.bankWidth a.n a.b a.h a.K a.s) times
  have high : a.header.packetBase+(a.header.d*a.header.d)^(a.n+1)*2*a.header.blocks*Tally.bankWidth a.n a.b a.h a.K a.s ≤ a.publicBase := by
    dsimp only [Layout.publicBase,Layout.vertexBase,Layout.singleBank,Layout.packetEnd,bankStop]
    omega
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.writer_order
  have select := selector_room a.n a.b a.h a.K a.s
  exact ⟨room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 91) (value := a.pairDirectory) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 93) (value := Tally.bankWidth a.n a.b a.h a.K a.s) rfl (by omega),
    room.boot.arenaOperand a old fresh G.length gates outputs width off ell
      (k := 94) (value := Tally.selectorWidth a.n a.K a.h) rfl (by omega)⟩

/-- The published geometry begins at the real allocation destination.
Every initial triple fitting the emitted word count precedes the next cube header. -/
theorem PinnedRawInput.signed_cable_extent (occupied : 3*a.cables≤outputs) :
    GeometryAdvice.Allocation.dest fresh G.length gates outputs width+3*a.cables≤a.header.header := by
  have header := congrArg CubeHeaderInstall.Inputs.header room.geometry
  change a.header.header=GeometryAdvice.Allocation.stop fresh G.length gates outputs width w at header
  rw [header]
  change _≤GeometryAdvice.Allocation.dest fresh G.length gates outputs width+outputs+_+_
  omega

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskGeometryPublication

/-! # Address and marker bounds from the signed geometry output reservation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Packing Packing.RoutingOutputs GeometryAdvice

/-- The signed geometry emits its complete descriptor inverse after the
37 scalar controls and before the cube header. Its published marker and report
width bounds therefore suffice for the source geometry of the actual task scan. -/
theorem task_geometry_of_publication_at (a : SignedTaskArena.Layout) (mem : ℕ → ℕ) (scope : Option ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, scope.elim True (fun team => mem (a.cube.hostDirectory+2*c)=team) →
      mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem scope := by
  intro origin tbl ctl sorted markers ranks widths
  have start : frame+112 ≤ origin := by dsimp [origin,Allocation.dest,Allocation.temp]; omega
  have stop : origin+outputs ≤ a.cube.header.header := by
    rw [cube]; dsimp only [Allocation.stop,Allocation.packed,Allocation.dense,origin]; omega
  have address : frame+112 ≤ tbl.ends ∧ tbl.ends+2*a.cube.cables+a.cube.cells ≤ ctl ∧
      ctl+37+descriptorColumn+2*a.p.padded ≤ origin+outputs := by
    dsimp only [tbl,ctl,controlsBase,bases,RoutingOutputs.count] at total ⊢
    omega
  have headerBank := a.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owners,pairs,_⟩ := a.cube.group_order
  constructor
  · exact ⟨by omega,by omega,.inl (by omega),by omega,by omega,cellCap⟩
  · refine ⟨by omega,address.1,address.2.1,by omega,.inl (by omega),markers,ranks,?_⟩
    cases scope with
    | none => exact fun c hc => widths c hc trivial
    | some t => exact Or.inr ⟨fun c _ => by omega,fun c hc owned => widths c hc owned⟩

/-- An all-cell extent bound gives the unrestricted version of the same
physical marker and report geometry. -/
theorem task_geometry_of_publication (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
    {frame fresh profile gates outputs bits w J A descriptorColumn : ℕ}
    (low : frame+112 ≤ fresh) (cellCap : a.cube.cells ≤ a.p.report.cells)
    (total : a.cube.cables*3+(RoutingOutputs.count a.cube.cables a.cube.cells J A+
      ((a.cube.cells+(J+a.cube.cells))+(37+(descriptorColumn+2*a.p.padded)))) ≤ outputs)
    (cube : a.cube.header.header=Allocation.stop fresh profile gates outputs bits w) :
    let origin := Allocation.dest fresh profile gates outputs bits
    let tbl := bases origin a.cube.cables a.cube.cells J
    let ctl := controlsBase origin a.cube.cables a.cube.cells J A
    a.p.sorted=ctl+37+descriptorColumn →
    a.cube.cells ≤ a.p.stops ∧ a.p.stops+a.cube.cells ≤ a.p.padded →
    (∀ c < a.cube.cells, mem (a.p.sorted+a.p.padded+c)<a.p.padded ∧
      mem (a.p.sorted+a.p.padded+(a.p.stops+c))<a.p.padded) →
    (∀ c < a.cube.cells, mem (tbl.ends+2*a.cube.cables+c)+mem (a.before.tailWidths+c) ≤ a.cube.cellStride) →
    a.SparsePlacement frame ctl ∧ TaskSourceGeometry a frame tbl.ends ctl mem := by
  intro origin tbl ctl sorted markers ranks widths
  exact task_geometry_of_publication_at a mem none low cellCap total cube sorted markers ranks (fun c hc _ => widths c hc)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOriginalIssuedDirectory

/-! # The emitted directory as a directory of the original sources -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire)
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

local notation3 (prettyPrint := false) "originalDir" => directory scp final₁ (originalBoxes entry₁ known₁) hs hf
  priv₁ reports₁ args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

/-- The decoder's original input anchors and the public scheduling table give
the same mixed box array. All remaining directory fields are read from the
one returned word, including its box offsets. -/
noncomputable def originalIssuedDirectory
    (originals : boxes₁ = originalBoxes entry₁ known₁) :
    {normalized : SiteWords.Directory (Fin (roster (H₁).sites scp final₁).length) (Fin J₁) (cells+1) //
      directory₁=normalized} :=
  ⟨originalDir,congrArg (fun boxes => directory scp final₁ boxes hs hf priv₁ reports₁ args₁
    ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁) originals⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportSupplyStride

/-! # The returned source word and real report tail fit a single frozen cell bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open TeamScales DiagonalTallyCellReports Packing
open scoped BigOperators

private theorem groupWeight_le_total {J C : ℕ} (home : Fin J → Fin C) (source : Fin J → ReportBundle) (c : Fin C) :
    weightedCopies ((BundleDirectory.sourceRows home c.val).map source) ≤ ∑ j, (source j).useCount := by
  let f := fun j => (source j).useCount
  have sub : (BundleDirectory.sourceRows home c.val).Sublist (List.finRange J) := List.filter_sublist
  have charge := (sub.map f).sum_le_sum (fun x _ => Nat.zero_le x)
  simpa only [weightedCopies,List.map_map,Function.comp_def,List.finRange,List.map_ofFn,List.sum_ofFn,f] using charge

/-- A single receiving team's source report fits its actual cell stride.
Only the immutable original bundle roster is counted when bounding one
bucket of locally observed multiplicities. -/
theorem Layout.FinishWindows.reportSupplyStride {t : Layout} {r w p d expBits X P L reader n J : ℕ}
    (windows : t.FinishWindows r w p d expBits X P L reader) (hr : 1≤r) (hn : 1≤n)
    (word : t.p.report.countWidth=w) (uses : t.p.report.uses=t.cube.teams*(t.p.parameters*expBits))
    (stride : 3*(r*n)^2+1 ≤ t.cube.cellStride) (source : Fin J → ReportBundle)
    (home : Fin J → Fin t.cube.cells) (expanded : ∑ j,(source j).useCount ≤ t.p.report.uses)
    (m : ℕ → ℕ) (offsets : ℕ) (c : Fin t.cube.cells)
    (supplied : m (offsets+2*t.cube.cables+c.val) ≤ width n (1/5:ℝ)) :
    m (offsets+2*t.cube.cables+c.val) +
      (t.p.report.gadgets*t.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ t.cube.cellStride := by
  have small : width n (1/5:ℝ) ≤ n := Nat.floor_le_of_le
    ((Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1≤(n:ℝ)) (by norm_num : (1/5:ℝ)≤1)).trans_eq (Real.rpow_one _))
  have dim : t.p.report.gadgets ≤ t.dim+1 := (Nat.le_add_left ..).trans (Nat.le_succ _)
  have rectangle := windows.rectangle
  have counts : t.p.report.gadgets*t.p.report.countWidth ≤ r := by
    rw [word]
    calc
      _ ≤ (t.dim+1)*(w+1) := Nat.mul_le_mul dim (Nat.le_succ _)
      _ ≤ (512*(t.cube.teams+1))*((t.dim+1)*(w+1)) := Nat.le_mul_of_pos_left _ (by positivity)
      _ = 512*(t.cube.teams+1)*(t.dim+1)*(w+1) := by ring
      _ ≤ _ := (Nat.le_add_right ..).trans rectangle
  have bits := (groupWeight_le_total home source c).trans (expanded.trans (uses ▸ windows.slots))
  have square := Nat.le_self_pow (by decide : 2≠0) (r*n)
  have size := (Nat.le_mul_of_pos_left n hr).trans square
  have batches := (Nat.le_mul_of_pos_right r hn).trans square
  omega

end RoutingISA.SignedTaskArena

namespace Diagonal

open Crossing Branch Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open RoutingISA RoutingISA.SignedTaskArena GeometryAdvice TeamScales TeamContraction.ProcessorSlots
open DiagonalTallyCellReports
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] {D M : ℕ} [NeZero D] {G : PaidIdentity F D M}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The selected arena's width, global occurrence capacity and cell stride
are exactly those used by the emitted local allocation. The threshold data
and original roster suffice for arbitrary receiving memory. -/
theorem JointSchedule.frozenSignedTask_reportSupplyStride (n l size headerFactor : ℕ) (initial : StartupArena)
    (dir : Directory.Layout) (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories) (hn : 1≤n) :
    let r := stretch b.ρ n
    let w := b.physical.word n
    let expBits := Nat.clog 2 (r*(2*l+1)+1)
    let task := b.frozenSignedTask cube n l size headerFactor initial dir profile ceiling outputs field dirs
    ∀ {p d X P L reader J : ℕ}, task.FinishWindows r w p d expBits X P L reader →
      ∀ (source : Fin J → ReportBundle) (home : Fin J → Fin task.cube.cells),
      (∑ j,(source j).useCount) ≤ task.p.report.uses → ∀ (m : ℕ → ℕ) (offsets : ℕ) (c : Fin task.cube.cells),
      m (offsets+2*task.cube.cables+c.val) ≤ width n (1/5:ℝ) →
      m (offsets+2*task.cube.cables+c.val) +
        (task.p.report.gadgets*task.p.report.countWidth + weightedCopies ((BundleDirectory.sourceRows home c.val).map source)) ≤ task.cube.cellStride := by
  intro r w expBits task p d X P L reader J windows source home expanded
  exact windows.reportSupplyStride (stretch_one b.ρ n) hn rfl rfl le_rfl source home expanded

end Diagonal

end BorderVNP
end Computability
end OAI

end
