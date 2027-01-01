module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0592
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public import OAI.Computability.BorderVNP.PlaneProof.S0589
public import OAI.Computability.BorderVNP.PlaneProof.S0561B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeInputAt

/-! # The actual sparse input and its original reported cells on one prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 6000 in
/-- The single input issued by this returned sparse builder. Its logical
graph, transferred bytes and compact ordinals refer to the same actual
pre-call prefix, before any private evaluator acceptance. -/
structure SparseEmission.NativeInputAt (description : ℕ) where
  /-- Selected argument source at the physical call memory. -/
  native : PinStart.SparseSource id U p
  /-- The emitted typed array ends at the actual recorded builder return. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Verified physical geometry, ordering and payload bounds on this patch. -/
  facts : ReachedReportCells (n:=n) e patch row description
  /-- The compact directory is obtained from the actual cell order. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  count : native.source.count=num
  owned : native.source.owned=os
  tasks : native.source.tasks=task
  /-- Global logical cell before dispatch compaction. -/
  logicalAt : native.logicalAt=logical
  /-- Packed original bit payload in the emitted sparse directory. -/
  bytesAt : native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)
  /-- The private dispatcher materializes the same graph and bytes. -/
  generated : ∃ out : Evaluator.GeneratedCells SparseExterior.driver n pub p.2.val.2.2,
    out.cell=native.logicalAt ∧ out.payload=native.bytesAt

set_option maxHeartbeats 2400000 in
set_option maxRecDepth 6000 in
/-- Read the selected issued source directly from the real producer and its
end address, retaining both the compact and uncompressed representations. -/
noncomputable def SparseEmission.nativeInputAt {u v k description : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (facts : ReachedReportCells (n:=n) e patch row description) (address : patch.built=(stages).2.1.val.2.2) :
    SparseEmission.NativeInputAt id U p e patch row description := by
  classical
  let selected := e.source_at_reached id U p patch row place geo limit fp word controls taskFields facts address
  let native := selected.choose
  obtain ⟨logicalRows,packedRows,roster,counted,owned,taskRows,_⟩ := selected.choose_spec
  exact ⟨native,address,facts,roster,counted,owned,taskRows,logicalRows,packedRows,native.generated id U⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalWriterResidentWords

/-! # The original writer and its complete cell-owner array -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r teams d link inner n w : ℕ} {Edge : Type} {G : Wiring R r teams d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {F : PreparationFrame G L ar decl header pin pub mac reg mem}
    {fixed : Block (R+1)} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)} {template : Frame} {count : ℕ}
    {raw : SharedWords ar decl} {scan after : TeamRows.Returns (Fin (R+1)) ar w}


/-- Retain the observed original transmission at the resident owner and identify
all its owner words, for the same routed payload and physical scan. -/
theorem PreparationFrame.originalWriterAndWords {q : Matching ar registered decl raw.val}
    {packetLabel residentLabel : Fin ar.cells → Label (ar.n+1) ar.header.d}
    (physical : F.OwnedRouteOn fixed id registered template count raw q scan ∧ after=scan)
    (names : registered=resident) (labels : packetLabel=residentLabel) :
    let real := originalMatchAtOwner (raw:=raw) q names
    (F.OwnedRouteOn fixed id resident template count raw real scan ∧ after=scan) ∧
      (real.val.1=q.val.1 ∧ HEq real.val q.val) ∧
      routedOwnerWord ar registered packetLabel q.val=routedOwnerWord ar resident residentLabel real.val := by
  let data := PreparationFrame.originalWriterAtOwner physical names
  exact ⟨data.1, data.2, SignedPrep.routedOwnerWord_of_original (packet:=q.val)
    (resident:=(originalMatchAtOwner (raw:=raw) q names).val) names labels data.2.1.symm⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExactCandidateReportCut

/-! # A report proposal on the concrete common chart of a returned team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM DiagonalTallyCellReports RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep

variable {T C : ℕ} {charts : Fin T → ReportLayout} (R : ReceivedRows charts C)
    {l l' : ReportLayout}

/-- Regard the actual returned directory as a directory on the selected
common report layout. -/
def onCommonChart (common : charts=fun _ => l) : ReceivedRows (fun _ : Fin T => l) C := common ▸ R

/-- The original source assignment on each returned team after recognizing
its common report layout. -/
def onCommonProposal (common : charts=fun _ => l) (src : ∀ u, ReportAssignments (R.cells u)) :
    ∀ u, ReportAssignments ((R.onCommonChart common).cells u) := by
  subst charts
  exact src

/-- Both the chosen layout and the native frame equality preserve the tape
and the sparse continuation on the particular original report return. -/
theorem exactSourceCut (common : charts=fun _ => l) (localFrame : l=l')
    (src : ∀ u, ReportAssignments (R.cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {desc : ℕ} (read : ReportArgumentCut actual (src u) cur desc) :
    Nonempty (ReportArgumentCut actual
      ((R.onCommonChart common).assignmentsAtLayout localFrame (R.onCommonProposal common src) u) cur desc) := by
  subst charts
  exact ⟨R.cutAtLayout localFrame src u actual read⟩

/-- Transport the proposal along an equality of physical frame families,
keeping the observed native return fixed, then identify the public frame
on which its original selected team actually runs. -/
theorem sourceCutOnFrames {Frames : Type*} {shape : Frames → Fin T → ReportLayout}
    (directory : (fs : Frames) → ReceivedRows (shape fs) C) {physical uniform : Frames}
    (alignment : physical=uniform) (common : shape uniform=fun _ => l) (active : l=l')
    (src : ∀ u, ReportAssignments ((directory physical).cells u)) (u : Fin T) {w : ℕ} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w} (actual : Returns prepareCellReports pub mac s m)
    {cur : ReportCursor} {description : ℕ} (cut : ReportArgumentCut actual (src u) cur description) :
    let rr := directory uniform
    let proposed := cast (congrArg (fun fs => (t : Fin T) → ReportAssignments ((directory fs).cells t)) alignment) src
    Nonempty (ReportArgumentCut actual
      ((rr.onCommonChart common).assignmentsAtLayout active (rr.onCommonProposal common proposed) u) cur description) := by
  subst uniform
  exact (directory physical).exactSourceCut common active src u actual cut

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRecoveredFrameCandidate

/-! # Retrieving the same arrived candidate along a selected source inverse -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0566 (runAt)
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local notation3 (prettyPrint := false) "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local notation3 (prettyPrint := false) "slots" => entries+sa.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local notation3 (prettyPrint := false) "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

/-- Any physical candidate certificate built from the original returned
site, its true writer and its actual owned scanner can be read on the
selected source inverse. The replayed writer here carries all the label,
pin and end-state evidence required by the candidate builder. -/
theorem PreparationFrame.sourceEquiv_recovered_candidate
    (certificate : HeaderExterior L header → NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners →
      TeamRows.Returns (Fin (R+1)) sa.cube w → Prop)
    (reached : ∀ operands : SharedWords sa.cube decl, let source := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin source.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source source.1) →
        (∀ u, (H u).pub=pub source.1 u ∧ (H u).macros=mac source.1 u ∧ (H u).history.val.2=(source.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=operands.val →
        ∀ (route : Matching sa.cube owners decl (f.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) sa.cube w),
          OwnedHandoff f F.rows (F.source source.1) sa.cube decl F.group template sa.id slots endRows →
          ObservedOwned sa.cube decl F.group endRows owners (f.receivedRows F.rows F.group) route.val →
          certificate source.1 route.val endRows)
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u))
    (scheduled : F.group=owners q.val.val.1) :
    certificate full.1 q.val.val (visitedOwnedScans (ar:=sa.cube) (visited)) := by
  obtain ⟨H,f,ft,fr,writer,actual,pins,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  have seen := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  let matching : Matching sa.cube owners decl (f.receivedRows F.rows F.group) :=
    ⟨q.val.val,q.val.property,rows.symm⟩
  have result := reached raw H f ft fr writer actual pins rows matching family handoff seen
  have exterior : full.1=z.1 := Subtype.ext rfl
  have history := F.sourceEquiv_owned_history fixed S B agree q reports
  exact (congrArg₂ (fun site runs => certificate site q.val.val runs) exterior history).mpr result

end TeamContraction

end BorderVNP
end Computability
end OAI

end
