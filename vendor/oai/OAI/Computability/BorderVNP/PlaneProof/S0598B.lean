module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0561
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0589
public import OAI.Computability.BorderVNP.PlaneProof.S0567B
public import OAI.Computability.BorderVNP.PlaneProof.S0553
public import OAI.Computability.BorderVNP.PlaneProof.S0582B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedWriterRetention

/-! # The physical original writer and report frame of one issued prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r sites pins link inner : ℕ} {Edge : Type} {G : Wiring R r sites pins link inner n Edge}
    {livePin : Fin pins → Bool} {wire : WireLayout (R+1) r link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (R+1) → Bank w}
    {memoryAt : HeaderExterior wire common → Fin (R+1) → Memory w}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    (F : PreparationFrame G wire a.cube decl common livePin publicAt macroAt regsAt memoryAt)
    (seen : HeaderExterior wire common) (ext : Exterior R r link → Bool)
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks →
      Selector a.cube.n a.cube.K a.cube.h) → Fin a.cube.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {rows : ℕ} (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (atOwned : F.ReturnedOwnershipAt a seen ext template rows route (ownedVisits (ar:=a.cube) U active))


variable {writerReg writerEnd : Bank w} {entered after : Memory w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (U teamSlot).pub
      (install SparseExterior.driver n (U teamSlot).routines) writerReg entered events writerEnd after)
    (done : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout teamSlot (F.inputBase teamSlot) (F.columnBase teamSlot) (F.referenceBase teamSlot)) W)
    (source : F.source seen teamSlot=readings W.sharedInput)

include atOwned done source in
/-- A reached owned scan retains the physical words of its own published
writer. Both sides name the same returned origin even when the selected
preparation uses a different index for it. -/
theorem issued_writer_host :
    CubeAllocation.HostRetention a.cube (pub 0).val (readings entered) (readings W.dataInput)
      (readings (V).owned.val.2.2) := by
  obtain ⟨H,f,writer,_,handoff,observed⟩ := atOwned
  have pubEq : pub=(H teamSlot).pub := handoff.pub teamSlot
  have primary : (pub 0).val+112 ≤ a.cube.header.header := by
    rw [pubEq]
    exact (handoff.room teamSlot).primary
  have frame : F.rows.frame=(pub 0).val :=
    (handoff.frame teamSlot).trans (congrFun (congrArg readings pubEq) 0).symm
  have retained (j : ℕ) (hj : j<a.cube.records)
      (extent : j<a.cube.header.header+13 ∨ a.cube.publicBase≤j)
      (n13 : j≠(pub 0).val+13) (n46 : j≠(pub 0).val+46) :
      readings (V).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame seen) handoff observed teamSlot j hj extent (frame ▸ n13) n46
    have low : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne n13,
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun source j).trans (congrArg Fin.val low))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := a.cube.writer_order
  refine ⟨primary,fun j hj n13 n46 => (retained j (by omega) (.inl (by omega)) n13 n46).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact retained j hi (.inr lo) (by omega) (by omega)

local notation3 (prettyPrint := false) "rep" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "frag" => FragmentRows.Layout.fromFrame (pub 0).val (readings rep)

include atOwned done source in
/-- The original arbitrary issued prefix recovers its full fragment frame,
including the precise length of its own preparation frame's routed input
directory. The report may contain any submitted bits. -/
theorem issued_writer_report_frame
    {fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).Fits w (readings rep)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame (pub 0).val (readings rep)).cells}
    (e : FragmentRows.SparseEmission a frag rep fit cells)
    (A : StartupArena) {reserve axes groups cap width query guesses gates : ℕ}
    (addresses : a.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : (pub 0).val=A.frame) (geometry : FragmentRows.SparseGeometry a frag offsets ctl)
    (controls : ∀ i : Fin 37, readings rep (ctl+i.val)=a.controls i.val)
    {J b : ℕ} (home : Fin J → Fin a.cube.cells) (headers : Fin J → Packing.BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      (pub 0).val (readings (V).owned.val.2.2) w)
    (placement : OpenSuffix.Placement (a.openInputs teamSlot.val (pub 0).val offsets ctl live ports J b home headers)
      a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    {L : ReportLayout} {cs : List (ReportCell L)} {q : ReportCursor} {desc : ℕ}
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q desc)
    (allocated : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl decl.1) L cs q) :
    IssuedReportFrame a pub rep offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length := by
  have kept := issued_writer_host a U active teamSlot F seen ext route atOwned W done source
  have read := a.signed_report_words home headers (V).controls (V).reports seed kept ready placement allocated rfl
  exact e.issuedWriterFrame A addresses atFrame geometry controls W done read

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalVisitedReportArguments

/-! # The emitted supplemental fields at an actual owned report visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA TypedTaskBuilder CellSparse
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0471 (bundleCursor_tape)

variable {l : ReportLayout} (rows : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (q : ReportCursor)

local notation3 (prettyPrint := false) "cs" => visitedReportRows rows raw atCell

/-- The local supplemental cursor reflects all preceding owned report writes. -/
noncomputable def visitedLocalCursor (c : ℕ) : LocalReportCursor :=
  (atCell c).localStart (previousReportCursor cs q (rows.before raw c))

/-- The actual original-bundle read follows the count writer at this local row. -/
noncomputable def visitedBundleMemory {w : ℕ} (buf : Memory w) (c : ℕ) : ℕ → ℕ :=
  let i := rows.before raw c
  ((atCell c).countFrame (previousReportCursor cs q i)).image .count (previousReportMemory cs q (readings buf) i)

/-- Genuine numbered rows of the owner scan cannot repeat, and the readback
of their global number recovers the exact prefix index. -/
theorem visitedReportRows_rank (numbers : ∀ c, (atCell c).number=c) (j : Fin (cs).length) :
    rows.before raw ((cs).get j).number=j.val := by
  have range : j.val<rows.before raw rows.cells := by
    simpa only [visitedReportRows,List.length_ofFn] using j.isLt
  let i : Fin (rows.before raw rows.cells) := ⟨j.val,range⟩
  have keep : (cs).get j=atCell (globalCell rows.toLayout raw i.val) := by
    change (List.ofFn _).get j=_
    exact List.get_ofFn _ j
  rw [keep,numbers]
  exact (global_spec rows.toLayout raw range).2.2

/-- The canonical supplemental array emitted by the signed task patch contains
the records of this same local selected report and its true preceding cursor. -/
theorem visited_seedExtras (numbers : ∀ c, (atCell c).number=c)
    (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    seedExtras cs q c = bindingRows (atCell c).bundles (visitedLocalCursor rows raw atCell q c) := by
  classical
  obtain ⟨i,rank,selected⟩ := visitedReportRows_owned rows raw atCell c bound owned
  have hit : ∃ j : Fin (cs).length, (cs)[j].number=c :=
    ⟨i, (congrArg ReportCell.number selected).trans (numbers c)⟩
  let j := Classical.choose hit
  have name : ((cs).get j).number=c := Classical.choose_spec hit
  have before := visitedReportRows_rank rows raw atCell numbers j
  rw [name] at before
  have same : j=i := Fin.ext (before.symm.trans rank.symm)
  rw [seedExtras,dite_eq_left hit]
  change bindingRows ((cs).get j).bundles (((cs).get j).localStart (previousReportCursor cs q j.val))=_
  rw [same,selected,rank]
  rfl

/-- Overwriting count and use bits keeps every preceding native cursor. The
offset of each row may be taken from the actual local chronological stream. -/
theorem previousReportCursor_sampled (tape : ℕ → Bool) (position : ℕ → ℕ) (i : ℕ) :
    previousReportCursor (visitedReportRows rows raw (fun c => (atCell c).withTape tape (position c))) q i =
      previousReportCursor cs q i := by
  have fold (ids : List ℕ) (initial : ReportCursor) :
      (ids.map (fun c => (atCell c).withTape tape (position c))).foldl (fun a r => r.after a) initial =
        (ids.map atCell).foldl (fun a r => r.after a) initial := by
    induction ids generalizing initial with
    | nil => rfl
    | cons c ids ih =>
      have after : ((atCell c).withTape tape (position c)).after initial=(atCell c).after initial := bundleCursor_tape ..
      simp only [List.map_cons,List.foldl_cons,after,ih]
  simp only [previousReportCursor,visitedReportRows_scan,←List.map_take]
  exact fold _ _

/-- The selected task patch can use the author's original unfilled report rows.
Each proposed native assignment gives the same exact typed record stream and
local supplemental addresses on its owned cells. -/
theorem visited_seedExtras_sampled (numbers : ∀ c, (atCell c).number=c)
    (tape : ℕ → Bool) (position : ℕ → ℕ) (c : ℕ) (bound : c<rows.cells) (owned : rows.owner raw c=rows.team) :
    let sampled := fun k => (atCell k).withTape tape (position k)
    seedExtras cs q c = bindingRows (sampled c).bundles (visitedLocalCursor rows raw sampled q c) := by
  intro sampled
  rw [visited_seedExtras rows raw atCell q numbers c bound owned]
  unfold visitedLocalCursor
  rw [previousReportCursor_sampled rows raw atCell q tape position]
  exact (bindingRows_tapeBundles ..).symm

/-- Replacing only the report digits transfers the real native scanner input to
the original ownership order of this compact call. -/
theorem PreparedReportInput.visitedSource {w description : ℕ} {pub : Arg → Word w} {buf : Memory w}
    (source : ℕ → ReportCell l)
    (seed : PreparedReportInput pub buf
      (((List.range rows.cells).filter (fun c => decide (rows.owner raw c=rows.team))).map source) q description)
    (tape : ℕ → Bool) (position : ℕ → ℕ) :
    PreparedReportInput pub buf
      (visitedReportRows rows raw (fun c => (source c).withTape tape (position c))) q description := by
  apply seed.of_same
  rw [visitedReportRows_scan]
  exact (eraseReportBits_localTapes _ source (fun _ => tape) position).symm

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedSourcePost

/-! # The joint raw prefix's issued argument, complete post and retained reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP VPVNP.BurstRAM FiniteEvaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Physical
open BorderVNP.Cube.Padding.Banks TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open TeamContraction.JointHeader.PositiveFields ScheduleClock Crossing TeamScales CellPacketGeometry
open RoutingISA.Transmission RoutingISA.CompactMachine CellMacro.Generator Diagonal.Layout
open Diagonal.ExternalSew.Fragments Routing Cube.Scatter Cube.TeamRows Cube.Scatter.Assignment
open DiagonalTallyPacketEmit SignedTaskArena
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 6500

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (teamCount : a.cube.teams=R+1) (teamSlot : Fin (R+1))
    (offsets ctl live ports : ℕ)
local notation3 (prettyPrint := false) "asTeam" => Fin.cast teamCount.symm teamSlot
local notation3 (prettyPrint := false) "pub" => (U teamSlot).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U teamSlot).routines
local notation3 (prettyPrint := false) "V" => visits a.id U (active teamSlot)

variable {r sites pins link inner : ℕ} {Edge : Type} {G : Wiring R r sites pins link inner n Edge}
    {livePin : Fin pins → Bool} {wire : WireLayout (R+1) r link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (R+1) → Bank w}
    {memoryAt : HeaderExterior wire common → Fin (R+1) → Memory w}
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    (F : PreparationFrame G wire a.cube decl common livePin publicAt macroAt regsAt memoryAt)
    (seen : HeaderExterior wire common) (ext : Exterior R r link → Bool)
    {owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks →
      Selector a.cube.n a.cube.K a.cube.h) → Fin a.cube.header.d → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {rows : ℕ} (route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (atOwned : F.ReturnedOwnershipAt a seen ext template rows route (ownedVisits (ar:=a.cube) U active))

local notation3 (prettyPrint := false) "owner" => Fin.valEmbedding ∘ owners route.1
local notation3 (prettyPrint := false) "A" => bankData route.2 a.cube.header.packetBase a.cube.singleBank
local notation3 (prettyPrint := false) "ctrl" => a.controlRows teamSlot.val ((pub 0).val) offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout a.cube (pub 0).val decl.1.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout a.cube R

variable {Site E I Operand P : Type} [Fintype P] [Fintype Operand] {description wp wd bits : ℕ}
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : Operand → Fin a.cube.cells} {incoming : Operand → ℕ} {routed : ℕ → ℕ} {f : FragmentRows.Layout}
    {bundles b : ℕ} (bundleOwner : Fin bundles → Fin a.cube.cells)
    (bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader)
local notation3 (prettyPrint := false) "H" => a.openInputs teamSlot.val (pub 0).val offsets ctl live ports bundles b bundleOwner bundleHeader

include teamCount atOwned in
/-- Eliminate the one physical launch at this joint prefix only once. Its
elected RAM, sparse source, proposed rows and prepared submitted scanner work
remain tied together all the way to the argument and post-call clocks. -/
theorem post_on_issued_sources {q : ReportCursor} (axis : Fin (a.cube.n+1))
    (selected : owners route.1 = greedyOwner (blocks:=a.cube.header.blocks) (K:=a.cube.K) (h:=a.cube.h)
      R a.cube.b a.cube.s label recv incoming route.1)
    (outside : ℕ) (positive : 0<a.cube.h*a.cube.b) (alphabet : 0<a.cube.header.d)
    {physicalLayout : ReportLayout} {atCell : Fin a.cube.cells → ReportCell physicalLayout}
    {original sampled : List (ReportCell physicalLayout)} {emitted : ℕ → CellPacket.Placed Site} {geometry : ℕ → ℕ}
    {extra : ℕ → List CellSparse.Record} {submitted : ℕ → SparseExterior.Owned}
    (argumentBudget : ℕ) {emissionMemory : Memory w} (nativeEmission : emissionMemory=(parts).1.val.2.2)
    (issued : ∃ (profile assigned : ℕ → ℕ) (native : SparseSource a.id U (active teamSlot))
      (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned teamSlot.val description wp wd
        a.cube.teams a.p.parameters bits native.source f routed ctrl (readings emissionMemory)),
      GroupWeights.ScheduleResult weights teams profile assigned ∧
      GroupWeights.PhysicalImage weights profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming ∧
      (TeamBudget.Layout.mk (R+1) outside (teams).totals).Passes assigned ∧
      ProducedRoster a ctrl (readings emissionMemory) S.places S.geometry S.extra native.source ∧
      PreparedReportInput pub (V).controls.val.2.2 (S.reportRows (team:=teamSlot)) q description ∧
      S.LocalReadback (team:=teamSlot) geometry emitted extra submitted atCell original sampled ∧
      traceCost (afterRoute a.id U (active teamSlot)).val.1+
        privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) physicalLayout original q)
    (demand : ℕ)
    (pointers : ∀ i, LookupPointers (a.lookupFrame i) a.after.ids (pub 0).val (F.source seen teamSlot))
    (openPlace : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings (V).owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings (V).owned.val.2.2) w)
    (zero : physicalLayout.zeroAddr=a.cube.stop) (width : physicalLayout.countWidth≤w)
    (marked : ∀ c∈original, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (reported : IssuedReportFrame a pub (V).reports.val.2.2 offsets ctl (F.dataDir.directory F.privatePlacement F.livePlacement).length)
    (directoryRoom : (F.dataDir.directory F.privatePlacement F.livePlacement).length ≤ a.cube.maxRows)
    {reserve axes groups cap subt u v k : ℕ} (startup : StartupArena)
    (addresses : a.FinishAddresses startup ctl reserve axes groups cap subt w u v k)
    (fields : PositiveFields reserve axes groups cap a.cube.teams a.dim subt)
    (headEq : (pub 0).val=startup.frame)
    (layout : physicalLayout.parameters=a.p.parameters ∧ physicalLayout.gadgets=a.p.report.gadgets)
    {boot : Memory w} {entries indices : ℕ}
    (protectedBanks : ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2
      (V).owned.val.2.2 ∧ HeaderSeed a fields pub (rawAddress startup reserve axes groups cap) teamSlot.val (V).owned.val.2.2)
    (readerCopied : entries*w≤ startup.copied) (readerIndices : indices≤ startup.count)
    {batch length logPower readerTicks : ℕ} {α ξ : ℝ}
    (windows : a.FinishWindows batch w wp wd bits outside
      ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
      ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊ readerTicks) :
    let publicCost := ⌈publicWork (a.cube.n+1) α batch length (R+1)⌉₊
    let localCost := ⌈localWork (a.cube.n+1) logPower α ξ batch length (R+1)⌉₊
    let gateCost := cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
      (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s)
    let rowCost := TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
    traceCost (afterRoute a.id U (active teamSlot)).val.1+
      privateDirectoryTicks pub (afterRoute a.id U (active teamSlot)).val.2.2 ≤ argumentBudget ∧
      ReaderKept startup entries indices boot ((U teamSlot).pins (active teamSlot).1).val.2.2 (active teamSlot).2.val.2.2 ∧
        ∀ (call : Returns callOwnedCells pub mac (active teamSlot).2.val.2.1 (active teamSlot).2.val.2.2)
          (z : Returns (finishExpansion signedOccurrences) pub mac call.val.2.1 call.val.2.2),
        Nonempty (PinStart.PhysicalPost (d:=a.dim) (width:=subt) teamSlot a publicCost localCost gateCost rowCost
          pub mac call.val.2.1 call.val.2.2 z) := by
  subst emissionMemory
  intro publicCost localCost gateCost rowCost
  obtain ⟨_,_,writer,_,owned,observed⟩ := atOwned
  obtain ⟨profile,assigned,native,S,schedule,image,pass,production,seed,readback,charge⟩ := issued
  have produced : ProducedRoster a ctrl (readings (parts).1.val.2.2) emitted geometry extra native.source := by
    rw [←readback.placedEq,←readback.geometryEq,←readback.extraEq]
    exact production
  refine ⟨charge,?_⟩
  exact post_on_launched_joint_prefix a U active teamCount teamSlot offsets ctl live ports writer (F.frame seen)
    owned observed demand native.source S bundleOwner bundleHeader axis schedule image selected outside positive
    alphabet pass readback seed alloc (pointers _) openPlace openReady zero width marked reported directoryRoom produced
    startup addresses fields protectedBanks.2 headEq layout protectedBanks.1 readerCopied readerIndices windows

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end
