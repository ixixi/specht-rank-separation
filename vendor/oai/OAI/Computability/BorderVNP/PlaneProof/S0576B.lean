module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0569
public import OAI.Computability.BorderVNP.PlaneProof.S0533
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0567B
public import OAI.Computability.BorderVNP.PlaneProof.S0569B
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0518B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReachedOpenFields

/-! # Reading the original writer frame from its own reached opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM BorderVNP.Cube RoutingISA RoutingISA.Evaluator Packing BottomReports
open RoutingISA.Evaluator.SignedPrep FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation

variable {w team base ctl offsets live ports bundles b actual : ℕ} (t : SignedTaskArena.Layout)
    (owner : Fin bundles → Fin t.cube.cells) (headers : Fin bundles → BundleHeader)
    {supply : Fin t.cube.cells → ℕ} {input out : ℕ → ℕ}
local notation3 (prettyPrint := false) "H" => t.openInputs team base offsets ctl live ports bundles b owner headers

/-- The original writer frame has the very fields used by its returning
bundle and cell-control scans. Each such low word is retained through the
host scatter and the bundle table writes. -/
theorem FrozenControlEntry.writerOpenFields
    (stage : FrozenControlEntry t H base actual ctl offsets w supply input out) :
    t.OpenFields team base offsets ctl live ports bundles input := by
  have ready : OpenSuffix.Ready H base out w := stage.frame ▸ stage.ready
  let posted := (H).bundleImage base out
  have frameLow (i : ℕ) (small : i<112) (a13 : i≠13) (a46 : i≠46) :
      input (base+i)=posted (base+i) := by
    have top : base+i<t.cube.header.header := by have := stage.retained.primary; omega
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans
      (t.open_bundle_low owner headers stage.placement _ (top.trans_le t.open_table_order.1)).symm
  have label (i : Fin 100) (n13 : i.val≠13) (n46 : i.val≠46) :
      input (base+i.val)=posted (base+i.val) := frameLow _ (by have := i.isLt; omega) n13 n46
  have atZero : input base=posted base := by simpa only [Nat.add_zero] using frameLow 0 (by decide) (by decide) (by decide)
  obtain ⟨cur,cellCount,banks,ends,cables,liveBase,portsCount,ctrl⟩ := ready.fields.frame
  have count : input (base+66)=bundles := by
    have top : base+66<t.cube.header.header := by have := stage.retained.primary; omega
    have dest := CubeAllocation.host_dest t.cube base out stage.placement.pointer stage.placement.bank stage.placement.ends
    have host : OpenSuffix.hostImage base out (base+66)=out (base+66) :=
      HostScatter.Layout.prefix_outside _ _ _ _ (fun i hi side own =>
        .inl ((top.trans_le t.open_table_order.1).trans_le (dest i hi side own).1))
    exact (stage.retained.lower _ top (by omega) (by omega)).symm.trans (host.symm.trans ready.bundleLoaded.2.2.1)
  refine ⟨atZero.trans cur,(label 15 (by decide) (by decide)).trans cellCount,count,
    (label 72 (by decide) (by decide)).trans banks,(label 87 (by decide) (by decide)).trans ends,
    (label 7 (by decide) (by decide)).trans cables,(label 65 (by decide) (by decide)).trans liveBase,?_,
    (label 92 (by decide) (by decide)).trans ctrl⟩
  exact (congrArg₂ Nat.mul (label 1 (by decide) (by decide)) (label 67 (by decide) (by decide))).trans portsCount

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedEmissionAtFrame

/-! # The fragment emitter on the original joint return's report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM FragmentRows SignedTaskArena ScheduleClock TeamContraction.ProcessorSlots
open CellMacro.Generator CompactMachine TeamContraction.JointHeader

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : JointPrefix a.id U) (u : Fin (R+1)) (offsets ctl rows : ℕ)
local notation3 (prettyPrint := false) "v" => visits a.id U (active u)
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "m" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame (pub 0).val (readings m)
local notation3 (prettyPrint := false) "st" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 m).symm (v).arguments

/-- The reported native directory and selected bounds produce the original
emitter and identify its actual register and memory return. Neither a
previous selection of an emitter nor a later cell return is required. -/
theorem issuedEmissionAtFrame (A : StartupArena) {reserve axes groups cap width inputs guesses gates : ℕ}
    (addr : a.FinishAddresses A ctl reserve axes groups cap width w inputs guesses gates)
    (head : (pub 0).val=A.frame) (report : IssuedReportFrame a pub m offsets ctl rows)
    (count : rows≤a.cube.maxRows) :
    ∃ (fit : (f).Fits w (readings m)) (cells : a.fragments.cells=(f).cells) (e : SparseEmission a f m fit cells),
      e.bank=(st).1.val.2.1 ∧ e.output=(st).1.val.2.2 ∧ SparseGeometry a f offsets ctl ∧
      ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val := by
  obtain ⟨fr,_,compacted,_,cells,cables,_,words,geom⟩ := report
  have seen := fr.postReportWords a compacted cells cables words geom count
  have low : (pub 0).val+112≤ctl := by rw [head]; exact addr.place.beforeControl
  have below : ctl+37≤a.fragments.quads := (geom.controller.trans (arena_order a).1)
  obtain ⟨e,bank,memory⟩ := FragmentRows.emission_of_return pub mac (v).reports.val.2.1 m a seen.1 seen.2.1
    seen.2.2.1 low below seen.2.2.2.1 seen.2.2.2.2.1 seen.2.2.2.2.2 addr.endFit (st).1.property
  exact ⟨_,_,e,bank,memory,fr.loaded ▸ geom,words⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenCutHeader

/-! # The source report and fragment header of an attained frozen opening -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator DiagonalTallyCellReports DiagonalTallyAllocation TeamContraction
open TeamContraction.JointHeader SignedTaskArena ScheduleClock

variable {w team base ctl offsets live ports bundles b raw reserve axes groups cap width : ℕ}
    (sa : SignedTaskArena.Layout) (owner : Fin bundles → Fin sa.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : Bank w} {entry : Memory w}
    {layout : ReportLayout} {cells : List (ReportCell layout)} {cursor : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "H" => sa.openInputs team base offsets ctl live ports bundles b owner header

/-- Read the allocator's report cursor and all six fragment operands directly
on the true control and report memories. Only three original size words come
from outside the attained opening's receipt. -/
theorem ReportArgumentCut.header_on_frozen_control (opened : Returns controls pub mac bank entry)
    (report : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    {source : ReportAssignments cells} (cut : ReportArgumentCut report source cursor description)
    {claimed : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width}
    (copied : HeaderSeed sa claimed pub raw team entry)
    {supplied : Fin sa.cube.cells → ℕ} {initial : ℕ → ℕ}
    (frozen : FrozenControlEntry sa H base (pub 0).val ctl offsets w supplied initial (readings entry))
    (room : ctl+37 ≤ sa.cube.header.header) (control : layout.control=ctl)
    {bl : CellBanks.Layout} (alloc : ReportAllocation sa.before sa.after bl layout cells sa.after.reportCursor)
    (bankAt : bl.bankStart=sa.cube.cellBank)
    (cables : readings entry (base+7)=sa.cube.cables) (rows : readings entry (base+9) ≤ sa.cube.maxRows)
    (cellCount : readings entry (base+11)=sa.cube.cells) :
    ∃ actual : ReportArgumentCut report source sa.after.reportCursor description, actual.argument=cut.argument ∧
      let out := readings report.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val out).Fits w out ∧ out ((pub 0).val+92)=ctl ∧
        (∀ j : Fin 37, out (ctl+j.val)=sa.controls j.val) ∧ (FragmentRows.Layout.fromFrame (pub 0).val out).host.count=sa.cube.cables ∧
        out ((pub 0).val+9) ≤ sa.cube.maxRows ∧ out ((pub 0).val+11)=sa.cube.cells := by
  have baseEq := frozen.frame
  subst base
  obtain rfl := physical_report_cursor sa owner header opened cut.seed copied frozen.ready frozen.placement
    frozen.frameEnd room control frozen.controls
  have limit := sa.open_table_order.1
  have fixedFrame := frozen.frameEnd
  have beforeBank : ctl+37 ≤ sa.cube.cellBank := room.trans limit
  have chartFrame := cut.seed.framePointer
  have image := ((OpenSuffix.run _ frozen.ready).sound opened.property).2
  have keep (j : ℕ) (low : j<sa.cube.cellBank) (n35 : j≠(pub 0).val+35) (n90 : j≠(pub 0).val+90) :
      readings report.val.2.2 j=readings entry j := by
    have kept := report_return_before_cells cut.seed alloc report (x:=j) (bankAt ▸ low) (chartFrame ▸ n35)
    exact (congrArg Fin.val kept).trans ((congrFun image j).trans (sa.open_image_low owner header frozen.placement j low n90))
  refine ⟨cut,rfl,cut.fragment_fit,(keep _ (by omega) (by omega) (by omega)).trans frozen.controlWord,fun i => ?_,
    (keep _ (by omega) (by omega) (by omega)).trans cables,(keep _ (by omega) (by omega) (by omega)).trans_le rows,
    (keep _ (by omega) (by omega) (by omega)).trans cellCount⟩
  have := i.isLt
  exact (keep _ (by omega) (by omega) (by omega)).trans (frozen.controls i)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReferenceOwnedSources

/-! # The reference writer's reader and header on the reconstructed physical source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena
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

/-- On the canonical inverse of a declared route and its original report
tapes, read both protected snapshots on the very owned state that the
visits of the actual positive team return. The proof uses the recovered
selector of the concrete delivery, including when the following field
computation is zero. -/
theorem PreparationFrame.sourceEquiv_owned_banks
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path)
    (A : StartupArena) {entries indices reserve axes groups cap digits : ℕ}
    (fields : PositiveFields reserve axes groups cap sa.cube.teams sa.dim digits)
    (u : Fin (R+1)) (prior boot pinMem : Memory w)
    (source : F.source z.1 u=readings prior)
    (keep : ReaderKept A entries indices boot pinMem prior)
    (seed : HeaderSeed sa fields (pub z.1 u) (rawAddress A reserve axes groups cap) u.val prior)
    (head : (pub z.1 u 0).val=A.frame) (placement : A.next ≤ sa.cube.header.header)
    (packet : entries*w ≤ A.copied) (index : indices ≤ A.count)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim digits) :
    ReaderKept A entries indices boot pinMem (visited u).owned.val.2.2 ∧
      HeaderSeed sa fields (pub full.1 u) (rawAddress A reserve axes groups cap) u.val (visited u).owned.val.2.2 := by
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  have first := writer.returned_reader sa (F.frame z.1) handoff actual u prior source keep head placement packet index
  have second := writer.returned_header_seed sa A fields (F.frame z.1) handoff actual u prior head size placement seed
    (fun j _ => congrFun source j)
  have matchHistory := F.sourceEquiv_owned_history fixed S B agree q reports
  let banks (a : TeamRows.Returns (Fin (R+1)) sa.cube w) := ReaderKept A entries indices boot pinMem (a.output u) ∧
    HeaderSeed sa fields (a.pub u) (rawAddress A reserve axes groups cap) u.val (a.output u)
  exact Eq.mpr (congrArg banks matchHistory) ⟨first,second⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportPreparation

/-! # The submitted report and original allocation on a frozen control return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local notation3 (prettyPrint := false) "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local notation3 (prettyPrint := false) "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

/-- The physical grouped directory has its own prepared scanner and allocation on
the controls return, before the later sparse emitter assigns global row numbers. -/
theorem JointSchedule.frozenOriginalReportBeforeDispatch
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (written : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      PreparedReportInput pub ret.val.2.2 orig ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep orig ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret written supplied frames room sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit
  have bankRoom (c : Fin ar.cube.cells) : readings owned (tables.ends+2*ar.cube.cables+c.val) ≤ TeamScales.width (k+1) (1/5) :=
    (frames.receive c).le.trans (sewn c)
  have allocated := b.frozenReportDirectory_allocation cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt cell coord
    (readings owned) counts room frames.placement windows bankRoom
  have prepared := ar.preparedOriginalReportOnReturn cell saved counts coord description ret frames room seed owner demand
    data deck allocated literals intervals privateFit scanner.1 scanner.2 endFit
  exact ⟨prepared,allocated⟩

/-- Construct the two actual input facts for the sparse report clock on the
selected wired seed. The publication supplies the three original size columns,
and the returned team alone selects the owner order and the report bits. -/
theorem JointSchedule.frozenPreparedSourceCells
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
  obtain ⟨prepared,allocated⟩ := b.frozenOriginalReportBeforeDispatch cube W position origin code sites edges ports
    channels groups slot base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt
    u address frame nports bitWidth cell counts coord description ret written supplied frames room sewn windows seed owner
    demand data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelled : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  exact spelled ▸ And.intro prepared allocated

end Diagonal

end BorderVNP
end Computability
end OAI

end
