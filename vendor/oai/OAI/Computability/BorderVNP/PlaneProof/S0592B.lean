module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0581
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0582
public import OAI.Computability.BorderVNP.PlaneProof.S0576B
public import OAI.Computability.BorderVNP.PlaneProof.S0567B
public import OAI.Computability.BorderVNP.PlaneProof.S0573
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0585B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedPrefixAssembly

/-! # Building a positive-prefix finish from its returned source reports -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

open CompactMachine CellMacro.Generator

variable {D w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (t : Fin sa.cube.teams)

local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

open SignedPrep

/-- Assemble the selected-team hardware record from the original returned
report cut, the immutable boot and owned deck, the measured public allocation
and the six scalar observations of the native report frame. -/
noncomputable def PrefixFinishRun.ofReportCut
    (src : ∀ u : Fin nteams, ReportAssignments (rc.cells u)) {description : ℕ}
    (cut : ReportArgumentCut (visited).reports (src t) cursor description)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1))
    (alloc : ReportAllocation sa.before sa.after (sa.cube.cellWriter (pub 0).val bankControl axis)
      reportL (rc.cells t) cursor)
    (sameFrame : (pub 0).val=A.frame)
    (header : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2)
    (inputs : OpenSuffix.Inputs)
    (openFields : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w ∧
      OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2))
    (markBounds : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports query guesses gates : ℕ)
    (addresses : sa.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (report : let bank := readings (visited).reports.val.2.2
      (FragmentRows.Layout.fromFrame (pub 0).val bank).Fits w bank ∧ bank ((pub 0).val+92)=ctl ∧
      (∀ i : Fin 37, bank (ctl+i.val)=sa.controls i.val) ∧
      (FragmentRows.Layout.fromFrame (pub 0).val bank).host.count=sa.cube.cables ∧
      bank ((pub 0).val+9) ≤ sa.cube.maxRows ∧ bank ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1
      (visited).reports.val.2.2).symm (visited).arguments
      ∃ input : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra input)
    (codes : ∀ e,sa.id e=(id e).val) :
    PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t
      (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u)) A p := by
  have placement : sa.SparsePlacement (pub 0).val ctl := sameFrame.symm ▸ addresses.place
  have count : (X).frame.count ≤ sa.p.report.vertices :=
    (CubeAllocation.team_count sa.cube (data).axis (Fin.val ∘ team) t.val).trans_eq addresses.vertices
  exact ⟨sa.cube.cellWriter (pub 0).val bankControl axis,description,cut.seed,cut.chosen,alloc,rfl,rfl,rfl,
    sameFrame,header,deck,
    inputs,openFields.2,openFields.1,addresses.wordPos,addresses.reportDim.le,addresses.reportWidth.le,
    markBounds,offsets,ctl,live,ports,placement.primary,addresses.sortedHi,placement.beforeControl,
    addresses.ctlHi,query,guesses,gates,placement,report.1,report.2.1,report.2.2.1,report.2.2.2.1,
    report.2.2.2.2.1,report.2.2.2.2.2,Orig,placed,geom,extra,production,codes,count,addresses.digitsFit.le,
    addresses.headerSize,addresses.position,addresses.endFit,addresses.teamsFit,addresses.widthFit⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootLookupOwnedHeader

/-! # The real copied subtotal at the recovered table lookup's own source -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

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

open PackedHistoryCircuit SignedTaskArena

/-- The header seed and reader words belong to the same restored native
visit as the gadget deck. Its single lookup witness supplies the original
boot, the public publisher, the source writer and the ownership scanner. -/
theorem PreparationFrame.BootLookupAt.ownedReadback {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w)
    {entries indices : ℕ} (copies : entries*w≤h.arena.copied) (index : indices≤h.arena.count) :
    ReaderKept h.arena entries indices h.boot.memory (h.boot.pins h.sub).val.2.2 (visited u).owned.val.2.2 ∧
      HeaderSeed sa p (pub full.1 u)
        (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
        u.val (visited u).owned.val.2.2 := by
  let P := h.publication
  have seed := h.boot.taskHeader sa h.arena p h.packet h.old P.directory h.dest sa.cube.cables sa.cube.cells
    h.fresh h.reserve h.gates h.outputs h.fieldWidth h.offset h.stride h.literal
    (by simpa only [observedHeader] using h.loaded) broadcast size teams h.secondary endFit teamFit le_rfl hw
  have source := P.projection.sourceBanks G L sa.cube P.directory P.privatePlacement P.livePlacement P.owner decl
    P.group P.frame header pin P.guess P.dst P.ib P.hb P.sb pub mac reg mem P.epoch P.published P.endReg P.out
    P.events P.history F z.1 u h.arena sa rfl p h.hardware h.args h.boot h.sub h.memAt copies index h.row h.col
    h.head size seed h.geometry h.sourceRoom h.outputRoom h.placement h.publishedAt h.emitted h.secondary
  have observed := F.replay_observed_owned sa fixed S B q h.template h.slots h.delivery h.writer h.rows h.handoff h.groupMap
  exact F.sourceEquiv_owned_banks sa fixed S B agree q reports h.template h.slots h.delivery h.writer h.rows
    h.handoff ⟨_,observed⟩ h.arena p u _ _ _ source.1 source.2.1 source.2.2 h.head h.secondary copies index size

/-- The subtotal header for a semantic finish needs no capacity premise on
the independent reader destination. -/
theorem PreparationFrame.BootLookupAt.ownedHeader {u : Fin (R+1)}
    (h : F.BootLookupAt sa fixed S B q u)
    (p : PositiveFields sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap sa.cube.teams sa.dim w)
    (observedHeader : p.bits=observed L z.1.val fixed)
    (broadcast : (h.args u).dst=h.arena.broadcastBase)
    (size : h.arena.header=PositiveFields.width sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap
      sa.cube.teams sa.dim w)
    (teams : sa.cube.teams=R+1) (teamFit : R+1<2^w) (hw : 0<w)
    {queries guesses gates : ℕ} (endFit : sa.endAddress w queries guesses gates<2^w) :
    HeaderSeed sa p (pub full.1 u) (rawAddress h.arena sa.cube.header.profile sa.cube.n sa.cube.header.d sa.cube.header.cap)
      u.val (visited u).owned.val.2.2 :=
  (h.ownedReadback sa fixed S F B agree q reports p observedHeader broadcast size teams teamFit hw endFit
    (entries:=0) (indices:=0) (by simp) (Nat.zero_le _)).2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedSourceRoster

/-! # The real sparse roster from the bare routed tuple on a supported team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellMacro.Generator CompactMachine ScheduleClock BorderVNP.Cube

/-- Public operand words, fragment publication memory, and built argument
memory on exactly the two recorded sparse preparation visits. -/
noncomputable def argumentRosterCut {n w axes b h K letters : ℕ} {gen : Fragment IO}
    {id : TableEntry axes b h K letters → ℕ} (M : PinStart gen n w) (p : M.Prefix id) :
    (Arg → Word w) × Memory w × Memory w :=
  let visit := M.visited p
  let parts := (argumentVisitsEquiv M.pub (install gen n M.routines) visit.reports.val.2.1 visit.reports.val.2.2).symm
    visit.arguments
  (M.pub,parts.1.val.2.2,parts.2.1.val.2.2)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

set_option maxHeartbeats 500000 in
/-- The funded bare input and the supported team have exactly the same
public word bank, fragment rows RAM and sparse-call input RAM. -/
theorem PreparedHistoryDecoder.supported_sparseCut :
    ((T (activePrefix).1 u).start.argumentRosterCut ((activePrefix).2 u)) =
      (B (bare).1 u).start.argumentRosterCut ((bare).2 u) := by
  obtain ⟨i,h,v,c,reports⟩ := f
  let observe (z : Σ M : PinStart gen n w, M.Prefix id) := z.1.argumentRosterCut z.2
  exact congrArg observe (PreparedHistoryDecoder.supported_restored_pair gen id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next Route Report routed i h v c reports u)

set_option maxHeartbeats 500000 in
/-- Transport the funded launcher's actual source on its post-builder RAM
with the same rows, placement, geometry and supplemental records. The
target is precisely the `production` field of the positive finish. -/
theorem PreparedHistoryDecoder.supported_producedRoster (sa : SignedTaskArena.Layout) (rows : CellControlRows.Layout)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) :
    let orig := (B (bare).1 u).start.argumentRosterCut ((bare).2 u)
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let v := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install gen n st.routines) v.reports.val.2.1 v.reports.val.2.2).symm v.arguments
    (∃ src : SparseCallInput orig.1 orig.2.2, ProducedRoster sa rows (readings orig.2.1) placed geom extra src) →
      ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
        ProducedRoster sa rows (readings parts.1.val.2.2) placed geom extra src := by
  let isProduced (s : (Arg → Word w) × Memory w × Memory w) :=
    ∃ src : SparseCallInput s.1 s.2.2, ProducedRoster sa rows (readings s.2.1) placed geom extra src
  exact (congrArg isProduced (PreparedHistoryDecoder.supported_sparseCut gen id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u)).mpr

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedFundedIntervals

/-! # Bounds at the canonical compiler input for every retained original cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local notation3 (prettyPrint := false) "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

open RoutingISA.Evaluator.SignedPrep RoutingISA.SignedTaskArena FiniteEvaluator DiagonalTallyAllocation
attribute [local irreducible] UniversalMachine.programPrefix Nat.clog
local notation3 (prettyPrint := false) "tbl" uu => RoutingOutputs.bases (origin uu) (arena).cables cells (deliveries).entries
local notation3 (prettyPrint := false) "issuedOrigin" =>
  (bundleIdx).trans (Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2)))
local notation3 (prettyPrint := false) "hdr" => fun j : Fin (deliveries).entries =>
  W.seedUseHeader position ((issuedOrigin j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp ((issuedOrigin j).2)
local notation3 (prettyPrint := false) "factors" => fun j : Fin (deliveries).entries =>
  W.nativeFactors position code sites edges ports ((issuedOrigin j).2)
local notation3 (prettyPrint := false) "opening(" vv "," uu "," ww ")" =>
  (let ar := task
   let hosts : Fin (deliveries).entries → Fin ar.cube.cells := home
   SingleOpenedReport (R:=R) (J:=(deliveries).entries) ar uu (frame uu) (origin uu) ((R+1)*tiles) hosts hdr body factors
     (fun c => if h : c<cells then (plan.signedGroupOwner p fit W position code sites edges ports table words
       good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters vv ⟨c,h⟩).val else 0)
     supply wire ww)

open CellSparse Packing.InheritedBank
local notation3 (prettyPrint := false) "coreBundles" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies

/-- Before opening any report directory the selected rows already obey their original site
intervals and aggregate bit-width. The same grid funds every received team. -/
theorem signedReceived_funded_intervals (v : Routed (b:=cube.b) (s:=cube.width) (B).owners)
    (u : Fin (R+1)) {w exponent : ℕ} (positive : 0 < m) (loads : plan.SewnCellLoads count link)
    (privateRoom : FrozenIntervalBudget S (k+1) r d T copies header link w exponent parameters)
    (dictionary : ∀ z, num (pos z) ≤ parameters.report.gadgets-1) :
    SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(received v).cells u, c.privateWires+c.supplied+c.tailWidth < 2^w := by
  let owner := fun i : Fin (B).siteRows => if h : ∃ a, (B).siteID a=i then ((B).cell h.choose).val else 0
  have agrees (a) : owner ((B).siteID a)=((B).cell a).val := by
    have present : ∃ z, (B).siteID z=(B).siteID a := ⟨a,rfl⟩
    rw [show owner ((B).siteID a)=((B).cell present.choose).val by dsimp only [owner]; rw [dite_eq_left present]]
    exact congrArg (fun z => ((B).cell z).val) ((B).siteID.injective present.choose_spec)
  have bound := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words
    good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    positive privateRoom.batch privateRoom.short privateRoom.gadgets dictionary v owner agrees privateRoom.scale
  have supplied := plan.supplied_width_on_source_words p fit W position code sites edges ports table words good
    free count loads q number
  exact plan.signedReportIntervals p fit W position code sites edges ports table words good seeds free count pos num
    hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u original coreBundles
    (fun c => BundleDirectory.sourceRows home c.val) owner bound privateRoom.batch le_rfl le_rfl privateRoom.word privateRoom.gap
    (TeamScales.width (k+1) (1/5)) supplied (fun f c g x hg hx => privateRoom.storage f c g x hg hx)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
