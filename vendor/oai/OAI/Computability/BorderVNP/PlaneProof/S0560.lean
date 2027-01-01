module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0550B
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0551B
public import OAI.Computability.BorderVNP.PlaneProof.S0536B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedCompletedPacket

/-! # The lead reader of the actual jointly supported teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)

local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam l.id boot limit burst cap next

/-- Each jointly reached prefix already carries its actual pinned digits on
the lead team. Applying the boot reader and its native protected-memory return
gives the complete pre-finish packet on precisely those digits. -/
noncomputable def ChosenReader.supportedLeadPacket
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) : (row : Fin bits → Bool) × reader.LeadPacketAt l A wire (teams z.1 0) (z.2 0) row col :=
  ⟨(z.2 0).1,source ⟨z.1.val,z.1.property.1⟩ (next z.1 0) (z.2 0) (kept z)⟩

/-- The row supplied by a reached lead packet is the actual raw pin vector
of the positive prefix. -/
theorem ChosenReader.supportedLeadPacket_digits
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (kept : ∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (z : JointBeforeCells teams) :
    List.ofFn (reader.supportedLeadPacket l A wire col boot limit burst cap next source kept z).1 = List.ofFn (z.2 0).1 := rfl

local notation3 (prettyPrint := false) "runTeams" N:arg => BootedPinStart.supportedTeam l.id boot limit burst cap N

/-- The lead packet on each supported continuation and original checked
completion of this fixed boot. -/
def ChosenReader.SupportedColumnPackets : Type 1 :=
  ∀ (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (H : rows.candidate.Completion fields)
    (ib hb sb : Fin (R+1) → ℕ)
    (_protectedWords : ∀ t,H.Protected rows.candidate (PositiveFields.canonicalSubtotals digits H.rows) t l A)
    (_kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (_decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)),
    reader.CompletedPacket wire rows.candidate H i col

/-- The same native return that completes the report core supplies its
post-call Fourier packet. Only the actual pin-digit readback is used to
interpret its original row. -/
noncomputable def ChosenReader.completedPacketAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    : reader.SupportedColumnPackets l A wire col boot limit burst cap := by
  intro nextRun Hist Route Private Report digits reserve groups capacity joined prep banks i hist v rows fields H ib hb sb
    protectedWords kept decoded
  exact reader.completedPacketAtPrepared l A wire (runTeams nextRun) joined prep banks rows fields H col ib hb sb pdim gdim nt protectedWords
    (reader.supportedLeadPacket l A wire col boot limit burst cap nextRun source kept)
    (reader.supportedLeadPacket_digits l A wire col boot limit burst cap nextRun source kept) decoded
/-- The protected completion of a real guarded bank and its exact original
column can be chosen together with the routed packet of that same completion. -/
theorem ChosenReader.guardedPacketsAtSupported
    (source : ∀ x, reader.ProtectedReader l A wire (boot x 0) limit burst cap)
    (pdim : l.p.parameters = pairedTableParameters (k+1) s)
    (gdim : Fintype.card (G.Entry ⊕ ι)=l.p.report.gadgets) (nt : l.cube.teams=R+1)
    (nextRun : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Hist : Type} {Route : Hist → Type} {Private : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    {digits reserve groups capacity : ℕ}
    (joined : ∀ (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) (p : (u : Fin (R+1)) → ((runTeams nextRun) x u).Prefix),
      JoinedCells (fun u => ((runTeams nextRun) x u).pub) (fun u => ((runTeams nextRun) x u).postMemory) (fun u => ((runTeams nextRun) x u).generated) p)
    (prep : JointBeforeCells (runTeams nextRun) ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report,
      (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
    {i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {hist : Hist} {v : Route hist × Private hist}
    (rows : PreparedCellRows (runTeams nextRun) joined prep banks i hist v)
    (fields : PositiveFields reserve l.cube.n groups capacity (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) digits)
    (actualRows : Fin (R+1) → Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (trueColumn : Fin (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) → ℕ)
    (completed : ∃ H : rows.candidate.Completion fields, H.rows=actualRows ∧
      (∀ proposal t,H.Protected rows.candidate proposal t l A) ∧ ∀ c, (∑ t,H.rows t c)=trueColumn c)
    (ib hb sb : Fin (R+1) → ℕ)
    (kept : ∀ z : JointBeforeCells (runTeams nextRun), let b := boot ⟨z.1.val,z.1.property.1⟩ 0
      ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2)
    (decoded : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*digits) → Bool) Route Report, let z : JointBeforeCells (runTeams nextRun) := prep.symm f
      List.ofFn (z.2 0).1=List.ofFn ((wire.jointGuess ib hb sb).symm f.1 0)) :
    ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
      ∀ c,(∑ t,H.rows t c)=trueColumn c := by
  obtain ⟨H,_,safe,ok⟩ := completed
  refine ⟨H,⟨?_⟩,ok⟩
  exact reader.completedPacketAtSupported l A wire col boot limit burst cap source pdim gdim nt nextRun joined prep banks
    rows fields H ib hb sb (safe (PositiveFields.canonicalSubtotals digits H.rows)) kept decoded

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPreparedOperands

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Report operands and raw lookup words on one complete signed preparation -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM FiniteEvaluator RoutingISA.Evaluator DiagonalTallyAllocation DiagonalTallyCellReports
open DiagonalTallyRAM DiagonalTallyMaterialize BorderVNP.Cube BorderVNP.Cube.Tally BorderVNP.Cube.Padding.Banks
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0252 (supplied_unchanged)

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : Layout) (team offsets ctl live ports : ℕ)
    (owner : Fin a.cube.header.d → ℕ) (demand : ℕ)
    (A : Data a.cube.n a.cube.header.d a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s)
set_option quotPrecheck false
local notation "X" => gadgetLookup a pub owner team demand A
local notation "head" => (pub 0).val
local notation "controlRows" => a.controlRows team head offsets ctl live ports

/-- These are exactly the three dynamic inputs of the final operand scan,
on the memory reached by the entire argument writer of the native team. -/
theorem prepared_operands_on_visits {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {description : ℕ} {banks : CellBanks.Layout} (V : SignedPrep.Visits a.id pub mac s m)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q)
    (deck : CubePacket.WordPrepared X a.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (packet : A.packetBase=a.cube.header.packetBase)
    (start : banks.bankStart=a.cube.cellBank) (count : banks.cells=a.cube.cells) (stride : banks.stride=a.cube.cellStride)
    (zero : l.zeroAddr=a.cube.stop) (wpos : 0<w) (dim : l.parameters+l.gadgets≤2^w) (width : l.countWidth≤w)
    (source : ∀ c∈cs, ∀ b∈c.bundles, ∀ p∈b.positions, p.parameter<2^w ∧ p.place<w)
    (sortedLo : head+112≤(controlRows).sorted) (sortedHi : (controlRows).sorted+(controlRows).padded≤a.cube.header.packetBase)
    (ctlLo : head+112≤ctl) (ctlHi : ctl+37≤a.cube.header.packetBase)
    {u v k : ℕ} (place : a.SparsePlacement head ctl)
    (fit : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 (head+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=a.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)).host.count=a.cube.cables)
    (nr : readings V.reports.val.2.2 (head+9)≤a.cube.maxRows) (cc : readings V.reports.val.2.2 (head+11)=a.cube.cells)
    (space : a.endAddress w u v k<2^w)
    {Site : Type} (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster a controlRows (readings parts.1.val.2.2) placed geom extra src) :
    let rows := cellsOfTape cs ((reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    CubePacket.WordPrepared X a.id pub V.arguments.val.2.2 ∧
      supplied V.arguments.val.2.2 (cellEnd rows q) q.descriptors (cellOperands rows q) ∧
      (V.arguments.val.2.2 (head+35)).val=(cellOperands rows q).length := by
  intro rows
  obtain ⟨src,produced⟩ := production
  have keep := ScheduleClock.arguments_saved_word a team offsets ctl live ports V.arguments place fit pointer controls
    nc nr cc space placed geom extra src produced
  have readyDeck := wordPrepared_on_reports a owner team demand A V H deck packet (ctlLo.trans (by omega))
    openPlace openReady seed alloc seed.framePointer.symm start count stride
  have actual : ReportAllocation a.before a.after banks l rows q := alloc.tape _ _
  have lo : a.cube.header.packetBase≤a.cube.cellBank := by
    have base := a.cube.group_order.1
    have sp := a.cube.separated
    have b : a.cube.pairBase ≤ a.cube.cellBank := Nat.le_add_right ..
    have p : a.cube.header.packetBase ≤ a.cube.packetEnd := Nat.le_add_right ..
    have q : a.cube.packetEnd ≤ a.cube.singleBank := by unfold CubeArena.Layout.singleBank; omega
    omega
  have past : a.cube.stop<a.fragments.start := by
    change a.cube.stop < CubeConstants.arenaEnd a.cube.stop a.id
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  have before := a.literal_bounds.2
  have cb := a.literal_bounds.1
  have cd : a.cube.cellBank≤a.cube.stop := cb ▸ Nat.le_add_right ..
  have frame := seed.framePointer
  have hz : a.cube.stop ≠ l.frame+35 := by have h := alloc.frameBefore; omega
  have zd := alloc.read_before_tasks seed mac _ V.reports a.cube.stop hz (.inr (by rw [start,count,stride,cb]; omega))
  have passed : (V.controls.val.2.2 l.zeroAddr).val=0 := by rw [zero,←zd]; exact readyDeck.zero
  obtain ⟨os,num⟩ := receivedOperands alloc seed mac _ V.reports start count stride zero passed wpos dim width source
  constructor
  · apply CubePacket.WordPrepared.transfer X readyDeck
    intro addr read
    rcases gadgetLookup_readAt a pub owner team demand A packet read with ⟨j,hj,rfl⟩ | h | h
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      exact keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega))
    · exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
    · change a.cube.stop ≤ addr ∧ addr<a.fragments.start at h
      exact keep _ (by omega) (by omega) (.inr (by omega)) (.inl (by omega))
  constructor
  · apply supplied_unchanged V.reports.val.2.2 _ _ _ (cellOperands rows q) os
    intro addr read
    obtain ⟨lower,region⟩ := actual.signedOperand_region addr read start count stride zero
    exact keep addr (by omega) (by omega) (.inr (by omega)) region
  · exact (congrArg Fin.val (keep _ (by omega) (by omega) (.inl (by omega)) (.inl (by omega)))).trans num

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReportFrame

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 800000
set_option maxRecDepth 6500


/-- The physical source inverse reconstructs its local preparation by
passing each chosen report to its own physical assignment on the same pinned packet. -/
theorem PreparationFrame.sourceEquiv_return_reports (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let pin : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
    let input := (F.returnEquiv fixed id owners B).symm ⟨pin,fun t =>
      (agree.cells raw checked t).equiv.symm (reports t)⟩
    full=input := by
  intro full raw a checked pin input
  apply congrArg (F.returnEquiv fixed id owners B).symm
  rfl

/-- The remainder of the native computation at the exact state of the
shared router replay. Both cuts use this same dependent family. -/
abbrev PreparationFrame.RoutedInputs (raw : SharedWords ar decl) :=
  let z := F.replay fixed raw
  (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
    (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2

/-- All reports on one physically compatible assignment of the shared words. -/
abbrev PreparationFrame.LocalSelections (raw : SharedWords ar decl) :=
  Σ c : Subtype (B raw).pins, (u : Fin (R+1)) → ReportAssignments ((B raw).localRows c u).cells

/-- The joint equivalence at the routing cut, before the per-team scalar
constants, owned scans, report traversals and typed argument calls. -/
noncomputable def PreparationFrame.preparedRawEquiv :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)))
      (pub x u) (mac x u) (reg x u) (mem x u)) ≃
    Σ raw : SharedWords ar decl, F.RoutedInputs (id:=id) fixed raw :=
  exteriorPreparedEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed header
    F.length id pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame

/-- The remaining joint input returns after the physical router replay. -/
noncomputable def PreparationFrame.reportInputEquiv (raw : SharedWords ar decl) :
    F.RoutedInputs (id:=id) fixed raw ≃ F.LocalSelections fixed B raw :=
  let z := F.replay fixed raw
  nativeOwnedReportEquiv ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1)
    (fun u => (z.2 u).val.2.2) (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt
    (B raw).paths (B raw).localRows

/-- Separate the routing, local report and global indexing equivalences
before using any concrete RAM return as their argument. -/
theorem PreparationFrame.returnEquiv_decomposition :
    let pins := fun raw => (B raw).pins
    let rows := jointRowReportsEquiv ar owners decl pins (fun raw q u => ((B raw).localRows q u).layout)
      (fun raw q u => ((B raw).localRows q u).cells)
    F.returnEquiv fixed id owners B = (F.preparedRawEquiv (id:=id) fixed).trans
      ((Equiv.sigmaCongrRight (fun raw => F.reportInputEquiv fixed B raw)).trans rows) := by
  unfold PreparationFrame.returnEquiv nativePreparedReportEquiv PreparationFrame.preparedRawEquiv
    PreparationFrame.reportInputEquiv
  rfl

/-- The simulator's original schedule and routed return are concatenated
with precisely the selected post-routing continuation on each team. -/
theorem PreparationFrame.preparedRawEquiv_rebuilt (raw : SharedWords ar decl)
    (inputs : let z := F.replay fixed raw
      (u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
        (pub z.1 u) (mac z.1 u) (z.2 u).val.2.1 (z.2 u).val.2.2) :
    let z := F.replay fixed raw
    (F.preparedRawEquiv (id:=id) fixed).symm ⟨raw,inputs⟩ =
      ⟨z.1,fun u => (fixedScheduleEquiv id (F.schedule z.1 u) (F.empty z.1 u)) ⟨z.2 u,inputs u⟩⟩ := by
  unfold PreparationFrame.preparedRawEquiv exteriorPreparedEquiv
  rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledCorePassing

/-! # Passing of the actual received cells on an original guarded source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing CellSparse Packing.BottomReports DiagonalTallyCellReports
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator
open scoped Classical

variable {D n d blocks b h K s R dim width word order batch M E Z high table rows coeff k B j : ℕ}
    {P J : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {N : Network D P bits}
    (dir : CoreDirectory N n d blocks b h K R) (pin : Ports bits) (owner : Fin dir.siteRows → ℕ)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin dir.cells → List J)
    (v : dir.Route s × dir.Bank) {id : TableEntry n b h K s → ℕ} {gen : Fragment IO}
    (X : UncheckedCandidate id gen order word (R+1) dim width) (received : ReceivedRows X.layout dir.cells)
    (assigned : X.assigned=received.assigned N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners
      dir.slot pin owner (fun c => (origins c).map bundle) v.1.val v.2)
    (source : ReceivedBounds received N dir.cell dir.siteID owner dir.programs host bundle origins M E Z high table rows
      (coeff*(TeamScales.logWidth batch order+1)^k))
    (scheduled : Diagonal.PrivateCellBudgetAt 3076 table (B+10) (j+1) rows coeff k order batch)

include assigned source scheduled in
/-- This provides the original-input passing proof required by the native
report completion, on the scheduled processor and its actual compact rows. -/
theorem CoreDirectory.receivedPassing (hn : 1≤order) (hr : 1≤batch) (format : 9≤rows)
    (localCap : M≤TeamScales.width order (1/5)) (privateCap : E≤TeamScales.width order (1/4))
    (positive : 0<word) (small : word≤order) (idBits : high.size+1≤B*(TeamScales.logWidth batch order+1)^j)
    (marked : 3*M+Z≤4*(M+E+1)^3) (guard : dir.Guard pin v) :
    ∀ t c, c ∈ X.assigned t → c.Passing word order := by
  have live := (dir.guard_iff_received pin owner source.ownerID v (received.countReports N dir.cell dir.programs)).mp guard
  have pass := scheduled_guarded_reports scheduled hn hr format localCap privateCap positive small idBits marked received
    N dir.cell dir.siteID dir.edgeID dir.portID dir.programs dir.owners dir.slot pin owner host bundle origins source v.1.val v.2 live
  rw [assigned]
  exact pass

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalSameRows

/-! # Reindexing the canonical reports of the addressed unchecked candidate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator
open DiagonalTallyCellReports

variable {T w n : ℕ} {l l' : Fin T → ReportLayout}
    {xs : ∀ u,List (AssignedCell (l u))} {ys : ∀ u,List (AssignedCell (l' u))}

/-- The actual roster equality identifies the unchecked candidate's finite
report vector with the physical vector of the received directory. -/
def reportsOfSameRows (layout : l=l') (cells : HEq xs ys) : NativeReports xs ≃ NativeReports ys := by
  subst l'
  obtain rfl := eq_of_heq cells
  exact Equiv.refl _

/-- In the original directory the dependent report transport acts as the
identity for any witnesses of its row and chart equalities. -/
theorem reportsOfSameRows_self (layout : l=l) (cells : HEq xs xs) (r : NativeReports xs) :
    reportsOfSameRows layout cells r=r := rfl

/-- Transporting the canonical report on a fixed roster gives the same
canonical report obtained from the corresponding per-cell passing guards. -/
theorem canonicalReports_sameRows (layout : l=l') (cells : HEq xs ys)
    (pass : ∀ u c,c ∈ xs u → c.Passing w n) :
    reportsOfSameRows layout cells (canonicalReports xs pass)=canonicalReports ys
      (passing_of_same_rows layout.symm cells.symm pass) := by
  subst l'
  obtain rfl := eq_of_heq cells
  rfl

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
