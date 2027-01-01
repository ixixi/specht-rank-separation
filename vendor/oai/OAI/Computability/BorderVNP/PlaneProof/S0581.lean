module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0573B
public import OAI.Computability.BorderVNP.PlaneProof.S0457
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0539B
public import OAI.Computability.BorderVNP.PlaneProof.S0560

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrefixFinishRun

/-! # The checked finish of an actual returning positive prefix -/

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

section Prefix
variable {n d b h K s w : ℕ} {id : TableEntry d b h K s → ℕ} {gen : Fragment IO}
  (S : PositiveTeam id gen n w) (pr : S.Prefix)

/-- Split the real preparation return of this prefix into its seven native visits. -/
noncomputable abbrev prefixVisits :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2).symm
    pr.2

/-- The argument materialization returns on precisely the register bank and RAM
recorded by the original positive preparation. -/
theorem prefixVisits_state : (prefixVisits S pr).arguments.val.2 = pr.2.val.2 := by
  let split := SignedPrep.visitsEquiv id S.pub (install gen n S.routines) (S.pins pr.1).val.2.1 (S.pins pr.1).val.2.2
  exact (SignedPrep.visitsEquiv_outState id S.pub _ (prefixVisits S pr)).symm.trans
    (congrArg (fun p => p.val.2) (split.apply_symm_apply pr.2))

end Prefix

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {n : ℕ} (S : PositiveTeam sa.id gen n w) (pr : S.Prefix) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "pub" => S.pub
local notation "mac" => install gen n S.routines
local notation "visited" => prefixVisits S pr
local notation "reportL" => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (S.pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))

local notation "stream" => fun (u : Fin nteams) (j : ℕ) => if h : j<(reportBits (rc.cells u)).length then tapes u ⟨j,h⟩ else false
local notation "reports" => rc.reportedWithTape stream (fun _ => 0)
local notation "order" => rc.ledgerOrder tags words label team a hosts t
local notation "ordering" => Orders.withNativeVertices tags words label team a t order
local notation "tablePosition" => fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id
local notation "rows" => physicalRow slot tags x tablePosition words label team a
local notation "cs" => teamReports tags words label team a t ordering reports
local notation "cursor" => sa.after.reportCursor
local notation "data" => pathBanks a sa.cube.header.packetBase sa.cube.singleBank
local notation "X" => gadgetLookup sa pub (Fin.val ∘ team) t.val D data

variable {reserve axes groups cap width : ℕ} (A : StartupArena)
    (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
local notation "raw" => rawAddress A reserve axes groups cap


set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 2200000

/-- The observed report, sparse argument and allocation facts at one *existing*
positive prefix. The visit is reconstructed from that prefix, so its final
memory cannot be chosen independently of the later receipt. -/
structure PrefixFinishRun where
  /-- The installed layout of the receiving cell banks. -/
  banks : CellBanks.Layout
  /-- Length of the source description in the report scanner. -/
  description : ℕ
  seed : PreparedReportInput pub (visited).controls.val.2.2 (rc.cells t) cursor description
  chosenTape : tapes t=(reportReturnEquiv seed mac (visited).controls.val.2.1).symm (visited).reports
  alloc : ReportAllocation sa.before sa.after banks reportL (rc.cells t) cursor
  bankStart : banks.bankStart=sa.cube.cellBank
  bankCount : banks.cells=sa.cube.cells
  bankStride : banks.stride=sa.cube.cellStride
  frame : (pub 0).val=A.frame
  parsed : HeaderSeed sa p pub raw t.val (visited).arguments.val.2.2
  deck : CubePacket.WordPrepared X sa.id pub (visited).owned.val.2.2
  /-- The directed row assignments and field pointers passed to the open suffix. -/
  inputs : OpenSuffix.Inputs
  openPlace : OpenSuffix.Placement inputs sa.cube sa.before (pub 0).val (readings (visited).owned.val.2.2)
  openReady : OpenSuffix.Ready inputs (pub 0).val (readings (visited).owned.val.2.2) w
  wordPos : 0<w
  reportDim : sa.dim≤2^w
  reportWidth : (reportL).countWidth≤w
  marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w
  /-- Base of the source endpoint-offset table. -/
  offsets : ℕ
  /-- First address of the array of 37 signed controls. -/
  ctl : ℕ
  /-- Address of the first live-pair entry. -/
  live : ℕ
  /-- Number of public port entries. -/
  ports : ℕ
  sortedLo : (pub 0).val+112≤ sa.p.sorted
  sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase
  ctlLo : (pub 0).val+112≤ ctl
  ctlHi : ctl+37≤ sa.cube.header.packetBase
  /-- Number of private geometry sorting inputs reserved by the arena. -/
  sortInputs : ℕ
  /-- Gate budget used by the geometry sorter in the arena extent. -/
  sortGates : ℕ
  /-- Gate budget of the selected finite-field reader. -/
  readerGates : ℕ
  place : sa.SparsePlacement (pub 0).val ctl
  fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).Fits w (readings (visited).reports.val.2.2)
  pointer : readings (visited).reports.val.2.2 ((pub 0).val+92)=ctl
  controls : ∀ j : Fin 37, readings (visited).reports.val.2.2 (ctl+j.val)=sa.controls j.val
  cables : (FragmentRows.Layout.fromFrame (pub 0).val (readings (visited).reports.val.2.2)).host.count=sa.cube.cables
  rowsFit : readings (visited).reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows
  cells : readings (visited).reports.val.2.2 ((pub 0).val+11)=sa.cube.cells
  /-- The physical type of original sites referenced by sparse cells. -/
  Orig : Type
  /-- The placed original-site lists indexed by their physical cells. -/
  placed : ℕ → CellPacket.Placed Orig
  /-- The geometry words seen by the sparse launcher. -/
  geom : ℕ → ℕ
  /-- Supplemental records issued for each physical cell. -/
  extra : ℕ → List CellSparse.Record
  production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac (visited).reports.val.2.1 (visited).reports.val.2.2).symm (visited).arguments
    ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
      (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src
  codes : ∀ e,sa.id e=(id e).val
  vertexCap : (X).frame.count≤ sa.p.report.vertices
  digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth
  headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width
  position : A.next≤ sa.cube.header.header
  endFit : sa.endAddress w sortInputs sortGates readerGates<2^w
  teamsFit : nteams<2^w
  widthFit : width≤w

set_option maxHeartbeats 185000 in
/-- The private calls, selected packet-ID scan, and unary tally reads finish
on the *same* raw path returned by this positive preparation. Low reader
addresses are preserved except for the actual selected-operand count. The cost
is that of the selected-ID scan on this path's true directory. -/
theorem PrefixFinishRun.targetReceipt
    (run : PrefixFinishRun sa S pr control fieldWidth bodyCap id team a rc t tapes A p)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (sourceRows : Fin sa.cube.teams → Fin sa.dim → ℕ) (numbered : rows = sourceRows)
    (bounded : ∀ c,sourceRows t c < 2^w) :
    ∃ receipt : FinishInput t sourceRows width pub mac
        (cellBank pub mac pr.2.val.2.1 pr.2.val.2.2) pr.2.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=pr.2.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
      (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header := by
  subst sourceRows
  let packets (v : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1)) :
      PacketRead :=
    let u := pathOwner label team a (.inr v)
    let i := (nativeVertexOrder label team a u).symm ⟨v,rfl⟩
    ⟨sa.after.ids+i.val,sa.cube.stop,(pub 0).val+82,sa.cube.stop+1⟩
  let result (st : Bank w × Memory w) := ∃ receipt : FinishInput t rows width pub mac
      (cellBank pub mac st.1 st.2) st.2 p.tallyWords,
    receipt.post=sa.after ∧ receipt.raw=raw ∧
    receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
      (pub 0).val (sa.cube.stop+1) ∧
    (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=st.2 k) ∧
    traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width ∧
    (pub 0).val=A.frame ∧ A.next ≤ sa.cube.header.header
  apply (congrArg result (prefixVisits_state S pr)).mp
  obtain ⟨receipt,post,rawEq,operands,kept,clock⟩ :=
    receivedFinishFromReads sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts
      t tapes packets A p mac visited run.seed run.chosenTape run.alloc run.bankStart run.bankCount
      run.bankStride run.frame run.parsed run.deck run.inputs run.openPlace run.openReady run.wordPos
      run.reportDim run.reportWidth run.marks run.offsets run.ctl run.live run.ports run.sortedLo
      run.sortedHi run.ctlLo run.ctlHi run.place run.fit run.pointer run.controls run.cables run.rowsFit
      run.cells run.placed run.geom run.extra run.production run.codes run.vertexCap run.digitsFit
      run.headerSize run.position run.endFit run.teamsFit run.widthFit reads bounded
  exact ⟨receipt,post,rawEq,operands,kept,clock,run.frame,run.position⟩

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedReportLayoutCast

/-! # Rewriting the installed processor frame in a physical report ledger -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open Crossing Diagonal.CellEntries DiagonalTallyCellReports DiagonalTallyMaterialize DiagonalTallyAllocation
open RoutingISA RoutingISA.SignedTaskArena

variable {T C : ℕ} {l l' : ReportLayout} (R : ReceivedRows (fun _ : Fin T => l) C)

/-- Use the same physical roster after identifying its common report layout. -/
def atLayout (h : l=l') : ReceivedRows (fun _ : Fin T => l') C := h ▸ R

/-- Reindex the genuine finite report tapes together with their roster. -/
def tapesAtLayout (h : l=l') (tapes : ∀ t,ReportTape (R.cells t)) :
    ∀ t,ReportTape ((R.atLayout h).cells t) := by
  cases h
  exact tapes

/-- Transport the processor ownership of every physical roster ordinal. -/
theorem ownersAtLayout (h : l=l') (owner : Fin C → Fin T)
    (own : ∀ j : (t : Fin T) × Fin (R.cells t).length,owner (R.order j)=j.1)
    (j : (t : Fin T) × Fin ((R.atLayout h).cells t).length) : owner ((R.atLayout h).order j)=j.1 := by
  cases h
  exact own j

section Frame
open NativeLedger
variable {D B : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {cell : N.Site → Fin sa.cube.cells} (control fieldWidth bodyCap : ℕ)
    {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after before control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells) (frame : before=after)
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label owner a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (src : ∀ u,ReportAssignments (rc.cells u))
local notation3 (prettyPrint := false) "eqL" => congrArg (fun j => chart j) frame
local notation3 (prettyPrint := false) "inputs" =>
  rc.tapesAtLayout (l' := chart after) eqL (fun u => (reportAssignmentEquiv (rc.cells u)).symm (src u))
local notation3 (prettyPrint := false) "roster" => rc.atLayout (l' := chart after) eqL
local notation3 (prettyPrint := false) "stream" => fun u j =>
  if h : j<(reportBits ((roster).cells u)).length then inputs u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "ord(" rr "," own ")" =>
  Orders.withNativeVertices tags words label owner a t ((rr).ledgerOrder tags words label owner a own t)

/-- The finite digits and both sets of counting identities persist when the
installed frame is rewritten to the public operand of a given prefix. -/
def readersAtFrame (reads : ReportReaders (l := chart before) slot tags x words label owner a t (ord(rc,hosts))
    (rc.reportedWithTape (rc.sourceReportStream src) (fun _ => 0))) :
    ReportReaders (l := chart after) slot tags x words label owner a t (ord(roster,rc.ownersAtLayout eqL _ hosts))
      ((roster).reportedWithTape stream (fun _ => 0)) :=
  match frame with
  | rfl => reads

end Frame
end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedReportPass

/-! # Checked private rows of a surviving selected signed path -/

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

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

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
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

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

local notation3 (prettyPrint := false) "core" => fun j : Fin (deliveries).entries =>
  W.seedCoreBundle position code sites edges ports ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies
local notation3 (prettyPrint := false) "received" => plan.signedReceivedRows p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

open CellSparse
open Packing.InheritedBank Packing.BottomReports

local notation3 (prettyPrint := false) "programMass" => S.publicProgramFactor^T*mass
local notation3 (prettyPrint := false) "wordCoeff" => (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
local notation3 (prettyPrint := false) "marked" => signedMarkedLimit copies seedCap wordCoeff programMass
local notation3 (prettyPrint := false) "scheduleRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "lowScale" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "highScale" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "origins" => fun c : Fin (B).cells => Packing.BundleDirectory.sourceRows home c.val
local notation3 (prettyPrint := false) "bottom" => fun c => ((origins) c).map core

/-- The ordered assigned cells on a jointly decoded routed core, including
the original seed reports at the width and owner of each surviving cell. -/
noncomputable def signedAssignedCells
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (v : (B).Route cube.width × (B).Bank)
    (owner : Fin (B).siteRows → ℕ) : ∀ u, List (AssignedCell (charts u)) :=
  (received v.1.val).assigned net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
    (B).owners (B).slot pin owner bottom v.1.val v.2

local notation3 (prettyPrint := false) "proposed" =>
  plan.signedAssignedCells p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

/-- On the selected route, all original assigned rows pass the actual native cell
clock. The reduced owner and original bundle order here are the ones installed
before guessing the private bits. -/
theorem signedReceivedRows_guarded (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock))
    (v : (B).Route cube.width × (B).Bank) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale lowScale highScale parameters.report.countWidth parameters.report.gadgets programMass
      (max (tableLimit e) (max 8 seedCap)) marked (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) scheduleRows cost exponent (k+1) r)
    (wbound : parameters.report.countWidth ≤ k+1)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (guard : (B).Guard pin v) :
    ∀ u c, c ∈ proposed pin v owner u → c.Passing parameters.report.countWidth (k+1) := by
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds
    free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits v.1.val owner owners scale
  have guard' := ((B).guard_iff_received pin owner owners v ((received v.1.val).countReports net (B).cell (B).programs)).mp guard
  exact scheduled_guarded_reports scheduled (Nat.succ_pos k) hr (by omega) (le_refl _) (le_refl _)
    scale.publicWord wbound idBound scale.marked (received v.1.val) net (B).cell (B).siteID (B).edgeID
    (B).portID (B).programs (B).owners (B).slot pin owner original core origins bounds v.1.val v.2 guard'

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
