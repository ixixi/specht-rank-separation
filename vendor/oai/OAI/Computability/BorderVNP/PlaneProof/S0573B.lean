module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0566B
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0551B
public import OAI.Computability.BorderVNP.PlaneProof.S0377

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedFinishFromReads

/-! # The measured native finish for a complete recovered operand table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open scoped BigOperators Classical

variable {D B w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) (pub : Arg → Word w) (control fieldWidth bodyCap : ℕ)
set_option quotPrecheck false
set_option autoImplicit false
local notation "layout" => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation "gadgets" => sa.p.report.gadgets
local notation "nteams" => sa.cube.teams
variable {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d) (team : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (rc : ReceivedRows (fun _ : Fin sa.cube.teams => reportLayout sa.before sa.after (Fin.val (pub 0)) control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ j : (u : Fin sa.cube.teams) × Fin (rc.cells u).length, pathCellOwner label team a (rc.order j)=j.1)
    (t : Fin sa.cube.teams) (tapes : ∀ u : Fin sa.cube.teams, ReportTape (rc.cells u))
    (packets : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks × Vertex (sa.cube.n+1) → PacketRead)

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

include packets

set_option synthInstance.maxSize 4000
set_option maxRecDepth 14000
set_option maxHeartbeats 1800000

/-- Interpret the selected team's recovered original operand readers in the
actual signed program. The resulting receipt contains the protected memory,
the individual operand lookup events and their true transition bound. -/
theorem receivedFinishFromReads {banks : CellBanks.Layout} (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}
    (V : SignedPrep.Visits sa.id pub mac s m) {description : ℕ}
    (seed : PreparedReportInput pub V.controls.val.2.2 (rc.cells t) cursor description)
    (tape : tapes t=(reportReturnEquiv seed mac V.controls.val.2.1).symm V.reports)
    (alloc : ReportAllocation sa.before sa.after banks layout (rc.cells t) cursor)
    (bankStart : banks.bankStart=sa.cube.cellBank) (bankCount : banks.cells=sa.cube.cells)
    (bankStride : banks.stride=sa.cube.cellStride) (frame : (pub 0).val=A.frame)
    (parsed : HeaderSeed sa p pub raw t.val V.arguments.val.2.2)
    (deck : CubePacket.WordPrepared X sa.id pub V.owned.val.2.2)
    (H : OpenSuffix.Inputs) (openPlace : OpenSuffix.Placement H sa.cube sa.before (pub 0).val (readings V.owned.val.2.2))
    (openReady : OpenSuffix.Ready H (pub 0).val (readings V.owned.val.2.2) w)
    (wpos : 0<w) (reportDim : sa.dim≤2^w) (reportWidth : (layout).countWidth≤w)
    (marks : ∀ c∈rc.cells t, ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (offsets ctl live ports : ℕ)
    (sortedLo : (pub 0).val+112≤ sa.p.sorted) (sortedHi : sa.p.sorted+sa.p.padded≤ sa.cube.header.packetBase)
    (ctlLo : (pub 0).val+112≤ctl) (ctlHi : ctl+37≤ sa.cube.header.packetBase)
    {u v k : ℕ} (place : sa.SparsePlacement (pub 0).val ctl)
    (fit : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).Fits w (readings V.reports.val.2.2))
    (pointer : readings V.reports.val.2.2 ((pub 0).val+92)=ctl)
    (controls : ∀ j : Fin 37, readings V.reports.val.2.2 (ctl+j.val)=sa.controls j.val)
    (nc : (FragmentRows.Layout.fromFrame (pub 0).val (readings V.reports.val.2.2)).host.count=sa.cube.cables)
    (nr : readings V.reports.val.2.2 ((pub 0).val+9)≤ sa.cube.maxRows) (cc : readings V.reports.val.2.2 ((pub 0).val+11)=sa.cube.cells)
    {Orig : Type} (placed : ℕ → CellPacket.Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (production : let parts := (ScheduleClock.argumentVisitsEquiv pub mac V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
      ∃ src : ScheduleClock.SparseCallInput pub parts.2.1.val.2.2, ScheduleClock.ProducedRoster sa
        (sa.controlRows t.val (pub 0).val offsets ctl live ports) (readings parts.1.val.2.2) placed geom extra src)
    (codes : ∀ e,sa.id e=(id e).val)
    (vertexCap : (X).frame.count≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s≤ sa.p.report.cubeWidth)
    (headerSize : A.header=PositiveFields.width reserve axes groups cap nteams sa.dim width)
    (position : A.next≤ sa.cube.header.header) (endFit : sa.endAddress w u v k<2^w)
    (teamsFit : nteams<2^w) (widthFit : width≤w)
    (reads : ReportReaders slot tags x words label team a t ordering reports)
    (bounded : ∀ c,rows t c<2^w) :
    let state := cellBank pub mac V.arguments.val.2.1 V.arguments.val.2.2
    ∃ receipt : FinishInput t rows width pub mac state V.arguments.val.2.2 p.tallyWords,
      receipt.post=sa.after ∧ receipt.raw=raw ∧
      receipt.operands=receiptOperands tags tablePosition words label team a t ordering reports sa.after cursor
        (pub 0).val (sa.cube.stop+1) ∧
      (∀ k < sa.after.start, k ≠ (pub 0).val+35 → receipt.selected k=V.arguments.val.2.2 k) ∧
      traceCost receipt.earlier ≤ selectedOperandsTicks (X).frame.count (X).frame.width :=
  receivedFinish sa pub control fieldWidth bodyCap slot tags x id words label team a rc hosts t tapes reads.use
    reads.cells packets A p mac V seed tape alloc bankStart bankCount bankStride frame parsed deck H openPlace openReady
    wpos reportDim reportWidth marks offsets ctl live ports sortedLo sortedHi ctlLo ctlHi place fit pointer controls
    nc nr cc placed geom extra production codes vertexCap digitsFit headerSize position endFit teamsFit widthFit
    reads.useBit reads.siteID reads.source reads.align reads.fields reads.digits bounded

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedReportBounds

/-! # Local bounds on the selected signed report rows -/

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

/-- Each actually received cell of the selected signed layout satisfies the
compiler resource checks on its genuine ordered seed roster. This applies to
every routed selector and to every owner table agreeing on occupied sites. -/
theorem signedReceivedRows_bounds (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (owner : Fin (B).siteRows → ℕ)
    (owners : ∀ x, owner ((B).siteID x)=((B).cell x).val) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs original core
      (fun c => Packing.BundleDirectory.sourceRows home c.val) level ext Z (parameters.report.gadgets-1)
      (tableLimit e) (16*(e.count+1)) limit := by
  intro size coeff Z scale
  apply signedSewn_receivedBounds W position code sites edges ports table C words good seeds key (num ∘ pos) G₁
    count hp rfl hm desc q number short gpos fits (received v) core
    (fun c => Packing.BundleDirectory.sourceRows home c.val) scale (B).siteID owner original owners
    (fun _ => ⟨rfl,rfl⟩)
  · exact plan.signedReportRetainedBirths p fit W position code sites edges ports table words
      good seeds free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits
  · exact fun _ => (List.nodup_finRange _).filter _
  · exact fun _ _ h => Packing.BundleDirectory.mem_sourceRows.mp h
  · intro c j _
    exact plan.signedReportOrigins_positive p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits hr j
  · exact plan.signedReceivedRows_useCount p fit W position code sites edges ports table words good seeds
      free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v

include frame origin in
/-- On the actual selected history, every physical final cell's complete supplied
and report columns fit in the checked sparse input extent. The layout is fixed
before any report assignments or aggregate-claim bits. -/
theorem signedReceivedRows_supply (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level ext limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level ext parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤ext := by
  intro size coeff Z scale c
  let owner := fun j : Fin (B).siteRows => if h : ∃ v, (B).siteID v=j then ((B).cell h.choose).val else 0
  have fixed x : owner ((B).siteID x)=((B).cell x).val := by
    dsimp only [owner]
    have named : ∃ v,(B).siteID v=(B).siteID x := ⟨x,rfl⟩
    rw [dite_eq_left named]
    exact congrArg (fun v => ((B).cell v).val) ((B).siteID.injective named.choose_spec)
  have bounds := plan.signedReceivedRows_bounds p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits
    v owner fixed scale
  have total := ReceivedBounds.report_supply_room (received v) net (B).cell (B).siteID owner (B).programs original core
    (fun z => Packing.BundleDirectory.sourceRows home z.val) bounds home bundle
    parameters.report.gadgets parameters.report.countWidth (fun _ => ⟨rfl,rfl⟩)
    (plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free count pos num
      hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v) c
  rw [(FinalReports.bank_sizes net (B).cell (fun z => ((B).programs z).program) c).2.2] at total
  exact total

include frame origin in
/-- At the quarter-power exterior extent, the complete supplied and report words of
each real receiver fit the stride in the selected physical task. -/
theorem signedReceivedRows_supply_stride (hm : 0 < m) (hr : 0 < r) (short : seedBlock ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z, num (pos z) ≤ parameters.report.gadgets-1)
    (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) {level limit : ℕ} :
    let size := S.publicProgramFactor^T*mass
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    let Z := signedMarkedLimit copies seedCap coeff size
    SignedReceivedScale level (TeamScales.width (k+1) (1/4)) parameters.report.countWidth parameters.report.gadgets size
      (max (tableLimit e) (max 8 seedCap)) Z limit →
    ∀ c : Fin cells, suppliedSize net (B).cell c+
      (parameters.report.gadgets*parameters.report.countWidth+
       weightedCopies ((Packing.BundleDirectory.sourceRows home c.val).map bundle))≤(arena).cellStride := by
  intro size coeff Z scale c
  have used := plan.signedReceivedRows_supply p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin hm hr short gpos fits v
    scale c
  apply used.trans
  change TeamScales.width (k+1) (1/4) ≤ 3*(r*(k+1))^2+1
  have cap : TeamScales.width (k+1) (1/4) ≤ k+1 := Nat.floor_le_of_le (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le k) : (1:ℝ)≤((k+1:ℕ):ℝ)) (by norm_num : (1/4:ℝ)≤1))
  have product := Nat.le_mul_of_pos_left (k+1) hr
  have square : r*(k+1) ≤ (r*(k+1))^2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hr (Nat.succ_pos _))
  omega

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
