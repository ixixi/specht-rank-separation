module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0618B
public import OAI.Computability.BorderVNP.PlaneProof.S0619
public import OAI.Computability.BorderVNP.PlaneProof.S0526B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedSubstantiatedRequest

/-! # The completion statement at a fixed original source and layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
-- These local notations are also used in later section-variable types.
set_option hygiene false
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp


open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    {digits : ℕ}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      digits)
    (startup : Fin (R+1) → StartupArena)

variable (arenaBase profileBits : ℕ) (frame origin : ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number params arenaBase profileBits (fun _ => frame) (fun _ => origin)

open Packing.DeckGrid Packing.RoutingOutputs.NativeDemands
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "theTask" => SignedTaskArena.Layout.mk arena (cube.cubeID e) params

variable (digitsEq : digits=b.physical.tally (k+1))
    (hm : 0 < m) (hr : 0 < r) (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0<(params).report.gadgets) (fits : ∀ z : e.Entry,(num (Sum.inl z))≤(params).report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth (params).report.countWidth (params).report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : ((params).report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : (params).report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val (Bq q).owner))
    (pubFrame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing (b.physical.word (k+1)) (k+1)) cc t,
      frame=((X.team (DiagonalTallyCellReports.canonicalReports X.assigned ok) cc t).pub 0).val)
    (installed : SignedTaskArena.Layout) (layoutEq : installed=theTask)

set_option hygiene true

local notation3 (prettyPrint := false) "completionAt" =>
  @signedSubstantiatedAtWidth D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound
  time reserve groups capacity gen digits X hdr startup arenaBase profileBits frame origin digitsEq hm hr short
  gpos fits cost breadth exponent steps scale scheduled idBound wordEq raw q v same pubFrame installed layoutEq

/-- The genuine subtotal run at these reports produces an original protected
completion with the recovered per-team rows and all monomial column sums. -/
def SubstantiatedRequest : Prop := type_of% (completionAt)

include room batchEq stateEq teamsEq alpha fraction fields startCap cover small bound time digitsEq hm hr short gpos
  fits cost breadth exponent steps scale scheduled idBound wordEq layoutEq in
/-- Apply the calibrated completion theorem after choosing its candidate,
native header, report assignment, and installed reader layout. -/
theorem substantiatedRequest :
    @SubstantiatedRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work plan cube φ ord qchar common
  chart p fit order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body extra phase deg Q
  scaleA scaleB scaleJ scales b reserve groups capacity gen digits X hdr startup arenaBase profileBits frame
  origin raw q v same pubFrame installed :=
  completionAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReadbackAt

/-! # Apply a retained publication at one native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.SignedTaskArena Routing JointHeader

/-- Read the protected source banks on the actual prefix with the observed header. -/
theorem PublishedReadbackFamily.readAt {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} (task : SignedTaskArena.Layout)
    (boot : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {A : StartupArena} {L : WireLayout (R+1) r link} {fixed : Block (R+1)} {dest entries indices : ℕ}
    (read : PublishedReadbackFamily task boot A L fixed dest entries indices)
    (x : {ext // PositiveExterior G args pin w ext})
    (active : PinStart.JointPrefix task.id (fun u => (boot x u).start)) (u : Fin (R+1))
    (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
      task.cube.teams task.dim w) (same : p.bits=observed L x.val fixed) :
    BootedPinStart.PublishedSourceReadback task (boot x) active u A p dest entries indices := by
  intro wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who sourceFrame site proto amount route owned
  exact read x active u p same sourceFrame site owned

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedArgumentWindow

/-! # The clock and the private report roster on the same attained schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 5500 in
/-- Physical data saved when the signed arguments were produced on this very
prefix. Its packet, source rows and original marks are independent of the RAM
word array subsequently used to charge their public ownership schedule. -/
structure SparseEmission.IssuedReportData where
  /-- The sparse input retained from this actual argument prefix. -/
  native : PinStart.SparseSource id U p
  /-- The source compiler's original placed cells on this very input. -/
  roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source
  /-- Exact compressed inputs of the compact producer. -/
  owned : native.source.owned=os
  /-- Exact tasks submitted to the native dispatcher. -/
  tasks : native.source.tasks=task
  /-- Order, range, layout and private bounds of the emitted cell packets. -/
  facts : ReachedReportCells (n:=n) e patch row dir.description
  /-- The patched word image at the true typed-arguments cut. -/
  address : patch.built=(stages).2.1.val.2.2
  /-- Original observed processor of each frozen group. -/
  group : Fin a.cube.header.d → Fin (teams+1)
  /-- Native family of all owned-group program returns. -/
  family : TeamRows.Returns (Fin (teams+1)) a.cube w
  /-- The symbols shared by the physical processor histories. -/
  rowBits : Symbols a.cube.header.d → List Bool
  /-- The actual selected route and its source-side observations. -/
  assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner
  /-- That route has the observed declaration, group owners and tape lengths. -/
  observed : ObservedOwned a.cube D group family physOwner rowBits assignment
  /-- Bit width of the report's physically opened source header. -/
  headerBits : ℕ
  /-- The header of each original bundled source. -/
  header : Fin J → Packing.BottomReports.BundleHeader
  /-- The opened controls and report array fit the selected native arena. -/
  room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w
  /-- Authentic control placement before the returned reports. -/
  place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    a.cube a.before frame (readings (v).owned.val.2.2)
  /-- Physical opened input at the owned program return. -/
  ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
    frame (readings (v).owned.val.2.2) w
  /-- Published control pointer read by the sparse emitter. -/
  pointer : readings orig (frame+92)=ctl
  /-- Owner numbers read from the pinned host, before the sparse compiler runs. -/
  ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
    ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val
  /-- Dimension of the actual sewn network. -/
  dim : ℕ
  /-- Number of static public geometry slots. -/
  sites : ℕ
  /-- Range of the supplied edge numbering. -/
  edges : ℕ
  /-- Range of the supplied port numbering. -/
  portCount : ℕ
  /-- Number of crossing cables in the allocated order. -/
  crossings : ℕ
  /-- Native bit width at each port. -/
  bits : P → ℕ
  /-- The network underlying the transmitted rows. -/
  network : Network dim P bits
  /-- Cell containing each site. -/
  host : network.Site → Fin a.cube.cells
  /-- The physical index of each edge. -/
  edge : network.Edge ↪ Fin edges
  /-- The physical index of each port. -/
  port : P ↪ Fin portCount
  /-- Stable enumeration of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin crossings
  /-- The native cable rows represent the same numbered network. -/
  cables : CableRows network host edge port (f).host (readings orig)
  /-- Original private-entry placement read by the native directory. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Live-entry placement read by the same directory. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- The serialized physical raw rows of the fragment emitter. -/
  physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory privatePlacement livePlacement
  /-- Every transmitted bit has its real target and width in the directory. -/
  locations : RowLocations (dir.directory privatePlacement livePlacement) (Fin.val : Fin a.cube.cells → ℕ) recv incoming
  /-- Distinct hidden boxes occupy distinct original input entries. -/
  boxRows : dir.OriginalBoxRows privatePlacement (fun c : Fin a.cube.cells => patch.placed c.val)
  /-- The original source ordinal of each reported bundle. -/
  bundleEntry : Fin J ↪ Fin dir.entries
  /-- A source bundle is delivered to the cell housing its actual site. -/
  sentTo : ∀ j, (privatePlacement (bundleEntry j).val).1=(home j).val
  /-- Positive literal capacity in the transmitted private input. -/
  literal : 0<dir.literal/2
  /-- Original descriptions fit their literal slot. -/
  descriptionFits : dir.description≤dir.literal/2
  /-- Crossing bits fit each selected block of the true host group pair. -/
  pairBound : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b)
  /-- The real public template, including its physically allocated spare row. -/
  template : LiveWords.Template E I (Fin dir.entries) sites (a.cube.cells+1)
  /-- Cell location of each native public template slot. -/
  site : Fin sites → Fin (a.cube.cells+1)
  /-- Actual values of ordinary geometry parameters. -/
  arg : E → ℕ
  /-- Values of the emitted static operands. -/
  emit : Fin sites → I → ℕ
  /-- Source packets agree with the complete published template. -/
  shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit)
  /-- Both sentinels and the full public word sort fit this depth. -/
  publicRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1)≤2^wp
  /-- Both sentinels and all geometry descriptors fit their sort depth. -/
  descriptorRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1)≤2^wd
  /-- Every cell has the declared gadget count vector. -/
  counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets
  /-- Its published count fields have the native width. -/
  digitsFit : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth
  /-- Original box descriptions fit the submitted source rows. -/
  body : ∀ c < (R).cells, (R).owner raw c=(R).team → ∀ j,
    (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description
  /-- Sparse and report programs address the same tail-width table. -/
  tailTable : a.before.tailWidths=L.tailWidths
  /-- Native pre-scan allocation on the physical original rows. -/
  allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q
  /-- Exact supplemental records emitted from these original report sources. -/
  extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q
  /-- Each use on an original selected cell belongs to its unique marked power slot. -/
  marks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions
    (((baseRow c.val.val).withTape (seed.returnedTape (PinStart.visits id U p).reports) (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B

variable {X budget : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed)
    (published : PinStart.PublishedArgumentWindow a id U p D label recv incoming X dir.description wp wd copies H B
      (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output) budget)

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The funded receipt on the fixed published grouping, fixed public owner RAM,
and fixed saved sparse source. Their other readbacks remain available directly. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_at_publication :
    ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming published.assigned agent.val dir.description
        wp wd copies H B issued.native.source f (readings orig) R raw,
      ProducedRoster a R raw S.places S.geometry S.extra issued.native.source ∧
      PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
      S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
      traceCost (PinStart.afterRoute id U p).val.1+
        privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source⟩ := SparseEmission.sourcesOnScheduledPrefix a id U p e dir patch row D label recv incoming
    published.assigned L home payload eb supply privateWidth digits seed issued.native issued.roster issued.owned issued.tasks
    issued.facts issued.address issued.observed published.scheduled published.image issued.header issued.room issued.place
    issued.ready issued.pointer issued.ownerWord issued.network issued.host issued.edge issued.port issued.order issued.cables
    issued.privatePlacement issued.livePlacement issued.physicalRows issued.locations issued.boxRows issued.bundleEntry
    issued.sentTo issued.literal issued.descriptionFits issued.pairBound issued.template issued.site issued.arg issued.emit
    issued.shape issued.publicRoom issued.descriptorRoom issued.counts issued.digitsFit issued.body issued.tailTable
    issued.allocation issued.extras issued.marks
  exact ⟨S,roster,prepared,source,published.charge (Fin dir.entries) E I P issued.native S roster q prepared⟩

include issued published in
set_option maxHeartbeats 1200000 in
set_option maxRecDepth 5200 in
/-- The schedule, sparse packet, report assignment and argument cost belong to
one reached branch of the pinned native computation. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.PinStart.issued_argument_on_pinned_prefix :
    ∃ prof assigned : ℕ → ℕ, ∃ native : PinStart.SparseSource id U p,
      ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
        wp wd copies H B native.source f (readings orig) R raw,
        GroupWeights.ScheduleResult (LocalRow.weightLayout a.cube frame D.1.val) (LocalRow.teamLayout a.cube teams) prof assigned ∧
        GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube frame D.1.val) prof a.cube.header.blocks
          a.cube.b a.cube.K a.cube.h D label recv incoming ∧
        (TeamBudget.Layout.mk (teams+1) X a.cube.teamTotals).Passes assigned ∧
        ProducedRoster a R raw S.places S.geometry S.extra native.source ∧
        PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description ∧
        S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports actualReports ∧
        traceCost (PinStart.afterRoute id U p).val.1+
          privateDirectoryTicks pub (PinStart.afterRoute id U p).val.2.2≤budget := by
  obtain ⟨S,roster,prepared,source,cost⟩ := PinStart.issued_argument_at_publication a id U p e dir patch row D label recv
    incoming L home payload eb supply privateWidth digits seed issued published
  exact ⟨published.profile,published.assigned,issued.native,S,published.scheduled,published.image,published.pass,roster,
    prepared,source,cost⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
