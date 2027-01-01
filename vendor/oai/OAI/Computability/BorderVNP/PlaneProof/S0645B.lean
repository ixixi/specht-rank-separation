module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0547
public import OAI.Computability.BorderVNP.PlaneProof.S0634
public import OAI.Computability.BorderVNP.PlaneProof.S0611
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0635

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarNativeRegisteredGeometry

/-! # Header, packet, and publication of a frozen geometry return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (physical₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁ v) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁ v) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "params₁" => (⟨R₁,r₁,(wired₁).program.length+(cutWidth (l+1)+extra₁),ℓ₁,
  GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "valid₁" => (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,
  gridRoom wired₁ Fintype.card_pos⟩ : (params₁).Valid)
local notation3 (prettyPrint := false) "edgesAt[" v "," h "]" => mergedEdges params₁ valid₁ ((stageAt[v,h]).rows.edge)
local notation3 (prettyPrint := false) "portsAt" => (finProdFinEquiv : FreeBlock R₁ tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" => originalDescriptionRows (plan₁).compiled.machine (seed₁ v) h dir₁ rfl order₁
local notation3 (prettyPrint := false) "livePorts" => (Equiv.refl (FreeBlock R₁ tiles)).toEmbedding

open Packing.RoutingOutputs Packing.CellAddresses TeamContraction.JointHeader CompactMachine
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex
local notation3 (prettyPrint := false) "networkCells" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "cables₁" => (boundaryShape S (d₁+1) T₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "geometry₁" => (selectedTask).withNetwork networkCells cables₁

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16000 in
/-- The returned physical pin and its native publication certify the routing
header, packet RAM and charged registers at the equal planner layout. -/
noncomputable def SignedCalendarAt.frozenPlannerGeometryOnPin
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (hist : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index) (u : Fin (R₁+1))
    {k : ℕ} {pf : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    {bf : BroadcastFrame} {advice : AdviceLayout} {lib : TeamOpcode.Macros w₁ 8} {hdr : List Bool}
    {init mem after seen : Memory w₁} {bank post regs retained : Bank w₁} {g : Fin k → Bool}
    {used cost attained charged : ℕ}
    (resident : BootResidence (F:=pf) initial₁ u ad₁ (packet₁ u) bf advice ((physical₁).publicWords u)
      lib hdr init bank g after)
    (published : PublishedPin geometry₁ dir₁ (netAt[values,hist]) (cellsAt[values,hist]) (edgesAt[values,hist])
      portsAt (hostsAt[values,hist]) livePorts initial₁ u ad₁ (packet₁ u) origin₁ (geometry₁).p.privateGap bf hdr
      pf ((physical₁).publicWords u) lib g post mem regs after used cost)
    (packet : cal.frozenPacketImage grid qpos position chart reader chargeFit values hist (readings after))
    (hreg : retained=regs) (hmem : seen=after) (hused : attained=used) (hcost : charged=cost) :=
  let layout := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let actual := (cal.frozenEarlyTask grid qpos position chart reader chargeFit).symm.trans layout
  let header := cal.frozenArgumentHeader grid qpos position chart reader chargeFit routing u
    _ _ _ _ _ _ _ _ _ resident
  let hx := headerAtRegisteredMemory header actual hmem
  let px := (congrArg (fun m : Memory w₁ =>
    cal.frozenPacketImage grid qpos position chart reader chargeFit values hist (readings m)) hmem).mpr packet
  let pub := pinAtRegisteredState published layout hreg hmem hused hcost
  PLift.up (And.intro hx (And.intro px pub))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReindexedCandidateArgument

/-! # The registered argument window on an equal planner layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
open RoutingISA.Evaluator.ScheduleClock FiniteEvaluator.OpenSuffix DiagonalTallyCellReports CellMacro.Generator CellDispatch
open ProcessorSlots RoutingISA.CompactMachine
open scoped Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {physical task : SignedTaskArena.Layout} (same : physical=task) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin physical.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin physical.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s physical.cube.cables n physical.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<physical.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (origin gap : ℕ)

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w) (active : PinStart.JointPrefix task.id U)
variable {decl : LengthDeclaration task.cube.n task.cube.header.d} {template : DiagonalTallyPacketEmit.Frame}
    {count : ℕ} {common : List Bool} {publicAt : HeaderExterior L common → Fin (R+1) → Arg → Word w}
    {macroAt : HeaderExterior L common → Fin (R+1) → TeamOpcode.Macros w 8}
    {regAt : HeaderExterior L common → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L common → Fin (R+1) → Memory w}
    (frame : PreparationFrame G L task.cube decl common pin publicAt macroAt regAt memAt)
    (seen : HeaderExterior L common) (alphabet : 0<physical.cube.header.d)

variable {X packetDim bankDim : ℕ} {word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)} {guess : ℕ → Bool}
    (a : StartupArena) (slotTeam : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w packetDim)
    (bf : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands slotTeam slot packet).layout)
    (bitsAt : Fin bankDim → Bool) {postPin : Bank w} {pinMem : Memory w}
    {sourcePub : Arg → Word w} {sourceMac : TeamOpcode.Macros w 8}
    {I A : Type} [Fintype I] {host : I → Fin task.cube.cells} {keys : I ↪ ℕ} {sizes : I → ℕ}
    {dest : A → Fin task.cube.cells} {amount : A → ℕ}
    (site : CandidateSite (X:=X) task.cube dir (NativeDemands.privatePair N cell edgeID portID dir original live gap)
      (NativeDemands.livePair N cell edgeID portID dir original live gap) word owner decl group a.frame a.next
      (a.operands slotTeam slot packet).layout fields bf guess sourcePub sourceMac
      postPin pinMem host keys sizes N (cast (congrArg (fun t : SignedTaskArena.Layout => N.Site → Fin t.cube.cells) same) cell) dest amount)

local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver e₀ (U u).routines
local notation3 (prettyPrint := false) "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tabs" => bases origin physical.cube.cables physical.cube.cells dir.entries
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings site.middle) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings site.middle) (tabs).livePairs
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width
local notation3 (prettyPrint := false) "physicalLab" => meanPackedLabel N cell recv width₀ (List.finRange physical.cube.cells)
  physical.cube.n physical.cube.header.d alphabet
local notation3 (prettyPrint := false) "lab" => cast (congrArg (fun t : SignedTaskArena.Layout =>
  Fin t.cube.cells → Cube.Label (t.cube.n+1) t.cube.header.d) same) physicalLab
local notation3 (prettyPrint := false) "actualRecv" => cast (congrArg (fun t : SignedTaskArena.Layout =>
  Fin (list).length → Fin t.cube.cells) same) recv
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=physical.cube.header.blocks) (K:=physical.cube.K) (h:=physical.cube.h) R physical.cube.b physical.cube.s physicalLab recv width₀
local notation3 (prettyPrint := false) "v" => PinStart.visits task.id U (active u)
local notation3 (prettyPrint := false) "afterArg" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 afterArg).symm (v).arguments

open RoutingISA.CompactMachine

include net ids wireFit hk wordFit positive liveWidth in
/-- Transport one complete issued window along equality of the planner and published
layouts. The native packet, raw placement arrays, and routed assignment stay in
their original numbering. The returned site uses its installed layout's cardinalities. -/
theorem PreparationFrame.ReturnedOwnershipAt.reindexed_candidate_argument
    (publication : PublishedPin task dir N
      (cast (congrArg (fun t : CubeArena.Layout => N.Site → Fin t.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun t : CubeArena.Layout => N.Edge ↪ Fin t.cables) (congrArg SignedTaskArena.Layout.cube same)) edgeID)
      portID original live a slotTeam slot packet origin gap bf hdr
      fields sourcePub sourceMac bitsAt postPin pinMem site.geometryRegs site.geometry site.used site.profileCost)
    (pubAt : sourcePub=pub) (macAt : sourceMac=mac)
    (image : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings site.geometry))
    (header : Header head origin task.cube.cables task.cube.cells dir.entries (readings site.geometry))
    (scratch : a.next+7*dir.candidates≤origin) (originFit : origin<2^w)
    (teams : dir.teams≤2^w) (processors : dir.processors≤2^w) (fieldCount : dir.fields≤2^w)
    (literal : dir.literal<2^w) (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w)
    (below : origin+3*task.cube.cables≤task.cube.header.header)
    (source : frame.source seen u=readings site.receipt.history.sharedInput)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1),
      fun pair j => readCode (task.cube.header.cap+1) (word.2 pair j))=decl)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (team : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) physicalLab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ physical.cube.header.blocks*(physical.cube.h*physical.cube.b))
    {routeOwner : (Cube.Packet task.cube.n task.cube.header.d task.cube.header.blocks →
      Cube.Selector task.cube.n task.cube.K task.cube.h) → Fin task.cube.header.d → Fin (R+1)}
    (ownerCoordinates : HEq routeOwner who)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) routeOwner)
    (returned : frame.ReturnedOwnershipAt task seen ext template count q (PinStart.ownedVisits (ar:=task.cube) U active))
    (control : ℕ) (controlAt : site.control=control)
    (packetBits p d₁ J parameters expBits budget : ℕ)
    (box : Fin dir.entries → Fin task.cube.cells) (body : Fin dir.entries → BottomReports.BundleHeader)
    (Kpos : 1≤task.cube.K) (wpos : 0<w) (desc : 1≤dir.description)
    (ready : Ready (task.openInputs u.val head (tabs).ends control (tabs).livePairs
      (dir.teams*dir.sites) dir.entries packetBits box body) head (readings (v).owned.val.2.2) w)
    (reported : IssuedReportFrame task pub afterArg (tabs).ends control (list).length)
    {fragmentFit : (FragmentRows.Layout.fromFrame head (readings afterArg)).Fits w (readings afterArg)}
    {fragmentCells : task.fragments.cells=(FragmentRows.Layout.fromFrame head (readings afterArg)).cells}
    (emission : FragmentRows.SparseEmission task (FragmentRows.Layout.fromFrame head (readings afterArg)) afterArg fragmentFit fragmentCells)
    (bank : emission.output=(parts).1.val.2.2)
    (rate : ∀ pp' lp' (frameAddr axis : ℕ) (after : ℕ → ℕ), let geometry := LabelIndex.layout frameAddr after
      geometry.cells=task.cube.cells → geometry.cableCount=task.cube.cables →
      geometry.deliveryCount=(dir.directory pp' lp').length → geometry.labels=task.cube.alphabet →
      (CubeConstants.install task.id).slots+argumentDirectory task.cube.cells dir.entries+
        32*descriptorTicks geometry after (task.cube.alphabet-1) (task.cube.n+1)
          (weightLayout task.cube frameAddr axis) (teamLayout task.cube R)+
        (82*geometry.cableCount+cubeCoefficient task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s
          (Cube.Tally.argumentWidth task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)*(task.cube.alphabet^2+X+1))+
        cellWork w (2^p+2^d₁) (J*(parameters*expBits)) X ≤ budget) :
    ∃ (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac
        site.published.val.2.1 site.published.val.2.2) (assigned : ℕ → ℕ),
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      CubeArena.DirectoryImage task.cube head control decl.1 R prof assigned (readings site.receipt.history.dataInput) ∧
      ∃ win : PinStart.PublishedArgumentWindow task task.id U (u:=u) (active u) decl lab actualRecv width₀ X dir.description p d₁
        J parameters expBits (FragmentRows.Layout.fromFrame head (readings afterArg))
        (task.openInputs u.val head (tabs).ends control (tabs).livePairs (dir.teams*dir.sites) dir.entries packetBits box body).control
        (readings emission.output) budget, win.profile=prof ∧ win.assigned=assigned := by
  subst control
  subst sourcePub
  subst sourceMac
  subst task
  have ownerEq := eq_of_heq ownerCoordinates
  subst routeOwner
  exact PreparationFrame.ReturnedOwnershipAt.candidate_issued_argument u dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds origin gap U active frame seen alphabet
    a slotTeam slot packet bf hdr fields bitsAt site publication image header scratch originFit teams processors
    fieldCount literal cells stride below source decoded templateFit team cap q returned packetBits p d₁ J parameters expBits
    budget box body Kpos wpos desc ready reported emission bank rate

end TeamContraction

end BorderVNP
end Computability
end OAI

end
