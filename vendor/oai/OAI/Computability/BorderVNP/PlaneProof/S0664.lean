module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0595
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0621B
public import OAI.Computability.BorderVNP.PlaneProof.S0656B
public import OAI.Computability.BorderVNP.PlaneProof.S0611B
public import OAI.Computability.BorderVNP.PlaneProof.S0647B
public import OAI.Computability.BorderVNP.PlaneProof.S0657
public import OAI.Computability.BorderVNP.PlaneProof.S0592B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSourceViewOnInputs

/-! # The actual checked site and its reached source on the issued calendar -/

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
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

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
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs


local notation3 (prettyPrint := false) "registeredFrames" =>
  fun u : Fin (R₁+1) => ((cal.frozenSites oper.grid qpos position chart reader chargeFit).publicWords u 0).val
local notation3 (prettyPrint := false) "sources(" values "," hist ")" =>
  cal.issuedReportSourceAt oper.grid qpos position chart reader chargeFit values hist
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit
open RoutingISA.Evaluator.SignedPrep

set_option cleanup.letToHave false
set_option maxRecDepth 20000
set_option maxHeartbeats 200000

/-- Every checked calendar route, on those same installed frames, gives
a source-state equality for each padded selector, report proposal and team. -/
noncomputable def SignedCalendarAt.frozenSourceViewOnInputs
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool)
    (checked : CheckedRouteInputs (cal.frozenRoutedAt oper.grid qpos position chart reader chargeFit values h i hist claim
      ((selectedTask).lookupFrame 0) (frameEntries(values) hist)))
    (q : {v // ((sources(values,hist)) registeredFrames).pins v})
    (proposal : ((sources(values,hist)) registeredFrames).actual q.val) (u : Fin (R₁+1)) :
    TeamContraction.UniformOwnedReadback w₁ :=
  checked.sites.uniformOwnedReadback (physical:=registeredFrames) planner₁ (sources(values,hist))
    (cal.frozenSites_frames oper.grid qpos position chart reader chargeFit)
    (cal.frozenRouteAllowedForOwner oper.grid qpos position chart reader chargeFit values hist) q proposal u

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalFramePrefixRun

/-! # The original selected signed finish from the admitted frame and its native return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))

variable (builders : F.Builders fixed t.id (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size)) (agree : F.SourceAgreement fixed (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))) builders)
  (q : {v : Declared t.cube (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)) (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))) // (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).pins v.val}) (reports : (routedSourceReports t.cube N cell (greedyOwner R t.cube.b t.cube.s (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive) recv size) slot (meanPackedLabel N cell recv size (List.finRange t.cube.cells) t.cube.n t.cube.header.d positive)
    (fun u : Fin (R+1) => reportLayout t.before t.after initialBase (controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) host (fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false))
    (fun c => suppliedSize N (fun v => (cell v).val) c) (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))).actual q.val.val)
  (publication : F.LookupPublication t)
local notation3 (prettyPrint := false) "slots" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "operands" => declaredWords t.cube owns decl q.val
local notation3 (prettyPrint := false) "replayZ" => F.replay fixed operands
local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed source builders agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "vis" => fun u => (visitsEquiv t.id (pub full.1 u) (mac full.1 u)
  (reg full.1 u) (mem full.1 u)).symm (full.2 u)
local notation3 (prettyPrint := false) "scan" => visitedOwnedScans (ar:=t.cube) vis

set_option maxHeartbeats 2200000
set_option maxRecDepth 8500
set_option autoImplicit false


open RoutingISA.CompactMachine CellMacro.Generator ProcessorSlots JointHeader Physical.NativeLedger
open FiniteEvaluator Physical.NativeAssignments SignedTaskArena Packing.Inherited Packing.Inherited.Placement

variable (T : PositiveTeam t.id SparseExterior.driver n w) (pr : T.Prefix)
local notation3 (prettyPrint := false) "orig" => prefixVisits T pr
local notation3 (prettyPrint := false) "fr" => (T.pub 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "frameCast(" u "," h ")" => congrArg (fun v => report(v,u)) h
local notation3 (prettyPrint := false) "ownedBy(" eqn ")" => (finCongr eqn) ∘ owns q.val.val.1
local notation3 (prettyPrint := false) "observedPath(" programs "," hidden ")" => rawPath N cell edgeID programs owns q.val.val hidden

private theorem mappedNumber {a b : ℕ} (h : a=b) (i : Fin a) : ((finCongr h) i).val=i.val := by
  subst b
  rfl

/-- Continue this declared source with its genuine owned register state, the
real candidate report writer, the original boot's lookup arrays, and the
actual emitted sparse roster. This gives exactly the original-prefix input
to the outer canonical-proposal elimination. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRunOnOwned
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (installed : (pub replayZ.1 u 0).val=(startup (finCongr teamCount.symm u)).frame)
    (sourceDeck : CubePacket.WordPrepared (gadgetLookup t (pub full.1 u)
      (Fin.valEmbedding ∘ owns q.val.val.1) u.val D
      (Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank))
      t.id (pub full.1 u) ((vis) u).owned.val.2.2)
    (sourceHeader : HeaderSeed t (hdr₀.withSubtotals cc) (pub full.1 u)
      (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
      u.val ((vis) u).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  obtain ⟨bank,digits,⟨actual⟩⟩ := F.sourceEquiv_returnedCandidate fixed t N cell recv size raw positive site template
    origin state siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports
    publication reached common room values space scanner constant scheduled
  have samePub : T.pub=pub full.1 u := congrArg Prod.fst same
  have currentFrame : ((scan).pub u 0).val=fr := (congrArg (fun p => (p 0).val) samePub).symm
  have sameMem := (congrArg (fun p => p.2.2.2) same).symm
  have number := mappedNumber teamCount.symm u
  have nuOwner : Fin.val ∘ (ownedBy(teamCount.symm))=Fin.valEmbedding ∘ owns q.val.val.1 :=
    funext fun j => mappedNumber teamCount.symm (owns q.val.val.1 j)
  let data := Scatter.Assignment.bankData q.val.val.2 t.cube.header.packetBase t.cube.singleBank
  let readsDeck (p : (Arg → Word w) × Memory w) :=
    CubePacket.WordPrepared (gadgetLookup t p.1 (Fin.valEmbedding ∘ owns q.val.val.1) u.val D data)
      t.id p.1 p.2
  have transfer := congrArg (fun z => (z.1,z.2.2.2)) same
  have deck := (congrArg readsDeck transfer).mpr sourceDeck
  let namedHeader (p : (Arg → Word w) × Memory w) := HeaderSeed t (hdr₀.withSubtotals cc) p.1
    (rawAddress (startup (finCongr teamCount.symm u)) t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap)
    (finCongr teamCount.symm u).val p.2
  have originalHeader : namedHeader (pub full.1 u,((vis) u).owned.val.2.2) := by
    dsimp only [namedHeader]
    rw [number]
    exact sourceHeader
  have copied := (congrArg namedHeader transfer).mpr originalHeader
  have extEq : full.1=replayZ.1 := Subtype.ext rfl
  have installedFrame : fr=(startup (finCongr teamCount.symm u)).frame :=
    currentFrame.symm.trans ((congrArg (fun ex => (pub ex u 0).val) extEq).trans
      installed)
  apply actual.originalPrefixRun N t cell recv size raw (site full.1) origin state siteID edgeID portID geom
    original live host hdr body factors bank slot digits T pr u (finCongr teamCount.symm u) number
    currentFrame sameMem cap gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase fEq r
    proposed startup hdr₀ cc installedFrame copied ?_ axis allocation marks query guesses gates addresses
    observed patch locations extras ?_ ids
  · rw [rawPath_banks,number,nuOwner]
    exact deck
  · simpa only [number] using roster

/-- Recover both immutable inputs from the same selected boot and continue the original prefix. -/
theorem PreparationFrame.sourceEquiv_originalPrefixRun
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template
      (publication.directory.directory publication.privatePlacement publication.livePlacement).length origin
      state siteID edgeID portID geom input original live host hdr body factors slot)
    (common : ∀ u,readings (pub replayZ.1 u) 0=publication.frame)
    (room : t.after.packed ≤ 2^w) (values : CubeConstants.valueBound t.id<2^w)
    (space : t.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1),t.cube.ScannerWords (readings (pub replayZ.1 u) 0) u.val (decl).1.val
      (fun j => (F.group j).val) (readings (pub replayZ.1 u)) (F.source replayZ.1 u) (decl).2)
    (constant : ∀ u,CubeConstants.Fields
      (CubeConstants.inArena template t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (readings (pub replayZ.1 u) 0) (CubeConstants.idBase t.cube.stop t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s)
      (F.source replayZ.1 u))
    (scheduled : F.group=owns q.val.val.1)
    (u : Fin (R+1)) (teamCount : t.cube.teams=R+1)
    (same : (T.pub,(orig).owned.val)=(pub full.1 u,((vis) u).owned.val))
    (boot : F.BootLookupAt t fixed source builders q u)
    (programs : Site.Programs N)
    (hidden : (c : Fin t.cube.cells) → Fin (externalBase N cell c (placedSize N programs)) → Bool)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (ids : ∀ e,t.id e=(gid e).val)
    (fEq : initialBase=fr) (r : ReceivedRows (fun _ : Fin t.cube.teams => report(initialBase,u)) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    (startup : Fin t.cube.teams → StartupArena)
    (hdr₀ : PositiveFields t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap t.cube.teams t.dim w)
    (cc : Fin (t.cube.teams*t.dim*w) → Bool)
    (sameArena : boot.arena=startup (finCongr teamCount.symm u))
    (headerBits : (hdr₀.withSubtotals cc).bits=header)
    (sendAt : (boot.args u).dst=boot.arena.broadcastBase)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter fr (ctl(u)) axis)
      (report(fr,u)) (((r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u))) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (frameCast(u,fEq))).cells (finCongr teamCount.symm u),
      ∀ b∈c.bundles, ∀ g∈b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ)
    (addresses : t.FinishAddresses (startup (finCongr teamCount.symm u)) (ctl(u)) t.cube.header.profile t.cube.n t.cube.header.d
      t.cube.header.cap w w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (orig).reports (r.assignmentsAtLayout (frameCast(u,fEq)) proposed
      (finCongr teamCount.symm u)) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv T.pub (install SparseExterior.driver n T.routines)
      (orig).reports.val.2.1 (orig).reports.val.2.2).symm (orig).arguments
      ∃ input : ScheduleClock.SparseCallInput T.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows u.val fr (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (cap : d.candidates ≤ t.cube.maxRows) :
    OriginalPrefixRun t hdr₀ gid (ownedBy(teamCount.symm)) (observedPath(programs,hidden)) initialBase (ctl(u))
      t.p.siteWidth t.p.bodyCap startup r (finCongr teamCount.symm u) T pr proposed cc := by
  have sourceDeck := boot.prepared t fixed source F builders agree q reports D
  have rawHeader := boot.ownedHeader t fixed source F builders agree q reports (hdr₀.withSubtotals cc)
    (headerBits.trans (replayZ.1.property fixed).symm) sendAt
    ((congrArg StartupArena.header sameArena).trans addresses.headerSize) teamCount
    (teamCount ▸ addresses.teamsFit) addresses.wordPos addresses.endFit
  apply F.sourceEquiv_originalPrefixRunOnOwned fixed t N cell recv size raw positive site template origin state
    siteID edgeID portID geom input original live host hdr body factors slot builders agree q reports publication
    T pr reached common room values space scanner constant scheduled u teamCount same programs hidden gid ids fEq
    r proposed startup hdr₀ cc (boot.head.trans (congrArg StartupArena.frame sameArena)) sourceDeck ?_ axis allocation
    marks query guesses gates addresses observed patch locations extras roster cap
  rw [←sameArena]
  exact rawHeader

end TeamContraction

end BorderVNP
end Computability
end OAI

end
