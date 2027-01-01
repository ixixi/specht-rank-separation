module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0669B
public import OAI.Computability.BorderVNP.PlaneProof.S0583B
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0587
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0670

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFrozenReportK

/-! # The actual report-writer predicate retained by the admitted calendar frame -/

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
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "codec(" v ")" => ((plan₁).compiled.machine.nativeCode (leaf(v))
   geoSeed x₁ rfl widths₁ slots₁ fit₁).toEmbedding.trans (Function.Embedding.subtype _)
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

/-- Retain the physical report writer on precisely this calendar history. The
remaining arguments are the chosen block, broadcast, original candidate sites,
and their common preparation frame on the recovered wire layout. -/
noncomputable abbrev SignedCalendarAt.frozenReportK
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportsOnReplay D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

/-- Use the retained candidate certificate to run the calibrated frame's report-path builder. -/
noncomputable abbrev SignedCalendarAt.frozenReportKAfterOwned
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportsAfterOwned D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

/-- One observation on the report continuation at the chosen words and port numbering. -/
noncomputable abbrev SignedCalendarAt.frozenReportTest
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  let fields := (cal.frozenPacketInputs grid position) grid.sites_pos
  let small := fields.2.1
  @SeedPlan.frozenCandidateReportTest D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁
    (w₁+1) size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁
    ports₁ values Unit _ x₁ (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁ (bounds₁).1
    (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁ w₁ (fun _ => origin₁)
    cal.seed.choose_spec.choose hm _ widths₁ slots₁ fit₁ small.2.2.2.2.2 _
    (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) small.2.2.2.2.1)) small.2.2.2.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedReportPayment

/-! # The report continuation required by the original registered site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- The paid continuation required by the registered report builder on its selected
physical frame, using the group labels of the original packet. -/
abbrev PreparationFrame.SelectedLookupSites.semanticPaid
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (semantic : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (fixed : Block (R+1)) (template : Frame) (S : SourceReports ar (greedyOwner R task.cube.b task.cube.s semantic recv amount))
    : Prop := chosen.installedFrame.AfterOwned task fixed semantic recv amount template count S

/-- Transfer the paid continuation using the selected call template and the frame
addresses of the original reporting teams. -/
theorem PreparationFrame.SelectedLookupSites.paidAtCoordinates
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (semantic : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
    (fixed : Block (R+1))
    {template returnedTemplate : Frame}
    {S returnedSource : SourceReports ar (greedyOwner R task.cube.b task.cube.s semantic recv amount)}
    (templateAt : template=returnedTemplate) (sourceAt : S=returnedSource)
    (after : chosen.semanticPaid semantic fixed returnedTemplate returnedSource) :
    chosen.semanticPaid semantic fixed template S := by
  cases templateAt
  cases sourceAt
  exact after

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedPostWriter

/-! # The original published writer used by a native post-call request -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

/-- The boot and ordered writer selected by the registered source, on its original physical pin return. -/
structure WriterPostRequest.PublishedWriter (request : WriterPostRequest a nodes active agent) where
  /-- Resident processor fields in the allocated packet. -/
  fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout
  /-- Memory at completion of the native geometry return. -/
  geometry : Memory w
  /-- Startup copied the registered header, processor pins and reference data into the published memory. -/
  resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
    (pubs agent) mac request.fields.bits
    (processorMemory (G.processorFields agent col ext (args agent).ibase (args agent).hbase (args agent).starbase) w)
    (regs agent) (active agent).1 geometry
  /-- Dimension of the selected physical network. -/
  dimension : ℕ
  /-- Capacity of its published port identifiers. -/
  portCount : ℕ
  /-- Physical ports of the routed network. -/
  Port : Type
  /-- Enumeration used by the signed directory. -/
  [finite : Fintype Port]
  /-- Number of bits stored on each network port. -/
  portWidth : Port → ℕ
  /-- Physical network being published. -/
  network : Network dimension Port portWidth
  /-- Map from physical sites to cube cells. -/
  cell : network.Site → Fin a.cube.cells
  /-- Cable number of every physical edge. -/
  edgeID : network.Edge ↪ Fin a.cube.cables
  /-- Published identifier of every port. -/
  portID : Port ↪ Fin portCount
  /-- Source site of each private directory entry. -/
  originalSite : Fin F.dataDir.entries → network.Site
  /-- Locations of the live ports in the network. -/
  nativePorts : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ Port
  /-- Registers at the end of the profile code. -/
  profileRegisters : Bank w
  /-- Ticks already charged for pin processing. -/
  pinCost : ℕ
  /-- Ticks already charged for profile evaluation. -/
  profileCost : ℕ
  /-- The original pin and profile publish this very directory in the native geometry memory. -/
  published : PublishedPin a F.dataDir network cell edgeID portID originalSite nativePorts request.startup
    request.team request.slot request.packet request.destination request.gap request.copy request.fields.bits
    fields (pubs agent) mac (active agent).1 ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2 profileRegisters geometry pinCost profileCost
  /-- Native epoch-placement return on the same original pin state. -/
  epoch : Returns epochPlacement (pubs agent) mac ((nodes agent).pins (active agent).1).val.2.1
    ((nodes agent).pins (active agent).1).val.2.2
  /-- Native directory publication after epoch placement. -/
  directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2
  /-- Registers before the ordered writer. -/
  writerStart : Bank w
  /-- Registers after the ordered writer. -/
  writerEnd : Bank w
  /-- Memory after the ordered writer. -/
  finalMemory : Memory w
  /-- Native event trace of the ordered writer. -/
  events : List (TeamRAM.Event w)
  /-- The original physical writer begins in the actual directory publication. -/
  writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac writerStart
    directory.val.2.2 events writerEnd finalMemory
  /-- The writer implements the selected frame's directory, allocation, owners and group scan. -/
  written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer
  /-- The registered source is read from that writer's shared input. -/
  source : F.source origin agent=readings writer.sharedInput

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the single typed writer from the original boot, pin, and directory
returns. The physical directory may be named using the calibrated layout. -/
def WriterPostRequest.PublishedWriter.fromPublication (request : WriterPostRequest a nodes active agent)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins (active agent).1).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) (active agent).1 returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac (active agent).1
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  have regEq := congrArg Prod.fst stateEq
  have memEq := congrArg Prod.snd stateEq
  dsimp only [Prod.fst, Prod.snd] at regEq memEq
  subst pinReg pinMem x headerBits returned directoryLayout
  exact {
    fields := fields
    geometry := geometry
    resident := resident
    dimension := dimension
    portCount := ports
    Port := Port
    finite := inferInstance
    portWidth := portWidth
    network := N
    cell := cell
    edgeID := edgeID
    portID := portID
    originalSite := original
    nativePorts := live
    profileRegisters := registers
    pinCost := pinCost
    profileCost := profileCost
    published := published
    epoch := epoch
    directory := directory
    writerStart := before
    writerEnd := after
    finalMemory := finalMemory
    events := events
    writer := writer
    written := written
    source := source }


end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
