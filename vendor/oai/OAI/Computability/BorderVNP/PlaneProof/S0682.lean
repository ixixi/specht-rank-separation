module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0659B
public import OAI.Computability.BorderVNP.PlaneProof.S0676
public import OAI.Computability.BorderVNP.PlaneProof.S0665B
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0673
public import OAI.Computability.BorderVNP.PlaneProof.S0577
public import OAI.Computability.BorderVNP.PlaneProof.S0615B
public import OAI.Computability.BorderVNP.PlaneProof.S0598
public import OAI.Computability.BorderVNP.PlaneProof.S0678B
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedHostInstaller

/-! # Selected host and single-report readings on the frozen calendar history -/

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
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

set_option cleanup.letToHave false
set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

/-- Specialize host readback to the calendar’s original wired history and installed operand addresses. -/
noncomputable abbrev SignedCalendarAt.frozenIssuedHostSource
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedHostSource D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Specialize the single-team return to the same calendar, leaving the other teams at their native host copies. -/
noncomputable abbrev SignedCalendarAt.frozenIssuedSourceOneReport
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedSourceOneReport D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Use an established joint host reading at any one original team report on this calendar. -/
noncomputable abbrev SignedCalendarAt.frozenLiftHostReport
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.liftHostSourceOneReport D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- Read a cell on the original selected owner named by the candidate report. -/
noncomputable abbrev SignedCalendarAt.frozenHostTeam
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.reportHostTeam D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁
    (fun u => ((selectedSites).publicWords u 0).val) (fun _ => origin₁)

/-- The sparse cable array in the exported report has the deployed arena’s cable count. -/
noncomputable abbrev SignedCalendarAt.frozenHostCableCount
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values)) :=
  @SeedPlan.issuedReportCableCount D «m» _ F identifiers _ paid S R₁ r₁ pins₁ ℓ₁ l d₁ extra₁ 64 w₁ ec₁ (w₁+1)
    size₁ copies₁ T₁ header Q plan₁ prog₁ (geo₁).fits order₁ W₁ position tag₁ _ _ _ sites₁ edges₁ ports₁
    values ((geoSeed).eval x₁) (leaf(values)).property
    (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
    (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist K _ cube scales.α ξ₁
    (bounds₁).1 (geo₁).literalSize (bounds₁).2.2 _ number₁ (selectedTask).p arenaBase cap₁

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSiteReportCapacity

/-! # Capacity of the report processor reached by an admitted calendar site -/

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
  FieldProcessor.freeWidth Fintype.equivFin ChosenReader.charge stretch Branch.pairedTableParameters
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1)) (qpos : 1 ≤ Q)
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
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable oper.grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index

open JointHeader Routing RoutingISA.Evaluator.SignedPrep CellEntries
local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit

attribute [local irreducible] BooleanLayout.layout BooleanLayout.args publicWidth

/-- Space required on every typed site and common preparation frame at this frozen calendar. -/
noncomputable def SignedCalendarAt.SiteReportCapacityAt.{u} : Prop :=
  ∀
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F) (hist : history(values))
    {X : ℕ} {wire : WireLayout (R₁+1) r₁ ℓ₁} {broadcastHeader : List Bool} {pin : Fin pins₁ → Bool}
    {pub : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Arg → Word w₁}
    {mac : HeaderExterior wire broadcastHeader → Fin (R₁+1) → TeamOpcode.Macros w₁ 8}
    {reg : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Bank w₁}
    {mem : HeaderExterior wire broadcastHeader → Fin (R₁+1) → Memory w₁}
    {pp lp : ℕ → ℕ × ℕ} {representative : ℕ → Fin (R₁+1)}
    {group : Fin (planner₁).cube.header.d → Fin (R₁+1)} {initialBase receiving : ℕ}
    {pinSites : Fin (R₁+1) → Pins.Layout}
    {inputFields : HeaderExterior wire broadcastHeader → (u : Fin (R₁+1)) → Pins.ProcessorFields (pinSites u)}
    {broadcastFrame : Fin (R₁+1) → BroadcastFrame} {guess : Fin (R₁+1) → ℕ → Bool}
    {I : Type u} [Fintype I] {resides : I → Fin (planner₁).cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    (fixed : Block (R₁+1)) (raw : CheckedBroadcast (planner₁).cube) (site : _) (frame : _),
    cal.frozenReportTest oper.grid qpos position chart reader chargeFit values hist
      (X:=X) (L:=wire) (broadcastHeader:=broadcastHeader) (pin:=pin) (pub:=pub) (mac:=mac)
      (reg:=reg) (mem:=mem) (pp:=pp) (lp:=lp) (representative:=representative) (group:=group)
      (initialBase:=initialBase) (receiving:=receiving) (pinSites:=pinSites) (inputFields:=inputFields)
      (broadcastFrame:=broadcastFrame) (guess:=guess) (I:=I) (resides:=resides) (keyID:=keyID) (sizes:=sizes)
      fixed raw.val site frame .capacity

/-- Before the frame is selected, the frozen report fits every admitted candidate
site and all its source cells on every routed assignment. -/
theorem SignedCalendarAt.frozenSiteReportCapacity.{u} :
    SignedCalendarAt.SiteReportCapacityAt.{u} cal oper qpos position chart reader chargeFit := by
  intro values hist X wire broadcastHeader pin pub mac reg mem pp lp representative group
    initialBase receiving pinSites inputFields broadcastFrame guess I instI resides keyID sizes fixed raw site frame
  let grid := oper.grid
  have funding := cal.frozenPrivateFunding oper.grid qpos position chart reader chargeFit oper.funding
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by
    rw [←grid.link_eq]
    exact oper.funding.1 Q (plan₁) grid.count
  have represented := cal.frozenReportGeometry_rep oper.grid qpos position chart reader chargeFit values hist
  have cellWords := cal.frozenSites_original_addressFit oper.grid qpos position chart reader chargeFit values hist
  have scanned := oper.scanner l size₁ initial₁ dir₁ cap₁ ceiling₁ (located₁).outputs w₁ (located₁).directories
  have endFits := (cal.frozenDeployedFeasiblePost oper.grid qpos position chart reader chargeFit oper.post).addresses.endFit
  have taskEq := (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit)
  rw [taskEq] at endFits
  unfold SignedCalendarAt.frozenReportTest SeedPlan.frozenCandidateReportTest
  apply SeedPlan.signedCandidateReportTest_capacity (sched:=b) (initial:=initial₁) (dirs:=(located₁).directories)
    (H:=header) (reserve:=cap₁) (ceiling:=ceiling₁) (outCount:=(located₁).outputs) (field:=w₁)
    (hm:=hm) (loads:=loads) (paid:=funding.1) (dictionaryBound:=funding.2.1)
    (endFits:=endFits) (geometryRep:=fun _ _ => represented.1) (codes:=represented.2)
    (fieldWidths:=cellWords) (wordFit:=le_rfl) (scanner:=scanned) (inRange:=raw.property)
    (length:=rfl) (chart:=grid.depth_eq.symm) (history:=rfl) (team:=rfl) (sameParameters:=rfl)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalLookupHostTableTerm

/-! # Reading the host tables on the selected frame's own wire layout -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0662B (reachedLookupProjection)

/-- Use the selected frame's exact source and inventory parameters when reading its original host tables. -/
elab "originalLookupHostTables% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.onHistoryHostTables

end TeamContraction

end BorderVNP
end Computability
end OAI

end
