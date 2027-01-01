module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0594B
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0576
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0571
public import OAI.Computability.BorderVNP.PlaneProof.S0615B
public import OAI.Computability.BorderVNP.PlaneProof.S0115
public import OAI.Computability.BorderVNP.PlaneProof.S0577B
public import OAI.Computability.BorderVNP.PlaneProof.S0615
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0463B
public import OAI.Computability.BorderVNP.PlaneProof.S0616B
public import OAI.Computability.BorderVNP.PlaneProof.S0316

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOpeningStaticFields

/-! # Static controls, payload and per-cell capacity of the actual issued planner -/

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

local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁

local notation3 (prettyPrint := false) "planner₁" => cal.frozenPlannerTask oper.grid qpos position chart reader chargeFit

open Diagonal.CellEntries Packing.CellAddresses Cover
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
open Packing.CellAddressPhysical
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl order₁
local notation3 (prettyPrint := false) "padded₁" => BottomReports.BundleSort.markedDepth
  (Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))) J₁
local notation3 (prettyPrint := false) "ctl₁" => RoutingOutputs.controlsBase origin₁ (planner₁).cube.cables
  (planner₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)

/-- The four static checks consumed by the original control writer. -/
structure OpeningStaticFields {Cell : Type} (controlBase payloadBase inverseBase bankBits wordBits stride : ℕ)
    (control : Fin 37 → ℕ) (occupied : Cell → ℕ) : Prop where
  /-- The control region is below the issued payload. -/
  payload : controlBase ≤ payloadBase
  /-- The inverse table follows the complete padded payload. -/
  rank : inverseBase=payloadBase+2^bankBits
  /-- Each of the 37 original controls fits a machine word. -/
  ctrlFit : ∀ j, control j < 2^wordBits
  /-- Every original private row fits in its cell slab. -/
  capacity : ∀ c, occupied c ≤ stride

set_option cleanup.letToHave false in
set_option maxHeartbeats 3000000 in
/-- The concrete planner controls and the original represented network satisfy
the four numeric obligations on every genuine source history. -/
theorem SignedCalendarAt.frozenOpeningStaticFields
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let originalRep := (cal.frozenReportGeometry_rep oper.grid qpos position chart reader chargeFit values hist).1
    let network := issuedNetworkField% originalRep N
    let locations := issuedNetworkField% originalRep cell
    let pinSite : Fin (dir₁).entries ↪ network.Site := hostsAt[values,hist]
    OpeningStaticFields ctl₁ (planner₁).p.bundlePayload (planner₁).p.bundleInverse padded₁ w₁
      (planner₁).cube.cellStride (fun j => (planner₁).controls j.val)
      (fun c : Fin (planner₁).cube.cells => suppliedSize network locations c + (planner₁).p.privateGap +
        Directory.DataSlabs.size (locations ∘ pinSite) (fun _ => (dir₁).description) c) := by
  intro originalRep network locations pinSite
  have same := (cal.frozenPlannerTask_eq oper.grid qpos position chart reader chargeFit).symm.trans
    (cal.frozenEarlyTask oper.grid qpos position chart reader chargeFit)
  have opening := cal.frozenOpeningBankAddresses oper.grid qpos position chart reader chargeFit
  refine ⟨?_,?_,?_,?_⟩
  · have layoutEq := (cal.frozenSourceRoom oper.grid qpos position chart reader chargeFit).1
    rw [same,layoutEq]
    exact opening.1
  · simpa only [same] using opening.2
  · intro j
    simpa only [same] using cal.frozenTask_controlWords oper.grid qpos position chart reader chargeFit j
  · intro c'
    exact ((cal.frozenSites_placement_extents oper.grid qpos position chart reader chargeFit values hist).2 c').1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOwnedOriginal

/-! # All original marked reports at the selected calendar's owned host return -/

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
set_option maxHeartbeats 1300000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {schedule₀ : PackedHistoryCircuit.Normalized.SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales schedule₀ (cube.pred+1) extra}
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
local notation "J₁" => (EnrichedOuter.fan (e:=paid) schedule₀)^T₁*tiles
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
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical Packing.BottomReports DiagonalTallyCellReports
open CellEntries Shortening Shortening.Adaptive BorderVNP.Epoch.Round Diagonal.ExternalSew.RowTrace
attribute [local instance] portFintype

local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "P₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "nameSite" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Site).toEmbedding
local notation3 (prettyPrint := false) "nameEdge" => (Fintype.equivFin (cal.frozenWitness.routedFine position).Edge).toEmbedding
local notation3 (prettyPrint := false) "namePort" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "data₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "t₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "external₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (P₁) (data₁) (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits

local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "channels" => (groupedGridRows (tape₁) axes d₁ (order₁) position copies₁).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "orderJ" => finProdFinEquiv.symm.trans
  ((Equiv.refl (Fin ((EnrichedOuter.fan (e:=paid) schedule₀)^T₁))).prodCongr (order₁))
local notation3 (prettyPrint := false) "origin₁" => Allocation.dest
  ((initial₁).next+7*(dir₁).candidates) cap₁ (t₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "control₁" => RoutingOutputs.controlsBase (origin₁)
  (task₁).cube.cables (task₁).cube.cells (dir₁).entries ((dir₁).teams*(dir₁).sites)
local notation3 (prettyPrint := false) "report₁" => DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after
  (initial₁).frame (control₁) (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (task₁).cube.stop

local notation3 (prettyPrint := false) "sourceBundle" => cal.frozenWitness.retainedBundle
  (copies:=copies₁) position (orderJ) tag nameSite nameEdge namePort channels groups

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag nameSite nameEdge namePort v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (data₁).enrichedFree (prog₁) (P₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  EnrichedTape.network (pins:=pins₁) (prog₁) (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (seed₁[v]) rfl h
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth schedule₀ (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)


open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs


local notation3 (prettyPrint := false) "valid₁" =>
  (⟨grid.block_pos,grid.block_le.trans_eq grid.link_eq,GridHosts.gridRoom (wired₁) Fintype.card_pos⟩ :
    (fieldSewParams (wired₁) axes d₁).Valid)
set_option maxHeartbeats 3000000 in
/-- The complete original-report input for a team's owned host scatter at the selected
calendar. Its receiving addresses and private accounting are computed on the same named
terminal as the installed geometry, including all field factors, fine uses and sidecars.
Applying `OriginalReportDelivery.hostImage` gives the membership-indexed delivered and
site-room callback for any actual owned and published control entry on this execution. -/
theorem SignedCalendarAt.frozenSites_owned_original
    (headerWide : 8 ≤ header)
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index)
    (later : Routing.WireLayout (R₁+1) (r₁) (ℓ₁)) (same : (layout₁).header=later.header)
    (pin : Fin pins₁ → Bool) (wire : Exterior (R₁) (r₁) (ℓ₁) → Bool) :
    let N := netAt[values,history]
    let cell := cellsAt[values,history]
    let host := hostsAt[values,history]
    let dir := dir₁
    let live := (Equiv.refl (FreeBlock (R₁) tiles)).toEmbedding
    let eid := FieldExport.mergedEdges (fieldSewParams (wired₁) axes d₁) valid₁ (stageAt[values,history]).rows.edge
    let pid := (finProdFinEquiv : FreeBlock (R₁) tiles ≃ Fin ((R₁+1)*tiles)).toEmbedding
    let sid := (stageAt[values,history]).rows.site
    let states := cal.frozenSitesOriginalPrograms grid qpos position chart reader chargeFit values history
    let aux := fun site : N.Site => (states site).program.size
    let absolute := fun i : Fin J₁ => (task₁).cube.cellBank+(cell (host i)).val*(task₁).cube.cellStride+
      (NativeDemands.destination N cell eid pid dir host live (task₁).p.privateGap (.inl i)).2
    let boxBase := fun i : Fin J₁ => siteBase N cell (cell (host i)) sid aux ⟨host i,rfl⟩
    let cells := Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1))
    let sites := (boundaryShape schedule₀ (d₁+1) T₁).sites
    let cables := (boundaryShape schedule₀ (d₁+1) T₁).edges+(fieldSewParams (wired₁) axes d₁).slots
    ∀ {levels keyWidth : ℕ} {σ : Type} [Fintype σ]
      (F₂ : Fields sites cables ((R₁+1)*tiles) cells levels keyWidth (w₁) σ) (x : σ → Bool)
      (before placed : ℕ → ℕ) (owner : ℕ → Fin (R₁+1)) (runs : Fin (R₁+1) → TeamHistory (w₁))
      (ib hb sb : Fin (R₁+1) → ℕ),
      let tables := bases origin₁ cables cells dir.entries
      let pl := privateLayout (initial₁).frame origin₁ cables cells dir.entries dir.description (task₁).p.privateGap
      let pp := Directory.ISA.placement placed tables.privatePairs
      let lp := Directory.ISA.placement placed tables.livePairs
      Represents N cell aux sid eid pid F₂ x → (∀ c, (F₂.cells c).val=c.val) →
      Image F₂ (sid ∘ host) (pid ∘ live ∘ finProdFinEquiv.symm) x origin₁ before →
      pl.Image before dir.entries placed → pl.Fits (w₁) before →
      ReturnedDelivery (wired₁) pin wire later dir pp lp owner (task₁).cube.cellBank (task₁).cube.cellStride runs
        (fun u => Wiring.pinLayout (wired₁) u (ib u) (hb u) (sb u)) →
      ∀ bank : Fin J₁ → ℕ → Bool, OriginalReportDelivery (task₁) dir N cell host owner (fun u => (runs u).history.val.2.2)
        report₁ (sourceBundle absolute boxBase bank) := by
  intro N cell host dir live eid pid sid states aux absolute boxBase cells sites cables levels keyWidth σ _
    F₂ x before placed owner runs ib hb sb tables pl pp lp rep ids image placement placeFit returning bank
  have fit := cal.frozenSites_original_addressFit grid qpos position chart reader chargeFit values history
  have span := cal.frozenSites_placement_extents grid qpos position chart reader chargeFit values history
  have globalRoom (c : Fin cells) : suppliedSize N cell c+(task₁).p.privateGap+dir.entries*dir.description ≤ (task₁).cube.cellStride :=
    (span.2 c).2.trans_eq span.1.symm
  have cellCount : cells=(task₁).cube.cells := by
    change Fintype.card (Cube D → Deck (EnrichedOuter.depth schedule₀ (d₁+1) T₁+1)) =
      CoverScale.sites (Cube D) (EnrichedOuter.depth schedule₀ (CoverScale.initialDepth (Cube D) r₁ (l+1)) T₁)
    rw [grid.depth_eq]
    rfl
  refine ⟨cellCount,?_,?_,?_,?_,?_⟩
  · exact cal.frozenSites_placed_original grid qpos position chart reader chargeFit values history later same pin wire
      aux sid eid pid F₂ x before placed owner runs ib hb sb rep ids fit image placement placeFit returning bank
  · intro c
    have enough := globalRoom c
    omega
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).1
    change _ ≤ absolute j
    dsimp only [absolute]
    exact Nat.add_le_add_left ((Nat.le_add_right ..).trans bound) _
  · intro j
    have bound := (NativeDemands.private_description_interval N cell eid pid dir host live (task₁).p.privateGap j).2
    change absolute j+dir.description ≤ _
    dsimp only [absolute]
    rw [Nat.add_assoc]
    exact Nat.add_le_add_left (bound.trans (globalRoom _)) _
  · exact cal.frozenSites_placed_siteRoom grid qpos position chart reader chargeFit headerWide values history bank

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateControlCableCast

/-! # The signed control test with the original demand and claim indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube Physical Scatter TeamRows DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase Diagonal.ExternalSew
open BottomReports BundleSort Diagonal.ExternalSew.FieldExport

open MeanChoice LabelIndex RoutingOutputs.NativeDemands LocalRow CubeHeaderInstall
open PackedHistoryCircuit Evaluator.SignedPrep Cube.HostScatter
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    (task : SignedTaskArena.Layout)
    {group : Fin task.cube.header.d → Fin (R+1)}
    {F : TeamRows.Returns (Fin (R+1)) task.cube w}
    {owners : (Packet task.cube.n task.cube.header.d task.cube.header.blocks → Selector task.cube.n task.cube.K task.cube.h) →
      Fin task.cube.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable {dim sites ne ports cellBits lenBits geometryBits geoOrigin next gap bankBits broadcast frame X : ℕ}
    {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ne) (he : ne = task.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites ne ports task.cube.cells cellBits lenBits geometryBits σ)
    (x : Fin (R+1) → σ → Bool) (original : Fin D.entries ↪ N.Site) (live : (Fin D.teams × Fin D.sites) ↪ P)
    (bounds : D.DestinationBounds) (shape : Fin D.entries → BottomReports.BundleSort.Shape)
    (valid : VPVNP.VerifierNetwork.Frame σ Unit) (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (hd : 0<task.cube.header.d)
local notation3 (prettyPrint := false) "fieldAt" => fields.castRect rfl he
local notation3 (prettyPrint := false) "edgeAt" => edgeID.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) raw.1))
  (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) => readCode ((ar).header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "ls" => NativeDemands.rows N cell edgeID portID D original live gap
local notation3 (prettyPrint := false) "receiver" => NativeDemands.receiver N cell edgeID portID D original live gap bounds
local notation3 (prettyPrint := false) "widths" => fun i : Fin (ls).length => (ls)[i.val].width
local notation3 (prettyPrint := false) "labels" => meanPackedLabel N cell receiver widths (List.finRange (ar).cells) (ar).n (ar).header.d hd
local notation3 (prettyPrint := false) "ord" => NativeDemands.cableOrder N cell edgeID
local notation3 (prettyPrint := false) "tables" => bases geoOrigin (ar).cables (ar).cells D.entries
local notation3 (prettyPrint := false) "ctrl" => controlsBase geoOrigin (ar).cables (ar).cells D.entries (D.teams*D.sites)
local notation3 (prettyPrint := false) "pr" => privateLayout frame geoOrigin (ar).cables (ar).cells D.entries D.description gap
local notation3 (prettyPrint := false) "banks" => (ar).cellWriter frame ctrl (decl).1
local notation3 (prettyPrint := false) "headers" => geometryHeaders fieldAt (siteID ∘ original) D.description (bankConfig banks gap valid) shape
local notation3 (prettyPrint := false) "oldPtrs" => siteID ∘ original
local notation3 (prettyPrint := false) "livePtrs" => portID ∘ live ∘ finProdFinEquiv.symm

variable {I : Type} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {F₀ : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)} (bf : Fin (R+1) → BroadcastFrame)
    {guess : Fin (R+1) → ℕ → Bool} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (site : ∀ u, CandidateSite (X:=X) task.cube D pp lp raw owner
       (Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
         (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))) group frame next (pins u) (F₀ u) (bf u) (guess u)
      (H u).pub (H u).macros (reg u) (mem u) host key sizes N cell (NativeDemands.receiver N cell edgeID portID D original live gap bounds)
        (fun i : Fin (NativeDemands.rows N cell edgeID portID D original live gap).length =>
            (NativeDemands.rows N cell edgeID portID D original live gap)[i.val].width))
local notation3 (prettyPrint := false) "W(" u ")" => (site u).receipt.history
local notation3 (prettyPrint := false) "before(" u ")" => (site u).geometry
local notation3 (prettyPrint := false) "mid(" u ")" => (site u).middle
local notation3 (prettyPrint := false) "rawP(" u ")" => Directory.ISA.placement (readings (mid(u))) (pr).raw
local notation3 (prettyPrint := false) "liveP(" u ")" => Directory.ISA.placement (readings (mid(u))) (tables).livePairs
local notation3 (prettyPrint := false) "reported" => fun j : Fin D.entries => (shape j).header
  ((ar).cellBank+(cell (original j)).val*(ar).cellStride+
    (NativeDemands.destination N cell edgeID portID D original live gap (.inl j)).2)
  (siteBase N cell (cell (original j)) siteID aux ⟨original j,rfl⟩)

set_option maxRecDepth 8000
set_option maxHeartbeats 3500000

/-- Run the hardware opener on the allocated cable rectangle. The site, matching
claim, received row widths and packed slot are indexed by the original network's
native demand list. Its geometry frame is transported to the hardware rectangle. -/
theorem SharedWriters.candidate_control_tests_castCables (writer : SharedWriters f g src)
    (q : NativeAssignments.Routed (b:=(ar).b) (s:=(ar).s) owners)
    (symbols : SymbolFrame g (src anchor) (ar).header.blocks (ar).K (ar).h decl group)
    (handoff : OwnedHandoff f g src (ar) decl group template id count F)
    (receipt : ObservedOwned (ar) decl group F owners (f.receivedRows g group) q)
    (common : D.directory pp lp=ls) (shared : ∀ u,src u=readings (W(u)).sharedInput)
    (old : Fin (R+1) → Fin 81 → Word w) (pinned subtotal : ℕ)
    (literal : ∀ u,(site u).old = routingExtension (task.extension pinned (bf u).team subtotal (old u))
      D geoOrigin (ar).cables (ar).cells)
    (address : ∀ u,(site u).control=ctrl) (copyAt : ∀ u,(bf u).dst=broadcast)
    (net : ∀ u, Represents N cell aux siteID edgeAt portID fieldAt (x u)) (codes : ∀ c,((fieldAt).cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^geometryBits)
    (hk : lenBits≤geometryBits) (wordFit : geometryBits≤w) (positive : 0<(ar).cells)
    (liveWidth : ∀ j, bits (live j)=D.block)
    (img : ∀ u, Image fieldAt oldPtrs livePtrs (x u) geoOrigin (readings (before(u))))
    (placement : ∀ u,(pr).Image (readings (before(u))) D.entries (readings (mid(u))))
    (privateRoom : ∀ u,(pr).Fits w (readings (before(u))))
    (head : ∀ u, Header frame geoOrigin (ar).cables (ar).cells D.entries (readings (before(u))))
    (nativeW : ∀ u, Nonempty (SlottedWriter (ar) D (rawP(u)) (liveP(u)) (pins u) (H u).pub (mid(u)) next host key sizes))
    (scratch : next+7*D.candidates≤geoOrigin) (originFit : geoOrigin<2^w)
    (teams : D.teams≤2^w) (procs : D.processors≤2^w) (fieldFit : D.fields≤2^w) (lit : D.literal<2^w)
    (cells : (ar).cells≤2^w) (strideFit : (ar).cellStride≤2^w)
    (room : task.OpenRoom frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries (2^bankBits) w)
    (payload : ctrl ≤ task.p.bundlePayload) (rank : task.p.bundleInverse=task.p.bundlePayload+2^bankBits)
    (ctrlFit : ∀ i : Fin 37,task.controls i.val < 2^geometryBits)
    (boot : ∀ u, task.OpenFields u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites) D.entries
      (readings (before(u))))
    (keysFit : (ar).cells < 2^lenBits) (descFit : D.description < 2^geometryBits)
    (scanFit : 2^Nat.clog 2 D.entries*D.description < 2^geometryBits)
    (copies : ∀ i,(shape i).copies < 2^geometryBits)
    (strides : ∀ i,bottomStride ((shape i).fine+(shape i).incoming) (shape i).cap < 2^geometryBits)
    (capacity : ∀ c,suppliedSize N cell c+gap+Directory.DataSlabs.size (cell ∘ original) (fun _ => D.description) c ≤ (ar).cellStride)
    (controls : ∀ u (i : Fin 37),readings (before(u)) (ctrl+i.val)=task.controls i.val)
    (sorted : ∀ u (j : Fin (2^bankBits+2^bankBits)),readings (before(u)) (task.p.bundlePayload+j.val)=
      ParseBatchSort.value (fun v => (CellPacketGeometry.geometry (source (ar).cells bankBits headers)).eval (x u) (.inl (j,v))))
    (packing : ∀ v,load (cablePair ord (crossSrc N cell) (crossDst N cell) labels)
      (crossWidth N cell ∘ (ord).symm) v ≤ (ar).header.blocks*((ar).h*(ar).b)) :
    let prog := fun u : Fin (R+1) => task.openInputs u.val frame (tables).ends ctrl (tables).livePairs (D.teams*D.sites)
      D.entries bankBits (cell ∘ original) reported
    OpenSuffix.ControlFamily prog F.pub F.macros F.finalRegs F.output
      (NativeAssignments.RoutedPins N cell owners (packedSlotEmbedding N cell ord labels (ar).header.blocks ((ar).h*(ar).b) packing) q) ∧
    ∀ u,FrozenControlReadback task (prog u) u.val frame (F.pub u 0).val ctrl (tables).ends (tables).livePairs
      (D.teams*D.sites) D.entries (D.directory pp lp).length w (fun c => suppliedSize N cell c)
      (readings (W(u)).dataInput) (readings (F.output u)) := by
  subst ne
  exact writer.candidate_control_tests task N cell aux siteID edgeID portID fields x original live bounds shape valid
    raw hd bf site q symbols handoff receipt common shared old pinned subtotal literal address copyAt net codes
    fieldRoom hk wordFit positive liveWidth img placement privateRoom head nativeW scratch originFit teams procs
    fieldFit lit cells strideFit room payload rank ctrlFit boot keysFit descFit scanFit copies strides capacity
    controls sorted packing

end TeamContraction

end BorderVNP
end Computability
end OAI

end
