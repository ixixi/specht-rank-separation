module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0565
public import OAI.Computability.BorderVNP.PlaneProof.S0538
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0484
public import OAI.Computability.BorderVNP.PlaneProof.S0529B
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0519

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPacketNumerals

/-! # Packet admission for the deployed calendar, original query and signed literal -/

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
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation "live₁" => (R₁+1)*tiles
local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

include grid in
/-- Both literal schema admissions use the calendar's selected query, exact
replica count, actual free directory and canonical paid factor numbers. -/
theorem SignedCalendarAt.frozenPacketInputs :
    SignedPacketInputBounds S (d₁+1) T₁ cells₁ live₁ short₁ w₁ (logWidth (r₁) (l+1)) E coeff hooks₁ fmt₁
      { dir₁ with sites := tiles, entries := J₁ } rfl num₁ := by
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  exact grid.packet_inputs φ q adv c charge factor coeff cal.output tape₁ literal grid.link_eq.symm order₁ position description

/-- The last cell-packet and original-bundle output of this particular
frozen table fits below the same word ceiling that its actual reader uses. -/
theorem SignedCalendarAt.frozenPacketAllocation :
    Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁ < 2^w₁ := by
  have stopped := ((located₁).startup chart reader chargeFit).2.2.2.2.2.1
  have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) (layout₁).header
  have headerEq := (cal.frozenLayout_fields chart reader chargeFit).1
  conv_rhs at arena => rw [headerEq,←grid.link_eq]
  have dirEq := (grid.template_directory (pins₁) (geo₁)).2
  let bound (A : StartupArena) (dir : Directory.Layout) :=
    Allocation.stop (A.next+7*dir.candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁ < 2^w₁
  exact (congrArg₂ bound arena dirEq).mpr stopped

local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local notation "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "size₂" "(" hs "," hf ")" => signedGridOutputCount cables₁ cells₁ J₁ live₁ 37
  (Total (tpl₁(hs,hf)).publicDepth (tpl₁(hs,hf)).chunkDepth)+(2^marked₁+2^marked₁)

include grid in
/-- Tags of every stored and every final row on this deployed calendar. -/
theorem SignedCalendarAt.frozenPacketTags :
    (∀ j, ((sources₁).tags j).length≤tagCap₁) ∧ (∀ j, ((last₁).tags j).length≤tagCap₁) := by
  have bound := cal.frozenPacketInputs grid position grid.sites_pos
  dsimp only at bound
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at bound
  exact ⟨bound.2.2.2.2.choose,bound.2.2.2.2.choose_spec.choose⟩

/-- The actual lowered arity, including both appended arrays, agrees with
the packet whose terminal directories and private rows are certified. -/
theorem SignedCalendarAt.frozenPacketOutputs
    (hs : ∀ j, ((sources₁).tags j).length≤tagCap₁) (hf : ∀ j, ((last₁).tags j).length≤tagCap₁) :
    (located₁).outputs = size₂(hs,hf) := by rfl


/-- At each history of the actual signed deployment, store the checked bounds
for the canonical public and opaque packet. The proof in `.down` supplies
all typed operands of the concrete native publication on this history. -/
noncomputable def SignedCalendarAt.frozenPacketOperandsFor
    (values : (seedBundle tape₁ axes (d₁) order₁ position copies₁).Tables F) :=
  let plan := cal.seed.choose
  let wr := cal.seed.choose_spec.choose
  let fit := cal.seed.choose_spec.choose_spec
  let witness := cal.frozenWitness
  let named := witness.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth tape₁))).toEmbedding
  let tag := ParseTable.signedLiteralCode (s:=size₁) ord
  let x := fun _ : Unit => false
  let before := plan.frozenLeaf tape₁ order₁ position witness tag sites edges ports values x
  let hw := (withStartup (signedBody (cube.cubeID paid))).program
  let data := cal.frozenSites grid qpos position chart reader chargeFit
  let actual := wiringWith prog₁ hw data (pins₁) (ℓ₁) (l+1) (ec₁) (geo₁).fits
  let inputs := cal.frozenPacketInputs grid position
  let shape := inputs grid.sites_pos
  let small := shape.2.1
  let labels := cal.frozenPacketTags grid position
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
  let widths := fun i => Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => short₁) i)
  let sourceBounds := grid.source_bounds
  let installed := (plan.frozen_leaf_installed tape₁ order₁ position witness tag sites edges ports values x).trans
    (SewnTape.native_grid_installed order₁ position prog₁ hw data (geo₁).fits)
  let certificate := grid.packetNumerals w₁ small.2.2.2.1
  let outputs := cal.frozenPacketOutputs grid qpos position chart reader chargeFit labels.1 labels.2
  let address := cal.frozenPacketAllocation grid qpos position chart reader chargeFit
  let fresh := (initial₁).next+7*(dir₁).candidates
  let origin := Allocation.dest fresh cap₁ ceiling₁ (located₁).outputs w₁
  fun hist : (packHistory before plan.compiled.machine.epoch T₁).Index =>
    PLift.up (plan.frozen_packet_operands tape₁ order₁ position witness tag sites edges ports values x wr hm
      (fun h i z => (RowTrace.seedNumber S (d₁+1) h i z).val) num₁ widths slots (plan.profile_order_fits widths slots)
      actual grid.count owners small.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells₁) small.2.2.2.2.1))
      grid.block_pos (grid.block_le.trans_eq grid.link_eq) sourceBounds.1 small.2.2.2.1 sourceBounds.2 fit.2.2.2.1
      hist dir₁ grid.sites_pos (by exact Fintype.card_pos (α := Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))
      (task₁).cube.cellBank (task₁).cube.cellStride (task₁).p.privateGap description hooks₁ w₁ labels.1 labels.2
      origin (header*logWidth (r₁) (l+1)) rfl rfl rfl inputs certificate installed fresh ceiling₁ marked₁
      (congrArg (fun o => Allocation.dest fresh cap₁ ceiling₁ o w₁) outputs.symm)
      (outputs ▸ address))

/-- Specialize the same calibrated deployment to the zero semantic seed tables. -/
noncomputable abbrev SignedCalendarAt.frozenPacketOperands :=
  cal.frozenPacketOperandsFor grid qpos position chart reader chargeFit (fun _ _ _ => 0)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarTaskRoom

/-! # Memory bounds on the installed signed task -/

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

local notation "par₁" => pairedTableParameters (l+1) (size₁)
local notation "cubeEntries" => _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "gadgets" => Fintype.card (paid.Entry ⊕ cubeEntries)
local notation "query₁" => Fintype.card (Board.Physical (par₁) (budget₁+6) w₁ (paid.Entry ⊕ cubeEntries))
local notation "guess₁" => Fintype.card (Guess (Fin (par₁)) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

/-- The field task and its three reader banks satisfy the actual startup
bounds on this frozen deployment, including the inverse-bank writes. -/
theorem SignedCalendarAt.frozenTask_room :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let raw := SignedTaskArena.rawAddress (initial₁) cap₁ cube.pred
      task.cube.header.d task.cube.header.cap
    task.ScalarRoom w₁ query₁ guess₁ reader.gates (addr*(r₁*(l+1)+1)^power) ∧
    task.endAddress w₁ query₁ guess₁ reader.gates < 2^w₁ ∧
    (initial₁).next ≤ task.cube.header.header ∧ raw+(R₁+1)*(par₁+gadgets)*w₁=(initial₁).ibase ∧
    (initial₁).frame+30 < 2^w₁ ∧ (initial₁).ibase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
    (initial₁).hbase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
    (initial₁).dense+(6+3*reader.gates+query₁)*w₁ ≤ task.tallyBits := by
  let chosen := located₁
  let L := cal.frozenLayout chart reader chargeFit
  have paidBits : GeometryAdviceRate.packetWords ceiling₁ cap₁ chosen.outputs w₁ * w₁ ≤
      r₁*TeamScales.width (l+1) (95/100:ℝ) := (Nat.le_add_left _ _).trans chosen.packet_bound
  have wordPos : 1 ≤ w₁ := grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos
  have ok := cal.task l rfl chart reader chargeFit description ceiling₁ chosen.outputs w₁ chosen.directories wordPos paidBits
  have arena := reader.frozenTask_startupArena (geo₁) (ℓ₁) L.header
  have headerEq := (cal.frozenLayout_fields chart reader chargeFit).1
  conv_rhs at arena => rw [headerEq,←grid.link_eq]
  have dirEq := (grid.template_directory (pins₁) (geo₁)).2
  let contract (initial : StartupArena) (directory : Directory.Layout) : Prop :=
    let task := b.frozenSignedTask cube (l+1) l (size₁) header initial directory cap₁ ceiling₁
      chosen.outputs w₁ chosen.directories
    let raw := SignedTaskArena.rawAddress initial cap₁ cube.pred task.cube.header.d task.cube.header.cap
    task.ScalarRoom w₁ query₁ guess₁ reader.gates (addr*(r₁*(l+1)+1)^power) ∧
      task.endAddress w₁ query₁ guess₁ reader.gates < 2^w₁ ∧
      initial.next ≤ task.cube.header.header ∧ raw+(R₁+1)*(par₁+gadgets)*w₁=initial.ibase ∧
      initial.frame+30 < 2^w₁ ∧ initial.ibase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
      initial.hbase+(par₁+2)*(budget₁+6) ≤ task.tallyBits ∧
      initial.dense+(6+3*reader.gates+query₁)*w₁ ≤ task.tallyBits
  exact (congrArg₂ contract arena dirEq).mpr ok

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarReportInventory

/-! # Original-bundle capacity of the deployed signed reader -/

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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "trueTask" => cal.frozenTask grid qpos position chart reader chargeFit

/-- The installed calendar task and the chosen source report use the same
cube arena, included scalar ID deck, signed allocation and all 37 controls. -/
theorem SignedCalendarAt.frozenTask_eq_selected :
    let V := CoverScale.sites (Epoch.Cube D) (d₁+1)
    let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
    let arenaBase := GeometryAdvice.Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁
      (located₁).outputs (w₁) (w₁)
    let arena := (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet scales.α (l+1))
      ((R₁+1)*exterior (ξ₁) (r₁) (l+1)) cells ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*V))
      (dir₁).candidates (R₁+1) (r₁) (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
    let params := SignedTaskArena.physicalParameters arena (located₁).directories (l+1) ((fan S)^T₁*V)
      (seedSiteCapacity (l+1) (r₁) axes (d₁)) (pairedTableParameters (l+1) (size₁))
      (Nat.clog 2 ((r₁)*(2*l+1)+1))
      (Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)) (w₁)
      (header*logWidth (r₁) (l+1)) (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁)
        (Fintype.card (Direction axes))))
    trueTask=SignedTaskArena.Layout.mk arena (cube.cubeID paid) params := by
  exact b.frozenSignedTask_eq_selected cube (size₁) header (initial₁) (dir₁) cap₁ ceiling₁ (located₁).outputs
    (w₁) (located₁).directories rfl rfl rfl grid.depth_eq rfl rfl rfl
      (Fintype.equivFin ((Epoch.Cube D) → Deck (EnrichedOuter.depth S (d₁+1) T₁+1)))

set_option maxHeartbeats 2000000 in
/-- The chosen site's actual task has room for the original report census at
each owner, each marked one-copy body, and the full expanded use sum. The
addresses and the transmitted use bits are the ones in the original roster. -/
theorem SignedCalendarAt.frozenReportInventory
    {bundles names countCases ce ca : ℕ}
    (original : Fin bundles ≃ Fin ((fan S)^T₁) × (Fin axes → Deck (d₁+2)))
    (code : PairedParameters l (size₁) ↪ ℕ)
    (siteID : (cal.frozenWitness.routedFine position).Site ↪ Fin names)
    (edgeID : (cal.frozenWitness.routedFine position).Edge ↪ Fin countCases)
    {np : ℕ} (portID : Fin (r₁) × Fin (publicWidth (tape₁)) ↪ Fin np)
    (channels : ((Fin axes → Deck (d₁+2)) × Direction axes) ↪ Fin ce)
    (groups : Fin tiles ↪ Fin ca) (slot base : Fin bundles → ℕ) (bank : Fin bundles → ℕ → Bool)
    {cells : ℕ} (owner : Fin bundles → Fin cells) :
    let source := fun i : Fin bundles => cal.frozenWitness.seedUseBundle position code siteID edgeID portID channels groups
      (original i).2 (slot i) (base i) (copies₁) (bank i)
    (∀ c : Fin cells, supplementWords ((Packing.BundleDirectory.sourceRows owner c.val).map source)≤(trueTask).p.report.supplementStride) ∧
    (∀ i,(source i).positions.length≤(trueTask).p.report.marked) ∧
    (∑ i,(source i).useCount)=(trueTask).p.report.uses := by
  exact b.frozenReportBundle_room cube cal.frozenWitness position original code siteID edgeID portID channels groups
    slot base bank (initial₁) (dir₁) header cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories rfl
    grid.depth_eq.symm rfl grid.count owner

end Diagonal

end BorderVNP
end Computability
end OAI

end
