module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0571
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0542
public import OAI.Computability.BorderVNP.PlaneProof.S0549
public import OAI.Computability.BorderVNP.PlaneProof.S0558

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFrozenBoots

/-! # Boot all teams on the single deployed signed calendar -/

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

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical

/-- At the physical arena start every original team fits below the end of
the installed packet. The bound also holds for zero output columns. -/
private theorem next_lt_stop {area : StartupArena} {rows reserve gates o field w : ℕ}
    (fit : Allocation.stop (area.next+7*rows) reserve gates o field w < 2^w) : area.next < 2^w := by
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp at fit
  omega

private noncomputable def calendarBoot (fixed : Routing.Block (R₁+1)) :=
  let W := cal.frozenWitness
  let named := W.routedFine position
  let sites := (Fintype.equivFin named.Site).toEmbedding
  let edges := (Fintype.equivFin named.Edge).toEmbedding
  let ports := (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
  let P := (withStartup (signedBody (cube.cubeID paid))).program
  let blank := TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
  let room := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  let wire := layout₁
  let positive := room.2.2.1
  let room₁ := room.2.2.2.1
  let stop₁ := room.2.2.2.2.1
  PLift.up <| reader.deployedFrozenSites_boots (prog₁) P blank (geo₁).fits W position sites edges ports copies₁
    ((fan S)^T₁) header wire ((located₁).raw.reserve ceiling₁) (cal.frozenTask grid qpos position chart reader chargeFit)
    (TeamScales.exterior ξ₁ r₁ (l+1)) fixed
    room₁ room.2.1 (next_lt_stop stop₁) (show 0 < w₁ from grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos) wire.three positive
    (by have bounds := wire.fits fixed; omega)
    (fun _ => cal.frozen_unit_clock chart reader chargeFit)

/-- The real calendar deployment supplies one charged signed boot and its
full memory image for every shared positive exterior, private pin and team.
The gate table is the measured lowering including the sorted header banks. -/
theorem SignedCalendarAt.frozenSites_boots (fixed : Routing.Block (R₁+1)) :
    type_of% ((calendarBoot cal grid qpos position chart reader chargeFit fixed).down) :=
  (calendarBoot cal grid qpos position chart reader chargeFit fixed).down

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarBootChecks

/-! # Signed packet modes and boot clock on the frozen calendar deployment -/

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

attribute [local irreducible] UniversalMachine.programPrefix Nat.clog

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


local notation3 (prettyPrint := false) "eval₁" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "lib₁" => siteLibrary SparseExterior.driver
local notation3 (prettyPrint := false) "mark₁" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program

/-- Both reference-packet modes, the installed clock, and rejection of
malformed exteriors hold at every operand address of this chosen scale. -/
theorem SignedCalendarAt.frozenPacketPlacements
    (valuation entry totals : Fin (R₁+1) → ℕ) (extension : Fin (R₁+1) → Fin 81 → Word (w₁)) :
    let pack := fun u => reader.packetAt
      (ReaderPlacement.inArena initial₁ (valuation u) (entry u) (totals u) (extension u))
    AllocatedPacketModes eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketReady eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketRejects eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack := by
  let L := layout₁
  have linkEq : b.physical.link (l+1) = ℓ₁ := by
    have sizes := b.sizes (Nat.succ_pos l)
    rw [sizes.1]
    exact sizes.2.1
  let carried : Routing.WireLayout (R₁+1) (r₁) (b.physical.link (l+1)) :=
    ⟨L.three,L.width,L.header,fun edge => by rw [linkEq]; exact L.fits edge⟩
  exact cal.sites.choose_spec chart reader chargeFit carried (cal.frozenLayout_fields chart reader chargeFit).2.1
    valuation entry totals extension

/-- The actual installed packet startup is metered on the calendar's own
scale and header, for every subsequent literal and choice of addresses. -/
theorem SignedCalendarAt.frozenBootMeter :
    reader.FrozenBootMeter cube (geo₁) (layout₁) := by
  intro valuation entry totals ext site u
  exact (cal.frozenPacketPlacements chart reader chargeFit valuation entry totals ext).2.1.installedTicks site u

/-- A named physical edge on this attained layout. -/
def SignedCalendarAt.frozenRouteBlock : Routing.Block (R₁+1) :=
  let h := (layout₁).three
  ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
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

/-- The three signed packet checks on the actual valuation, entry, total,
pin and complete gate-stripe fields of the frozen site table. -/
theorem SignedCalendarAt.frozenPacketChecks :
    let pack := fun u : Fin (R₁+1) => packet₁ u
    AllocatedPacketModes eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketReady eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack ∧
    AllocatedPacketRejects eval₁ lib₁ mark₁ geo₁ (layout₁).header reader.packetBitCount pack :=
  cal.frozenPacketPlacements chart reader chargeFit (fun u => (placed₁ u).valuation) (fun u => (placed₁ u).entry)
    (fun u => (placed₁ u).totals) (fun u => fields₁ u)

/-- Every actual positive or rejecting site starts within its allotted
number of ticks, on the exact deployed literal and native pin frame. -/
theorem SignedCalendarAt.frozenPacketClock :
    let wire := wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    ∀ u : Fin (R₁+1), let ad := (initial₁).unitAddresses (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) (packet₁ u)
      packetUnitBudget ad.advice.count w₁ (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  intro wire u
  exact cal.frozenBootMeter chart reader chargeFit (fun v => (placed₁ v).valuation) (fun v => (placed₁ v).entry)
    (fun v => (placed₁ v).totals) (fun v => fields₁ v) selectedSites u

/-- The native reader's own three allocated word banks and full signed
profile extension satisfy the selected clock on the same deployed sites. -/
theorem SignedCalendarAt.frozenNativePacketClock :
    let task := selectedTask
    let wire := wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
    let raw := SignedTaskArena.rawAddress initial₁ task.cube.header.profile task.cube.n
      task.cube.header.d task.cube.header.cap
    let ext := fun u : Fin (R₁+1) => signedProfileExtension task (signedBudgetWords w₁ outside₁) directory₁
      origin₁ task.cube.cables task.cube.cells raw u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs
      w₁ ((initial₁).literal/4) stripe₁
    let par := pairedTableParameters (l+1) (size₁)
    let nodes := Fintype.card (Board.Physical par (budget₁+6) w₁ (paid.Entry ⊕
      _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
    let guesses := Fintype.card (Guess (Fin par) reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
    ∀ u : Fin (R₁+1),
      let ref := reader.nativePacket (task.valuation w₁) (task.entry w₁ nodes guesses reader.gates)
        (initial₁).ibase (initial₁).hbase task.tallyBits (ext u)
      let ad := (initial₁).unitAddresses (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) ref
      packetUnitBudget ad.advice.count w₁ (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  intro task wire raw ext par nodes guesses u
  exact cal.frozenBootMeter chart reader chargeFit (fun _ => task.valuation w₁)
    (fun _ => task.entry w₁ nodes guesses reader.gates) (fun _ => task.tallyBits) ext selectedSites u

private theorem startupBelowGeometry {next rows profile gates outputs field width : ℕ}
    (fit : Allocation.stop (next+7*rows) profile gates outputs field width < 2^width) : next < 2^width := by
  unfold Allocation.stop Allocation.packed Allocation.dense Allocation.dest Allocation.temp at fit
  omega

/-- Numerical hypotheses for the deployed issued executor and its decoder, on
their actual descriptor directory, geometry stripe, startup arena and header. -/
theorem SignedCalendarAt.frozenBootBounds :
    let first := freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
    let stripe := Allocation.stripe fresh₁ cap₁ (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
    JointRoom directory₁ first a₁ (signedBootStripe first) stripe ∧
      reader.packetBitCount ≤ r₁ ∧ (initial₁).next < 2^w₁ ∧ 0<w₁ ∧ 2<R₁+1 ∧ 0<(layout₁).header ∧
      (layout₁).header≤r₁*ℓ₁ ∧ Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁ < 2^w₁ := by
  have fits := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have capped : (layout₁).header≤r₁*ℓ₁ := by
    have h := (layout₁).fits (cal.frozenRouteBlock chart reader chargeFit)
    omega
  exact ⟨fits.2.2.2.1,fits.2.1,startupBelowGeometry fits.2.2.2.2.1,
    grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos,(layout₁).three,fits.2.2.1,capped,fits.2.2.2.2.1⟩

/-- The unit clock written with exactly the enriched wire used by the issued
executor, at its real team-specific header, destination and private pin spans. -/
theorem SignedCalendarAt.frozenSewnPacketClock :
    let wire := CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1) prog₁ (geo₁).fits
      ((selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁) pins₁
    ∀ u : Fin (R₁+1), let ad := (initial₁).unitAddresses (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) (packet₁ u)
      packetUnitBudget ad.advice.count w₁ (wire.transferFrame u ad.header ad.dst)
        (wire.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  have met := cal.frozenPacketClock grid qpos position chart reader chargeFit
  rw [wiringWith_enriched] at met
  exact met

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedPinnedFrames

/-! # Selecting one physical signed implementation for each admitted cube broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
/-- The native pin return and its public/macro inputs on a variable wire
allocation. The admitted wire reads the same public header as the decoder. -/
noncomputable abbrev pinnedBroadcastFrame (c : RawBroadcast ar) (wire : WireLayout (R+1) r link)
    (same : wire.header=L.header) :=
  let back := (HeaderExterior.changeLayout L wire same (p(c)).bits).symm
  let key := fun x : HeaderExterior wire (p(c)).bits => (headers).symm ⟨p(c),back x⟩
  let pins := fun x u => (U (key x) u).pins
    ((Equiv.arrowCongr (finCongr (pinWidth (key x) u).symm) (Equiv.refl Bool)) ((G.jointGuess ib hb sb).symm rawPin u))
  PreparationFrame G wire ar (decodedBroadcast ar c) (p(c)).bits live (fun x u => (U (key x) u).pub)
    (fun x u => CompactMachine.install gen n (U (key x) u).routines) (fun x u => (pins x u).val.2.1)
    (fun x u => (pins x u).val.2.2)

local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

/-- The wires, complete writer frames and observed builders of the very same
physical implementation, indexed by the parsed cube bits. -/
structure AdmittedPinnedFrames where
  /-- Header and relay lengths for this physical broadcast. -/
  wire : RawBroadcast ar → WireLayout (R+1) r link
  /-- All relay layouts use the original header length. -/
  extent : ∀ c, (wire c).header=L.header
  /-- The actual native preparation on each admitted declaration. -/
  frame : ∀ (c : CheckedBroadcast ar), allowed c.val → PF(c.val,wire c.val,extent c.val)
  /-- The installed per-exterior owner and report programs of that preparation. -/
  builder : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).Builders fixed id owners
  /-- Source rows and endpoint tests of the selected builder. -/
  source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frame c a).SourceAgreement fixed S (builder c a)
  /-- The selected inverse retains its actual routing and ownership scans. -/
  observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
    (frame c a).ObservedBuilders fixed id owners template entries (builder c a)

set_option maxHeartbeats 900000 in
/-- Choose each admitted frame together with its observed scanner inverse.
A malformed or over-capacity declaration only needs a wire with the parser's
header extent, since a prepared execution at those bits is impossible. -/
theorem admittedPinnedFrames_nonempty
    (real : ∀ c : CheckedBroadcast ar, allowed c.val →
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B) :
    Nonempty (AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      LocalRow.declarationInRange c → allowed c →
      ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B := by
    by_cases h : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen⟩ := real ⟨c,h.1⟩ h.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen⟩⟩
    · exact ⟨L,rfl,fun range admitted => (h ⟨range,admitted⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩⟩

set_option maxHeartbeats 1200000 in
/-- Select all eligible broadcasts together with any additional physical
readback of their actual frame and builder. The frame used by the weighted
inverse remains the one used for the native return and its terminating
clock at every raw word. -/
theorem admittedPinnedFrames_with
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) := by
  classical
  have selectWire (c : RawBroadcast ar) : ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header),
      ∀ (ok : LocalRow.declarationInRange c) (a : allowed c), ∃ (F : PF(c,wire,same)) (B : F.Builders fixed id owners),
        F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧ Q ⟨c,ok⟩ a wire same F B := by
    by_cases e : LocalRow.declarationInRange c ∧ allowed c
    · obtain ⟨wire,same,F,B,agree,seen,held⟩ := real ⟨c,e.1⟩ e.2
      exact ⟨wire,same,fun _ _ => ⟨F,B,agree,seen,held⟩⟩
    · exact ⟨L,rfl,fun ok a => (e ⟨ok,a⟩).elim⟩
  choose wire same build using selectWire
  choose F B agree seen held using fun (c : CheckedBroadcast ar) (a : allowed c.val) => build c.val c.property a
  exact ⟨⟨wire,same,F,B,agree,seen⟩,held⟩

local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 750000 in
/-- The actual joint prepared inputs at the fixed raw pin, profile and claim
are in bijection with the padded routed assignments and their private reports.
The scanner receipts of this very equivalence are retained by the candidate. -/
noncomputable def AdmittedPinnedFrames.preparations
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val) :
    (Σ c : RawBroadcast ar, runs(c)) ≃ Σ q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v},
      S.actual q.val :=
  routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin
    profile claim candidates.wire candidates.extent allowed checked honest candidates.frame candidates.builder candidates.source

end TeamContraction

end BorderVNP
end Computability
end OAI

end
