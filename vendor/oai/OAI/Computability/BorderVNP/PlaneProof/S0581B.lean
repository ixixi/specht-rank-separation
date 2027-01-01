module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0571
public import OAI.Computability.BorderVNP.PlaneProof.S0575
public import OAI.Computability.BorderVNP.PlaneProof.S0572B
public import OAI.Computability.BorderVNP.PlaneProof.S0567B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedPlacement

/-! # The directory, row capacity, and scalar IDs of the issued calendar task -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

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
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "issued" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation "cubeEntries" => BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width

/-- The physical directory and reserved table used by the issued program select
the frozen output address. Every original candidate row fits the arena, and
each cube table entry has its coordinate in the paid-plus-cube scalar table. -/
theorem SignedCalendarAt.frozenIssuedPlacement :
    (issued) = dir₁ ∧ (table₁).size = ceiling₁ ∧
    Allocation.dest ((initial₁).next+7*(issued).candidates) cap₁ (table₁).size (located₁).outputs w₁ =
      Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ ∧
    (dir₁).candidates ≤ (task₁).cube.maxRows ∧
    ∀ v : cubeEntries, (task₁).id v=(Fintype.equivFin (paid.Entry ⊕ cubeEntries) (Sum.inr v)).val := by
  have same := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have size := (located₁).raw.reserve_size ceiling₁ (located₁).raw_bound
  refine ⟨same,size,?_,?_,fun _ => rfl⟩
  · rw [same,size]
  · exact Nat.le_add_right (dir₁).candidates _

/-- The native report dimensions and the initial physical header use the
numbered parse table, the complete signed scalar set, and the current word. -/
theorem SignedCalendarAt.frozenIssuedReportFields :
    let task := task₁
    let par := pairedTableParameters (l+1) size₁
    let gadgets := Fintype.card (paid.Entry ⊕ cubeEntries)
    task.p.parameters=par ∧ task.p.report.gadgets=gadgets ∧ task.dim=par+gadgets ∧
      task.p.report.countWidth=w₁ ∧ (initial₁).header=JointHeader.PositiveFields.width cap₁ task.cube.n
        task.cube.header.d task.cube.header.cap task.cube.teams task.dim w₁ :=
  ⟨rfl,rfl,rfl,rfl,(cal.frozenLayout_fields chart reader chargeFit).1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFinishShape

/-! # The actual sort widths and published directories of the calendar gate table -/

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
set_option maxHeartbeats 4800000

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

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

/-- The two sort depths that fix the native output arity also define the
physical directories stored in the same public gate table. The descriptor
sort reserves its spare receiving cell and its original chunk list. -/
theorem SignedCalendarAt.locatedGateTable_finishShape (initial : StartupArena) :
    let cells := CoverScale.sites (Cube D) (EnrichedOuter.depth S ((d₁)+1) T₁)
    let cables := (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    let live := (R₁+1)*tiles
    let marked := BottomReports.BundleSort.markedDepth cells J₁
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables cells J₁ live
    let start := Retained.packetBase dest cables cells J₁ live 37
    ∃ wp wd chunks, t.outputs=signedGridOutputCount cables cells J₁ live 37 (Total wp wd)+(2^marked+2^marked) ∧
      t.directories=GeometryDirectories.published start wp wd (cells+1) chunks ctl (Total wp wd) marked ∧
      Total wp wd ≤ t.outputs := by
  intro cells cables live marked t dest ctl start
  refine ⟨_,_,_,rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedOwnedBanks

/-! # The protected words at any reached owned scanner of the deployed site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)

open SignedTaskArena Routing RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "geomOff" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "geom" => Allocation.stripe fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw)
    t (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "extra" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "payload" u => reader.packetAt (ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (extra u))
local notation3 (prettyPrint := false) "signedRaw" => rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d
  task.cube.header.cap

open Physical Scatter Scatter.Assignment TeamRows Diagonal.Layout DiagonalTallyPacketEmit

set_option maxHeartbeats 3400000
set_option maxRecDepth 8500

/-- On the reached owned scanner of an arbitrary joint preparation, recover
the original deployed reader and subtotal from this team's actual routed
writer and boot. Neither the independent local reports nor the value of
the completed contraction enter the input. -/
theorem ChosenReader.deployed_banks_on_original_owned
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) geom)
    (copiesFit : reader.packetBitCount ≤ r) (ceiling : (A₀).next < 2^rw) (hw : 0<rw)
    (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw) (secondary : (A₀).next ≤ task.cube.header.header)
    (endFits : task.endAddress rw query guesses reader.gates < 2^rw) :
    let T := deployed
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let off := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun u => (A₀).unitAddresses off (payload u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (payload u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ T.limit.val) →
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z})
      (B : (i : Fin (R+1)) → BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val i)
      (active : (i : Fin (R+1)) → (B i).start.Prefix task.id) (u : Fin (R+1))
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw), p.bits=observed L x.val fixed →
      BootedPinStart.ReturnedWriterReadback task B active u A₀ p dir fresh origin task.cube.cables task.cube.cells o
        (6+3*reader.gates+query) indexWidth := by
  intro T G off args frame loc ready pin x B active u p header
  have start := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endFits ready pin x u (B u)
  have seed := (start.2.2.2 p header).1
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw :=
    (observed_length L x.val fixed).symm.trans ((congrArg List.length header).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  have atFrame : (T.publicWords u 0).val=(A₀).frame := op.frameBase_word ((ordinary).publicWords u) fitsAll.1
  have ge : (A₀).next≤origin := by unfold Allocation.dest Allocation.temp; omega
  intro wire pp lp owner callBase stride history pins f g src anchor decl group owners template rows route
    histories symbols handoff receipt clock out trace endReg geo geometry slotGap placed allocated
    initialReg finalReg after es W₁ written source
  exact histories.banks_on_original_owned task B active u symbols handoff receipt A₀ p bounds.2.2.2.2.2.2
    bounds.2.2.2.2.2.1 rfl rfl atFrame size seed geometry (Nat.le_add_right ..) ge ((dir).directory pp lp)
    placed allocated W₁ written source secondary

end Diagonal

end BorderVNP
end Computability
end OAI

end
