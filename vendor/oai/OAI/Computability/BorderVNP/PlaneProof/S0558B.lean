module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0549
public import OAI.Computability.BorderVNP.PlaneProof.S0497B
public import OAI.Computability.BorderVNP.PlaneProof.S0550

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedReportProposals

/-! # The report proposal on a routed selection and all its receiving teams -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

/-- A routed source selection satisfying the endpoint tests, together with its
original report assignment on every team. -/
abbrev SourceReports.Proposals {R : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (source : SourceReports ar owners) :=
  (q : Subtype source.pins) × source.actual q.val

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ)

local notation3 (prettyPrint := false) "dataRows" =>
  routedSourceReports ar N cell owners slot label charts home bodies supplied wires
local notation3 (prettyPrint := false) "received(" z ")" =>
  routedReceivedRows ar owners label charts home bodies supplied wires z
local notation3 (prettyPrint := false) "pinned" =>
  {v : Routed (b:=ar.b) (s:=ar.s) owners // RoutedPins N cell owners slot v}
local notation3 (prettyPrint := false) "ownerRows" =>
  (v : pinned) × ((u : Fin (R+1)) → ReportAssignments ((received(v.val)).cells u))

/-- The original pinned selection and its issued reports are exactly the same
selection with the received assignments on each team's own cell list. -/
def routedReportProposals : (dataRows).Proposals ≃ ownerRows := Equiv.refl _

omit [Fintype P] in
/-- Restoring a receiver's proposal gives the original layout, cells and
assignment at the chosen team. -/
theorem routedReportProposals_key (z : ownerRows) (u : Fin (R+1)) :
    let before := (routedReportProposals ar N cell owners slot label charts home bodies supplied wires).symm z
    (⟨_,_,before.2 u⟩ : (l : ReportLayout) × (cs : List (ReportCell l)) × ReportAssignments cs) =
      ⟨charts u,(received(z.1.val)).cells u,z.2 u⟩ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenColumnsRealization

/-! # Realization on the signed task's installed site and its original mean packets -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing Packing.DeckGrid Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace GridHosts TeamContraction ProcessorSlots TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar BorderVNP.Epoch BorderVNP.Epoch.Round
open RoutingISA RoutingISA.Evaluator CompactMachine CellMacro.Generator ResiduePins ResidueIndex ResidueBox
open RoutingISA.Pins RoutingISA.Transmission GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates VPVNP.BurstRAM
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
attribute [local instance] portFintype
set_option maxRecDepth 7500
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K K₀ : Type} [Field K] [Field K₀] {paid : PaidIdentity K D m}
    {schedule : SiteSchedule paid} (cube : FixedCube K₀) (φ : K₀ →+* K)
    {extra E deg Q₀ A B j cut : ℕ} (scales : EpochScales schedule (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (E+1) deg Q₀ A B j)
    {R r k ec s copies T d header work pinWidth char : ℕ}
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {C : CommonField paid (φ ∘ cube.table) char k s ord}
    (chart : AdvisedBranch C) [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    (reader : ChosenReader chart (R+1) r (b.physical.word (k+1)) (b.physical.word (k+1)) (b.physical.word (k+1)) pinWidth)
    (plan : SeedPlan schedule (k+1) r d T copies header work)

local notation "wordSize" => b.physical.word (k+1)
local notation "alpha₀" => scales.α
local notation "rate₀" => ((scales.τ:ℝ)/5)
local notation "axes₀" => Fintype.card (Cube D)
local notation "bundles" => (fan schedule)^T
local notation "headerFactor" => header
local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) alpha₀ 32 64 r wordSize (k+1)
local notation3 (prettyPrint := false) "ell" => link rate₀ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 scales.α ((scales.τ:ℝ)/5) r (k+1) R (b.physical.word (k+1)) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
        (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
      (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (task : SignedTaskArena.Layout)
    (seedTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ((scales.τ:ℝ)/5) (R+1) (k+1)) (regs:=64) (w:=(b.physical.word (k+1))) (e:=ec) (width:=(b.physical.word (k+1))+1)
      (k:=k) (a:=setupWidth ((b.physical.word (k+1))+1) (k+1)+(prefixCapacity r 32 64 (b.physical.word (k+1)) (k+1)+1+freeWidth (cube.signedSiteProgram paid) scales.α 32 64 r (b.physical.word (k+1)) (k+1)))
      (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth))
      (Fintype.card (Cube D)) d gridOrder pos copies).Tables K) {σ : Type} [Fintype σ] (input : σ → Bool)
    (count : (fan schedule)^T*copies=R+1)

local notation "tiles" => GridHosts.tileCount axes₀ d
local notation "boxCap" => seedBoxCapacity (k+1) r axes₀ d (Fintype.card (Direction axes₀))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes₀ d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes₀ d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "reservedGap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "base₀" => StartupArena.next arena+reservedGap
local notation3 (prettyPrint := false) "origin₀" => Allocation.dest base₀ reserve (Table.size sourceTable) o field
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth wordSize (paid.Entry ⊕ (TableEntry cube.pred cube.b cube.h cube.copies cube.width)))
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "routeFields" => routingExtension (signedBudgetWords wordSize (exterior rate₀ r (k+1)))
  dir origin₀ task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "selectedPlace" u => reader.frozenTaskPlacement task arena u routeFields
local notation3 (prettyPrint := false) "pinnedFields" u => CubeHeaderInstall.pinFields (selectedPlace u).extension
  (Allocation.stop base₀ reserve (Table.size sourceTable) o field wordSize) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "offset₀" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeLen" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*wordSize) r
local notation3 (prettyPrint := false) "fields₀" u => Allocation.fields (pinnedFields u) base₀ reserve sourceTable.size o field offset₀ stripeLen
local notation3 (prettyPrint := false) "packets₀" => fun u : Fin (R+1) => reader.packetAt (ReaderPlacement.inArena arena
  (selectedPlace u).valuation (selectedPlace u).entry (selectedPlace u).totals (fields₀ u))
local notation3 (prettyPrint := false) "blank" => TimedProcessor.scaleData P lib marker geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 wordSize (k+1)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=wordSize) lib ((k+1)^25+1)


local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P blank geo.fits W pos sites edges ports copies bundles
  headerFactor L sourceTable task (exterior rate₀ r (k+1))
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (r:=r) (R:=R) (link:=ell) (regs:=64) (w:=wordSize)
  (e:=ec) (width:=wordSize+1) (k:=k) (a:=setupWidth (wordSize+1) (k+1)+(prefixCapacity r 32 64 wordSize (k+1)+1+freeLen))
  physical geo.fits indexWidth
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode ord
local notation3 (prettyPrint := false) "words" => (plan.execute G₀ gridOrder pos σ).choose.eval input
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports seedTable input
local notation3 (prettyPrint := false) "addresses" => fun u => (arena).unitAddresses adOff (packets₀ u)

/-- Supply actual live runs on the fixed original verifier. The reference contribution,
failed-exterior cancellation, all bounds, the ordered routed packet family, and its
block count are derived from the same deployed site and signed seed. -/
noncomputable def deployedRealizationOfRuns
    (length : LengthBudget b cut (k+1)) (room : ReaderTallyInputsAt cube b (k+1))
    (batch : r = stretch b.ρ (k+1)) (candidate : s = stretch b.σ (k+1)) (groups : R = b.physical.teamsPred (k+1))
    (depthEq : d+1 = CoverScale.initialDepth (Cube D) r (k+1)) (time : T = epochs scales.τ (k+1))
    (small : 1+initialMass (D:=D) (k+1) r d copies header ≤ TeamScales.width (k+1) (1/2:ℝ))
    (calibrated : plan.SignedLabelRows count ell (cube.pred+1) alpha₀ rate₀)
    (lit : (G₀).program.length+(TeamContraction.cutWidth (k+1)+
      (setupWidth (wordSize+1) (k+1)+(prefixCapacity r 32 64 wordSize (k+1)+1+freeLen))) = literal alpha₀ (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet alpha₀ (k+1)) (hp : (fieldSewParams G₀ axes₀ d).Valid)
    {cells : ℕ} (number : (Cube D → Deck (depth schedule (d+1) T+1)) ≃ Fin cells)
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets₀)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets₀)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets₀) :=
  let columns := reader.deployedFrozenColumns cube geo W pos sites edges ports copies bundles headerFactor L sourceTable task mode ok bad
  plan.realizationOfFrozenPacketRuns cube φ scales b ord chart reader physical P geo.fits deployed W pos tag sites edges ports
    seedTable input count length room batch candidate groups depthEq time small calibrated lit hd hp number task.p.privateGap
    addresses mac (fun j => (columns.2 j).1) (fun j ext => (columns.2 j).2 ext)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalInstalledTableHistories

/-! # Decoding with the original installed gate table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open Shortening Shortening.Adaptive Packing.Inherited
open BorderVNP.Epoch BorderVNP.Epoch.Round
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} [NeZero D] {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

local notation "axes" => Fintype.card (Epoch.Cube D)
variable {gridOrder : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D (Fintype.card (Epoch.Cube D)) d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin (Fintype.card (Epoch.Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    {T copies headerFactor Q : ℕ} {schedule : PackedHistoryCircuit.Normalized.SiteSchedule paid}
    (plan : PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan schedule (k+1) r d T copies headerFactor Q)
    (L : Routing.WireLayout (R+1) r link)
    {σ : Type} [Fintype σ] (x : σ → Bool)
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
  (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
variable (bottomTable : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec)
      (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
      fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fintype.card (Epoch.Cube D)) d gridOrder pos copies).Tables K)
    (wr : WidthRanges schedule (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ) (slots : ∀ j, Machine.Guess schedule (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    {reserve o field : ℕ} (fits : broadcastWidth (fan schedule) widths T ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ Packing.Inherited.FrozenTape.ProgramSchemas.outerPins schedule (d+1)
      (60*logWidth r (k+1)) (Boundary.seedFormat (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw)
        (e:=ec) (width:=rw+1) (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical
        fit ((pairedTableParameters (k+1) s+2)*pinWidth)) gridOrder pos copies) T) (Fin o × Fin field))
    (U deg : ℕ)
local notation3 (prettyPrint := false) "tag" => ParseTable.signedLiteralCode (s:=s) ord
local notation "tiles" => GridHosts.tileCount (Fintype.card (Epoch.Cube D)) d
local notation "bundles" => (fan schedule)^T
local notation "blockSize" => GridHosts.inputBlockWidth r (k+1) axes d
local notation "dB" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal link tiles blockSize (bundles*tiles) dB
local notation3 (prettyPrint := false) "ringHeader" => WorkWords.grouped (CoverScale.sites (Epoch.Cube D) (d+1)) (copies*blockSize)
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ gridOrder pos copies
local notation3 (prettyPrint := false) "input" => plan.frozenStart G₀ gridOrder pos σ
local notation3 (prettyPrint := false) "geo" => (plan.execute G₀ gridOrder pos σ).choose
local notation3 (prettyPrint := false) "seed" => plan.frozenLeaf G₀ gridOrder pos W tag sites edges ports bottomTable x
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "steps" => plan.compiled.tapeSteps fmt ringHeader key wr hm
local notation3 (prettyPrint := false) "hist" => compile steps T le_rfl (repeatLeaf (fan schedule) input T)
local notation3 (prettyPrint := false) "nativeOrder" => broadcastOrder (fan schedule) widths slots T
local notation3 (prettyPrint := false) "ceiling" => geometryGateCeiling U deg r (k+1)
local notation3 (prettyPrint := false) "nativeTable" => reservedGeometryTable hist nativeOrder fits emit x ceiling
variable (installed : Table (Fin reserve ⊕ Fin 0) o field)
local notation3 (prettyPrint := false) "table" => installed
local notation3 (prettyPrint := false) "code" => (M).nativeCode seed geo x rfl widths slots fits
variable (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)
local notation3 (prettyPrint := false) "gap" => 7*(Directory.Layout.candidates dir)
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "origin" => Allocation.dest fresh reserve (Table.size table) o field
local notation3 (prettyPrint := false) "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation3 (prettyPrint := false) "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) arena
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task arena u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size table) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation3 (prettyPrint := false) "first" => freeStartWith physical r 32 64 rw (k+1)

local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L table task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size table) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "exts" u => Allocation.fields (pinned u) fresh reserve (Table.size table) o field off ell
local notation3 (prettyPrint := false) "pack" u => reader.packetAt (ReaderPlacement.inArena arena
  (places u).valuation (places u).entry (places u).totals (exts u))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

set_option maxHeartbeats 3200000 in
/-- Transport the native decoder once through the equality of gate tables. The
returned histories, the site and every fitted packet then use the table as it
was originally installed in the boot sequence. -/
noncomputable def ChosenReader.installedSupportedPreparations
    (source : installed = nativeTable)
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (fixed : Routing.Block (R+1)) (hw : 0 < rw) :
    let T := held
    let G := SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
      (T.enrichedFree physical P (k+1) ec link) indexWidth
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ (ready : ∀ u, (args u).Fitted G u (pack u) (T.publicWords u) (adviceOffsetWith physical r 32 64 rw (k+1)))
      (B : (v : {ext // PositiveExterior G args pin rw ext}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin v.val u),
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id G T.publicWords T.registers pin L
        headerWidth codec args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B := by
  subst installed
  exact reader.deployedSupportedPreparations physical P S fit W pos sites edges ports plan L x bottomTable
    wr hm widths slots fits emit U deg task exteriorBudget gateFit headerWidth pin regions copiesFit wordFit
    endFits fixed hw

end Diagonal

end BorderVNP
end Computability
end OAI

end
