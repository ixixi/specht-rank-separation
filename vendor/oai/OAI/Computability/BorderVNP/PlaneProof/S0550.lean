module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0542
public import OAI.Computability.BorderVNP.PlaneProof.S0524
public import OAI.Computability.BorderVNP.PlaneProof.S0537
public import OAI.Computability.BorderVNP.PlaneProof.S0543
public import OAI.Computability.BorderVNP.PlaneProof.S0536
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0530

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedSupportedHistories

/-! # Physical profile recognition on the deployed frozen sites -/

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
local notation3 (prettyPrint := false) "table" => reservedGeometryTable hist nativeOrder fits emit x ceiling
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
set_option maxRecDepth 8000 in
/-- A real bare pre-call return on the deployed signed site determines a unique
original public-history word before any of the shared transfer data are trusted. -/
theorem ChosenReader.deployed_bare_history
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) (u : Fin (R+1)) :
    let T := held
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ B : BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin wire.val u,
      B.start.Prefix task.id → ∃! v, (code v).val=p.profile := by
  intro T G args B prep
  let mac := TeamSiteEvents.macros (w:=rw) (siteLibrary SparseExterior.driver) (nativeClock (k+1))
  have check := reader.frozen_profile_positive_sites physical P ordinary fit (fun u => (places u).valuation)
    (fun u => (places u).entry) (fun u => (places u).totals) (fun u => pinned u) L plan G₀ gridOrder pos W tag
    sites edges ports bottomTable x wr hm widths slots fits emit dir ceiling (signedBootStripe first)
    (fun _ => []) strings p gateFit (p.bits_length.trans headerWidth.symm) wire u pin mac (T.registers u)
    regions copiesFit wordFit endFits
  exact check.1.mp (B.profileOfPrefix prep)

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
/-- Decode the chosen public history on the deployed signed site table. Its original verifier,
budget word, reserved gates and reader locations are those of this installation. The return
belongs to the supplied booted pin states for this particular live pin. -/
noncomputable def ChosenReader.deployedSupportedPreparations
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (fixed : Routing.Block (R+1)) (hw : 0 < rw) :
    let T := held
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    let args := fun u : Fin (R+1) => (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
    ∀ (ready : ∀ u, (args u).Fitted G u (pack u) (T.publicWords u) (adviceOffsetWith physical r 32 64 rw (k+1)))
      (B : (v : {ext // PositiveExterior G args pin rw ext}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin v.val u),
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id G T.publicWords T.registers pin L
        headerWidth codec args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B := by
  intro T G codec args ready B
  exact reader.frozenSupportedPreparations physical P ordinary fit (fun u => (places u).valuation)
    (fun u => (places u).entry) (fun u => (places u).totals) (fun u => pinned u) L plan G₀ gridOrder pos W
    tag sites edges ports bottomTable x wr hm widths slots fits emit dir ceiling (signedBootStripe first)
    (fun _ => []) strings SparseExterior.driver task.id gateFit headerWidth pin regions copiesFit wordFit endFits
    args fixed hw (fun _ => rfl) (fun u => (T.publicWords u 0).val) (fun u => (ready u).physical) B

local notation3 (prettyPrint := false) "args₀" => fun u : Fin (R+1) =>
  (arena).unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack u)
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((held).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "frame₀" u => (sewn).transferFrame u ((args₀) u).header ((args₀) u).dst

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8000 in
/-- For each live pin, construct the actual decoder on the very family of
booted executions obtained by running the deployed signed site table. The
same witnesses still carry their original word bounds and packet readback. -/
noncomputable def ChosenReader.deployedBootDecoder
    (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) st)
    (copiesFit : reader.packetBitCount ≤ r) (wordFit : field ≤ rw)
    (endFits : Allocation.stop fresh reserve ceiling o field rw < 2^rw)
    (memFit : (arena).next < 2^rw) (hw : 0 < rw) (three : 2 < R+1) (hdr : 0 < L.header) (cap : L.header ≤ r*link)
    (clock : ∀ u, packetUnitBudget ((args₀) u).advice.count rw (frame₀ u)
      ((sewn).pinLayout u ((args₀) u).ibase ((args₀) u).hbase ((args₀) u).starbase) ≤ S.limit.val) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      table task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let codec := (code).toEmbedding.trans (Function.Embedding.subtype _)
    ∀ pin : Fin indexWidth → Bool,
      BootedPinStart.PreparedHistoryDecoder SparseExterior.driver task.id sewn (held).publicWords (held).registers pin L
        headerWidth codec args₀ fixed hw (fun _ => rfl) (fun u => ((held).publicWords u 0).val)
        (fun u => ((chosen.1 u).1).physical) (chosen.2.choose pin) := by
  intro chosen codec pin
  exact reader.deployedSupportedPreparations physical P S fit W pos sites edges ports plan L x bottomTable wr hm widths
    slots fits emit U deg task exteriorBudget gateFit headerWidth pin regions copiesFit wordFit endFits fixed hw
    (fun u => (chosen.1 u).1) (chosen.2.choose pin)

set_option maxHeartbeats 3000000 in
/-- The actual deployed signed memory uses this one reserved public table. Its
valid words are exactly the codes of original packed histories, and its
private verifier still computes the indexed polynomial on every column. -/
theorem ChosenReader.deployedFrozenInstallation (gateFit : (geometryTable hist nativeOrder fits emit x).size ≤ ceiling) :
    (table).size = ceiling ∧
    (∀ raw : Fin reserve → Bool, GeometryOutput.validBit table (Sum.elim raw Fin.elim0)=true ↔
      ∃! q : (packHistory seed (M).epoch T).Index, (code q).val=raw) ∧
    (∀ q : (packHistory seed (M).epoch T).Index, nativeTableWords table (code q).val = fun i =>
      ParseBatchSort.value (fun j => emit.eval (Sum.elim (Sum.elim x (code q).val)
        (output steps T le_rfl (repeatLeaf (fan schedule) input T) x ((M).packBits seed T le_rfl q))) (i,j))) ∧
    ∀ (F Gadget : Type) [CommRing F] (values : Gadget → F) (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
      (wire : Exterior R r link → Bool),
      let installed := wiringWith physical P held indexWidth link (k+1) ec fit
      (∑ z : W.Hidden pos, (W.seedGrid pos).value
        (fun v b g => interpret values (W.seedTags pos z v b g)) (fun i _ => publicBits installed u pin wire i)) =
      MvPolynomial.map (Int.castRingHom F) (∑ inside : Wires.Edge r 64 rw ec (rw+1) → Bool,
        ∏ i, labelQuery (Fin.last k) (0 : ParseTable.State (Fin (k+1) × Bool) s) (installed.word pin wire inside u i)) := by
  refine ⟨(geometryTable hist nativeOrder fits emit x).reserve_size ceiling gateFit,?_,?_,?_⟩
  · exact plan.frozenProfile_valid G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · exact plan.frozenProfile_words G₀ gridOrder pos W tag sites edges ports bottomTable x wr hm widths slots fits emit ceiling
  · intro F Gadget _ values u pin wire
    exact reader.frozenSignedData_query physical P ordinary fit W pos sites edges ports copies bundles headerFactor
      (fun i => (places i).valuation) (fun i => (places i).entry) (fun i => (places i).totals) (fun i => pinned i)
      L table (signedBootStripe first) (fun _ => []) gap values u pin wire

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompletedColumnFiber

/-! # Actual ledger and lead-packet readback on the canonical inverse of the native fiber -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueIndex TeamContraction ProcessorSlots TeamContraction.JointHeader
open RoutingISA RoutingISA.Evaluator CellMacro.Generator BorderVNP.Cube
open scoped Classical BigOperators

variable {F : Type} [Field F] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity F D m}
    {aux : ι → F} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField G aux q k s ord} {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin exp : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)

local notation "pdim" => pairedTableParameters (k+1) s
local notation "Idx" => Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin pdim) (chart.pinRadius (R+1) r)

variable {axes box lanes sel sym n width : ℕ} {id : TableEntry axes box lanes sel sym → ℕ} {gen : Fragment IO}
    {X Hist : Type} [Fintype X] [Fintype Hist] {Route : Hist → Type} {Bank : Hist → Type}
    {Report : (i : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (q : Hist) → Route q → Type}
    (S : X → Fin (R+1) → PositiveTeam id gen n w)
    (J : ∀ x (p : (u : Fin (R+1)) → (S x u).Prefix),
      JoinedCells (fun u => (S x u).pub) (fun u => (S x u).postMemory) (fun u => (S x u).generated) p)
    (prep : JointBeforeCells S ≃ PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report)
    (banks : ∀ f : PreparedFields (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) Hist
      (Fin ((R+1)*(pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι))*width) → Bool) Route Report, (J (prep.symm f).1 (prep.symm f).2).Private ≃ Bank f.2.1)
    (rows : ∀ i z v, PreparedCellRows S J prep banks i z v)

variable {reserve groups cap : ℕ}
    (header : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → PositiveFields reserve axes groups cap (R+1) (pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)) width)
    (guard : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → (z : Hist) → Route z × Bank z → Prop)
    (sound : ∀ i z v rr c, let A := (rows i z v).candidate
      (A.joined rr c (A.candidate rr c).1).privateWeight (A.candidate rr c).2 ≠ 0 → guard i z v)
    (complete : ∀ i z v, guard i z v → ((rows i z v).candidate).Completion (header i z v))
    {Term : (Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) → Hist → Type}
    [∀ i z, Fintype (Term i z)]
    (decode : ∀ i z, {v : Route z × Bank z // guard i z v} ≃ Term i z)
    (assigned : ∀ i, (Σ z, Term i z) → Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) (G.Entry ⊕ ι) exp)

variable {time link inner length : ℕ} {Edge : Type}
    (W : Wiring R r time ((pairedTableParameters (k+1) s+2)*pin) link inner length Edge)
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000
set_option synthInstance.maxSize 4000
open scoped BigOperators Classical

/-- The canonical inverse inserts exactly the guarded source's private data.
Its forced report and claim words put the original numbered team and decoded
path tally in the returning native memory. -/
noncomputable def NativeColumnFiber.ofCompletedPackets (j : Idx)
    (packetAt : ∀ i z v (hv : guard i z v), reader.CompletedPacket W (rows i z v).candidate (complete i z v hv)
      i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j))
    (totals : ∀ i z v (hv : guard i z v) c,
      (∑ t,(complete i z v hv).rows t c) =
        ∑ t,DiagonalTallyRAM.tallyRow ((assigned i ⟨z,decode i z ⟨v,hv⟩⟩).numberScalars
          (Fintype.equivFin (G.Entry ⊕ ι))) t c) :
    NativeColumnFiber reader S J (fun i => Σ z, Term i z) assigned j := by
  apply NativeColumnFiber.ofPrepared reader S J prep banks rows header guard sound complete decode assigned j
  · intro i z v hv u
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact UncheckedCandidate.Completion.teamAt X H rr claim pass u (input.layout u) (input.arena u) (input.protectedWords u)
  · intro i z v hv
    let X := (rows i z v).candidate
    let H := complete i z v hv
    let rr := DiagonalTallyCellReports.canonicalReports X.assigned H.core
    let claim := PositiveFields.canonicalSubtotals width H.rows
    let input := packetAt i z v hv
    let term := assigned i ⟨z,decode i z ⟨v,hv⟩⟩
    have pass := ((X.completed H).pass_iff rr claim).mpr ⟨rfl,rfl⟩
    exact readerAtCompletedCandidate reader (input.layout 0) (input.arena 0) W X H rr claim pass input.parameters
      input.gadgets input.teams i ((boxPinCodec pdim reader.rankFits reader.boxFits).encode j) term
      (input.protectedWords 0) input.leadPacket (totals i z v hv)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedSourceCall

/-! # Issue the actual sparse dispatch from its returned logical inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine RoutingISA.SparseExterior DiagonalTallyCellReports
open scoped Classical

variable {D C ns ne np n d blocks b h K s T : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (bottom : Fin C → List Bundle) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (reports : NativeReports (R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw))

local notation3 "key" => (fun v => (cell v).val)
local notation3 "progs" => (fun v => (state v).program)
local notation3 "atRow" => R.assignedAt N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 "allRows" => R.assigned N cell siteID edgeID portID state owners slot ports owner bottom q raw
local notation3 (prettyPrint := false) "num" => (fun (u : Fin T) (i : Fin (R.cells u).length) => R.order ⟨u,i⟩)
local notation3 (prettyPrint := false) "supply" => pathSupply N cell edgeID portID owners slot ports q
local notation3 (prettyPrint := false) "reportAt" => (fun (u : Fin T) (i : Fin (R.cells u).length) =>
  (reports u).val.get (Fin.cast (((assignedRows_length (reports u)).trans (List.length_ofFn (f := atRow u))).symm) i))

variable {dim box lanes selectors symbols w order : ℕ} {id : TableEntry dim box lanes selectors symbols → ℕ}
    (S : Fin T → PositiveTeam id SparseExterior.driver order w) (p : ∀ u,(S u).Prefix)

/-- Package the complete native input before the core is guessed. The private
sidecar directory is the one emitted from the retained originals. -/
noncomputable def sourceCall (u : Fin T) (i : Fin (R.cells u).length) : CellInput :=
  let c := num u i
  let start := FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth
  FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
    (layout u).countWidth (List.ofFn (supply c)++(reportAt u i).bits)) (supplements start (bottom c))

/-- A genuine sparse publication with the physical field restored and the actual
selected immutable bindings produces the exact logical cell of this report. -/
theorem sourceCall_of_seen {Origin : Type} (u : Fin T) (i : Fin (R.cells u).length) (placed : CellPacket.Placed Origin)
    (extra : List CellSparse.Record) (field : SparseExterior.Field)
    (restored : field.values=List.ofFn (supply (num u i))++(reportAt u i).bits) :
    let c := num u i
    SparseExterior.logicalCell placed extra field=
      FinalCell.withWiring (FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
        (layout u).countWidth field.values) (supplements
          (FinalCell.countBase N key progs c.val+(layout u).gadgets*(layout u).countWidth) (bottom c)) →
    SparseExterior.logicalCell placed extra field=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i := by
  intro c actual
  rw [restored] at actual
  exact actual

/-- The native schedule has issued every field on the returned report. The
single supported prefix and its observed dispatcher are used before any
successful bank or selected report is assumed. -/
noncomputable def NativeCallInputs.ofSourceCall
    (published : ∀ u (i : Fin (R.cells u).length), ((S u).generated (p u)).cell (num u i).val=
      sourceCall R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports u i) :
    NativeCallInputs R N cell siteID edgeID portID state owners slot ports owner bottom q raw reports S p := by
  refine ⟨fun u => ((S u).generated (p u)).cell,fun _ => rfl,?_⟩
  intro u i
  rw [published u i]
  let c := num u i
  let a := atRow u i
  let ext := List.ofFn (supply c)++(reportAt u i).bits
  have initial : a.initial=(FinalCell.cellInput N key siteID edgeID portID owner progs c.val (layout u).gadgets
      (layout u).countWidth ext).directory := by
    rw [R.assignedAt_directory]
    simp only [ReceivedRows.countReports,c,Equiv.symm_apply_apply,FinalCell.cellInput]
  have cursor : a.privateWires+a.boundary.length=FinalCell.countBase N key progs c.val := by
    change FinalCell.privateBits N key progs c.val+(List.ofFn _).length=_
    rw [List.length_ofFn]
    rfl
  have extEq := R.assignedAt_boundary N cell siteID edgeID portID state owners slot ports owner bottom q raw u i
  change CellInput.mk (appendRows _ (supplements _ (bottom c))) _ ext=
    CellInput.mk (appendRows a.initial (supplements (a.privateWires+a.boundary.length+
      (layout u).gadgets*(layout u).countWidth) a.bundles)) _ (a.boundary++(reportAt u i).bits)
  rw [initial,cursor,extEq]
  rfl

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedIssuedFacts

/-! # The issued-source observations on the positive continuation's actual prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)


variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

/-- On the actual all-team pre-call tuple for any proposed report, the decoded
source index is that very proposal, after dropping the derived support proof. -/
theorem PreparedHistoryDecoder.issued_on_positive_prefix (f : Issued) :
    let s := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨s.1.val,s.1.property.1⟩,s.2⟩
    decoder.issuedEquiv routed z=f := by
  intro s z
  have pre := decoder.supported_bare_symm SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw
    size base fit B routed limit burst privateSize next f
  have original : z=(decode).symm f := pre
  change (decode) z=f
  rw [original,Equiv.apply_symm_apply]

/-- Keep a source-indexed certificate while reindexing authentic sparse tables
from the original routed prefix. The recovered evidence belongs to exactly the
same report and native source at which the private continuation will read. -/
noncomputable def PreparedHistoryDecoder.supportedIssuedFacts
    (Fact : Issued → (z : Bare) → Inputs(z) → Type*)
    (actual : ∀ f : Issued, Σ native : Inputs(front(f)), Fact f (front(f)) native)
    (f : Issued) :
    let data := fun (z : Bare) (s : Inputs(z)) => Fact (decoder.issuedEquiv routed z) z s
    let make : ∀ g : Issued, Σ n : Inputs(front(g)), data (front(g)) n := fun g =>
      ⟨(actual g).1,(congrArg (fun h => Fact h (front(g)) (actual g).1)
        ((decoder.issuedEquiv routed).apply_symm_apply g).symm).mp (actual g).2⟩
    let orig := (decoder.supported limit burst privateSize next Route Report routed).val.symm f
    let z : Bare := ⟨⟨orig.1.val,orig.1.property.1⟩,orig.2⟩
    let sampled := decoder.supportedIssuedSources routed data make orig.1 orig.2
    Fact f z sampled.1 := by
  intro data make orig z sampled
  exact (congrArg (fun g => Fact g z sampled.1)
    (decoder.issued_on_positive_prefix routed limit burst privateSize next f)).mp sampled.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
