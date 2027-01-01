module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0547
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0455

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedOriginalMarked

/-! # The complete original report at its routed and published addresses -/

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

set_option quotPrecheck false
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

local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "bodyCap" => BottomGridBank.bodyBudget capacity
local notation "off" => (A₀).literal/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "wired" => wiringWith physical P installed indexWidth link (k+1) ec fit
local notation3 (prettyPrint := false) "factors" => W.seedLiteralFactors pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles

open CellPacketGeometry.History.Native CellSparse.Packet Packing.Inherited Packing.CellAddresses
open Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.BottomReports DiagonalTallyCellReports

local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord)
  sites edges ports copies bundles H₀
local notation3 (prettyPrint := false) "routeSlot[" pp "," j "]" =>
  task.cube.cellBank+(pp j).1*task.cube.cellStride+(pp j).2

/-- The chosen receiving team reads each literal bit at the address assigned by
the returned routing run. The placement can come from any completed route. -/
theorem ChosenReader.deployedFrozenSites_receivedBits (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (bit : Fin desc) :
    readings (runs (owner (pp j).1)).history.val.2.2 (routeSlot[pp,j]+bit.val) =
      (strings j bit).toNat := by
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry
    (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
  let base := (ordinary).withOperands (reader.siteOperandsWith physical P ordinary place fit L.header)
  let packets := fun u : Fin (R+1) => reader.packetAt (place u)
  let geometryBits := fun _ : Fin (R+1) => GeometryAdvice.serialized
    (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw) t
      (fun i => (A₀).broadcastBase+1+Fin.val i))
  have heard := joint_private_received_with physical P base dir packets (signedBootStripe first) st
    (fun _ => []) geometryBits strings fit pin wire L pp lp owner task.cube.cellBank task.cube.cellStride
    runs ib hb sb delivery room rfl tailPos short totalPositions j bit
  exact (congrArg Fin.val heard).trans (Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2))))

local notation3 (prettyPrint := false) "template" => tapeTemplate (R:=R) (r:=r) (link:=link)
  (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=tail) physical fit indexWidth
local notation3 (prettyPrint := false) "channels" => (groupedGridRows template axes d gridOrder pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- The returned private bytes are exactly the staged grid verifier with its
actual ordered tally positions, including the padding and the full suffix. -/
theorem ChosenReader.deployedFrozenSites_routedMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw)
    (ib hb sb : Fin (R+1) → ℕ)
    (delivery : ReturnedDelivery wired pin wire L dir pp lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (layout : ReportLayout)
    (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (boxBase copyCount : ℕ) (bank : ℕ → Bool) :
    (W.seedUseBundle pos (ParseTable.signedLiteralCode ord) sites edges ports channels groups
      (gridOrder (finProdFinEquiv.symm j).2) (routeSlot[pp,j]) boxBase copyCount bank).delivered
        layout desc (readings (runs (owner (pp j).1)).history.val.2.2) := by
  intro bit
  rw [headerWidth, bodyWidth]
  exact reader.deployedFrozenSites_receivedBits physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget pin wire pp lp owner runs ib hb sb delivery room tailPos short
    totalPositions j bit


variable {siteCap edgeCap portCap levels keyWidth liveCount gx : ℕ} {Port X O : Type}
    [Fintype Port] [Fintype X] {pw : Port → ℕ}
    (N : Network D Port pw) (cell : N.Site → Fin task.cube.cells) (state : N.Site → Site)
    (sid : N.Site ↪ Fin siteCap) (edgeID : N.Edge ↪ Fin edgeCap) (portID : Port ↪ Fin portCap)
    (F : Fields siteCap edgeCap portCap task.cube.cells levels keyWidth rw X) (x : X → Bool)
    (boxes : Fin siteCap → List (Source.Box O)) (idRow : Fin (bundles*GridHosts.tileCount axes d) → Fin siteCap)
    (host : Fin (bundles*GridHosts.tileCount axes d) → N.Site) (live : Fin liveCount → Port)
    (digits : ℕ) (before placed : ℕ → ℕ)
local notation3 (prettyPrint := false) "pl" => RoutingOutputs.privateLayout (A₀).frame origin edgeCap task.cube.cells
  (bundles*tiles) desc ((k+1)^2)
local notation3 (prettyPrint := false) "sourceWord" j => ParseBatchSort.value (fun bit =>
  (SignedFields.frame F boxes idRow task.cube.cellBank task.cube.cellStride ((k+1)^2) desc gx digits).eval x (.inr j,bit))

/-- On the installed signed reader, every occupied report entry authenticates
the entire marked packet at the signed pointer emitted for its host. The
meaningful verifier body is available on the same physical history. -/
theorem ChosenReader.deployedFrozenSites_originalMarked (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
    (lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (runs : Fin (R+1) → TeamHistory rw) (ib hb sb : Fin (R+1) → ℕ)
    (represented : Represents N cell (fun v => (state v).size) sid edgeID portID F x)
    (codes : ∀ c, (F.cells c).val=c.val)
    (sizeFit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c<2^rw)
    (hostRows : ∀ j, idRow j = sid (host j))
    (picture : RoutingOutputs.Image F (sid ∘ host) (portID ∘ live) x origin before)
    (placement : (pl).Image before (bundles*tiles) placed) (placeFit : (pl).Fits rw before)
    (delivery : ReturnedDelivery wired pin wire L dir (Directory.ISA.placement placed (pl).raw) lp owner task.cube.cellBank task.cube.cellStride runs
      (fun u => Wiring.pinLayout wired u (ib u) (hb u) (sb u)))
    (room : JointRoom dir (freeStartWith physical r 32 64 rw (k+1)) a (signedBootStripe first) st)
    (tailPos : 0 < (dir).literal/2) (short : desc ≤ (dir).literal/2)
    (totalPositions : (bundles*tiles)*desc ≤ (R+1)*r*((dir).literal/2))
    (j : Fin (bundles*tiles))
    (address : CellPacketGeometry.History.opaquePointer (fun c => task.cube.cellBank+c*task.cube.cellStride) (fun c => before ((pl).supplied+c))
      ((pl).owner before) ((k+1)^2) desc j < 2^rw)
    (layout : ReportLayout) (headerWidth : layout.fieldWidth=H₀) (bodyWidth : layout.bodyCap=bodyCap)
    (b : ReportBundle) (siteSlot : b.header.siteSlot = sourceWord j)
    (body : b.factors = factors j)
    (sidecar : b.positions = W.seedPositions pos (ParseTable.signedLiteralCode ord) sites edges ports
      (gridOrder (finProdFinEquiv.symm j).2)) :
    b.delivered layout desc (readings (runs (owner (cell (host j)).val)).history.val.2.2) ∧
      CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  exact ⟨receipt, reader.deployedFrozenSites_originalBody physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget N cell state sid edgeID portID F x boxes idRow host live digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room
    tailPos short totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedFrozenReportRows

/-! # Signed report inputs for alternative claims on one physical geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator DiagonalTallyCellReports ReportDirectory Evaluator Packing Packing.BottomReports RoutingOutputs
open Evaluator.SignedPrep DiagonalTallyAllocation
open scoped Classical

variable (t : Layout) {frame origin ports bundles R b w : ℕ} (team : Fin (R+1))
    (axis : Fin (t.cube.n+1)) (owner : Fin bundles → Fin t.cube.cells)
local notation "table" => bases origin t.cube.cables t.cube.cells bundles
local notation "control" => controlsBase origin t.cube.cables t.cube.cells bundles ports
local notation "rows" => t.controlRows team.val frame (Bases.ends table) control (Bases.livePairs table) ports
local notation "dir" => t.bundleLayout frame control bundles
local notation "report" => reportLayout t.before t.after frame control t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "room" => t.OpenRoom frame (Bases.ends table) control (Bases.livePairs table) ports bundles (2^b) w
local notation3 (prettyPrint := false) "open₀" f => t.openInputs team.val frame (Bases.ends table) control (Bases.livePairs table) ports bundles b owner (fun j => (f j).header)
local notation "middle" => (fun (f : Fin bundles → ReportBundle) (m : ℕ → ℕ) => grouped dir owner f (OpenSuffix.hostImage frame m))

/-- The entry, owned return and stable grouping recover the team number and
both widths of each cell from the original geometry, while its bank pointer
is the explicit affine address of the physical receiving cell. -/
theorem Layout.signedReportColumns (f : Fin bundles → ReportBundle) (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ f) t.cube t.before frame returned) (space : room)
    (c : Fin t.cube.cells) :
    (rows).owner (middle f returned) c.val=(t.cube.receivingOwner frame axis R input c.val).val ∧
    (middle f returned) ((rows).banks+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride ∧
    (middle f returned) ((rows).offsets+2*(rows).cables+c.val)=initial ((table).ends+2*t.cube.cables+c.val) ∧
    (middle f returned) ((rows).live+2*(rows).ports+c.val)=initial ((table).livePairs+2*ports+c.val) := by
  obtain ⟨owned,bank,sup⟩ := t.open_report_sources owner (fun j => (f j).header) place space axis entry keep
    (space.routing_width_end rfl) c.val c.isLt
  refine ⟨owned,bank,sup,?_⟩
  let a := (table).livePairs+2*ports+c.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hc := c.isLt
    dsimp only [a,controlsBase] at *
    omega
  exact (t.open_bundle_low (team:=team.val) (b:=b) owner (fun j => (f j).header) place a
    (stop.trans_le t.open_table_order.1)).trans
    (keep.geometry space.liveLow a (by dsimp only [a]; omega) stop)

variable (header : Fin bundles → Packing.BottomReports.BundleHeader)
    (body original : Fin bundles → List CellSparse.Factor)
local notation3 (prettyPrint := false) "payload" src => fun j => physicalBundle (header j) (body j) (original j) (src j)

/-- Each guess and shared subtotal claim may give the teams different
private banks. The common selected lengths, labels and original widths force
the same native row order, IDs, factors and use positions on every return. -/
theorem Layout.same_signed_report_rows (left right : Fin bundles → ℕ → Bool)
    (p₁ a₁ wr₁ out₁ p₂ a₂ wr₂ out₂ : ℕ → ℕ)
    (entry₁ : NativeEntry t.cube frame control axis R p₁ a₁ wr₁)
    (entry₂ : NativeEntry t.cube frame control axis R p₂ a₂ wr₂)
    (keep₁ : CubeAllocation.HostRetention t.cube frame a₁ wr₁ out₁)
    (keep₂ : CubeAllocation.HostRetention t.cube frame a₂ wr₂ out₂)
    (place₁ : OpenSuffix.Placement (open₀ (payload left)) t.cube t.before frame out₁)
    (place₂ : OpenSuffix.Placement (open₀ (payload right)) t.cube t.before frame out₂)
    (space : room) (positive : 0<t.cube.header.d)
    (lengths : Sym2 (Fin t.cube.header.d) → Fin (t.cube.n+1) → ℕ)
    (stored₁ : CubeLengths.StoredRows p₁ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (stored₂ : CubeLengths.StoredRows p₂ (t.cube.header.header+13+t.cube.header.entries) lengths)
    (measures : ∀ c<t.cube.cells, p₁ (t.cube.publicBase+c)=p₂ (t.cube.publicBase+c) ∧
      p₁ (t.cube.demands+c)=p₂ (t.cube.demands+c))
    (widths : ∀ c : Fin t.cube.cells, a₁ ((table).ends+2*t.cube.cables+c.val)=a₂ ((table).ends+2*t.cube.cables+c.val) ∧
      a₁ ((table).livePairs+2*ports+c.val)=a₂ ((table).livePairs+2*ports+c.val))
    (x y : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload left) (middle (payload left) out₁) x)
      (directoryCells dir rows report owner (payload right) (middle (payload right) out₂) y) := by
  have owned := (common_owners t.cube frame axis R positive lengths stored₁ stored₂ measures).2.2
  have col₁ := t.signedReportColumns team axis owner (payload left) p₁ a₁ wr₁ out₁ entry₁ keep₁ place₁ space
  have col₂ := t.signedReportColumns team axis owner (payload right) p₂ a₂ wr₂ out₂ entry₂ keep₂ place₂ space
  refine directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload left) (payload right)
    (middle (payload left) out₁) (middle (payload right) out₂) x y rfl ?_ rfl (fun _ => rfl)
    (fun _ => ⟨rfl,rfl,rfl⟩)
  refine ⟨rfl,?_,?_,?_,?_⟩
  · intro c hc
    have lhs := (col₁ ⟨c,hc⟩).1
    have rhs := (col₂ ⟨c,hc⟩).1
    rw [lhs,rhs,owned c hc]
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.1.trans (col₂ ⟨c,hc⟩).2.1.symm
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.1.trans ((widths ⟨c,hc⟩).1.trans (col₂ ⟨c,hc⟩).2.2.1.symm)
  · intro c hc
    exact (col₁ ⟨c,hc⟩).2.2.2.trans ((widths ⟨c,hc⟩).2.trans (col₂ ⟨c,hc⟩).2.2.2.symm)


/-- The fixed source rows used by the exterior decoder contain the original
headers, factors and use positions even on paths with arbitrary proposed
report bits. The source list is defined directly on the mathematical cells. -/
theorem Layout.signedReport_sourceCells (src : Fin bundles → ℕ → Bool)
    (input initial written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame control axis R input initial written)
    (keep : CubeAllocation.HostRetention t.cube frame initial written returned)
    (place : OpenSuffix.Placement (open₀ (payload src)) t.cube t.before frame returned)
    (space : room) (who supply privateWidth : ℕ → ℕ)
    (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (widths : ∀ c : Fin t.cube.cells, initial ((table).ends+2*t.cube.cables+c.val)=supply c.val ∧
      initial ((table).livePairs+2*ports+c.val)=privateWidth c.val)
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report owner (payload src) (middle (payload src) returned) digits)
      (sourceCells report owner (payload (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth (fun _ _ _ => false)) := by
  let empty : Fin bundles → ℕ → Bool := fun _ _ => false
  let zero : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool := fun _ _ _ => false
  have col := t.signedReportColumns team axis owner (payload empty) input initial written returned entry keep place space
  have unfilled := directoryCells_sourceCells report dir rows owner (payload empty) (middle (payload empty) returned)
    rfl who (fun c => t.cube.cellBank+c*t.cube.cellStride) supply privateWidth zero (fun c hc =>
      let i : Fin t.cube.cells := ⟨c,hc⟩
      ⟨(col i).1.trans (chosen i),(col i).2.1,(col i).2.2.1.trans (widths i).1,(col i).2.2.2.trans (widths i).2⟩)
  have same := directoryCells_same_reports (l := report) (k := report) dir dir rows rows owner owner (payload src) (payload empty)
    (middle (payload src) returned) (middle (payload empty) returned) digits zero rfl
    ⟨rfl,fun _ _ => Iff.rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩ rfl (fun _ => rfl) (fun _ => ⟨rfl,rfl,rfl⟩)
  rw [unfilled] at same
  exact same

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end
