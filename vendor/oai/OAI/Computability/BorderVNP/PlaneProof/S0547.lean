module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0499B
public import OAI.Computability.BorderVNP.PlaneProof.S0355

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedOriginalPacket

/-! # The actual signed verifier body at its receiving team -/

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
the meaningful header and body bytes of the original verifier at the numeric
address in its emitted descriptor. This is a statement on the delivered
team history, prior to any private call or passing test. -/
theorem ChosenReader.deployedFrozenSites_originalBody (pin : Fin indexWidth → Bool) (wire : Exterior R r link → Bool)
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
    CellSparse.Packet.Source.Delivered (description:=desc) (readings (runs (owner (cell (host j)).val)).history.val.2.2)
      (sourceWord j) H₀ (factors j) := by
  have receipt := reader.frozenSignedData_reportReceipt physical P ordinary fit W pos sites edges ports copies bundles headerFactor
    (fun u => (places u).valuation) (fun u => (places u).entry) (fun u => (places u).totals)
    (fun u => pinned u) L t (signedBootStripe first) (fun _ => []) gap N cell state sid edgeID portID F x boxes idRow
    host live (A₀).frame origin task.cube.cellBank task.cube.cellStride ((k+1)^2) digits before placed
    pin wire lp owner runs ib hb sb represented codes sizeFit hostRows picture placement placeFit delivery room tailPos short
    totalPositions j address layout headerWidth bodyWidth b siteSlot body sidecar
  intro bit meaningful
  have actual := receipt bit
  rw [siteSlot,body,headerWidth,bodyWidth] at actual
  have bound : (CellSparse.Packet.Source.boxBody (factors j)).length ≤ bodyCap :=
    W.seedBody_room pos (ParseTable.signedLiteralCode ord) sites edges ports _ _ _
  simp only [CellSparse.Packet.Source.siteData,List.length_append,List.length_ofFn] at meaningful
  simpa only [CellSparse.Packet.Source.siteWithTally,ite_eq_left (by omega : bit.val<H₀+bodyCap)] using actual

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreFrozenDirectory

/-! # Comparing the actual grouped report directories across proposed claims -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open RoutingISA TypedTaskBuilder Evaluator.SignedPrep Packing.BundleDirectory
open scoped Classical

/-- The geometry retained by each one-copy site. Only its expanded uses are
assigned after the report directory is built. -/
structure SameBundleSource (a b : ReportBundle) : Prop where
  header : a.header=b.header
  factors : a.factors=b.factors
  positions : a.positions=b.positions

/-- Readable immutable columns at each global cell, allowing distinct physical
memories and row control layouts. -/
structure SameCellColumns (a b : CellControlRows.Layout) (m n : ℕ → ℕ) : Prop where
  count : a.cells=b.cells
  owned : ∀ c<a.cells, a.owner m c=a.team ↔ b.owner n c=b.team
  bank : ∀ c<a.cells, m (a.banks+2*c+1)=n (b.banks+2*c+1)
  supplied : ∀ c<a.cells, m (a.offsets+2*a.cables+c)=n (b.offsets+2*b.cables+c)
  privateWires : ∀ c<a.cells, m (a.live+2*a.ports+c)=n (b.live+2*b.ports+c)

private def frozenBundle (b : ReportBundle) := b.withTape (fun _ => false) 0

private def frozenCell {l : ReportLayout} (c : ReportCell l) : ReportCell l :=
  {c with counts := fun _ _ => false, bundles := c.bundles.map frozenBundle}

private theorem freeze_bundles (bs : List ReportBundle) (p : ℕ) :
    tapeBundles (fun _ => false) p bs=bs.map frozenBundle := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih => simp only [tapeBundles,List.map_cons,ih]; rfl

private theorem freeze_cells {l : ReportLayout} (cs : List (ReportCell l)) (p : ℕ) :
    tapeCells (fun _ => false) p cs=cs.map frozenCell := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => simp only [tapeCells,List.map_cons,ReportCell.withTape,freeze_bundles,ih]; rfl

private theorem frozen_source {a b : ReportBundle} (eq : SameBundleSource a b) : frozenBundle a=frozenBundle b := by
  obtain ⟨h,fs,ps,us⟩ := a
  obtain ⟨k,gs,qs,vs⟩ := b
  obtain ⟨rfl,rfl,rfl⟩ := eq
  rfl

private theorem frozen_groups {A B C E : ℕ} (h : Fin A → Fin C) (k : Fin B → Fin E)
    (f : Fin A → ReportBundle) (g : Fin B → ReportBundle) (size : A=B)
    (home : ∀ j, (h j).val=(k (Fin.cast size j)).val)
    (rows : ∀ j, SameBundleSource (f j) (g (Fin.cast size j))) :
    (groups h (fun j => (f j).header))=groups k (fun j => (g j).header) ∧
    ∀ c, ((sourceRows h c).map f).map frozenBundle=((sourceRows k c).map g).map frozenBundle := by
  subst B
  have indices (c : ℕ) : sourceRows h c=sourceRows k c := by simp only [sourceRows,home,Fin.cast_refl,id_eq]
  have head (j : Fin A) : (f j).header=(g j).header := (rows j).header
  have source (j : Fin A) : frozenBundle (f j)=frozenBundle (g j) := frozen_source (rows j)
  constructor
  · funext c
    simp only [groups,indices,head]
  · intro c
    simp only [indices,List.map_map,Function.comp_def,source]

private theorem SameCellColumns.before {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (c : ℕ) (bound : c≤a.cells) : a.before m c=b.before n c := by
  induction c with
  | zero => rfl
  | succ c ih =>
    simp only [TypedTaskBuilder.Layout.before,ih (by omega),cols.owned c (by omega)]

private theorem SameCellColumns.global {a b : CellControlRows.Layout} {m n : ℕ → ℕ} (cols : SameCellColumns a b m n)
    (i : ℕ) (valid : i<a.before m a.cells) : globalCell a.toLayout m i=globalCell b.toLayout n i := by
  let c := globalCell a.toLayout m i
  obtain ⟨inside,owned,ordinal⟩ := global_spec a.toLayout m valid
  have native := global_at b.toLayout n (c:=c) (inside.trans_eq cols.count) ((cols.owned c inside).mp owned)
  rw [← cols.before c inside.le,ordinal] at native
  exact native.symm

/-- The actual owner scan and stable bundle grouping on any two physical memories
give the same report inputs after clearing the sampled digits and uses. The first
bundle offset is derived from the stable grouping, independently of the guesses. -/
theorem directoryCells_same_reports {l k : ReportLayout} (d e : Packing.BundleDirectory.Layout)
    (a b : CellControlRows.Layout) (host : Fin d.bundles → Fin d.cells) (host' : Fin e.bundles → Fin e.cells)
    (f : Fin d.bundles → ReportBundle) (g : Fin e.bundles → ReportBundle) (m n : ℕ → ℕ)
    (x : ℕ → Fin l.gadgets → Fin l.countWidth → Bool) (y : ℕ → Fin k.gadgets → Fin k.countWidth → Bool)
    (layout : l=k) (cols : SameCellColumns a b m n) (size : d.bundles=e.bundles)
    (home : ∀ j,(host j).val=(host' (Fin.cast size j)).val)
    (source : ∀ j,SameBundleSource (f j) (g (Fin.cast size j))) :
    SameReportCells (directoryCells d a l host f m x) (directoryCells e b k host' g n y) := by
  subst k
  obtain ⟨groupsEq,bs⟩ := frozen_groups host host' f g size home source
  have length : a.before m a.cells=b.before n b.cells := (cols.before _ le_rfl).trans (congrArg (b.before n) cols.count)
  refine ⟨rfl,?_⟩
  change eraseReportBits _=eraseReportBits _
  simp only [eraseReportBits,freeze_cells,directoryCells,List.map_ofFn,Function.comp_def]
  apply List.ext_getElem
  · simpa only [List.length_ofFn] using length
  · intro i hi hj
    have bound : i<a.before m a.cells := by simpa only [List.length_ofFn] using hi
    let c := globalCell a.toLayout m i
    have fit : c<a.cells := (global_spec a.toLayout m bound).1
    simp only [List.getElem_ofFn,← cols.global i bound]
    change frozenCell (directoryCell d a l host f m x c)=frozenCell (directoryCell e b l host' g n y c)
    simp only [directoryCell,frozenCell,cols.bank c fit,cols.supplied c fit,cols.privateWires c fit,groupsEq,bs]

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedHostCoordinates

/-! # Identifying the registered pin state across equal native layouts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Packing PackedHistoryCircuit TeamContraction JointHeader ProcessorSlots
open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TeamSite
open CellMacro.Generator

/-- Transfer the original geometry header to the same physical memory in an equal layout. -/
theorem headerAtRegisteredMemory {w frame origin entries : ℕ} {ar br : SignedTaskArena.Layout}
    {mem seen : Memory w}
    (header : RoutingOutputs.Header frame origin ar.cube.cables ar.cube.cells entries (readings mem))
    (same : ar=br) (memory : seen=mem) :
    RoutingOutputs.Header frame origin br.cube.cables br.cube.cells entries (readings seen) := by
  cases same
  exact memory ▸ header

/-- The pin publication belongs to the same returned registers, memory and charged profile. -/
theorem pinAtRegisteredState {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs rr : Bank w} {pinMem mem seen : Memory w} {used cost consumed charged : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (same : task=br) (hr : rr=regs) (hm : seen=mem) (hp : consumed=used) (hc : charged=cost) :
    PublishedPin br dir N
      (cast (congrArg (fun ar : CubeArena.Layout => N.Site → Fin ar.cells) (congrArg SignedTaskArena.Layout.cube same)) cell)
      (cast (congrArg (fun ar : CubeArena.Layout => N.Edge ↪ Fin ar.cables) (congrArg SignedTaskArena.Layout.cube same)) edge)
      port original live a u slot packet origin gap f hdr fields pub mac v postPin pinMem rr seen consumed charged := by
  cases same
  exact hr ▸ hm ▸ hp ▸ hc ▸ pin

open Packing.RoutingOutputs RoutingISA.SignedTaskArena GeometryFrameEncoding
open VPVNP.VerifierNetwork

/-- The original placement passes certify both capacity and the actual memory at its return. -/
theorem publishedHostPlacement {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits}
    {cell : N.Site → Fin task.cube.cells} {edge : N.Edge ↪ Fin task.cube.cables} {port : P ↪ Fin p}
    {original : Fin dir.entries → N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {a : StartupArena} {u : Fin a.teams} {slot : ℕ} {packet : ReferencePacket w d} {origin gap : ℕ}
    {f : BroadcastFrame} {hdr : List Bool} {fields : Pins.ProcessorFields (a.operands u slot packet).layout}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {v : Fin g → Bool}
    {postPin regs : Bank w} {pinMem mem seen middle : Memory w} {used cost : ℕ} {br : SignedTaskArena.Layout}
    (pin : PublishedPin task dir N cell edge port original live a u slot packet origin gap f hdr fields pub mac v
      postPin pinMem regs mem used cost)
    (layout : task=br) (epoch : Returns epochPlacement pub mac postPin pinMem)
    (publication : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    (geometry : seen=mem) (middleEq : epoch.val.2.2=middle) :
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Fits w (readings seen) ∧
    (privateLayout a.frame origin br.cube.cables br.cube.cells dir.entries dir.description gap).Image
      (readings seen) dir.entries (readings middle) := by
  cases layout
  rw [geometry,←middleEq]
  have run := PublishedPin.actual_slotted task dir N cell edge port original live a u slot packet origin gap f hdr
    fields pub mac v postPin pinMem regs mem used cost pin epoch publication
  exact ⟨run.2.1,run.2.2.1⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublishedIntervalRows

/-! # Intervals on the actual signed cable addresses after the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Cube.NativeIntervals Cube.HostScatter TeamContraction.JointHeader LocalRow CubeHeaderInstall
open scoped Classical

variable {D s n d k b w : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : CubeArena.Layout) (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin a.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
    (F : Fields s a.cables n a.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<a.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (pub : Arg → Word w) (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin a.cables a.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin a.cables a.cells dir.entries
local notation3 (prettyPrint := false) "rawPlace" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "livePlace" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory rawPlace livePlace
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "il" => signedChooserLayout a head origin
local notation3 (prettyPrint := false) "sizes" => (fun i : Fin (list).length => list[i.val].width)

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 1200000 in
/-- An actual signed chooser and interval return yields the signed history's
fixed cable order, its true mean label and the common interval geometry.
The original post-chooser RAM is retained for subsequent owned reads. -/
theorem signed_published_interval_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir rawPlace livePlace pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls R X : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.n a.header.d a.header.cap}
    (room : PinnedRawInput (ar := a) (D := dir) (pp := rawPlace) (lp := livePlace) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (below : origin+3*a.cables≤a.header.header)
    {mac : TeamOpcode.Macros w 8} {r z : Bank w} {tr : List (TeamRAM.Event w)} {endMem : Memory w}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r (ISA.publish mid head base rows) tr z endMem) :
    let alphabet : 0<a.header.d := by have := room.alphabet; omega
    let labels := meanPackedLabel N cell recv sizes (List.finRange a.cells) a.n a.header.d alphabet
    ∃ memory : Memory w, (il).Image (readings memory) (il).count (readings endMem) ∧
      (il).Fits w (readings memory) ∧ (il).Fields (readings memory) ∧ CableColumns a head il (readings memory) ∧
      (∀ x<a.publicBase, readings endMem x=published x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin a.cables,
        (∀ e, row (NativeDemands.cableOrder N cell edgeID e)=edgeID e.val) ∧
        PhysicalRows N cell il (readings memory) (NativeDemands.cableOrder N cell edgeID) row
          Fin.valEmbedding labels (productCode a.n a.header.d a.alphabet rfl) := by
  intro alphabet labels
  obtain ⟨cables,slots,deliveries,number,count,ep,edges,data,aligned,model⟩ :=
    signed_published_cable_rows a dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds pub base origin gap before mid write img placed fit hdr scratch originFits
      teams procs fields literal cells stride
  let loc := chooserLayout geometry head (published (head+48)) (published (head+57)) (published (head+58))
  have fixed : loc=il := room.signed_chooser_layout origin cables slots
  have labs : loc.labels=a.publicBase := congrArg NativeIntervals.Layout.labels fixed
  have offsets : loc.ordinals=a.ordinalBase := congrArg NativeIntervals.Layout.ordinals fixed
  have letters : a.header.d^(a.n+1)=(geometry).labels := (congrArg NativeIntervals.Layout.alphabet fixed).symm
  have rowsEq := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have dataEnd : (geometry).deliveries+(geometry).deliveryCount*7≤loc.labels := by
    rw [deliveries,number,rowsEq,labs]
    have lower := a.writer_order.1
    exact write.rawEnd.trans (by omega)
  obtain ⟨memory,image,fits,headers,space,low,ord,row,rowEdges,physical⟩ :=
    HostScatter.chooser_columns (ar := a) N cell recv sizes room.labels run (finCongr count.symm) edges data.toEmbedding
      alphabet letters model dataEnd (by rw [cables]; exact write.rawStart.trans (by omega))
      (by rwa [cables,slots]) count slots.le labs offsets
  have ascending {m n : ℕ} (h : m=n) : (List.finRange n).map (finCongr h).symm=List.finRange m := by
    subst n
    simp
  have codes {m n : ℕ} (h : m=n) : (finCongr h).toEmbedding.trans Fin.valEmbedding=Fin.valEmbedding := by
    subst n
    rfl
  rw [ascending count.symm,codes count.symm] at physical
  let columns (l : NativeIntervals.Layout) := ∃ mem : Memory w, l.Image (readings mem) l.count (readings endMem) ∧
    l.Fits w (readings mem) ∧ l.Fields (readings mem) ∧ CableColumns a head l (readings mem) ∧
    (∀ x<a.publicBase, readings endMem x=published x) ∧
    ∃ (order : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (table : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e,(table (order e)).val=(edgeID e.val).val) ∧ ∀ h : a.header.d^(a.n+1)=l.alphabet,
        PhysicalRows N cell l (readings mem) order table Fin.valEmbedding labels (productCode a.n a.header.d l.alphabet h)
  have actual : columns loc := ⟨memory,image,fits,headers,space,low,ord,row,
    fun e => (congrArg Fin.val (rowEdges e)).trans (aligned e), fun _ => physical⟩
  obtain ⟨mem,img,fit,hdr,room',low',order,table,slots,rows'⟩ := (congrArg columns fixed).mp actual
  have exactRows : ∀ e, table (order e)=edgeID e.val := fun e => Fin.ext (slots e)
  obtain rfl := (NativeDemands.cableOrder_eq_of_aligned N cell edgeID order table exactRows).symm
  exact ⟨mem,img,fit,hdr,room',low',table,exactRows,rows' rfl⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
