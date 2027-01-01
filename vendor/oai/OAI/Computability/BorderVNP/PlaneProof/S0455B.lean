module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0446B
public import OAI.Computability.BorderVNP.PlaneProof.S0445
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0373
public import OAI.Computability.BorderVNP.PlaneProof.S0449
public import OAI.Computability.BorderVNP.PlaneProof.S0421
public import OAI.Computability.BorderVNP.PlaneProof.S0408
public import OAI.Computability.BorderVNP.PlaneProof.S0410B
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0399Part05
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0316

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportDirectoryAllocation

/-! # Allocating the true compact owner rows of the native report directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open DiagonalTallyAllocation RoutingISA TypedTaskBuilder Packing.BundleDirectory

/-- The address column produced by the receiving-bank installer is indexed by the
same global cell number used by the compact owner scan. -/
theorem writtenBankAddresses (banks : CellBanks.Layout) (rows : CellControlRows.Layout) (raw : ℕ → ℕ)
    (C : ℕ) (base : rows.banks=banks.dest) (cells : C ≤ banks.cells) (c : Fin C) :
    banks.written raw banks.cells (rows.banks+2*c.val+1)=banks.bank c.val := by
  rw [base]
  exact (banks.written_at raw (c.isLt.trans_le cells)).2

/-- The actual six-word owner directory, including its original supplied-width
column and stable bottom rows, meets all persistent report allocation bounds. -/
theorem allocation_le (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (physical : d.cells ≤ banks.cells) (bankCells : banks.cells ≤ pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor := by
  intro l mem
  let cs := directoryCells d rows l owner source mem counts
  let team (i : Fin d.cells) := rows.owner mem i.val
  have len : cs.length=rows.before mem rows.cells := List.length_ofFn
  let e := (finCongr len).trans ((ownedOrder rows.toLayout mem).symm.trans
    (Equiv.subtypeEquiv (p := fun c : Fin rows.cells => rows.owner mem c.val=rows.team)
      (q := fun c : Fin d.cells => team c=rows.team) (finCongr bind.cells) (fun _ => Iff.rfl)))
  have cell (i : Fin cs.length) :
      cs[i]=directoryCell d rows l owner source mem counts (e i).val.val := by
    have hi : i.val < rows.before mem rows.cells := len ▸ i.isLt
    change (directoryCells d rows l owner source mem counts)[i.val] = _
    simp only [directoryCells,List.getElem_ofFn,globalCell,dite_eq_left hi]
    rfl
  have low (a : ℕ) (ha : a<pre.start) : mem a=raw a := by
    have rl : pre.start ≤ pre.ranges := by
      simp only [BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
        BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]
      omega
    have ol : pre.ranges ≤ pre.bundleTable := Nat.le_add_right ..
    exact d.image_outside _ _ _ _ (Or.inl (ha.trans_le (rl.trans bind.ranges.ge)))
      (Or.inl (ha.trans_le (rl.trans (ol.trans bind.output.ge))))
  apply ReportAllocation.of_sourceRows_le pre post banks frame control h H body zeroAddr cs owner team
    rows.team e source (fun i => congrArg ReportCell.number (cell i))
    (fun i => congrArg ReportCell.bundles (cell i)) physical bankCells postCells frameBefore bankBefore preBefore
    _ supp bundleLimit marks copies
  intro c hc
  obtain ⟨j,hj,rfl⟩ := List.mem_iff_getElem.mp hc
  let i : Fin cs.length := ⟨j,hj⟩
  change cs[i].external=banks.bank cs[i].number ∧ cs[i].supplied+cs[i].tailWidth ≤ banks.stride
  rw [cell i]
  let n := (e i).val
  have hn := n.isLt
  have bank := low (rows.banks+2*n.val+1) (by omega)
  have offset := low (rows.offsets+2*rows.cables+n.val) (by omega)
  exact ⟨bank.trans (bankWords n),by
    change mem (rows.offsets+2*rows.cables+n.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner n.val).map source)) ≤ banks.stride
    rw [offset]
    exact receiveRoom n⟩

/-- The equal-capacity report directory is a specialization of the physical allocation. -/
theorem allocation (pre : BeforeTasks) (post : AfterTasks) (banks : CellBanks.Layout)
    (d : Packing.BundleDirectory.Layout) (rows : CellControlRows.Layout)
    (frame control h H body zeroAddr : ℕ)
    (bind : Bindings pre d rows (reportLayout pre post frame control h H body zeroAddr))
    (owner : Fin d.bundles → Fin d.cells) (source : Fin d.bundles → ReportBundle)
    (raw : ℕ → ℕ) (counts : ℕ → Fin post.bound.gadgets → Fin post.bound.countWidth → Bool)
    (bankCells : banks.cells=pre.bound.cells) (postCells : post.bound.cells=pre.bound.cells)
    (frameBefore : frame+96 ≤ banks.bankStart) (bankBefore : banks.bankStart+banks.cells*banks.stride ≤ pre.start)
    (preBefore : pre.limit ≤ post.start) (bankTable : rows.banks+2*d.cells ≤ pre.start)
    (offsetTable : rows.offsets+2*rows.cables+d.cells ≤ pre.start)
    (bankWords : ∀ c : Fin d.cells, raw (rows.banks+2*c.val+1)=banks.bank c.val)
    (receiveRoom : ∀ c : Fin d.cells, raw (rows.offsets+2*rows.cables+c.val)+
      (post.bound.gadgets*post.bound.countWidth+weightedCopies ((sourceRows owner c.val).map source)) ≤ banks.stride)
    (supp : ∀ c : Fin d.cells, supplementWords ((sourceRows owner c.val).map source) ≤ pre.bound.supplementStride)
    (bundleLimit : d.bundles ≤ post.bound.bundles) (marks : ∀ r, (source r).positions.length ≤ post.bound.marked)
    (copies : (∑ r, (source r).useCount) ≤ post.bound.uses) :
    let l := reportLayout pre post frame control h H body zeroAddr
    let mem := grouped d owner source raw
    ReportAllocation pre post banks l (directoryCells d rows l owner source mem counts) post.reportCursor :=
  allocation_le pre post banks d rows frame control h H body zeroAddr bind owner source raw counts
    (bankCells ▸ bind.cellLimit) bankCells.le postCells frameBefore bankBefore preBefore bankTable offsetTable
    bankWords receiveRoom supp bundleLimit marks copies

end DiagonalTallyCellReports.ReportDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenMeasuredFixed

/-! # Running the same selected shortening-node frame at its fixed public row capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.Stage

open Cover Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Packing Packing.Inherited Packing.InheritedHook Packing.InheritedBank Packing.DirectoryCircuit
open Epoch Epoch.Round CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m k d d' sites n np C pbits kbits bbits C₀ db₀ kb₀ w : ℕ} [NeZero D]
variable {I P K Bin : Type} [Fintype I] [Fintype P] [Fintype Bin] [Field K] {bits : P → ℕ}
variable {child : Fin k → PlacedPack D P bits K I d} (s : Stage m Bin d' child) (e : PaidIdentity K D m)
variable (q : s.Index e) (data : ∀ i, RecordData (child i).pack.layout)
variable {σ R B : Type*} [Fintype σ] [Fintype R] [Fintype B] (S : FrozenTape.Schema R B)
private abbrev NamedSeed (I Bin : Type) (d' : ℕ) := (I → Deck (d'+1)) × Bin
variable {rows : ℕ} (cap : s.rowCount = rows)
local notation3 "orig" => s.slot.trans (finCongr cap).toEmbedding
variable (pop : PublicPopulation.Pins (Fin rows) σ bbits w) (col : Columns σ rows D w)
variable (code : NamedSeed I Bin d' ↪ Fin (2^bbits)) (seed : NamedSeed I Bin d' ≃ Fin n)
variable (oldSite : (raw child).layout.Site ↪ Fin sites) (portID : Fin k × P ↪ Fin np)
variable (dummy : Fin (edgeCapacity e rows n) → SiteShape e (densePack (raw child) (s.slot.trans (finCongr cap).toEmbedding)) (NamedSeed I Bin d'))
variable (oldF : Fields sites rows np C₀ db₀ kb₀ w σ)
variable (F : Fields (siteCapacity e sites n) (edgeCapacity e rows n) np C pbits kbits w σ)
variable (literal : Bool → σ) (counts : Frame σ (NamedSeed I Bin d' × Option (Fin e.count) × Fin w))
variable (cut : Frame σ ((Fin rows × Band D) × CutCircuit.Result × Fin w))
variable (carried : Frame σ (FrozenTape.Pins R B pbits)) (work extent : Fin sites → Fin w → σ)
variable (ports : Fin np → Bool) (occupied : Fin (edgeCapacity e rows n) → σ)
variable (states : (raw child).layout.Site → Site) (name : NamedSeed I Bin d' → ℕ) (position : e.Entry → ℕ)
local notation3 "sID" => siteRows e s.input oldSite seed.toEmbedding
local notation3 (prettyPrint := false) "eID" => (outputRows e s.input s.label s.perm s.orient (0,false) q
  (CutCircuit.denseRows (raw child).layout s.slot) seed.toEmbedding).trans
    (finCongr (congrArg (fun t => edgeCapacity e t n) cap)).toEmbedding
local notation3 "L" => (s.result e q).pack.layout
local notation3 "key" => (sID).trans (F.sites.trans Fin.valEmbedding)
local notation3 (prettyPrint := false) "slices" => (fun v => Layer.orderedCuts s.input (CutCircuit.denseRows (raw child).layout s.slot)
  portID v e s.label s.perm name s.orient (0,false) q eID)

set_option maxHeartbeats 2100000 in
set_option backward.isDefEq.respectTransparency false in
/-- The full immutable tape image is obtained from the selected ready table, the
old and saved endpoint pins, and the independently verified child records.
The geometric measurement bounds each population and the row-count pass bounds
every physical tile, including unused ordinal slots. -/
theorem frozen_node_fixed (hm : 0 < m) (radius : ℝ) (hk : 0 < k) {ν u v : ℝ} (measure : s.Measurements hk radius ν u v)
    (x : σ → Bool) (lit : ∀ b,x (literal b) = b)
    (ready : Ready e pop col code seed (raw child) s.bin s.positive oldSite orig dummy x)
    (cuts : ComputesCuts (m := m) pop code s.perm cut)
    (oldEnds : Views.EndpointData (raw child).layout oldF oldSite orig portID x)
    (ends : Views.EndpointData L F sID eID portID x) (enabled : ∀ r,x (occupied r) = true ↔ r ∈ Set.range eID)
    (hist : ∀ a i,value (fun j => counts.eval x (a,i,j)) = i.elim (s.matched a) (q a).val)
    (previous : S.Section (carried.eval x) key (FrozenTape.carriedRows e s.input states))
    (hw : ∀ v,value (x ∘ work (oldSite v)) = (states v).work)
    (he : ∀ v,value (x ∘ extent (oldSite v)) = (states v).size)
    (hin : ∀ v,(states v).incoming = incoming (raw child).layout v)
    (paid : ∀ v,(states v).work ≤ (data v.1).payload v.2) (hp : ∀ r,ports r = true ↔ r ∈ Set.range portID)
    {factor T M U : ℕ} (cert : s.RecordFactor e factor) (hT : 0 < T)
    (childCap : ∀ i,RecordsWithin (child i) (data i) true T)
    (recordsFit : loadMultiplier e*factor*k*T ≤ M)
    (binsFit : (measured_population_cap (I := I) (B := Bin) e radius).choose*(factor*k*T) ≤ U)
    (room : HookTape.sourceRoom e (0,false) M U < 2^w) :
    (FrozenTape.Node.schema e (0,false) (A := NamedSeed I Bin d') S rows np w).Image
      ((FrozenTape.Node.frame e (0,false) hm seed.toEmbedding carried oldF (Views.literalFields F literal) cut counts
        work extent col.occupied ports occupied).eval x) key
      (roundSites e s.input s.label s.perm s.orient (0,false) q name position sID eID portID states slices) := by
  cases cap
  exact s.frozen_node e q data S pop col code seed oldSite portID dummy oldF F literal counts cut carried work
    extent ports occupied states name position hm radius hk measure x lit ready cuts oldEnds ends enabled hist
    previous hw he hin paid hp cert hT childCap recordsFit binsFit room

end PackedHistoryCircuit.Normalized.Stage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkInner

/-! # Executing the complete inner work-width compiler on its actual outer history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.StaticRows Packing Packing.Inherited Packing.Inherited.WorkWords InheritedBank
open SourcePath.NamedRun Packing.PhysicalEpochs
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2100000
set_option maxRecDepth 3000

variable {D m np : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {start T t w : ℕ} {budget V E cap : ℕ → ℕ}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

local notation3 (prettyPrint := false) "child" => OuterWidthPins S start shape w t
local notation3 (prettyPrint := false) "slots" => 1+3*Fintype.card (Option (allowedMoves (Cube D) S.budget) × Fin (hopCount S.budget S.radius))
variable (header : WorkWords.Ports np) (port : Port (fan S) P t ↪ Fin np)
variable (seedNum : ∀ i : Fin S.rounds, ((Cube D → Deck (S.level (offset S start t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
variable (number : e.Entry → ℕ)
variable (hv : V 0 = ((shape t).subdivide ⌈S.budget/S.radius⌉₊).sites) (fit0 : V 0 ≤ 2^w)
variable (rect : ∀ i : Fin S.rounds, V (i.val+1) = siteCapacity e (S.fanIn*V i.val)
    (Fintype.card (Shortening.PublicDenseReceipt.Seed (S.source.pattern i).bins (S.level (offset S start t) (i.val+1)))))
variable (fits : ∀ i : Fin S.rounds, V (i.val+1) ≤ 2^w)
variable (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
variable (old : ∀ i, Site.Programs (c i).val.pack.layout)
variable (y : Fin (fan S) → OuterWidthPins S start shape w t → Bool)
variable (bound : ℕ → ℕ) (B : ℕ)

local notation3 (prettyPrint := false) "rows" => A.program.privateSiteRows port seedNum
local notation3 (prettyPrint := false) "pre" => A.widthPre hv header fit0
local notation3 (prettyPrint := false) "steps" => A.program.widthSteps header rect fits
local notation3 (prettyPrint := false) "run" => A.epoch.run c
local notation3 (prettyPrint := false) "inputBits" => Function.uncurry y

/-- The subdivision and every selected arithmetic node compute the complete named root
state, both permanent site words and the port directory of the same private history. -/
theorem widthInner_read
    (baseWidths : (PortTable.mk np port header).Widths (width bits (fan S) t) w)
    (childRead : ∀ i, WidthReads (c i).val (old i) (y i))
    (portReads : ∀ i, header.Reads (c i).val.pack.layout (c i).val.rows.site port)
    (childCap : ∀ i, SiteCap (c i).val.route (old i).bankFields true B)
    (baseBound : 1040*(slots)*B ≤ bound 0) (leafFit : 1040*(slots)*B < 2^w)
    (positive : ∀ i : Fin S.rounds, 0 < bound i.val)
    (growth : ∀ i : Fin S.rounds, loadMultiplier e*(S.source.pattern i).record*S.fanIn*bound i.val ≤ bound (i.val+1))
    (word : ∀ i : Fin S.rounds, 2*bound (i.val+1) < 2^w)
    (q : A.epoch.F.Hist (run).flat) :
    WidthRead header port bound S.rounds ((A.returned c).run.root q) (A.rootPrivate rows c old number q)
      (A.widthRoot pre steps c q inputBits) := by
  let pr := A.epoch.installedPrivatePrograms rows c old
  let read := WidthRead (k := S.fanIn) (bits := width bits (fan S) t) (src := S.source) (keep := fun _ _ => True) (last := S.last)
    (high := S.high (offset S start t)) (cap := cap) (V := V) (E := E) (w := w) (Extra := fun _ => Unit)
    header port bound
  have hl (i : Fin (fan S)) : read 0 ((run).flat i) (pr i) (fun j => (pre).eval inputBits (i,j)) := by
    constructor
    · exact A.widthPre_assigned hv header fit0 y c (fun a => (childRead a).geometry) i
    · exact fun b => A.widthPre_covers hv fit0 y rows c old header (fun a => (childRead a).geometry)
        (fun a => (childRead a).covers true) portReads baseWidths.fit
        (A.widthPre_room rows c old childCap leafFit) i b
    · exact A.widthPre_ports rows c header portReads i
    · have hcap := A.epoch.installedPrivatePrograms_bank_within rows c old true B childCap i
      exact fun tile => (hcap tile).trans baseBound
  exact A.epoch.F.private_flat_output A.program.saveNames rows number (A.program.program.codec A.program.fits)
    steps read (fun i states hist prior assigned previous => A.program.widthSteps_read header port rect fits
      seedNum number bound baseWidths positive growth word i states hist prior assigned previous)
    (run).flat pr ((pre).eval inputBits) hl q

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedWorkSignedSewnRoom

/-! # Final address space of the signed sewn site programs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited Inherited.WorkWords PhysicalEpochs CellAddresses
open BorderVNP.Epoch.Round
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)
    {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
    (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)

local notation "state" => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" => Pack.layout (flattenPack T (EnrichedOuter.State.pack state))
local notation "sewn" => enrichedSewnLayout G axes gridDepth order position count M bottom installed q
local notation "adapt" => enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q

/-- The signed adaptation stages the whole old program before the new cable and port bits. -/
theorem enrichedSewn_bank_size (old : Site.Programs network) (v : (sewn).Site) :
    (adapt old v).program.size = (old v).program.size + incoming sewn v := rfl

/-- The canonical wires, staged programs and supplied port bits in any region are
bounded by fifteen copies of the expanded records in the same pre-sewing region. -/
theorem enrichedSewn_region_capacity {C : Type} (old : Site.Programs network) (cell : (network).Site → C) (c : C) :
    guessedSize sewn cell c + siteSize sewn cell c (fun v => (adapt old v).program.size) + suppliedSize sewn cell c ≤
      15 * localRecords network true old.bankFields.prior old.bankFields.payload (fun v => cell v = c) := by
  let data : RecordData (state).pack.layout := ⟨old.bankFields.prior, old.bankFields.payload⟩
  let test := fun v => cell v = c
  have stage := staged_sewn_le sewn data.prior data.payload cell c (fun v => (old v).program.size)
  have retained := program_sizes_le network old test
  have grouped := enrichedSewn_records G axes gridDepth order position count M bottom installed hp.block hp.small q true data test
  change localRecords sewn true data.prior data.payload test ≤ 7 * localRecords network true data.prior data.payload test at grouped
  change testedWidth (fun v => (old v).program.size) test ≤ localRecords network true data.prior data.payload test at retained
  exact stage.trans ((Nat.add_le_add retained (Nat.mul_le_mul_left 2 grouped)).trans_eq (by ring))

variable (rows : ∀ j hj, (M j hj).F.SiteRows) (number : e.Entry → ℕ) (base : Site.Programs bottom.val.pack.layout)
local notation3 (prettyPrint := false) "prior" => M.terminalPrivatePrograms rows number bottom base q
local notation3 (prettyPrint := false) "result" => adapt prior

/-- Every coded terminal tile holds at most fifteen times the propagated bottom
budget, and this also bounds each adapted signed site's complete extent. -/
theorem enrichedSewn_address_capacity {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    let cap := 15 * (S.publicProgramFactor^T * B)
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c ≤ cap) ∧ ∀ v, (result v).program.size ≤ cap := by
  intro cell cap
  have raw := M.terminalPrivatePrograms_bankCap rows number bottom base true B baseCap q
  have cellCap (c : C) : localRecords network true (prior).bankFields.prior (prior).bankFields.payload
      (fun v => cell v = c) ≤ S.publicProgramFactor^T * B := by
    have eq : (fun v : (network).Site => cell v = c) =
        (fun v => reduceMove (depth S start T) ((state).route.origin v) = code.symm c) := by
      funext v
      exact propext code.eq_symm_apply.symm
    have charge := congrArg (localRecords network true (prior).bankFields.prior (prior).bankFields.payload) eq
    exact charge.le.trans ((Nat.le_add_left _ 1).trans (raw (code.symm c)))
  have cells (c : C) := (enrichedSewn_region_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    (prior) cell c).trans (Nat.mul_le_mul_left 15 (cellCap c))
  exact ⟨cells, fun v => (size_le_owner sewn cell (fun u => (result u).program.size) v).trans (cells (cell v))⟩

/-- At a word width accommodating the propagated bound, every signed bank and
every individual staging extent has a representable address. -/
theorem enrichedSewn_address_room {C : Type} (code : (Epoch.Cube D → Deck (depth S start T+1)) ≃ C)
    (B w₀ : ℕ) (baseCap : SiteCap bottom.val.route base.bankFields true B)
    (fits : 15 * (S.publicProgramFactor^T * B) < 2^w₀) :
    let cell := fun v => code (reduceMove (depth S start T) ((state).route.origin v))
    (∀ c, guessedSize sewn cell c + siteSize sewn cell c (fun v => (result v).program.size) +
      suppliedSize sewn cell c < 2^w₀) ∧ ∀ v, (result v).program.size < 2^w₀ := by
  intro cell
  have cap := enrichedSewn_address_capacity G axes gridDepth order position count M bottom installed oldPort hp q
    rows number base code B baseCap
  exact ⟨fun c => (cap.1 c).trans_lt fits, fun v => (cap.2 v).trans_lt fits⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryPhysicalRanks

/-! # Exclusive ends of physical descriptor sections in the native history packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open Packing.Inherited.FrozenTape VPVNP.VerifierNetwork ParseBatchSort CellSparse Packet LiveWords

variable {a C cap k w d t q : ℕ} {R B U V E Orig σ : Type}
variable [Fintype R] [Fintype B] [Fintype U] [Fintype V] [Fintype E] [Fintype σ]
variable (F : Feeds σ R B U V E a d t k w) (S : Schema R B) (L : Schema U V)
    (boxes : Fin a → List (Source.Box Orig)) (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ u, (L.tags u).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E))
    (hd : d≤q) (ht : t≤q) (room : a<2^q) (key : C<2^k)
    (hs : ∀ r, S.width r≤w) (hl : ∀ u, L.width u≤w)
    (baseOwner : Fin (roster a S L).length → Fin (C+1)) (pointer : Orig → (template S L boxes sh lh priv rep).Fields)
    (pad : (roster a S L).length<2^q) (dest H : ℕ) (x : σ → Bool) (mem : ℕ → ℕ)
local notation3 (prettyPrint := false) "T₀" => template S L boxes sh lh priv rep
local notation3 (prettyPrint := false) "emit" => F.ordered S L boxes sh lh priv rep hd ht room key hs hl baseOwner pointer pad dest H

set_option maxHeartbeats 800000 in
/-- Every rank word of the *second* physical sort identifies a real
descriptor position. In particular the last, exclusive rank of a real
cell's operand sequence is strictly below the next reserved native array. -/
theorem Feeds.descriptor_room (wide : 2^(T₀).chunkDepth≤2^w) (upper : ℕ)
    (gap : descriptorBank dest (T₀).publicDepth+2^(T₀).chunkDepth ≤ upper)
    (read : ∀ i : Fin (Total (T₀).publicDepth (T₀).chunkDepth), mem (dest+i.val) =
      value (fun j => (emit).eval x (.inl (i,j)))) :
    ∀ i : Fin (2^(T₀).chunkDepth), let base := descriptorBank dest (T₀).publicDepth
      mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth ∧
      base+mem (base+(2^(T₀).chunkDepth+i.val)) < upper := by
  let up := source (cap := cap) S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w)
    hd ht room key hs hl
  let anchors₀ := anchors S L (access : Access R B U V E (Bundle R B U V E a d t k w) a d t k w) hd ht room
  have output (i : Fin (Total (T₀).publicDepth (T₀).chunkDepth)) : mem (dest+i.val)=value (fun j =>
      ((T₀).orderedFrame up anchors₀ baseOwner pointer pad dest H).eval (F.frame.eval x) (.inl (i,j))) :=
    (read i).trans (congrArg value (funext fun j => F.ordered_eval S L boxes sh lh priv rep hd ht room key hs hl
      baseOwner pointer pad dest H x (.inl (i,j))))
  obtain ⟨π,rank⟩ := descriptorInverse_of_output _ _ (F.frame.eval x) dest mem wide output
  intro i base
  have got : mem (base+(2^(T₀).chunkDepth+i.val)) < 2^(T₀).chunkDepth := by
    rw [← Nat.add_assoc]
    exact (rank i).trans_lt (π.symm i).isLt
  exact ⟨got,(Nat.add_lt_add_left got base).trans_le gap⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCommonDemands

/-! # The native compact directory depends only on the actually placed private and live words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- The same injected private entries and live ports, with the same cell assignment
and widths, give one ordered directory on all physical processor memories. -/
theorem BankPlacement.directory_eq {d : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {A : Type*} [Fintype A] {C : ℕ} {cell : A → Fin C} {id : A ↪ ℕ} {width : A → ℕ}
    (left : BankPlacement d pp lp A cell id width) (right : BankPlacement d pp' lp' A cell id width)
    (keys : ∀ k, left.key k=right.key k) (bound : d.DestinationBounds) : d.directory pp lp = d.directory pp' lp' := by
  apply d.directory_congr_keys pp lp pp' lp' bound
  intro k
  rw [left.entry,right.entry,keys]

end Packing.Directory

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Transmission

/-- A physical data input may be indexed by the canonical common list of populated demands. -/
theorem DemandInput.congr_directory {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {R w : ℕ} {owner : ℕ → Fin (R+1)} {pub : Arg → Word w} {m : Memory w}
    (h : DemandInput a D pp lp owner pub m) (eq : D.directory pp lp = D.directory pp' lp') :
    DemandInput a D pp' lp' owner pub m := by
  refine ⟨h.ready,h.records,eq ▸ h.count,?_,?_⟩
  · exact transfer eq (fun i row => DataWriter.demandAt (readings m)
      ((DataWriter.layout (readings pub) (readings m)).input+i*7)=row) h.raw
  · let emit := DataWriter.layout (readings pub) (readings m)
    exact transfer eq (fun _ row => readings m (emit.owners+row.cell*2)=(owner row.cell).val ∧
      readings m (emit.owners+row.cell*2+1)=a.cellBank+row.cell*a.cellStride) h.cells
where
  transfer {l r : List Packing.Directory.Row} (same : l = r) (P : ℕ → Packing.Directory.Row → Prop)
      (rows : ∀ i : Fin l.length, P i.val l[i.val]) : ∀ i : Fin r.length, P i.val r[i.val] := by subst r; exact rows

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
