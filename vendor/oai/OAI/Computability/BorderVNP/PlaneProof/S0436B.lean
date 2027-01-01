module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0429B
public import OAI.Computability.BorderVNP.PlaneProof.S0417
public import OAI.Computability.BorderVNP.PlaneProof.S0426
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0428

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPassingSeedCopy

/-! # Recovering the fine seed bits from a passing original site's report

The birth checker and the physical row suffix together supply the original
copy's forced operands and its surviving fine tag. The original incidence
suffix is stated separately so that it can be obtained along the attained
history and exterior path.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

/-- The native bottom grid uses decidable equality of its physical deck vertices. -/
noncomputable local instance passingSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "tiles" => GridHosts.tileCount q depth
local notation "lane₀" => GridHosts.wiredLane G tiles Fintype.card_pos
local notation "width₀" => (fun _ : Fin tiles => GridHosts.inputBlockWidth r n q depth)
local notation "net₀" => W.routedFine position
local notation "owner₀" => cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "grouped₀" => W.seedGrouped position
local notation "wired₀" => wiredGrid G q depth order position
local notation "h₀" => seedChannelWidth n r q depth
variable {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2)) {copies : ℕ} (a : PowerInput ((wiredGrid G q depth order position).groupedRepeat
      (fun _ : Fin (Fintype.card (Fin q → Deck (depth+2))) => GridHosts.inputBlockWidth r n q depth) order copies))
    (physicalBank : ℕ → Bool) (slot base : ℕ) (z : Fin copies → W.Hidden position)
local notation "slab" => W.seedSlab position code sites edges ports c
local notation "wide₀" => BottomRepeat.wide grouped₀ copies
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "idx₀" => publicIndex net₀ owner₀ position packing₀ width₀ order lane₀ (W.seedLane_aligned position) edges ports channels groups c
local notation "input₀" => inputWords wide₀ channels groups c (fun e => PowerInput.edges a (Subtype.val e)) (fun p => PowerInput.ports a (Subtype.val p))


local notation "fs" => W.nativeFactors position code sites edges ports c
local notation "pr" => W.seedBorn position code sites edges ports channels groups c
local notation "cap₀" => seedSiteCapacity n r q depth

/-- Concrete checked birth and cell-report data for one original routed site. -/
structure SeedSourceReceipt (copies base : ℕ) (layout : Slab) (birth : Site) (factors : List Factor)
    (bundle : ReportBundle) (physicalBank : ℕ → Bool) (guess : Fin copies → Fin layout.guessed → Bool)
    (l : ReportLayout) where
  /-- Birth work followed by the site's reconstructed incidence suffix and reports. -/
  birthBank : ℕ → Bool
  /-- Original report-start address in the birth view. -/
  cursor : ℕ
  /-- Actual local box rows on which the supplemental validity check runs. -/
  boxes : List (List Factor)
  /-- Physical cell report containing this original bundle. -/
  out : ReportCell l
  /-- Other bundles preceding this original bundle in the actual cell. -/
  before : List ReportBundle
  /-- Other bundles following this original bundle in the actual cell. -/
  after : List ReportBundle
  /-- The reported cell carries the exact source and both chronological neighbors. -/
  sequence : out.bundles = before ++ bundle :: after
  /-- All physically emitted suffix bits occupy their reported address. -/
  tape : ∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false
  /-- The source's actual work window is the offset-zero birth region for each copy. -/
  window : ∀ (i : Fin copies) (j : Fin layout.stride), physicalBank (base+i.val*layout.stride+j.val) = birthBank (i.val*layout.stride+j.val)
  /-- Each marked report read uses its own rank and copy in the final cell suffix. -/
  use : ∀ (i : Fin copies) (rank : Fin (count factors)), birthBank (cursor+rank.val*copies+i.val) =
    physicalBank (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum+rank.val*copies+i.val)
  /-- The original guessed words encode the chosen hidden assignment. -/
  guesses : ∀ (i : Fin copies) (j : Fin layout.guessed), birthBank (i.val*layout.stride+j.val) =
    guess i j
  /-- The actual original birth observations pass. -/
  seen : (birth.observe birthBank).isSome = true
  /-- All rebased marked operand rows agree with their checked physical box entries. -/
  rows : ∀ row ∈ reportRows base layout.orig layout.capReport copies
    (out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum) factors,
    row.Valid boxes physicalBank

/-- The report receipt at the actual wired seed program, grammar marks and
original hidden fine assignment of this physical source. -/
noncomputable abbrev PassingSeedSource (l : ReportLayout) :=
  SeedSourceReceipt copies base (slab) (pr copies) fs
    (W.seedUseBundle position code sites edges ports channels groups c slot base copies physicalBank)
    physicalBank (fun i => (guessedWords net₀ owner₀ c edges).symm (z i c)) l

/-- Actual reported work lanes and the passing fine verifier are recovered
simultaneously on every copy of this original host. -/
theorem seedPassingCopy {Gadget : Type} {l : ReportLayout}
    (source : W.PassingSeedSource position code sites edges ports channels groups c physicalBank slot base z l)
    (suffix : ∀ j : Fin (incoming wide₀ c), source.birthBank (copies*(slab).stride+j.val) = input₀ j)
    (i : Fin copies) :
    (∀ j : Fin (stride net₀ owner₀ c), physicalBank (base+i.val*(slab).stride+j.val) =
      physicalBits owner₀ position (z i) packing₀ edges ports c
        (fun e => (W.seedCopyInput position a i).edges e.val) (fun p => (W.seedCopyInput position a i).ports p.val) j) ∧
    (W.seedGrid position).read (W.seedTags (Gadget := Gadget) position (z i)) (W.seedCopyInput position a i).edges
      (W.seedCopyInput position a i).ports c ≠ 0 := by
  obtain ⟨forced,pass⟩ := (W.seed_physical_iff (Gadget := Gadget) position code sites edges ports channels groups c
    slot base copies source.cursor source.birthBank physicalBank source.boxes source.out source.before source.after z
    source.sequence source.tape source.window source.use source.guesses).mp ⟨source.seen,source.rows⟩
  refine ⟨W.seedCopyInput_physicalBits position code sites edges ports channels groups c a source.birthBank physicalBank base
    i (z i) suffix (source.window i) (source.guesses i) (fun k => source.birthBank (source.cursor+k.val*copies+i.val)) (forced i),?_⟩
  obtain ⟨he,hp⟩ := W.seedCopyInput_checkerWords position code sites edges ports channels groups c a source.birthBank i suffix
  intro zero
  exact pass i ((congrArg₂ (W.seedTags (Gadget := Gadget) position (z i) c) he hp).trans zero)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorReportStart

/-! # Public input of the finite field report program

The input records the six-word owned-cell headers, the locations and sizes of
the output arrays, and the separation needed to read all headers in order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA

/-- The initial words and address bounds read by the scalar report preparer. -/
structure Start {w : ℕ} (pub : Arg → Word w) (m : Memory w) (l : Layout) (rows : List Row) : Prop where
  ptr : (pub 0).val = l.frame
  seed : l.Seed rows.length (readings m)
  frame : l.frame+92 < 2^w
  control : l.control+27 < 2^w
  endHeaders : l.headers+6*rows.length < 2^w
  headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m)
  rooms : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val)
  apart : ∀ i j : Fin rows.length, i < j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val)

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseInput

/-! # The prepared finite field evaluator on actual compressed cell arguments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The local scalar packer reads the raw report suffix of the physical sparse
field. The signed validator restores the dense mathematical input by its true
global cell ordinal. -/
noncomputable def sparseInputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (fields : ℕ → SparseExterior.Field) (digits : ℕ → ℕ)
    (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) : Cells.Inputs F :=
  { inputs l raw owned (fun i => (fields (globalCell l raw i)).prefix) digits claims with
    cells := fun c => { TypedBatch.cellInput (owned (l.before raw c)).placed with external := (fields c).values } }

/-- The metadata retained across the sparse pass, including the actual tail
width at the original dense-bank header and the true call owner. -/
def SparseMetaOutside (l : TypedTaskBuilder.Layout) (sl : SparseExterior.Layout) (rows : ℕ → SparseExterior.Owned) : Prop :=
  ∀ j < sl.count,
    (∀ k < 112, (rows j).Outside sl j (l.frame+k)) ∧
    (∀ k < 8, (rows j).Outside sl j (l.control+k)) ∧
    (∀ k < l.cells, (rows j).Outside sl j (l.tails+k) ∧ (rows j).Outside sl j (l.call k))

/-- The real sparse pass publishes the typed row's encoded pointer and length.
The original scalar metadata and the protected patched descriptors suffice,
including when the logical supplied bank contains unoccupied positions. -/
theorem sparsePrepared {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Supplement.Batch.Owned Site)
    (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
    (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (frame : l.Fields (readings m)) (width : (m (l.frame+30)).val=w)
    (num : (m (l.frame+90)).val=l.before raw l.cells) (count : sl.count=l.before raw l.cells)
    (tasks : sl.tasks=l.tasks) (post : readings mt=SparseExterior.written sl os (readings m) sl.count)
    (safe : SparseExterior.Protected sl os (fun i => (src i).typed)) (apart : SparseMetaOutside l sl os)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (os i).typed sl (src i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (header : ∀ i < sl.count, (src i).typed.Stored m sl.tasks i)
    (desc : ∀ i < sl.count, WordsAt (readings m) (src i).typed.cell.descriptorBase (descriptors (src i).typed.cell.chunks))
    (chunks : ∀ i < sl.count, ∀ c ∈ (src i).typed.cell.chunks, c.Stored (readings m))
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < sl.count, (src i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < sl.count, (src i).extra=[])
    (field : ∀ i < sl.count, (os i).field=fields (globalCell l raw i))
    (data : ∀ i < sl.count, (fields (globalCell l raw i)).tail=FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < sl.count, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < sl.count, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < sl.count, (((os i).typed sl (src i).typed).cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < sl.count, (src i).placed.directory.ProfileWidths ∧
      SparseExterior.clock w (src i).placed.directory (src i).placed.privateWires (os i).field ≤ n^25) :
    let rows := fun i => (os i).supplemental sl (src i)
    Cells.Prepared (sparseInputs l raw rows fields digits claims) pub mt n (.sparse fields) := by
  intro rows
  have keep (a : ℕ) (h : ∀ j < sl.count, (os j).Outside sl j a) : readings mt a=readings m a := by
    rw [post]; exact SparseExterior.written_preserve sl os (readings m) (i:=0) (Nat.zero_le _) _ (fun j _ hj => h j hj)
  have outer (j : ℕ) (hj : j<112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j hj)
  have inner (j : ℕ) (hj : j<8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j hj)
  have live : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := frame.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory; rw [ptr]
    congr 1
    · exact live.outer.1
    · exact live.outer.2.2.1
    · exact live.outer.2.2.2.1
  have address (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]; simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have rank (c : ℕ) (hc : c < (CellDispatch.Frame.ofMemory pub mt).count)
      (hm : (mt ((CellDispatch.Frame.ofMemory pub mt).address c)).val=(CellDispatch.Frame.ofMemory pub mt).team) :
      l.before raw c<sl.count ∧ globalCell l raw (l.before raw c)=c := by
    rw [address,dispatch] at hm
    rw [dispatch] at hc
    have chosen : l.owner raw c=l.team :=
      (owner c hc).symm.trans ((keep _ (fun j hj => ((apart j hj).2.2 c hc).2)).symm.trans hm)
    exact ⟨count ▸ l.before_strict raw hc chosen,global_at l raw hc chosen⟩
  have stored (i : ℕ) (hi : i<sl.count) := SparseExterior.stored_after sl os (fun j => (src j).typed) m mt post safe
    i hi (header i hi) (desc i hi) (chunks i hi)
  have owned (i : ℕ) (hi : i<l.before raw l.cells) : i<sl.count := count ▸ hi
  refine ⟨ptr,live,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,?_,?_,fun _ _ => rfl,?_,?_,?_⟩
  · intro i hi
    exact tasks ▸ (stored i (owned i hi)).1
  · intro i hi
    exact (stored i (owned i hi)).2
  · intro i hi
    change (os i).field.bytes=(fields (globalCell l raw i)).prefix++FiniteScalarRounds.stream F (claims i)
    rw [field i (owned i hi),SparseExterior.Field.bytes_eq,data i (owned i hi)]
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i (owned i hi))
  · intro i hi; exact scalar i (owned i hi)
  · refine ⟨?_,fun i hi => cap i (owned i hi)⟩
    intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have index : i < l.before raw l.cells := count ▸ hi
    refine ⟨i,index,(call i hi).trans ((congrArg l.call e).trans (address c).symm),?_⟩
    change (Supplement.task (src i).layout ((os i).placed sl (src i).placed) (src i).geometry (src i).extra).payload =
      CellSparse.Packet.input (src i).placed.directory (src i).placed.privateWires (fields c).bytes
    rw [Supplement.payload_eq,zero i hi,List.append_nil]
    change CellSparse.Packet.input _ _ (os i).field.bytes=_
    rw [field i hi,e]
    rfl
  · intro c hc hm
    obtain ⟨hi,e⟩ := rank c hc hm
    let i := l.before raw c
    have valid := legal i hi
    rw [field i hi,e] at valid
    exact ⟨valid.1,valid.2,rfl⟩

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorProducedCharge

/-! # Native charge for the produced tasks with compressed exterior inputs

The seven-word row producer uses global cell ordinals in the physical owner
table. Its cost can therefore be summed in the same cell order as the
group-schedule geometry and delivery bounds. Each compressed field contributes
its encoded prefix and its actual count and individual-use suffix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open BorderVNP.Cube Cube.Physical Cube.TeamRowClock Crossing Packing.CellAddresses
open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry
open DiagonalTallyCellReports VPVNP.BurstRAM

private theorem assigned_cell_count {n m : ℕ} (same : n=m) (owner cost : ℕ → ℕ) (team : ℕ) :
    assignedSum (fun c : Fin n => owner c.val) team (fun c => cost c.val) =
      assignedSum (fun c : Fin m => owner c.val) team (fun c => cost c.val) := by
  subst m
  rfl

/-- Bound the native initializer and call-directory charges of the actual
compacted rows using the two geometry sorts, the scheduled deliveries, the
encoded supplied prefixes, and the original per-use power slots. -/
theorem prepared_nativeCharge_le {Site E I A : Type} [Fintype A] {s dim blocks b K h : ℕ}
    {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig assigned : ℕ → ℕ}
    {D : LengthDeclaration dim g.groups} {label : Fin g.cells → Label (dim+1) g.groups}
    {recv : A → Fin g.cells} {incoming : A → ℕ}
    (schedule : GroupWeights.ScheduleResult g teams orig assigned)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming)
    (team : Fin (teams.r+1)) (X w description : ℕ) (hw : 0 < w) (positive : 1 ≤ description)
    (pass : TeamNative.unscale (assigned (teams.totals+team.val)) ≤ (X:ℚ)/256)
    (l : CellControlRows.Layout) (mem : ℕ → ℕ) (sl : Layout) (cells : ℕ → Owned)
    (places : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cellCount : l.cells=g.cells) (teamId : l.team=team.val)
    (T : LiveWords.Template E I Site s (g.cells+1)) (site : Fin s → Fin (g.cells+1)) (arg : E → ℕ)
    (fields : Fin s → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => places c.val) (T.directory site arg fields))
    (p d : ℕ) (pf : (g.cells+1)+T.atoms.length+(g.cells+1) ≤ 2^p)
    (df : (g.cells+1)+(Schema.coords T.chunkLabels.length).length+(g.cells+1) ≤ 2^d)
    (rl : ReportLayout) (r : Fin g.cells → ReportCell rl) (cursor : Fin g.cells → LocalReportCursor)
    (bundleBase : Fin g.cells → ℕ) (memory : Fin g.cells → ℕ → ℕ)
    (rc : ∀ c : Fin g.cells, (places c.val).reports.length=rl.gadgets)
    (digits : ∀ c : Fin g.cells, ∀ v ∈ (places c.val).reports, v.length=rl.countWidth)
    (tail : ∀ c : Fin g.cells, assigned (teams.owners+(label c D.1).val)=team.val → (cells c.val).field.tail.length=(r c).tailWidth)
    (hidden : BitDelivery (fun j : (c : Fin g.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
      (fun _ => description) recv incoming)
    (bundles : BitDelivery (fun j : (c : Fin g.cells) × Fin (r c).bundles.length => j.1)
      (fun _ => description) recv incoming)
    (f : CellDispatch.Frame) (m mt : Memory w)
    (stored : ∀ i < l.before mem l.cells, (supplementalRow l mem sl cells places geom extra i).typed.cell.Stored m)
    (body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j,
      (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description)
    (limit R H B : ℕ) :
    let owner := fun c : Fin g.cells => assigned (teams.owners+(label c D.1).val)
    (∀ c : Fin g.cells, l.owner mem c.val=owner c) →
    assignedSum owner team.val (fun c => (cells c.val).field.prefix.length) ≤ limit →
    (∀ c, owner c=team.val → extra c.val=bindingRows (r c).bundles (cursor c)) →
    (∀ c, owner c=team.val → bundleInputs w rl description (r c).bundles (cursor c) (bundleBase c) (memory c)) →
    (((c : {c : Fin g.cells // owner c=team.val}) × UsePositions (r c.val).bundles) ↪
      Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B) →
    Supplement.Batch.nativeCharge (supplementalRow l mem sl cells places geom extra) f mt (l.before mem l.cells) ≤
      64+11*f.count+100*(l.before mem l.cells)+
        308*(2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B)) := by
  intro owner owners supplied bindings input original
  let compact (c : Fin g.cells) := (cells c.val).placed sl (places c.val)
  have exterior (c : Fin g.cells) (hc : owner c=team.val) : (compact c).external.length =
      (cells c.val).field.prefix.length+(r c).tailWidth := by
    change (cells c.val).field.bytes.length = _
    rw [Field.bytes_eq,List.length_append,tail c hc]
  have shapes := TypedBatch.real_geometry_counts_of_footprint T site arg fields places shape pf df
  have units := TypedBatch.prepared_by_width schedule image team X w description positive pass
    compact p d shapes rl r cursor bundleBase memory rc digits (fun c => (cells c.val).field.prefix.length)
    limit exterior hidden bundles R H B supplied input original
  let cost (c : ℕ) := Supplement.units ((cells c).placed sl (places c)) (extra c) w description
  have paid : assignedSum (fun c : Fin l.cells => l.owner mem c.val) l.team (fun c => cost c.val) ≤
      2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+limit+R*(H*B) := by
    rw [assigned_cell_count cellCount (l.owner mem) cost,teamId,show (fun c : Fin g.cells => l.owner mem c.val)=owner
      from funext owners]
    apply le_trans _ units
    rw [TypedBatch.assigned_eq_sum,TypedBatch.assigned_eq_sum]
    apply Finset.sum_le_sum
    intro c hc
    change Supplement.units (compact c) (extra c.val) w description ≤ _
    rw [bindings c (Finset.mem_filter.mp hc).2]
  have native := produced_nativeCharge_le l mem sl cells places geom extra description f m mt hw stored body
  exact native.trans (Nat.add_le_add_left (Nat.mul_le_mul_left 308 paid) _)

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorSignedScales

/-! # The rounded team clock for the physical sparse argument path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open TeamScales VPVNP CellPacketGeometry

/-- Sum the actual prepared-call, sparse exterior and occurrence allowances.
Each coefficient is independent of the stretched batch length and the team. -/
theorem sparse_cell_charge {p d w X R H B global localCount units prefixSize prepared compression reports : ℕ}
    (fit : global ≤ 2^p) (localFit : localCount ≤ global)
    (encoded : prefixSize ≤ 6*(w+1)*(2*(1000000*X/256)+X+global))
    (mass : units ≤ 2*(w+1)*(2^p+2^d)+18*(w+1)*X+2*X+prefixSize+R*(H*B))
    (typed : prepared ≤ 64+11*global+100*localCount+308*units)
    (sparse : compression ≤ 40+200*(w+1)*(global+(2*(1000000*X/256)+X))+7*(2^p+R*(H*B)))
    (occurrence : reports ≤ 54+79*localCount+105*2^p+516*X+131*(R*(H*B))) :
    prepared+compression+reports ≤ 5000*((w+1)*(2^p+2^d))+700000000*((w+1)*X)+500*(R*(H*B)) := by
  let G := (w+1)*(2^p+2^d)
  let L := (w+1)*X
  have pub : 2^p ≤ G := (Nat.le_add_right ..).trans (Nat.le_mul_of_pos_left _ (by omega))
  have one : 1 ≤ 2^p := Nat.one_le_two_pow
  have live : X ≤ L := Nat.le_mul_of_pos_left _ (by omega)
  have geo : (w+1)*global ≤ G := Nat.mul_le_mul_left _ (fit.trans (Nat.le_add_right ..))
  have div : 1000000*X/256 ≤ 4000*X := by omega
  have volume : (w+1)*(2*(1000000*X/256)+X) ≤ 8001*L :=
    (Nat.mul_le_mul_left (w+1) (show 2*(1000000*X/256)+X ≤ 8001*X by omega)).trans_eq (by dsimp only [L]; ring)
  rw [Nat.mul_assoc,Nat.mul_add] at encoded
  rw [Nat.mul_assoc 200,Nat.mul_add (w+1),Nat.mul_add 7] at sparse
  rw [Nat.mul_assoc 2,Nat.mul_assoc 18] at mass
  change units ≤ 2*G+18*L+2*X+prefixSize+R*(H*B) at mass
  change prepared+compression+reports ≤ 5000*G+700000000*L+500*(R*(H*B))
  omega

/-- Apply the real geometry and word-size allowances to the actual RLE schedule. -/
theorem sparse_cell_scale (p d k u b w a D n r R : ℕ) (α ξ A L : ℝ)
    (hL : 0 ≤ L) (hn : 1 ≤ n) (hr : 1 ≤ r) (hξ : ξ ≤ 1) (hD : 1 ≤ D) (bw : 1 ≤ b) (ww : 1 ≤ w)
    (geo : (GeometryAdviceRate.ticks k u (Total p d) b w : ℝ) ≤ A*publicWork a α r n R)
    (words : (w:ℝ)+1 ≤ L*(logWidth r n:ℝ)^D)
    (positions : ℕ) (origin : positions ≤ r*logWidth r n) (cost : ℕ)
    (physical : cost ≤ 5000*((w+1)*(2^p+2^d)) + 700000000*((w+1)*exterior ξ r n) + 500*positions) :
    (cost : ℝ) ≤ 5000*A*publicWork a α r n R+(700000000*L+500)*localWork a D α ξ r n R := by
  simpa using cell_scale 5000 700000000 500 p d k u b w a D n r R α ξ A L hL hn hr hξ hD bw ww
    geo words positions origin cost physical

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBundleHeaderAxis

/-! # Independence of the published bundle addresses from the declared axis -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open RoutingISA VPVNP.VerifierNetwork

/-- Equality of the physical receiving addresses is sufficient even if the
two bank records differ in scratch area, team frame or declared axis. -/
theorem bankConfig_eq_of_addresses {σ : Type} [Fintype σ] {w : ℕ}
    (a b : CellBanks.Layout) (cells gap : ℕ) (valid : Frame σ Unit)
    (same : ∀ c : Fin cells, a.bank c.val=b.bank c.val) :
    bankConfig (w:=w) {a with cells := cells} gap valid =
      bankConfig {b with cells := cells} gap valid := by
  unfold bankConfig
  congr 1
  funext i
  rcases i with ⟨c,k⟩ | i
  · change PackedHistogram.fixed (Fin.ofNat (2^w) (a.bank c.val+gap)) k =
      PackedHistogram.fixed (Fin.ofNat (2^w) (b.bank c.val+gap)) k
    rw [same c]
  · rfl

/-- The header table stores a fixed receiving address for each cell. The
declared axis only enters the later loop that computes owners. -/
theorem bankConfig_cellWriter_axis {σ : Type} [Fintype σ] {w : ℕ}
    (a : CubeArena.Layout) (frame control cells gap : ℕ) (u v : Fin (a.n+1)) (valid : Frame σ Unit) :
    bankConfig (w:=w) {a.cellWriter frame control u with cells := cells} gap valid =
      bankConfig {a.cellWriter frame control v with cells := cells} gap valid := by
  exact bankConfig_eq_of_addresses _ _ cells gap valid (fun _ => rfl)

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end
