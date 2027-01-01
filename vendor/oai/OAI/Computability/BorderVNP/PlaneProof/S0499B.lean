module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0485
public import OAI.Computability.BorderVNP.PlaneProof.S0471
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0494
public import OAI.Computability.BorderVNP.PlaneProof.S0493
public import OAI.Computability.BorderVNP.PlaneProof.S0494B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASparseReportSources

/-! # Actual sparse report sources and the native cell clock

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem originalInputs {w description : ℕ} {l : ReportLayout} {pub : Arg → Word w} {m}
    {cs : List (ReportCell l)} {q : ReportCursor} (seed : PreparedReportInput pub m cs q description) :
    cellInputs w description cs q l.headers (readings m) := by
  let original : ReportAssignments cs := ⟨cs,rfl⟩
  let tape := (reportAssignmentEquiv cs).symm original
  have same : cellsOfTape cs tape=cs := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply original)
  rw [←same]
  exact seed.inputs _

section Cells

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}

set_option quotPrecheck false

/-- Read a cell's owner word at its selected product label. -/
def scheduledCellOwner (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d)
    (label : Fin a.cells → Label (a.n+1) a.header.d) (assigned : ℕ → ℕ) (c : Fin a.cells) :=
  assigned (a.ownerBase+(label c D.1).val)

/-- Physical source data for the sparse writer and report emitter on a single
native path. The exterior spans refer to the real fragment emitter's stream,
and the ordinal in the sparse and typed task rows is the builder's global cell. -/
structure SparseReportSources (Site E I P : Type) [Fintype P] {A : Type}
    (a : CubeArena.Layout) (D : LengthDeclaration a.n a.header.d) (label : Fin a.cells → Label (a.n+1) a.header.d)
    (recv : A → Fin a.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ) (team description p d R H B : ℕ)
    {pub : Arg → Word w} {m : Memory w} (src : SparseCallInput pub m)
    (f : FragmentRows.Layout) (bank : ℕ → ℕ) (l : CellControlRows.Layout) (mem : ℕ → ℕ) where
  /-- Dimension of the sewn network. -/
  z : ℕ
  /-- Number of Boolean lanes in each sewn exterior block. -/
  bits : P → ℕ
  /-- Sewn network for the sampled public history. -/
  network : Network z P bits
  /-- Receiving cell for every attained site. -/
  host : network.Site → Fin a.cells
  /-- Capacity of the numbered sewn edge directory. -/
  ne : ℕ
  /-- Capacity of the exterior port directory. -/
  np : ℕ
  /-- Number of crossing cables in the attained network. -/
  nc : ℕ
  /-- Sewn edge ordinal used by the fragment emitter. -/
  edgeID : network.Edge ↪ Fin ne
  /-- Physical port ordinal used by the fragment emitter. -/
  portID : P ↪ Fin np
  /-- The selected order of crossing cables. -/
  order : network.CrossingEdge host ≃ Fin nc
  cables : CableRows network host edgeID portID f.host bank
  /-- Physical cell and width of each transmitted directory row. -/
  installed : RowLocations ((List.range f.count).map (f.row bank)) (Fin.val : Fin a.cells → ℕ) recv incoming
  capacity : ∀ pair, load (cablePair order (crossSrc network host) (crossDst network host) label)
    (crossWidth network host ∘ order.symm) pair ≤ a.header.blocks*(a.h*a.b)
  /-- Sparse call task indexed by global cell. -/
  cells : ℕ → SparseExterior.Owned
  /-- Original opaque sources and public geometry of each cell. -/
  places : ℕ → Placed Site
  /-- Position of the geometry suffix in the task packet. -/
  geometry : ℕ → ℕ
  /-- Native source-weight bindings appended to the directory. -/
  extra : ℕ → List Record
  cellCount : l.cells=a.cells
  teamID : l.team=team
  count : src.count=l.before mem l.cells
  sparseCount : src.layout.count=l.before mem l.cells
  /-- Supplied bit at each addressed receiving slot. -/
  data : ℕ → ℕ → Bool
  spans : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.spans=Diagonal.ExternalSew.Fragments.spans (f.stream bank) data c.val
  ordered : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → SparseExterior.Ordered (cells c.val).field.width 0 (cells c.val).field.spans
  width : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.width<2^w
  /-- Size of the static site rectangle. -/
  sites : ℕ
  /-- Live public geometry template for the attained history. -/
  template : LiveWords.Template E I Site sites (a.cells+1)
  /-- Cell field of each native site row. -/
  site : Fin sites → Fin (a.cells+1)
  /-- Value of a public expression in the current geometry branch. -/
  arg : E → ℕ
  /-- Values of the sparse fields in each static site row. -/
  fields : Fin sites → I → ℕ
  shape : TypedBatch.SourceFootprint (fun c => places c.val) (template.directory site arg fields)
  publicRoom : (a.cells+1)+template.atoms.length+(a.cells+1) ≤ 2^p
  descriptorRoom : (a.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cells+1) ≤ 2^d
  /-- Native width and cell-header layout of the report scanner. -/
  layout : ReportLayout
  /-- Proposed counts and individual uses indexed by global cell. -/
  reports : Fin a.cells → ReportCell layout
  /-- Local cursor for constructing the source-weight bindings. -/
  cursor : Fin a.cells → LocalReportCursor
  /-- Address of the first bundle header in each cell. -/
  bundleBase : Fin a.cells → ℕ
  /-- Actual RAM words used to authenticate original bundle records. -/
  memory : Fin a.cells → ℕ → ℕ
  reportCount : ∀ c : Fin a.cells, (places c.val).reports.length=layout.gadgets
  digits : ∀ c : Fin a.cells, ∀ v ∈ (places c.val).reports, v.length=layout.countWidth
  tails : ∀ c : Fin a.cells, scheduledCellOwner a D label assigned c=team → (cells c.val).field.tail.length=(reports c).tailWidth
  /-- Disjoint delivered bit positions for the original opaque boxes. -/
  hidden : BitDelivery (fun j : (c : Fin a.cells) × Fin ((places c.val).boxes.filterMap Sum.getRight?).length => j.1)
    (fun _ => description) recv incoming
  /-- Disjoint delivered bit positions for the original bundle descriptions. -/
  bundles : BitDelivery (fun j : (c : Fin a.cells) × Fin (reports c).bundles.length => j.1)
    (fun _ => description) recv incoming
  frameCount : (CellDispatch.Frame.ofMemory pub src.compressed).count=a.cells
  body : ∀ c < l.cells, l.owner mem c=l.team → ∀ j, (places c).headerWidth+(boxBody ((places c).factors j)).length ≤ description
  owners : ∀ c : Fin a.cells, l.owner mem c.val=scheduledCellOwner a D label assigned c
  binding : ∀ c, scheduledCellOwner a D label assigned c=team → extra c.val=bindingRows (reports c).bundles (cursor c)
  bundleInput : ∀ c, scheduledCellOwner a D label assigned c=team → bundleInputs w layout description (reports c).bundles (cursor c) (bundleBase c) (memory c)
  /-- Original team, parameter and binary place of every issued use position. -/
  original : ((c : {c : Fin a.cells // scheduledCellOwner a D label assigned c=team}) × UsePositions (reports c.val).bundles) ↪
    Diagonal.CellEntries.PowerSlot (Fin R) (Fin H) B
  sparseRows : src.owned=fun i => cells (TypedTaskBuilder.globalCell l.toLayout mem i)
  typedRows : src.tasks=fun i => (SparseExterior.supplementalRow l mem src.layout cells places geometry extra i).typed

variable {assigned orig : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

local notation "weights" => LocalRow.weightLayout a (pub 0).val D.1.val
local notation "teams" => LocalRow.teamLayout a r

omit [Fintype A] in
/-- Charge each visited real cell to the full public sort and descriptor sort,
including the sentinel position allocated in both physical tables. -/
theorem SparseReportSources.geometryCounts (owner : Fin a.cells → ℕ) (u : ℕ) :
    assignedSum owner u (fun c => ((S.places c.val).parts.flatMap Part.publicBuffer).length) ≤ 2^p ∧
      assignedSum owner u (fun c => (S.places c.val).boxes.length+6) ≤ 2^d :=
  TypedBatch.real_geometry_counts_of_footprint S.template S.site S.arg S.fields S.places S.shape S.publicRoom S.descriptorRoom owner u

include S in
omit [Fintype A] in
/-- The physical public sort reserves both boundaries of each allocated cell. -/
theorem SparseReportSources.cellFit : a.cells≤2^p := by
  have fit := S.publicRoom
  omega

/-- The report rows in the same compact order as the sparse and typed arguments. -/
noncomputable def SparseReportSources.reportRows :=
  List.ofFn fun i => S.reports (SparseExterior.programOrder l mem (scheduledCellOwner a D label assigned) team.val S.cellCount S.teamID S.owners i).val

/-- Charge the native compressed initializer, its probes and the original
report loops from the shared schedule, public geometry and delivered site records. -/
theorem SparseReportSources.charge {X : ℕ} (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (hw : 0<w) (positive : 1 ≤ description) (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    {reportMem : Memory w} {q : ReportCursor} (seed : PreparedReportInput pub reportMem S.reportRows q description)
    (final : Memory w) :
    sparseCallTicks src.layout src.owned src.tasks (CellDispatch.Frame.ofMemory pub src.compressed) final src.count+
      (prepareSetup.slots+cellTicks S.reportRows q+(writeFrame 32 60 61 35).slots) ≤ cellWork w (2^p+2^d) (R*(H*B)) X := by
  have stored (i : ℕ) (hi : i<l.before mem l.cells) :
      (SparseExterior.supplementalRow l mem src.layout S.cells S.places S.geometry S.extra i).typed.cell.Stored src.compressed := by
    have st := (src.typed.stored i (S.count ▸ hi)).2
    rwa [S.typedRows] at st
  have localLoad := ((TeamBudget.Layout.mk (r+1) X a.teamTotals).passes_iff_rational assigned).mp pass |>.1 team.val team.isLt
  rw [S.sparseRows,S.typedRows,S.count]
  exact SparseExterior.programCharge_le schedule image team X w description hw positive localLoad
    S.network S.host S.edgeID S.portID S.order f.host bank (fun c => bank (f.supplied+c)) ((List.range f.count).map (f.row bank))
    S.data S.cables S.installed S.capacity l mem src.layout S.cells S.places S.geometry S.extra S.cellCount S.teamID S.sparseCount
    S.spans S.ordered S.width S.template S.site S.arg S.fields S.shape p d S.publicRoom S.descriptorRoom S.layout S.reports
    S.cursor S.bundleBase S.memory S.reportCount S.digits S.tails S.hidden S.bundles pub src.compressed final S.frameCount stored
    S.body R H B q S.layout.headers (readings reportMem) S.owners S.binding S.bundleInput S.original (originalInputs seed)

end Cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterChooserReceipt

/-! # The real physical cable numbering at a returning label and interval computation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Crossing Physical MeanChoice RoutingISA LocalRow NativeIntervals VPVNP.BurstRAM

variable {D w : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A] {ar : CubeArena.Layout}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r z : Bank w} {m dir : Memory w} {events : List (TeamRAM.Event w)}

/-- The actual label and interval return supplies the intermediate RAM, interval
image, native cable endpoint bounds and physical edge order needed by the host. -/
theorem chooser_columns (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (fit : LabelPrefixFits (pub 0).val w (readings m))
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) r m events z dir) :
    let orig := readings m
    let frame := (pub 0).val
    let t := LabelIndex.layout frame orig
    let il := chooserLayout t frame (orig (frame+48)) (orig (frame+57)) (orig (frame+58))
    ∀ (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount) (data : A ↪ Fin t.deliveryCount)
      (positive : 0 < ar.header.d) (alphabet : ar.header.d^(ar.n+1) = t.labels),
      MeanChoice.RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t orig fit.endpoints)
        cells (edges.sumMap data) →
      t.deliveries+t.deliveryCount*7 ≤ il.labels → frame+112 ≤ t.cables →
      t.cables+3*t.cableCount ≤ ar.header.header → t.cells=ar.cells → t.cableCount ≤ ar.cables →
      il.labels=ar.publicBase → il.ordinals=ar.ordinalBase →
      ∃ before : Memory w, il.Image (readings before) il.count (readings dir) ∧ il.Fits w (readings before) ∧
        il.Fields (readings before) ∧ CableColumns ar frame il (readings before) ∧
        (∀ x < ar.publicBase, readings dir x = orig x) ∧
        ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell))) (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count),
          (∀ e, row (ord e) = edges e) ∧ NativeIntervals.PhysicalRows N cell il (readings before) ord row
            (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth ((List.finRange t.cells).map cells.symm) ar.n ar.header.d positive)
            (productCode ar.n ar.header.d il.alphabet alphabet) := by
  intro orig frame t il cells edges data positive alphabet placed dataEnd above below nCells cableBound lab ordinal
  obtain ⟨_,mid,before,_,_,chooser,interval⟩ := CellDispatch.seq_split run
  have chooserTrace := native_chooser_rows N cell recv dataWidth pub mac ar.n ar.header.d positive r m fit.endpoints cells
    edges data alphabet placed fit.allocated fit.cables dataEnd fit.heads (by have lo := fit.frame; have hi := fit.heads; omega) fit.means fit.envelope
  obtain ⟨_,u,m',canon,_,off,codes,ord,row,aligned,physical⟩ := chooserTrace
  obtain ⟨_,rfl,rfl⟩ := chooser.unique_of_deterministic (by decide) canon
  have keep (a : ℕ) (ha : a < il.labels) : readings before a = orig a := congrArg Fin.val (off a ha)
  have bound (i : Fin t.cells) : readings before (il.labels+i.val) < t.labels := by
    have pos := pow_pos positive (ar.n+1)
    have shape : ar.header.d^(ar.n+1)-1+1 = t.labels := by omega
    exact (codes i).trans_lt ((Physical.tableCodes t orig fit.endpoints (ar.header.d^(ar.n+1)-1) i).isLt.trans_le shape.le)
  have room := chooser_interval_fits t orig (readings before) frame il.labels il.widths il.ordinals w
    fit.endpoints keep bound fit.positive fit.cables fit.frame fit.widths fit.ordinals fit.space fit.envelope
  have field (j : ℕ) (hj : j ≤ 58) := keep (frame+j) (by have lo := fit.frame; change frame+58 < il.labels at lo; omega)
  have fields : il.Fields (readings before) := ⟨field 6 (by decide),field 7 (by decide),field 48 (by decide),field 56 (by decide),
    field 57 (by decide),field 58 le_rfl⟩
  obtain ⟨_,_,_,actual,_,_,img⟩ := run_prepare pub mac il mid before room rfl fields
  obtain ⟨_,_,rfl⟩ := interval.unique_of_deterministic (by decide) actual
  refine ⟨before,img,room,fields,⟨lab,ordinal,⟨above,below⟩,cableBound,?_⟩,?_,ord,row,aligned,physical⟩
  · intro i hi
    have old := fit.endpoints.cables i hi
    have cab := fit.cables
    change t.cables+t.cableCount*3 ≤ il.labels at cab
    have hs : il.src (readings before) i = (LabelIndex.cableAt t orig i).src := by
      change readings before (t.cables+3*i) = orig (t.cables+i*3)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    have hd : il.dst (readings before) i = (LabelIndex.cableAt t orig i).dst := by
      change readings before (t.cables+3*i+1) = orig (t.cables+i*3+1)
      rw [Nat.mul_comm i 3,keep _ (by change i < t.cableCount at hi; omega)]
    exact ⟨hs ▸ nCells ▸ old.1,hd ▸ nCells ▸ old.2⟩
  · intro x hx
    have wi : il.labels+t.cells ≤ il.widths := fit.widths
    have oi : il.widths+t.labels^2 ≤ il.ordinals := fit.ordinals
    have lo : x < il.labels := lab ▸ hx
    exact (img.outside x (by omega) (by omega)).trans (keep x lo)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportedFundedOwnership

/-! # The original and funded ownership reads on a single routed assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter
open _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- The registered packet's owner and the native owner use the same host
word on the actual selectors. The transported observation retains its
original team family, raw words, and assignment selectors. -/
theorem reportedFundedOwnership {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {semantic original funded : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) original}
    {selectors : Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h}
    {Cell : Type*} {packetLabel originalLabel : Cell → Label (ar.n+1) ar.header.d}
    (registered : semantic=original) (placed : semantic=funded) (names : packetLabel=originalLabel)
    (observed : ObservedOwned ar decl group family original raw q) (same : q.1=selectors)
    (word : Cell → ℕ) (read : ∀ c, word c=(original q.1 (originalLabel c (chosen ar.b ar.s q.1))).val) :
    (∀ c, word c=(semantic selectors (packetLabel c (chosen ar.b ar.s selectors))).val) ∧
    ∃ issued : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) funded,
      issued.1=selectors ∧ ObservedOwned ar decl group family funded raw issued ∧
      ∀ c, word c=(funded issued.1 (packetLabel c (chosen ar.b ar.s issued.1))).val := by
  subst selectors semantic originalLabel
  exact ⟨read,reindexIssuedOwner placed rfl observed read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
