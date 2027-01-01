module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0554B
public import OAI.Computability.BorderVNP.PlaneProof.S0515B
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0550B
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public import OAI.Computability.BorderVNP.PlaneProof.S0502B
public import OAI.Computability.BorderVNP.PlaneProof.S0533
public import OAI.Computability.BorderVNP.PlaneProof.S0553

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProfileReportRows

/-! # The signed source report list on the actual published geometric network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM VPVNP.VerifierNetwork Crossing Packing Packing.BottomReports Packing.CellAddresses
open Packing.RoutingOutputs Packing.CellAddressCircuit Packing.CellAddressPhysical GeometryFrameEncoding
open Packing.Inherited ParseBatchSort DiagonalResidueRAM DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory
open Evaluator Evaluator.SignedPrep FiniteEvaluator

variable {dim sites np cb lb bits w frame origin next gap o R b : ℕ}
    {P σ : Type*} [Fintype P] [Fintype σ] {sizes : P → ℕ} (N : Network dim P sizes)
    (t : Layout) (cell : N.Site → Fin t.cube.cells) (state : N.Site → Site)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites t.cube.cables np t.cube.cells cb lb bits σ) {x : σ → Bool}
    (D : Directory.Layout) (old : Fin D.entries → N.Site) (live : Fin (D.teams*D.sites) → P)
    (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory w}
    (team : Fin (R+1)) (axis : Fin (t.cube.n+1)) (host : Fin D.entries → Fin t.cube.cells)
    (header : Fin D.entries → BundleHeader) (body original : Fin D.entries → List CellSparse.Factor)
    (src : Fin D.entries → ℕ → Bool)
local notation "table" => bases origin t.cube.cables t.cube.cells D.entries
local notation "ctrl" => controlsBase origin t.cube.cables t.cube.cells D.entries (D.teams*D.sites)
local notation "pubMem" => readings (Directory.ISA.publish placed frame next (D.directory pp lp))
local notation "report" => reportLayout t.before t.after frame ctrl t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation "dir" => t.bundleLayout frame ctrl D.entries
local notation "rows" => t.controlRows team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites)
local notation3 (prettyPrint := false) "physical" f => fun j => physicalBundle (header j) (body j) (original j) (f j)
local notation "aux" => (fun v => Site.size (state v))
local notation "key" => (fun v => Fin.val (cell v))

/-- The output widths in every row of the canonical report domain are the
ones on the actual network addressed after private placement and demand
publication. Source sampling may change every use flag and count digit. -/
theorem Layout.signedProfile_reportSource (input written returned : ℕ → ℕ)
    (entry : NativeEntry t.cube frame ctrl axis R input pubMem written)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (who : ℕ → ℕ) (chosen : ∀ c : Fin t.cube.cells, (t.cube.receivingOwner frame axis R input c.val).val=who c.val)
    (image : Image F (siteID ∘ old) (portID ∘ live) x origin (readings profile))
    (net : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c,(F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (digits : ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool) :
    SameReportCells (directoryCells dir rows report host (physical src)
      (grouped dir host (physical src) (OpenSuffix.hostImage frame returned)) digits)
      (sourceCells report host (physical (fun _ _ => false)) team.val who
        (fun c => t.cube.cellBank+c*t.cube.cellStride) (fun c => suppliedSize N key c)
        (fun c => guessedSize N key c+siteSize N key c aux) (fun _ _ _ => false)) := by
  apply t.signedReport_sourceCells team axis host header body original src input pubMem written returned
    entry keep place space who _ _ chosen _ digits
  intro c
  have col := image.published_reportWidths N cell aux siteID edgeID portID F D old live pp lp net codes fit
    privatePlace low reserve rest width words c
  obtain ⟨g,s,p⟩ := Merged.CellKey.bankSizes N cell Fin.valEmbedding c state
  exact ⟨col.1.trans p.symm,col.2.trans (congrArg₂ Nat.add g s).symm⟩

/-- The address of each original site's private bank survives the physical
publication, the owned path, the cable scatter and the stable directory
grouping. The source ordinal is the one used by the public emitter. -/
theorem Layout.signedProfile_reportSiteBase (written returned : ℕ → ℕ)
    (keep : CubeAllocation.HostRetention t.cube frame pubMem written returned)
    (place : OpenSuffix.Placement
      (t.openInputs team.val frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries b host header)
      t.cube t.before frame returned)
    (space : t.OpenRoom frame (Bases.ends table) ctrl (Bases.livePairs table) (D.teams*D.sites) D.entries (2^b) w)
    (net : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^bits)
    (privatePlace : (privateLayout frame origin t.cube.cables t.cube.cells D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (rest : Frame σ (Outputs o bits)) (width : bits ≤ w)
    (words : ∀ i : Fin ((t.cube.cells+(D.entries+t.cube.cells))+o),
      profile (origin+t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells D.entries (D.teams*D.sites)+i.val)=
        word w (value fun j => (withPrivateViews F (siteID ∘ old) rest).eval x (.inl (i,j))))
    (j : Fin D.entries) :
    grouped dir host (physical src) (OpenSuffix.hostImage frame returned)
      ((table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val) =
        siteBase N cell (cell (old j)) siteID aux ⟨old j,rfl⟩ := by
  let a := (table).livePairs+2*(D.teams*D.sites)+t.cube.cells+j.val
  have stop : a<t.cube.header.header := by
    have h := space.controlEnd
    have hj := j.isLt
    dsimp only [a,controlsBase] at *
    omega
  have fromGrid := published_original_siteBase N cell aux siteID edgeID portID F D old pp lp net fit
    privatePlace low reserve rest width words j
  exact (t.open_bundle_low (team:=team.val) (b:=b) host header place a (stop.trans_le t.open_table_order.1)).trans
    ((keep.geometry space.liveLow a (by dsimp only [a]; omega) stop).trans fromGrid)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrameSourceOwnedAt

/-! # The public arguments and complete ownership return of a prepared source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (builders : F.Builders fixed id owners) (agree : F.SourceAgreement fixed S builders)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val)

/-- The decoded source provides its own public words and ownership return.
The trace, register bank and RAM come from splitting its original native
preparation on the actual source exterior. -/
noncomputable def PreparationFrame.sourceOwnedAt (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
  let original := (F.sourceEquiv fixed S builders agree).symm ⟨q,reports⟩
  let v := (visitsEquiv id (pub original.1 u) (mac original.1 u) (reg original.1 u)
    (mem original.1 u)).symm (original.2 u)
  (pub original.1 u,v.owned.val)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedHostTables

/-! # Attained chooser and writer receipts for the recovered signed host tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open Crossing Packing.RoutingOutputs BorderVNP.Cube.NativeIntervals Cube.HostScatter
open Diagonal.ExternalSew.Fragments
open scoped Classical

/-- Transport the actual selected chooser intervals through the same descriptor writer
and owned return. The axis and owners in the returned receipts come from the
recovered assignment on those very native runs. -/
theorem SharedWriters.published_host_rows (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last endMem : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    {D : ℕ} {P : Type} {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (edgeID : N.Edge ↪ Fin ar.cables)
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (il : NativeIntervals.Layout) (hz : ar.header.d^(ar.n+1)=il.alphabet)
    (atFrame : il.frame=readings (H u).pub 0) (widths : il.widths=ar.widthBase)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91)=ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93)=Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selectorWidth : readings initial (il.frame+94)=Tally.selectorWidth ar.n ar.K ar.h)
    (chooser : ∃ mem : Memory w,
      il.Image (readings mem) il.count (readings endMem) ∧ il.Fits w (readings mem) ∧ il.Fields (readings mem) ∧
      CableColumns ar il.frame il (readings mem) ∧ (∀ x < ar.publicBase, readings endMem x=readings initial x) ∧
      ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
        (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
        PhysicalRows N cell il (readings mem) (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
          (productCode ar.n ar.header.d il.alphabet hz)) :
    let frame := readings (F.pub u) 0
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) (readings (F.output u)) ∧
    NativeEntry ar frame controls (chosen ar.b ar.s q.1) R (LocalRow.powerHeaderImage ar broadcast (readings endMem))
      (readings initial) (readings W.dataInput) ∧
    ∃ before : ℕ → ℕ, ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin il.count,
      (∀ e, (row (NativeDemands.cableOrder N cell edgeID e)).val=(edgeID e.val).val) ∧
      PhysicalRows N cell il before (NativeDemands.cableOrder N cell edgeID) row Fin.valEmbedding label
        (productCode ar.n ar.header.d il.alphabet hz) ∧ il.Image before il.count (readings endMem) ∧
      ResidentRows (hostLayout F.pub F.output u) il before (readings endMem) (readings (F.output u))
        ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  intro frame
  have hf : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have actualAxis : chosen ar.b ar.s q.1=decl.1 := congrArg Prod.fst receipt.observed.1
  obtain ⟨mem,interval,fit,fields,cables,low,row,aligned,geometry⟩ := chooser
  refine ⟨writer.owned_host_retention symbols handoff receipt u W ready records source _ (atFrame ▸ entry),
    hf ▸ actualAxis ▸ entry,readings mem,row,aligned,geometry,interval,?_⟩
  exact writer.owned_host_columns symbols handoff receipt u W ready records source il (readings mem) (readings endMem)
    interval fit fields atFrame cables widths low entry pair packetWidth selectorWidth

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublishedOwner

/-! # The receiver on the true published signed packet

The ordered network, demand widths, labels, and routed assignment are fixed
before the attained processor RAM. Actual published rows and the real label
pass recover that owner for each original cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
open TeamContraction.JointHeader CubeHeaderInstall LocalRow CubeArena Tally Physical.NativeAssignments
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
local notation3 (prettyPrint := false) "pp" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "lp" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

include net ids wireFit hk wordFit positive liveWidth in
set_option maxRecDepth 4800 in
set_option maxHeartbeats 1200000 in
/-- Glue the authentic directory publication directly to the post-label owner
word. Neither a receiving permutation nor a physical traffic placement is an
input. Both are read from the actual saved geometry and the native writer. -/
theorem signed_published_owner_word {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w)
    {R : ℕ} (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (raw : Broadcast a.n a.header.d a.header.cap)
    (room : PinnedRawInput (ar := a) (D := dir) («pp» := pp) («lp» := lp) (pub := pub) (slotted := mid) (base := base)
      f old fresh gates outputs width off ell controls G claims pad raw R X)
    (z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub mac reg
      (ISA.publish mid head base rows)) (alphabet : 0<a.header.d) :
    let label := meanPackedLabel N cell recv width₀ (List.finRange a.cells) a.n a.header.d alphabet
    let owner := greedyOwner (blocks := a.header.blocks) (K := a.K) (h := a.h) R a.b a.s label recv width₀
    ∀ q : NativeAssignments.Routed (b := a.b) (s := a.s) owner,
      (show a.header.cap=declarationCap a.n a.header.d a.header.blocks a.b a.h a.s by rw [room.geometry]; rfl) ▸
        raw = broadcast a.b a.s q.1 →
      let axis := Fin.ofNat (a.n+1) (readCode (a.n+1) raw.1)
      let input := powerHeaderImage a f.dst (readings z.val.2.2)
      ∀ c : Fin a.cells, (a.receivingOwner head axis R input c.val).val = routedOwnerWord a owner label q c.val := by
  obtain ⟨_,_,_,cross,delivery,traffic⟩ := signed_published_mean_rows a dir N cell aux siteID edgeID portID F x
    net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
    write img placed fit hdr scratch originFits teams procs fields literal cells stride
  exact pinned_static_owner_word N a cell recv width₀ f old fresh gates outputs width off ell controls mac reg
    G claims pad X raw room cross delivery.toEmbedding traffic z alphabet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOpenedPacketBody

/-! # The published packet body at the attained signed control cut -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM FiniteEvaluator Packing Packing.RoutingOutputs PackedHistoryCircuit

variable {w team offsets ctl live ports bundles b : ℕ} {sa : SignedTaskArena.Layout}
    (owner : Fin bundles → Fin sa.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {entry : Memory w}
local notation3 (prettyPrint := false) "frame" => readings pub 0
local notation3 (prettyPrint := false) "H" => sa.openInputs team (readings pub 0) offsets ctl live ports bundles b owner headers

/-- Every published packet word above the control table and below the
secondary cube header is unchanged at the return of the four signed
opening programs. No report or argument return is required. -/
theorem opened_body_from_publication (opened : Returns controls pub mac s entry)
    {initial written : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention sa.cube frame initial written (readings entry))
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (above : frame+112 ≤ ctl) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=initial j := by
  have body := ((OpenSuffix.run H ready).sound opened.property).2
  exact (congrFun body j).trans ((sa.open_image_low owner headers place j (hi.trans_le sa.open_table_order.1)
    (by omega)).trans (keep.lower _ hi (by omega) (by omega)))

/-- The same control RAM also agrees with the pre-placement geometry RAM
throughout that interval. Private-slot overwrites precede the returned
region, and the compact raw directory fits below the geometry output. -/
theorem opened_body_from_geometry {origin cables cells entries rect desc gap next : ℕ}
    {geometry placed : Memory w} (rows : List Directory.Row)
    (slots : (privateLayout frame origin cables cells entries desc gap).Image (readings geometry) entries (readings placed))
    (low : frame+112 ≤ next) (space : next+7*rows.length ≤ origin)
    {written : ℕ → ℕ} (keep : CubeAllocation.HostRetention sa.cube frame
      (readings (Directory.ISA.publish placed frame next rows)) written (readings entry))
    (opened : Returns controls pub mac s entry)
    (ready : OpenSuffix.Ready H frame (readings entry) w) (place : OpenSuffix.Placement H sa.cube sa.before frame (readings entry))
    (control : ctl=controlsBase origin cables cells entries rect) (j : ℕ) (lo : ctl+37 ≤ j) (hi : j<sa.cube.header.header) :
    readings opened.val.2.2 j=readings geometry j := by
  subst ctl
  let base := controlsBase origin cables cells entries rect
  have above : origin ≤ base := by dsimp only [base,controlsBase,bases]; omega
  have after := opened_body_from_publication owner headers opened keep ready place (by omega) j lo hi
  have raw := directoryPublished_control (live:=rect) rows slots low space (j-base)
  change Directory.ISA.publish placed frame next rows (base+(j-base))=geometry (base+(j-base)) at raw
  have split : base+(j-base)=j := by change base+37 ≤ j at lo; omega
  rw [split] at raw
  exact after.trans (congrArg Fin.val raw)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
