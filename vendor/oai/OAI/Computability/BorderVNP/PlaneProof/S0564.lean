module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0555B
public import OAI.Computability.BorderVNP.PlaneProof.S0541B
public import OAI.Computability.BorderVNP.PlaneProof.S0476
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0521B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0262
public import OAI.Computability.BorderVNP.PlaneProof.S0556
public import OAI.Computability.BorderVNP.PlaneProof.S0485B
public import OAI.Computability.BorderVNP.PlaneProof.S0530B
public import OAI.Computability.BorderVNP.PlaneProof.S0478B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedProposedPrivateBudget

/-! # Funding the scanner before constructing any sparse argument row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

set_option maxRecDepth 7000
set_option maxHeartbeats 1000000

open Crossing Packing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open Site.Programs CellSparse DiagonalTallyCellReports RoutingISA CompactMachine TeamScales

variable {T C D ns ne np : ℕ} {P J Origin : Type} [Fintype P] [Fintype J] {bits : P → ℕ} {layout : Fin T → ReportLayout}
    (R : ReceivedRows layout C) (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (owner : Fin ns → ℕ) (state : Site.Programs N)
    (host : J ↪ N.Site) (bundle : J → Bundle) (origins : Fin C → List J)
    {M E Z high table H coeff k B j n r w : ℕ}
    (b : ReceivedBounds R N cell siteID owner state host bundle origins M E Z high table H
      (coeff*(logWidth r n+1)^k))
    (paid : SparseExterior.PrivateCallsAt 3076 table (B+10) (j+1) H coeff k n r)
    (u : Fin T) (i : Fin (R.cells u).length)
local notation3 (prettyPrint := false) "c" => R.order ⟨u,i⟩
local notation3 (prettyPrint := false) "input" => FinalCell.cellInput N (fun v => (cell v).val) siteID edgeID portID
  owner (fun v => (state v).program) (c).val (layout u).gadgets (layout u).countWidth
local notation3 (prettyPrint := false) "cursor" => FinalCell.countBase N (fun v => (cell v).val) (fun v => (state v).program)
  (c).val + (layout u).gadgets*(layout u).countWidth

open VPVNP.BurstRAM FragmentRows Diagonal.ExternalSew.Fragments

include b paid in
/-- A proposed report already has a sparse private-call budget on the
unfiltered native fragment stream. In particular its first inequality funds
the initial compact-row constructor before a sparse exterior run exists. -/
theorem ReceivedBounds.scheduled_report_proposal
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (assigned : ReportAssignments (R.cells u)) (f : FragmentRows.Layout) (ram : ℕ → ℕ)
    (data : ℕ → ℕ → Bool) (placed : CellPacket.Placed Origin) (extra : List Record)
    (supplied : ((R.cells u).get i).supplied=suppliedSize N (fun v => (cell v).val) (c).val)
    (scan : ram (f.supplied+(c).val)=((R.cells u).get i).supplied)
    (ordered : SparseExterior.Ordered (ram (f.supplied+(c).val)) 0 (spans (f.stream ram) data (c).val)) :
    let proposal := assigned.val.get (Fin.cast assigned.length.symm i)
    let field : SparseExterior.Field := ⟨proposal.supplied,spans (f.stream ram) data (c).val,proposal.bits⟩
    let logical := SparseExterior.logicalCell placed extra field
    logical=FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle)) →
      (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  intro proposal field logical seen
  have shape := assigned.row_eq i
  have sz := congrArg ReportCell.supplied shape
  have sizeEq : proposal.supplied=((R.cells u).get i).supplied := by
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).supplied=((R.cells u)[i.val]).supplied
    exact sz
  have tail : proposal.bits.length=((R.cells u).get i).tailWidth := by
    rw [ReportCell.bits_length]
    have old := congrArg ReportCell.tailWidth shape
    change (assigned.val[i.val]'(i.isLt.trans_eq assigned.length.symm)).tailWidth=((R.cells u)[i.val]).tailWidth
    simpa only [ReportCell.withTape_tailWidth] using old
  apply b.scheduledArgument R N cell siteID edgeID portID owner state host bundle origins paid u i hn hr hH hm he hw hwn digits size
    field _ _ (sizeEq.trans supplied) tail placed extra seen
  · change SparseExterior.Ordered proposal.supplied 0 (spans (f.stream ram) data (c).val)
    rwa [sizeEq,←scan]
  · exact fun span member => stream_positive _ _ _ _ _ _ span member

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedFragmentGeometry

/-! # Cable, supply and bank addresses in the returned signed report memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM BorderVNP.Cube Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open FiniteEvaluator Diagonal.ExternalSew.Fragments

variable {dim sites np cb lb b w frame origin raw gap : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (a : Layout) (N : Network dim P bits) (cell : N.Site → Fin a.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin np)
    (F : Fields sites a.cube.cables np a.cube.cells cb lb b σ) {x : σ → Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {geom placed : Memory w} {out written : ℕ → ℕ}
    {old : Fin D.entries → Fin sites} {ports : Fin (D.teams*D.sites) → Fin np} {signed : Bool}
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells D.entries
local notation3 (prettyPrint := false) "fields" => FragmentRows.Layout.fromFrame frame out

/-- The compacted publication survives the native signed report: both
cable passes use the original edge offsets, each cell's supply count
is the true network size, and every host pointer is the assigned bank. -/
theorem ReportWords.returnedGeometry (h : ReportWords a frame initial written out signed)
    (rep : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (image : Image F old ports x origin (readings geom))
    (placedAt : (privateLayout frame origin a.cube.cables a.cube.cells D.entries D.description gap).Image
      (readings geom) D.entries (readings placed))
    (first : frame+112 ≤ raw) (space : raw+7*D.candidates ≤ origin)
    (stop : origin+5*a.cube.cables+a.cube.cells ≤ a.cube.header.header)
    (header : Header frame origin a.cube.cables a.cube.cells D.entries initial)
    (host : initial (frame+72)=a.cube.hostDirectory)
    {ctl teams : ℕ} {chosen : Fin (a.cube.n+1)} {input scheduled : ℕ → ℕ}
    (assigned : CubeArena.DirectoryImage a.cube frame ctl chosen teams input scheduled written) :
    CableRows N cell edgeID portID (fields).host out ∧
    (∀ c : Fin a.cube.cells, out ((fields).supplied+c.val)=suppliedSize N cell c) ∧
    ∀ c : Fin a.cube.cells, out ((fields).host.cells+2*c.val+1)=a.cube.cellBank+c.val*a.cube.cellStride := by
  have kept (z : ℕ) (lo : origin≤z) (hi : z<origin+5*a.cube.cables+a.cube.cells) :
      out z=readings geom z := (h.geometry z (by omega) (by omega)).trans
        (published_geometry pp lp placedAt first space z lo (by dsimp only [bases]; omega))
  have edges : out (frame+7)=a.cube.cables :=
    (h.frame_word 7 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.edges
  have ends : out (frame+87)=(tables).ends :=
    (h.frame_word 87 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.ends
  have start : out (frame+6)=origin :=
    (h.frame_word 6 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans header.cables
  refine ⟨CableRows.ofImage N cell edgeID portID _ _ aux siteID F rep ids fit image start ends edges
    (fun z lo hi => kept z lo (by omega)),?_,?_⟩
  · intro c
    change out (out (frame+87)+2*out (frame+7)+c.val)=_
    rw [ends,edges]
    have addr : (tables).ends+2*a.cube.cables+c.val=(tables).supplied+c.val := by dsimp only [bases]; omega
    rw [addr,kept _ (by dsimp only [bases]; omega) (by have := c.isLt; dsimp only [bases]; omega)]
    exact (image.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F rep fit c)
  · intro c
    change out (out (frame+72)+2*c.val+1)=_
    rw [(h.frame_word 72 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans host,
      Nat.mul_comm 2 c.val,h.banks c.val c.isLt]
    exact (assigned.hostRows c.val c.isLt).2

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedFragmentRawRows

/-! # The compacted delivery list in the returned signed fragment memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "rs" => D.directory pp lp
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "layout" => FragmentRows.Layout.fromFrame frame out

/-- The fragment scanner on the actual report memory reads the published list
in its entirety and decodes each seven-word row at its original compacted index. -/
theorem ReportWords.returnedRows (h : ReportWords a frame initial written out signed)
    (address : readings placed (frame+8)=raw) (first : frame+112≤raw)
    (stop : raw+7*(rs).length ≤ a.cube.header.header) (count : (rs).length<2^w)
    (fit : ∀ i : Fin (rs).length, ∀ x ∈ (rs)[i.val].words, x<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  have all := FragmentRows.rows_from_published placed frame raw D pp lp out address (by omega) count fit
    (h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide))
    (fun x lx hx => h.geometry x (by omega) (hx.trans_le stop))
  refine ⟨all,fun i => ?_⟩
  have counted : (layout).count=(rs).length := h.compacted_count count
  have inRange : i.val<(List.range (layout).count).length := by simpa only [List.length_range,counted] using i.isLt
  have eq := congrArg (fun ys => ys[i.val]?) all
  simpa only [List.getElem?_map,List.getElem?_eq_getElem inRange,List.getElem_range,Option.map_some,
    List.getElem?_eq_getElem i.isLt,Option.some.injEq] using eq

/-- The actual slotted writer certifies the raw pointer, all seven columns
and the full directory allocation consumed by the reached fragment scan. -/
theorem ReportWords.returnedSlottedRows (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    (List.range (layout).count).map ((layout).row out)=rs ∧
      ∀ i : Fin (rs).length, (layout).row out i.val=(rs)[i.val] := by
  subst frame
  have stop : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨hh,lab,grp,own,pair,host,rec,limit⟩ := a.cube.writer_order
  exact h.returnedRows D pp lp P.pointers.1 P.rawStart stop (by omega) (P.source_words arenaFit)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTemplateSourceSlots

/-! # Original source addresses read by the attained signed template on the frozen history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
open Diagonal DiagonalResidueRAM Branch TeamContraction.ProcessorSlots RoutingISA.Pins GeometryAdvice GeometryFrameEncoding
attribute [local instance] portFintype
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 (prettyPrint := false) "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire staged_old)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0372 (profilePaths_eq)

variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local notation3 (prettyPrint := false) "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ)
    (controls : Fin control → Fin (2^packetWidth))
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local notation3 (prettyPrint := false) "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)


local notation3 (prettyPrint := false) "actualDir" =>
  freeDirectory R r (actual.program.length+rTime) ell tiles g₁ J₁ desc
local notation3 (prettyPrint := false) "hosts" =>
  originalDescriptionRows (compiled).machine seed₀ q actualDir rfl order
local notation3 (prettyPrint := false) "live" => Function.Embedding.refl (Fin (R+1) × Fin tiles)

include pw room hook in
/-- Every public template reference reads the signed original absolute pointer on this
chosen seed and native code. The owner, edge and port order and prefix displacement
all come from that history's sewn network. -/
theorem frozen_template_sourceSlots
    (sizes : ∀ c, guessedSize finalN cells₁ c+
      siteSize finalN cells₁ c (fun v => (rawState v).program.size)+suppliedSize finalN cells₁ c<2^packetWidth)
    (fits : arena+cells*stride<2^packetWidth)
    (extents : ∀ c, suppliedSize finalN cells₁ c+gap+J₁*desc ≤ stride) (j : Fin J₁) :
    (tpl₁).arguments args₁ field₁ (ptr₁ j) = arena+(cells₁ (hosts j)).val*stride+
      (NativeDemands.destination finalN cells₁ edge₁ port₁ actualDir hosts live gap (.inl j)).2 := by
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x wr hm
    seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  have selected := plan.frozen_original_pins G order position W tag sites edges ports table x q actualDir sitePos
  exact SignedFields.template_native_destination (s:=actualShape) actualDir F₂ occupied₁ (fun _ => true) boxes₁ hist₁
    old₁ arena stride gap gadgets digits (.inr true) ((source₂).eval input₁) saved₁ (tpl₁) field₁
    finalN cells₁ (fun v => (rawState v).program) (s₁).rows.site edge₁ port₁ physical sizes hosts live
    (fun i => congrFun selected i) fits extents j

include pw room hook in
/-- On the equal enriched terminal host assignment these same issued reference words
are the addresses of the selected report sources, using the genuine enriched
cell and port order for every prefix. -/
theorem frozen_template_enrichedSourceSlots
    (installed : (seed₀).val.pack.layout = (wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    (∀ c, guessedSize N cells₁ c+siteSize N cells₁ c (fun v => (ps v).program.size)+suppliedSize N cells₁ c<2^packetWidth) →
    arena+cells*stride<2^packetWidth → (∀ c : Fin cells, Nat.le (suppliedSize N cells₁ c+gap+J₁*desc) stride) → ∀ j : Fin J₁,
      (tpl₁).arguments args₁ field₁ (ptr₁ j) = arena+(cells₁ (hosts j)).val*stride+
        (NativeDemands.destination N cells₁ edge₁ port₁ actualDir hosts live gap (.inl j)).2 := by
  intro N ps sizes fits extents j
  have physical := plan.frozen_issued_enriched_rep G order position W tag sites edges ports table x wr hm seeds
    number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q installed
  have selected := plan.frozen_original_pins G order position W tag sites edges ports table x q actualDir sitePos
  exact SignedFields.template_native_destination (s:=actualShape) actualDir F₂ occupied₁ (fun _ => true) boxes₁ hist₁
    old₁ arena stride gap gadgets digits (.inr true) ((source₂).eval input₁) saved₁ (tpl₁) field₁
    N cells₁ (fun v => (ps v).program) (s₁).rows.site edge₁ port₁ physical sizes hosts live
    (fun i => congrFun selected i) fits extents j

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
