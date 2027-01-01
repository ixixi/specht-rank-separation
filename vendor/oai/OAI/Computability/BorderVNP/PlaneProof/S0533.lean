module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0355
public import OAI.Computability.BorderVNP.PlaneProof.S0527
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0525
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPublishedMeanRows

/-! # The public traffic rows of the signed network after actual directory publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM TeamContraction ProcessorSlots PackedHistoryCircuit Packing RoutingOutputs Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical Packing.Directory BorderVNP.Cube
open Cube.Physical Cube.MeanChoice Cube.LabelIndex
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0527 (transfer_rows)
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

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 850000 in
/-- The real returned private-placement RAM determines every label input. Its
data receiver and width are the original signed demand row's receiver and
width, independently of the chosen physical exterior. The sparse IDs and the
canonical numerical cell enumeration address the hardware directory itself. -/
theorem signed_published_mean_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    list = rows ∧ ∃ (count : (geometry).cells=a.cells) (ep : Endpoints geometry published)
      (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount) (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
      RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
        (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have chosen := FiniteDiagonal.slotted_label_placement a dir N cell aux siteID edgeID portID F x net ids wireFit
    hk wordFit positive original live liveWidth pub base origin gap before mid write img placed fit hdr scratch
    originFits teams procs fields literal cells stride
  obtain ⟨count,ep,edges,data,receiver,cellID,network⟩ := chosen
  exact ⟨same,count,ep,transfer_rows N cell list rows same recv
    (NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds) geometry published count ep
    ⟨count,ep,edges,data,receiver,cellID,network⟩⟩

include net ids wireFit hk wordFit positive liveWidth in
set_option maxHeartbeats 950000 in
/-- The common input rows retain the particular occupied cable slot used
by the original signed packet at each crossing.
All four directory pointers/counts are read from the actual published RAM. -/
theorem signed_published_cable_rows {I : Type} [Fintype I] {sc : I → Fin a.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {pins}
    (write : SlottedWriter a dir pp lp pins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (placed : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin a.cables a.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates ≤ origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : a.cells≤2^w) (stride : a.cellStride≤2^w) :
    (geometry).cables=origin ∧ (geometry).cableCount=a.cables ∧ (geometry).deliveries=base ∧
      (geometry).deliveryCount=(list).length ∧ ∃ (count : (geometry).cells=a.cells)
        (ep : Endpoints geometry published) (edges : N.CrossingEdge cell ↪ Fin (geometry).cableCount)
        (data : Fin (list).length ≃ Fin (geometry).deliveryCount),
        (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables geometry published ep) (finCongr count.symm) (edges.sumMap data.toEmbedding) := by
  have same := NativeDemands.rows_eq_native N cell edgeID portID dir original live gap aux siteID F x
    head origin (readings before) (readings mid) net ids wireFit bounds liveWidth img placed fit
  have num : (rows).length ≤ dir.candidates := dir.directory_length_le pp lp
  have low : head+112 ≤ base := write.rawStart
  have early : head+11<origin := by omega
  have src : readings before (head+8)=base :=
    (private_before_ends placed _ (by dsimp [bases]; omega)).symm.trans write.pointers.1
  obtain ⟨ca,cc,de,rc,cn⟩ := chooser_header (readings before) mid rows hdr src early (by omega) placed (by omega)
  change (geometry).cables=origin at ca
  change (geometry).cableCount=a.cables at cc
  change (geometry).deliveries=base at de
  change (geometry).deliveryCount=(rows).length at rc
  change (geometry).cells=a.cells at cn
  let named : LabelIndex.Layout :=
    {geometry with cables:=origin,cableCount:=a.cables,deliveries:=base,deliveryCount:=(list).length,cells:=a.cells}
  have dataCount := rc.trans (congrArg List.length same.symm)
  have unchanged (l : LabelIndex.Layout) (v e u t c : ℕ) (h₁ : v=l.cables) (h₂ : e=l.cableCount)
      (h₃ : u=l.deliveries) (h₄ : t=l.deliveryCount) (h₅ : c=l.cells) :
      {l with cables:=v,cableCount:=e,deliveries:=u,deliveryCount:=t,cells:=c}=l := by
    subst_vars
    rfl
  have numbered : named=geometry := unchanged _ _ _ _ _ _ ca.symm cc.symm de.symm dataCount.symm cn.symm
  have shortRows : base+7*(list).length ≤ origin :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left 7 ((congrArg List.length same).le.trans num)) base).trans scratch
  let wordsFit (rs : List Directory.Row) := ∀ i : Fin rs.length,∀ j ∈ rs[i.val].words,j<2^w
  have rawFits : wordsFit list := (congrArg wordsFit same).mpr
    (FiniteDiagonal.slotted_row_words write teams procs fields literal cells stride)
  obtain ⟨ep,data,model⟩ := NativeDemands.published_placement named N cell aux siteID edgeID portID F x net ids
    wireFit hk wordFit positive dir original live liveWidth bounds head gap (readings before) mid img placed fit
    rfl (by change head+9<origin; omega) (by change head+9<base; omega)
    (Or.inr shortRows) rawFits
  let image (names : LabelIndex.Layout) (rs : List Directory.Row) :=
    ∃ (count : names.cells=a.cells) (ep : Endpoints names (readings (ISA.publish mid head base rs)))
      (edges : N.CrossingEdge cell ↪ Fin names.cableCount) (data : Fin (list).length ≃ Fin names.deliveryCount),
      (∀ e, (edges e).val=(edgeID e.val).val) ∧
        RowPlacement (networkRows N cell recv (fun i : Fin (list).length => list[i.val].width))
          (fromTables names _ ep) (finCongr count.symm) (edges.sumMap data.toEmbedding)
  have fixed : image named list := ⟨rfl,ep,CableTriples.wireOrd N cell edgeID,data,fun _ => rfl,model⟩
  exact ⟨ca,cc,de,dataCount,(congrArg₂ image numbered same).mp fixed⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedIssuedReportFrame

/-! # The issued report frame on the original frozen signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally ScheduleClock Packing GeometryAdvice
open TeamContraction TeamContraction.ProcessorSlots DiagonalTallyAllocation DiagonalTallyCellReports

variable {w R n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (active : (U u).Prefix a.id) {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {next : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin a.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    (slot : SlottedWriter a.cube dir pp lp pins (U u).pub slotted next host key sizes)
    {head : ℕ} (atHead : head=readings (U u).pub 0)
    {frame : BroadcastFrame} {old : Fin 81 → Word w} {gates bits off ell tail depth : ℕ}
    {history : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast a.cube.n a.cube.header.d a.cube.header.cap}
    {X : ℕ}

local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "vr" => visits a.id U active
local notation3 (prettyPrint := false) "fresh" => next+7*dir.candidates
local notation3 (prettyPrint := false) "live" => dir.teams*dir.sites
local notation3 (prettyPrint := false) "ordinary" => PackedHistoryCircuit.TerminalCells.signedGridOutputCount
  a.cube.cables a.cube.cells dir.entries live 37 tail
local notation3 (prettyPrint := false) "words" => ordinary+(2^depth+2^depth)
local notation3 (prettyPrint := false) "dest" => Allocation.dest fresh history.length gates words bits
local notation3 (prettyPrint := false) "ctl" => RoutingOutputs.controlsBase dest a.cube.cables a.cube.cells dir.entries live
local notation3 (prettyPrint := false) "offsets" => (RoutingOutputs.bases dest a.cube.cables a.cube.cells dir.entries).ends
local notation3 (prettyPrint := false) "rows" => (dir.directory pp lp).length
local notation3 (prettyPrint := false) "installed" => Directory.ISA.publish slotted head next (dir.directory pp lp)

set_option maxRecDepth 6500
set_option maxHeartbeats 1800000

include atHead slot in
/-- Apply the arbitrary-prefix opening on the same publisher that ran at
this team. The frozen packet includes the two marked banks after its
ordinary sections. Its native slot pointer, size and endpoints all come
from the returned source before the report was guessed. -/
theorem issued_from_pinned_writer
    (room : SignedPrep.PinnedRawInput (ar:=a.cube) (D:=dir) (pp:=pp) (lp:=lp) («pub»:=pub)
      (slotted:=slotted) (base:=next) frame old fresh gates words bits off ell ctl history claims pad raw R X)
    {inputs guesses readerGates : ℕ} (endFits : a.endAddress w inputs guesses readerGates < 2^w)
    {L : ReportLayout} {cs : List (ReportCell L)} {cur : ReportCursor} {description : ℕ} {bl : CellBanks.Layout}
    (seed : PreparedReportInput pub (vr).controls.val.2.2 cs cur description)
    (alloc : ReportAllocation a.before a.after bl L cs cur) (bank : bl.bankStart=a.cube.cellBank)
    (opening : ∀ prof gateBound outputs outWidth suffix query guess read : ℕ,
      dest=Allocation.dest fresh prof gateBound outputs outWidth →
      a.cube.header.header=Allocation.stop fresh prof gateBound outputs outWidth w →
      PackedHistoryCircuit.TerminalCells.signedGridOutputCount a.cube.cables a.cube.cells dir.entries live 37 suffix ≤ outputs →
      a.endAddress w query guess read < 2^w → readings slotted (head+8)=next →
      rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows →
      LabelIndex.Endpoints (LabelIndex.layout head (readings installed)) (readings installed) →
      ∀ {b : CellBanks.Layout} {l : ReportLayout} {cells : List (ReportCell l)} {cursor : ReportCursor} {desc : ℕ},
        PreparedReportInput pub (vr).controls.val.2.2 cells cursor desc →
        ReportAllocation a.before a.after b l cells cursor → b.bankStart=a.cube.cellBank →
        IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows) :
    IssuedReportFrame a pub (vr).reports.val.2.2 offsets ctl rows ∧ rows ≤ a.cube.maxRows := by
  have count : rows+a.cube.header.d.choose 2 ≤ a.cube.maxRows := room.records
  refine ⟨?_,(Nat.le_add_right ..).trans count⟩
  apply opening history.length gates words bits tail inputs guesses readerGates rfl
    (congrArg CubeHeaderInstall.Inputs.header room.geometry) (Nat.le_add_right ..) endFits _ count _ seed alloc bank
  · rw [atHead]
    exact slot.pointers.1
  · rw [atHead]
    exact room.labels.endpoints

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedReportNetwork

/-! # Native cable bounds in the returned report's offsets pointer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock.IssuedReportFrame

open VPVNP.BurstRAM Packing.RoutingOutputs

/-- The directory offsets in the report and its control pointer come from its registered network size.
An equality of task layouts identifies these two pointers with those computed from
the physical network at the original site. -/
theorem atPhysicalAddresses {w : ℕ} {physical task : SignedTaskArena.Layout}
    (same : physical = task) {pub : Arg → Word w} {m : Memory w} {origin entries ports rows : ℕ}
    (reported : IssuedReportFrame task pub m (bases origin task.cube.cables task.cube.cells entries).ends
      (controlsBase origin task.cube.cables task.cube.cells entries ports) rows) :
    IssuedReportFrame task pub m (bases origin physical.cube.cables physical.cube.cells entries).ends
      (controlsBase origin physical.cube.cables physical.cube.cells entries ports) rows := by
  subst physical
  exact reported

open Lean Meta Elab Term in
/-- Read the public bank, native addresses and memory from the returned report
itself so elaboration keeps the same occurrence. -/
elab "issuedAtPhysicalNetwork%" same:term:max report:term:max : term => do
  let same ← elabTerm same none
  let report ← elabTerm report none
  let some layouts ← whnfUntil (← inferType same) ``Eq
    | throwError "expected equality of native task layouts"
  let some frame ← whnfUntil (← inferType report) ``IssuedReportFrame
    | throwError "expected a returned native report frame"
  let fields := frame.getAppArgs
  let some ends ← whnfUntil fields[4]! ``Bases.ends | throwError "expected the directory's offsets pointer"
  let some rectangle ← whnfUntil ends.getAppArgs.back! ``bases | throwError "expected native routing addresses"
  let some controls ← whnfUntil fields[5]! ``controlsBase | throwError "expected the native control pointer"
  let layout := layouts.getAppArgs
  let base := rectangle.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``atPhysicalAddresses)
    #[fields[0]!, layout[1]!, layout[2]!, same, fields[2]!, fields[3]!, base[0]!, base[3]!,
      controls.getAppArgs.back!, fields[6]!, report]

end RoutingISA.Evaluator.ScheduleClock.IssuedReportFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOriginalCellOwner

/-! # Original delivery keys in the signed native packet's real cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet CellSparse.Packet.Source Packing.Inherited FrozenTape SiteWords LiveWords

/-- The opaque keys of an arbitrary native directory with the mixed scheduled roster
are exactly the entries at the corresponding real cell. Public paid-factor boxes
may occur on all other anchor rows. -/
theorem directory_original_owner {a C cap d t J : ℕ} {R B U V E : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box (Fin J)))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C)
    (off box : Fin a → ℕ) (entry : Fin J ↪ Fin a) (known : Fin a → List (List Factor))
    (rosterEq : boxes = originalBoxes entry known) (c : Fin C) (j : Fin J) :
    Sum.inr j ∈ (directory S L boxes sh lh priv rep args x y cells off box).cellBoxes c.castSucc ↔
      cells (entry j) = c := by
  subst boxes
  rw [← originalDelivery_mem S L entry known sh lh priv rep args x y cells off box c j,
    List.mem_filterMap]
  constructor
  · intro h
    exact ⟨.inr j,h,rfl⟩
  · rintro ⟨b,h,read⟩
    cases b with
    | inl _ => cases read
    | inr b => cases read; exact h

end CellPacketGeometry.History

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
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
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
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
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

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire)
variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
variable {tagCap : ℕ} (arena stride gap desc gadgets digits : ℕ)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁

local notation3 (prettyPrint := false) "original" => originalDescriptionRows (compiled).machine seed₀ q publicDir rfl order

local notation3 (prettyPrint := false) "entry₁" => (original).trans (s₁).rows.site
local notation3 (prettyPrint := false) "known₁" => historyRoster S (d+1) number (fun _ => []) T

/-- The mixed scheduled roster and its decoded host cells on the actual frozen word. -/
abbrev FrozenOriginalInputs : Prop :=
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j)

/-- All original-box memberships in the real published native directory. -/
abbrev FrozenOriginalReceivers : Prop :=
    ∀ c : Fin cells, ∀ j : Fin J₁, Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c

include seeds count hg short pw room hook in
/-- The actual frozen word implements both inputs to the private-box receiver.
Its mixed roster uses the true retained-site embedding, and the terminal field
decodes each embedded row at the geometric cell used by the signed bank. -/
theorem frozen_prepared_original_inputs :
    boxes₁ = originalBoxes entry₁ known₁ ∧
      ∀ j : Fin J₁, cell₁ (entry₁ j) = cells₁ (original j) := by
  refine ⟨scheduledBoxes_eq publicDir plan.compiled seed₀ rfl order (fun _ => rfl)
    (Boundary.seedState_rows S G d order position copies table geom).1 q number sitePos,?_⟩
  have physical := (plan.frozen_signed_packet_geometry G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q).2.1
  intro j
  exact TerminalTable.cell_live F₂ finalN cells₁ (s₁).rows.site edge₁ port₁ (fun v => (rawState v).program)
    cellPos physical (original j)

include seeds pw room hook in
/-- On the native word for this history, the prepared directory places the key of
each original private description in precisely the cell of its actual retained site. -/
theorem frozen_prepared_original_receiver (c : Fin cells) (j : Fin J₁) :
    Sum.inr j ∈ (directory₁).cellBoxes c.castSucc ↔ cells₁ (original j) = c := by
  have inputs := plan.frozen_prepared_original_inputs G order position W tag sites edges ports table x
    wr hm seeds number widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos
  have mem := directory_original_owner scp final₁ boxes₁ hs hf priv₁ reports₁ args₁
    ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ entry₁ known₁ inputs.1 c j
  exact mem.trans (congrArg (· = c) (inputs.2 j)).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
