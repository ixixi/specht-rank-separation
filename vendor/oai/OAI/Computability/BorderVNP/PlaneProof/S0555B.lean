module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0547B
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0548
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0545
public import OAI.Computability.BorderVNP.PlaneProof.S0490B
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0467B
public import OAI.Computability.BorderVNP.PlaneProof.S0339

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenOriginalDirectoryTransport

/-! # Transporting evidence on the original cell directory -/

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


local notation3 (prettyPrint := false) "originalGeometry₁" => plan.issuedOriginalGeometry G order position W tag sites edges ports table x
  wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf
local notation3 (prettyPrint := false) "norm[" orig "]" => plan.originalIssuedDirectory G order position W tag sites edges
  ports table x wr hm number widths ord fit actual count cellNumber vf cf hg short extend q dir sitePos cellPos
  arena stride gap desc gadgets digits hs hf orig

attribute [local irreducible] roster directory List.length

set_option backward.isDefEq.respectTransparency true in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
/-- A property of the cell directory on the original geometric history is
equivalent to the same property after normalizing the emitted anchor rows.
The property may use the arity of either roster. -/
theorem original_directory_transport
    (originals : boxes₁ = originalBoxes entry₁ known₁)
    (P : ∀ {k : ℕ}, SiteWords.Directory (Fin k) (Fin J₁) (cells+1) → Prop) :
    (P (originalGeometry₁).directory ↔ P (norm[originals]).val) ∧
      (P (originalGeometry₁).directory ↔ P directory₁) := by
  have normalized : P (originalGeometry₁).directory ↔ P (norm[originals]).val := by
    dsimp only [issuedOriginalGeometry, OriginalGeometry.directory, originalIssuedDirectory]
    exact Iff.rfl
  refine ⟨normalized,normalized.trans ?_⟩
  exact (congrArg (fun d => P d) (norm[originals]).property.symm).to_iff

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReferenceDeclaredGroup

/-! # The native reference group's owner on every matching declared selector -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows JointHeader
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (declaredTeam_eq)

variable {R r t pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {wire : WireLayout (R+1) r link} (ar : CubeArena.Layout) {decl : LengthDeclaration ar.n ar.header.d}
    {header : List Bool} {pin : Fin pins → Bool} {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    {A : Type*} [Fintype A] (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (recv : A → Fin ar.cells) (width : A → ℕ)

local notation "who" => greedyOwner R ar.b ar.s label recv width

/-- The declaration stored in the reference frame suffices to identify the
group on every routed selector in its fibre: the field may vary across
declarations, while the selector may vary within one declaration. -/
theorem PreparationFrame.groupMap (scheduled : F.group=declaredTeam ar decl label recv width R)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property
  have owner := declaredTeam_eq (R:=R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv width
    (Routed.physicalShared who q.val)
  exact scheduled.trans ((congrArg (fun d => declaredTeam ar d label recv width R) shape).symm.trans owner)

/-- Read the actual group numbers in the installed reference RAM and use
the native scheduler's image of the advertised rows. This identifies the
owner on the exact selected routed tuple before using a post-call receipt. -/
theorem PreparationFrame.groupMap_of_stored {head : ℕ} {before after : ℕ → ℕ}
    (result : GroupWeights.ScheduleResult (LocalRow.weightLayout ar head decl.1.val)
      (LocalRow.teamLayout ar R) before after)
    (image : GroupWeights.PhysicalImage (LocalRow.weightLayout ar head decl.1.val) before ar.header.blocks ar.b
      ar.K ar.h decl label recv width)
    (stored : ∀ g : Fin ar.header.d, after (ar.ownerBase+g.val)=(F.group g).val)
    (q : Declared ar who decl) : F.group=who q.val.1 := by
  apply F.groupMap ar label recv width _ q
  exact declared_owner_of_native_schedule result decl label recv width image F.group stored

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedCallPlacement

/-! # Actual sparse placement at every selected global ordinal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing Packing.Inherited CellSparse DiagonalTallyCellReports RoutingISA
open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open CellSparse.Packet CellSparse.Packet.Source RoutingISA.CellPacket

variable {D n d blocks b h K teams slots : ℕ} {P Orig E : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} (B : CoreDirectory N n d blocks b h K teams)

/-- Read the returned directory at exactly the total global lookup used by the
sparse producer. The published start and stop markers supplied by the native
geometry are the addresses of the same placed packet. -/
theorem CoreDirectory.nativeCallPlacement
    (geometry : SiteWords.Directory (Fin slots) Orig (B.cells+1)) {p chunk dest header : ℕ}
    (ptr : Orig → E) (args : E → ℕ) (ram : ℕ → ℕ) (publication : Published geometry p chunk dest header ptr args ram)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (ext scratch burst : Fin (B.cells+1) → ℕ)
    (bytes : Fin (B.cells+1) → List Bool) (address : ∀ i, args (ptr i)=slot i)
    (parsedOwner publishedOwner : Fin B.siteRows → ℕ)
    (occupied : ∀ v, parsedOwner (B.siteID v)=publishedOwner (B.siteID v))
    (layout : ReportLayout)
    (returned : ∀ c : Fin B.cells,
      (geometry.privateWires c.castSucc=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val ∧
        geometry.reports c.castSucc=countFields (FinalCell.countBase N (fun v => (B.cell v).val)
          (fun v => (B.programs v).program) c.val) layout.gadgets layout.countWidth) ∧
      ∀ addr pb db eb sc bu bs, (geometry.placed c.castSucc header addr fs pb db eb sc bu bs).directory =
        FinalCell.directory publishedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
          (fun v => (B.programs v).program) c.val (geometry.reports c.castSucc))
    (hf : B.cells+1+geometry.words.length+(B.cells+1)≤2^p)
    (hs : B.cells+1+(Schema.coords (geometry.referenceRows ptr).length).length+(B.cells+1)≤2^chunk)
    (c : Fin B.cells) :
    let rows := atRanges (dest:=dest) (H:=header) geometry ptr hf hs ram slot fs ext scratch burst bytes
    let pl := Terminal.placeAt rows c.val
    CellMemory pl (pl.publicBase+((Supplement.prefixParts pl).flatMap Part.publicBuffer).length)
        (descriptorBank dest p+ram (descriptorBank dest p+(2^chunk+(Markers.stop hs c.castSucc).val))) ram ∧
    pl.directory=FinalCell.directory parsedOwner N (fun v => (B.cell v).val) B.siteID B.edgeID B.portID
      (fun v => (B.programs v).program) c.val (countFields
        (FinalCell.countBase N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val)
        layout.gadgets layout.countWidth) ∧
    pl.privateWires=FinalCell.privateBits N (fun v => (B.cell v).val) (fun v => (B.programs v).program) c.val := by
  intro rows pl
  obtain ⟨_,_,read,shape⟩ := B.nativePublishedRows geometry ptr args ram publication slot fs ext scratch burst bytes
    address parsedOwner publishedOwner occupied layout returned
  have same : pl = rows c.castSucc := congrArg rows (Fin.ext (Nat.min_eq_left c.isLt.le))
  rw [same]
  exact ⟨read _,shape c⟩

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedSparseCall

/-! # The pre-call resource certificate on every received report proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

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

include b paid in
/-- The received cell and its actual tape length suffice for both the native
producer's burst bound and the residual private-call clock, before the individual
count digits or marked uses are validated. -/
theorem ReceivedBounds.scheduledArgument
    (hn : 1≤n) (hr : 1≤r) (hH : 9≤H) (hm : M≤TeamScales.width n (1/5)) (he : E≤TeamScales.width n (1/4))
    (hw : 0<w) (hwn : w≤n) (digits : high.size+1≤B*(logWidth r n+1)^j) (size : 3*M+Z≤4*(M+E+1)^3)
    (field : SparseExterior.Field) (sorted : SparseExterior.Ordered field.width 0 field.spans)
    (pos : ∀ s ∈ field.spans, 0<s.bits.length)
    (supplied : field.width=suppliedSize N (fun v => (cell v).val) (c).val)
    (length : field.tail.length=((R.cells u).get i).tailWidth)
    (placed : CellPacket.Placed Origin) (extra : List Record)
    (seen : SparseExterior.logicalCell placed extra field =
      FinalCell.withWiring (input field.values) (supplements cursor ((origins c).map bundle))) :
    let logical := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input logical.directory logical.privateWires field.bytes)).length≤TeamScales.width n (1/2) ∧
      logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires field≤n^25 := by
  obtain ⟨total,room,tail,boxes⟩ := b.fieldInputs R N cell siteID owner state host bundle origins u i field supplied length
  exact FinalCell.scheduled_placed_call (Diagonal.sparseCellBudget_of_privateCalls paid) hn hr hH hm he hw hwn
    digits size N (fun v => (cell v).val) siteID edgeID portID owner (fun v => (state v).program) (c).val
    (layout u).gadgets (layout u).countWidth field b.ownerID b.incoming b.schema (b.publicLoad c) (b.expandedLoad c)
    (b.gadgetCount u) (b.countWidth u) (b.widthBound u) sorted pos (fun v _ => b.scalars v) (fun v _ => b.rowSize v)
    b.tableSize b.split ((origins c).map bundle) total supplied tail room boxes placed extra seen

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedIssuedReportBodies

/-! # The receiving team's genuine original boxes on its signed sparse report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalTallyCellReports CellSparse.Packet.Source
open RoutingISA.TypedTaskBuilder RoutingISA.SignedTaskArena FiniteEvaluator CellPacketGeometry.SiteWords

/-- Convert the signed report's actual received bundle array and the original
geometry's owner map to the opaque-byte premise at all reached global cell
addresses. The sample value of the report does not affect this implication. -/
theorem ReceivedRows.reported_originals {w description T J ctl : ℕ} (a : SignedTaskArena.Layout)
    {layouts : Fin T → ReportLayout} (R : ReceivedRows layouts a.cube.cells) (u : Fin T)
    (scan : CellControlRows.Layout) (raw : ℕ → ℕ) (count : scan.cells=a.cube.cells)
    (size : scan.before raw scan.cells=(R.cells u).length)
    (ordinal : ∀ i : Fin (R.cells u).length, ((R.cells u).get i).number=globalCell scan.toLayout raw i.val)
    (home : Fin J → Fin a.cube.cells) (source : Fin J → ReportBundle)
    (roster : ∀ i : Fin (R.cells u).length,
      ((R.cells u).get i).bundles=(Packing.BundleDirectory.sourceRows home (R.order ⟨u,i⟩).val).map source)
    {Tag : Type} (G : Directory Tag (Fin J) (a.cube.cells+1))
    (originals : ∀ c : Fin a.cube.cells, ∀ j, Sum.inr j∈G.cellBoxes c.castSucc → home j=c)
    {pub : Arg → Word w} {entry : Memory w} {mac : TeamOpcode.Macros w 8} {regs : RoutingISA.Bank w}
    (H : OpenSuffix.Inputs) (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112≤a.cube.header.header) (opened : Returns OpenSuffix.code pub mac regs entry)
    {axis : Fin (a.cube.n+1)} {q : ReportCursor}
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter (pub 0).val ctl axis) (layouts u) (R.cells u) q)
    (seed : PreparedReportInput pub opened.val.2.2 (R.cells u) q description)
    (run : Returns prepareCellReports pub mac opened.val.2.1 opened.val.2.2)
    (intervals : SiteIntervals (R.cells u) description a.cube.cellStride)
    (hostImage : ∀ j, (∃ c∈R.cells u,c.number=(home j).val) →
      (source j).delivered (layouts u) description (OpenSuffix.hostImage (pub 0).val (readings entry)) ∧
        (source j).SiteRoom (layouts u) w description) :
    ∀ c : Fin a.cube.cells, scan.owner raw c.val=scan.team → ∀ j, Sum.inr j∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings run.val.2.2) (source j).header.siteSlot (layouts u).fieldWidth (source j).factors := by
  intro c mine j selected
  have below : c.val<scan.cells := by rw [count]; exact c.isLt
  let i : Fin (R.cells u).length := ⟨scan.before raw c.val,(scan.toLayout.before_strict raw below mine).trans_eq size⟩
  have localCell : R.order ⟨u,i⟩=c := by
    apply Fin.ext
    exact (R.number u i).symm.trans ((ordinal i).trans (global_at scan.toLayout raw below mine))
  have owner := originals c j selected
  have present : source j∈((R.cells u).get i).bundles := by
    rw [roster i,localCell]
    exact List.mem_map.mpr ⟨j,Packing.BundleDirectory.mem_sourceRows.mpr (congrArg Fin.val owner),rfl⟩
  obtain ⟨word,room⟩ := hostImage j ⟨(R.cells u).get i,List.get_mem ..,
    (R.number u i).trans ((congrArg Fin.val localCell).trans (congrArg Fin.val owner).symm)⟩
  exact a.host_to_report_body H ready placed first opened alloc seed run intervals i (source j) present word room

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
