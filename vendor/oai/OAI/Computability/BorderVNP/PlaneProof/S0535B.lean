module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0528
public import OAI.Computability.BorderVNP.PlaneProof.S0528B
public import OAI.Computability.BorderVNP.PlaneProof.S0409B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenTaskColumns

/-! # The signed mode sum on the calibrated physical task and frozen verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator RoutingISA.Pins RoutingISA.CompactMachine
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales ResiduePins ResidueIndex ResidueBox TeamSite
open FieldProcessor (Scale freeWidth)
open scoped Classical BigOperators
set_option maxRecDepth 7000
set_option maxHeartbeats 2400000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally rw pinWidth ec axes d : ℕ} {α ξ : ℝ} {K₀ : Type} [Field K₀]
    (cube : FixedCube K₀) (reader : ChosenReader chart (R+1) r mult tally rw pinWidth)

local notation3 (prettyPrint := false) "eval" => signedBody (cube.cubeID paid)
local notation3 (prettyPrint := false) "P" => (signedProgram (cube.cubeID paid)).program
local notation "lib" => siteLibrary SparseExterior.driver
local notation "marker" => fun _ : Fin 8 => some false
local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram paid
local notation3 (prettyPrint := false) "freeLen" => freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)
local notation3 (prettyPrint := false) "ell" => link ξ (R+1) (k+1)

variable (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
    64 32 α ξ r (k+1) R rw ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1)))
        (cube.signedSiteProgram paid) geo.fits ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=TeamScales.link ξ (R+1) (k+1)) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+freeWidth (cube.signedSiteProgram paid) α 32 64 r rw (k+1))) (cube.signedSiteProgram paid) geo.fits
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (valuation entry totals : Fin (R+1) → ℕ) (old : Fin (R+1) → Fin 81 → Word rw)
    (L : Routing.WireLayout (R+1) r (TeamScales.link ξ (R+1) (k+1)))
    {reserve o field : ℕ} (sourceTable : Table (Fin reserve ⊕ Fin 0) o field)
    (boot : Stripe) (bootBits : Fin (R+1) → List Bool) (gap : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "boxCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "bodyCap" => BottomGridBank.bodyBudget boxCap
local notation "H₀" => headerFactor*logWidth r (k+1)
local notation "dB" => seedDescriptionWidth (k+1) r axes d H₀ bodyCap
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=k+1) (reg:=64) physical freeLen ell L.header
local notation3 (prettyPrint := false) "fresh" => StartupArena.next arena+gap
local notation3 (prettyPrint := false) "off" => StartupArena.literal arena/4
local notation3 (prettyPrint := false) "stripeW" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve sourceTable.size o field*rw) r
local notation3 (prettyPrint := false) "stripe" => Allocation.stripe fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "deviceExt" u => Allocation.fields (old u) fresh reserve sourceTable.size o field off stripeW
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (deviceExt u)
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve sourceTable.size o field rw) sourceTable
    (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (arena).literal ell tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) dB
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles H₀
variable (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation3 (prettyPrint := false) "initial" => cube.signedTaskData paid geo arena task origin inputs guesses gates
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "extension" => fun u : Fin (R+1) => deviceExt u
local notation3 (prettyPrint := false) "packets" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation3 (prettyPrint := false) "live" j => (boxPinCodec (pairedTableParameters (k+1) s) reader.rankFits reader.boxFits).encode j
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w:=rw) lib ((k+1)^25+1)

/-- All live columns on the actual calibrated signed-task site. The original
private verifier W and cell-source table are fixed for the full sum. The
frame time, signed branches and failed exterior checks therefore use exactly
the same cutoff and original wires as the eventual wired executions. -/
theorem ChosenReader.frozenTask_columns
    (mode : AllocatedPacketModes eval lib marker geo L.header reader.packetBitCount packets)
    (ok : AllocatedPacketReady eval lib marker geo L.header reader.packetBitCount packets)
    (bad : AllocatedPacketRejects eval lib marker geo L.header reader.packetBitCount packets) :
    let T := reader.frozenSignedData physical P initial geo.fits W pos sites edges ports copies bundles
      headerFactor valuation entry totals old L sourceTable boot bootBits gap
    let sewn := SewnTape.wiring (k:=k) (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical geo.fits
      (T.enrichedFree physical P (k+1) ec ell) indexWidth
    let args := fun u => (arena).unitAddresses adOff (packets u)
    (∀ u, let ad := args u
      ad.Fitted sewn u (packets u) (T.publicWords u) adOff ∧
      packetUnitBudget ad.advice.count rw (sewn.transferFrame u ad.header ad.dst)
        (sewn.pinLayout u ad.ibase ad.hbase ad.starbase) ≤ T.limit.val) ∧
    ∀ j : Index (Fin (Module.finrank (ZMod C.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r),
      signedContraction sewn.slot (live j) = (if (live j)=(live reader.star) then 1 else 0)+
        ∑ ext, ∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u ∧
      ∀ ext, ¬ PositiveExterior sewn args (live j) rw ext →
        (∏ u, positiveMaskedNativeValue sewn eval mac T.publicWords T.registers args (live j)
          T.limit.val T.burst.val ((k+1)^25) ext u)=0 := by
  exact reader.jointSiteColumns (k:=k) eval lib marker geo L valuation entry totals extension dir boot stripe bootBits
    geometryBits strings mode ok bad (fun _ => task.ordinary arena origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepSourceRows

/-! # Report rows on a fixed routed source assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports BorderVNP.Cube Physical Physical.NativeAssignments

/-- The physical layout and all immutable fields of the ordered received cells
match the source cells. Sampled gadget digits and marked use flags are erased. -/
structure SameReportCells {l k : ReportLayout} (cs : List (ReportCell l)) (ds : List (ReportCell k)) : Prop where
  /-- Absolute operands and digit dimensions agree for this team. -/
  layout : l=k
  /-- Clearing the guess fields leaves the same original ordered cell list. -/
  rows : (layout ▸ eraseReportBits cs)=eraseReportBits ds

/-- Reindex physically sampled reports on identical immutable inputs. -/
def SameReportCells.equiv {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) : ReportAssignments cs ≃ ReportAssignments ds := by
  obtain ⟨eq,rows⟩ := same
  subst k
  change eraseReportBits cs=eraseReportBits ds at rows
  exact Equiv.subtypeEquivRight fun _ => by rw [rows]

/-- No chronological count or marked-use bit changes in the reindexing. -/
theorem SameReportCells.equiv_bits {l k : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell k)}
    (same : SameReportCells cs ds) (a : ReportAssignments cs) :
    reportBits ((same.equiv a).val)=reportBits a.val := by
  cases same with
  | mk eq _ => subst k; rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The physical zero pins and report cells belonging to one source path, fixed
before any subtotal claim or observed native history is chosen. -/
structure SourceReports where
  /-- Zero pins at the unfilled host ports of the selected cube. -/
  pins : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Prop
  /-- The reporting team's field widths and its physical input addresses. -/
  layout : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners → Fin (R+1) → ReportLayout
  /-- The received cells in the source's ordinal order. -/
  cells : ∀ q u, List (ReportCell (layout q u))

variable {ar owners} (S : SourceReports ar owners)

/-- All independently sampled reports at the physical source assignment. -/
abbrev SourceReports.actual (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :=
  (u : Fin (R+1)) → ReportAssignments (S.cells q u)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option quotPrecheck false in
local notation "guard" => fun raw => (B raw).pins

/-- Identify the physical host checks and actual immutable per-team reporting rows
with the same source path even when the claimed subtotal fields vary. -/
structure PreparationFrame.SourceAgreement : Prop where
  /-- The true native free-port guard agrees with the source zero pins. -/
  pins : ∀ raw : SharedWords ar decl, ∀ q : Matching ar owners decl raw.val, (B raw).pins q ↔ S.pins q.val
  /-- The physical cells and their source counterparts differ only in their seed guesses. -/
  cells : ∀ (raw : SharedWords ar decl) (q : Subtype ((B raw).pins)) u,
    SameReportCells ((B raw).localRows q u).cells (S.cells q.val.val u)

/-- At this genuine header the full signed preparations are indexed by the
source's compatible pinned cube paths and their original per-team report rows. -/
noncomputable def PreparationFrame.sourceEquiv (agree : F.SourceAgreement fixed S B) :
    (Σ x : HeaderExterior L header, (u : Fin (R+1)) → Returns
      (prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h))
        (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))) (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : {v : Declared ar owners decl // S.pins v.val}, S.actual q.val.val := by
  let convert : PinnedDeclared ar owners decl guard ≃ {v : Declared ar owners decl // S.pins v.val} :=
    Equiv.subtypeEquivRight fun v => by
      let x := (sharedMatchingEquiv ar owners decl).symm v
      exact agree.pins x.1 x.2
  refine (F.returnEquiv fixed id owners B).trans (Equiv.sigmaCongr convert ?_)
  intro q
  let x := (pinnedMatchingEquiv ar owners decl guard).symm q
  exact Equiv.piCongrRight fun u => (agree.cells x.1 x.2 u).equiv

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalMinimumOwnedEquiv

/-! # The actual owned traversal on the already checked least coordinate -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
open scoped BigOperators
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (declaredTeam_eq)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

/-- These premises consist of the true routed buffers, the installed constant operands,
and the decoded declaration and least-coordinate checks. The input declaration has passed the native minimum test. The program constructs
every assignment's native history and recovers the original assignment on every return. -/
noncomputable def SharedWriters.minimumOwnedEquiv (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j)) :
    OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) ≃
      Matching ar owners decl (f.receivedRows g group) := by
  let regs u := (installed u).val.2.1
  let mem u := (installed u).val.2.2
  apply ownedEquiv ar owners decl (f.receivedRows g group) pub mac regs mem
  · intro z
    let F := ownedHistory ar pub mac regs mem z
    have handoff : OwnedHandoff f g src ar decl group template id count F :=
      ⟨fun _ => rfl,fun _ => rfl,banks,spacing,room,table,fp,source,fit,fields,
        fun u => ⟨_,(installed u).property⟩⟩
    obtain ⟨q,obs,_⟩ := writer.recover_owned_minimum ar decl label recv dataWidth group id F
      scheduled symbols handoff copies labels packets least
    exact ⟨q,obs.allocation.symm ▸ obs⟩
  · intro q u
    have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
    have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
      (Routed.physicalShared owners q.val)
    have assigned : group=owners q.val.1 := scheduled.trans
      ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
    have emits := (Routed.encode_shared owners q.val).symm.trans q.property.2
    obtain ⟨words,views⟩ := writer.replayInputs_after_install ar decl group symbols u template id count
      banks spacing (room u) (table u) (fp u) (source u) (fit u) (fields u) (installed u).property
    exact ar.replaySetup owners Fin.valEmbedding q.val u (H u).pub (mem u) decl (f.receivedRows g group)
      shape emits (room u) (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using words)
      (by simpa only [assigned,Function.comp_def,Fin.valEmbedding,Function.Embedding.coeFn_mk] using views)

/-- Read the actual endpoint banks and all selector and tape digits of the
chosen assignment after the minimum check. -/
theorem SharedWriters.minimumOwnedReceipt (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1=firstMinimum (fun j => ∑ pair,decl.2 pair j))
    (z : OwnedRuns ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2)) :
    let E := writer.minimumOwnedEquiv ar decl label recv dataWidth group template id count scheduled symbols
      banks spacing room table fp source fit fields installed copies labels packets least
    let F := ownedHistory ar pub mac (fun u => (installed u).val.2.1) (fun u => (installed u).val.2.2) z
    ObservedOwned ar decl group F owners (f.receivedRows g group) (E z).val := by
  intro E F
  let q := E z
  have known : ObservedOwned ar decl (owners q.val.1) F owners (f.receivedRows g group) q.val := by
    dsimp only [q,E,F]
    unfold SharedWriters.minimumOwnedEquiv
    apply ownedEquiv_receipt
  have shape : Routed.trueDeclaration ar.b ar.s q.val.1=decl := q.property.1
  have same := declaredTeam_eq (R:=R) ar (Routed.trueDeclaration ar.b ar.s q.val.1) label recv dataWidth
    (Routed.physicalShared owners q.val)
  have assigned : group=owners q.val.1 := scheduled.trans
    ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans same)
  exact Eq.mp (congrArg (fun h => ObservedOwned ar decl h F owners (f.receivedRows g group) q.val) assigned.symm) known

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReplayPhysicalRows

/-! # Canonical delivery of a length-correct shared word on the replayed exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem) (raw : SharedWords ar decl)

local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "callMem" => fun u => (F.schedule z.1 u).val.2.2
local notation3 (prettyPrint := false) "callReg" => fun u => (F.schedule z.1 u).val.2.1

/-- Read the same original shared bits after replaying the real route at
the reconstructed exterior, including all choices made by co-owned rows. -/
theorem PreparationFrame.replay_receivedRows :
    readRouteRows F.row F.rows F.group (fun u => (z.2 u).val.2.2) = raw.val := by
  let E := exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess
    F.rows decl fixed header F.length pub mac (fun x u => (F.schedule x u).val.2.1)
    (fun x u => (F.schedule x u).val.2.2) F.initialized F.copies F.emitted F.fitted F.records F.count
    F.dataCount F.room F.frame
  exact congrArg Subtype.val (E.apply_symm_apply raw)

/-- The inverse pre-call route has a genuine delivered-row witness on its own
receiver. Its instruction operands, both final banks and all shared words
match the issued native returns before the constant table is installed. -/
theorem PreparationFrame.replayDelivery :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val := by
  obtain ⟨H,f,tab,row,_,writer,endState,pinned,read⟩ :=
    (F.initialized z.1).ownedDelivery (mac z.1) callReg z.2
      (F.emitted z.1) (F.fitted z.1) F.records F.count F.room
  exact ⟨H,f,tab,row,writer,endState,pinned,(read F.group).trans (F.replay_receivedRows fixed raw)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
