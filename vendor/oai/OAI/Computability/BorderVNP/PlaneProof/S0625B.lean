module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0607B
public import OAI.Computability.BorderVNP.PlaneProof.S0613
public import OAI.Computability.BorderVNP.PlaneProof.S0601
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0613B
public import OAI.Computability.BorderVNP.PlaneProof.S0589
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0592B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedApplication

/-! # Calendar operands for issuing the original registered prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open Diagonal.ExternalSew GridHosts
open scoped Classical BorderVNP.Epoch.Cube


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
attribute [local instance] portFintype
attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8200
set_option maxHeartbeats 4400000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute tape₁ order₁ position Unit).choose
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "frame₁" => fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val
local notation3 (prettyPrint := false) "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "ids" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "labelIDs" => (ParseTable.numberedLabelEquiv ord l size₁).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "bounds" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "seeds" => fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val
local notation3 (prettyPrint := false) "words" => (geoSeed).eval x₁
local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index
local notation3 (prettyPrint := false) "coreAt(" vs "," h ")" =>
  (plan₁).signedCoreDirectory prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p.privateGap
local notation3 (prettyPrint := false) "calcOrigin" =>
  Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
local notation3 (prettyPrint := false) "cells₁" => Fintype.card (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "arena₁" => (RoutingISA.CubeArena.selectedSizes arenaBase
  (BorderVNP.Cube.alphabet scales.α (l+1)) ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1))
  cells₁ ((boundary S (d₁+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) (d₁+1)))
  (dir₁).candidates (R₁+1) r₁ (l+1) cap₁).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task₁" => SignedTaskArena.Layout.mk arena₁ (cube.cubeID paid) (selectedTask).p
local notation3 (prettyPrint := false) "ctl(" o ")" => Packing.RoutingOutputs.controlsBase o (arena₁).cables cells₁
  (dir₁).entries ((R₁+1)*tiles)
local notation3 (prettyPrint := false) "report(" fr "," o ")" =>
  DiagonalTallyAllocation.reportLayout (task₁).before (task₁).after fr (ctl(o))
    (task₁).p.parameters (task₁).p.siteWidth (task₁).p.bodyCap (arena₁).stop
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," o ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ (fun _ => (initial₁).frame) (fun _ => o) (Subtype.val rt)
local notation3 (prettyPrint := false) "frameAt(" u ")" => ((selectedSites).publicWords u 0).val

open DiagonalTallyAllocation
local notation3 (prettyPrint := false) "queryCount" => Fintype.card (Board.Physical (pairedTableParameters (l+1) size₁) (budget₁+6) w₁ scalarIDs)
local notation3 (prettyPrint := false) "guessCount" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) size₁))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

set_option cleanup.letToHave false in
/-- The exact inputs used by the chosen source registration at a team: the
allocated row and each of its marks, all continuation addresses, replay
space, and the scalar IDs and maximum count for the issued directory. -/
theorem SignedCalendarAt.frozenIssuedApplication
    (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (values : matrices) (hist : histAt(values)) (route : (coreAt(values,hist)).Route cube.width)
    (u : Fin (R₁+1)) (axis : Fin (cube.pred+1)) :
    let fr := frameAt(u)
    let eqF := (cal.frozenSites_frame grid qpos position chart reader chargeFit u).symm
    let castFrame := congrArg (fun j => report(j,origin₁)) eqF
    let r := (rowsAt(values,hist,route,origin₁)).atLayout castFrame
    ReportAllocation (task₁).before (task₁).after ((arena₁).cellWriter fr (ctl(origin₁)) axis)
        (report(fr,origin₁)) (r.cells u) (task₁).after.reportCursor ∧
      (∀ c ∈ r.cells u, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w₁ ∧ g.place<w₁) ∧
      (task₁).FinishAddresses initial₁ (ctl(origin₁)) (task₁).cube.header.profile (task₁).cube.n
        (task₁).cube.header.d (task₁).cube.header.cap w₁ w₁ queryCount guessCount reader.gates ∧
      CubeConstants.valueBound (task₁).id < 2^w₁ ∧ (task₁).cube.ReplayRoom w₁ (initial₁).frame ∧ (directory₁).candidates ≤ (task₁).cube.maxRows ∧
      ∀ e : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
        (task₁).id e = (Fintype.equivFin scalarIDs (Sum.inr e)).val := by
  intro fr eqF castFrame r
  have banks := cal.issuedReportAllocation grid qpos position chart reader chargeFit values hist route u axis
  have placement := cal.frozenIssuedPlacement grid qpos position chart reader chargeFit
  have taskEq : selectedTask = task₁ := by
    rw [cal.frozenTask_eq_selected grid qpos position chart reader chargeFit]
    rfl
  have limits := cal.frozenBuilderRoom grid qpos position chart reader chargeFit oper.routing
  have addresses := cal.frozenIssuedFinishAddresses grid qpos position chart reader chargeFit oper.post
  change (selectedTask).FinishAddresses _ _ _ _ _ _ _ _ _ _ _ at addresses
  rw [taskEq] at addresses limits
  have control : Packing.RoutingOutputs.controlsBase origin₁ (arena₁).cables (arena₁).cells
      (directory₁).entries ((directory₁).teams*(directory₁).sites) = ctl(origin₁) := by
    rw [placement.1]
    rfl
  rw [control] at addresses
  have cap := placement.2.2.2.1
  rw [taskEq] at cap
  have bound : (directory₁).candidates ≤ (task₁).cube.maxRows := by
    rw [placement.1]
    exact cap
  exact ⟨banks.1,banks.2,addresses,oper.dictionary,limits.2.2.1,bound,fun _ => rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateOwnedReadback

/-! # The owned lookup and copied subtotal from the candidate's actual signed publisher -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace TeamContraction

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0566 (runAt)
open PackedHistoryCircuit
open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

variable (publication : F.LookupPublication sa) (template : Frame)
local notation3 (prettyPrint := false) "entries" =>
  (publication.directory.directory publication.privatePlacement publication.livePlacement).length
local notation3 (prettyPrint := false) "slots" => entries+sa.cube.header.d.choose 2
local notation3 (prettyPrint := false) "pack" =>
  CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
local notation3 (prettyPrint := false) "ids" =>
  CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s

open PackedHistoryCircuit LocalRow Crossing

include template in
/-- The recovered shared transmission installs the lookup deck and preserves the
subtotal of the chosen candidate on its very same owned return. All private
report guesses use the one public candidate writer and the original signed
packet. -/
theorem PreparationFrame.sourceEquiv_candidateOwnedReadback
    {X : ℕ} {D₀ : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast sa.cube.n sa.cube.header.d sa.cube.header.cap} {representative : ℕ → Fin (R+1)}
    {group₀ : Fin sa.cube.header.d → Fin (R+1)} {base₀ receiving : ℕ} {pins₀ : Pins.Layout}
    {fields₀ : Pins.ProcessorFields pins₀} {copy : BroadcastFrame} {guess : ℕ → Bool}
    {I : Type*} [Fintype I] {host : I → Fin sa.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {depth : ℕ} {P A : Type*} {bits : P → ℕ} {N : Crossing.Network depth P bits} {cell : N.Site → Fin sa.cube.cells}
    {recv : A → Fin sa.cube.cells} {amount : A → ℕ} (u : Fin (R+1))
    (candidate : CandidateSite (X:=X) sa.cube D₀ pp lp word representative decl group₀ base₀ receiving
      pins₀ fields₀ copy guess (pub z.1 u) (mac z.1 u) (reg z.1 u) (mem z.1 u) host key sizes N cell recv amount)
    (sourceRAM : F.source z.1 u=readings candidate.receipt.history.sharedInput)
    (A₀ : StartupArena) {res side blocks cap hdrWidth : ℕ}
    (packet : PositiveFields res side blocks cap sa.cube.teams sa.dim hdrWidth) (previous : Fin 81 → Word w)
    (origin : ℕ)
    (signed : candidate.old=routingExtension (sa.extension (rawAddress A₀ res side blocks cap) u.val hdrWidth previous)
      D₀ origin sa.cube.cables sa.cube.cells)
    (bitsRead : padded (spelling (candidate.profile++DeclarationBits.spelling word) candidate.claims)
      candidate.pad=packet.bits)
    (head : (pub z.1 u 0).val=A₀.frame) (dest : copy.dst=A₀.broadcastBase)
    (size : A₀.header=PositiveFields.width res side blocks cap sa.cube.teams sa.dim hdrWidth)
    (secondary : A₀.next ≤ sa.cube.header.header) {query guesses gates : ℕ}
    (endFit : sa.endAddress w query guesses gates<2^w) (teamCount : sa.cube.teams=R+1)
    (teamsFit : sa.cube.teams<2^w) (widthFit : hdrWidth≤w) (wordPos : 0<w)
    (common : ∀ v,readings (pub z.1 v) 0=publication.frame)
    (room : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (replayRoom : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ v : Fin (R+1), SharedCubeWords sa decl F.group v.val (readings (pub z.1 v)) (F.source z.1 v) entries)
    (scheduled : F.group=owners q.val.val.1) (demand : ℕ)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤ sa.p.report.vertices)
    (digitsFit : Tally.argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    (pub full.1 u 0).val=A₀.frame ∧
      CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
        sa.id (pub full.1 u) (visited u).owned.val.2.2 ∧
      HeaderSeed sa packet (pub full.1 u) (rawAddress A₀ res side blocks cap) u.val (visited u).owned.val.2.2 := by
  obtain ⟨H,f,writer,rows,handoff⟩ := publication.replayedOwnership sa fixed S F B q template common room values
    replayRoom (fun v => (words v).scanner) (fun v => (words v).fields template)
  have receipt := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff scheduled
  have seed := candidate.sharedHeaderSeed sa A₀ packet previous origin u.val signed bitsRead head dest size secondary
    endFit teamsFit (by rw [teamCount]; exact u.isLt) widthFit wordPos
  have copied := writer.returned_header_seed sa A₀ packet (F.frame z.1) handoff receipt u
    candidate.receipt.history.sharedInput head size secondary seed (fun j _ => congrFun sourceRAM j)
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff receipt u demand ((words u).lookup _)
    room capacity digitsFit
  let ok (fam : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    (fam.pub u 0).val=A₀.frame ∧ CubePacket.WordPrepared (gadgetLookup sa (fam.pub u) numbering u.val demand data)
      sa.id (fam.pub u) (fam.output u) ∧ HeaderSeed sa packet (fam.pub u)
      (rawAddress A₀ res side blocks cap) u.val (fam.output u)
  exact (congrArg ok (F.sourceEquiv_owned_history fixed S B agree q reports)).mpr ⟨head,deck,copied⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedFundedRoster

/-! # The funded native roster on a restored supported prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)


open RoutingISA.Evaluator.ScheduleClock DiagonalTallyCellReports _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport
      (fun x u => (B x u).start) id ext}) (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)
    {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
    (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
      (Σ c : Physical.Broadcast axes groups cap,
        ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl)
          id i ⟨code q,c,claim⟩) ≃ Σ v : Route q,Report i q v)
    (f : PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report) (u : Fin (R+1))

local notation3 (prettyPrint := false) "T" => supportedTeam id B limit burst room next
local notation3 (prettyPrint := false) "activePrefix" => (decoder.supported limit burst room next Route Report routed).val.symm f
local notation3 (prettyPrint := false) "bare" => routedBareTuple routed f

open RoutingISA.FragmentRows CellSparse CellSparse.Packet CellPacket.Supplement SignedTaskArena

local notation3 (prettyPrint := false) "starts" => fun j => (B (bare).1 j).start
local notation3 (prettyPrint := false) "nativeCut" => (B (bare).1 u).start.argumentRosterCut ((bare).2 u)

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The original funded fragment and its chosen patch also issue the call
on the supported inverse of this very source, report tape and subtotal. -/
theorem PreparedHistoryDecoder.supported_fundedRoster
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team frame offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ src : SparseCallInput st.pub parts.2.1.val.2.2,
      ProducedRoster sa (sa.controlRows team frame offsets ctl live ports) (readings parts.1.val.2.2)
        patch.placed patch.geometry patch.extra src := by
  apply PreparedHistoryDecoder.supported_producedRoster SparseExterior.driver id G pub reg pin L headerWidth code args
    fixed hw size base fit B decoder limit burst room next routed f u sa (sa.controlRows team frame offsets ctl live ports)
    patch.placed patch.geometry patch.extra
  exact ⟨launch.native.source,launch.rosterOnVisits id starts ((bare).2 u) e patch row atMemory⟩

set_option maxHeartbeats 800000 in
set_option maxRecDepth 6500 in
/-- The same physical patch supplies the positive team's control rows,
including its own frame read from public operand zero on that prefix. -/
theorem PreparedHistoryDecoder.supported_fundedPatch
    {sa : SignedTaskArena.Layout} {fr : FragmentRows.Layout} {orig : Memory w}
    {fit₀ : fr.Fits w (readings orig)} {cells : sa.fragments.cells=fr.cells}
    (e : SparseEmission sa fr orig fit₀ cells) {team offsets ctl live ports : ℕ}
    {data : ℕ → ℕ → Bool} {Site : Type}
    (patch : SparsePatch Site (sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((sa.controlRows team ((nativeCut).1 0).val offsets ctl live ports).toLayout.before (readings e.output) sa.cube.cells)) →
      SparseCell sa fr orig data i.val) {description : ℕ}
    (launch : SparseEmission.NativeInputAt id starts ((bare).2 u) e patch row description)
    (atMemory : e.output=(nativeCut).2.1) :
    let st := T (activePrefix).1 u
    let pr := (activePrefix).2 u
    let vis := prefixVisits st pr
    let parts := (argumentVisitsEquiv st.pub (install SparseExterior.driver n st.routines)
      vis.reports.val.2.1 vis.reports.val.2.2).symm vis.arguments
    ∃ (Orig : Type) (placed : ℕ → CellPacket.Placed Orig) (geometry : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
      (src : SparseCallInput st.pub parts.2.1.val.2.2),
      ProducedRoster sa (sa.controlRows team (st.pub 0).val offsets ctl live ports) (readings parts.1.val.2.2)
        placed geometry extras src := by
  intro st pr vis parts
  have same := PreparedHistoryDecoder.supported_sparseCut SparseExterior.driver id G pub reg pin L headerWidth
    code args fixed hw size base fit B decoder limit burst room next routed f u
  have frame : (st.pub 0).val=((nativeCut).1 0).val := congrArg (fun a => (a.1 0).val) same
  obtain ⟨src,issued⟩ := PreparedHistoryDecoder.supported_fundedRoster id G pub reg pin L headerWidth code
    args fixed hw size base fit B decoder limit burst room next routed f u e patch row launch atMemory
  refine ⟨Site,patch.placed,patch.geometry,patch.extra,src,?_⟩
  exact (congrArg (fun base => ProducedRoster sa (sa.controlRows team base offsets ctl live ports)
    (readings parts.1.val.2.2) patch.placed patch.geometry patch.extra src) frame).mpr issued

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "transfer" =>
  @PreparedHistoryDecoder.supported_fundedPatch R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols
    Edge Hist id G pub reg pin L headerWidth code args fixed hw size base fit B decoder limit burst room next Route Report routed

/-- The decoded program fixes its own public and private operands when
applying the funded patch observation to the original proposal. -/
theorem PreparedHistoryDecoder.fundedRouteObserver : type_of% (transfer) := transfer

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
