module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0582
public import OAI.Computability.BorderVNP.PlaneProof.S0558
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0582B
public import OAI.Computability.BorderVNP.PlaneProof.S0553

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarHeaderBoot

/-! # The calendar bootstrap on a supplied positive header and live pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 1900000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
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
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories


local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))


local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
local notation3 (prettyPrint := false) "seedStrings" => (cal.frozenWitness).seedLiteralMatrix position tag₁ sites₁ edges₁ ports₁
  copies₁ ((fan S)^T₁) (header*logWidth (r₁) (l+1))


open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)
local notation3 (prettyPrint := false) "frame₁" u => (wired₁).transferFrame u (layout₁).header (initial₁).broadcastBase
local notation "first₁" => freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "stripeStart" => Allocation.stripe fresh₁ cap₁ (table₁).size (located₁).outputs w₁
  ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "bits₁" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=w₁) fresh₁
  (Allocation.packed fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) table₁
  (fun i => (initial₁).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "raw₁" => SignedTaskArena.rawAddress initial₁ (selectedTask).cube.header.profile
  (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap
local notation3 (prettyPrint := false) "full₁" u => signedProfileExtension selectedTask (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells raw₁ (Fin.val u) w₁ fresh₁ cap₁
  (table₁).size (located₁).outputs w₁ ((initial₁).literal/4) stripe₁

set_option maxHeartbeats 14500000 in
/-- Every exterior carrying the supplied positive header starts the selected calendar at
each independent live pin. The boot at each team restores that same header and all
81 words of the installed extension within the team's time bound. -/
theorem SignedCalendarAt.frozenSites_header_boot (fixed : Routing.Block (R₁+1))
    (live : Fin pins₁ → Bool) (p : headers₁) (wire : HeaderExterior layout₁ p.bits) :
    let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
    ∃ positive : PositiveExterior wired₁ address₁ live w₁ wire.val, ∀ u,
      let B := chosen.2.choose live ⟨wire.val,positive⟩ u
      let ad := (address₁) u
      let F := (wired₁).processorFields u live wire.val ad.ibase ad.hbase ad.starbase
      let pub := (physical₁).publicWords u
      B.used≤(physical₁).limit.val ∧ BootHeaderState F (frame₁ u) ad.advice (packet₁ u) pub p.bits B.out B.memory ∧
        JointImage directory₁ first₁ a₁ (signedBootStripe first₁) stripeStart [] bits₁ seedStrings u.val F ∧
        LocalRow.BootPins pub (frame₁ u) (full₁ u) p.bits B.memory ∧
        ∀ j : Fin 81, B.memory ((pub 0).val+31+j.val) = (full₁ u) j := by
  intro chosen
  have hw : 0 < w₁ := grid.word_eq.symm ▸ Nat.pow_pos grid.log_pos
  have positive := (positiveExterior_iff_fields wired₁ address₁ live layout₁ fixed hw (fun _ => rfl)
    (fun u => ((physical₁).publicWords u 0).val) (fun u => (chosen.1 u).1.physical)
    (cal.frozenLayout_fields chart reader chargeFit).1 wire.val).mpr
    ⟨p,wire.property,fun other same => PositiveFields.bits_injective ((same fixed).symm.trans (wire.property fixed))⟩
  refine ⟨positive,?_⟩
  intro u B ad F pub
  obtain ⟨clock,boot,image,pins,loaded⟩ := chosen.2.choose_spec live ⟨wire.val,positive⟩ u
  have copied := wire.property fixed
  refine ⟨clock,?_,image,?_,loaded⟩
  · exact (congrArg (fun received => BootHeaderState F (frame₁ u) ad.advice (packet₁ u) pub received B.out B.memory) copied).mp boot
  · exact (congrArg (fun received => LocalRow.BootPins pub (frame₁ u) (full₁ u) received B.memory) copied).mp pins

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootLookupOwnership

/-! # The canonical delivery and ownership handoff at a replayed lookup -/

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

/-- The route inverse determines the actual transmitting array, its final
shared data and the installed dictionary at this owned scan. The native
installer in the returned builder proves the handoff on its exact register
and memory states. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipFull
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,tab,row,writer,actual,pins,rows⟩ := F.replayDelivery fixed raw
  refine ⟨H,f,tab,row,writer,actual,pins,rows,?_⟩
  have commonAt (u : Fin (R+1)) : readings (H u).pub 0=publication.frame := by
    rw [(actual u).1,common u]
  have tableAt (u : Fin (R+1)) : f.table=sa.cube.table (readings (H u).pub 0) slots := by
    rw [commonAt]
    exact tab.trans publication.projection.table
  have roomAt (u : Fin (R+1)) : sa.cube.ReplayRoom w (readings (H u).pub 0) := commonAt u ▸ room
  have fr (u : Fin (R+1)) : F.rows.frame=readings (H u).pub 0 := by
    rw [commonAt,publication.projection.shared]
    rfl
  have fieldsAt (u : Fin (R+1)) : CubeConstants.Fields pack (readings (H u).pub 0) ids (F.source z.1 u) :=
    (actual u).1 ▸ fields u
  have bounds (u : Fin (R+1)) := sa.signed_dictionary_addresses (roomAt u).primary space
  have loaded := writer.signedInstallOnRoute sa.cube template sa.id slots tableAt fieldsAt
    (fun u => (roomAt u).primary) (fun u => (bounds u).1) fr (bounds 0).2 values
  refine ⟨fun u => (actual u).1.symm,fun u => (actual u).2.1.symm,?_,?_,roomAt,tableAt,fr,?_,
    fun u => (loaded u).1,fun u => (loaded u).2.1,?_⟩
  · rw [publication.projection.shared]
    rfl
  · rw [publication.projection.shared]
    rfl
  · intro u
    rw [(actual u).1]
    exact scanner u
  · intro u
    refine ⟨((B raw).constants u).val.1,?_⟩
    exact runAt (actual u).1.symm (actual u).2.1.symm (actual u).2.2.symm ((B raw).constants u).property

/-- The returned writer and its installed constant deck on the recovered
ownership, with the same replayer and route. -/
theorem PreparationFrame.LookupPublication.replayedOwnership
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (scanner : ∀ u : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 u) 0) u.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 u)) (F.source z.1 u) decl.2)
    (fields : ∀ u, CubeConstants.Fields pack (readings (pub z.1 u) 0) ids (F.source z.1 u)) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
        H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      SharedWriters f F.rows (F.source z.1) ∧ f.receivedRows F.rows F.group=(raw).val ∧
      OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family := by
  obtain ⟨H,f,_,_,writer,_,_,rows,handoff⟩ :=
    publication.replayedOwnershipFull sa fixed S F B q template common space values room scanner fields
  exact ⟨H,f,writer,rows,handoff⟩

/-- A returned transmission carrying the proposed shared route and passing
its physically installed dictionary to the specified family of owned scans. -/
def PreparationFrame.ReturnedOwnershipAt (origin : HeaderExterior L header)
    (exterior : Exterior R r link → Bool) (template₀ : Frame) (count : ℕ)
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (run : TeamRows.Returns (Fin (R+1)) sa.cube w) : Prop :=
  ∃ (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin exterior L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
    SharedWriters f F.rows (F.source origin) ∧ f.receivedRows F.rows F.group=(Routed.encode owners v).shared ∧
    OwnedHandoff f F.rows (F.source origin) sa.cube decl F.group template₀ sa.id count run ∧
    ObservedOwned sa.cube decl F.group run owners (f.receivedRows F.rows F.group) v

/-- The delivery and the ownership readback arise on the same replay and
the same installer. Its full public rows and owned route are both retained. -/
theorem PreparationFrame.LookupPublication.replayedOwnershipAt
    (common : ∀ u, readings (pub z.1 u) 0=publication.frame)
    (space : sa.after.packed ≤ 2^w) (values : CubeConstants.valueBound sa.id<2^w)
    (room : sa.cube.ReplayRoom w publication.frame)
    (words : ∀ u : Fin (R+1), SharedCubeWords sa decl F.group u.val (readings (pub z.1 u)) (F.source z.1 u) entries)
    (groups : F.group=owners q.val.val.1) : F.ReturnedOwnershipAt sa z.1 z.1.val template slots q.val.val family := by
  obtain ⟨H,f,writes,rows,pass⟩ := publication.replayedOwnership sa fixed S F B q template
    common space values room (fun u => (words u).scanner) (fun u => (words u).fields template)
  exact ⟨H,f,writes,rows,pass,F.replay_observed_owned sa fixed S B q template slots f writes rows pass groups⟩

/-- Complete the frozen startup's lookup input using the decoded source
delivery and the table fields of its native schedule. The resulting lookup
reuses the given local boot and the installed arena. -/
noncomputable def PreparationFrame.LookupStartup.withOwnership {u : Fin (R+1)}
    (boot : F.LookupStartup sa fixed S q u)
    (common : ∀ v, readings (pub z.1 v) 0=boot.publication.frame)
    (values : CubeConstants.valueBound sa.id<2^w) (room : sa.cube.ReplayRoom w boot.publication.frame)
    (scanner : ∀ v : Fin (R+1), sa.cube.ScannerWords (readings (pub z.1 v) 0) v.val decl.1.val
      (fun j => (F.group j).val) (readings (pub z.1 v)) (F.source z.1 v) decl.2)
    (fields : ∀ v, CubeConstants.Fields pack (readings (pub z.1 v) 0) ids (F.source z.1 v))
    (groups : F.group=owners q.val.val.1) : F.BootLookupAt sa fixed S B q u := by
  let e := boot.publication.replayedOwnership sa fixed S F B q template common boot.room values room scanner fields
  exact ⟨boot,template,_,e.choose,e.choose_spec.choose,e.choose_spec.choose_spec.1,
    e.choose_spec.choose_spec.2.1,e.choose_spec.choose_spec.2.2,groups⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedNativePacketSeeds

/-! # Initializing signed parser placements from actual report and sort memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open DiagonalTallyAllocation RoutingISA CellSparse

/-- Bind the weighted supplemental records to the unique compact row carrying
this global cell number. A cell that the report program did not visit has no
such records. -/
noncomputable def seedExtras {l : ReportLayout} (rows : List (ReportCell l)) (q : ReportCursor) (c : ℕ) : List Record :=
  if h : ∃ i : Fin rows.length, rows[i].number=c then
    let j := Classical.choose h
    bindingRows rows[j].bundles (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))
  else []

/-- The same unique row used by the original native report gives its actual
supplemental section after arbitrary signed count and use guesses. -/
theorem ReportAllocation.seedExtras_owned {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {l : ReportLayout} {rows : List (ReportCell l)} {q : ReportCursor} (alloc : ReportAllocation pre post banks l rows q)
    (i : Fin rows.length) :
    seedExtras rows q rows[i].number =
      bindingRows rows[i].bundles (rows[i].localStart ((rows.take i.val).foldl (fun z row => row.after z) q)) := by
  classical
  have witness : ∃ j : Fin rows.length, rows[j].number=rows[i].number := ⟨i,rfl⟩
  rw [seedExtras,dite_eq_left witness]
  obtain ⟨embed,num⟩ := alloc.owned
  have pick : Classical.choose witness=i := by
    apply embed.injective
    apply Fin.ext
    rw [←num,←num]
    exact Classical.choose_spec witness
  exact congrArg (fun j : Fin rows.length => bindingRows rows[j].bundles
    (rows[j].localStart ((rows.take j.val).foldl (fun z row => row.after z) q))) pick

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket CellPacket.Supplement
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacketGeometry.History.Native
open DiagonalTallyAllocation DiagonalTallyCellReports TypedTaskBuilder

variable {w C desc team frame offsets ctl live ports : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {s : Bank w} {mac : TeamOpcode.Macros w 8}

/-- The original seven-word task declared the dense extent before its later
sparse patch. Its witness uses the actual fixed receiving-bank words, including
this execution's particular streamed report suffix. -/
def denseReportBits (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) : List Bool :=
  List.ofFn fun b : Fin (src (l.offsets+2*l.cables+c)+src (l.tails+c)) => src (src (l.banks+2*c+1)+b.val) == 1

@[simp] theorem denseReportBits_length (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ) (c : ℕ) :
    (denseReportBits l src c).length=src (l.offsets+2*l.cables+c)+src (l.tails+c) := by simp [denseReportBits]

/-- Every scalar in the entire emitted public packet region, including both
inverse rank loads, remains at the same address after the report and the
actual two stable fragment passes. -/
theorem signed_geometry_on_fragment (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q desc) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (pre : ℕ → ℕ) (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=pre z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (z : ℕ) (lo : ctl+37≤z) (hi : z<a.cube.header.header) :
    readings e.output z=pre z := by
  let equiv := reportReturnEquiv seed mac s
  let tape := equiv.symm r
  have returned := (reportReturnEquiv_spec seed mac s tape).2.2
  rw [show reportReturnEquiv seed mac s tape=r from equiv.apply_symm_apply r,prepareWrites_image] at returned
  have bank := a.open_table_order.1
  have top := a.sparse_order place.cells
  have base := place.beforeControl
  have safe := e.original z (by rw [gp.control]; omega) (.inl (by omega))
  rw [safe,returned]
  exact ((alloc.tape _ _).prepare_geometry_word _ _ (by rw [physical]; omega) (by rw [frameEq]; omega)).trans (fromControls z lo hi)

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
