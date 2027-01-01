module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0565
public import OAI.Computability.BorderVNP.PlaneProof.S0536B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSourceRoom

/-! # The complete timed source rectangle of the selected signed table and reader -/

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

open GeometryAdviceRate TeamContraction.JointHeader Cube.Physical

/-- The actual signed witnesses, reader and raw table determine a single
fixed source rectangle. The scheduler fits both stripes, the full private
description tail and every site reconstruction on its allocated clock. -/
theorem SignedCalendarAt.frozenSourceRoom :
    let chosen := cal.locatedGateTable grid qpos position initial₁
    let t := chosen.raw.reserve ceiling₁
    let area := initial₁
    let directory := freeDirectory R₁ r₁ area.literal ℓ₁ tiles (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
    let first := freeStartWith prog₁ r₁ 32 64 w₁ (l+1)
    let fresh := area.next+7*directory.candidates
    let width := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount cap₁ t.size chosen.outputs w₁*w₁) r₁
    let stripe := Allocation.stripe fresh cap₁ t.size chosen.outputs w₁ (area.literal/4) width
    let small := seedBoxCapacity (l+1) r₁ axes d₁ (Fintype.card (Direction axes))
    directory=dir₁ ∧ reader.packetBitCount≤r₁ ∧ 0<(layout₁).header ∧
      JointRoom directory first a₁ (signedBootStripe first) stripe ∧
      Allocation.stop fresh cap₁ t.size chosen.outputs w₁ w₁<2^w₁ ∧
      0<directory.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤directory.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(directory.literal/2) ∧
      ∀ (loc : ReaderPlacement w₁) (f : BroadcastFrame) (frame : ℕ), f.Fits w₁ frame →
        f.processors=r₁ → f.teams=R₁+1 → f.link=ℓ₁ →
        factor*(jointBudget (reader.packetAt loc).bits.length w₁+f.readTicks+2+
          ((pinSetup.slots+17*(r₁*directory.literal)+1)+GeometryAdviceRate.ticks t.size cap₁ chosen.outputs w₁ w₁))
          ≤ TeamScales.ticks ξ₁ r₁ (l+1) := by
  intro chosen t area directory first fresh width stripe small
  have installed := chosen.startup chart reader chargeFit
  obtain ⟨_,_,replica,_,room,bound,time⟩ := installed
  have literal := (grid.template_directory pins₁ geo₁).1
  have reference := (grid.template_directory pins₁ geo₁).2
  have original := reader.frozenTask_startupArena geo₁ ℓ₁ (layout₁).header
  have fields := cal.frozenLayout_fields chart reader chargeFit
  have lit : area.literal=TeamScales.literal scales.α (l+1) := congrArg StartupArena.literal original
  have same : directory=dir₁ := by dsimp only [directory]; rw [lit,literal]
  have canonical : directory=b.signedStartupDirectory (l+1) description := same.trans reference
  let makeArea (length header : ℕ) := (⟨R₁+1,r₁,TeamScales.literal scales.α (l+1),length,header,reader.packetBitCount⟩ : StartupArena)
  have equalArea := congrArg₂ makeArea grid.link_eq.symm fields.1
  have arEq := original.trans equalArea
  have nextEq : area.next = (makeArea (b.physical.link (l+1)) _).next := congrArg StartupArena.next arEq
  have paid : t.size=ceiling₁ := chosen.reserved_size
  have raw := grid.literalRanges
  have sizeBounds : 0<directory.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤directory.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(directory.literal/2) := by
    change 0<area.literal/2 ∧ small≤l+1 ∧ description≤l+1 ∧ description≤area.literal/2 ∧
      J₁*description≤(R₁+1)*r₁*(area.literal/2)
    rw [lit]
    exact raw
  refine ⟨same,replica,fields.2.1,?_,?_,sizeBounds.1,sizeBounds.2.1,sizeBounds.2.2.1,sizeBounds.2.2.2.1,sizeBounds.2.2.2.2,?_⟩
  · dsimp only [stripe,fresh,width]
    rw [paid,nextEq,canonical,lit]
    exact room
  · dsimp only [fresh]
    rw [paid,nextEq,canonical]
    exact bound
  · intro loc f frame fit rEq teams link
    rw [paid]
    change _*(jointBudget _ _+f.readTicks+2+((pinSetup.slots+17*(r₁*area.literal)+1)+_))≤_
    rw [lit]
    exact time loc f frame fit rEq teams link

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalObservedFrameBuilders

/-! # Retaining the actual scanner observation of each selected builder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments TeamContraction

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {b : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}

/-- The actual all-team scanner runs in the builder's inverse on this routed
assignment, starting at its own installed dictionary. -/
noncomputable def DeliveredBuilder.ownedAt (B : DeliveredBuilder ar owners decl raw id pub mac b m)
    (q : Matching ar owners decl raw) : TeamRows.Returns (Fin (R+1)) ar w :=
  ownedHistory ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2) (B.owned.symm q)

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The selected scanner inverse has the returned delivery, pin substitutions
and observations on the very same hardware banks as the external route replay. -/
def PreparationFrame.ObservedBuilders (B : F.Builders fixed id owners) : Prop :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
      ∀ q : Matching ar owners decl raw.val, let endRows := (B raw).ownedAt q
        OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
          ObservedOwned ar decl F.group endRows owners raw.val q.val

private theorem transport_builder {raw raw' : Symbols ar.header.d → List Bool}
    {p p' : Fin (R+1) → Arg → Word w} {mac₀ mac₁ : Fin (R+1) → TeamOpcode.Macros w 8}
    {b b' : Fin (R+1) → Bank w} {m m' : Fin (R+1) → Memory w} (S : SourceReports ar owners)
    (handoff : TeamRows.Returns (Fin (R+1)) ar w → Prop) (group : Fin ar.header.d → Fin (R+1))
    (words : raw=raw') (pubs : p=p') (macros : mac₀=mac₁) (regs : b=b') (outputs : m=m')
    (B : DeliveredBuilder ar owners decl raw id p mac₀ b m) (agree : B.matchesSource S)
    (attained : ∀ q : Matching ar owners decl raw, handoff (B.ownedAt q) ∧
      ObservedOwned ar decl group (B.ownedAt q) owners raw q.val) :
    ∃ B' : DeliveredBuilder ar owners decl raw' id p' mac₁ b' m', B'.matchesSource S ∧
      ∀ q : Matching ar owners decl raw', handoff (B'.ownedAt q) ∧
        ObservedOwned ar decl group (B'.ownedAt q) owners raw' q.val := by
  subst raw'; subst p'; subst mac₁; subst b'; subst m'
  exact ⟨B,agree,attained⟩

set_option maxHeartbeats 1100000 in
/-- Choose the builder, mathematical row agreement and full observed owned
receipt together at each raw exterior. Reindexing the genuine return to
the replay preserves all three. -/
theorem PreparationFrame.observedBuildersOnReturned (S : SourceReports ar owners)
    (installAt : ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
      ∀ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab → f.row=F.row → SharedWriters f F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → f.receivedRows F.rows F.group=raw.val →
        ∃ B : DeliveredBuilder ar owners decl (f.receivedRows F.rows F.group) id (fun u => (H u).pub)
          (fun u => (H u).macros) (fun u => (H u).history.val.2.1) (fun u => (H u).history.val.2.2),
          B.matchesSource S ∧ ∀ q : Matching ar owners decl (f.receivedRows F.rows F.group),
            OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count (B.ownedAt q) ∧
            ObservedOwned ar decl F.group (B.ownedAt q) owners (f.receivedRows F.rows F.group) q.val) :
    ∃ B : F.Builders fixed id owners, F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template count B := by
  classical
  let Candidate (raw : SharedWords ar decl) := DeliveredBuilder ar owners decl raw.val id
    (pub (F.replay fixed raw).1) (mac (F.replay fixed raw).1)
    (fun u => ((F.replay fixed raw).2 u).val.2.1) (fun u => ((F.replay fixed raw).2 u).val.2.2)
  have which (raw : SharedWords ar decl) : ∃ B : Candidate raw, B.matchesSource S ∧
      let z := F.replay fixed raw
      ∃ (H : Fin (R+1) → TeamHistory w)
        (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
        ∀ q : Matching ar owners decl raw.val, OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count
          (B.ownedAt q) ∧ ObservedOwned ar decl F.group (B.ownedAt q) owners raw.val q.val := by
    obtain ⟨H,f,ft,fr,writer,actual,pinned,read⟩ := F.replayDelivery fixed raw
    let z := F.replay fixed raw
    obtain ⟨B,source,seen⟩ := installAt raw H f ft fr writer actual pinned read
    obtain ⟨B',src,records⟩ := transport_builder id owners S
      (OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count) F.group read
      (funext fun u => (actual u).1) (funext fun u => (actual u).2.1)
      (funext fun u => congrArg Prod.fst (actual u).2.2) (funext fun u => congrArg Prod.snd (actual u).2.2) B source seen
    exact ⟨B',src,H,f,ft,fr,writer,actual,pinned,read,records⟩
  choose B source records using which
  exact ⟨B,⟨fun raw => (source raw).1,fun raw => (source raw).2⟩,records⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarLocatedEmitter

/-! # Actual emitted words on the signed calendar's frozen physical tape -/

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "wr₁" => cal.seed.choose_spec.choose
local notation3 (prettyPrint := false) "inputs₁" => grid.packet_inputs φ q adv c charge factor coeff cal.output
  (tape₁) (grid.template_directory (pins₁) (geo₁)).1 grid.link_eq.symm (order₁) position description

/-- The complete native emission on the selected length, with its real
controls and both signed banks. The late wiring can already contain these gates. -/
noncomputable def SignedCalendarAt.locatedEmitter (initial : StartupArena) {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring (R₁) (r₁) (cutWidth (l+1)+extra₁) latePins (ℓ₁) lateInner (l+1) Late) :
    SeedPlan.LocatedFrozenEmission cap₁ w₁ (ProgramSchemas.outerPins S (d₁+1) (60*logWidth (r₁) (l+1))
      (Boundary.seedFormat (tape₁) (order₁) position copies₁) T₁) :=
  SeedPlan.locatedFrozenEmission (tape₁) (order₁) position cal.frozenWitness cube b initial l (size₁) coeff
    grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq) grid.sites_pos inputs₁ late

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
local notation3 (prettyPrint := false) "emission₁" late => cal.locatedEmitter grid position (initial₁) late
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "base₁" => (plan₁).frozenStart (tape₁) (order₁) position Unit
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "head₁" => WorkWords.grouped (CoverScale.sites (Cube D) (d₁+1))
  (copies₁*GridHosts.inputBlockWidth (r₁) (l+1) axes d₁)
local notation3 (prettyPrint := false) "key₁" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d₁))
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "steps₁" => (plan₁).compiled.tapeSteps (fmt₁) (head₁) (key₁) wr₁ hm
local notation3 (prettyPrint := false) "hist₁" => compile steps₁ T₁ le_rfl (repeatLeaf (fan S) base₁ T₁)
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "readOrder" => broadcastOrder (fan S) widths₁ slots₁ T₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

set_option maxHeartbeats 7500000 in
/-- The installed site's gate table, absolute directories and actual task
are defined by this same terminal emitter on the fully populated wiring. -/
theorem SignedCalendarAt.frozenSites_table :
    (located₁).outputs=(emission₁ wired₁).outputs ∧
    (located₁).directories=(emission₁ wired₁).directories ∧
    cal.frozenTask grid qpos position chart reader chargeFit=(emission₁ wired₁).task ∧
    (located₁).raw=geometryTable hist₁ readOrder fit₁ (emission₁ wired₁).emitter x₁ := by
  have late := SeedPlan.locatedFrozenEmission_program (tape₁) (order₁) position cal.frozenWitness cube b (initial₁) l (size₁) coeff
    grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq) grid.sites_pos inputs₁ wired₁ rfl
  refine ⟨rfl,rfl,rfl,?_⟩
  change (located₁).raw=geometryTable hist₁ readOrder fit₁
    (SeedPlan.locatedFrozenEmission (tape₁) (order₁) position cal.frozenWitness cube b (initial₁) l (size₁) coeff
      grid.count grid.block_pos (grid.block_le.trans_eq grid.link_eq) grid.sites_pos inputs₁ wired₁).emitter x₁
  rw [late]
  rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end
