module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0583
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0571
public import OAI.Computability.BorderVNP.PlaneProof.S0588
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0589B
public import OAI.Computability.BorderVNP.PlaneProof.S0562B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPublicationRoom

/-! # Address and size bounds for publication on the deployed signed calendar -/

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
local notation "X₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)

open Packing.RoutingOutputs


private theorem publicationFloor (origin cables cells entries ports : ℕ) :
    origin ≤ controlsBase origin cables cells entries ports := by
  dsimp only [controlsBase,bases]
  omega

private theorem publicationStop {stop extra w : ℕ} (fit : 1000000*(stop+extra)+2*stop<2^w) : stop<2^w := by omega

private theorem publicationWord {ctl hdr w : ℕ} (below : ctl+37 ≤ hdr) (fit : hdr<2^w) : ctl+8<2^w := by omega

/-- The actual signed evaluator can represent the exterior budget, the
whole cube, its private directory and all control addresses on this same
calendar. These bounds are chosen before either free pin or header. -/
theorem SignedCalendarAt.frozenPublicationRoom
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) :
    let ar := (cal.frozenTask grid qpos position chart reader chargeFit).cube
    let dir := cal.frozenDirectory
    let tab := located₁
    let fresh := (initial₁).next+7*dir.candidates
    let dest := Allocation.dest fresh cap₁ (tab.raw.reserve ceiling₁).size tab.outputs w₁
    let ctl := controlsBase dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    X₁<2^w₁ ∧ ar.stop<2^w₁ ∧ ar.cells≤2^w₁ ∧ fresh≤dest ∧ fresh≤ar.header.header ∧
      ctl+8<2^w₁ ∧ r₁≤tiles ∧ 0<r₁ ∧ 0<dir.literal/2 ∧
      dir.entries*dir.description≤dir.teams*dir.processors*(dir.literal/2) ∧
      dir.description≤dir.literal ∧ ar.teams=R₁+1 := by
  intro ar dir tab fresh dest ctl
  obtain ⟨guard,_,controls,_,privateWords⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  have native := cal.frozenSourceRoom grid qpos position chart reader chargeFit
  have headerFit := (cal.frozenControlFormats grid qpos position chart reader chargeFit).2.2.1
  have scaled := guard.scaled
  have xFit : X₁ < 2^w₁ := by
    apply lt_of_le_of_lt _ scaled
    exact (Nat.le_mul_of_pos_left _ (by decide : 0<1000000)).trans (Nat.le_mul_of_pos_right _ (by exact Nat.succ_pos _))
  have stop : ar.stop < 2^w₁ := publicationStop guard.rawSpace
  have stride : 0 < ar.cellStride := Nat.succ_pos _
  have cellFit : ar.cells ≤ 2^w₁ := ((Nat.le_mul_of_pos_right _ stride).trans (Nat.le_add_left ..)).trans stop.le
  have start : fresh ≤ dest := by dsimp only [dest,Allocation.dest,Allocation.temp]; omega
  have ceiling : ctl + 37 ≤ ar.header.header := controls
  have floor := publicationFloor dest ar.cables ar.cells dir.entries (dir.teams*dir.sites)
  have low : fresh ≤ ar.header.header := start.trans (floor.trans ((Nat.le_add_right ctl 37).trans ceiling))
  have budget : ctl+8<2^w₁ := publicationWord ceiling headerFit
  obtain ⟨same,_,_,_,_,halfPos,_,_,half,_,_⟩ := native
  rw [same] at halfPos half
  exact ⟨xFit,stop,cellFit,start,low,budget,grid.processors_le_tiles,stretch_one b.ρ (l+1),
    halfPos,privateWords,half.trans (Nat.div_le_self ..),rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedSourceCuts

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The report observations of the selected admitted writer frames -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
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

set_option maxHeartbeats 500000
set_option maxRecDepth 7000

/-- The source reports are the ones read by the chosen writer frame, on
its own preparation inverse. This statement ranges over every source
proposal, including those later rejected by private computation. -/
def PreparationFrame.ReportCutsOn (agree : F.SourceAgreement fixed S B) : Prop :=
  ∀ (q : {v : Declared ar owners decl // S.pins v.val}) (r : S.actual q.val.val) (u : Fin (R+1)),
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,r⟩
    let visit := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    ∃ cursor description, Nonempty (ReportArgumentCut visit.reports (r u) cursor description)

/-- Observing the original physical source inverse supplies the cut for
every team, uniformly in the proposed report tape. -/
theorem PreparationFrame.reportCutsOn (agree : F.SourceAgreement fixed S B) :
    F.ReportCutsOn fixed S B agree := by
  intro q r u
  exact ⟨_,_,F.sourceEquiv_report_cut fixed S B agree q r u⟩

end TeamContraction

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout)
local notation "cap" => declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s
variable (width : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (S : SourceReports ar owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast ar => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

/-- Select the implementation, its extra writer properties, and the actual
unscreened report cuts simultaneously. Source observations use precisely
the builder and agreement proofs retained by the chosen frame. -/
theorem admittedPinnedFrames_with_report_cuts
    (Q : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
        Q c a wire same F B) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
        Q c a (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c a) (chosen.builder c a) ∧
        (chosen.frame c a).ReportCutsOn fixed S (chosen.builder c a) (chosen.source c a) := by
  obtain ⟨chosen,held⟩ := admittedPinnedFrames_with G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries Q real
  exact ⟨chosen,fun c a => ⟨held c a,(chosen.frame c a).reportCutsOn fixed S (chosen.builder c a) (chosen.source c a)⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCandidateCubeWords

/-! # The field operands at a candidate's actual returned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing

variable {w R X : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {recv : A → Fin task.cube.cells} {amount : A → ℕ}

set_option maxHeartbeats 1500000 in
/-- The candidate's own label run, field installer words and private report
pointers are read from the selected public writer at this exact exterior. -/
theorem CandidateSite.signed_witness_words
    (site : CandidateSite (X:=X) task.cube D pp lp raw owner decl group frame receiving
      pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells)
    (range : declarationInRange raw) (axes : task.cube.header.a=task.cube.n+1) (space : task.after.packed≤2^w)
    (descriptors : task.after.descriptors<2^w) (params : task.p.parameters<2^w) (src : ℕ → ℕ)
    (image : src=readings site.receipt.history.sharedInput) :
    let W := site.receipt.history
    SharedCubeWords task decl group f.team (readings pub) src (D.directory pp lp).length ∧
    NativeEntry task.cube frame site.control decl.1 R
      (powerHeaderImage task.cube f.dst (readings site.receipt.labeling.val.2.2))
      (readings site.published.val.2.2) (readings W.dataInput) ∧
    readings W.dataInput (frame+44)=task.after.descriptors ∧ readings W.dataInput (frame+81)=task.cube.stop ∧
      readings W.dataInput (frame+95)=task.p.parameters := by
  intro W
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  have words := site.receipt.report_input_words task f old origin edges cells pinned subtotal site.fresh site.gates
    site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot descriptors params
  rw [site.origin] at native words
  exact ⟨site.receipt.shared_cube_words task site.placement f old origin edges cells pinned subtotal site.fresh site.gates
      site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot range axes space image,
    native,words⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
