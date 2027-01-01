module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0587
public import OAI.Computability.BorderVNP.PlaneProof.S0665B
public import OAI.Computability.BorderVNP.PlaneProof.S0638B
public import OAI.Computability.BorderVNP.PlaneProof.S0615
public import OAI.Computability.BorderVNP.PlaneProof.S0548B
public import OAI.Computability.BorderVNP.PlaneProof.S0603B
public import OAI.Computability.BorderVNP.PlaneProof.S0648B
public import OAI.Computability.BorderVNP.PlaneProof.S0665
public import OAI.Computability.BorderVNP.PlaneProof.S0659
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedBareReportCut

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original assigned reports on an admitted bare routed prefix -/

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits frame origin v
local notation3 (prettyPrint := false) "routes" => fun h : Hist => (core(h)).Route cube.width
local notation3 (prettyPrint := false) "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)
variable {clockWidth headerCap tallyWidth columns : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "headers" => JointHeader.PositiveFields.width profileBits cube.pred
  (BorderVNP.Cube.alphabet α (k+1)) headerCap (R+1) columns tallyWidth
local notation3 (prettyPrint := false) "claims" => Fin ((R+1)*columns*tallyWidth) → Bool
local notation3 (prettyPrint := false) "nativeCap" =>
  declarationCap (arena).n (arena).header.d (arena).header.blocks (arena).b (arena).h (arena).s

local notation3 (prettyPrint := false) "eligible(" q ")" =>
  plan.signedBroadcastAllowed p fit W position code sites edges ports table words good free count hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits

set_option maxHeartbeats 3200000 in
/-- Decode the report at this team directly on the matching admitted prefix. The routed
history, claimed field bits and original assigned rows are fixed before private checking. -/
private theorem signedAdmittedBareReportCutProof
    {room : ∀ u, ((G₁).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u)}
    (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      nativeCap (R+1) columns tallyWidth)
    (enc : Hist ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior G₁ args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G₁ pub reg args readerPin z.val u)
    (i : Fin pins → Bool) (q : Hist) (claim : claims) (admitted : plan.AdmitsSignedPackets cube α ξ count calibrated)
    (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ) :
    ∀ (candidates : AdmittedPinnedFrames G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries)
      (checked : ∀ c, ParsedPreCall G₁ args readerPin layout fixed hw agreeWidth base room hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
        (fun _ _ => rfl) (cube.cubeID e) i ⟨enc q,c,claim⟩ → LocalRow.declarationInRange c ∧ (eligible(q)) c),
      ∀ (v : (core(q)).Route cube.width) (rs : proposals i q v) (u : Fin (R+1)),
        pinnedReportCutAt G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) (cube.cubeID e) i (enc q) claim
          ((plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked).symm ⟨v,rs⟩) u (rs u) := by
  intro candidates checked v rs u
  have honest := plan.signedBroadcastAllowed_honest p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits admitted
  have prepared := plan.signedAdmittedRouting_eq_reindexed (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked
  -- Infer the source-indexed observation before comparing its dependent
  -- arena and report fields with the goal.
  let observed := (candidates.preparedReceivedRowsCut G₁ args readerPin layout fixed hw agreeWidth base room arena hdr (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
    (fun _ _ => rfl) (cube.cubeID e) (core(q)).owners (rsrc(q)) i (enc q) claim (eligible(q)) template entries checked honest
    (Route:=(core(q)).Route cube.width) (fun v => recv(q,v.val))
    (plan.signedPinnedReportProposals p fit W position code sites edges ports table words good seeds free count pos num hp
      q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)
    (plan.signedPinnedReportProposals_key p fit W position code sites edges ports table words good seeds free count pos num hp
      q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin)
    (plan.signedAdmittedRouting (R:=R) (r:=r) (pins:=pins) (k:=k) (tallyWidth:=tallyWidth) (columns:=columns)
        p fit W position code sites edges ports table words good seeds free count pos num hp cube α ξ calibrated lit hd
        number parameters arenaBase profileBits frame origin pub reg args readerPin layout fixed hw agreeWidth base
        (room:=room) hdr enc B₀ i q claim admitted template entries candidates checked) prepared v rs u)

  run_tac
    let goal ← Lean.Elab.Tactic.getMainGoal
    goal.withContext do
      goal.assign (← Lean.Meta.getFVarFromUserName `observed)
      Lean.Elab.Tactic.replaceMainGoal []

/-- The observation for every admitted bare prefix on the installed route. -/
abbrev SignedAdmittedReportObservation : Prop := type_of% (@signedAdmittedBareReportCutProof)

/-- Each physical return on the admitted route carries its assigned report rows. -/
theorem signedAdmittedBareReportCut : SignedAdmittedReportObservation := by
  run_tac
    let proof ← Lean.mkConstWithLevelParams ``signedAdmittedBareReportCutProof
    (← Lean.Elab.Tactic.getMainGoal).assign proof
    Lean.Elab.Tactic.replaceMainGoal []

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMarkedAssignedReportFields

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Every emitted field of the marked calendar and its actual selected reports -/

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
local notation3 (prettyPrint := false) "rowsAt(" vs "," h "," rt "," frames ")" =>
  (plan₁).signedReceivedRows prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁ vs
    words (leafAt(vs)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 h cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁
    (selectedTask).p arenaBase cap₁ frames (fun _ => origin₁) (Subtype.val rt)
local notation3 (prettyPrint := false) "wiring₁" => SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁) (width:=w₁+1)
  prog₁ (geo₁).fits free₁ pins₁

local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat (tape₁) (order₁) position copies₁
local notation3 (prettyPrint := false) "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation3 (prettyPrint := false) "num₁" => (fun z : paid.Entry => cube.scalarNumber paid (.inl z))
open Packing.RoutingOutputs Diagonal.ExternalSew CellPacketGeometry TerminalCells
local notation "hooks₁" => Fintype.card scalarIDs
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "live₁" => (R₁+1)*tiles
local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "tpl₁" =>
  CellPacketGeometry.History.template sources₁ last₁ (scheduledBoxes dir₁ rfl num₁ grid.sites_pos)
    (cal.frozenPacketTags grid position).1 (cal.frozenPacketTags grid position).2
    (FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))
    (FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁))



open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native
open RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena RoutingISA.FragmentRows
open Packing.RoutingOutputs RoutingISA.Pins DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeAssignments Packing.CellAddresses

set_option maxHeartbeats 12500000 in
set_option maxRecDepth 14000 in
set_option cleanup.letToHave false in
/-- For this actual report and the received rows chosen at every team, use the marked geometry
and the launched clock to construct all the sparse fields and their original ordinals. -/
noncomputable def SignedCalendarAt.frozenMarkedAssignedReportFields
    (funding : FrozenPrivateFundingAt cube b header (l+1)) (values : matrices) (hist : histAt(values))
    (rt : (coreAt(values,hist)).Route cube.width) (u : Fin (R₁+1))
    (src : ∀ t, ReportAssignments ((rowsAt(values,hist,rt,frame₁)).cells t))
    {pub : Arg → Word w₁} {mac : TeamOpcode.Macros w₁ 8} {reg : RoutingISA.Bank w₁} {mem : Memory w₁}
    (run : Returns prepareCellReports pub mac reg mem) {banks : CellBanks.Layout}
    {sourceCursor : ReportCursor} {sourceDescription : ℕ}
    (cut : SignedPrep.ReportArgumentCut run (src u) sourceCursor sourceDescription)
    (input : FreePort R₁ r₁ ((UniversalMachine.programPrefix prog₁).length+(cutWidth (l+1)+extra₁)) → Bool)
    {ram : ℕ → ℕ} (marked : cal.frozenIssuedMarkers grid qpos position chart reader chargeFit values hist ram) :=
  let planner := cal.frozenPlannerTask grid qpos position chart reader chargeFit
  let core := coreAt(values,hist)
  let dir := cal.frozenIssuedDirectory grid qpos position chart reader chargeFit values hist
  let ptr := fun j : Fin J₁ => (Sum.inl (Sum.inr j) : (tpl₁).Fields)
  let tabs := bases origin₁ planner.cube.cables planner.cube.cells (directory₁).entries
  let liveCount := (directory₁).teams*(directory₁).sites
  let ctl := controlsBase origin₁ planner.cube.cables planner.cube.cells (directory₁).entries liveCount
  let assigned := cal.frozenPlannerPublishedSourceSlots grid qpos position chart reader chargeFit values hist marked
  let quotas := cal.frozenPrivateFunding grid qpos position chart reader chargeFit funding
  let finished := cal.frozenIssuedDirectory_returned grid qpos position chart reader chargeFit values hist ram marked.1
  let anchor := (bounds).2.1.block
  let adj := GridHosts.gridRoom (V:=tiles) wiring₁ Fintype.card_pos
  let network := EnrichedTape.network (pins:=pins₁) prog₁ (geo₁).fits position free₁ grid.count
    (plan₁).compiled.machine (leafAt(values)) rfl hist
  let pinsOn := fillFree anchor adj input (fun _ => false)
  let idsAt := (finProdFinEquiv.toEmbedding : FreeBlock R₁ tiles ↪ Fin ((R₁+1)*tiles))
  let data := Fragments.endData network core.cell core.edgeID idsAt pinsOn
    (routedEnds network core.cell core.owners core.slot rt.val)
  let path := pathSupply network core.cell core.edgeID core.portID core.owners core.slot pinsOn rt.val
  let issue := (plan₁).issuedCalibratedSparseFields prog₁ (geo₁).fits W₁ position labelIDs sites₁ edges₁ ports₁
    values words (leafAt(values)).property seeds free₁ grid.count (Sum.inl : paid.Entry → scalarIDs) ids
    (bounds).2.1 hist cube scales.α ξ₁ (bounds).1 (geo₁).literalSize (bounds).2.2 number₁ (selectedTask).p
    arenaBase cap₁ frame₁ (fun _ => origin₁) rt.val u src run anchor adj input core.owner core.owner (fun _ => rfl)
    (hdr:=header*logWidth r₁ (l+1)) (depth₀:=(tpl₁).publicDepth) (depth₁:=(tpl₁).chunkDepth)
    (banks:=banks) (cursor:=(selectedTask).after.reportCursor) (ctl:=ctl) (offsets:=tabs.ends) («liveBase»:=tabs.livePairs)
    (portCount:=liveCount) dir ptr ram (args:=assigned.choose)
  PLift.up <| fun seed allocation fit cc emission owned bankStart stride wiring counts address memories here wordsAt
    {rawBase : ℕ} {placed : Memory w₁} {written : ℕ → ℕ} {I : Type} [Fintype I]
    {host : I → Fin cells₁} {idx : I ↪ ℕ} {width : I → ℕ} {pins : RoutingISA.Pins.Layout} slotted keep arenaFit =>
    show SparseEmission.AssignedFields emission (rowsAt(values,hist,rt,frame₁)) u (src u)
      (pub 0).val tabs.ends ctl tabs.livePairs liveCount data
      (fun c => suppliedSize network (fun v => (core.cell v).val) c) (fun c => List.ofFn (path c)) from
    issue seed allocation (SignedPrep.PreparedReportInput.physicalHeaders seed allocation) (cut.assignmentWithSeed seed)
      fit cc emission owned bankStart stride wiring counts address memories here wordsAt
      (rawBase:=rawBase) (placed:=placed) (written:=written) (host:=host) (index:=idx) (width:=width) (pinRegion:=pins)
      slotted keep arenaFit rfl assigned.choose_spec.1 assigned.choose_spec.2
      assigned.choose_spec.1.1 assigned.choose_spec.1.2.1
      hm quotas.1.batch quotas.1.short quotas.1.gadgets quotas.2.1 core.owner_site
      (by simpa only [one_mul] using quotas.1.scale) quotas.2.2.2.1 quotas.2.2.2.2.1 quotas.2.2.2.2.2.1
      quotas.2.2.2.2.2.2.1 (fun c => ⟨(finished c).1,(finished c).2 (header*logWidth r₁ (l+1))⟩)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalReportedOwners

/-! The cells of the original returned candidate read their registered owners after sparse emission. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Specialize the sparse owner read to the publication and the opening of a single returned
candidate. The two projections jointly identify all the native circuit and program parameters. -/
private def returnedOwnerRead (levels : List Level) (inputs : Array Expr) : TermElabM Expr := do
  let method := Lean.mkConst ``CandidateReportPublication.proposedOwnersOnReturn levels
  forallTelescope (← inferType method) fun args _ => do
    let names ← args.mapM fun arg => arg.fvarId!.getUserName
    let mut values : Std.HashMap FVarId Expr := {}
    for (key, projection) in [(`K, ``ReturnedCandidateReports.toPublication),
        (`opening, ``ReturnedCandidateReports.toOpening)] do
      let some i := names.idxOf? key | throwError "missing original owner-read input {key}"
      let projected := mkAppN (Lean.mkConst projection levels) inputs
      let pattern ← inferType args[i]!
      let observed ← inferType projected
      for (formal, actual) in pattern.getAppArgs.zip observed.getAppArgs do
        if formal.isFVar then values := values.insert formal.fvarId! actual
      values := values.insert args[i]!.fvarId! projected
    let some stop := names.idxOf? `ownerAt | throwError "missing the registered owner's word"
    let native ← (args.extract 0 stop).mapM fun arg => do
      let some value := values.get? arg.fvarId! |
        throwError "missing the original owner-read parameter {← arg.fvarId!.getUserName}"
      return value
    return mkAppN method native

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``ReturnedCandidateReports.toOpening
  let levels := prior.levelParams.map Level.param
  let proof ← forallTelescope prior.type fun inputs _ => do
    mkLambdaFVars inputs (← returnedOwnerRead levels inputs)
  let name := `OAI.Computability.BorderVNP.RoutingISA.Evaluator.SignedPrep.ReturnedCandidateReports.ownersOnOriginalReturn
  addDecl (.thmDecl { name, levelParams := prior.levelParams, type := ← inferType proof, value := proof })
  addDocStringCore name "Every emitted row of the returned candidate reads its registered routed owner, using the publication and opening of that same return."

/-- Read the original native coordinates directly from the returned candidate's dependent type. -/
elab "originalReportedOwners% " obtained:term:max registered:term:max : term => do
  let actual ← elabTerm obtained none
  let some report ← whnfUntil (← inferType actual) ``ReturnedCandidateReports |
    throwError "expected the original returned candidate reports"
  let method := Lean.mkConst ``ReturnedCandidateReports.ownersOnOriginalReturn report.getAppFn.constLevels!
  let read := mkAppN method (report.getAppArgs.push actual)
  return mkApp read (← elabTerm registered none)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
