module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0632
public import OAI.Computability.BorderVNP.PlaneProof.S0598
public import OAI.Computability.BorderVNP.PlaneProof.S0588B
public import OAI.Computability.BorderVNP.PlaneProof.S0479
public import OAI.Computability.BorderVNP.PlaneProof.S0668B
public import OAI.Computability.BorderVNP.PlaneProof.S0620B
public import OAI.Computability.BorderVNP.PlaneProof.S0610
public import OAI.Computability.BorderVNP.PlaneProof.S0669
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPostOperandsFromFeasibility

/-! # The deployed physical post operands on an original positive processor prefix -/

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
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "hold₁" => cal.frozenRouteBlock chart reader chargeFit
local notation3 (prettyPrint := false) "boots₁" => cal.frozenSites_boots grid qpos position chart reader chargeFit hold₁
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

open RoutingISA.Evaluator.ScheduleClock TeamContraction.JointHeader
local notation3 (prettyPrint := false) "wired₁" => CellEntries.SewnTape.wiring (regs:=64) (w:=w₁) (ec:=ec₁)
  (width:=w₁+1) prog₁ (geo₁).fits free₁ pins₁
local notation "params₁" => pairedTableParameters (l+1) (size₁)
local notation "scalars₁" => Fintype.card (paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α (r₁) (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α (ξ₁) (r₁) (l+1) (R₁+1)⌉₊
local notation "route₁" => 512*(cube.pred+1+BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)
local notation3 (prettyPrint := false) "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local notation "argWidth" => BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation "finish₁" => ScheduleClock.cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width argWidth
local notation "read₁" => BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local notation "readerInputs" => Fintype.card (Board.Physical params₁ (budget₁+6) w₁ identifiers)
local notation "selectedCost" => uniformWindows r₁ (R₁+1) outside₁ public₁ local₁ route₁ fixed₁ finish₁ read₁


local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "ctl₁" => RoutingOutputs.controlsBase origin₁
  (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
local notation3 (prettyPrint := false) "offsets₁" =>
  (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).ends
local notation3 (prettyPrint := false) "guesses₁" => Fintype.card (Guess (Fin params₁) reader.gridRank
  (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))

local notation3 (prettyPrint := false) "publicRoute" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u publicRoute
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
local notation3 (prettyPrint := false) "rawTally" => SignedTaskArena.rawAddress initial₁
  (selectedTask).cube.header.profile (selectedTask).cube.n (selectedTask).cube.header.d (selectedTask).cube.header.cap

open TeamContraction.JointHeader
local notation3 (prettyPrint := false) "boot(" live ")" => (boots₁).2.choose live

/-- Static feasibility on the actual deployed packet, control pointer and team count. -/
def SignedCalendarAt.NativeWriterFeasibility : Prop :=
  let task := selectedTask
  let sorts := cal.frozenPacketSortShape grid position
  task.DeployedFeasiblePost initial₁ directory₁ ctl₁ cap₁ cube.pred (BorderVNP.Cube.alphabet scales.α (l+1))
        task.cube.header.cap w₁ readerInputs guesses₁ reader.gates pins₁ r₁ sorts.1 sorts.2.1
        (Nat.clog 2 (r₁*(2*l+1)+1)) outside₁
        ⌈publicWork (task.cube.n+1) scales.α r₁ (l+1) (R₁+1)⌉₊
        ⌈localWork (task.cube.n+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊ reader.charge (R₁+1) params₁ scalars₁

/-- All physical requests on the positive starts of the selected calendar. -/
noncomputable def SignedCalendarAt.NativeWriterFamily (live : Fin pins₁ → Bool) : Type :=
  BootedPinStart.OriginalWriterFamily selectedTask (boot(live)) layout₁ hold₁

set_option cleanup.letToHave false in
set_option maxHeartbeats 6500000 in
set_option maxRecDepth 16000 in
/-- At the installed grid, any actual positive startup, original prefix and
observed public fields determine the complete physical post operands. -/
noncomputable def SignedCalendarAt.postOperandsWithFeasible
    (feasible : cal.NativeWriterFeasibility grid qpos position chart reader chargeFit)
    (live : Fin pins₁ → Bool)
    : cal.NativeWriterFamily grid qpos position chart reader chargeFit live :=
  fun x active u fields seen =>
    let b₀ := boot(live)
    let node := b₀ x u
    have keptSource : BootedPinStart.PublishedSourceReadback selectedTask (b₀ x) active u initial₁ fields origin₁
        (6+3*reader.gates+readerInputs) pins₁ :=
      BootedPinStart.PublishedReadbackFamily.readAt selectedTask b₀
        (cal.frozenPublishedReadback grid qpos position chart reader chargeFit hold₁ live)
        x active u fields seen
    have baseAt : (node.start.pub 0).val=(initial₁).frame :=
      congrFun (cal.frozenSites_frames grid qpos position chart reader chargeFit) u
    let request : FragmentRows.WriterPostRequest selectedTask (b₀ x) active u := {
      directory := directory₁
      offsets := offsets₁
      control := ctl₁
      liveStart := (RoutingOutputs.bases origin₁ (selectedTask).cube.cables (selectedTask).cube.cells (directory₁).entries).livePairs
      portCount := (directory₁).teams*(directory₁).sites
      limit := outside₁
      budget := (selectedCost).argumentsCalls
      startup := initial₁
      reserve := cap₁
      «axes» := cube.pred
      groups := BorderVNP.Cube.alphabet scales.α (l+1)
      cap := (selectedTask).cube.header.cap
      query := readerInputs
      guesses := guesses₁
      gates := reader.gates
      indexWidth := pins₁
      parameters := params₁
      scalars := scalars₁
      batch := r₁
      length := l+1
      logPower := E+2
      readerTicks := reader.charge
      alpha := scales.α
      exponent := ξ₁
      wp := (cal.frozenPacketSortShape grid position).1
      wd := (cal.frozenPacketSortShape grid position).2.1
      privateSize := Nat.clog 2 (r₁*(2*l+1)+1)
      fields := fields
      head := baseAt
      feasible := feasible
      destination := origin₁
      readback := keptSource
      team := u
      slot := ad₁
      packet := packet₁ u
      copy := (wiringWith prog₁ P₁ selectedSites pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits).transferFrame u (layout₁).header (initial₁).broadcastBase
      advice := ((initial₁).unitAddresses ad₁ (packet₁ u)).advice
      layout := cal.frozenPublicationPinLayout grid qpos position chart reader chargeFit u
      gap := (selectedTask).p.privateGap
      base := signedBudgetWords w₁ outside₁
      packetOrigin := origin₁
      cables := (selectedTask).cube.cables
      cells := (selectedTask).cube.cells
      rawBase := rawTally
      who := u.val
      subtotal := w₁
      fresh := fresh₁
      areaSlots := cap₁
      gateCount := (table₁).size
      outputs := (located₁).outputs
      width := w₁
      off := (initial₁).literal/4
      stripe := stripe₁
      literal := cal.frozenPublicationLiteral grid qpos position chart reader chargeFit u }
    request

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCheckedReturnedSitesTerm

/-! # Recovering the native decoder operands from returned pinned builders -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CalendarReturnedSiteElab

open Lean Elab Term Meta

private def headed (expression : Expr) (head : Name) : MetaM Expr := do
  let some result ← whnfUntil expression head | throwError "expected {head} in returned builder"
  pure result

/-- Recover the two families occurring in the original returned witness,
with the same raw header, layout, extent, frame and builder binders. -/
private def returnedFamilies (source : Expr) : MetaM (Expr × Expr × Level) := do
  forallBoundedTelescope (← inferType source) (some 2) (whnfType := true) fun header claim => do
    unless header.size == 2 do throwError "expected a raw header and its admission"
    let rec collect (now : Expr) (binders : Array Expr) : List Name → MetaM (Expr × Expr × Level)
      | nm :: rest => do
        let quant ← headed now ``Exists
        withLocalDeclD nm quant.getAppArgs[0]! fun binder =>
          collect (mkApp quant.getAppArgs[1]! binder) (binders.push binder) rest
      | [] => do
        let sourceFacts ← headed now ``And
        let reports ← headed sourceFacts.getAppArgs[1]! ``And
        let result ← headed reports.getAppArgs[1]! ``Exists
        let siteType := result.getAppArgs[0]!
        if siteType.containsFVar (binders[3]!.fvarId!) then
          throwError "site type depends on a builder"
        let sites ← mkLambdaFVars (header ++ binders.extract 0 3) siteType
        let property ← mkLambdaFVars (header ++ binders) result.getAppArgs[1]!
        return (sites, property, result.getAppFn.constLevels!.head!)
    collect claim #[] [`wire,`extent,`physicalFrame,`builder]

/-- Reuse the arguments already present in the recorded decoder instead of
resolving its large dependently typed arena and programs a second time. -/
private def decoderInputs (route : Expr) : MetaM (NameMap Expr) := do
  forallBoundedTelescope (← inferType route) (some 2) (whnfType := true) fun bs result => do
    unless bs.size == 2 do throwError "the decoder does not take the returned frames and checks"
    let dom ← headed (← inferType bs[0]!) ``TeamContraction.AdmittedPinnedFrames
    let info ← getConstInfo ``TeamContraction.AdmittedPinnedFrames
    let mut supplied ← forallBoundedTelescope info.type (some dom.getAppNumArgs) fun formals _ => do
      let mut map : NameMap Expr := {}
      for binder in formals, value in dom.getAppArgs do
        map := map.insert (← binder.fvarId!.getUserName) value
      pure map
    supplied := supplied.insert `Passed (← inferType bs[1]!)
    if !bs.any (fun x => result.containsFVar x.fvarId!) then
      supplied := supplied.insert `Result result
    return supplied

/-- Assemble only the arguments recorded in the real route and chosen source. The
kernel checks the resulting ordinary application when it is used as a term. -/
private def positional (route real checks : Expr) : MetaM Expr := do
  let (sites, property, siteSort) ← returnedFamilies real
  let supplied : NameMap Expr := (← decoderInputs route) |>.insert `route route |>.insert `Publication sites
    |>.insert `K property |>.insert `real real |>.insert `checks checks
  let info ← getConstInfo ``TeamContraction.checkedReadbackOfPinnedBuilders
  let fn ← mkConstWithFreshMVarLevels info.name
  let mut ty := info.instantiateTypeLevelParams fn.constLevels!
  let mut args := #[]
  while ty.isForall do
    let .forallE name domain body _ := ty | unreachable!
    let some v := supplied.find? name | throwError "decoder missing formal parameter {name}"
    if name == `Result || name == `Publication then
      let .sort level := domain.getForallBody | throwError "unexpected universe binder {name}"
      let actual ← if name == `Result then getLevel v else pure siteSort
      unless ← isLevelDefEq level actual do
        throwError "universe mismatch on {name}: {level} versus {actual}"
    args := args.push v
    ty := body
  let fn ← instantiateMVars fn
  return mkAppN fn args

/-- Apply the checked readback theorem to the route, its returned sites and its header checks. -/
elab "checkedReturnedSites% " dec:term "," src:term "," chk:term : term => do
  let route ← elabTerm dec none
  let real ← elabTerm src none
  let checks ← elabTerm chk none
  synthesizeSyntheticMVarsNoPostponing
  positional route real checks

end Diagonal.CalendarReturnedSiteElab

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPlannerCandidateSites

/-! # The returned native candidate on the report planner’s cube -/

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
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit

local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

open Packing.RoutingOutputs Packing.CellAddresses TeamContraction.JointHeader CompactMachine
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex

private def receivedPlannerEvidence {claim : Prop} («given» : claim) : PSigma (fun p : Prop => p) :=
  ⟨claim,«given»⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 32000000 in
private noncomputable def SignedCalendarAt.plannerEvidenceForSite
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (encoded : ((code₁ values) h).val=p.profile)
    (fixed : Routing.Block (R₁+1)) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) :=
  let same := cal.frozenPlannerTask_eq grid qpos position chart reader chargeFit
  let returned := cal.frozenSites_header_boot grid qpos position chart reader chargeFit fixed pin p wire
  let roster := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
  let node := roster.2.choose pin ⟨wire.val,returned.choose⟩
  fun (u : Fin (R₁+1)) (g : Fin (node u).start.guessWidth → Bool) (valid : RoutingISA.LocalRow.declarationInRange p.cube) allowed =>
    let original := cal.frozenCandidateSites grid qpos position chart reader chargeFit routing values h p encoded
      fixed pin wire u g valid allowed
    @receivedPlannerEvidence _ (returnedSiteAtPlanner% original.down (node u).installed_routines_at
      (congrArg SignedTaskArena.Layout.cube same))

set_option cleanup.letToHave false in
set_option maxHeartbeats 32000000 in
/-- The very same physical return, read at the equal cube layout used by the
report planner. Both the native site and its recorded RAM refer to this pin. -/
noncomputable def SignedCalendarAt.frozenPlannerCandidateSites
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (encoded : ((code₁ values) h).val=p.profile)
    (fixed : Routing.Block (R₁+1)) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) :=
  fun u g valid allowed =>
    let observed := cal.plannerEvidenceForSite grid qpos position chart reader chargeFit routing values h p encoded
      fixed pin wire u g valid allowed
    @PLift.up observed.1 observed.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedCandidateWriterResult

/-! # The result type of the selected physical writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

private def lookupLevels : List Level := [Level.param `u_1, Level.param `u_2, Level.param `u_3]

local elab "selectedPhysicalTypeFamily%" : term => do
  let old := Lean.mkConst ``selectedLookupOfCandidateWriters lookupLevels
  forallTelescope (← inferType old) fun args result => mkLambdaFVars args result

/-- The returned sites on the very wire and frame selected by the positive
candidate writer. Its parameters are those of `selectedLookupOfCandidateWriters`. -/
noncomputable def selectedPhysicalWriterType.{u_1,u_2,u_3} := selectedPhysicalTypeFamily%

local elab "selectedPhysicalSignature%" : term => do
  let old := Lean.mkConst ``selectedLookupOfCandidateWriters lookupLevels
  let family := Lean.mkConst ``selectedPhysicalWriterType lookupLevels
  forallTelescope (← inferType old) fun args _ => mkForallFVars args (mkAppN family args)

/-- The original writer selection, with its dependent return type named before
specializing to a calendar. -/
noncomputable def selectedPhysicalWriter.{u_1,u_2,u_3} : selectedPhysicalSignature% :=
  @selectedLookupOfCandidateWriters.{u_1,u_2,u_3}

/-- Keep the selected result type as an application of the named type family
when the physical arguments are specialized. -/
elab "namedPhysicalLookup%" actual:term:max : term => do
  let old ← elabTerm actual none
  unless old.isAppOf ``selectedLookupOfCandidateWriters do throwError "expected the selected physical writer"
  return mkAppN (Lean.mkConst ``selectedPhysicalWriter old.getAppFn.constLevels!) old.getAppArgs

end TeamContraction

end BorderVNP
end Computability
end OAI

end
