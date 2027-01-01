module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0656
public import OAI.Computability.BorderVNP.PlaneProof.S0676B
public import OAI.Computability.BorderVNP.PlaneProof.S0616
public import OAI.Computability.BorderVNP.PlaneProof.S0676
public import OAI.Computability.BorderVNP.PlaneProof.S0673B
public import OAI.Computability.BorderVNP.PlaneProof.S0571
public import OAI.Computability.BorderVNP.PlaneProof.S0679
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedSourceHostOnPrefix

/-! # Original delivered bundles at the checked lookup's own reached team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- At its own checked site a returned lookup matches the physical rows and
delivers all original retained bundles at the corresponding selected cells. -/
theorem ReturnedCandidateReports.sourceHostAtOwnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)} :
    ∀ j : Fin d.entries, (∃ c∈(source).cells q u, c.number=(host j).val) →
      (frozen j).delivered (report(u)) d.description
          (OpenSuffix.hostImage ((U u).pub 0).val (readings (visit u).owned.val.2.2)) ∧
      (frozen j).SiteRoom (report(u)) w d.description := by
  have matched := actual.sourceRows N t cell recv size raw site origin state siteID edgeID portID F
    original live host hdr body factors bank slot counts u
  exact ReturnedCandidateReports.hostOnPrefix N t cell recv size raw site origin state siteID edgeID portID F
    original live host hdr body factors bank slot counts U active actual u matched ((source).cells q u) matched

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarNumberedPrivateFields

/-! # The calendar geometry's private fields at their numbered report addresses -/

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
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "free₁" => (selectedSites).enrichedFree prog₁ P₁ (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "widths₁" => fun i =>
  Fintype.card (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i =>
  Fintype.equivFin (Machine.Guess S (d₁+1) (fun _ _ => 60*logWidth r₁ (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "arenaBase" =>
  Allocation.stop ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁ w₁
open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyPacketEmit

local notation3 (prettyPrint := false) "addresses" => reader.deployedReferenceAddresses initial₁ selectedTask directory₁
  (adviceOffsetWith prog₁ r₁ 32 64 w₁ (l+1)) outside₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "bounds₁" => cal.frozenSpliceBounds grid
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "numberIDs" => (Fintype.equivFin identifiers).toEmbedding.trans Fin.valEmbedding

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
/-- The actual issued natural-valued geometry and private fields yield every
native word of the selected report at the physical origin of its reader. -/
noncomputable def SignedCalendarAt.numberedPrivateFieldReadback
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F) (hist : history(values))
    (mem : Memory w₁) (issued : cal.IssuedPrivateFields grid qpos position chart reader chargeFit values hist (readings mem)) :=
  let rawOrigin := Allocation.dest ((initial₁).next+7*(dir₁).candidates) cap₁ ceiling₁ (located₁).outputs w₁
  have baseEq : rawOrigin=origin₁ := by
    rw [(cal.frozenSourceRoom grid qpos position chart reader chargeFit).1,(located₁).reserved_size]
  let sizes := (cal.frozenPacketInputs grid position grid.sites_pos).2.1
  PLift.up (
    (plan₁).frozenCandidateReportFieldWords (D:=D) (m:=«m») (e:=paid) (S:=S) (R:=R₁) (r:=r₁) (pins:=pins₁)
      (link:=ℓ₁) (k:=l) (d:=d₁) (a:=extra₁) (regs:=64) (rw:=w₁) (ec:=ec₁) (width:=w₁+1)
      (s:=size₁) (copies:=copies₁) (T:=T₁) (header:=header) (work:=Q)
      prog₁ (geo₁).fits W₁ position tag₁ sites₁ edges₁ ports₁ values x₁
      (fun t i z => ((ExternalSew.RowTrace.seedNumber S (d₁+1) t i) z).val) free₁ grid.count
      (Sum.inl : paid.Entry → identifiers) numberIDs (bounds₁).2.1 hist cube scales.α ξ₁ (bounds₁).1
      (geo₁).literalSize (bounds₁).2.2 number₁ (selectedTask).p arenaBase cap₁
      cal.seed.choose_spec.choose hm widths₁ slots₁ fit₁ sizes.2.2.2.2.2
      (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self _) sizes.2.2.2.2.1)) sizes.2.2.2.1
      grid.sites_pos origin₁ mem (by
        rw [←baseEq]
        exact issued))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedHistoryReportBanks

/-! # Transferring the returned publication and capacities to the observed team history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction
open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def lookupAndReport (selected data : Expr) (report : Name) : MetaM (Expr × Expr) := do
  let some chosen ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the selected native lookup"
  let some inhabited ← whnfUntil (← inferType data) ``Nonempty
    | throwError "expected an attained report"
  let some reached ← whnfUntil inhabited.appArg! report | throwError "expected attained {report}"
  return (chosen, reached)

private def historyReportAt (method report : Name) (chosen exterior history observation data : Syntax) : TermElabM Expr := do
  let selected ← elabTerm chosen none
  let x ← elabTerm exterior none
  let H ← elabTerm history none
  let actual ← elabTerm observation none
  let claim ← elabTerm data none
  let (native, reported) ← lookupAndReport selected claim report
  let tail ← forallBoundedTelescope (← inferType actual) (some 1) fun teams facts => do
    unless teams.size == 1 do throwError "expected one observation per issued team"
    let some pair ← whnfUntil facts ``And | throwError "expected a public register observation"
    let some rest ← whnfUntil pair.appArg! ``And | throwError "expected an observed macro library and a tail"
    mkLambdaFVars teams rest.appArg!
  let sig ← getConstInfo method
  forallTelescope sig.type fun args _ => do
    let names ← args.mapM fun b => b.fvarId!.getUserName
    let some c := names.idxOf? `chosen | throwError "missing selected lookup in method"
    let some k := names.idxOf? `data | throwError "missing attained report in method"
    let (lookupPattern, reportPattern) ← lookupAndReport args[c]! args[k]! report
    let formal := lookupPattern.getAppArgs ++ reportPattern.getAppArgs
    let values := native.getAppArgs ++ reported.getAppArgs
    let explicit : List (Name × Expr) := [(`chosen,selected),(`x,x),(`H,H),(`tail,tail),(`actual,actual),(`data,claim)]
    let supplied ← args.mapM fun formalArg => do
      let key ← formalArg.fvarId!.getUserName
      if let some (_, value) := explicit.find? (·.1 == key) then return value
      let some j := formal.findIdx? (· == formalArg) | throwError "missing original {key} for {method}"
      return values[j]!
    let fromLookup := lookupPattern.getAppFn.constLevels!.zip native.getAppFn.constLevels!
    let fromReport := reportPattern.getAppFn.constLevels!.zip reported.getAppFn.constLevels!
    let levels ← sig.levelParams.mapM fun param => do
      let some (_, actual) := (fromLookup ++ fromReport).find? (fun (l,_) => l == .param param)
        | throwError "missing original universe {param} for {method}"
      return actual
    return mkAppN (Lean.mkConst method levels) supplied

/-- Transfer the original publication to these observed processor histories. -/
elab "originalPublicationOnActual% " chosen:term:max x:term:max history:term:max actual:term:max data:term:max : term =>
  historyReportAt ``PreparationFrame.SelectedLookupSites.publication_onHistory ``CandidateReportPublication
    chosen x history actual data

/-- Transfer the original capacity witness to these observed processor histories. -/
elab "originalCapacityOnActual% " chosen:term:max x:term:max history:term:max actual:term:max data:term:max : term =>
  historyReportAt ``PreparationFrame.SelectedLookupSites.capacity_onHistory ``CandidateReportCapacity
    chosen x history actual data

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedOpeningOnHistory

/-! # Return the observed opener to its original registered lookup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Tactic
open RoutingISA.Evaluator.SignedPrep

private def openingIndices (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (argument, value) =>
    if argument.isFVar then some (argument.fvarId!, value) else none

private def observedTail (actual : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType actual) (some 1) fun teams statement => do
    unless teams.size == 1 do throwError "expected one observation per team"
    let some publication ← whnfUntil statement ``And | throwError "missing the returned public words"
    let some macros ← whnfUntil publication.appArg! ``And | throwError "missing the returned macro table"
    mkLambdaFVars teams macros.appArg!

/-- Transfer the original opening goal to the same selected site on the observed
team history. The remaining goal is its opening on that specific history. -/
elab "applyOriginalReportOpening" chosen:term:max exterior:term:max history:term:max actual:term:max : tactic =>
  withMainContext do
    let caller ← getLCtx
    let instances ← getLocalInstances
    let lookup ← elabTerm chosen none
    let x ← elabTerm exterior none
    let h ← elabTerm history none
    let seen ← elabTerm actual none
    let tail ← observedTail seen
    let goal ← getMainGoal
    let some selected ← whnfUntil (← inferType lookup) ``PreparationFrame.SelectedLookupSites
      | throwErrorAt chosen "expected the selected sites of the original lookup"
    let some opening ← whnfUntil (← goal.getType) ``CandidateReportOpening
      | throwError "expected an opening at the original registered site"
    let rule ← mkConstWithLevelParams ``PreparationFrame.SelectedLookupSites.reportOpening_of_siteOnHistory
    forallTelescope (← inferType rule) fun params conclusion => do
      let mut indices := openingIndices conclusion opening
      for param in params do
        if (← param.fvarId!.getUserName) == `chosen then
          let some shape ← whnfUntil (← inferType param) ``PreparationFrame.SelectedLookupSites
            | throwError "missing the lookup in the opening rule"
          indices := indices ++ openingIndices shape selected
      let mut applyRule := rule
      let mut ty ← inferType rule
      for param in params do
        let name ← param.fvarId!.getUserName
        if name == `data then
          let data ← withLCtx caller instances (mkFreshExprSyntheticOpaqueMVar ty.bindingDomain!)
          goal.assign (mkApp applyRule data)
          replaceMainGoal [data.mvarId!]
          return
        let value ← match name with
          | `chosen => pure lookup
          | `x => pure x
          | `H => pure h
          | `tail => pure tail
          | `actual => pure seen
          | _ => do
            let some (_, value) := indices.find? (·.1 == param.fvarId!)
              | throwError "the registered lookup and opening do not determine {name}"
            pure value
        applyRule := mkApp applyRule value
        ty := ty.bindingBody!.instantiate1 value
      throwError "missing the observed opening in the transfer rule"

end TeamContraction

end BorderVNP
end Computability
end OAI

end
