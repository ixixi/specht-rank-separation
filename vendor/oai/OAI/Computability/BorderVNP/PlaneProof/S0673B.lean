module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0615B
public import OAI.Computability.BorderVNP.PlaneProof.S0662
public import OAI.Computability.BorderVNP.PlaneProof.S0655
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0662B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0326
public import OAI.Computability.BorderVNP.PlaneProof.S0485B
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0530B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReplayCandidateBanks

/-! # The original candidate on the returned routing processors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- Read the original signed candidate using the public registers recorded
by the very same received team history. -/
noncomputable def PreparationFrame.SelectedLookupSites.siteOnHistory
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u) (u : Fin (R+1)) :=
  (chosen.returnedSite x u).rebankPublic (actual u).1 (actual u).2.1

/-- The geometry return, private placement, control pointer and shared writer
are the original attained reads after fixing the team memory. -/
theorem PreparationFrame.SelectedLookupSites.siteOnHistory_stages
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u) (u : Fin (R+1)) :
    let physical := chosen.siteOnHistory x H actual u
    let registered := chosen.returnedSite x u
    physical.geometry=registered.geometry ∧ physical.middle=registered.middle ∧ physical.old=registered.old ∧
    physical.control=registered.control ∧ physical.receipt.history.dataInput=registered.receipt.history.dataInput ∧
    physical.receipt.history.sharedInput=registered.receipt.history.sharedInput ∧
    F.source x u=readings physical.receipt.history.sharedInput := by
  obtain ⟨first,medium,previous,control,data,shared⟩ := (chosen.returnedSite x u).rebankPublic_fields
    (actual u).1 (actual u).2.1
  exact ⟨first,medium,previous,control,data,shared,(chosen.projection.image x u).trans (congrArg readings shared).symm⟩

/-- Any dependent report check on the observed public registers proves the
same check on the registered sites, retaining its true control return. -/
theorem PreparationFrame.SelectedLookupSites.siteOnHistory_iff
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u)
    (test : ∀ (front : Fin (R+1) → Arg → Word w) (routines : Fin (R+1) → TeamOpcode.Macros w 8),
      (∀ u, CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase (PL u)
        (G.processorFields u pin (back x).val (ib u) (hb u) (sb u)) (BF u) (guess u) (front u)
        (routines u) (reg (back x) u) (mem (back x) u) host key sizes N cell recv amount) → Prop) :
    test (fun u => (H u).pub) (fun u => (H u).macros) (chosen.siteOnHistory x H actual) ↔
      test ((pub ∘ back) x) ((mac ∘ back) x) (chosen.returnedSite x) := by
  have transport {front : Fin (R+1) → Arg → Word w} {routines : Fin (R+1) → TeamOpcode.Macros w 8}
      (frontEq : ∀ u, front u=(pub ∘ back) x u) (routinesEq : ∀ u, routines u=(mac ∘ back) x u) :
      test front routines (fun u => (chosen.returnedSite x u).rebankPublic (frontEq u) (routinesEq u)) ↔
        test ((pub ∘ back) x) ((mac ∘ back) x) (chosen.returnedSite x) := by
    have sameFront := funext frontEq
    have sameRoutines := funext routinesEq
    subst front routines
    rfl
  exact transport (fun u => (actual u).1) (fun u => (actual u).2.1)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalHostPublicationAtSiteTerm

/-! # The physical publication at a selected exterior and team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term PackedHistoryCircuit TeamContraction
open RoutingISA.Evaluator.SignedPrep

private def selectedStage (selectedType value x team : Expr) (field : Name) : Expr :=
  mkAppN (mkConst field selectedType.getAppFn.constLevels!)
    ((selectedType.getAppArgs.push value) ++ #[x,team])

private def slottedReturn (pin site : Expr) : TermElabM Expr := do
  let some native ← whnfUntil (← inferType pin) ``PublishedPin | throwError "expected the observed physical pin"
  let some receipt ← whnfUntil (← inferType site) ``CandidateSite | throwError "expected the selected original site"
  let get (name : Name) := mkAppN (mkConst name receipt.getAppFn.constLevels!) (receipt.getAppArgs.push site)
  return mkAppN (mkConst ``PublishedPin.actual_slotted native.getAppFn.constLevels!)
    (native.getAppArgs ++ #[pin, get ``CandidateSite.epoch, get ``CandidateSite.published])

/-- Read the capacity of the private layout, the routing header, the stored packet and the
published pin at a specified exterior and team. All four refer to the site's own native
geometry and the two returns of its epoch and directory programs. -/
elab (name := nativeHostPublicationAt) "nativeHostPublicationAt% " planner:term:max routing:term:max values:term:max hist:term:max
    selected:term:max exterior:term:max team:term:max : term => do
  let op ← elabTerm planner none
  let some fixed ← whnfUntil op ``SignedCalendarAt.frozenPlannerTask | throwError "expected the original planner task"
  let parameters ← fixed.getAppArgs.mapM exprToSyntax
  let task ← `(@SignedCalendarAt.frozenPlannerTask $parameters*)
  let original ← elabTerm selected none
  let some info ← whnfUntil (← inferType original) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the chosen original returned sites"
  let x ← elabTerm exterior none
  let u ← elabTerm team none
  let reached := selectedStage info original x u ``PreparationFrame.SelectedLookupSites.returnedSiteStages
  let site := selectedStage info original x u ``PreparationFrame.SelectedLookupSites.returnedSite
  let found := mkProj ``And 0 reached
  let some returned ← whnfUntil (← inferType found) ``Exists | throwError "expected the return of the chosen team"
  let result := mkAppN (mkConst ``Exists.choose_spec returned.getAppFn.constLevels!) (returned.getAppArgs.push found)
  withLetDecl `observedSite (← inferType result) result fun result => do
    let on ← exprToSyntax (mkProj ``And 0 result)
    let hardware := mkProj ``And 1 (mkProj ``And 1 (mkProj ``And 1 result))
    let boot ← exprToSyntax (mkProj ``And 0 hardware)
    let issued := mkProj ``And 1 hardware
    let pin ← exprToSyntax (mkProj ``And 0 issued)
    let packet ← exprToSyntax (mkProj ``And 0 (mkProj ``And 1 issued))
    let geometry ← elabTerm (← `(geometryFromNative% $task $routing $values $hist $team $boot $pin $packet $on)) none
    let data := mkProj ``PLift 0 geometry
    withLetDecl `registeredPhysical (← inferType data) data fun physical => do
      let actual ← slottedReturn (mkProj ``And 1 (mkProj ``And 1 physical)) site
      let fits := mkProj ``And 0 (mkProj ``And 1 actual)
      let paired := mkAppN (mkConst ``And.intro) #[← inferType fits,← inferType physical,fits,physical]
      let body ← mkLetFVars #[physical] paired
      mkLetFVars #[result] body

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPrivateWordReadback

/-! # The geometry and private words read from the original frozen packet -/

namespace OAI
namespace Computability
namespace BorderVNP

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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

variable {SeedInput : Type} [Fintype SeedInput] (x : SeedInput → Bool)
local notation3 (prettyPrint := false) "words" => ((plan.execute G₀ order position SeedInput).choose).eval x
local notation3 (prettyPrint := false) "good" => (plan.frozenLeaf G₀ order position W code sites edges ports table x).property
variable (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (plan.frozenLeaf (tapeTemplate p fit pins) order position W code sites edges ports table x)
      plan.compiled.machine.epoch T).Index)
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
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
open BorderVNP.Cube VPVNP.BurstRAM VPVNP.VerifierNetwork
open Packing.RoutingOutputs Packing.CellAddressCircuit GeometryFrameEncoding DiagonalResidueRAM

variable {mw reserve cellBits : ℕ}
    (wr : WidthRanges S (d+1) T (60*logWidth r (k+1))) (hm : 0 < «m»)
    (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) j ≃ Fin (widths j))
    (bf : broadcastWidth (fan S) widths T ≤ reserve)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r (k+1)))
    (cf : cells ≤ 2^cellBits) (extend : 60*logWidth r (k+1) ≤ «mw»)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (origin : ℕ) (mem : Memory mw)

local notation3 (prettyPrint := false) "data" => plan.frozenIssuedReportGeometry G₀ order position W code sites edges ports table x
  wr hm widths ord bf G₁ number vf cf extend q
local notation3 (prettyPrint := false) "rawPins" => @TerminalCells.originalPins ((fan S)^T) tiles _ sitePos
  (RowTrace.flatOffset (RowTrace.compiledOffset S (d+1)) T)
local notation3 (prettyPrint := false) "reportEdgeEq" =>
  (plan.signedReportArena_cables p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits).symm
local notation "rest" => Frame.initial (fun _ : Outputs 0 mw => Sum.inr false)

set_option maxRecDepth 9000 in
set_option maxHeartbeats 4000000 in
/-- The geometry image and private words of the attained terminal packet are precisely
those of the numbered sites, ports and cable rectangle read by the report program.
Its empty output tail contributes no extra words. -/
theorem frozenCandidateReportFieldWords
    (issued : Image (data).1 rawPins (id : Fin ((R+1)*tiles) → Fin ((R+1)*tiles)) (data).2 origin (readings mem) ∧
      ∀ i : Fin (cells+((deliveries).entries+cells)),
        readings mem (origin+(B).edgeRows*3+RoutingOutputs.count (B).edgeRows cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          ParseBatchSort.value (fun j => (privateViews (data).1 rawPins).eval (data).2 (i,j))) :
    Image ((data).1.castRect rfl reportEdgeEq) ((B).siteID ∘ original) ((B).portID ∘ live ∘ finProdFinEquiv.symm)
        (data).2 origin (readings mem) ∧
      ∀ i : Fin (((arena).cells+((deliveries).entries+(arena).cells))+0),
        mem (origin+(arena).cables*3+RoutingOutputs.count (arena).cables (arena).cells (deliveries).entries ((deliveries).teams*(deliveries).sites)+i.val) =
          word mw (ParseBatchSort.value fun j => (withPrivateViews ((data).1.castRect rfl reportEdgeEq)
            ((B).siteID ∘ original) rest).eval (data).2 (.inl (i,j))) := by
  have named : rawPins=(B).siteID ∘ original :=
    plan.frozen_original_pins G₀ order position W code sites edges ports table x q deliveries sitePos
  constructor
  · apply Image.castCables
    exact plan.frozen_routing_image G₀ order position W code sites edges ports table x q deliveries sitePos
      (data).1 (data).2 origin (readings mem) issued.1
  · apply castCables_privateWords reportEdgeEq
    apply privateWords_without_tail
    intro i
    exact (issued.2 i).trans (congrArg
      (fun pins => ParseBatchSort.value (fun j => (privateViews (data).1 pins).eval (data).2 (i,j))) named)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedLookupExterior

/-! # The issuing exterior of a returned site on the common wire -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

/-- The original header exterior that supplies this returned site. -/
noncomputable abbrev PreparationFrame.SelectedLookupSites.issuingExterior
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (_chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) : HeaderExterior skeleton header :=
  back x

/-- Both sides refer to the same physical candidate, including its native inventory. -/
theorem PreparationFrame.SelectedLookupSites.issuingExterior_site
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (u : Fin (R+1)) :
    chosen.site (chosen.issuingExterior x) u = chosen.returnedSite x u := rfl

open Lean Meta Elab Term
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0662B (reachedLookupProjection)

/-- Read the original exterior using all parameters of this selected lookup. -/
elab "originalLookupExterior%" source:term:max exterior:term:max : term => do
  let original ← reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.issuingExterior
  let .forallE _ domain _ _ ← whnfForall (← inferType original) | throwError "expected a map from the installed exterior"
  let x ← elabTerm exterior (some domain)
  pure (mkApp original x)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
