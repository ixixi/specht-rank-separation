module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0652
public import OAI.Computability.BorderVNP.PlaneProof.S0661
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0606B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMeasuredOwnedColumn

/-! # The actual owner on the packet of the measured calendar column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

set_option maxRecDepth 14000
set_option maxHeartbeats 7200000

private def declaredParameter (type : Expr) (wanted : Name) : MetaM Nat :=
  forallTelescope type fun xs _ => do
    let some i ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == wanted)
      | throwError "missing original calendar parameter {wanted}"
    return i

/-- The route and source of the measured preparation determine the installed
native call. Its actual owner table is the fourth input at that preparation. -/
private def measuredFundedOwner : MetaM Expr := do
  let .defnInfo prepared ← getConstInfo ``SignedCalendarAt.measuredPreparedColumn
    | throwError "expected the measured original calendar"
  lambdaTelescope prepared.value fun front _ => do
    let valid := front.back!
    forallTelescope (← inferType valid) fun _ result => do
      let some route ← whnfUntil result ``SignedCalendarAt.FrozenRouteChecks
        | throwError "expected the original field route check"
      let args := route.getAppArgs
      let calibrated := (args.extract 0 (args.size-3)).push valid
      let run := mkAppN (← mkConstWithLevelParams prepared.name) front
      let supply := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSuppliedAtRoutes) calibrated
      let selected := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) calibrated
      let some roster ← whnfUntil (← inferType selected) ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
        | throwError "expected the original calendar's native roster"
      let pinAt ← declaredParameter (← getConstInfo ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes).type `pin
      let pin := roster.getAppArgs[pinAt]!
      let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
        | throwError "expected the original route operands"
      let valuesAt ← declaredParameter shape.value `values
      let callPrefix := (calibrated.extract 0 valuesAt).push pin
      let clock ← whnf (← inferType run)
      let inputs ← whnf (← inferType supply)
      withLocalDecl `measured clock.binderInfo clock.bindingDomain! fun measured => do
        withLocalDecl `funded inputs.binderInfo inputs.bindingDomain! fun funded => do
          let source := mkProj ``Prod 1 (mkApp supply funded)
          let calls := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeCalls)
            (callPrefix ++ #[measured,source])
          let owner := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenBaseOwnerOfFundedCandidates)
            (calibrated ++ #[funded,calls])
          let returned := mkAppN run #[measured,source,mkProj ``Subtype 1 owner]
          mkLambdaFVars (front ++ #[measured,funded]) returned

local elab "measuredFundedOwnerType%" : term => do inferType (← measuredFundedOwner)

/-- The operation remaining after the measured calendar takes the real
owner table from the supplied native packet. -/
noncomputable abbrev SignedCalendarAt.MeasuredFundedOwnerResult : Type _ := measuredFundedOwnerType%

/-- Continue the measured calendar column with the owner table of the calls
run on its funded packet. The remaining inputs are the issued private rows
and their guarded completion. -/
noncomputable def SignedCalendarAt.measuredOwnedColumn : SignedCalendarAt.MeasuredFundedOwnerResult := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← measuredFundedOwner)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedRegisteredPrefixRuns

/-! # Original prefix runs for every source on the selected admitted report routes -/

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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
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
variable (frameBase outputBase : ℕ) (physicalFrames : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (physicalFrames u)
    (RoutingOutputs.controlsBase ((fun _ : Fin (R+1) => outputBase) u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM TeamContraction.ProcessorSlots Routing CellMacro.Generator RoutingISA.CompactMachine
local notation3 (prettyPrint := false) "Hist" => (packHistory leaf plan.compiled.machine.epoch T).Index
local notation3 (prettyPrint := false) "core(" h ")" => plan.signedCoreDirectory (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "rsrc(" h ")" => plan.signedReportSources (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)
local notation3 (prettyPrint := false) "rowsAt(" fs "," h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits (fs) (fun _ : Fin (R+1) => outputBase) v
local notation3 (prettyPrint := false) "recv(" h "," v ")" => plan.signedReceivedRows (R := R) (r := r) (pins := pins) (link := link) (k := k) (d := d) (a := a) (regs := regs) (rw := rw) (ec := ec) (width := width) (s := s) (copies := copies) (T := T) (header := header) (work := work) p fit W position code
  sites edges ports table words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
  arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase) v
local notation3 (prettyPrint := false) "routes" => fun h : Hist => (core(h)).Route cube.width
local notation3 (prettyPrint := false) "proposals" => fun (_ : Fin pins → Bool) (h : Hist) (v : (core(h)).Route cube.width) =>
  (u : Fin (R+1)) → ReportAssignments ((recv(h,v.val)).cells u)

variable {clockWidth tallyWidth : ℕ} (pub : Fin (R+1) → Arg → Word clockWidth)
    (reg : Fin (R+1) → Bank clockWidth) (args : Fin (R+1) → UnitAddresses) (readerPin : Fin pins → Bool)
    (layout : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0<clockWidth)
    (agreeWidth : ∀ u, (args u).header = layout.header) (base : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "claims" => Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool

/-- The common selected arena used by the report and startup indices. -/
private noncomputable abbrev reportArena := arena

/-- The history index of this installed epoch plan. -/
private noncomputable abbrev reportHist := Hist

variable (hdr : layout.header=JointHeader.PositiveFields.width profileBits cube.pred (BorderVNP.Cube.alphabet α (k+1))
      (declarationCap cube.pred (BorderVNP.Cube.alphabet α (k+1))
        (blocksFor (((R+1)*exterior ξ r (k+1)) : ℕ) (cube.h*cube.b) ((BorderVNP.Cube.alphabet α (k+1))^(cube.pred+1)))
        cube.b cube.h cube.width) (R+1) (parameters.parameters+parameters.report.gadgets) tallyWidth)
    (room : ∀ u, ((SewnTape.wiring p fit free pins).transferFrame u (args u).header (args u).dst).Fits clockWidth (base u))
    (enc : (reportHist (pins:=pins) (order:=order) plan p fit position table words good) ↪ (Fin profileBits → Bool))
    (B₀ : (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver (SewnTape.wiring p fit free pins) pub reg args readerPin z.val u)
local notation3 (prettyPrint := false) "U" => fun z u => (B₀ z u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "rawPins" => Fin pins → Bool

variable (allowed : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → RawBroadcast
      (reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits) → Prop)
    (template : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin pins → Bool) → (reportHist (pins:=pins) (order:=order) plan p fit position table words good) →
      (Fin ((R+1)*(parameters.parameters+parameters.report.gadgets)*tallyWidth) → Bool) → ℕ)
    (frames :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c, AdmittedPinnedFrames (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room ar hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e)
        (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        (plan.signedReportSources (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters
          arenaBase profileBits physicalFrames (fun _ : Fin (R+1) => outputBase)) i (enc h) c (allowed i h c)
        (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall (SewnTape.wiring p fit free pins) args readerPin layout fixed hw agreeWidth base room hdr
        (fun z u => (B₀ z u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
      (fun _ _ => rfl) (cube.cubeID e) i ⟨enc h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest :
      let ar := reportArena (S:=S) (R:=R) (r:=r) (link:=link) (k:=k) (d:=d) (a:=a) (T:=T) (header:=header) (cells:=cells)
        p cube α ξ arenaBase profileBits
      ∀ i h c,
        let owners := (plan.signedCoreDirectory (R:=R) (r:=r) (pins:=pins) (link:=link)
          (k:=k) (d:=d) (a:=a) (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (s:=s) (copies:=copies)
          (T:=T) (header:=header) (work:=work) p fit W position code sites edges ports table
          words good seeds free count pos num hp h cube α ξ calibrated lit hd number parameters.privateGap).owners
        ∀ v : Routed (b:=cube.b) (s:=cube.width) owners, allowed i h c (routeBroadcast ar owners v).val)
    (decoder : BootedPinStart.PreparedHistoryDecoder SparseExterior.driver (cube.cubeID e) (SewnTape.wiring p fit free pins) pub reg readerPin layout
      hdr enc args fixed hw agreeWidth base room B₀)
open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger _root_.OAI.Computability.BorderVNP.Cube.Physical
open TeamContraction.ProcessorSlots.BootedPinStart

variable (limit burst : ℕ) (privateRoom : TeamScales.width (k+1) (1/2) ≤ burst)
    (next : ∀ (z : {ext // PositiveExterior (SewnTape.wiring p fit free pins) args readerPin clockWidth ext ∧
        PinStart.preCallSupport (fun x team => (B₀ x team).start) (cube.cubeID e) ext})
      (u : Fin (R+1)), let node := B₀ ⟨z.val,z.property.1⟩ u
      PositiveContinuation (cube.cubeID e) SparseExterior.driver (k+1) (pub u)
        (TeamSiteEvents.macros (w:=clockWidth) (siteLibrary SparseExterior.driver) (nativeClock (k+1)))
        node.start.bank node.memory node.pins node.used limit)
local notation3 (prettyPrint := false) "teams" => BootedPinStart.supportedTeam (cube.cubeID e) B₀ limit burst privateRoom next
local notation3 (prettyPrint := false) "sourceRoutes" => fun hist : Hist =>
  {v : Routed (b:=cube.b) (s:=cube.width) (core(hist)).owners // (rsrc(hist)).pins v}
local notation3 (prettyPrint := false) "control" =>
  RoutingOutputs.controlsBase outputBase (arena).cables cells (deliveries).entries ((R+1)*tiles)
variable (gid : _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width → Fin parameters.report.gadgets)
    {reserve groups cap : ℕ} (headerData : JointHeader.PositiveFields reserve cube.pred groups cap (R+1)
      (parameters.parameters+parameters.report.gadgets) tallyWidth) (startup : Fin (R+1) → StartupArena)
variable (alignment : physicalFrames = fun _ => frameBase)

set_option maxRecDepth 12000
set_option maxHeartbeats 2600000
/-- Each locally registered chosen-frame prefix yields the complete family of
original runs required at this term: every original report word, every subtotal
and every team, with the hidden cable bank of this same term. -/
noncomputable def signedRegisteredOriginalPrefixRunsAtFrames (i : rawPins) (h : Hist) (v : (core(h)).Route cube.width × (core(h)).Bank) : OriginalReportRule :=
  let padded : (rsrc(h)).pins v.1.val :=
    (plan.signedReportSources_pins p fit W position code sites edges ports table words good seeds free count
      pos num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits physicalFrames
      (fun _ => outputBase) v.1.val).mpr v.1.property
  let nativeRoute : sourceRoutes h := ⟨v.1.val,padded⟩
  decoder.originalReportRule SparseExterior.driver G₁ pub reg readerPin layout args fixed hw
    agreeWidth base room task hdr enc B₀ (fun hist => (core(hist)).owners) (fun hist => rsrc(hist)) allowed
    template entries frames checked honest limit burst privateRoom next i h nativeRoute
    (plan.originalAtRestoredFrames p fit W position code sites edges ports table words good seeds free
      count pos num hp cube α ξ calibrated lit hd number parameters arenaBase profileBits frameBase outputBase
      physicalFrames pub reg args readerPin B₀ limit burst privateRoom next gid headerData startup alignment h v)


end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalRunsAtNext

/-! # The original prefix source on the actual prepared decoder continuation -/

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

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)

local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit

open BorderVNP.Cube.Physical.NativeAssignments DiagonalTallyCellReports CellMacro.Generator
open Shortening.PublicCapacity Diagonal.CellEntries

local notation3 (prettyPrint := false) "scalarIDs" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index

local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card scalarIDs

local notation3 (prettyPrint := false) "originalLayout" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "originalStartup" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (originalLayout).header

local notation3 (prettyPrint := false) "chosenBoot" =>
  cal.frozenSites_boots grid qpos position chart reader chargeFit (cal.frozenRouteBlock chart reader chargeFit)
local notation3 (prettyPrint := false) "sourcePin" h =>
  (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "groups₁" => BorderVNP.Cube.alphabet scales.α (l+1)
local notation3 (prettyPrint := false) "blocks₁" => BorderVNP.Cube.Physical.blocksFor
  ((R₁+1)*TeamScales.exterior ξ₁ r₁ (l+1) : ℕ) (cube.h*cube.b) (groups₁^(cube.pred+1))
local notation3 (prettyPrint := false) "capacity₁" => BorderVNP.Cube.Physical.declarationCap
  cube.pred groups₁ blocks₁ cube.b cube.h cube.width

set_option Elab.async false
set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
private noncomputable def runAtOriginalHistoryHeader
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) : (A : Type 1) × A :=
  let ready := cal.frozenPreparedRunAtCapacity grid qpos position chart reader chargeFit values h entries valid
    next capacity₁
  let result := fun base ownerTable issued raw hist v source =>
    let atHistory := ready base ownerTable issued raw hist v
    let actual := cal.frozenOriginalHeader grid qpos position chart reader chargeFit values hist v
    atHistory actual (fun _ => originalStartup) source
  ⟨_,result⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 14000 in
set_option maxHeartbeats 12000000 in
/-- Fix the continuation and its real prepared inverse before supplying
the owner table or issued data. The returned function still takes the original
source trace on that same inverse. -/
noncomputable def SignedCalendarAt.frozenOriginalRunsAtPreparedNext
    (values : matrices)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) (entries : histAt(values) → ℕ)
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : histAt(values)) (claim : Fin ((R₁+1)*(qdim)*w₁) → Bool),
      cal.FrozenRouteChecks grid qpos position chart reader chargeFit values h entries i hist claim)
    (next : BootedPinStart.NativeNext (selectedTask).id ((chosenBoot).2.choose (sourcePin h))
      (selectedSites).limit.val) :
    (runAtOriginalHistoryHeader cal grid qpos position chart reader chargeFit values h entries valid next).1 :=
  (runAtOriginalHistoryHeader cal grid qpos position chart reader chargeFit values h entries valid next).2

end Diagonal

end BorderVNP
end Computability
end OAI

end
