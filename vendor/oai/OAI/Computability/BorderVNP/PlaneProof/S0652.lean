module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0595
public import OAI.Computability.BorderVNP.PlaneProof.S0641
public import OAI.Computability.BorderVNP.PlaneProof.S0605
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0631
public import OAI.Computability.BorderVNP.PlaneProof.S0617B
public import OAI.Computability.BorderVNP.PlaneProof.S0631B
public import OAI.Computability.BorderVNP.PlaneProof.S0641B
public import OAI.Computability.BorderVNP.PlaneProof.S0566B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarMeasuredPreparedColumn

/-! # The measured continuation and reached preparation of a calendar column

One junction of the physical execution fixes the native calls, the inverse
of the joint routed preparation, and the report directory address on every
team of the live column. -/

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

variable (oper : FrozenExecutionAt cube b φ q adv c charge header (hm:=hm) (l+1))
    (qpos : 1 ≤ Q)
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

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask oper.grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "leaf(" v ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "history(" v ")" => (packHistory (leaf(v)) (plan₁).compiled.machine.epoch T₁).Index
local notation "identifiers" => paid.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation "qdim" => pairedTableParameters (l+1) size₁+Fintype.card identifiers
local notation3 (prettyPrint := false) "fullPin" h => (boxPinCodec (pairedTableParameters (l+1) size₁) reader.rankFits reader.boxFits).encode h

local notation3 (prettyPrint := false) "frameEntries(" vs ")" =>
  cal.frozenFrameEntries oper.grid qpos position chart reader chargeFit vs

universe u
/-- Supply the original inverse and the actual common address of its
directory. Each later check retains the same indexed inputs. -/
private def applyPreparationAtAddress {Preparation Fields : Type} {teams : ℕ}
    {Required : Preparation → (Fields → Fin teams → ℕ) → Type u}
    (request : (p : Preparation) → (base : Fields → Fin teams → ℕ) → Required p base)
    (p : Preparation) (address : ℕ) : PSigma (fun Remaining : Type u => Remaining) :=
  ⟨Required p (fun _ _ => address), request p (fun _ _ => address)⟩

attribute [local irreducible] applyPreparationAtAddress

set_option cleanup.letToHave false in
set_option maxHeartbeats 6000000 in
/-- The measured continuation accepts its true prepared fields and advances
to the allocated directory for the original team call. -/
private noncomputable def measuredPreparedDispatch
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) : PSigma (fun Requests : Type _ => Requests) :=
  let run := fun measured source =>
    let next := cal.frozenNativeNext oper.grid qpos position chart reader chargeFit (fullPin h) measured source
    let preparation := cal.frozenIssuedPreparationOfCandidates oper.grid qpos position chart reader chargeFit
      values h (frameEntries(values)) valid measured source
    let column := @SignedCalendarAt.issuedFrozenColumn D «m» _ F K _ _ paid S cube extra E p Q breadth sourcePower
      scales b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor l
      cal oper.grid qpos position ord common chart _ _ reader chargeFit values h next
    (@applyPreparationAtAddress _ _ _ _ column preparation.val (selectedTask).before.limit).2
  ⟨_,run⟩

/-- Use this column's original measured calls and reconstructed preparation
at its allocated address, before reading the owner table and issued reports. -/
noncomputable def SignedCalendarAt.measuredPreparedColumn
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (h : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁))
    (valid : ∀ (i : Fin pins₁ → Bool) (hist : history(values)) (claim : Fin ((R₁+1)*qdim*w₁) → Bool),
      cal.FrozenRouteChecks oper.grid qpos position chart reader chargeFit values h (frameEntries(values)) i hist claim) :=
  (measuredPreparedDispatch cal oper qpos position chart reader chargeFit values h valid).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSuppliedAtRoutes

/-! # Original funded packets at the calendar's attained route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

private def originalPacketRouteTerm : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calendar route telescope"
  forallTelescope shape.value fun params endType => do
    let some domain ← whnfUntil endType ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the route of the original issuer"
    let route := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) params
    let names ← params.mapM fun x => x.fvarId!.getUserName
    let pos := names.findIdx (· == `values)
    if pos ≥ params.size then throwError "expected the calendar tables parameter"
    let directory := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedDirectory)
      (params.extract 0 (pos+1))
    -- The key, slot and number of real cells come from this same directory.
    let sorts ← forallTelescope (← inferType directory) fun hs output => do
      let some dir ← whnfUntil output ``CellPacketGeometry.SiteWords.Directory
        | throwError "expected the indexed original directory"
      let args := dir.getAppArgs
      let some count ← whnfUntil args[2]! ``Nat.succ
        | throwError "expected the spare-cell extent"
      pure #[← mkLambdaFVars hs args[0]!, ← mkLambdaFVars hs args[1]!,
        ← mkLambdaFVars hs count.getAppArgs[0]!]
    let operation ← getConstInfo ``BootedPinStart.PreparedHistoryDecoder.suppliedPacketsAtRoute
    let fn := mkConst operation.name (operation.levelParams.map fun _ => .zero)
    let result := mkAppN fn (domain.getAppArgs ++ #[route] ++ sorts ++ #[directory])
    mkLambdaFVars params result

local elab "originalCalendarPacketAcquirerType%" : term => do
  inferType (← originalPacketRouteTerm)

/-- The packet-assembly operation on the installed original routing and directory. -/
noncomputable abbrev SignedCalendarAt.FrozenSuppliedAtRoutes : Type _ := originalCalendarPacketAcquirerType%

/-- At the recorded physical routing, assemble the actual team launches and
the owner, ordered logical calls and placement stored with each one. -/
noncomputable def SignedCalendarAt.frozenSuppliedAtRoutes : SignedCalendarAt.FrozenSuppliedAtRoutes := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalPacketRouteTerm)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedEvidence

/-! # Native candidate issuance on the frozen calendar's original route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta TeamContraction.ProcessorSlots

/-- Apply the issued-cell operation to precisely the operands defining the
calendar's original routing domain. At the retained cut, keep the frozen
placement of those same native teams. The resulting expression is elaborated
and checked by the kernel at the original calendar telescope. -/
def originalIssuanceTerm (keep : Bool) : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the selected route telescope"
  forallTelescope shape.value fun binders endType => do
    let some atRoutes ← whnfUntil endType ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "the selected route family does not end on the native source roster"
    let input := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) binders
    let args := atRoutes.getAppArgs.push input
    let result ← if keep then do
        let some i ← binders.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `entries)
          | throwError "expected the original directory of entries"
        let saved := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSparseSaved)
          (binders.extract 0 i)
        let operation ← getConstInfo ``BootedPinStart.PreparedHistoryDecoder.heldAtRoutes
        pure (mkAppN (mkConst operation.name (operation.levelParams.map (fun _ => Level.zero))) (args.push saved))
      else pure (mkAppN (← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.candidateAtRoutes) args)
    mkLambdaFVars binders result

local elab "calendarCandidateIssuanceType%" : term => do inferType (← originalIssuanceTerm false)

/-- The native issuing operations indexed by the frozen reader's real candidates. -/
noncomputable abbrev SignedCalendarAt.FrozenCandidateIssuance : Type _ := calendarCandidateIssuanceType%

/-- On the decoded original route, the candidate determines its genuine
issued inputs, owner directory and retained sparse source. -/
noncomputable def SignedCalendarAt.frozenIssuedDataOfCandidates : SignedCalendarAt.FrozenCandidateIssuance := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalIssuanceTerm false)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedOriginalRegistrations

/-! # Evaluating all issued original-prefix registrations on the admitted route decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
variable
    (hdr : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports sa.cube (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast sa.cube → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit sa.cube hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) sa.id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=sa.cube.b) (s:=sa.cube.s) (owners h)), allowed i h c (routeBroadcast sa.cube (owners h) v).val)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit sa.cube sa.id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen sa.id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) sa.id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation sa.id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

open _root_.OAI.Computability.BorderVNP.Cube.Physical.NativeLedger

local notation3 (prettyPrint := false) "T" => supportedTeam sa.id B limit burst room next


local notation3 (prettyPrint := false) "restore" => (decoder.supported limit burst room next routes proposals registered).val
local notation3 (prettyPrint := false) "atReturn(" i "," h "," v "," cc "," src "," u ")" =>
  (frames i h cc).sourceOwnedState G args pin L fixed positive size base fit sa hdr U ib hb sb digits
    (owners h) (source h) i (code h) cc (allowed i h cc) (template i h cc) (entries i h cc)
    (honest i h cc) v src u

set_option maxHeartbeats 800000 in
/-- Each chosen frame evaluates its registered native continuation on every
report proposal and all subtotal words. Its ownership state is the one read
on the original supported decoder, including the register bank, RAM and
ordered trace. -/
theorem PreparedHistoryDecoder.admitted_originalPrefixRuns
    (i : I) (h : Hist) (v : routes h)
    (result : proposals i h v → Claim → Fin (R+1) → Prop)
    (issued : ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)),
      let start := (restore).symm ⟨i,h,v,cc,src⟩
      let team := T start.1 u
      RegisteredOriginalPrefix (team.pub,(prefixVisits team (start.2 u)).owned.val)
        atReturn(i,h,v,cc,src,u) (result src cc u)) :
    ∀ (src : proposals i h v) (cc : Claim) (u : Fin (R+1)), result src cc u := by
  intro src cc u
  exact (issued src cc u).atSource (decoder.admitted_ownedSourceState gen G pub reg pin L args fixed positive
    size base fit sa hdr code B owners source allowed template entries frames checked honest limit burst room
    next i h v cc src u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
