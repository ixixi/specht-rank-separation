module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0617B
public import OAI.Computability.BorderVNP.PlaneProof.S0617
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0618
public import OAI.Computability.BorderVNP.PlaneProof.S0573
public import OAI.Computability.BorderVNP.PlaneProof.S0507

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedRosterIssuance

/-! # Issuing at the actual decoder of the selected original roster -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

/-- With the original route already checked at the reader's exact source,
retain the candidate's native issuing operation. -/
noncomputable def PreparedHistoryDecoder.candidateAtRoutes :
    decoder.CandidateIssuance limit burst privateSize core roster taskBase routed :=
  decoder.candidateIssuance limit burst privateSize core roster taskBase routed

/-- The retained operation uses the same source chart as its routed return. -/
noncomputable def PreparedHistoryDecoder.heldAtRoutes
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept :=
  decoder.heldIssuance limit burst privateSize core roster taskBase routed kept

variable {Keys Slots : Hist → Type} {cells : Hist → ℕ}
    (directory : (h : Hist) → CellPacketGeometry.SiteWords.Directory (Keys h) (Slots h) (cells h+1))

local notation3 (prettyPrint := false) "originalPlacement" =>
  PinStart.savedPlacements (fun f : parsedFields => directory f.2.1) id (fun x u => (B x u).start)

/-- For the returned original roster, the saved part is the very placement
and sparse-field array at each selected history's true source directory. -/
noncomputable def PreparedHistoryDecoder.originalHeldAtRoutes :
    decoder.HeldIssuance limit burst privateSize core roster taskBase routed originalPlacement :=
  decoder.heldAtRoutes limit burst privateSize core roster taskBase routed originalPlacement

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredReportCut

/-! # Report inputs on the registered family of physical decoder routes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter DiagonalTallyCellReports

set_option autoImplicit false
set_option maxRecDepth 8500


/-- The fitted report scanner and sparse argument program belonging to one
team of a jointly supported physical prefix. -/
def jointReportCutAt {R n w axes boxes lanes copies symbols : ℕ} {X : Type} {gen : Fragment IO}
    {id : TableEntry axes boxes lanes copies symbols → ℕ}
    (T : X → Fin (R+1) → PositiveTeam id gen n w) (z : JointBeforeCells T) (u : Fin (R+1))
    {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) : Prop :=
  ∃ cur desc, Nonempty (ReportArgumentCut ((T z.1 u).start.visited (z.2 u)).reports rows cur desc)

variable {R r t d link inner n w reserve dim width : ℕ} {Edge Hist : Type} (gen : Fragment IO)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (args : Fin (R+1) → UnitAddresses)
    (fixed : Block (R+1)) (positive : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (hdr : L.header=PositiveFields.width reserve ar.n ar.header.d
      (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim width)
    (code : Hist ↪ (Fin reserve → Bool))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
    (owners : Hist → (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (source : (h : Hist) → SourceReports ar (owners h))

local notation "I" => Fin d → Bool
local notation "Claim" => Fin ((R+1)*dim*width) → Bool
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "digits" => fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl
local notation3 (prettyPrint := false) "routes" => fun h : Hist =>
  {v : Routed (b:=ar.b) (s:=ar.s) (owners h) // (source h).pins v}
local notation3 (prettyPrint := false) "proposals" => fun (_ : I) (h : Hist) (v : routes h) =>
  (source h).actual v.val

variable (allowed : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → RawBroadcast ar → Prop)
    (template : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → DiagonalTallyPacketEmit.Frame)
    (entries : (Fin d → Bool) → Hist → (Fin ((R+1)*dim*width) → Bool) → ℕ)
    (frames : ∀ i h c, AdmittedPinnedFrames G args pin L fixed positive size base fit ar hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id
      (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c))
    (checked : ∀ i h c v, ParsedPreCall G args pin L fixed positive size base fit hdr (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i
      ⟨code h,v,c⟩ → LocalRow.declarationInRange v ∧ allowed i h c v)
    (honest : ∀ i h c (v : Routed (b:=ar.b) (s:=ar.s) (owners h)), allowed i h c (routeBroadcast ar (owners h) v).val)

set_option maxHeartbeats 300000 in
/-- The route supplied to the decoder at each pin, history and subtotal is
the joint preparation equivalence of the admitted physical frame. -/
noncomputable def admittedReportRoutes (i : I) (h : Hist) (c : Claim) :
    (Σ v : RawBroadcast ar, ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i
      ⟨code h,v,c⟩) ≃ Σ v : routes h, proposals i h v :=
  (frames i h c).preparations G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c) (checked i h c) (honest i h c)

local notation3 (prettyPrint := false) "registered" => admittedReportRoutes gen G pub reg pin L args fixed positive
  size base fit ar id hdr code B owners source allowed template entries frames checked honest

variable (decoder : PreparedHistoryDecoder gen id G pub reg pin L hdr code args fixed positive size base fit B)
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun y v => (B y v).start) id ext}) (u : Fin (R+1)),
      let node := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)

set_option maxHeartbeats 400000 in
private theorem supportedOnRoute
    (routed : ∀ i h c, (Σ v : RawBroadcast ar,
      ParsedPreCall G args pin L fixed positive size base fit hdr U ib hb sb digits id i ⟨code h,v,c⟩) ≃
      Σ v : routes h, proposals i h v)
    (i : I) (h : Hist) (v : routes h) (c : Claim) (reports : proposals i h v) (u : Fin (R+1)) :
    pinnedReportCutAt G args pin L fixed positive size base fit ar hdr U ib hb sb digits id i (code h) c
        ((routed i h c).symm ⟨v,reports⟩) u (reports u) →
      jointReportCutAt (supportedTeam id B limit burst room next)
        ((decoder.supported limit burst room next routes proposals routed).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  rintro ⟨cur,desc,cut⟩
  exact ⟨cur,desc,PreparedHistoryDecoder.supported_reportCut gen id G pub reg pin L hdr code args fixed positive size base fit B
    decoder limit burst room next routes proposals routed i h v c reports u (reports u) cur desc cut⟩

set_option maxHeartbeats 700000 in
/-- Every unscreened report and subtotal on the registered decoder reaches
the genuine scanner and argument launcher on its supported positive team. -/
theorem PreparedHistoryDecoder.admitted_reportCut (i : I) (h : Hist) (v : routes h) (c : Claim)
    (reports : proposals i h v) (u : Fin (R+1)) :
    jointReportCutAt (supportedTeam id B limit burst room next)
      ((decoder.supported limit burst room next routes proposals registered).val.symm ⟨i,h,v,c,reports⟩) u (reports u) := by
  apply supportedOnRoute gen G pub reg pin L args fixed positive size base fit ar id hdr code B owners source
    decoder limit burst room next registered i h v c reports u
  dsimp only [admittedReportRoutes]
  have cut := (frames i h c).reportCut G args pin L fixed positive size base fit ar hdr U ib hb sb digits id
    (owners h) (source h) i (code h) c (allowed i h c) (template i h c) (entries i h c)
    (checked i h c) (honest i h c) v reports u
  with_reducible exact cut

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedFrameOwnedState

/-! # Reading the native ownership return on the source of an admitted frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing ProcessorSlots JointHeader
open CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports
open FiniteEvaluator SignedTaskArena Scatter.Assignment

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (live : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))
    (hw : 0<w) (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (sa : SignedTaskArena.Layout)
local notation "cap" => declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s
variable (width : L.header=PositiveFields.width reserve sa.cube.n sa.cube.header.d
      (declarationCap sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.s) (R+1) dim tally)
    {gen : Fragment IO}
    (U : {ext : Exterior R r link → Bool // PositiveExterior G args live w ext} → Fin (R+1) → PinStart gen n w)
    (ib hb sb : Fin (R+1) → ℕ)
    (pinWidth : ∀ x u, (U x u).guessWidth=(G.pinLayout u (ib u) (hb u) (sb u)).guessWidth)
    (owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1))
    (S : SourceReports sa.cube owners) (rawPin : Fin d → Bool)
    (profile : Fin reserve → Bool) (claim : Fin ((R+1)*dim*tally) → Bool)

local notation "Fields" => PositiveFields reserve sa.cube.n sa.cube.header.d cap (R+1) dim tally
local notation3 (prettyPrint := false) "p(" c ")" => (⟨profile,c,claim⟩ : Fields)
local notation3 (prettyPrint := false) "head" => fun c : RawBroadcast sa.cube => (p(c)).bits
local notation "headers" => positiveExteriorFieldsEquiv G args live L fixed hw size base fit width
variable (allowed : RawBroadcast sa.cube → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
    (F : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
      owners S rawPin profile claim allowed template entries)

local notation3 (prettyPrint := false) "wire" => F.wire
local notation3 (prettyPrint := false) "extent" => F.extent
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast sa.cube) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "sourceBroadcast(" x ")" => routeBroadcast sa.cube owners x
set_option maxHeartbeats 700000
set_option maxRecDepth 9000

/-- The actual source ownership return reconstructed for this proposed
route and report. It records the public registers and the full native trace,
register bank, and memory on the admitted broadcast. -/
noncomputable def AdmittedPinnedFrames.sourceOwnedState
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    (Arg → Word w) × List (TeamRAM.Event w) × Bank w × Memory w :=
    let c := routeBroadcast sa.cube owners q.val
    let original := (PreparationFrame.sourceEquiv (G:=G) (L:=wire (sourceBroadcast(q.val)).val) (ar:=sa.cube)
      (decl:=decodedBroadcast sa.cube (sourceBroadcast(q.val)).val) (header:=head (sourceBroadcast(q.val)).val) (pin:=live)
      (pub:=pubAt (sourceBroadcast(q.val)).val) (mac:=macAt (sourceBroadcast(q.val)).val) (reg:=regAt (sourceBroadcast(q.val)).val) (mem:=memAt (sourceBroadcast(q.val)).val)
      (id:=sa.id) (owners:=owners) fixed S (F.frame (sourceBroadcast(q.val)) (honest q.val)) (F.builder (sourceBroadcast(q.val)) (honest q.val))
      (F.source (sourceBroadcast(q.val)) (honest q.val))).symm
      ⟨⟨⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩,q.property⟩,reports⟩
    let v := (visitsEquiv sa.id (pubAt c.val original.1 u) (macAt c.val original.1 u)
      (regAt c.val original.1 u) (memAt c.val original.1 u)).symm (original.2 u)
    (pubAt c.val original.1 u,v.owned.val)

/-- Restoring the admitted frame's report preparation gives the exact
ownership return observed on its source-equivalence inverse. -/
theorem AdmittedPinnedFrames.pinned_ownedSourceState
    (checked : ∀ c, ParsedPreCall G args live L fixed hw size base fit width U ib hb sb pinWidth sa.id rawPin
      ⟨profile,c,claim⟩ → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) (u : Fin (R+1)) :
    let E := F.preparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners S
      rawPin profile claim allowed template entries checked honest
    pinnedOwnedStateAt G args live L fixed hw size base fit sa width U ib hb sb pinWidth rawPin profile claim
      (E.symm ⟨q,reports⟩) u = F.sourceOwnedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
      owners S rawPin profile claim allowed template entries honest q reports u := by
  have seen := routedPinnedPreparations_ownedState G args live L fixed hw size base fit sa width U ib hb sb pinWidth
    owners S rawPin profile claim F.wire F.extent allowed checked honest F.frame F.builder F.source q reports u
  dsimp only [AdmittedPinnedFrames.preparations, AdmittedPinnedFrames.sourceOwnedState]
  dsimp only at seen
  with_reducible exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAcquiredRosterIssuance

/-! # Issued calls of the selected native source acquisition -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool),
    (Σ p : Physical.Broadcast axes groups cap, ParsedPreCall G args pin L fixed hw size base fit headerWidth
      (fun x u => (B x u).start) (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
      Σ v : (core h).Route symbols, CoreDirectory.Proposals core roster.charts roster.rows i h v)

local notation3 (prettyPrint := false) "parsedFields" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  (fun h : Hist => (core h).Route symbols) (CoreDirectory.Proposals core roster.charts roster.rows)
local notation3 (prettyPrint := false) "barePrefix" => (x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id)
local notation3 (prettyPrint := false) "nativeAt(" z ")" => (u : Fin (R+1)) →
  PinStart.SparseSource id (fun t => (B ((z).1) t).start) ((z).2 u)

local notation3 (prettyPrint := false) "issue" =>
  decoder.issuerFromRoster limit burst privateSize core roster taskBase routed

local notation3 (prettyPrint := false) "original(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "receipts(" f "," z "," ns ")" => PLift (∀ u : Fin (R+1),
  CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (roster.team (Sigma.fst (Sigma.snd f))
      (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((ns u).logicalAt))
local notation3 (prettyPrint := false) "acquisition(" k ")" =>
  (f : parsedFields) → (ns : nativeAt(original(f))) × (receipts(f,original(f),ns) × k f (original(f)) ns)

local notation3 (prettyPrint := false) "deployed(" k "," inputs ")" =>
  decoder.issuedNativeFamily routed (fun (f : parsedFields) (z : barePrefix) (ns : nativeAt(z)) =>
    receipts(f,z,ns) × k f z ns) inputs

/-- The call evidence of this fixed acquisition on each physical field. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (issue kept source)

/-- The original typed private calls in the measured returned team. -/
noncomputable def PreparedHistoryDecoder.IssuedTable
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept)) : Type _ :=
  type_of% (fun calls f => ((issue kept source) calls f).1)

/-- The complete array of original issued cells at a fixed measured native call. -/
noncomputable def PreparedHistoryDecoder.IssuedOnCalls
    (kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*) (source : acquisition(kept))
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) : Type _ :=
  type_of% (fun f => ((issue kept source) calls f).1)

variable {decoder limit burst privateSize core roster taskBase routed}

/-- Install one actual native acquisition in the retained source operation. -/
noncomputable def PreparedHistoryDecoder.HeldIssuance.acquire
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed kept)
    (source : acquisition(kept)) :
    decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source :=
  held source

/-- Read the issued table on the same retained acquisition and continuation. -/
noncomputable def PreparedHistoryDecoder.AcquiredIssuance.issuedTable
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (result : decoder.AcquiredIssuance limit burst privateSize core roster taskBase routed kept source) :
    decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source :=
  fun calls f => (result calls f).1

/-- Specialize an issued table at the true continuation using the same sparse acquisition. -/
noncomputable def PreparedHistoryDecoder.IssuedTable.onCalls
    {kept : parsedFields → (z : barePrefix) → nativeAt(z) → Type*} {source : acquisition(kept)}
    (table : decoder.IssuedTable limit burst privateSize core roster taskBase routed kept source)
    (calls : NativeCalls id B limit burst privateSize (deployed(kept,source))) :
    decoder.IssuedOnCalls limit burst privateSize core roster taskBase routed kept source calls :=
  table calls

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedPhysicalRunRequest

/-! # The types left after fixing the physical source of the signed evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
attribute [local irreducible] Nat.clog
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (reportArena : RoutingISA.CubeArena.Layout) (dirs : RoutingISA.SignedTaskArena.GeometryDirectories)
    (bundles marked expBits reportWord headerSize body : ℕ)
local notation3 (prettyPrint := false) "params" => RoutingISA.SignedTaskArena.physicalParameters reportArena dirs
  (k+1) bundles marked (pairedTableParameters (k+1) s) expBits (Fintype.card (scalarIDs)) reportWord headerSize body
local notation3 (prettyPrint := false) "gap" => (params).privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

open BorderVNP.Cube.Physical BorderVNP.Cube.Physical.NativeLedger RoutingISA.CellDispatch
open RoutingISA.CompactMachine DiagonalTallyCellReports Packing.DeckGrid Packing.RoutingOutputs.NativeDemands

variable (arenaBase profileBits frame origin : ℕ)
variable {X₀ : Type} {w digits reserve groups capacity : ℕ}
    (physicalFrames : Fin (R+1) → ℕ) (alignment : physicalFrames=fun _ => frame)
    (teams : X₀ → Fin (R+1) → PositiveTeam (cube.cubeID e) SparseExterior.driver (k+1) w)

local notation3 (prettyPrint := false) "rawRequestAt" =>
  @signedReceivedPrefixRunsOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams

/-- After the site data are fixed, its pointwise raw run constructor has
this residual type. The native header capacity is supplied by the history. -/
noncomputable def PhysicalRunRequest : Type _ := type_of% (rawRequestAt)

/-- The actual constructor on the specified positive family and physical frames. -/
noncomputable def physicalRunRequest :
    @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams :=
  rawRequestAt

local notation3 (prettyPrint := false) "frameFactsAt" =>
  @signedIssuedRowsAndFrameOfPhysicalFrames D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

/-- Original report assignments and public words have both required identities
at each prepared candidate on the specified physical family. -/
noncomputable def IssuedRowsFrameFormula : Prop := type_of% (frameFactsAt)

include alignment in
/-- Return the two actual observations on the same prepared route. -/
theorem issuedRowsFrameProof :
    @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams :=
  frameFactsAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
