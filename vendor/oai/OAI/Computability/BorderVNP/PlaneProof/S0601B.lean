module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0590
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0579B
public import OAI.Computability.BorderVNP.PlaneProof.S0589
public import OAI.Computability.BorderVNP.PlaneProof.S0579
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0571B
public import OAI.Computability.BorderVNP.PlaneProof.S0525B
public import OAI.Computability.BorderVNP.PlaneProof.S0589B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalParsedBroadcastAdmission

/-! # The checked broadcast recovered from a parsed physical preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine SignedPrep Routing
open RoutingISA.LocalRow Transmission ProcessorSlots JointHeader PackedHistoryCircuit Packing Crossing
open BorderVNP.Cube Physical MeanChoice LabelIndex CellMacro.Generator

variable {R r t d link inner n w reserve dim tally : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (ar : CubeArena.Layout) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (args : Fin (R+1) → UnitAddresses) (live : Fin d → Bool) (L : WireLayout (R+1) r link)
    (fixed : Block (R+1)) (hw : 0<w) (size : ∀ j, (args j).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ j, (G.transferFrame j (args j).header (args j).dst).Fits w (base j))
    (width : L.header=PositiveFields.width reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    (B : (z : {ext // PositiveExterior G args live w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args live z.val u)
    (i : Fin d → Bool) (p : PositiveFields reserve ar.n ar.header.d ar.header.cap (R+1) dim tally)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "starts" => fun z u => (B z u).start
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation3 (prettyPrint := false) "parsed" => ParsedPreCall G args live L fixed hw size base fit width starts ib hb sb
  (fun _ _ => rfl) id i p
local notation3 (prettyPrint := false) "sub(" u ")" => ((G.jointGuess ib hb sb).symm i u)
local notation3 (prettyPrint := false) "key(" witness ")" =>
  (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,(witness).1⟩

/-- Recover the original joint tuple and its exact substituted raw pin before
using the directory row image to read the gates of the broadcast validator. -/
noncomputable def restoredParsedBootPrefix (z : parsed) :
    PinStart.JointPrefix id (fun u => (B (key(z)) u).start) :=
  fun u => ⟨sub(u),z.2 u⟩

/-- Apply the deployed frozen tuple checker at precisely the exterior of the
parsed input. The retained public bits and the original private pins select
the same physical tuple on every processor. -/
theorem checkedParsedBootPrefix (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (deployed : ∀ ex : {ext // PositiveExterior G args live w ext},
      (∀ b, JointHeader.observed L ex.val b=p.bits) → PinStart.JointPrefix id (fun u => (B ex u).start) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  deployed (key(z)) z.1.property (restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z)

/-- A checked prefix reaches the lead processor's actual publication on the
same exterior and precisely the lead component of its substituted pin. -/
theorem checkedParsedLead (allowed : Broadcast ar.n ar.header.d ar.header.cap → Prop)
    (scanned : ∀ e : HeaderExterior L p.bits,
      let ex := (positiveExteriorFieldsEquiv G args live L fixed hw size base fit width).symm ⟨p,e⟩
      ∀ code : (B ex 0).start.Prefix id, code.1=sub(0) →
        declarationInRange p.cube ∧ allowed p.cube) (z : parsed) :
    declarationInRange p.cube ∧ allowed p.cube :=
  scanned z.1 ⟨sub(0),z.2 0⟩ rfl

variable {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {middle : Memory w} {rawBase : ℕ}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {number : I ↪ ℕ} {sizes : I → ℕ}
local notation "rr" => dir.directory pp lp
local notation3 (prettyPrint := false) "mac(" z "," u ")" => install SparseExterior.driver n (B (key(z)) u).start.routines
local notation3 (prettyPrint := false) "fields(" z "," u ")" =>
  G.processorFields u live (key(z)).val (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "Full(" z "," u ")" => Returns (withStartup pinGeometry) (pub u)
  (mac(z,u)) (reg u) (processorMemory (fields(z,u)) w)

set_option maxHeartbeats 1500000 in
/-- The actual parsed preparation supplies the scan other than the public
geometry and the emitted demand-row directory. The latter are available
before any range or capacity comparison, even on malformed broadcasts. -/
theorem parsedBroadcast_admission (z : parsed) (u : Fin (R+1))
    (writer : SlottedWriter ar dir pp lp pins (pub u) middle rawBase host number sizes)
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (room : PinnedRawInput (ar:=ar) (D:=dir) (pp:=pp) (lp:=lp) (pub:=pub u) (slotted:=middle) (base:=rawBase)
      (G.transferFrame u (args u).header (args u).dst) old fresh gates outputs bitWidth off ell controls profile claims pad p.cube R X)
    (paths : (Fin (B (key(z)) u).start.guessWidth → Bool) ≃ Full(z,u))
    (spelling : ∀ rawPin, (paths rawPin).val.1.flatMap TeamRAM.Event.choices=List.ofFn rawPin)
    (ret : Full(z,u)) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (sub(u)))
    (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pub u) (mac(z,u)) ret.val.2.1 ret.val.2.2)
    (stored : scan.val.2.2=Directory.ISA.publish middle (pub u 0).val rawBase rr)
    {axes : ℕ} {Port : Type*} {bits : Port → ℕ} (N : Network axes Port bits) (cell : N.Site → Fin ar.cells)
    (recv : Fin (rr).length → Fin ar.cells)
    (placed : PublishedRowPlacement N cell recv (fun j : Fin (rr).length => rr[j.val].width) (pub u 0).val scan.val.2.2)
    (hd : 0<ar.header.d) :
    declarationInRange p.cube ∧ broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h
      (meanPackedLabel N cell recv (fun j : Fin (rr).length => rr[j.val].width) (List.finRange ar.cells) ar.n ar.header.d hd)
      recv (fun j : Fin (rr).length => rr[j.val].width) p.cube := by
  let tuple := restoredParsedBootPrefix G ar id args live L fixed hw size base fit width B i p z
  have tested := BootedPinStart.joint_published_admission id (B (key(z))) tuple u writer old fresh gates outputs
    bitWidth off ell controls profile claims pad p.cube X room paths spelling ret digits scan stored N cell recv placed hd
  exact ⟨tested.2.1,tested.2.2.1⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedReturnedOwner

/-! # A returned ownership receipt from the actual admitted pinned writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

/-- Recover the native receipt on the original exterior, with the exact routed shared words. -/
theorem PreparationFrame.OwnedRouteOn.returned (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (raw : SharedWords sa.cube decl) (q : Matching sa.cube owners decl raw.val)
    (run : TeamRows.Returns (Fin (R+1)) sa.cube w) (ext : Exterior R r link → Bool)
    (same : ext=(F.replay fixed raw).1.val)
    (issued : F.OwnedRouteOn fixed sa.id owners template count raw q run) :
    F.ReturnedOwnershipAt sa (F.replay fixed raw).1 ext template count q.val run := by
  subst ext
  obtain ⟨H,f,_,_,writer,_,_,rows,handoff,observed⟩ := issued
  exact ⟨H,f,writer,rows.trans q.property.2.symm,handoff,observed⟩

end TeamContraction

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
variable (wire : RawBroadcast sa.cube → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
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
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth sa.id ((headers).symm ⟨p(c),ext⟩) rawPin)

set_option maxHeartbeats 1000000 in
/-- The admitted frame's observed builder suffices for the returned owner at this native prefix.
The exterior is the one on the source of the actual pinned equivalence. -/
theorem routedPinnedPreparations_returnedObserved
    (allowed : RawBroadcast sa.cube → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners, allowed (routeBroadcast sa.cube owners q).val)
    (frames : ∀ c : CheckedBroadcast sa.cube, allowed c.val → PreparationFrame G (wire c.val) sa.cube (decodedBroadcast sa.cube c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).Builders fixed sa.id owners)
    (source : ∀ (c : CheckedBroadcast sa.cube) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (observed : ∀ c (a : allowed c.val), (frames c a).ObservedBuilders fixed sa.id owners template count (builders c a))
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords sa.cube owners (decodedBroadcast sa.cube c.val) ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩
    let origin := (f.replay fixed raw).1
    f.ReturnedOwnershipAt sa origin full.2.1.val template count q.val
      (pinnedOwnedHistory G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id rawPin profile claim full) := by
  intro E full c f raw origin
  let selected : Matching sa.cube owners (decodedBroadcast sa.cube c.val) raw.val :=
    ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm,rfl⟩
  have eqExt : full.2.1.val=origin.val := (routedPinnedPreparations_inverse G args live L fixed hw size base fit sa.cube
    width U ib hb sb pinWidth sa.id owners S rawPin profile claim wire extent allowed checked honest frames builders source
    q reports).2.trans (f.replay_exterior fixed raw).symm
  apply PreparationFrame.OwnedRouteOn.returned sa fixed f template count raw selected _ _ eqExt
  exact routedPinnedPreparations_observed G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id
    owners S rawPin profile claim wire extent allowed checked honest frames builders source template count observed q reports

variable {G args live L fixed hw size base fit sa width U ib hb sb pinWidth owners S rawPin profile claim}
variable {allowed : RawBroadcast sa.cube → Prop} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

/-- Evaluate this very candidate's stored observation on the source reconstructed by its own route equivalence. -/
theorem AdmittedPinnedFrames.returnedOwner
    (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth
      sa.id owners S rawPin profile claim allowed template count)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners,
      allowed (routeBroadcast sa.cube owners q).val)
    (q : {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := candidates.preparations G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id owners
      S rawPin profile claim allowed template count checked honest
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast sa.cube owners q.val
    let f := candidates.frame c (honest q.val)
    let raw := declaredWords sa.cube owners (decodedBroadcast sa.cube c.val) ⟨q.val,(decoded_routeBroadcast sa.cube owners q.val).symm⟩
    let origin := (f.replay fixed raw).1
    f.ReturnedOwnershipAt sa origin full.2.1.val template count q.val
      (pinnedOwnedHistory G args live L fixed hw size base fit sa.cube width U ib hb sb pinWidth sa.id rawPin profile claim full) :=
  routedPinnedPreparations_returnedObserved G args live L fixed hw size base fit sa width U
    ib hb sb pinWidth owners S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source template count candidates.observed q reports

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedBareOwnerHistory

/-! # The reconstructed exterior and owner scan on the literal issued native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open Cube.Physical RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve dim tally : ℕ} {ar : CubeArena.Layout}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s) (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : RawBroadcast ar,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}
local notation3 (prettyPrint := false) "FieldsAt" => PreparedFields (Fin d → Bool) Hist
  (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The pinned preparation and issued bare tuple carry the identical exterior and full
joint native owner history. This also applies to empty teams. -/
theorem routedBareTuple_owner_observation (f : FieldsAt) :
    let z := routedBareTuple routed f
    let source := (routed f.1 f.2.1 f.2.2.2.1).symm ⟨f.2.2.1,f.2.2.2.2⟩
    z.1.val=source.2.1.val ∧
      PinStart.ownedVisits (ar:=ar) (fun u => (B z.1 u).start) z.2 =
        pinnedOwnedHistory G args pin L fixed hw size base fit ar headerWidth U ib hb sb guess id f.1
          (code f.2.1) f.2.2.2.1 source := by
  constructor <;> rfl

end TeamContraction.ProcessorSlots.BootedPinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

variable {sa F}
theorem PreparationFrame.ReturnedOwnershipAt.onOriginal {origin : HeaderExterior L header}
    {x y : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before after : TeamRows.Returns (Fin (R+1)) sa.cube w}
    (real : F.ReturnedOwnershipAt sa origin x template count v before) (same : y=x ∧ after=before) :
    F.ReturnedOwnershipAt sa origin y template count v after := by
  obtain ⟨rfl,rfl⟩ := same
  exact real

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedSourceExterior

/-! # The exact exterior and publication frame indexed by a returned owner -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)

variable {sa F}
/-- The writer's source exterior is indexed by the returned ownership
itself, before any independent report or cube consistency test. -/
def PreparationFrame.ReturnedOwnershipAt.sourceExterior {origin : HeaderExterior L header}
    {x : Exterior R r link → Bool} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    {before : TeamRows.Returns (Fin (R+1)) sa.cube w} (_receipt : F.ReturnedOwnershipAt sa origin x template count v before) :
    HeaderExterior L header := origin

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRestoredPublicationFields

/-! # The published packet on its registered processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta PackedHistoryCircuit RoutingISA.Evaluator.SignedPrep

universe u

private theorem onEqualFields {α : Sort u} (published : α → Prop) {source target : α}
    (same : HEq source target) (receipt : published source) : published target :=
  eq_of_heq same ▸ receipt

private def fieldsIndex (application : Expr) : MetaM Nat := do
  let mut signature := (← getConstInfo application.getAppFn.constName!).type
  for i in [:application.getAppNumArgs] do
    let .forallE key _ body _ := signature | throwError "the native return has too few arguments"
    if key == `fields then return i
    signature := body
  throwError "expected the processor fields of the native return"

private def chosenSpecification (proof : Expr) : MetaM Expr := do
  let some ex ← whnfUntil (← inferType proof) ``Exists | throwError "expected a witnessed native return"
  let args := ex.getAppArgs
  return mkApp3 (mkConst ``Exists.choose_spec ex.getAppFn.constLevels!) args[0]! args[1]! proof

/-- Transport the actual publication to the fields of the site chosen for it.
The physical `PublishedSiteAt` witness first chooses the processor fields and
then the return. The return records their equality with the fields of the
wiring. Every other argument, including the RAM and the clock, comes from the
original publication. -/
def restorePublicationFields (receipt site : Expr) : MetaM Expr := do
  let some pin ← whnfUntil (← inferType receipt) ``PublishedPin
    | throwError "expected a published pin"
  let some registered ← whnfUntil (← inferType site) ``CandidateSite
    | throwError "expected the site of the original return"
  let index ← fieldsIndex pin
  let source := pin.getAppArgs[index]!
  let target := registered.getAppArgs[← fieldsIndex registered]!
  let some chosen ← whnfUntil source ``Exists.choose
    | throwError "expected the processor fields chosen by the physical publication"
  let publication := mkAppN (mkConst ``Exists.choose_spec chosen.getAppFn.constLevels!) chosen.getAppArgs
  let measured ← chosenSpecification publication
  let same := mkProj ``And 0 measured
  let some equality ← whnfUntil (← inferType same) ``HEq
    | throwError "expected the field equality recorded on the physical return"
  let ends := equality.getAppArgs
  let domain ← inferType source
  unless ← isDefEq domain (← inferType target) do
    throwError "the registered and allocated pin layouts have different field types"
  unless (← isDefEq ends[1]! source) && (← isDefEq ends[3]! target) do
    throwError "the field equality is for a different registered site"
  let predicate ← withLocalDeclD `fields domain fun replacement =>
    mkLambdaFVars #[replacement] (mkAppN pin.getAppFn (pin.getAppArgs.set! index replacement))
  return mkAppN (mkConst ``onEqualFields [← getLevel domain])
    #[domain,predicate,source,target,same,receipt]

/-- The native publication, indexed by the processor fields carried by its
actual registered site. -/
elab (name := restoredPublicationAtSite) "restoredPublicationFields%" receipt:term:max site:term:max : term => do
  restorePublicationFields (← Elab.Term.elabTerm receipt none) (← Elab.Term.elabTerm site none)

end Diagonal

end BorderVNP
end Computability
end OAI

end
