module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0589B
public import OAI.Computability.BorderVNP.PlaneProof.S0553B
public import OAI.Computability.BorderVNP.PlaneProof.S0588
public import OAI.Computability.BorderVNP.PlaneProof.S0531

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRecoveredBootVisitCharges

/-! # Measured native visits recovered on the original boot family -/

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

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option cleanup.letToHave false in
set_option maxHeartbeats 1400000 in
include decoder in
/-- Inverting the actual finite preparation bijection transports every local
charge to the original bare prefix, preserving every team's reached memory. -/
theorem PreparedHistoryDecoder.chargedVisitsFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f)) :
    AllBootChargedVisits B id cost task A entryWords indexBits tallyDim subt P L₀ F H := by
  intro x a u
  exact decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source ⟨x,a⟩ u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPostCharges

/-! # Joining the front and post-call charges on issued returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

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

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  {routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v}

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
variable {task : SignedTaskArena.Layout} {A : StartupArena} {cost : PhaseCharges}
    {entryWords indexBits tallyDim subt P L₀ F H : ℕ}

attribute [local irreducible] PinStart.ChargedPost PinStart.ChargedVisit routedBareTuple

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report

/-- The issued field fixes the exterior and the full team tuple for both clock bounds. -/
theorem routedBareTuple.chargedVisitsOfPost
    (early : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, let v := PinStart.visits id U (z.2 u)
        (B z.1 u).used+traceCost ((U u).pins (z.2 u).1).val.1+
          traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ cost.core+cost.before)
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      let U := fun v => (B z.1 v).start
      ∀ u, PinStart.ChargedPost id U cost.argumentsCalls task A entryWords indexBits tallyDim subt P L₀ F H z.2 u) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u, PinStart.ChargedVisit id (fun v => (B z.1 v).start) (fun v => (B z.1 v).used)
        cost task A entryWords indexBits tallyDim subt P L₀ F H z.2 u := by
  intro f z u
  exact (post f u).withFront (early f u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCandidateSiteSelection

/-! # Choosing a real signed candidate site while retaining the deployed words and geometry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

local notation3 (prettyPrint := false) "Site₀" => CandidateSite (X:=X) ar D pp lp word owner decl group
  frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount

/-- The selected site's public operands are the ones of the deployed machine.
The pre-epoch state and charged cost are those of the named frozen geometry
return; its complete packet data can be used on exactly these registers and RAM. -/
structure CandidateSite.OnReturn (chosen : CandidateSite (X:=X) ar D pp lp word owner decl group
    frame base pins fields f guess pub mac reg mem host key sizes N cell recv amount)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ) : Prop where
  oldWords : chosen.old=old
  first : chosen.fresh=fresh
  gateCount : chosen.gates=gates
  outputCount : chosen.outputs=outputs
  fieldWidth : chosen.width=width
  stripeOffset : chosen.off=off
  stripeLength : chosen.ell=ell
  controlBase : chosen.control=controls
  copiedProfile : chosen.profile=profile
  copiedClaims : chosen.claims=claims
  padding : chosen.pad=pad
  geometryRegs : chosen.geometryRegs=preRegs
  geometryMemory : chosen.geometry=preMem
  pinCost : chosen.used=used
  geometryCost : chosen.profileCost=charged

/-- Recover the signed raw guard on the original placement arrays read from
the middle RAM. Only occupied original and live keys enter the decoded table. -/
theorem CandidateSite.original_input (chosen : Site₀) {privatePairs livePairs : ℕ → ℕ × ℕ}
    (physical : SlottedWriter ar D privatePairs livePairs pins pub chosen.middle base host key sizes)
    (reference : Directory.BankPlacement D pp lp I host key sizes)
    (keys : ∀ k, physical.placement.key k=reference.key k) :
    PinnedRawInput (ar:=ar) (D:=D) (pp:=privatePairs) (lp:=livePairs) (pub:=pub) (slotted:=chosen.middle) (base:=base)
      f chosen.old chosen.fresh chosen.gates chosen.outputs chosen.width chosen.off chosen.ell chosen.control
      chosen.profile chosen.claims chosen.pad word R X :=
  chosen.input.commonPlacement (physical.placement.directory_eq reference keys physical.destinations).symm

set_option maxHeartbeats 1500000
set_option maxRecDepth 6000

/-- Retain one specific bare pin and its originating frozen profile, selecting
the directory/epoch returns from the real standalone scan. The input is the
public return of the deployed raw writer before it tests the stated eligibility. -/
theorem CandidateSite.of_checked_scan (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (preRegs : Bank w) (preMem : Memory w) (used charged : ℕ)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) {allowed : Prop}
    (valid : declarationInRange word) (eligible : allowed)
    (returned : ∃ (epoch : Returns epochPlacement pub mac reg mem)
      (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac preRegs preMem),
      let l := LabelIndex.layout frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pub 0).val base (D.directory pp lp) ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤charged+deliveryScanTicks D.entries D.teams D.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites ∧
      ProfileRouteInputs fields f pub guess published.val.2.2 ∧ fields.header.length=(pub 0).val ∧
      (∀ count,TablePointers (ar.table frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar D pp lp pins pub mid base host key sizes) ∧
      PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=mid) (base:=base)
        f old fresh gates outputs width off ell controls profile claims pad word R X ∧
      PublishedRowPlacement N cell recv amount (pub 0).val scan.val.2.2 ∧
      (declarationInRange word → allowed → Nonempty (HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac
        scan.val.2.1 scan.val.2.2)) ∧
      l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet) :
    ∃ site : Site₀, site.OnReturn old fresh gates outputs width off ell controls profile claims pad preRegs preMem used charged := by
  obtain ⟨e,p,mid,scan,first,last,empty,paid,same,scanCost,source,len,points,⟨placement⟩,raw,rows,make,dims⟩ := returned
  obtain ⟨W⟩ := make valid eligible
  have image := congrArg Prod.snd same
  rw [image] at rows dims
  rw [same] at W
  exact ⟨{ epoch := e
           published := p
           middle := mid
           epochMemory := first
           actual := last
           empty := empty
           used := used
           profileCost := charged
           cost := paid
           origin := origin
           sources := source
           fieldLength := len
           pointers := points
           space := space
           placement := placement
           old := old
           fresh := fresh
           gates := gates
           outputs := outputs
           width := width
           off := off
           ell := ell
           control := controls
           profile := profile
           claims := claims
           pad := pad
           input := raw
           rows := rows
           geometryRegs := preRegs
           geometry := preMem
           scan := scan
           scanState := same
           scanCost := scanCost
           dimensions := dims
           receipt := W }, ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
