module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0571B
public import OAI.Computability.BorderVNP.PlaneProof.S0559
public import OAI.Computability.BorderVNP.PlaneProof.S0571

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedRequest

/-! # The type of an issued execution at the selected residue index -/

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
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000
variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a rw ec s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (fit : 2*((UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r 64 rw ec (rw+1) ≤ k+1)
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
variable (hp : (fieldSewParams (SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch TeamContraction.ProcessorSlots
open TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator VPVNP.BurstRAM VPVNP.VerifierNetwork
variable (parameters : SignedTaskArena.Parameters) (arenaBase profileBits : ℕ)
    (frame origin : Fin (R+1) → ℕ)
    {σ : Type} [Fintype σ] (input : σ → Bool)
    (initial : ((plan.execute (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) order position σ).choose).eval input = words)
    (widths : ℕ → ℕ) (slots : ∀ i, EnrichedOuter.Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) i ≃ Fin (widths i))
    (fits : broadcastWidth (fan S) widths T ≤ profileBits)
variable {mult : ℕ} (reader : ChosenReader chart (R+1) r mult rw rw pin)
    (pub : Fin (R+1) → Arg → Word rw) (reg : Fin (R+1) → Bank rw) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix

include plan cube φ ord chart fit W position sites edges ports table words good seeds free count hp α ξ
  calibrated lit hd number parameters arenaBase profileBits frame origin input initial widths slots fits
  reader pub reg args limit burst privateSize j

local notation3 (prettyPrint := false) "requestAt" => @selectedIssuedExecution D m _ K F _ _ e S
  R r pin link k d a rw ec s copies T header work plan cube φ ord qchar common chart _ _ fit
  order W position ns ne np sites edges ports table words good seeds free count hp α ξ calibrated lit hd
  cells number parameters arenaBase profileBits frame origin σ _ input initial widths slots fits mult reader
  pub reg args limit burst privateSize j

/-- The six receipts and boot data left by the issued evaluator at one chosen reader pin. -/
noncomputable def SelectedIssuedRequest : Type _ := type_of% (requestAt)

/-- Apply the original selected execution at this pin using its named type. -/
noncomputable def selectedIssuedRequest :
    @SelectedIssuedRequest D m _ K F _ _ e S R r pin link k d a rw ec s copies T header work plan cube φ ord
      qchar common chart _ _ fit order W position ns ne np sites edges ports table words good seeds free count
      hp α ξ calibrated lit hd cells number parameters arenaBase profileBits frame origin σ _ input initial
      widths slots fits mult reader pub reg args limit burst privateSize j :=
  requestAt

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalAcquiredIssuedCalls

/-! # All source-indexed receipts issue the supported positive private calls -/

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

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)
    (portSource : (Fin d → Bool) → Ports bits) (ownedSite : ∀ h, Fin (core h).siteRows → ℕ)
    (bottom : ∀ h, Fin (core h).cells → List Bundle)
    (charts : (Fin d → Bool) → (h : Hist) → (core h).Route symbols → Fin (R+1) → ReportLayout)
    (rc : ∀ i h v, ReceivedRows (charts i h v) (core h).cells)
    (who : ∀ h, (core h).Route symbols → Fin (core h).cells → Fin (R+1))
    (owner : ∀ (i : Fin d → Bool) (h : Hist) (v : (core h).Route symbols) (u : Fin (R+1)) (j : Fin ((rc i h v).cells u).length),
      who h v ((rc i h v).order ⟨u,j⟩)=u)
    (taskBase : ℕ)
    (routed : ∀ (i : Fin d → Bool) (h : Hist) (c : Fin ((R+1)*dim*tally) → Bool), (Σ p : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code h,p,c⟩) ≃
        Σ v : (core h).Route symbols, CoreDirectory.Proposals core charts rc i h v)
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)

local notation3 (prettyPrint := false) "Router" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "Report" => CoreDirectory.Proposals core charts rc
local notation3 (prettyPrint := false) "Bare" => ((x : {ext // PositiveExterior G args pin w ext}) ×
  ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Parsed" => PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool)
  Router Report
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "Inputs(" z ")" =>
  ∀ u, PinStart.SparseSource id (fun j => (B (Sigma.fst z) j).start) (Sigma.snd z u)
local notation3 (prettyPrint := false) "Has(" f "," z "," ns ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core portSource ownedSite bottom charts rc f u (pub u)
    ((Sigma.snd z u).2.val.2.2) taskBase (who (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f))))
      ((ns u).logicalAt))

set_option maxHeartbeats 850000 in
/-- Read the original supported tuple once, before choosing a continuation.
Its retained owner words and source cells issue the true all-zero private bank
on every inverse prepared candidate. Both arrays are carried by the same
original sparse source for each native processor. -/
noncomputable def PreparedHistoryDecoder.acquiredIssued
    (saved : Parsed → (z : Bare) → Inputs(z) → Type*)
    (acquire : ∀ f : Parsed, Σ native : Inputs(front(f)), Has(f,front(f),native) × saved f (front(f)) native)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst) :
    let record := fun (g : Parsed) (z : Bare) (ss : Inputs(z)) => Has(g,z,ss) × saved g z ss
    let deployed := decoder.issuedNativeFamily routed record acquire
    ∀ (calls : NativeCalls id B limit burst privateSize deployed) (f : Parsed),
      let prep := (decoder.supported limit burst privateSize calls.next Router Report routed).val
      let actual := prep.symm f
      let z : Bare := ⟨⟨actual.1.val,actual.1.property.1⟩,actual.2⟩
      CoreDirectory.Issued core portSource ownedSite bottom charts rc (supportedTeam id B limit burst privateSize calls.next)
        prep f × Has(f,z,(deployed actual.1 actual.2)) × saved f z (deployed actual.1 actual.2) := by
  intro record deployed calls f prep actual z
  have facts := decoder.issuedFamilyFacts routed limit burst privateSize calls.next record acquire f
  refine ⟨?_,facts⟩
  exact NativeCalls.issuedOnPrefix id B limit burst privateSize deployed calls core portSource ownedSite bottom charts rc prep f
    (who f.2.1 f.2.2.1) (fun _ => taskBase) (owner f.1 f.2.1 f.2.2.1)
    (fun u => (facts.1.down u).ownerTable) (fun u => (facts.1.down u).source)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedRouteObservation

/-! # A genuine physical selector and writer at each restored pinned prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : Frame) (count : ℕ)

/-- The delivery and observed owner held by one actual restored family of native scanner visits. -/
def PreparationFrame.OwnedRouteOn (raw : SharedWords ar decl) (q : Matching ar owners decl raw.val)
    (endRows : TeamRows.Returns (Fin (R+1)) ar w) : Prop :=
  let z := F.replay fixed raw
  ∃ (H : Fin (R+1) → TeamHistory w)
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
      F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
    f.table=F.tab ∧ f.row=F.row ∧ SharedWriters f F.rows (F.source z.1) ∧
    (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) ∧
    (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
      (F.guess u) (H u).initial) ∧ f.receivedRows F.rows F.group=raw.val ∧
    OwnedHandoff f F.rows (F.source z.1) ar decl F.group template id count endRows ∧
      ObservedOwned ar decl F.group endRows owners (f.receivedRows F.rows F.group) q.val

theorem PreparationFrame.ObservedBuilders.onFamily {B : F.Builders fixed id owners}
    (data : F.ObservedBuilders fixed id owners template count B)
    (raw : SharedWords ar decl) (q : Matching ar owners decl raw.val)
    {family : TeamRows.Returns (Fin (R+1)) ar w} (same : family=(B raw).ownedAt q) :
    F.OwnedRouteOn fixed id owners template count raw q family := by
  subst family
  obtain ⟨H,f,table,row,writer,banks,pins,values,accepted⟩ := data raw
  obtain ⟨handoff,selected⟩ := accepted q
  refine ⟨H,f,table,row,writer,banks,pins,values,handoff,?_⟩
  rw [values]
  exact selected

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
variable (wire : RawBroadcast ar → WireLayout (R+1) r link) (extent : ∀ c, (wire c).header=L.header)
local notation3 (prettyPrint := false) "extentEquiv(" c ")" =>
  HeaderExterior.changeLayout L (wire c) (extent c) (p(c)).bits
local notation3 (prettyPrint := false) "team(" c "," ext "," u ")" => U ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u
local notation3 (prettyPrint := false) "afterPin(" c "," ext "," u ")" => (team(c,ext,u)).pins
  ((Equiv.arrowCongr (finCongr (pinWidth ((headers).symm ⟨p(c),(extentEquiv(c)).symm ext⟩) u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u))
local notation3 (prettyPrint := false) "pubAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (team(c,ext,u)).pub
local notation3 (prettyPrint := false) "macAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => CompactMachine.install gen n (team(c,ext,u)).routines
local notation3 (prettyPrint := false) "regAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.1
local notation3 (prettyPrint := false) "memAt" => fun (c : RawBroadcast ar) (ext : HeaderExterior (wire c) (p(c)).bits)
  (u : Fin (R+1)) => (afterPin(c,ext,u)).val.2.2
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

/-- The actual restored pin tuple has its own received-writer handoff, owner selection, and the
entire physical input from which the emitted owner table is read. -/
theorem routedPinnedPreparations_observed
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (template : DiagonalTallyPacketEmit.Frame) (count : ℕ)
    (observed : ∀ (c : CheckedBroadcast ar) (a : allowed c.val),
      (frames c a).ObservedBuilders fixed id owners template count (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let selected : Matching ar owners (decodedBroadcast ar c.val) raw.val :=
      ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    f.OwnedRouteOn fixed id owners template count raw selected
      (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        (E.symm ⟨q,reports⟩)) := by
  intro E c f raw selected
  apply PreparationFrame.ObservedBuilders.onFamily fixed f id owners template count (observed c (honest q.val))
  have read := routedPinnedPreparations_owned_history G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim wire extent allowed checked honest frames builders source q reports
  unfold SignedPrep.DeliveredBuilder.ownedAt
  with_reducible exact read

end TeamContraction

end BorderVNP
end Computability
end OAI

end
