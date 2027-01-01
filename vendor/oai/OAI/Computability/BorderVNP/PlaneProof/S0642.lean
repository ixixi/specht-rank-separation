module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0631B
public import OAI.Computability.BorderVNP.PlaneProof.S0617B
public import OAI.Computability.BorderVNP.PlaneProof.S0528B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAcquiredNativeSelection

/-! # Original tables and issued cells on a measured native call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

universe u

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

local notation3 (prettyPrint := false) "routeAt" => (fun h : Hist => (core h).Route symbols)
local notation3 (prettyPrint := false) "reportAt" => CoreDirectory.Proposals core roster.charts roster.rows
local notation3 (prettyPrint := false) "front(" f ")" => routedBareTuple routed f
local notation3 (prettyPrint := false) "has(" f "," z "," inputs ")" =>
  PLift (∀ u : Fin (R+1), CoreDirectory.IssuedReceipt core roster.ports roster.site roster.bundles roster.charts roster.rows
    f u (pub u) (((Sigma.snd z) u).2.val.2.2) taskBase
    (roster.team (Sigma.fst (Sigma.snd f)) (Sigma.fst (Sigma.snd (Sigma.snd f)))) ((inputs u).logicalAt))

local notation3 (prettyPrint := false) "record(" saved ")" => (fun (g : parsedFields) (z : barePrefix) (ss : nativeAt(z)) =>
  has(g,z,ss) × saved g z ss)
local notation3 (prettyPrint := false) "native(" saved "," acquire ")" => decoder.issuedNativeFamily routed (record(saved)) acquire
local notation3 (prettyPrint := false) "next(" calls ")" => (fun z u => @SelectedCalls.next _ _ _ calls z u)
local notation3 (prettyPrint := false) "team(" calls ")" => supportedTeam id B limit burst privateSize (next(calls))
local notation3 (prettyPrint := false) "prep(" calls ")" =>
  (decoder.supported limit burst privateSize (next(calls)) routeAt reportAt routed).val

variable {decoder limit burst privateSize core roster taskBase routed}

/-- A single retained acquisition supplies the owner table and the genuine
issued cell records on exactly the decoder's measured continuation. -/
noncomputable def PreparedHistoryDecoder.partsOfOwnerAndHeld
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :
    let nsel := nativeNext id B limit burst privateSize (native(saved,acquire)) calls
    let actualTeam := supportedTeam id B limit burst privateSize nsel
    let actualPrep := (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val
    (a : parsedFields → Fin (R+1) → ℕ) ×
      PLift (PreparedOwned.OwnerTablesAt actualTeam actualPrep (fun h => (core h).cells) roster.team a) ×
        ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts roster.rows
          actualTeam actualPrep f) := by
  let ownership := owner saved acquire calls
  exact ⟨ownership.val, ⟨ownership.property⟩, (held.acquire acquire).issuedTable.onCalls calls⟩

local notation3 (prettyPrint := false) "atTeam(" nsel ")" => supportedTeam id B limit burst privateSize nsel
local notation3 (prettyPrint := false) "atPrep(" nsel ")" =>
  (decoder.supported limit burst privateSize nsel routeAt reportAt routed).val

/-- Run the requested operation on one fixed, measured input, with every
owner row and every original issued cell drawn from that same input. -/
noncomputable def PreparedHistoryDecoder.applyNativeSelection
    {saved : parsedFields → (z : barePrefix) → nativeAt(z) → Type*}
    (owner : decoder.OwnerBaseOperation limit burst privateSize core roster taskBase routed)
    (held : decoder.HeldIssuance limit burst privateSize core roster taskBase routed saved)
    (family : (nsel : NativeNext id B limit) → (a : parsedFields → Fin (R+1) → ℕ) →
      PreparedOwned.OwnerTablesAt (atTeam(nsel)) (atPrep(nsel)) (fun h => (core h).cells) roster.team a →
      ((f : parsedFields) → CoreDirectory.Issued core roster.ports roster.site roster.bundles roster.charts
        roster.rows (atTeam(nsel)) (atPrep(nsel)) f) → Sort u)
    (handler : ∀ nsel a owners issued, family nsel a owners issued)
    (acquire : ∀ f : parsedFields, Σ ss : nativeAt(front(f)), has(f,front(f),ss) × saved f (front(f)) ss)
    (calls : NativeCalls id B limit burst privateSize (native(saved,acquire))) :=
  let parts := PreparedHistoryDecoder.partsOfOwnerAndHeld owner held acquire calls
  handler (nativeNext id B limit burst privateSize (native(saved,acquire)) calls)
    parts.1 parts.2.1.down parts.2.2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedRunWithSourceFacts

/-! # The raw run and source identities on the same prepared route -/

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

variable {plan cube ord p fit W position sites edges ports table words good seeds free count hp α ξ calibrated
  lit hd number reportArena dirs bundles marked expBits reportWord headerSize body arenaBase profileBits frame origin
  physicalFrames alignment teams}

local notation3 (prettyPrint := false) "runRequest" =>
  @PhysicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local notation3 (prettyPrint := false) "knownRows" =>
  @IssuedRowsFrameFormula D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames teams
local notation3 (prettyPrint := false) "nativeRequest" =>
  @physicalRunRequest D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams
local notation3 (prettyPrint := false) "nativeFacts" =>
  @issuedRowsFrameProof D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits physicalFrames alignment teams

private noncomputable def applyKnownSource (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :=
  fun prep base ownerTable issued i q v hdr startup source =>
    let known := facts prep base ownerTable issued i q v stable
    runner prep base ownerTable issued i q v hdr startup source known.1 known.2

/-- The remaining source on a prepared route has one width and one owner
table. Its visible words and the canonical report refer to the same team. -/
noncomputable def SourceBackedRuns (stable : ∀ x u, ((teams x u).pub 0).val = frame) : Type _ :=
  type_of% (applyKnownSource nativeRequest nativeFacts stable)

/-- Attach already proved source-row and public-frame facts to the raw source.
The owner table and issued assignment are supplied only once. -/
noncomputable def PhysicalRunRequest.withSourceFacts (runner : runRequest) (facts : knownRows)
    (stable : ∀ x u, ((teams x u).pub 0).val = frame) :
    @SourceBackedRuns D m _ K F _ _ e S R r pin link k d a regs rw ec width s copies T header work
  plan cube ord p fit order W position ns ne np sites edges ports table words good seeds free count hp
  α ξ calibrated lit hd cells number reportArena dirs bundles marked expBits reportWord headerSize body
  arenaBase profileBits frame origin X₀ w digits reserve groups capacity physicalFrames alignment teams stable :=
  applyKnownSource runner facts stable

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
