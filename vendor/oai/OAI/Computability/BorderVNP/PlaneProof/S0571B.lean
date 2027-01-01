module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0497B
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0559
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0433
public import OAI.Computability.BorderVNP.PlaneProof.S0550
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0558
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedExecution

/-! # The issued read of one selected signed residue column

The public profile, greedy selector declaration, original report bundles,
actual private guards, and (11.2) tally are fixed on the selected frozen
machine. The remaining inputs describe its reached startup, issued calls
and chronological finishing memories on the chosen live pin. -/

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
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) (cube.signedSiteProgram e) fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix (cube.signedSiteProgram e)).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)


open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch TeamContraction.ProcessorSlots
open TeamContraction.JointHeader DiagonalTallyCellReports CellMacro.Generator VPVNP.BurstRAM VPVNP.VerifierNetwork

local notation3 (prettyPrint := false) "physical" => cube.signedSiteProgram e
local notation3 (prettyPrint := false) "Raw" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "tallyDim" => pairedTableParameters (k+1) s+Fintype.card (scalarIDs)
variable (parameters : SignedTaskArena.Parameters) (arenaBase profileBits : ℕ)
    (frame origin : Fin (R+1) → ℕ)
    {σ : Type} [Fintype σ] (input : σ → Bool)
    (initial : ((plan.execute (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1) (k:=k) (a:=a) (cube.signedSiteProgram e) fit ((pairedTableParameters (k+1) s+2)*pin)) order position σ).choose).eval input = words)
    (widths : ℕ → ℕ) (slots : ∀ i, EnrichedOuter.Machine.Guess S (d+1) (fun _ _ => 60*logWidth r (k+1)) i ≃ Fin (widths i))
    (fits : broadcastWidth (fan S) widths T ≤ profileBits)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "geom" => (plan.execute G₀ order position σ).choose
local notation3 (prettyPrint := false) "profile" => (M).nativeCode leaf geom input initial widths slots fits
local notation3 (prettyPrint := false) "banks" => canonicalBank (G:=G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "compileDir" => plan.signedCoreDirectory physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local notation3 (prettyPrint := false) "B" => fun h : Hist => compileDir h cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "networks" => EnrichedTape.network («pins» := pins) physical fit position free count M leaf rfl
local notation3 (prettyPrint := false) "blockCount" => BorderVNP.Cube.Physical.blocksFor ((R+1)*exterior ξ r (k+1) : ℕ)
  (cube.h*cube.b) ((BorderVNP.Cube.alphabet α (k+1))^(cube.pred+1))
local notation3 (prettyPrint := false) "receipt" => plan.signedReceivedRows physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp
local notation3 (prettyPrint := false) "rows" => fun (_ : Raw) (h : Hist) (v : ((B) h).Route cube.width) => receipt h cube α ξ calibrated lit hd number
  parameters arenaBase profileBits frame origin (Subtype.val v)
local notation3 (prettyPrint := false) "teamOf" => fun (h : Hist) (v : ((B) h).Route cube.width) (c : Fin (((B) h).cells)) =>
  ((B) h).owners v.val.1 ((packets h).label c (BorderVNP.Cube.Physical.chosen cube.b cube.width v.val.1))
local notation3 (prettyPrint := false) "original" => fun h : Hist => plan.signedCellBundles physical fit W position code sites edges ports table
  words good seeds free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits
/-- The report layout at a physically selected collection of received rows. -/
private abbrev receivedLayout {t c : ℕ} {L : Fin t → ReportLayout} (_ : ReceivedRows L c) := L

local notation3 (prettyPrint := false) "Terms" => plan.selectedSignedTerms cube φ ord chart physical fit W position sites edges ports table words good
  free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "assigned" => plan.selectedSignedAssigned cube φ ord chart physical fit W position sites edges ports table words good
  free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "decode" => plan.selectedSignedDecode cube φ ord chart physical fit W position sites edges ports table words good
  seeds free count hp α ξ calibrated lit hd number gap

variable {mult : ℕ} (reader : ChosenReader chart (R+1) r mult rw rw pin)
    (pub : Fin (R+1) → Arg → Word rw) (reg : Fin (R+1) → Bank rw) (args : Fin (R+1) → UnitAddresses)
    (limit burst : ℕ) (privateSize : TeamScales.width (k+1) (1/2) ≤ burst)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (k+1) s)) (chart.pinRadius (R+1) r))

/-- Execution of the single installed private-sparse program on a chosen
live reader pin, from its real positive-start and private-call receipts.
All path and tally types are those of the selected numbered expansion. -/
noncomputable def selectedIssuedExecution :=
  letI (i : Raw) (h : Hist) : Fintype (Terms i h) :=
    plan.selectedSignedTermFinite cube φ ord chart physical fit W position sites edges ports table words good
      free count hp α ξ calibrated lit hd number gap i h
  reader.executionOfIssuedCells
    (P := FreeBlock R tiles) («Hist» := Hist) (N := networks)
    (bits := fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d)
    (blocks := fun _ => blockCount) (Term := Terms) (exp := Nat.clog 2 (r*(2*k+1)+1))
    (width := rw) (reserve := profileBits)
    (cap := BorderVNP.Cube.Physical.declarationCap cube.pred (BorderVNP.Cube.alphabet α (k+1)) blockCount cube.b cube.h cube.width)
    (cube.cubeID e) G₁ pub reg args limit burst privateSize
    (B) banks (fun h => ((B) h).owner) original (fun i h v => receivedLayout (rows i h v)) rows teamOf
    (fun _ h v u a => plan.signedReceivedRows_owner physical fit W position code sites edges ports table words good seeds
      free count (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number parameters arenaBase profileBits
      frame origin v.val u a) (fun h => ((B) h).owner_site)
    (fun h => plan.signedCore_wellFormed physical fit W position code sites edges ports table words good seeds free count
      (Sum.inl : e.Entry → scalarIDs) num hp h cube α ξ calibrated lit hd number gap)
    decode assigned (fun _ h v => ((B) h).issuedHeader (dim:=tallyDim) (digits:=rw) (profile h).val v) j

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBeforeIssuedCalls

/-! # The physical owner and cell facts kept with a pre-continuation sparse source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)


open RoutingISA.CompactMachine VPVNP.BurstRAM
set_option maxHeartbeats 1000000
set_option maxRecDepth 4500
variable {dims digits : ℕ}
    (preparation : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
local notation3 (prettyPrint := false) "input" => preparation.1
local notation3 (prettyPrint := false) "h₀" => preparation.2.1
local notation3 (prettyPrint := false) "v₀" => preparation.2.2.1
local notation3 (prettyPrint := false) "rc" => received input h₀ v₀
local notation3 (prettyPrint := false) "K₀" => B h₀
local notation3 (prettyPrint := false) "physical" => order(input,h₀,v₀,(fun _ _ => false)) preparation.2.2.2.2

/-- Local observations before selecting the private continuation. Both the owner
column and the logical cell refer to the same original routed RAM and report. -/
structure IssuedReceipt (u : Fin (R+1)) {w : ℕ} (pub : Arg → Word w) (mem : Memory w)
    (address : ℕ) (who : Fin (K₀).cells → Fin (R+1)) (logical : ℕ → CellInput) where
  ownerTable : OwnerTable pub mem ⟨u.val,address,(K₀).cells⟩ (PositiveTeam.ownerWord who)
  source : ∀ i : Fin ((rc).cells u).length, logical ((rc).order ⟨u,i⟩).val =
    (rc).sourceCall (N h₀) (K₀).cell (K₀).siteID (K₀).edgeID (K₀).portID (K₀).programs (K₀).owners (K₀).slot
      (pin input) (reported h₀) (bundles h₀) (v₀).val (fun _ _ => false) physical u i

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedOwnerReceipt

/-! # Actual owned returns at the pinned original source -/

namespace OAI
namespace Computability
namespace BorderVNP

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

/-- The complete prefix assembled from its actual exterior, restored raw pin, and native return. -/
noncomputable def pinnedOwnedHistory (full : Σ c : RawBroadcast ar,runs(c)) :=
  let ext := (headers).symm ⟨p(full.1),full.2.1⟩
  let starts := U ext
  let prefixes := fun u => (⟨(Equiv.arrowCongr (finCongr (pinWidth ext u).symm) (Equiv.refl Bool))
    ((G.jointGuess ib hb sb).symm rawPin u),full.2.2 u⟩ : (starts u).Prefix id)
  PinStart.ownedVisits (ar:=ar) starts prefixes

private theorem restoredAfterLayoutChange {teams rank legs : ℕ}
    (l m : WireLayout (teams+1) rank legs) (length : m.header=l.header) (h : List Bool)
    (F : HeaderExterior l h → Type) (y : HeaderExterior m h)
    (v : F ((HeaderExterior.changeLayout l m length h).symm y)) :
    let e := HeaderExterior.changeLayout l m length h
    (Equiv.sigmaCongr (β₁:=F) (β₂:=fun x => F (e.symm x)) e (fun x => Equiv.refl (F x))).symm ⟨y,v⟩ =
      ⟨e.symm y,v⟩ := by rfl

private theorem ownedAfterRetitle
    (full : Σ k : RawBroadcast ar,BroadcastPreparations ar id wire head pubAt macAt regAt memAt k) :
    let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
      Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
    pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        ((Equiv.sigmaCongrRight retitle).symm full) =
      broadcastOwnedHistory ar id wire head pubAt macAt regAt memAt full := by
  intro retitle
  obtain ⟨k,ext,ret⟩ := full
  let steps := fun x : HeaderExterior L (p(k)).bits =>
    pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(k),x⟩) rawPin
  have read := restoredAfterLayoutChange L (wire k) (extent k) (p(k)).bits steps ext ret
  change pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
    ⟨k,(retitle k).symm ⟨ext,ret⟩⟩ = _
  rw [show (retitle k).symm ⟨ext,ret⟩ = ⟨(extentEquiv(k)).symm ext,ret⟩ from read]
  rfl

set_option maxHeartbeats 1600000 in
/-- The same original native ownership history, with its real direction-specific
macro environment, is reached when the pinned prepared source is restored.
Its public registers, before/after state and all choices agree literally. -/
theorem routedPinnedPreparations_owned_history
    (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (wire c.val) ar (decodedBroadcast ar c.val)
      (p(c.val)).bits live (pubAt c.val) (macAt c.val) (regAt c.val) (memAt c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := routedPinnedPreparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim wire extent allowed checked honest frames builders source
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let owned := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        (E.symm ⟨q,reports⟩) =
      RoutingISA.Evaluator.SignedPrep.ownedHistory ar (pubAt c.val z.1) (macAt c.val z.1) (fun u => (B.constants u).val.2.1)
        (fun u => (B.constants u).val.2.2) owned := by
  intro E c f raw z B owned
  let retitle (k : RawBroadcast ar) : runs(k) ≃ BroadcastPreparations ar id wire head pubAt macAt regAt memAt k :=
    Equiv.sigmaCongr (extentEquiv(k)) (fun _ => Equiv.refl _)
  let accepted := fun k z => checked k ((retitle k).symm z)
  have seen := allBroadcastPreparedEquiv_ownedHistory G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source q reports
  let route := allBroadcastPreparedEquiv G ar owners id S wire fixed head live pubAt macAt regAt memAt
    allowed accepted honest frames builders source
  have first := ownedAfterRetitle G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin
    profile claim wire extent (route.symm ⟨q,reports⟩)
  have composed : E = (Equiv.sigmaCongrRight retitle).trans route := by
    dsimp only [E, routedPinnedPreparations, retitle, route, accepted]
  have restored := congrArg (fun equiv : _ ≃ _ => equiv.symm ⟨q,reports⟩) composed
  have front := congrArg (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id
    rawPin profile claim) (restored.trans (Equiv.symm_trans_apply (Equiv.sigmaCongrRight retitle) route ⟨q,reports⟩))
  refine front.trans (first.trans ?_)
  with_reducible exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI

end
