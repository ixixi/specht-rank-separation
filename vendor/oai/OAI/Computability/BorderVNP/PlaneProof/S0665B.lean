module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0658B
public import OAI.Computability.BorderVNP.PlaneProof.S0577B
public import OAI.Computability.BorderVNP.PlaneProof.S0564B
public import OAI.Computability.BorderVNP.PlaneProof.S0659B
public import OAI.Computability.BorderVNP.PlaneProof.S0595B
public import OAI.Computability.BorderVNP.PlaneProof.S0637
public import OAI.Computability.BorderVNP.PlaneProof.S0604
public import OAI.Computability.BorderVNP.PlaneProof.S0533B
public import OAI.Computability.BorderVNP.PlaneProof.S0649B
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0377

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAdmittedPreparedReportRows

/-! # Reading the original physical rows after reindexing the source -/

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
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)
local notation3 (prettyPrint := false) "runs(" c ")" => ((ext : HeaderExterior L (p(c)).bits) ×
  pinnedPreps G args live U ib hb sb pinWidth id ((headers).symm ⟨p(c),ext⟩) rawPin)

variable (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim allowed template entries)

set_option maxHeartbeats 1000000 in
/-- Read the chronological report on its owning cell list, using the actual source
assignment as the result index. This also recovers tentative count and use bits. -/
theorem AdmittedPinnedFrames.preparedReceivedRowsCut
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners, allowed (routeBroadcast ar owners q).val)
    {Route : Type} {C : ℕ} {charts : Fin (R+1) → ReportLayout} (rows : Route → ReceivedRows charts C)
    (recode : S.Proposals ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (same : ∀ z u, ReportInputKey.ofRows ((recode.symm z).2 u)=ReportInputKey.ofRows (z.2 u))
    (original : (Σ c : RawBroadcast ar, runs(c)) ≃ (Σ v : Route, (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)))
    (identified : original = (candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb
      pinWidth id owners S rawPin profile claim allowed template entries checked honest).trans recode)
    (v : Route) (reports : (u : Fin (R+1)) → ReportAssignments ((rows v).cells u)) (u : Fin (R+1)) :
    pinnedReportCutAt G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
      (original.symm ⟨v,reports⟩) u (reports u) :=
  candidates.preparedReportCut G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
    rawPin profile claim allowed template entries checked honest recode (fun z t => ReportInputKey.ofRows (z.2 t))
    same original identified v reports u

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidatePublishedOwners

/-! # The owner words on a single opened candidate publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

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
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The actual native owner of the chosen route is the owner retained by a returned report
and its subsequent stable sparse emission. -/
theorem CandidateReportPublication.proposedOwnersOnReturn
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (ownerAt : ∀ c : Fin t.cube.cells, routedOwnerWord t.cube owns label q c.val=(owner c.val).val)
    (u : Fin (R+1)) (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cs : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout}
    {description : ℕ} (seed : PreparedReportInput (ep u) advance.val.2.2 cs cursor description)
    (alloc : ReportAllocation t.before t.after banks L cs cursor) (bankAt : banks.bankStart=t.cube.cellBank)
    {fit : (FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).Fits w (readings report.val.2.2)}
    {cc : t.fragments.cells=(FragmentRows.Layout.fromFrame (ep u 0).val (readings report.val.2.2)).cells}
    (emission : FragmentRows.SparseEmission t (FragmentRows.Layout.fromFrame (ep u 0).val
      (readings report.val.2.2)) report.val.2.2 fit cc) :
    ∀ c : Fin t.cube.cells,
      (t.controlRows u.val (ep u 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)).owner
        (readings emission.output) c.val=(owns q.1 (label c (chosen t.cube.b t.cube.s q.1))).val := by
  have input := (site u).input
  rw [K.literal u] at input
  have native := (site u).receipt.native_entry t (site u).placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal (site u).fresh (site u).gates (site u).outputs (site u).width (site u).off (site u).ell
    (site u).control (site u).profile (site u).claims (site u).pad raw (site u).actual input
  have selected := fun c => (congrArg Fin.val ((site u).receipt.owners c)).trans (ownerAt c).symm
  have actual := (ReportsThrough.mk advance report).frozenNativeOwners t host hdr native
    (routedOwnerWord t.cube owns label q) selected (opening.2 u) (K.space u) seed alloc bankAt emission
  exact fun c => (actual.2 c).trans (routedOwnerWord_at t.cube owns label q c)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedOneReportSource

/-! # A physical report for one team on the selected wired history -/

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
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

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
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Routing CellMacro.Generator
open FiniteEvaluator Cube.HostAddress Cube.Scatter Cube.NativeIntervals
open Packing.CellAddressCircuit Packing.CellAddressPhysical RoutingOutputs Packing.Directory
open Diagonal.ExternalSew.Fragments CompactMachine
open Cube.Tally Cube.Scatter.Assignment DiagonalTallyPacketEmit
open TeamContraction.JointHeader

local notation3 (prettyPrint := false) "privateRows" => NativeDemands.privatePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "liveRows" => NativeDemands.livePair net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "rosterOf" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin

local notation3 (prettyPrint := false) "sizes" => placedSize net (B).programs

set_option maxHeartbeats 8500000 in
/-- The selected team reads its own physical report. All other teams supply their
actual host copies without making a local report choice or fitting an argument. -/
theorem issuedSourceOneReport
    {x : Exterior R r link → Bool} {route : WireLayout (R+1) r link} {in₀ : Fin pins → Bool}
    {hist : Fin (R+1) → TeamHistory rw} {ib hb sb : Fin (R+1) → ℕ} {owner : ℕ → Fin (R+1)}
    {g : BorderVNP.Cube.SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {decl : LengthDeclaration cube.pred (BorderVNP.Cube.alphabet α (k+1))}
    {group : Fin (BorderVNP.Cube.alphabet α (k+1)) → Fin (R+1)}
    {template : DiagonalTallyPacketEmit.Frame} {id : TableEntry cube.pred cube.b cube.h cube.copies cube.width → ℕ}
    {recordCount : ℕ} (owned : BorderVNP.Cube.TeamRows.Returns (Fin (R+1)) arena rw)
    (uTeam : Fin (R+1))
    (cut : ReportsThrough (owned.pub uTeam) (owned.macros uTeam) (owned.finalRegs uTeam) (owned.output uTeam))
    {delivery : ReturnedDelivery G₁ in₀ x route deliveries privateRows liveRows owner (arena).cellBank (arena).cellStride
      hist (fun u => (G₁).pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters delivery g src)
    (symbols : SymbolFrame g (src anchor) (arena).header.blocks cube.copies cube.h decl group)
    (handoff : OwnedHandoff delivery g src arena decl group template id recordCount owned)
    (matched : Matching arena (B).owners decl (delivery.receivedRows g group))
    (observed : ObservedOwned arena decl group owned (B).owners (delivery.receivedRows g group) matched.val)
    {levels ownerWidth fieldWord : ℕ} {σ : Type} [Fintype σ]
    (fields : Fields (B).siteRows (B).edgeRows (B).portRows cells levels ownerWidth fieldWord σ)
    (choice : Fin (R+1) → σ → Bool)
    (geometry : ∀ u, Packing.CellAddressPhysical.Represents net cell sizes (B).siteID edge port fields (choice u))
    (codes : ∀ c,(fields.cells c).val=c.val)
    (wordsFit : ∀ c, guessedSize net cell c+siteSize net cell c sizes+suppliedSize net cell c<2^fieldWord)
    (hk : ownerWidth≤fieldWord) (wordFit : fieldWord≤rw)
    (sourceFrame liveBase : ℕ) (before placed : Fin (R+1) → Memory rw)
    (image : ∀ u, Image fields ((B).siteID ∘ original) (port ∘ finProdFinEquiv.symm)
      (choice u) liveBase (readings (before u)))
    (slotted : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Image (readings (before u)) (deliveries).entries (readings (placed u)))
    (fits : ∀ u,(privateLayout ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (deliveries).description gap).Fits rw (readings (before u)))
    (headerReads : ∀ u,Header ((hist u).pub 0).val liveBase (arena).cables cells (deliveries).entries
      (readings (before u)))
    (reserve : sourceFrame+7*(deliveries).candidates≤liveBase) (endGeo : liveBase+5*(arena).cables≤(arena).header.header)
    (geoFit : liveBase<2^rw) (teamsFit : R+1≤2^rw) (processors : r≤2^rw) (fieldsFit : (deliveries).fields≤2^rw)
    (literalFit : (deliveries).literal<2^rw) (cellsFit : cells≤2^rw) (strideFit : (arena).cellStride≤2^rw)
    (capacity : ∀ c,suppliedSize net cell c+gap+(∑ j,if cell (original j)=c then (deliveries).description else 0)≤(arena).cellStride)
    {I : Type} [Fintype I] {sc : I → Fin cells} {sid : I ↪ ℕ} {sw : I → ℕ}
    (bf : Fin (R+1) → BroadcastFrame) (processor : ∀ u,Pins.ProcessorFields ((G₁).pinLayout u (ib u) (hb u) (sb u)))
    {guess : Fin (R+1) → ℕ → Bool}
    (source : ∀ u,ProfileRouteInputs (processor u) (bf u) (hist u).pub (guess u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (team : ∀ u,(bf u).team=u.val)
    (write : ∀ u,SlottedWriter arena deliveries privateRows liveRows ((G₁).pinLayout u (ib u) (hb u) (sb u))
      (hist u).pub (placed u) sourceFrame sc sid sw)
    {initialHeader : Fin (R+1) → Fin 81 → Word rw} {fresh gates outputs bits off ell ctl X : ℕ}
    {dataBits : Fin (R+1) → List Bool} {claims : Fin (R+1) → List (List Bool)} {padding : Fin (R+1) → ℕ}
    {raw : Broadcast cube.pred (BorderVNP.Cube.alphabet α (k+1)) (arena).header.cap}
    (rawInput : ∀ u,PinnedRawInput (ar:=arena) (D:=deliveries) (pp:=privateRows) (lp:=liveRows)
      (pub:=(hist u).pub) (slotted:=placed u) (base:=sourceFrame) (bf u) (initialHeader u) fresh gates outputs
      bits off ell ctl (dataBits u) (claims u) (padding u) raw R X)
    (decoded : (Fin.ofNat (cube.pred+1) (readCode (cube.pred+1) raw.1),
      fun pair j => readCode ((arena).header.cap+1) (raw.2 pair j))=decl)
    {writerReg : Fin (R+1) → Bank rw}
    (issued : ∀ u, HeaderWriterReceipt arena deliveries privateRows liveRows owner decl group
      ((G₁).pinLayout u (ib u) (hb u) (sb u)) (bf u) (hist u).pub (hist u).macros (writerReg u)
      (ISA.publish (placed u) ((hist u).pub 0).val sourceFrame ((deliveries).directory privateRows liveRows)))
    (sharedRead : ∀ u,src u=readings (issued u).history.sharedInput)
    (input : Fin pins → Bool)
    (subst : ∀ u,Pins.SubstitutionAt ((G₁).pinLayout u (ib u) (hb u) (sb u)) (Pins.extendGuess input) (hist u).initial)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : AfterTasks} {pre : Fin (R+1) → BeforeTasks}
    {banks : CellBanks.Layout} {cursor : ReportCursor} {description : ℕ}
    (ready : ∀ u, OpenSuffix.Ready (sections u) (owned.pub u 0).val (readings (owned.output u)) rw)
    (opened : ∀ u, OpenSuffix.Placement (sections u) (task).cube (pre u) (owned.pub u 0).val (readings (owned.output u)))
    (alloc : ReportAllocation (pre uTeam) post banks (charts uTeam) (((rosterOf) matched.val).cells uTeam) cursor)
    (seed : PreparedReportInput (owned.pub uTeam) cut.controls.val.2.2 (((rosterOf) matched.val).cells uTeam)
      cursor description)
    (bankStart : banks.bankStart=(arena).cellBank) (stride : banks.stride=(arena).cellStride) :
    let freeRoom := issuedReportFreeRoom (D:=D) (pins:=pins) (d:=d) p fit free
    ∃ memories : Fin (R+1) → Memory rw, memories uTeam=cut.reports.val.2.2 ∧
      (∀ t, t≠uTeam → readings (memories t)=OpenSuffix.hostImage (owned.pub t 0).val (readings (owned.output t))) ∧
      SourceWords net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows (arena).cellBank (arena).cellStride
        (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
        (fun c => readings (memories (((rosterOf) matched.val).order.symm c).1)) := by
  intro freeRoom
  have imageSource := plan.issuedHostSource p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin owned writer
    symbols handoff matched observed fields choice geometry codes wordsFit hk wordFit sourceFrame liveBase before
    placed image slotted fits headerReads reserve endGeo geoFit teamsFit processors fieldsFit literalFit cellsFit
    strideFit capacity bf processor source team write rawInput decoded issued sharedRead input subst sections opened
  have widths := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free count
    pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin matched.val
  exact ((rosterOf) matched.val).sourceWords_one_report net (B).cell (B).edgeID (B).portID hp.block freeRoom liveRows
    (arena).cellBank (arena).cellStride (freeBits G₁ input) (routedEnds net (B).cell (B).owners (B).slot matched.val)
    arena sections uTeam cut (live_pair_slots net (B).cell (B).edgeID (B).portID original gap) ready
    (opened uTeam) alloc seed bankStart stride (fun i => (widths uTeam i).1.trans ((Packing.FinalReports.bank_sizes
      net (B).cell (fun v => ((B).programs v).program) (((rosterOf) matched.val).order ⟨uTeam,i⟩)).2.2)) imageSource

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
