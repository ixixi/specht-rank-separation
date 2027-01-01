module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0581
public import OAI.Computability.BorderVNP.PlaneProof.S0551
public import OAI.Computability.BorderVNP.PlaneProof.S0551B
public import OAI.Computability.BorderVNP.PlaneProof.S0572
public import OAI.Computability.BorderVNP.PlaneProof.S0580B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0574B
public import OAI.Computability.BorderVNP.PlaneProof.S0581B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidatePrefixFinish

/-! # All subtotal proposals on the same routed positive assignment -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger

open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize DiagonalTallyCellReports RoutingISA DiagonalResidueRAM
open TeamContraction.ProcessorSlots TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields
open RoutingISA.SignedTaskArena RoutingISA.Evaluator FiniteEvaluator NativeAssignments
open CompactMachine CellMacro.Generator

set_option autoImplicit false
set_option quotPrecheck false

variable {D B w n : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (slot : LiveBit N cell ↪ Slot sa.cube.n sa.cube.header.d sa.cube.header.blocks (sa.cube.h*sa.cube.b))
    (tags : N.Tables (Entry (Fin sa.p.parameters) (Fin sa.p.report.gadgets))) (x : Ports bits)
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (words : PowerWords (Fin sa.cube.teams) (Fin sa.p.parameters) (Fin sa.p.report.gadgets) B N tags)
    (label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
local notation3 (prettyPrint := false) "guards" => ∀ t c,c∈X.assigned t → c.Passing w n
local notation3 (prettyPrint := false) "claim" => Fin (sa.cube.teams*sa.dim*width) → Bool
local notation3 (prettyPrint := false) "S(" ok "," raw "," t ")" => X.team (canonicalReports X.assigned ok) raw t
local notation3 (prettyPrint := false) "pr(" ok "," raw "," t ")" => (X.candidate (canonicalReports X.assigned ok) raw).1 t
local notation3 (prettyPrint := false) "layout(" ok "," raw "," t ")" =>
  reportLayout sa.before sa.after (Fin.val ((S(ok,raw,t)).pub 0)) control
    sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (rc : ∀ (ok : ∀ u c, c ∈ X.assigned u → c.Passing w n)
      (raw : Fin (sa.cube.teams * sa.dim * width) → Bool) (t : Fin sa.cube.teams),
    ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after ((X.team (canonicalReports X.assigned ok) raw t).pub 0).val
        control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (hosts : ∀ ok raw t (j : (u : Fin sa.cube.teams) × Fin ((rc ok raw t).cells u).length),
      pathCellOwner label owner a ((rc ok raw t).order j)=j.1)
    (tapes : ∀ ok raw t u, ReportTape ((rc ok raw t).cells u))
local notation3 (prettyPrint := false) "stream(" ok "," raw "," t ")" => fun (u : Fin sa.cube.teams) (j : ℕ) =>
  if h : j<(reportBits ((rc ok raw t).cells u)).length then tapes ok raw t u ⟨j,h⟩ else false
local notation3 (prettyPrint := false) "order(" ok "," raw "," t ")" =>
  (rc ok raw t).ledgerOrder tags words label owner a (hosts ok raw t) t

/-- On a fixed mathematical path, the canonical native report and every raw
subtotal proposal use the same row of exponents. Each run and each returned
reader refer to the genuine selected prefix and the same received directory. -/
theorem returnedFinish_of_prefixRuns
    (_runs : ∀ ok raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (rc ok raw t) t (tapes ok raw t) (A t) (p.withSubtotals raw))
    (_reads : ∀ ok raw t, ReportReaders slot tags x words label owner a t
      (Orders.withNativeVertices tags words label owner a t (order(ok,raw,t)))
      ((rc ok raw t).reportedWithTape (stream(ok,raw,t)) (fun _ => 0)))
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (_numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (_bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A := by
  intro ok raw t
  obtain ⟨i,post,_,_,kept,_,frame,place⟩ := PrefixFinishRun.targetReceipt sa
    (X.team (canonicalReports X.assigned ok) raw t) ((X.candidate (canonicalReports X.assigned ok) raw).1 t)
    control fieldWidth bodyCap slot tags x id words label owner a (rc ok raw t) (hosts ok raw t) t
    (tapes ok raw t) (A t) (p.withSubtotals raw) (_runs ok raw t) (_reads ok raw t) counts _numbered (_bounded t)
  exact ⟨i,post,kept,frame,place⟩

section Canonical
variable (fr : ℕ)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
variable (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after fr control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
    (proposal : NativeReports X.assigned → ∀ u,ReportAssignments (R.cells u))
    (host : ∀ j : (u : Fin sa.cube.teams) × Fin (R.cells u).length, pathCellOwner label owner a (R.order j)=j.1)
    (frame : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (raw : Fin (sa.cube.teams*sa.dim*width) → Bool)
      (t : Fin sa.cube.teams),fr=((X.team (canonicalReports X.assigned ok) raw t).pub 0).val)
local notation3 (prettyPrint := false) "E(" ok "," raw "," t ")" =>
  congrArg (fun f => chart f) (frame ok raw t)
local notation3 (prettyPrint := false) "actual(" ok "," raw "," t ")" => R.atLayout (E(ok,raw,t))
local notation3 (prettyPrint := false) "src(" ok ")" => proposal (canonicalReports X.assigned ok)
local notation3 (prettyPrint := false) "finiteTape(" ok "," u ")" =>
  (reportAssignmentEquiv (R.cells u)).symm (src(ok) u)
local notation3 (prettyPrint := false) "actualTape(" ok "," raw "," t ")" =>
  R.tapesAtLayout (E(ok,raw,t)) (fun u => finiteTape(ok,u))

/-- One canonical report reader per passing guard suffices for every subtotal
proposal, because the native prefix replays the same physical roster and its
finite report digits at its actual public frame. -/
theorem returnedFinish_of_canonicalReaders
    (runs : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) raw t, PrefixFinishRun sa (S(ok,raw,t)) (pr(ok,raw,t)) control fieldWidth bodyCap
      id owner a (actual(ok,raw,t)) t (actualTape(ok,raw,t)) (A t) (p.withSubtotals raw))
    (reads : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) t,
      R.pathReportReaders (N := N) (cell := cell) (B := B) slot tags x words label owner a host
        (R.sourceReportStream (src(ok))) (fun _ => 0) t)
    (counts : Fin sa.cube.teams → Fin sa.dim → ℕ)
    (numbered : physicalRow slot tags x (fun (_ : Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks) => id)
      words label owner a=counts)
    (bounded : ∀ t c,counts t c<2^w) : X.ReturnedFinish p counts (fun _ => sa) A :=
  returnedFinish_of_prefixRuns sa X p slot tags x id words label owner a control fieldWidth bodyCap A
    (fun ok raw t => actual(ok,raw,t)) (fun ok raw t => R.ownersAtLayout (E(ok,raw,t)) _ host)
    (fun ok raw t => actualTape(ok,raw,t)) runs
    (fun ok raw t => R.readersAtFrame sa control fieldWidth bodyCap (frame ok raw t) slot tags x words label owner a
      host t (src(ok)) (reads ok t)) counts numbered bounded

end Canonical
end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarCommonFrame

/-! # The common physical report frame of the frozen signed calendar -/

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
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "W₁" => cal.frozenWitness
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (((W₁).routedFine position).Site)).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (((W₁).routedFine position).Edge)).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "selectedSites" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "P₁" => (signedProgram (cube.cubeID paid)).program
local notation3 (prettyPrint := false) "blank₁" =>
  TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program (siteLibrary SparseExterior.driver)
    (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- Register zero of each deployed calendar team contains the natural startup
frame. The size bound rules out truncation when this address is made a word. -/
theorem SignedCalendarAt.frozenSites_frame (u : Fin (R₁+1)) :
    ((selectedSites).publicWords u 0).val=(initial₁).frame := by
  have room := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.2.2.2.1
  have operands := reader.deployed_publicOperands prog₁ P₁ blank₁ (geo₁).fits W₁ position sites₁ edges₁ ports₁
    copies₁ ((fan S)^T₁) header layout₁ table₁ selectedTask outside₁ u
  have value := congrArg (fun pub : Arg → Word w₁ => (pub 0).val) operands
  exact value.trans (Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt room))

/-- All report layouts of the installed evaluator use the same starting frame. -/
theorem SignedCalendarAt.frozenSites_frames :
    (fun u : Fin (R₁+1) => ((selectedSites).publicWords u 0).val) = fun _ => (initial₁).frame :=
  funext (cal.frozenSites_frame grid qpos position chart reader chargeFit)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReceivedFrameAllocation

/-! # The physical cell allocation after reading the installed frame register -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace Cube.Physical.NativeAssignments.ReceivedRows

open DiagonalTallyCellReports DiagonalTallyAllocation RoutingISA RoutingISA.SignedTaskArena

variable (sa : SignedTaskArena.Layout) (control fieldWidth bodyCap : ℕ) {before after : ℕ}
local notation3 (prettyPrint := false) "chart" j =>
  reportLayout sa.before sa.after j control sa.p.parameters fieldWidth bodyCap sa.cube.stop

/-- Changing the spelling of the frame in both the public cell writer and the
report chart preserves the selected allocation with its original cursor. -/
theorem allocationAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams)
    (bankControl : ℕ) (axis : Fin (sa.cube.n+1)) {cursor : ReportCursor}
    (allocation : ReportAllocation sa.before sa.after (sa.cube.cellWriter before bankControl axis)
      (chart before) (rc.cells t) cursor) :
    ReportAllocation sa.before sa.after (sa.cube.cellWriter after bankControl axis)
      (chart after) ((rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t) cursor :=
  match installed with
  | rfl => allocation

/-- The reindexed physical roster contains the same marked parameters and
binary places as the installed source rows. -/
theorem marksAtFrame (rc : ReceivedRows (fun _ : Fin sa.cube.teams => chart before) sa.cube.cells)
    (installed : before=after) (t : Fin sa.cube.teams) {w : ℕ}
    (marks : ∀ c ∈ rc.cells t, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w) :
    ∀ c ∈ (rc.atLayout (l' := chart after) (congrArg (fun j => chart j) installed)).cells t,
      ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter < 2^w ∧ g.place < w :=
  match installed with
  | rfl => marks

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedProtectedCompletion

/-! # Protected native completion on the canonical guarded routed bank -/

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
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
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
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)
    (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
    {reserve groups capacity : ℕ}
    {gen : CellMacro.Generator.Fragment IO}
    (X : UncheckedCandidate (cube.cubeID e) gen (k+1) (b.physical.word (k+1)) (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (hdr : PositiveFields reserve cube.pred groups capacity (R+1)
      (pairedTableParameters (k+1) s + Fintype.card (e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (b.physical.tally (k+1)))
    (layout : Fin (R+1) → SignedTaskArena.Layout) (startup : Fin (R+1) → StartupArena)

local notation3 (prettyPrint := false) "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ) (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charge" => S.publicProgramFactor^T*initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "seedCap" => DeckGrid.seedBoxCapacity (k+1) r axes d (Fintype.card (DeckGrid.Direction axes))
local notation3 (prettyPrint := false) "mark" => signedMarkedLimit copies seedCap
  ((birthWordCoefficient e+8)*(Packing.BankCharges.bound e+1)*(S.populationFactor+2)) charge
local notation3 (prettyPrint := false) "prRows" => 16*(e.count+1)
local notation3 (prettyPrint := false) "fifth" => TeamScales.width (k+1) (1/5)
local notation3 (prettyPrint := false) "fourth" => TeamScales.width (k+1) (1/4)
local notation3 (prettyPrint := false) "Bq" q => dir q cube α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedPath" => signedDecodedPath plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "selectedCells" q => signedAssignedCells plan p fit W position code sites edges ports table words good seeds
  free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- A surviving routed bank on the canonical frozen chart has a checked native
finish on its precise original numbered term. The actual prepared report rows
supply the sole directory transport, and all retained cells meet the measured
schedule. The selected words and the certificate for their preservation come
from the same physical return. -/
theorem signedReceived_protectedCompletion (hm : 0 < m) (hr : 0 < r)
    (short : GridHosts.inputBlockWidth r (k+1) axes d ≤ link)
    (gpos : 0 < parameters.report.gadgets) (fits : ∀ z : e.Entry, (num (Sum.inl z))≤parameters.report.gadgets-1)
    {cost breadth exponent steps : ℕ}
    (scale : SignedReceivedScale fifth fourth parameters.report.countWidth parameters.report.gadgets charge
      (max (tableLimit e) (max 8 seedCap)) mark (cost*(logWidth r (k+1)+1)^exponent))
    (scheduled : PrivateCellBudgetAt 3076 (tableLimit e) (breadth+10) (steps+1) prRows cost exponent (k+1) r)
    (idBound : (parameters.report.gadgets-1).size+1≤breadth*(logWidth r (k+1)+1)^steps)
    (wordEq : parameters.report.countWidth=b.physical.word (k+1))
    (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool) (q : Hist)
    (v : {v : (Bq q).Route cube.width × (Bq q).Bank // (Bq q).Guard (banks raw) v})
    (owner : Fin (Bq q).siteRows → ℕ) (owners : ∀ x, owner ((Bq q).siteID x)=((Bq q).cell x).val)
    (same : X.UsesRows ((selectedCells q) (banks raw) v.val owner))
    (returned : X.ReturnedFinish hdr (counts raw (selectedPath raw q v)) layout startup) :
    let path := selectedPath raw q v
    ∃ H : X.Completion hdr, H.rows=counts raw path ∧ (∀ proposal t,H.Protected X proposal t (layout t) (startup t)) ∧
      ∀ c,(∑ t,H.rows t c) = totals raw path c := by
  intro path
  have rounded : fifth ≤ k+1 := Nat.floor_le_of_le (by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast Nat.succ_pos k : (1:ℝ) ≤ ((k+1:ℕ):ℝ))
      (by norm_num : (1/5:ℝ) ≤ 1))
  have actual := plan.signedReceivedRows_guarded p fit W position code sites edges ports table words good seeds
    free count Sum.inl num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin
    hm hr short gpos fits (banks raw) v.val owner owners scale scheduled (scale.wordFit.trans rounded) idBound v.property
  rw [wordEq] at actual
  have passing := passing_of_same_rows same.1 same.2 actual
  exact plan.exists_signedTermCompletion cube φ ord chart p fit W position sites edges ports table words good free count
    hp α ξ calibrated lit hd number gap scales b room batchEq stateEq teamsEq alpha fraction fields cover small bound time
    X hdr layout startup raw path passing returned

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFinishSortShape

/-! # The original concrete sort dimensions of the selected calendar table -/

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
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 4800000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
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
local notation "tiles" => GridHosts.tileCount axes (d₁)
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
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

open CellPacketGeometry TerminalCells RoutingOutputs RoutingISA.SignedTaskArena
open GeometryAdviceRate

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation "live₁" => (R₁+1)*tiles
local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local notation "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁

/-- The public sort depth, descriptor sort depth and number of chunks
used by the terminal packet from this very seed tape. -/
noncomputable def SignedCalendarAt.frozenPacketSortShape : ℕ × ℕ × ℕ := by
  have lit := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output (tape₁) lit grid.link_eq.symm
    (order₁) position description grid.sites_pos
  dsimp only at inputs
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at inputs
  let tpl := tpl₁(inputs.2.2.2.2.choose,inputs.2.2.2.2.choose_spec.choose)
  exact (tpl.publicDepth,tpl.chunkDepth,tpl.chunkLabels.length)

/-- All admissible proofs of the schema tag bounds give exactly the
same two sort depths and original chunk count on the deployed template. -/
theorem SignedCalendarAt.frozenPacketSortShape_eq
    (hs : ∀ j, ((sources₁).tags j).length≤tagCap₁) (hf : ∀ j, ((last₁).tags j).length≤tagCap₁) :
    cal.frozenPacketSortShape grid position =
      ((tpl₁(hs,hf)).publicDepth,(tpl₁(hs,hf)).chunkDepth,(tpl₁(hs,hf)).chunkLabels.length) := rfl

/-- The original lowering uses the same concrete sort dimensions in its
output arity and its installed directory, down to the chunk and marker addresses. -/
theorem SignedCalendarAt.locatedGateTable_finishSortShape (initial : StartupArena) :
    let dims := cal.frozenPacketSortShape grid position
    let t := cal.locatedGateTable grid qpos position initial
    let dest := Allocation.dest (initial.next+7*(dir₁).candidates) cap₁ ceiling₁ t.outputs w₁
    let ctl := controlsBase dest cables₁ cells₁ J₁ live₁
    let start := Retained.packetBase dest cables₁ cells₁ J₁ live₁ 37
    t.outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37 (Total dims.1 dims.2.1)+(2^marked₁+2^marked₁) ∧
      t.directories=GeometryDirectories.published start dims.1 dims.2.1 (cells₁+1) dims.2.2 ctl
        (Total dims.1 dims.2.1) marked₁ ∧ Total dims.1 dims.2.1 ≤ t.outputs := by
  intro dims t dest ctl start
  refine ⟨rfl,rfl,?_⟩
  exact ((((Nat.le_add_left _ 37).trans (Nat.le_add_left ..)).trans (Nat.le_add_left ..)).trans
    (Nat.le_add_left ..)).trans (Nat.le_add_right ..)

end Diagonal

end BorderVNP
end Computability
end OAI

end
