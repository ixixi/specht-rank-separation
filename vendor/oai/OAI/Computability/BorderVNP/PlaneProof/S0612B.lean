module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0600B
public import OAI.Computability.BorderVNP.PlaneProof.S0542B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0563B
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0591
public import OAI.Computability.BorderVNP.PlaneProof.S0601B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReturnedRouteOwner

/-! # The native owner read by one returning candidate on its matching route -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission Crossing Scatter.Assignment

variable {w R budget : ℕ} (task : SignedTaskArena.Layout) {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (raw.2 p j))
variable {frame receiving : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {dim : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin task.cube.cells}
    {A : Type*} [Fintype A] (recv : A → Fin task.cube.cells) (amount : A → ℕ)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d)
local notation3 (prettyPrint := false) "group" => fun j : Fin task.cube.header.d =>
  TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "representative" => fun c : ℕ =>
  if hc : c<task.cube.cells then group (label ⟨c,hc⟩ (decl).1) else 0
local notation3 (prettyPrint := false) "owners" =>
  greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s label recv amount

local notation3 (prettyPrint := false) "siteType" => CandidateSite (R:=R) (X:=budget) task.cube D pp lp raw
  representative decl group frame receiving pins fields f guess pub mac reg mem host key sizes N cell recv amount
local notation3 (prettyPrint := false) "prior(" localSite ")" => readings (localSite).published.val.2.2
local notation3 (prettyPrint := false) "entry(" localSite ")" => readings (localSite).receipt.history.dataInput
local notation3 (prettyPrint := false) "input(" localSite ")" => powerHeaderImage task.cube f.dst (readings (localSite).receipt.labeling.val.2.2)

/-- The returned native schedule stores the receiver determined by the actual
advertised declaration. A matching route gives that same greedy receiver on
every original cell, including one with an empty local report bank. -/
theorem CandidateSite.returned_route_owners (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl) :
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  intro c
  have choice : Routed.trueDeclaration task.cube.b task.cube.s q.1=decl := matched
  have actual := congrArg Fin.val (site.receipt.owners c)
  change (task.cube.receivingOwner (pub 0).val (decl).1 R input(site) c.val).val =
    (if hc : c.val<task.cube.cells then group (label ⟨c.val,hc⟩ (decl).1) else 0).val at actual
  simp only [dite_eq_left c.isLt,Fin.eta] at actual
  have number := congrArg (fun d' : LengthDeclaration task.cube.n task.cube.header.d =>
    (TeamNative.owner R (declarationWeight task.cube.header.blocks task.cube.b task.cube.K task.cube.h
      d' label recv amount) (label c d'.1).val).val) choice
  change (owners q.1 (label c (chosen task.cube.b task.cube.s q.1))).val =
    (group (label c (decl).1)).val at number
  have atFrame := congrArg (fun j : ℕ => (task.cube.receivingOwner j (decl).1 R input(site) c.val).val) site.origin.symm
  exact atFrame.trans (actual.trans (number.symm.trans (routedOwnerWord_at task.cube owners label q c).symm))

/-- Both the chosen original-cell owners and the pre-writer geometry come
from the very same individual returned label run. Only the advertised
length declaration is compared with the recovered selector choices. -/
theorem CandidateSite.returned_route_entry (site : siteType) (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin edges cells pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin edges cells) :
    NativeEntry task.cube frame site.control (decl).1 R input(site) prior(site) entry(site) ∧
    ∀ c : Fin task.cube.cells, (task.cube.receivingOwner frame (decl).1 R input(site) c.val).val =
      routedOwnerWord task.cube owners label q c.val := by
  have boot := site.input
  rw [signed] at boot
  have native := site.receipt.native_entry task site.placement f old origin edges cells pinned subtotal site.fresh
    site.gates site.outputs site.width site.off site.ell site.control site.profile site.claims site.pad raw site.actual boot
  rw [site.origin] at native
  exact ⟨native,site.returned_route_owners task raw recv amount label q matched⟩

open FiniteEvaluator Packing.BottomReports Packing.RoutingOutputs DiagonalTallyCellReports

/-- Make the original team's single opened report on its own successful
owned return. Both publications and the chosen receiver refer to the
candidate obtained on this branch of the physical scheduler. -/
noncomputable def CandidateSite.openedReportOnRoute (site : siteType)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) owners)
    (matched : (Routed.encode owners q).declaration=decl)
    (old : Fin 81 → Word w) (origin ports pinned subtotal : ℕ)
    (signed : site.old=routingExtension (task.extension pinned f.team subtotal old) D origin task.cube.cables task.cube.cells)
    (u : Fin (R+1)) {J bitCount : ℕ} (home : Fin J → Fin task.cube.cells)
    (header : Fin J → BundleHeader) (body factors : Fin J → List CellSparse.Factor)
    (supply wire : ℕ → ℕ) (bank : Fin J → ℕ → Bool)
    (counts : ℕ → Fin task.p.report.gadgets → Fin task.p.report.countWidth → Bool)
    {regs : Bank w} {before : Memory w}
    (owned : Returns (TeamRows.ownedGroups task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) pub mac regs before) :
    let table := bases origin task.cube.cables task.cube.cells J
    let ctl := controlsBase origin task.cube.cables task.cube.cells J ports
    let openInputs := task.openInputs u.val frame table.ends ctl table.livePairs ports J bitCount home header
    site.control=ctl →
    FrozenControlEntry task openInputs frame (pub 0).val ctl table.ends w (fun c => supply c.val)
      entry(site) (readings owned.val.2.2) →
    task.OpenRoom frame table.ends ctl table.livePairs ports J (2^bitCount) w →
    (∀ c : Fin task.cube.cells,
      prior(site) (table.ends+2*task.cube.cables+c.val)=supply c.val ∧
        prior(site) (table.livePairs+2*ports+c.val)=wire c.val) →
    SignedTaskArena.SingleOpenedReport task u frame origin ports home header body factors
      (routedOwnerWord task.cube owners label q) supply wire w := by
  intro table ctl openInputs controlBase control room widths
  have recovered := site.returned_route_entry task raw recv amount label q matched old origin
    task.cube.cables task.cube.cells pinned subtotal signed
  have native : NativeEntry task.cube frame ctl (decl).1 R input(site) prior(site) entry(site) :=
    controlBase ▸ recovered.1
  exact ⟨bitCount,input(site),prior(site),entry(site),readings owned.val.2.2,(decl).1,bank,counts,native,
    ⟨control.retained.primary,fun i hi s₁ s₂ => (control.retained.lower i hi s₁ s₂).trans (native.low i hi),
      control.retained.tables⟩,control.placement,room,recovered.2,widths⟩

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.SignedTaskArena

open Packing Packing.BottomReports DiagonalTallyCellReports

variable {t : Layout} {R J frame origin ports w : ℕ} {u : Fin (R+1)}
    {home : Fin J → Fin t.cube.cells} {header : Fin J → BundleHeader}
    {body factors : Fin J → List CellSparse.Factor} {who supply wire : ℕ → ℕ}

/-- The native report reads only original finite cell numbers. It can be
stated with the selected source's owner function whenever those words
agree on that finite interval. -/
def SingleOpenedReport.reowner
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) :
    SingleOpenedReport t u frame origin ports home header body factors next supply wire w :=
  { o with selected := fun c => (o.selected c).trans (agree c) }

/-- Reindexing the source owner preserves the visited rows, including
the sampled header counts and each bundle's original physical slots. -/
theorem SingleOpenedReport.reowner_cells
    (o : SingleOpenedReport t u frame origin ports home header body factors who supply wire w) (next : ℕ → ℕ)
    (agree : ∀ c : Fin t.cube.cells, who c.val=next c.val) : (o.reowner next agree).cells=o.cells := rfl

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarResidentRoutingHeader

/-! # The six installed routing words in the original candidate geometry return -/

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

attribute [local irreducible] Nat.clog UniversalMachine.programPrefix logWidth prefixCapacity
  FieldProcessor.freeWidth Fintype.equivFin
set_option maxRecDepth 8000
set_option maxHeartbeats 4500000
set_option synthInstance.maxSize 4000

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

open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter

attribute [local instance] portFintype

local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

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

local notation3 (prettyPrint := false) "physical₁" => cal.frozenSites grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding

local notation3 (prettyPrint := false) "selectedTask" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "table₁" => (located₁).raw.reserve ceiling₁
local notation "outside₁" => TeamScales.exterior (ξ₁) (r₁) (l+1)
local notation3 (prettyPrint := false) "directory₁" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description
local notation3 (prettyPrint := false) "fresh₁" => (initial₁).next+7*(directory₁).candidates
local notation3 (prettyPrint := false) "origin₁" =>
  Allocation.dest fresh₁ cap₁ (table₁).size (located₁).outputs w₁
local notation3 (prettyPrint := false) "route₁" => routingExtension (signedBudgetWords w₁ outside₁)
  directory₁ origin₁ (selectedTask).cube.cables (selectedTask).cube.cells
local notation3 (prettyPrint := false) "placed₁" u => reader.frozenTaskPlacement selectedTask initial₁ u route₁
local notation3 (prettyPrint := false) "pin₁" u => CubeHeaderInstall.pinFields (placed₁ u).extension
  (Allocation.stop fresh₁ cap₁ (table₁).size (located₁).outputs w₁ w₁) (selectedTask).cube.header.d
  ((selectedTask).cube.n+1) ((selectedTask).cube.h*(selectedTask).cube.b) (selectedTask).cube.header.blocks cap₁
  (BorderVNP.Cube.Physical.declarationCap (selectedTask).cube.n (selectedTask).cube.header.d
    (selectedTask).cube.header.blocks (selectedTask).cube.b (selectedTask).cube.h (selectedTask).cube.s)
local notation3 (prettyPrint := false) "stripe₁" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount cap₁ (table₁).size (located₁).outputs w₁*w₁) r₁
local notation3 (prettyPrint := false) "fields₁" u => Allocation.fields (pin₁ u) fresh₁ cap₁ (table₁).size
  (located₁).outputs w₁ ((initial₁).literal/4) stripe₁
local notation3 (prettyPrint := false) "packet₁" u => reader.packetAt (ReaderPlacement.inArena initial₁
  (placed₁ u).valuation (placed₁ u).entry (placed₁ u).totals (fields₁ u))

open CellMacro.Generator RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁) (fun _ _ => 0) (fun _ _ => 0)
  (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "board₁" => Fintype.card (Board.Physical (pairedTableParameters (l+1) (size₁))
  (budget₁+6) w₁ (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
local notation3 (prettyPrint := false) "guessBoard" => Fintype.card (Guess (Fin (pairedTableParameters (l+1) (size₁)))
  reader.gridRank (Nat.clog 2 common.p+1) (Nat.clog 2 common.p))
local notation3 (prettyPrint := false) "ordinary₁" => SignedTaskArena.withOrdinary blank₁ (fun _ => selectedTask) initial₁
  (fun _ => origin₁) (fun _ => 0) (fun _ => board₁) (fun _ => guessBoard) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)

open Packing.RoutingOutputs


/-- Every attained profile return, before private placement, has the six
routing words of the actual calendar and the pointer to its 37 controls.
The positive pin may be arbitrary. -/
theorem SignedCalendarAt.frozenResidence_routingHeader
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1)) (u : Fin (R₁+1))
    {copy : BroadcastFrame} {advice : AdviceLayout} {headerBits : List Bool}
    {mac : TeamOpcode.Macros w₁ 8} {reg : Bank w₁} {before after : Memory w₁}
    {size : ℕ} {g : Fin size → Bool}
    {fields : Pins.ProcessorFields ((initial₁).operands u ad₁ (packet₁ u)).layout}
    (held : BootResidence (F:=fields) initial₁ u ad₁ (packet₁ u) copy advice
      ((physical₁).publicWords u) mac headerBits before reg g after) :
    let t := selectedTask
    let a := initial₁
    let origin := origin₁
    let d := dir₁
    Header a.frame origin t.cube.cables t.cube.cells d.entries (readings after) ∧
      readings after (a.frame+92)=controlsBase origin t.cube.cables t.cube.cells d.entries (d.teams*d.sites) := by
  intro t a origin d
  have bounds := cal.frozenPublicationRoom grid qpos position chart reader chargeFit routing
  obtain ⟨pubEq,installed,fits⟩ := cal.frozenSites_publication_operands grid qpos position chart reader chargeFit u bounds.1
  rw [pubEq] at held
  obtain ⟨_,z,saved,_,boot,resident⟩ := held
  let raw := SignedTaskArena.rawAddress a t.cube.header.profile t.cube.n t.cube.header.d t.cube.header.cap
  have packed := installed.trans (signedProfileExtension_geometry t (signedBudgetWords w₁ outside₁) directory₁
    origin t.cube.cables t.cube.cells raw u.val w₁ fresh₁ cap₁ (table₁).size (located₁).outputs w₁ (a.literal/4) stripe₁)
  have dirs : directory₁=d := (cal.frozenSourceRoom grid qpos position chart reader chargeFit).1
  have ctl : controlsBase origin t.cube.cables t.cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)<2^w₁ := by
    rw [dirs]
    exact (Nat.le_add_right _ 8).trans_lt bounds.2.2.2.2.2.1
  have kept := routing_header a u ad₁ (packet₁ u) (withDemandBase (t.routeBank a.frame ((ordinary₁).publicWords u)) a.next)
    _ origin t.cube.cables t.cube.cells (directory₁).entries ((directory₁).teams*(directory₁).sites)
    cap₁ (table₁).size (located₁).outputs w₁ (a.literal/4) stripe₁ (Pins.extendGuess g) fits ctl packed boot resident
  exact (congrArg (fun directory : Directory.Layout =>
    Header a.frame origin t.cube.cables t.cube.cells directory.entries (readings after) ∧
      readings after (a.frame+92)=controlsBase origin t.cube.cables t.cube.cells directory.entries
        (directory.teams*directory.sites)) dirs).mp ⟨kept.header,kept.control⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalAdmittedObservation

/-! # The full original writer and its observed ownership scan -/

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


variable {G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S rawPin profile claim}
variable {allowed : RawBroadcast ar → Prop} {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}

/-- The complete writer, including its stored row and substitution array,
on the original preparation inverse of the admitted frames. -/
theorem AdmittedPinnedFrames.originalObservation
    (candidates : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth
      id owners S rawPin profile claim allowed template count)
    (checked : ∀ c, runs(c) → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (q : {v : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let E := candidates.preparations G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners
      S rawPin profile claim allowed template count checked honest
    let full := E.symm ⟨q,reports⟩
    let c := routeBroadcast ar owners q.val
    let f := candidates.frame c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let selected : Matching ar owners (decodedBroadcast ar c.val) raw.val :=
      ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    f.OwnedRouteOn fixed id owners template count raw selected
      (pinnedOwnedHistory G args live L fixed hw size base fit ar width U ib hb sb pinWidth id rawPin profile claim
        full) :=
  routedPinnedPreparations_observed G args live L fixed hw size base fit ar width U ib hb sb pinWidth
    id owners S rawPin profile claim candidates.wire candidates.extent allowed checked honest candidates.frame
    candidates.builder candidates.source template count candidates.observed q reports

end TeamContraction

end BorderVNP
end Computability
end OAI

end
