module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0635
public import OAI.Computability.BorderVNP.PlaneProof.S0564
public import OAI.Computability.BorderVNP.PlaneProof.S0635B
public import OAI.Computability.BorderVNP.PlaneProof.S0628
public import OAI.Computability.BorderVNP.PlaneProof.S0494B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredReportGeometry

/-! # Network rows at the registered candidate's actual signed report return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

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
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


open Diagonal.ExternalSew.Fragments

/-- Read the original cable rows, supplied widths and assigned bank pointers
through the candidate's actual directory publication and native report. -/
theorem ReturnedCandidateReports.registeredReportGeometry
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val)
    (located : origin u=Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    {suffix : ℕ} (complete : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries
      (d.teams*d.sites) 37 suffix ≤ (site u).outputs)
    (caps : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (words : SignedTaskArena.ReportWords t (core 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) (readings mp) true) :
    CableRows N cell edgeID portID (sc).host (readings mp) ∧
      (∀ c : Fin t.cube.cells, readings mp ((sc).supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, readings mp ((sc).host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have entryInput := v.input
  rw [actual.literal u] at entryInput
  have entry := v.receipt.native_entry t v.placement (f u) (actual.old u) (origin u) t.cube.cables t.cube.cells
    actual.pin actual.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad
    raw v.actual entryInput
  have opened := actual.opened.2 u
  have frameEq : base(u)=(core 0).val := opened.frame.symm.trans pubAt
  rw [←frameEq] at words ⊢
  let initial := readings v.published.val.2.2
  have kept : CubeAllocation.HostRetention t.cube (base(u)) initial (readings v.receipt.history.dataInput)
      (readings (out u)) := ⟨opened.retained.primary,fun j hj h₀ h₁ =>
        (opened.retained.lower j hj h₀ h₁).trans (entry.low j hj),opened.retained.tables⟩
  have publication : readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))=initial := by
    dsimp only [initial]
    rw [v.actual]
  have retained : SignedTaskArena.ReportWords t (base(u))
      (readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp)))
      (readings v.receipt.history.dataInput) (readings mp) true := by
    rw [publication]
    exact words
  have header := published_routing_header pp lp (actual.place u) caps (actual.low u) (actual.reserve u)
  have hostPtr := (kept.open_frame 72 (by decide)).symm.trans opened.placement.pointer
  have stop : origin u+5*t.cube.cables+t.cube.cells≤t.cube.header.header := by
    have cap := congrArg (fun h => h.header) v.input.geometry
    change t.cube.header.header=Allocation.stop v.fresh v.profile.length v.gates v.outputs v.width w at cap
    rw [cap,located]
    dsimp only [v,Allocation.stop,Allocation.packed,Allocation.dense]
    dsimp only [TerminalCells.signedGridOutputCount,Packing.RoutingOutputs.count] at complete
    omega
  obtain ⟨_,_,assigned⟩ := entry.image
  exact retained.returnedGeometry t N cell (fun z => Site.size (state z)) siteID edgeID portID F d pp lp
    (actual.net u) actual.codes actual.widths (actual.image u) (actual.place u) (actual.low u)
    (actual.reserve u) stop header (by rw [publication]; exact hostPtr) assigned

/-- Specialize the registered writer's report-word receipt to the two opening
conditions on this candidate, at its original prefix and physical publication. -/
theorem ReturnedCandidateReports.registeredReportWordsAt
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val)
    (owned : out u=(V).owned.val.2.2)
    {middle : Memory w} {initial baseAddress : ℕ} {rows : List Packing.Directory.Row}
    (head : (core 0).val=initial)
    (onSite : (site u).published.val.2.2=Packing.Directory.ISA.publish middle initial baseAddress rows)
    (read : OpenSuffix.Ready (t.openInputs u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs
        (d.teams*d.sites) d.entries b host hdr) (core 0).val (readings (V).owned.val.2.2) w →
      OpenSuffix.Placement (t.openInputs u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs
        (d.teams*d.sites) d.entries b host hdr) t.cube t.before (core 0).val (readings (V).owned.val.2.2) →
      SignedTaskArena.ReportWords t (core 0).val
        (readings (Packing.Directory.ISA.publish middle (core 0).val baseAddress rows))
        (readings (site u).receipt.history.dataInput) (readings mp) true) :
    SignedTaskArena.ReportWords t (core 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) (readings mp) true := by
  have opened := actual.opened.2 u
  rw [pubAt,owned] at opened
  have onPrefix := onSite.trans (congrArg (fun frame => Packing.Directory.ISA.publish middle frame baseAddress rows) head.symm)
  apply (congrArg (fun memory : Memory w => SignedTaskArena.ReportWords t (core 0).val (readings memory)
    (readings (site u).receipt.history.dataInput) (readings mp) true) onPrefix).mpr
  exact read (by simpa only [opened.frame] using opened.ready)
    (by simpa only [opened.frame] using opened.placement)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarFundedGreedyCoordinates

/-! # The registered greedy owner on the funded writer's cable indices -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

private theorem atFundedOwner {D C ne ne' np n d blocks K h R b s : ℕ}
    {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits} {cell : N.Site → Fin C}
    {edge : N.Edge ↪ Fin ne} {port : P ↪ Fin np} {dir : Directory.Layout}
    {old : Fin dir.entries ↪ N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P}
    {gap : ℕ} {bounds : dir.DestinationBounds}
    {label plannerLabel : Fin C → Label (n+1) d}
    {recv : Fin (rows N cell edge port dir old live gap).length → Fin C}
    {width : Fin (rows N cell edge port dir old live gap).length → ℕ}
    {owner : (Packet n d blocks → Selector n K h) → Fin d → Fin (R+1)}
    (he : ne=ne')
    (prior : owner = greedyOwner R b s plannerLabel recv width)
    (coordinates : label=plannerLabel ∧ receiver N cell edge port dir old live gap bounds=recv ∧
      (fun i : Fin (rows N cell edge port dir old live gap).length => (rows N cell edge port dir old live gap)[i.val].width)=width) :
    let funded := edge.trans (finCongr he).toEmbedding
    owner = greedyOwner R b s label (receiver N cell funded port dir old live gap bounds)
      (fun i : Fin (rows N cell funded port dir old live gap).length => (rows N cell funded port dir old live gap)[i.val].width) := by
  rcases coordinates with ⟨rfl,rfl,rfl⟩
  exact prior.trans (greedyOwner_cast_cables N cell edge he port dir old live gap bounds R b s label).symm

end Packing.RoutingOutputs.NativeDemands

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

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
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
local notation3 (prettyPrint := false) "number₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "matrices" => (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F
local notation3 (prettyPrint := false) "leafAt(" vs ")" => (plan₁).frozenLeaf tape₁ order₁ position W₁ tag₁ sites₁ edges₁ ports₁ vs x₁
local notation3 (prettyPrint := false) "histAt(" vs ")" => (packHistory (leafAt(vs)) (plan₁).compiled.machine.epoch T₁).Index

private def ownerStatement {p : Prop} (proof : p) : PSigma fun p : Prop => p := ⟨p,proof⟩

set_option cleanup.letToHave false in
set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
private noncomputable def fundedGreedy (values : matrices) (hist : histAt(values)) :
    PSigma fun p : Prop => p :=
  let count := cal.frozenFundedCableCount grid qpos position chart reader chargeFit values hist
  let prior := cal.frozenSites_plannerMeanOwner grid qpos position chart reader chargeFit values hist
  let coords := cal.frozenPlannerReportCoordinates grid qpos position chart reader chargeFit values hist
  ownerStatement <| RoutingOutputs.NativeDemands.atFundedOwner count prior coords

/-- The registered owner uses the original packet label and the native
receiver and incoming width from the funded writer's casted cable table. -/
theorem SignedCalendarAt.frozenFundedGreedyCoordinates (values : matrices) (hist : histAt(values)) :
    (fundedGreedy cal grid qpos position chart reader chargeFit values hist).1 :=
  (fundedGreedy cal grid qpos position chart reader chargeFit values hist).2

end Diagonal

end BorderVNP
end Computability
end OAI

end
