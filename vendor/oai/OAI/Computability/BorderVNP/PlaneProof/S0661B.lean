module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0652B
public import OAI.Computability.BorderVNP.PlaneProof.S0607
public import OAI.Computability.BorderVNP.PlaneProof.S0653
public import OAI.Computability.BorderVNP.PlaneProof.S0600B
public import OAI.Computability.BorderVNP.PlaneProof.S0653B
public import OAI.Computability.BorderVNP.PlaneProof.S0654
public import OAI.Computability.BorderVNP.PlaneProof.S0645

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalPrefixRuns

/-! # Original prefix runs on the actual booted frozen-calendar column -/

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


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header

/-- Retain the inferred type of the full source run together with its value.
The public team may later have a dependent continuation type. -/
private noncomputable def preparedRun
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {X₀ : Type} (teams : X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : ∀ x u, ((teams x u).pub 0).val = (initial₁).frame) :
    (A : Type 1) × A :=
  let run := cal.issuedOriginalPrefixRunsOnTeams grid qpos position chart reader chargeFit values teams stable
  ⟨_, run⟩

private noncomputable def originalTeamRunRequest
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    {Next X₀ : Type} (teams : Next → X₀ → Fin (R₁+1) →
      PositiveTeam (cube.cubeID paid) SparseExterior.driver (l+1) w₁)
    (stable : PositiveTeam.HasPublicFrame teams (initial₁).frame) :
    (next : Next) → (preparedRun cal grid qpos position chart reader chargeFit values
      (teams next) (stable next)).1 :=
  fun next => (preparedRun cal grid qpos position chart reader chargeFit values
    (teams next) (stable next)).2

set_option cleanup.letToHave false in
/-- The local report runs use exactly the public words of the chosen frozen
boot. The private run, ordered ownership and original route are those of the
given prepared source on that boot. -/
noncomputable def SignedCalendarAt.issuedOriginalPrefixRuns
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :=
  let teams := cal.frozenPrefixTeams grid qpos position chart reader chargeFit j
  let stable := cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j
  originalTeamRunRequest cal grid qpos position chart reader chargeFit values teams stable

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarSubstantiatedRuns

/-! # The original guarded completion on the selected calendar column -/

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
local notation "copies₁" => TeamScales.width (l+1) scales.α

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "columns" => (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F

set_option cleanup.letToHave false in
private noncomputable def originalCalendarCompletions
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) : (statement : Prop) ×' statement :=
  let result := fun next =>
    cal.frozenSubstantiatedOfTeams grid qpos position chart reader chargeFit values _
      (cal.frozenPrefixTeams grid qpos position chart reader chargeFit j next)
      (cal.frozenPrefixTeams_frame grid qpos position chart reader chargeFit j next)
  ⟨_,result⟩

/-- On each guarded source from the actual issued producer, the original
per-team rows, preservation of every protected operand, and full original
column sum all belong to the same completion of the installed candidate. -/
theorem SignedCalendarAt.frozenSubstantiatedOfOriginalRuns
    (values : columns)
    (j : Index (Fin (Module.finrank (ZMod common.p) chart.E)) (Fin (pairedTableParameters (l+1) size₁))
      (chart.pinRadius (R₁+1) r₁)) :
    (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).1 :=
  (originalCalendarCompletions cal grid qpos position chart reader chargeFit values j).2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalWriterPostRequest

/-! # Fixed physical operands for each issued post-call proof -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500


/-- Fixed operands of the native post-call proof at one original prefix. -/
structure WriterPostRequest where
  /-- Directory of the published private and live tasks. -/
  directory : Packing.Directory.Layout
  /-- Base address of the routing end offsets. -/
  offsets : ℕ
  /-- First word of the 37 routing controls. -/
  control : ℕ
  /-- Address of the live-pair directory. -/
  liveStart : ℕ
  /-- Number of live ports represented by the directory. -/
  portCount : ℕ
  /-- Exterior budget stored in the packet. -/
  limit : ℕ
  /-- Time reserved for the argument preparation and private calls. -/
  budget : ℕ
  /-- Physical boot arena on this prefix. -/
  startup : StartupArena
  /-- Bit capacity of the compiled profile. -/
  reserve : ℕ
  /-- Number of cube axis labels encoded in the positive header. -/
  axes : ℕ
  /-- Number of symbols in the outer alphabet. -/
  groups : ℕ
  /-- Bound on the declaration slots of the positive header. -/
  cap : ℕ
  /-- Number of physical reader input bits. -/
  query : ℕ
  /-- Number of available reader guesses. -/
  guesses : ℕ
  /-- Number of gates in the chosen reader. -/
  gates : ℕ
  /-- Number of bits encoding the original pin index. -/
  indexWidth : ℕ
  /-- Number of parameters of the paired table. -/
  parameters : ℕ
  /-- Number of scalar identifiers in the coefficient reader. -/
  scalars : ℕ
  /-- Selected batch size. -/
  batch : ℕ
  /-- Length at which the schedule is evaluated. -/
  length : ℕ
  /-- Logarithmic exponent of the local-work bound. -/
  logPower : ℕ
  /-- Charge of the chosen reader program. -/
  readerTicks : ℕ
  /-- Exponent of the public-work schedule. -/
  alpha : ℝ
  /-- Exterior exponent used in the local-work bound. -/
  exponent : ℝ
  /-- First sort depth of the installed geometry directory. -/
  wp : ℕ
  /-- Second sort depth of the installed geometry directory. -/
  wd : ℕ
  /-- Number of digits allocated for a local packet count. -/
  privateSize : ℕ
  /-- Positive fields decoded from this prefix. -/
  fields : PositiveFields reserve axes groups cap a.cube.teams a.dim w
  /-- The startup frame is the one given by the actual team public bank. -/
  head : frame=startup.frame
  /-- The installed widths and windows fit the task and support both final charges. -/
  feasible : a.DeployedFeasiblePost startup directory control reserve axes groups cap w query guesses gates indexWidth
    batch wp wd privateSize limit ⌈publicWork (a.cube.n+1) alpha batch length (teams+1)⌉₊
    ⌈localWork (a.cube.n+1) logPower alpha exponent batch length (teams+1)⌉₊ readerTicks (teams+1) parameters scalars
  /-- Start of the routing output. -/
  destination : ℕ
  /-- The writer restores the protected banks on this actual prefix. -/
  readback : BootedPinStart.PublishedSourceReadback a nodes active agent startup fields destination
    (6+3*gates+query) indexWidth
  /-- Team slot in the startup arena. -/
  team : Fin startup.teams
  /-- Offset used to locate the advice in the team public bank. -/
  slot : ℕ
  /-- Reference packet actually installed at this team. -/
  packet : ReferencePacket w pinBits
  /-- Frame used to broadcast the reference data. -/
  copy : BroadcastFrame
  /-- Layout used to read this team’s advice. -/
  advice : AdviceLayout
  /-- The reference packet uses the pin layout of the chosen wiring. -/
  layout : (startup.operands team slot packet).layout = G.pinLayout agent (args agent).ibase (args agent).hbase (args agent).starbase
  /-- Spacing reserved between private demands. -/
  gap : ℕ
  /-- Executable budget words preceding the signed profile. -/
  base : Fin 81 → Word w
  /-- Origin stored in the signed packet. -/
  packetOrigin : ℕ
  /-- Number of physical cable positions in the extension. -/
  cables : ℕ
  /-- Number of physical cells in the extension. -/
  cells : ℕ
  /-- Address of the raw tally. -/
  rawBase : ℕ
  /-- This team’s physical ordinal. -/
  who : ℕ
  /-- Width of a subtotal word. -/
  subtotal : ℕ
  /-- Beginning of the native allocation area. -/
  fresh : ℕ
  /-- Number of available allocation slots. -/
  areaSlots : ℕ
  /-- Size of the installed geometry gate table. -/
  gateCount : ℕ
  /-- Number of output words in the located geometry table. -/
  outputs : ℕ
  /-- Physical word width recorded in the extension. -/
  width : ℕ
  /-- Offset used to stripe the literal data. -/
  off : ℕ
  /-- Width of an installed literal stripe. -/
  stripe : ℕ
  /-- The installed packet extension is the signed geometry and budget literal. -/
  literal : packet.extension=signedProfileExtension a base directory packetOrigin cables cells rawBase who subtotal
    fresh areaSlots gateCount outputs width off stripe

variable {a nodes active agent}
set_option quotPrecheck false
local notation3 (prettyPrint := false) "writer(" p ")" =>
  @obtained_writer_post (a:=a) (nodes:=nodes) (active:=active) (agent:=agent)
    (ext:=ext) (fields:=(p).fields) (headEq:=(p).head) (read:=(p).readback) (demand:=0)
    (sf:=(p).feasible) (index₀:=(p).team) (slot:=(p).slot) (reference:=(p).packet) (copy:=(p).copy)
    (advice:=(p).advice) (copyHeader:=(p).fields.bits) (sameLayout:=(p).layout) (literal:=(p).literal)
    (dir:=(p).directory) (offsets:=(p).offsets) (ctl:=(p).control) (live:=(p).liveStart)
    (ports:=(p).portCount) (X:=(p).limit) (budget:=(p).budget) (startup:=(p).startup)
    (reserve:=(p).reserve) (axes:=(p).axes) (groups:=(p).groups) (cap:=(p).cap) (query:=(p).query)
    (guesses:=(p).guesses) (gates:=(p).gates) (indexWidth:=(p).indexWidth) (parameters:=(p).parameters) (scalars:=(p).scalars)
    (batch:=(p).batch) (length:=(p).length) (logPower:=(p).logPower) (readerTicks:=(p).readerTicks) (α:=(p).alpha) (ξ:=(p).exponent)
    (wp:=(p).wp) (wd:=(p).wd) (B:=(p).privateSize)
    (dest:=(p).destination) (gap:=(p).gap) (base:=(p).base) (packetOrigin:=(p).packetOrigin) (cables:=(p).cables)
    (cellCount:=(p).cells) (rawBase:=(p).rawBase) (who:=(p).who) (subtotal:=(p).subtotal) (fresh:=(p).fresh)
    (areaSlots:=(p).areaSlots) (gateCount:=(p).gateCount) (outputs:=(p).outputs) (width:=(p).width)
    (off:=(p).off) (ell:=(p).stripe)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- The remaining evidence is the native writer, report and call data on this same prefix. -/
def WriterPostRequest.Port (q : WriterPostRequest a nodes active agent) : Prop := type_of% writer(q)

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2000000 in
/-- Eliminate the native residual evidence once on the abstract prefix. -/
theorem WriterPostRequest.run (q : WriterPostRequest a nodes active agent) : q.Port := writer(q)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedLookupSiteSelection

/-! # A single lookup publication for each member of the admitted broadcast family -/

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
local notation3 (prettyPrint := false) "PF(" c "," wire "," same ")" =>
  pinnedBroadcastFrame G args live L fixed hw size base fit ar width U ib hb sb pinWidth rawPin profile claim c wire same
variable (allowed : RawBroadcast ar → Prop) (template : DiagonalTallyPacketEmit.Frame) (entries : ℕ)

set_option maxRecDepth 7000
set_option maxHeartbeats 1200000

/-- Select lookup publications over all admitted raw broadcasts. Each source
readback and unscreened report cut uses the actual builder on the same
chosen wire, and the typed publication keeps the corresponding site family. -/
theorem admittedPinnedFrames_with_publications
    (Publication : ∀ (c : CheckedBroadcast ar) (_ : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header), PF(c.val,wire,same) → Type*)
    (K : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val) (wire : WireLayout (R+1) r link)
      (same : wire.header=L.header) (F : PF(c.val,wire,same)), F.Builders fixed id owners →
        Publication c ok wire same F → Prop)
    (real : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
      ∃ (wire : WireLayout (R+1) r link) (same : wire.header=L.header) (F : PF(c.val,wire,same))
        (B : F.Builders fixed id owners), F.SourceAgreement fixed S B ∧ F.ObservedBuilders fixed id owners template entries B ∧
          ∃ sites : Publication c ok wire same F, K c ok wire same F B sites) :
    ∃ chosen : AdmittedPinnedFrames G args live L fixed hw size base fit ar width U ib hb sb pinWidth id owners S
      rawPin profile claim allowed template entries,
      ∃ sites : ∀ (c : CheckedBroadcast ar) (ok : allowed c.val), Publication c ok (chosen.wire c.val)
        (chosen.extent c.val) (chosen.frame c ok), ∀ (c : CheckedBroadcast ar) (ok : allowed c.val),
        K c ok (chosen.wire c.val) (chosen.extent c.val) (chosen.frame c ok) (chosen.builder c ok) (sites c ok) ∧
        (chosen.frame c ok).ReportCutsOn fixed S (chosen.builder c ok) (chosen.source c ok) := by
  classical
  let retain c ok wire same F B := ∃ sites : Publication c ok wire same F, K c ok wire same F B sites
  obtain ⟨chosen,valid⟩ := admittedPinnedFrames_with_report_cuts G args live L fixed hw size base fit ar width U ib hb sb
    pinWidth id owners S rawPin profile claim allowed template entries retain real
  exact ⟨chosen,fun c ok => (valid c ok).1.choose,fun c ok => ⟨(valid c ok).1.choose_spec,(valid c ok).2⟩⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRawPublication

/-! # Real signed calendar writers before and after declaration checks -/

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
set_option maxHeartbeats 1900000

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
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose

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
local notation3 (prettyPrint := false) "wired₁" => wiringWith (prog₁) (program₁) physical₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false
local notation3 (prettyPrint := false) "widths₁" => fun i => Fintype.card (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "slots₁" => fun i => Fintype.equivFin (Machine.Guess S (d₁+1)
  (fun _ _ => 60*logWidth (r₁) (l+1)) i)
local notation3 (prettyPrint := false) "fit₁" => (plan₁).profile_order_fits widths₁ slots₁
local notation3 (prettyPrint := false) "seed₁" v => (plan₁).frozenLeaf (tape₁) (order₁) position cal.frozenWitness tag₁
  sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "geoSeed" => ((plan₁).execute (tape₁) (order₁) position Unit).choose
local notation3 (prettyPrint := false) "code₁" v => (plan₁).compiled.machine.nativeCode (seed₁ v) geoSeed x₁ rfl widths₁ slots₁ fit₁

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

local notation3 (prettyPrint := false) "registers₁" => (physical₁).registers
local notation3 (prettyPrint := false) "ad₁" => adviceOffsetWith (prog₁) r₁ 32 64 w₁ (l+1)
local notation3 (prettyPrint := false) "headers₁" => JointHeader.PositiveFields cap₁ (selectedTask).cube.n
  (selectedTask).cube.header.d (selectedTask).cube.header.cap (R₁+1) (selectedTask).dim (b.physical.tally (l+1))
open Packing.CellAddresses Packing.RoutingOutputs Packing.CellAddressPhysical
open ExternalSew.RowTrace ExternalSew.FieldExport GridHosts Packing.DeckGrid
open CellEntries JointHeader Routing

local notation3 (prettyPrint := false) "address₁" => fun u : Fin (R₁+1) => (initial₁).unitAddresses ad₁ (packet₁ u)

open Packing.RoutingOutputs Packing.CellAddresses TeamContraction.JointHeader CompactMachine
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally Cube.LabelIndex

private def joinedWriterEvidence (scan metadata : PSigma (fun claim : Prop => claim)) :
    PLift (scan.1 ∧ metadata.1) :=
  ⟨⟨scan.2,metadata.2⟩⟩

set_option cleanup.letToHave false in
set_option maxHeartbeats 8000000 in
/-- The chronological directory scan of a particular issued pin, retaining
its geometry return, pin spelling, published placement and packet image. -/
noncomputable def SignedCalendarAt.frozenRawWriterAt
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) (u : Fin (R₁+1))
    (node : BootedPinStart SparseExterior.driver wired₁ (physical₁).publicWords registers₁ address₁ pin wire.val u)
    (g : Fin node.start.guessWidth → Bool)
    (proof : cal.PublishedSiteAt grid qpos position chart reader chargeFit values h p pin wire u node g) :=
  joinedWriterEvidence
    (cal.frozenRawWriterScanAt grid qpos position chart reader chargeFit routing values h p pin wire u node g proof)
    (cal.frozenRawWriterMetadata grid qpos position chart reader chargeFit values h p pin wire u node g proof)

set_option cleanup.letToHave false in
set_option maxHeartbeats 10000000 in
/-- The signed calendar's genuine raw directory scan and its physical
packet image on every pin, including declarations outside the cube range. -/
noncomputable def SignedCalendarAt.frozenRawPublication
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle tape₁ axes d₁ order₁ position copies₁).Tables F)
    (h : (packHistory (seed₁ values) (plan₁).compiled.machine.epoch T₁).Index)
    (p : headers₁) (encoded : ((code₁ values) h).val=p.profile)
    (fixed : Routing.Block (R₁+1)) (pin : Fin pins₁ → Bool) (wire : HeaderExterior layout₁ p.bits) :=
  let returned := cal.frozenSites_published_pin grid qpos position chart reader chargeFit routing values h p encoded fixed pin wire
  let chosen := cal.frozenSites_boots grid qpos position chart reader chargeFit fixed
  let nodes := chosen.2.choose pin ⟨wire.val,returned.choose⟩
  fun (u : Fin (R₁+1)) (g : Fin (nodes u).start.guessWidth → Bool) =>
    cal.frozenRawWriterAt grid qpos position chart reader chargeFit routing values h p pin wire u (nodes u) g
      (returned.choose_spec u g)

end Diagonal

end BorderVNP
end Computability
end OAI

end
