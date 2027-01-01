module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0569B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0570
public import OAI.Computability.BorderVNP.PlaneProof.S0478B
public import OAI.Computability.BorderVNP.PlaneProof.S0529B
public import OAI.Computability.BorderVNP.PlaneProof.S0565

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedPrefixOwner

/-! # The complete sparse owner table on the original native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch FiniteEvaluator DiagonalTallyCellReports SignedPrep TeamContraction
open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {qin qgu qg team offsets ctl live ports bundles bound : ℕ} {Site : Type}
    (home : Fin bundles → Fin a.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "V" => visits id U p
local notation3 (prettyPrint := false) "s" => (V).reports.val.2.1
local notation3 (prettyPrint := false) "m" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "mem" => readings m
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head mem
local notation3 (prettyPrint := false) "R" => a.controlRows team head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments

/-- Keep the real sparse task source fixed while transporting all its owners through the native
argument return of this very prefix. -/
theorem ownerTable_at_prefix {who : Fin a.cube.cells → Fin (T+1)} (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^bound) w)
    (position : OpenSuffix.Placement (a.openInputs team head offsets ctl live ports bundles bound home headers)
      a.cube a.before head (readings (V).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team head offsets ctl live ports bundles bound home headers) head
      (readings (V).owned.val.2.2) w)
    {description : ℕ} (seed : PreparedReportInput pub (V).controls.val.2.2 cs cursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs cursor)
    {fit : (f).Fits w mem} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f m fit cells) (ptr : mem (head+92)=ctl) (banked : e.output=(parts).1.val.2.2)
    (placed : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (native : SparseSource id U p) (produced : ProducedRoster a (R) (readings e.output) placed geom extra native.source)
    (source : ∀ c : Fin a.cube.cells, readings (V).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val) :
    OwnerTable pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) := by
  have table := (V).ownerTable_after_emission a home headers who axis room position ready seed alloc e ptr source
    placed geom extra banked native.source produced
  simpa only [visits,Equiv.apply_symm_apply] using table

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedDeliveryGeometry

/-! # The four original reported delivery fields on arbitrarily submitted signed prefixes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP BurstRAM TeamContraction ProcessorSlots FiniteEvaluator BorderVNP.Cube Physical
open PackedHistoryCircuit Packing Packing.RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew.Fragments DiagonalTallyCellReports CompactMachine SignedTaskArena Tally

variable {R w n : ℕ} (a : SignedTaskArena.Layout) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (u : Fin (R+1)) (p : (U u).Prefix a.id)
local notation3 (prettyPrint := false) "V" => visits a.id U p
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => ((U u).pub 0).val
local notation3 (prettyPrint := false) "out" => readings (V).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame head out

variable {D sites ports axes k digits : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (net : Network D P bits) (cell : net.Site → Fin a.cube.cells) (aux : net.Site → ℕ)
    (siteID : net.Site ↪ Fin sites) (edgeID : net.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin ports)
    (fields : Fields sites a.cube.cables ports a.cube.cells axes k digits σ) (x : σ → Bool)
    (dir : Directory.Layout) (origin base gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "sourcePairs" => Directory.ISA.placement (readings placed)
    (bases origin a.cube.cables a.cube.cells dir.entries).privatePairs
local notation3 (prettyPrint := false) "livePairs" => Directory.ISA.placement (readings placed)
    (bases origin a.cube.cables a.cube.cells dir.entries).livePairs
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed head base (dir.directory sourcePairs livePairs))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- Read the actual sparse submission’s cable model, literal directory list,
original arrival coordinates and the destination of each supplied bundle. The private and live pointers are always those
published on this very team's own placement result. -/
theorem returned_issued_delivery
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir sourcePairs livePairs pins pub placed base atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    (original : Fin dir.entries ↪ net.Site) (livePorts : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (portWidth : ∀ i, bits (livePorts i)=dir.block)
    (rep : Represents net cell aux siteID edgeID portID fields x) (ids : ∀ c, (fields.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net cell c+siteSize net cell c aux+suppliedSize net cell c<2^digits)
    (image : Image fields (siteID ∘ original) (portID ∘ livePorts ∘ finProdFinEquiv.symm) x origin (readings profile))
    (slots : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (room : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Fits w (readings profile))
    (header : Header head origin a.cube.cables a.cube.cells dir.entries (readings profile))
    (reserved : base+7*dir.candidates ≤ origin) (low : origin+5*a.cube.cables ≤ a.cube.header.header)
    (originFit : origin<2^w)
    {before : ℕ → ℕ} (keep : CubeAllocation.HostRetention a.cube head published before (readings (V).owned.val.2.2))
    {offsets ctl live portsCount bundles b : ℕ} (home : Fin bundles → Fin a.cube.cells)
    (payload : Fin bundles → BottomReports.BundleHeader)
    (ready : OpenSuffix.Ready (a.openInputs u.val head offsets ctl live portsCount bundles b home payload) head
      (readings (V).owned.val.2.2) w)
    (openPlace : OpenSuffix.Placement (a.openInputs u.val head offsets ctl live portsCount bundles b home payload)
      a.cube a.before head (readings (V).owned.val.2.2))
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ} (axis : Fin (a.cube.n+1))
    (seed : PreparedReportInput pub (V).controls.val.2.2 cs q description)
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {bundles₀ : ℕ} (entry : Fin bundles₀ ↪ Fin dir.entries) (arrives : Fin bundles₀ → Fin a.cube.cells)
    (atDestination : ∀ j, cell (original (entry j))=arrives j) :
    let rows := NativeDemands.rows net cell edgeID portID dir original livePorts gap
    let receiver := NativeDemands.receiver net cell edgeID portID dir original livePorts gap bounds
    CableRows net cell edgeID portID (fr).host out ∧
      (List.range (fr).count).map ((fr).row out)=dir.directory sourcePairs livePairs ∧
      ∃ _ : Directory.RowLocations (dir.directory sourcePairs livePairs) Fin.val receiver (fun i : Fin rows.length => rows[i.val].width),
      ∀ j, (sourcePairs (entry j).val).1=(arrives j).val := by
  intro rows receiver
  obtain ⟨cables,rawRows⟩ := returned_raw_delivery a U u p net cell aux siteID edgeID portID fields x dir
    sourcePairs livePairs origin base gap profile placed writer wordTeams wordProcs wordFields wordLiteral wordCells
    wordStride rep ids fieldFit image slots header reserved low originFit keep home payload ready openPlace axis seed allocation
  have locations := NativeDemands.publishedRowLocations net cell edgeID portID dir original livePorts gap aux siteID
    fields x head origin (readings profile) (readings placed) rep ids fieldFit portWidth image slots room bounds
  refine ⟨cables,rawRows,locations,fun j => ?_⟩
  have pos := NativeDemands.publishedPrivatePlacement net cell edgeID portID dir original livePorts gap aux siteID
    fields x head origin (readings profile) (readings placed) rep ids fieldFit portWidth image slots room (entry j)
  exact (congrArg Prod.fst pos).trans (congrArg Fin.val (atDestination j))

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarPrivateFunding

/-! # Private source bounds on the selected signed calendar -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe u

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
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
local notation3 (prettyPrint := false) "arena" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "directory" => freeDirectory R₁ r₁ (initial₁).literal ℓ₁ tiles
  (GridHosts.inputBlockWidth r₁ (l+1) axes d₁) J₁ description

/-- The retained packet, scalar codes and sparse interpreter all use the actual
calendar's widths and original frozen arena. -/
theorem SignedCalendarAt.frozenPrivateFunding (funding : FrozenPrivateFundingAt cube b header (l+1)) :
    FrozenIntervalBudget S (l+1) r₁ d₁ T₁ copies₁ header ℓ₁ w₁ (E+2) (arena).p ∧
    (∀ z : paid.Entry, cube.scalarNumber paid (.inl z) ≤ (arena).p.report.gadgets-1) ∧
    (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
      cube.cubeID paid z ≤ (arena).p.report.gadgets-1) ∧
    SparseExterior.PrivateCallsAt 3076 (tableLimit paid) (breadth+10) (sourcePower+1)
      (16*(paid.count+1)) 1 (E+2) (l+1) r₁ ∧
    ((arena).p.report.gadgets-1).size+1 ≤ breadth*(logWidth r₁ (l+1)+1)^sourcePower ∧
    0 < w₁ ∧ w₁ ≤ l+1 ∧
    SignedTaskArena.scratchWindow (l+1) ≤ (arena).p.scratchStride ∧
    SignedTaskArena.burstWindow (l+1) ≤ (arena).p.burstStride := by
  obtain ⟨budget,scalar,table⟩ := funding.2 l size₁ initial₁ directory cap₁ ceiling₁
    (located₁).outputs w₁ (located₁).directories
  rw [grid.link_eq] at budget
  have fifth : TeamScales.width (l+1) (1/5) ≤ l+1 := by
    apply Nat.floor_le_of_le
    have size : 1 ≤ ((l+1 : ℕ):ℝ) := by exact_mod_cast Nat.succ_pos l
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le size (by norm_num : (1:ℝ)/5 ≤ 1)
  exact ⟨budget,scalar,table,cal.sparse,cal.sourceDigits,budget.scale.publicWord,
    budget.scale.wordFit.trans fifth,le_rfl,le_rfl⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
