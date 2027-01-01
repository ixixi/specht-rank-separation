module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0564
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0517
public import OAI.Computability.BorderVNP.PlaneProof.S0558
public import OAI.Computability.BorderVNP.PlaneProof.S0208
public import OAI.Computability.BorderVNP.PlaneProof.S0564B
public import OAI.Computability.BorderVNP.PlaneProof.S0476

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedRawDelivery

/-! # The same crossing cables and compact directory on the original team's arbitrary report -/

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
    (dir : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (origin base gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed head base (dir.directory pp lp))
local notation3 (prettyPrint := false) "tables" => bases origin a.cube.cables a.cube.cells dir.entries
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- The actual returned report keeps the source's three cable words, both
endpoint coordinates and all seven words at every occupied directory index.
This applies whether or not the proposed report will pass a private call. -/
theorem returned_raw_delivery
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir pp lp pins pub placed base atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    {original : Fin dir.entries → Fin sites} {incoming : Fin (dir.teams*dir.sites) → Fin ports}
    (rep : Represents net cell aux siteID edgeID portID fields x) (ids : ∀ c, (fields.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net cell c+siteSize net cell c aux+suppliedSize net cell c<2^digits)
    (image : Image fields original incoming x origin (readings profile))
    (slots : (privateLayout head origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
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
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q) :
    CableRows net cell edgeID portID (fr).host out ∧
      (List.range (fr).count).map ((fr).row out)=dir.directory pp lp := by
  have retained := a.signed_report_words home payload (V).controls (V).reports seed keep ready openPlace allocation rfl
  have first := writer.rawStart
  have headerAfter := published_routing_header pp lp slots header first reserved
  have ends := (retained.frame_word 87 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.ends
  have cables := (retained.frame_word 6 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.cables
  have number := (retained.frame_word 7 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)).trans headerAfter.edges
  have count : (dir.directory pp lp).length < 2^w := by
    have le := dir.directory_length_le pp lp
    omega
  have stop : base+7*(dir.directory pp lp).length ≤ a.cube.header.header := by
    simpa only [Nat.mul_comm] using writer.rawEnd
  refine ⟨?_,(retained.returnedRows dir pp lp writer.pointers.1 first stop count
    (FiniteDiagonal.slotted_row_words writer wordTeams wordProcs wordFields wordLiteral wordCells wordStride)).1⟩
  apply CableRows.ofImage net cell edgeID portID _ _ aux siteID fields rep ids fieldFit image cables ends number
  intro z lower upper
  have early := writer.rawStart
  exact (retained.geometry z (by omega) (upper.trans_le low)).trans
    (published_cable_words pp lp slots first reserved z lower upper)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeDispatchReceivingOwners

/-! # Original receiving owners on the actual native sparse emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The first column of the original directory passes through grouping,
report sampling and emission before the sparse tasks are dispatched. -/
theorem Visits.receivingOwners_at_native_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    {R : ℕ} {profile initial written : ℕ → ℕ}
    (entry : NativeEntry a.cube head ctl axis R profile initial written)
    (keep : CubeAllocation.HostRetention a.cube head initial written (readings V.owned.val.2.2)) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val =
      (a.cube.receivingOwner head axis R profile c.val).val := by
  apply V.owners_at_emission a owner header axis room position ready seed alloc e ptr
    (fun j => (a.cube.receivingOwner head axis R profile j).val)
  intro c
  obtain ⟨scheduled,_,image⟩ := entry.image
  have atWord := (image.hostRows c.val c.isLt).1
  have sized := c.isLt
  obtain ⟨_,labels,weights,owners,pair,host,_,_⟩ := a.cube.writer_order
  exact (keep.tables _ (by omega) (by omega)).trans (by simpa only [Nat.mul_comm 2 c.val] using atWord)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarBoxHeaderRoom

/-! # The original signed box length fits its own header -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Cover Epoch Packing Packing.DeckGrid Crossing Branch PackedHistoryCircuit TeamScales GeometryAdviceRate
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube

private theorem description_fits_seed_header {D n r d copies header : ℕ}
    (hn : 1≤n) (hr : 1≤r) (replicated : 0<copies) (wide : 0<header)
    (budget : 1+initialMass (D:=D) n r d copies header ≤ TeamScales.width n (1/2)) :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap) < 2^(header*logWidth r n) := by
  intro axes cap
  let desc := seedDescriptionWidth n r axes d (header*logWidth r n) (BottomGridBank.bodyBudget cap)
  let term := 2*cap+desc+(2*Fintype.card (Direction axes)+1)*seedChannelWidth n r axes d
  have upper := Nat.le_mul_of_pos_left term replicated
  have packet : desc ≤ initialMass (D:=D) n r d copies header := by
    change desc ≤ seedPublicBase (Fintype.card (Direction axes))+12+810487*cap+copies*term
    have inside : desc≤term := by dsimp only [term]; omega
    omega
  have capped : TeamScales.width n (1/2) ≤ n := by
    unfold TeamScales.width
    apply Nat.floor_le_of_le
    have root := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ)≤n by exact_mod_cast hn)
      (show (1/2:ℝ)≤1 by norm_num)
    simpa only [Real.rpow_one] using root
  have log := (GeometryAdviceRate.indexWidths hr hn).2.1
  have maximum := (Nat.le_pow_clog (by decide : 1<2) (n+1)).trans
    (Nat.pow_le_pow_right (by decide : 0<2) (log.trans (Nat.le_mul_of_pos_left _ wide)))
  change desc<_
  omega

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

include cal in
/-- The original seed reserves each entire description below the true
factor-header capacity, uniformly before selecting a history or a bundle. -/
theorem SignedCalendarAt.frozenDescription_headerRoom
    (grid : LocatedSignedGridAt cube b header (l+1)) [Fact (8≤header)] :
    let r := stretch b.ρ (l+1)
    let d := CoverScale.initialDepth (Cube D) r (l+1)-1
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity (l+1) r axes d (Fintype.card (Direction axes))
    seedDescriptionWidth (l+1) r axes d (header*logWidth r (l+1)) (BottomGridBank.bodyBudget cap) <
      2^(header*logWidth r (l+1)) := by
  have copies : 0<TeamScales.width (l+1) scales.α := by
    by_contra! empty
    have zero := Nat.eq_zero_of_le_zero empty
    have count := grid.count
    simp only [zero,Nat.mul_zero] at count
    omega
  exact description_fits_seed_header (D:=D) (Nat.succ_pos l) (stretch_one b.ρ (l+1)) copies
    (by have wide : 8≤header := Fact.out; omega) cal.seed.choose_spec.choose_spec.2.2.2.2

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedProposalGeometry

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original cell coordinates of every proposed signed report on the routed word packet -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- Choosing any report count or use-bit tape retains its original global
number, external address and width of the supplied part of that cell. -/
theorem routedProposedCoordinates (u : Fin (R+1)) (rows : ReportAssignments ((routed).cells u))
    (i : Fin ((routed).cells u).length) :
    let r := rows.val.get (Fin.cast rows.length.symm i)
    let c := (routed).order ⟨u,i⟩
    r.number=c.val ∧ r.external=ar.cellBank+c.val*ar.cellStride ∧ r.supplied=supplied c.val := by
  intro r c
  let fields (row : ReportCell (charts u)) := (row.number,row.external,row.supplied)
  have captured := congrArg fields (rows.row_eq i)
  have fixed := congrArg fields (routedReceivedRow ar owners label charts home bodies supplied wires q u i)
  have eq : fields r=(c.val,ar.cellBank+c.val*ar.cellStride,supplied c.val) := captured.trans fixed
  exact ⟨congrArg Prod.fst eq,congrArg (fun x => x.2.1) eq,congrArg (fun x => x.2.2) eq⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
