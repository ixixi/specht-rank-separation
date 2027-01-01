module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0542B
public import OAI.Computability.BorderVNP.PlaneProof.S0507
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0536
public import Mathlib.Data.List.NodupEquivFin
public import OAI.Computability.BorderVNP.PlaneProof.S0543
public import OAI.Computability.BorderVNP.PlaneProof.S0536B
public import OAI.Computability.BorderVNP.PlaneProof.S0542

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSharedCubeSource

/-! # Finite-field cube operands at the real public writer and transmission

The checked group schedule and its two directory images locate every live
scanner word. The data writer preserves those words and publishes its own
count. The same history retains the field lookup pointers from the signed
reference packet, even when its common rows have yet to be validated.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Physical DiagonalTallyPacketEmit

/-- Public declaration, scanner and signed field operands at the input of
one team's common row writer, indexed by its true data record count. -/
structure SharedCubeWords (task : SignedTaskArena.Layout) {R : ℕ}
    (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
    (team : ℕ) (pub : Arg → ℕ) (src : ℕ → ℕ) (dataCount : ℕ) : Prop where
  symbols : SymbolFrame (task.cube.sharedRows (pub 0) decl.1.val dataCount) src task.cube.header.blocks
    task.cube.K task.cube.h decl group
  scanner : task.cube.ScannerWords (pub 0) team decl.1.val (fun x => (group x).val) pub src decl.2
  lookup : ∀ visits, LookupPointers (task.lookupFrame visits) task.after.ids (pub 0) src
  fields : ∀ f, CubeConstants.Fields
    (CubeConstants.inArena f task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s)
    (pub 0) (CubeConstants.idBase task.cube.stop task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s) src

end TeamContraction

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally TeamContraction DiagonalTallyPacketEmit
open LocalRow PackedHistoryCircuit Transmission
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429 (public_image_word)

variable {w R : ℕ} (task : SignedTaskArena.Layout) (old : Fin 81 → Word w) (D : Packing.Directory.Layout)
variable (origin edges cells raw team subtotal fresh profile gates outputs bits off ell : ℕ)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {r t : Bank w} {m mt : Memory w}
variable {es : List (TeamRAM.Event w)} {frame : BroadcastFrame} {copy : List Bool} {pins : Pins.Layout}
variable {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable (decl : LengthDeclaration task.cube.n task.cube.header.d) (group : Fin task.cube.header.d → Fin (R+1))
local notation "width" => selectorWidth task.cube.n task.cube.K task.cube.h
local notation "ext" => signedProfileExtension task old D origin edges cells raw team subtotal fresh profile gates outputs bits off ell

/-- The true writer history on the signed packet supplies the scanner words,
the reference symbol frame, and all four field installer pointers on the
same intermediate memory just after the data records were emitted. -/
theorem WriterHistory.shared_cube_words (history : WriterHistory task.cube.n width pub mac r m es t mt)
    (emitted : ReturnedWriters task.cube D pp lp owner decl group pins history)
    (boot : BootPins pub frame ext copy m) (space : task.after.packed ≤ 2^w)
    (primary : (pub 0).val+112 ≤ task.cube.header.header) (axes : task.cube.header.a=task.cube.n+1)
    (controls who : ℕ) (input : ℕ → ℕ) {ticks : ℕ} {pass : Prop}
    (certificate : TestRun pub mac (.block (beforeWriters task.cube.n width)) r m ticks pass
      (fun z => WriterSources task.cube (pub 0).val controls who R decl group (readings pub) input (readings m) z.mem w)) :
    SharedCubeWords task decl group who (readings pub) (readings history.sharedInput) (D.directory pp lp).length := by
  have ready := emitted.emission.demand.ready
  have records := emitted.emission.demand.records
  have pointers f visits := history.signed_lookup_fields task old D origin edges cells raw team subtotal fresh profile gates
    outputs bits off ell f visits boot space primary controls R decl.1 input _ certificate ready records
  refine ⟨?_,?_,fun visits => (pointers (task.lookupFrame visits) visits).1,fun f => (pointers f 0).2⟩
  · rw [history.dataImage ready]
    exact emitted.emission.symbols
  · obtain ⟨scheduled,cellImage,scanner,cell,pair⟩ := ((certificate.sound history.prefixRun).2).2
    rw [history.dataImage ready]
    apply scanner.transfer axes primary
    intro addr low other
    exact public_image_word task.cube (readings scheduled) pub (task.cube.cellWriter (pub 0).val controls decl.1)
      (task.cube.pairWriter (pub 0).val) _ cellImage history.dataInput cell pair rfl rfl records addr low other

end RoutingISA.Evaluator

namespace TeamContraction.SharedCubeSource

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing BorderVNP.Cube BorderVNP.Cube.Physical
open FiniteEvaluator DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0501B (deck_room)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {delivery : ReturnedDelivery G pin ext wire D pp lp owner origin stride H pins} {F : Type*} [Fintype F]

/-- Assemble the source of the route inverse from the individual writer images,
the calibrated public transmission table and the single signed allocation. -/
noncomputable def ofWriterWords (task : SignedTaskArena.Layout) (decl : LengthDeclaration task.cube.n task.cube.header.d)
    (group : Fin task.cube.header.d → Fin (R+1)) (table : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → F)
    (ids : task.id=CubeDeck.entry table) (src : Fin (R+1) → ℕ → ℕ) (anchor : Fin (R+1)) (frame dataCount : ℕ)
    (common : ∀ u, readings (H u).pub 0=frame)
    (tab : delivery.table=task.cube.table frame (dataCount+task.cube.header.d.choose 2))
    (room : ∀ u, task.cube.ReplayRoom w (readings (H u).pub 0))
    (wide : CubeDeck.minimumWidth F task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s ≤ w)
    (space : task.after.packed ≤ 2^w)
    (words : ∀ u, SharedCubeWords task decl group u.val (readings (H u).pub) (src u) dataCount) :
    SharedCubeSource delivery (task.cube.sharedRows frame decl.1.val dataCount) src task.cube decl group table := by
  have deck : CubeConstants.arenaEnd task.cube.stop task.id < 2^w := by
    simpa only [CubeConstants.arenaEnd,CubeConstants.ids,List.length_ofFn] using deck_room task space
  exact ⟨anchor,task.lookupFrame 0,dataCount+task.cube.header.d.choose 2,common anchor ▸ (words anchor).symbols,rfl,rfl,
    room,fun u => (common u).symm ▸ tab,fun u => (common u).symm,fun u => (words u).scanner,wide,
    ids ▸ deck,fun u => (words u).fields _⟩

end TeamContraction.SharedCubeSource

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReceivedRows

/-! # Global cell order of the report rows fixed by a routed cube -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports.ReportDirectory

open Cube.Physical.NativeAssignments

variable {C T J : ℕ} (layout : Fin T → ReportLayout) (home : Fin J → Fin C)
    (payload : Fin J → ReportBundle) (team : Fin C → Fin T) (who : ℕ → ℕ)
    (assigned : ∀ c : Fin C,who c.val=(team c).val) (bank supply privateWidth : ℕ → ℕ)
    (digits : ∀ u : Fin T, ℕ → Fin (layout u).gadgets → Fin (layout u).countWidth → Bool)

private abbrev owned (u : Fin T) := (List.range C).filter fun c => decide (who c=u.val)

private def ownedMembership (u : Fin T) :
    {j : ℕ // j ∈ owned (C:=C) who u} ≃ {c : Fin C // team c=u} where
  toFun j := by
    have h := List.mem_filter.mp j.property
    let c : Fin C := ⟨j.val,List.mem_range.mp h.1⟩
    exact ⟨c,Fin.ext ((assigned c).symm.trans (of_decide_eq_true h.2))⟩
  invFun c := ⟨c.val.val,List.mem_filter.mpr ⟨List.mem_range.mpr c.val.isLt,
    decide_eq_true ((assigned c.val).trans (congrArg Fin.val c.property))⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

local notation3 (prettyPrint := false) "issued(" u ")" => sourceCells (layout u) home payload (Fin.val u) who bank supply privateWidth (digits u)

private noncomputable def sourceLocalOrder (u : Fin T) :
    Fin (issued(u)).length ≃ {c : Fin C // team c=u} :=
  (finCongr (List.length_map _)).trans ((List.Nodup.getEquiv (owned (C:=C) who u) (List.Nodup.filter _ List.nodup_range)).trans
    (ownedMembership team who assigned u))

/-- A fixed filtered report directory already indexes every cell exactly once,
in its selected owner's original ordinal order. The equivalence also covers
empty teams and cells containing zero bundles. -/
noncomputable def receivedSourceRows : ReceivedRows layout C where
  cells u := issued(u)
  order := (Equiv.sigmaCongrRight (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits)).trans
    (Equiv.sigmaFiberEquiv team)
  number u i := by
    change ((issued(u)).get i).number = (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).val.val
    let f := sourceCell (layout u) home payload bank supply privateWidth (digits u)
    have bound : i.val < ((owned (C := C) who u).map f).length := i.isLt
    exact congrArg ReportCell.number (List.getElem_map f (l := owned (C := C) who u) (h := bound))

/-- The owner computed from the selected cube coordinates agrees with the
team indexing each of these globally numbered source rows. -/
theorem receivedSourceRows_owner (u : Fin T)
    (i : Fin ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).cells u).length) :
    team ((receivedSourceRows layout home payload team who assigned bank supply privateWidth digits).order ⟨u,i⟩)=u :=
  (sourceLocalOrder layout home payload team who assigned bank supply privateWidth digits u i).property

end DiagonalTallyCellReports.ReportDirectory

namespace RoutingISA.Evaluator.SignedPrep

open Crossing CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory

variable {D R bundles : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (ar : CubeArena.Layout) (N : Network D P bits) (cell : N.Site → Fin ar.cells)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot ar.n ar.header.d ar.header.blocks (ar.h*ar.b))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b := ar.b) (s := ar.s) owners)

/-- The seeded cube's report directory, before any private bank, per-cell
report or global subtotal is sampled. Its team rows are exactly those
decoded by the actual routed preparation equivalence. -/
noncomputable def routedReceivedRows : ReceivedRows charts ar.cells :=
  receivedSourceRows charts home bodies (fun c => owners q.1 (label c (chosen ar.b ar.s q.1)))
    (routedOwnerWord ar owners label q) (routedOwnerWord_at ar owners label q)
    (fun c => ar.cellBank+c*ar.cellStride) supplied wires (fun _ _ _ _ => false)

omit [Fintype P] in
theorem routedReceivedRows_cells (u : Fin (R+1)) :
    (routedReceivedRows ar owners label charts home bodies supplied wires q).cells u =
      (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).cells q u := rfl

/-- Regroup the report returns over all actual teams on this routed selector
as the reports of these very same source cells. -/
def routedReportAssignments :
    (routedSourceReports ar N cell owners slot label charts home bodies supplied wires).actual q ≃
    ((u : Fin (R+1)) → ReportAssignments ((routedReceivedRows ar owners label charts home bodies supplied wires q).cells u)) :=
  Equiv.refl _

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedCoreReadback

/-! # Original routed source rows inside a complete native preparation -/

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

/-- The report proposals of the jointly decoded source, indexed by actual
owner ordinals before its independent private bank bits are supplied. -/
abbrev Proposals (i : Raw) (q : Hist) (v : (B q).Route sym) :=
  (u : Fin (R+1)) → ReportAssignments ((received i q v).cells u)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

/-- All the private generators reached on a given public/report proposal have
issued the true typed data of the source. They can be checked at the single
all-zero private vector because the private guesses occur after issuance. -/
abbrev Issued (f : Fields) :=
  let p := prep.symm f
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  ReceivedRows.NativeCallInputs (received i q v) (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID
    (B q).programs (B q).owners (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false)
    (order(i,q,v,(fun _ _ => false)) f.2.2.2.2) (S p.1) p.2

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)

local notation3 (prettyPrint := false) "sizes" => fun q c => externalBase (N q) (B q).cell c (placedSize (N q) (B q).programs)
local notation3 (prettyPrint := false) "count" => fun q => (B q).cells

include issued owned table in
/-- The physical calls determine the q-dependent widths before the source
private choices. This also identifies the width of every empty owned row. -/
theorem issuedWidths (f : Fields) (c : Fin (B f.2.1).cells) :
    let p := prep.symm f
    let u := team f.2.1 f.2.2.1 c
    (((S p.1 u).generated (p.2 u)).cell c.val).privateWires=sizes f.2.1 c := by
  let i := f.1
  let q := f.2.1
  let v := f.2.2.1
  let p := prep.symm f
  exact (received i q v).joined_width (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.val (fun _ _ => false) (order(i,q,v,(fun _ _ => false)) f.2.2.2.2)
    (S p.1) p.2 (team q v) (base f) (table f) (owned i q v) (issued f) c

local notation3 (prettyPrint := false) "widths" => issuedWidths B pin reported bundles shape received S prep team owned base table issued
local notation3 (prettyPrint := false) "joined" => PreparedOwned.join S prep count team base table
local notation3 (prettyPrint := false) "banks" => PreparedOwned.bank S prep count team base table sizes widths

/-- These are the original site directories, raw core choices and boundary
bits read by every cell of a positive preparation. The report order and bank
map are fixed by the native public prefix itself, uniformly over both reports
and claims, before the source guards are evaluated. -/
noncomputable def preparedRoutedRows (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    PreparedCellRows (Bank := fun h => (B h).Bank) S joined prep banks i q v := by
  let rr := received i q v.1
  let map := order(i,q,v.1,v.2)
  refine PreparedOwned.cellRows S prep count team base table sizes widths i q v (shape i q v.1)
    (src(i,q,v.1,v.2)) map ?_
  intro r claim f
  let p := prep.symm f
  let proposal := map.symm r
  have image := rr.physicalReportImage (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) v.1.val v.2 (S p.1) p.2 (team q v.1) (base f) (table f) (owned i q v.1)
    rr.cells (fun _ => rfl) proposal (widths f) (issued f)
  change (PreparedOwned.observed S prep count team base table f).ReportImage
    (((PreparedOwned.observed S prep count team base table f).bankEquiv (Equiv.refl _) (sizes q) (widths f)).symm v.2)
    (src(i,q,v.1,v.2)) (map proposal) at image
  simpa only [proposal,Equiv.apply_symm_apply] using image

/-- The actual candidate retains the source layout and all ordered issued
cells of this routed assignment, with the same dependent report types. -/
theorem preparedRoutedRows_source (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank) :
    let a := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    a.layout=shape i q v.1 ∧ HEq a.assigned (src(i,q,v.1,v.2)) := ⟨rfl,HEq.rfl⟩

/-- A surviving physical product forces the fixed source guard on the exact
routed assignment and original private bank recovered by the prefix decoder. -/
theorem preparedRoutedSound (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
    (ownerAt : ∀ x, reported q ((B q).siteID x)=((B q).cell x).val)
    (legal : ∀ x, ((B q).programs x).birth.Local ∧ ((B q).programs x).program.Schema ∧
      ((B q).programs x).program.RelativeBoxes ∧ ((B q).programs x).program.SignFree) :
    let A := (preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v).candidate
    ∀ rr claim, (A.joined rr claim (A.candidate rr claim).1).privateWeight (A.candidate rr claim).2 ≠ 0 →
      (B q).Guard (pin i) v := by
  intro A rr claim positive
  exact (B q).receivedSound (pin i) (reported q) (bundles q) ownerAt legal v A (received i q v.1)
    rfl rr claim positive

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedIssuedAddresses

/-! # Native reference addresses on the installed signed task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Packing PackedHistoryCircuit VPVNP BurstRAM TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins RoutingISA.Transmission GeometryAdvice GeometryFrameEncoding
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator RoutingISA.CompactMachine
open RoutingISA.CellDispatch TeamSite
open scoped Classical

section Addresses

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E] {R r rw pinWidth : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth)

/-- Compute the actual reference and pin addresses once for a supplied
startup arena and signed task. The directory already carries the frozen
source counts and the gate stripe uses the actual reserved table size. -/
noncomputable def ChosenReader.deployedReferenceAddresses (area : StartupArena) (t : SignedTaskArena.Layout)
    (directory : Packing.Directory.Layout) (advice outside start profile gates outputs field : ℕ) :
    Fin (R+1) → UnitAddresses :=
  let origin := Allocation.dest start profile gates outputs field
  let route := routingExtension (signedBudgetWords rw outside) directory origin t.cube.cables t.cube.cells
  let stripe := GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount profile gates outputs field*rw) r
  fun u =>
    let placed := reader.frozenTaskPlacement t area u route
    let pinned := CubeHeaderInstall.pinFields placed.extension (Allocation.stop start profile gates outputs field rw)
      t.cube.header.d (t.cube.n+1) (t.cube.h*t.cube.b) t.cube.header.blocks profile
      (BorderVNP.Cube.Physical.declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
    let ext := Allocation.fields pinned start profile gates outputs field (area.literal/4) stripe
    area.unitAddresses advice (reader.packetAt (ReaderPlacement.inArena area placed.valuation placed.entry placed.totals ext))

end Addresses

end Diagonal

end BorderVNP
end Computability
end OAI

end
