module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0523B
public import OAI.Computability.BorderVNP.PlaneProof.S0523
public import OAI.Computability.BorderVNP.PlaneProof.S0501

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSelectedContinuation

/-! # The native continuation of a supported, booted team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    (limit : ℕ)

/-- A physical continuation for each team in the actually supported exterior,
at the installed native routines and the original post-boot bank and memory. -/
def NativeNext : Type :=
  (x : {ext // PositiveExterior G args pin w ext ∧ preCallSupport (fun z u => (B z u).start) id ext}) →
  (u : Fin (R+1)) →
  let boot := B ⟨x.val,x.property.1⟩ u
  PositiveContinuation id SparseExterior.driver n (pub u)
    (TeamSiteEvents.macros (w := w) (siteLibrary SparseExterior.driver) (nativeClock n))
    boot.start.bank boot.memory boot.pins boot.used limit

variable (burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) (source : NativeSources id B)
    (calls : NativeCalls id B limit burst cap source)

/-- Read the continuation chosen together with its genuine sparse input rows. -/
noncomputable def nativeNext : NativeNext id B limit := calls.next

/-- The rows certified by the sparse team are attached to this literal continuation. -/
theorem nativeNext_eq : nativeNext id B limit burst cap source calls = calls.next := rfl

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepFrame

/-! # The physical schedule and its admissible signed builders at one broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (L : WireLayout (R+1) r link) (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    (fixed : Block (R+1)) (header : List Bool) (pin : Fin d → Bool)
    (pub : HeaderExterior L header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior L header → Fin (R+1) → Bank w) (mem : HeaderExterior L header → Fin (R+1) → Memory w)

local notation "Domain" => HeaderExterior L header

/-- The actual profile and decoded public scheduling directory on exteriors sharing
one fixed bit header, before any owned-cell choices. -/
structure PreparationFrame where
  length : header.length=L.header
  /-- Memory layout of the native routing table. -/
  tab : TableLayout
  /-- Route record written at each table index. -/
  row : ℕ → TableRow
  /-- Directory of the original private and live deliveries. -/
  dataDir : Packing.Directory.Layout
  /-- Receiving cell and bit offset for each original private entry. -/
  privatePlacement : ℕ → ℕ × ℕ
  /-- Receiving cell and bit offset for each live input slice. -/
  livePlacement : ℕ → ℕ × ℕ
  /-- Team to which the public schedule assigns a cell. -/
  cellOwner : ℕ → Fin (R+1)
  /-- Starting address of the receiving cell banks. -/
  origin : ℕ
  /-- Distance between consecutive receiving cell banks. -/
  stride : ℕ
  /-- Destination address of the copied common broadcast on each team. -/
  destination : Fin (R+1) → ℕ
  /-- Starting address of the substituted column on each team. -/
  inputBase : Fin (R+1) → ℕ
  /-- Starting address of the live column on each team. -/
  columnBase : Fin (R+1) → ℕ
  /-- Starting address of the reference column in each team’s gathered advice. -/
  referenceBase : Fin (R+1) → ℕ
  /-- Substitution bits installed at each team’s selected pin. -/
  guess : Fin (R+1) → ℕ → Bool
  /-- Layout of the shared rows written from the native source memories. -/
  rows : SharedRows.Layout
  /-- The shared-row writer reads each team’s memory on this same exterior. -/
  source : Domain → Fin (R+1) → ℕ → ℕ
  /-- Team assigned to each group in the public declaration. -/
  group : Fin ar.header.d → Fin (R+1)
  /-- Team whose source memory certifies the declaration and the group owners. -/
  anchor : Fin (R+1)
  /-- Native scheduling return on every exterior with this header and every team. -/
  schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (reg x u) (mem x u)
  empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[]
  initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L dataDir privatePlacement livePlacement cellOwner
    origin stride tab row (pub x) (fun u => (schedule x u).val.2.2) destination inputBase columnBase referenceBase guess
  /-- Native common-header copy and its returned memory on each exterior. -/
  copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w
  emitted : ∀ x u, rows.Emitted (source x u) (readings (schedule x u).val.2.2)
  fitted : ∀ x u, rows.Fits w (source x u)
  records : tab.records=rows.records
  count : tab.count=rows.dataCount+rows.groups.choose 2
  dataCount : (dataDir.directory privatePlacement livePlacement).length=rows.dataCount
  room : rows.banks+rows.stride*rows.groups^2≤2^w
  frame : ∀ x, SymbolFrame rows (source x anchor) ar.header.blocks ar.K ar.h decl group

variable {G L ar decl header pin pub mac reg mem}
    (F : PreparationFrame G L ar decl header pin pub mac reg mem)

/-- The returned native exterior and each team's physical route state for these row words. -/
noncomputable def PreparationFrame.replay (raw : SharedWords ar decl) :=
  (exteriorNativeRoutesEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows decl fixed
    header F.length pub mac (fun x u => (F.schedule x u).val.2.1) (fun x u => (F.schedule x u).val.2.2)
    F.initialized F.copies F.emitted F.fitted F.records F.count F.dataCount F.room F.frame).symm raw

variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- Concrete word-level builder operands at every replayed shared-row array. -/
abbrev PreparationFrame.Builders :=
  ∀ raw : SharedWords ar decl, let z := F.replay fixed raw
    DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)

local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- The joint pre-call paths on the physical states of this schedule, with the
shared words eliminated and the complete local report assignments retained. -/
noncomputable def PreparationFrame.returnEquiv (B : F.Builders fixed id owners) :
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (reg x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells :=
  nativePreparedReportEquiv G L F.tab F.row F.dataDir F.privatePlacement F.livePlacement F.guess F.rows ar decl fixed
    header F.length id owners pub mac reg mem F.schedule F.empty F.initialized F.copies F.emitted F.fitted
    F.records F.count F.dataCount F.room F.frame B

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedCheckedMinimum

/-! # Recovering the physical owned assignment after the native minimum test -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical
open scoped BigOperators

/-- The native range test and minimum test read the actual coordinate of
the same decoded binary declaration, including all its dense totals. -/
theorem decoded_firstMinimum (ar : CubeArena.Layout) (c : CheckedBroadcast ar)
    (checked : LocalRow.declaredMinimum c.val) :
    (decodedBroadcast ar c.val).1=firstMinimum (fun j => ∑ pair,(decodedBroadcast ar c.val).2 pair j) := by
  apply Fin.ext
  simpa only [decodedBroadcast,Fin.ofNat,Fin.val_mk,Nat.mod_eq_of_lt c.property.1,LocalRow.declaredMinimum] using checked

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (recover_decoded declaredTeam_eq)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

variable (F : TeamRows.Returns (Fin (R+1)) ar w) {constTemplate : Frame} {fixedCount : ℕ}

open scoped BigOperators

/-- Once the physical prefix has proved its least declaration coordinate,
all the actual owned lower-triangle scans and routed common words determine
their unique distributed assignment, including empty intervals. -/
theorem SharedWriters.recover_owned_minimum (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group constTemplate id fixedCount F) (copies : 1 ≤ ar.K)
    (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (least : decl.1 = firstMinimum (fun j => ∑ pair, decl.2 pair j)) :
    ∃! q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners,
      ObservedOwned ar decl group F owners (f.receivedRows g group) q := by
  obtain ⟨scans⟩ := writer.physical_scans ar decl group symbols constTemplate id fixedCount handoff.banks handoff.spacing
    copies handoff.room handoff.table handoff.frame handoff.source handoff.fits handoff.fields (fun u => by
      obtain ⟨events,install⟩ := handoff.install u
      exact ⟨events,F.initialRegs u,F.input u,F.events u,F.finalRegs u,F.output u,install,
        by simpa only [handoff.pub,handoff.macros] using F.path u⟩)
  obtain ⟨select,⟨word,⟨checked⟩⟩,_⟩ := scans.recover
  have passing := (TeamRows.rows_and_minimum_iff group ar.b ar.s select decl).mp
    ⟨fun _ _ _ => checked.row_counts labels packets (handoff.room anchor).capFit _,least⟩
  have valid : ∀ sym : Symbols ar.header.d,
      (decodeSelectors ar.n ar.K ar.h (packetVisits ar.header.blocks decl.1 sym).length
        ((f.receivedRows g group sym).take
          (rowSelectorBits ar.n ar.header.d ar.header.blocks ar.K ar.h decl.1 (Sym2.mk sym.val.1 sym.val.2)))).isSome := by
    intro sym
    rw [word,commonSelectors_decode]
    rfl
  obtain ⟨shared,emits,_⟩ := writer.decode_received symbols valid (fun other prefixes =>
    (commonSelectors_injective decl.1 (fun sym => (prefixes sym).symm.trans (word sym))) ▸ passing)
  exact recover_decoded ar decl group F _ writer symbols handoff shared emits
    (scheduled.trans (declaredTeam_eq ar decl label recv dataWidth shared))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepBuilder

/-! # Constructing the signed local builder from the true routed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open DiagonalTallyPacketEmit DiagonalTallyCellReports BorderVNP.FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (declaredTeam_eq)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : Routing.WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}

variable (ar : CubeArena.Layout) (decl : LengthDeclaration ar.n ar.header.d)
    {Cell Data : Type*} [Fintype Data]
    (label : Cell → Label (ar.n+1) ar.header.d) (recv : Data → Cell) (dataWidth : Data → ℕ)
    (group : Fin ar.header.d → Fin (R+1)) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)

local notation "owners" => greedyOwner R ar.b ar.s label recv dataWidth
set_option quotPrecheck false in
local notation "pub" => fun u : Fin (R+1) => (H u).pub
set_option quotPrecheck false in
local notation "mac" => fun u : Fin (R+1) => (H u).macros
local notation "pack" => CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
local notation "idBase" => CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s

variable (writer : SharedWriters f g src)
    (scheduled : group = declaredTeam ar decl label recv dataWidth R)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (banks : g.banks=ar.pairBase) (spacing : g.stride=ar.pairStride)
    (room : ∀ u, ar.ReplayRoom w (readings (H u).pub 0)) (table : ∀ u, f.table=ar.table (readings (H u).pub 0) count)
    (fp : ∀ u, g.frame=readings (H u).pub 0)
    (source : ∀ u, ar.ScannerWords (readings (H u).pub 0) u.val decl.1.val (fun x => (group x).val)
      (readings (H u).pub) (src u) decl.2)
    (installed : ∀ u, Evaluator.Returns (CubeConstants.install id) (H u).pub (H u).macros
      (H u).history.val.2.1 (H u).history.val.2.2)
    (copies : 1 ≤ ar.K) (labels : ar.header.d^(ar.n+1) ≤ 2^w)
    (packets : Physical.Owned.packetTrials ar.n ar.header.d ar.header.blocks*(ar.h*ar.s) < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs out final}
    (decode : Runs p mc HeaderDecode.program reg m es u mu)
    (minimum : Runs p mc CubeLengths.minimum u mu fs out final)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = ar.header.d) (axes : dyn.a = ar.n+1)
    (bounds : CubeLengths.Fits w (readings p) (readings mu))
    (claimed : (CubeLengths.layout (readings p) (readings mu)).claimed=dyn.dense)
    (totals : (CubeLengths.layout (readings p) (readings mu)).totals=dyn.totals)
    (coords : (CubeLengths.layout (readings p) (readings mu)).coordinates=dyn.a)
    (chosen : (CubeLengths.layout (readings p) (readings mu)).chosen=decl.1.val)
    (stored : CubeLengths.StoredRows (readings mu) dyn.dense decl.2)
local notation "Raw" => f.receivedRows g group
set_option quotPrecheck false in
local notation "startRegs" => fun v : Fin (R+1) => (H v).history.val.2.1
set_option quotPrecheck false in
local notation "memory" => fun v : Fin (R+1) => (H v).history.val.2.2
set_option quotPrecheck false in
local notation:max "ownedWith" fit:arg fields:arg => writer.physicalOwnedEquiv ar decl label recv dataWidth group template id count scheduled
  symbols banks spacing room table fp source fit fields installed copies labels packets dyn decode minimum fits
  atFrame primary header totalsRoom separate sumRoom radix axes bounds claimed totals coords chosen stored

/-- Package the native ownership bijection with the true control and report operands.
The complete owned run, its recovered physical bank views, and its original tape
are produced by the word-level scheduler and scanner. -/
noncomputable def SharedWriters.deliveredBuilder
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (pinsOk : Matching ar owners decl Raw → Prop)
    (program : Matching ar owners decl Raw → Fin (R+1) → OpenSuffix.Inputs)
    (tested : ∀ a, let z := (ownedWith fit fields).symm a
      OpenSuffix.ControlFamily (program a) pub mac (fun v => (z v).val.2.1) (fun v => (z v).val.2.2) (pinsOk a))
    (data : ∀ a : Subtype pinsOk, ∀ v, let z := (ownedWith fit fields).symm a.val v
      LocalReportData ((H v).pub) ((H v).macros) z.val.2.1 z.val.2.2) :
    DeliveredBuilder ar owners decl Raw id pub mac startRegs memory := by
  refine ⟨installed,ownedWith fit fields,?_,pinsOk,program,tested,data⟩
  intro z
  unfold SharedWriters.physicalOwnedEquiv
  apply ownedEquiv_observed

/-- On this actual writer the assignment selected by the builder carries the
full original scanner receipts, including its physical cube and singleton banks. -/
theorem SharedWriters.deliveredReceipt
    (fit : ∀ u, CubeConstants.Fits pack w (readings (H u).pub 0) idBase id)
    (fields : ∀ u, CubeConstants.Fields pack (readings (H u).pub 0) idBase (readings (H u).history.val.2.2))
    (z : OwnedRuns ar pub mac
    (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2)) :
    let q := ((ownedWith fit fields) z).val
    let F := ownedHistory ar pub mac (fun v => (installed v).val.2.1) (fun v => (installed v).val.2.2) z
    ObservedOwned ar decl group F owners Raw q := by
  intro q F
  have obs : ObservedOwned ar decl (owners q.1) F owners Raw q := by
    dsimp only [q]
    unfold SharedWriters.physicalOwnedEquiv
    apply ownedEquiv_receipt
  have shape : Routed.trueDeclaration ar.b ar.s q.1=decl := ((ownedWith fit fields) z).property.1
  have equal := declaredTeam_eq (R := R) ar (Routed.trueDeclaration ar.b ar.s q.1) label recv dataWidth
    (Routed.physicalShared owners q)
  have assignment : group=owners q.1 :=
    scheduled.trans ((congrArg (fun x => declaredTeam ar x label recv dataWidth R) shape).symm.trans equal)
  exact assignment.symm ▸ obs

end TeamContraction

end BorderVNP
end Computability
end OAI

end
