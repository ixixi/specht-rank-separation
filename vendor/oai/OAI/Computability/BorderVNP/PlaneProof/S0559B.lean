module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0550B
public import OAI.Computability.BorderVNP.PlaneProof.S0549
public import OAI.Computability.BorderVNP.PlaneProof.S0495B
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0550

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBroadcastOwnerReceipt

/-! # The chronological owner receipt on the inverse complete broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source

local notation "AllPreps" => Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c

/-- The route, installed constants, and owned return in one restored physical preparation. -/
noncomputable def broadcastVisitWords (full : AllPreps) (u : Fin (R+1)) :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  (v.routing.val, v.constants.val, v.owned.val)

/-- Joint scanner events in the seven real preparations associated to this broadcast. -/
noncomputable def broadcastOwnedHistory (full : AllPreps) :=
  let v := fun u => (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u)
    (reg full.1 full.2.1 u) (mem full.1 full.2.1 u)).symm (full.2.2 u)
  ownedHistory ar (pub full.1 full.2.1) (mac full.1 full.2.1) (fun u => (v u).constants.val.2.1)
    (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)

section
variable (c : RawBroadcast ar)
    (F : PreparationFrame G (L c) ar (decodedBroadcast ar c) (header c) pin (pub c) (mac c) (reg c) (mem c))
    (B : F.Builders fixed id owners) (agreement : F.SourceAgreement fixed S B)
    (dcl : {v : Declared ar owners (decodedBroadcast ar c) // S.pins v.val}) (rows : S.actual dcl.val.val)

private theorem source_broadcast_visits (u : Fin (R+1)) :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastVisitWords ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ u =
      ((z.2 u).val,(b.constants u).val,(b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩ u).val) :=
  F.sourceEquiv_native_visits fixed S B agreement dcl rows u

private theorem source_broadcast_owned :
    let z := F.replay fixed (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    let b := B (declaredWords ar owners (decodedBroadcast ar c) dcl.val)
    broadcastOwnedHistory ar id L header pub mac reg mem
        ⟨c,(F.sourceEquiv fixed S B agreement).symm ⟨dcl,rows⟩⟩ =
      ownedHistory ar (pub c z.1) (mac c z.1) (fun u => (b.constants u).val.2.1)
        (fun u => (b.constants u).val.2.2) (b.owned.symm ⟨dcl.val.val,dcl.val.property,rfl⟩) :=
  F.sourceEquiv_owned_history fixed S B agreement dcl rows

end

/-- The inverse of the physical cube-header quotient returns the exact
routed wires, constant installation, and complete owned trace at every
team. These reads precede the subsequent independent report guesses. -/
theorem allBroadcastPreparedEquiv_nativeVisits
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastVisitWords ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) u =
      ((z.2 u).val,(B.constants u).val,(physical u).val) := by
  intro c f raw z B physical
  have step := congrArg (fun e => broadcastVisitWords ar id L header pub mac reg mem e u) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_visits G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  with_reducible exact observed

/-- The full original ownership history at this returned broadcast can be used
directly wherever the delivered physical scanner receipt is required. -/
theorem allBroadcastPreparedEquiv_ownedHistory
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val) :
    let c := routeBroadcast ar owners q.val
    let f := frames c (honest q.val)
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let z := f.replay fixed raw
    let B := builders c (honest q.val) raw
    let physical := B.owned.symm ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    broadcastOwnedHistory ar id L header pub mac reg mem ((joint).symm ⟨q,reports⟩) =
      ownedHistory ar (pub c.val z.1) (mac c.val z.1) (fun u => (B.constants u).val.2.1)
        (fun u => (B.constants u).val.2.2) physical := by
  intro c f raw z B physical
  have step := congrArg (broadcastOwnedHistory ar id L header pub mac reg mem) (allBroadcastPreparedEquiv_restored
    G ar owners id S L fixed header pin pub mac reg mem allowed checked honest frames builders source q reports)
  refine step.trans ?_
  have observed := source_broadcast_owned G ar owners id S L fixed header pin pub mac reg mem c.val f
    (builders c (honest q.val)) (source c (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports
  with_reducible exact observed

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOwnerBankObserved

/-! # Dispatch ownership on the actually observed all-team positive preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev stages {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PositiveTeam id gen n w) (p : S.Prefix) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedScans (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).stages (p u)).constants.val.2.1) (fun u => ((S u).stages (p u)).constants.val.2.2)
    (fun u => ((S u).stages (p u)).owned)

end RoutingISA.Evaluator.PositiveTeam

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CellDispatch CompactMachine CellMacro.Generator BorderVNP.Cube

variable {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {gen : Fragment IO} {n w R : ℕ}

/-- All chronological stages of one true positive prefix, starting after its
own substituted pin guess. -/
noncomputable abbrev visited {dim box lanes choices supply : ℕ} {id : TableEntry dim box lanes choices supply → ℕ}
    (S : PinStart gen n w) (p : S.Prefix id) :=
  (SignedPrep.visitsEquiv id S.pub (install gen n S.routines)
    (S.pins p.1).val.2.1 (S.pins p.1).val.2.2).symm p.2

/-- The actual public registers, RAM and owned histories for a simultaneous
tuple of returning positive preparations. -/
noncomputable abbrev ownedVisits (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id) :=
  SignedPrep.ownedHistory ar (fun u => (S u).pub) (fun u => install gen n (S u).routines)
    (fun u => ((S u).visited (p u)).constants.val.2.1) (fun u => ((S u).visited (p u)).constants.val.2.2)
    (fun u => ((S u).visited (p u)).owned)

end RoutingISA.Evaluator.PinStart

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube Physical Scatter TeamRows Scatter.Assignment FiniteEvaluator
open CellDispatch CompactMachine CellMacro.Generator ScheduleClock PositiveTeam DiagonalTallyCellReports

section Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PinStart gen n w) (p : ∀ u, (S u).Prefix id)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => PinStart.ownedVisits (ar:=a.cube) S p

set_option maxHeartbeats 800000 in
/-- Read the common selector's physical owner directly on every earlier
owned-scan result, before the private report source is chosen. Independent
team RAM images can contain different data away from the schedule. -/
theorem SharedWriters.bare_received_owner (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val := by
  intro V head entry physical c
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  obtain ⟨scheduled,sched,_⟩ := entry.image
  let banks := a.cube.cellWriter head ctl decl.1
  have picked := selected_cell_owner q.1 pass label recv width (cell_schedule_layout a.cube head ctl R decl.1)
    sched physical c
  have positive : 0<a.cube.header.d := Nat.zero_lt_of_lt (label c decl.1).isLt
  have stored := (banks.written_at scheduled (show c.val < banks.cells from c.isLt)).1
  exact (a.retainedOwner entry keep c).trans
    ((a.cube.receivingOwner_eq head ctl decl.1 R profile scheduled sched positive c.val c.isLt).symm.trans
      (stored.symm.trans picked))

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.bare_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).visited (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    (∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (own q.1 (label c (chosen a.cube.b a.cube.s q.1))).val) ∧
    OwnerTable (S u).pub (p u).2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  have pubEq : (S u).pub=(hist u).pub := handoff.pub u
  have frame : head=readings (hist u).pub 0 := congrFun (congrArg readings pubEq) 0
  have keep := writer.owned_host_retention symbols handoff receipt u W data records source profile (frame ▸ entry)
  have pass : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr receipt.observed.1.symm
  constructor
  · exact writer.bare_received_owner S p label recv width symbols handoff receipt u W data records source profile entry physical
  have roster := selected_ownerTable_on_visits label recv width q.1 bundleOwner header V pass physical entry keep
    room position ready seed alloc place fit ptr words cables raw cells high placed geom extra packet produced
  let E := SignedPrep.visitsEquiv id (S u).pub (install gen n (S u).routines)
    ((S u).pins (p u).1).val.2.1 ((S u).pins (p u).1).val.2.2
  change OwnerTable _ (E (E.symm (p u).2)).val.2.2 _ _ at roster
  rw [E.apply_symm_apply] at roster
  exact roster

end Bare

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    {gen : Fragment IO} (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u, (S u).Prefix)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {A : Type*} [Fintype A] (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (width : A → ℕ)
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {offsets live ports bundles b description ctl u₀ v₀ k : ℕ}
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
    (bundleOwner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {Site : Type}

set_option quotPrecheck false
local notation "own" => greedyOwner R a.cube.b a.cube.s label recv width
local notation "F" => ownedScans (ar:=a.cube) S p

set_option maxHeartbeats 1600000 in
/-- Every complete positive team tuple on its recovered selector and routed
cube assignment has the true global row count, order and owner word on the
actual post-memory of each team. The native report scanner can return any
count or use assignment on its received cells. -/
theorem SharedWriters.positive_owner_roster (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count F)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) own}
    (receipt : ObservedOwned a.cube decl group F own (f.receivedRows g group) q) (u : Fin (R+1))
    {bits : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory a.cube.n bits (hist u).pub (hist u).macros rr initial es rt last)
    (data : DataReady (hist u).pub W.dataInput)
    (records : (DataWriter.layout (readings (hist u).pub) (readings W.dataInput)).output=a.cube.records)
    (source : src u=readings W.sharedInput) (profile : ℕ → ℕ) :
    let V := (S u).stages (p u)
    let head := readings (S u).pub 0
    let rows := a.controlRows u.val head offsets ctl live ports
    let H := a.openInputs u.val head offsets ctl live ports bundles b bundleOwner header
    let report := readings V.reports.val.2.2
    let fr := FragmentRows.Layout.fromFrame head report
    let parts := (argumentVisitsEquiv (S u).pub (install gen n (S u).routines)
      V.reports.val.2.1 V.reports.val.2.2).symm V.arguments
    NativeEntry a.cube head ctl decl.1 R profile (readings initial) (readings W.dataInput) →
    GroupWeights.PhysicalImage (LocalRow.weightLayout a.cube head decl.1.val) profile
      a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv width →
    a.OpenRoom head offsets ctl live ports bundles (2^b) w →
    OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2) →
    OpenSuffix.Ready H head (readings V.owned.val.2.2) w →
    PreparedReportInput (S u).pub V.controls.val.2.2 cs cursor description →
    ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs cursor →
    a.SparsePlacement head ctl → fr.Fits w report → report (head+92)=ctl →
    (∀ j : Fin 37, report (ctl+j.val)=a.controls j.val) → fr.host.count=a.cube.cables →
    report (head+9)≤a.cube.maxRows → report (head+11)=a.cube.cells → a.endAddress w u₀ v₀ k<2^w →
    ∀ (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
      (packet : SparseCallInput (S u).pub parts.2.1.val.2.2),
    ProducedRoster a rows (readings parts.1.val.2.2) placed geom extra packet →
    OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,a.before.limit,a.cube.cells⟩
      (ownerWord (fun c : Fin a.cube.cells => own q.1 (label c (chosen a.cube.b a.cube.s q.1)))) := by
  intro V head rows H report fr parts entry physical room position ready seed alloc place fit ptr words cables raw cells high
    placed geom extra packet produced
  exact (SharedWriters.bare_owner_roster (fun u => (S u).start) p label recv width bundleOwner header writer
    symbols handoff receipt u W data records source profile entry physical room position ready seed alloc place fit ptr
    words cables raw cells high placed geom extra packet produced).2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceOwnedReceipt

/-! # Identifying the physically recovered ownership receipt at the exact source route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

open VPVNP.BurstRAM BorderVNP.Cube Physical Scatter Scatter.Assignment TeamContraction
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0388 (native_injective)

variable {R w : ℕ} {ar : CubeArena.Layout}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {raw : Symbols ar.header.d → List Bool}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {pub : Fin (R+1) → Arg → Word w}
    {mac : Fin (R+1) → TeamOpcode.Macros w 8} {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    (B : DeliveredBuilder ar owners decl raw id pub mac reg mem)
    (z : OwnedRuns ar pub mac (fun u => (B.constants u).val.2.1) (fun u => (B.constants u).val.2.2))
    {group : Fin ar.header.d → Fin (R+1)}

local notation3 (prettyPrint := false) "family" => ownedHistory ar pub mac (fun u => (B.constants u).val.2.1)
  (fun u => (B.constants u).val.2.2) z

/-- Every physical recovery of the native ownership pass has the very selector,
common traffic and private choices returned by its builder. The proof uses
injectivity of the full routed encoding, including each team's ordered tape. -/
theorem observedReceipt (any : ∃ v, ObservedOwned ar decl group family owners raw v) :
    ObservedOwned ar decl group family owners raw (B.owned z).val := by
  obtain ⟨v,obs⟩ := any
  have native := (Routed.realizes_iff owners Fin.valEmbedding ((family).layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) v _).mp obs.observed
  have same : v=(B.owned z).val := native_injective owners (native.trans (B.observes z).symm)
  exact same ▸ obs

end RoutingISA.Evaluator.SignedPrep.DeliveredBuilder

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)


/-- On the exact original prepared registers, the physical recovery witness
returned by the trace scanner belongs to the decoded route. No separate
identification or uniqueness premise on decoded selectors is required. -/
theorem PreparationFrame.sourceEquiv_owned_receipt (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let v := fun u => (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    let reached := ownedHistory ar (pub full.1) (mac full.1) (fun u => (v u).constants.val.2.1)
      (fun u => (v u).constants.val.2.2) (fun u => (v u).owned)
    (∃ v, ObservedOwned ar decl F.group reached owners raw.val v) →
      ObservedOwned ar decl F.group reached owners raw.val q.val.val := by
  intro full raw v reached
  let physical := (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
  have restored := F.sourceEquiv_owned_history fixed S B agree q reports
  change reached = _ at restored
  rw [restored]
  intro any
  have seen := (B raw).observedReceipt physical any
  simp only [physical,Equiv.apply_symm_apply] at seen
  exact seen

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedLeadDigits

/-! # Lead pin digits on the fixed source decoder -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
variable (limit burst : ℕ) (privateSize : TeamScales.width n (1/2)≤burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ PinStart.preCallSupport (fun x u => (B x u).start) id ext})
      (u : Fin (R+1)), let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u)
        (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
        node.start.bank node.memory node.pins node.used limit)


/-- The prepared source inverse recovers the original lead pin on every
reported tuple. The physical lead reader uses precisely this vector when
it signs the terminal packet for a guarded completion. -/
theorem PreparedHistoryDecoder.supportedLeadDigits (f : Issued) :
    let found := decoder.supported limit burst privateSize next Route Report routed
    let z := found.val.symm f
    List.ofFn (z.2 0).1=List.ofFn ((G.jointGuess (fun u => (args u).ibase) (fun u => (args u).hbase)
      (fun u => (args u).starbase)).symm f.1 0) := by
  obtain ⟨i,q,v,c,a⟩ := f
  exact (((decoder.supported limit burst privateSize next Route Report routed).property i q v c a).2 0).2

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
