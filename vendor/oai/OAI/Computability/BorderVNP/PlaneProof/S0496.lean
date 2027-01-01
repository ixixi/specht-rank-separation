module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0369

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePinnedSchedule

/-! # Pinned execution and rejection of the eleven-stage public schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open LocalRow CubeArena CubeHeaderInstall TeamContraction.JointHeader Transmission

variable {w R : ℕ}

/-- The exact success criterion, clock and written row inventory for the native schedule at one team. -/
def PublicSchedule (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (pins : Pins.Layout) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (m : Memory w)
    (ticks : ℕ) (pass : Prop) : Prop :=
  (pass → ∃ es t mt, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
    ReturnedWriters ar D pp lp owner decl group pins H ∧ traceCost es ≤ ticks) ∧
  (∀ {es t mt}, Runs pub mac (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) reg m es t mt → pass ∧
    ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg m es t mt,
      ReturnedWriters ar D pp lp owner decl group pins H)

/-- Charge of both real descriptor writers after the public cell and pair directories. -/
def writerTicks (dataCount groups : ℕ) : ℕ :=
  DataWriter.setup.slots+dataCount*(DataWriter.step.slots+1)+5+SharedRows.budget groups

variable {a : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin a.cells} {id : I ↪ ℕ} {widths : I → ℕ}
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base (D.directory pp lp)
local notation "num" => List.length (D.directory pp lp)

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule_with_sources (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass
            (fun z => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,test⟩ := beforeWriters_pinned pub f a old fresh gates outputs width off ell controls
    mac reg initialRAM G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget
    million scaled control pointers
  refine ⟨tr,mid,selected,run,cost,kept,?_⟩
  intro input group owner pass mass
  let Q := fun z : NatState => WriterSources a frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w
  have before : TestRun pub mac (.block (beforeWriters a.n (selectorWidth a.n a.K a.h))) reg initialRAM ticks pass Q := by
    by_cases good : declarationInRange rawDecl
    · have ix : axis.val = index := Nat.mod_eq_of_lt good.1
      exact (test mass).mono le_rfl Iff.rfl (fun z h => ⟨h.1,by simpa only [Q,decl,ix] using h.2⟩)
    · exact ⟨fun passed => (good passed.1).elim,fun path => (good ((test mass).sound path).1.1).elim⟩
  have axes : a.header.a = a.n+1 := by rw [shape]; rfl
  exact ⟨before,P.complete_schedule before (fun _ _ => rfl) low axes
    (fun passed p j => Nat.lt_succ_iff.mp (passed.1.2 p j)) rows fit⟩

/-- Execute the complete signed group schedule on the real raw directory publication.
The native decisions are precisely the decoded range, least coordinate and actual team capacities. -/
theorem SlottedWriter.pinned_schedule (P : SlottedWriter a D pp lp pins pub slotted base cell id widths)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : Broadcast a.n a.header.d a.header.cap) (R X : ℕ) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w a.header.d a.n a.header.blocks a.b a.h a.s
    let ext := jointFields (a.extension old) fresh G.length gates outputs width off ell a.header.d a.n a.header.blocks a.b a.h a.s
    let index := readCode (a.n+1) rawDecl.1
    let axis := Fin.ofNat (a.n+1) index
    let decl : LengthDeclaration a.n a.header.d := (axis,fun p j => readCode (a.header.cap+1) (rawDecl.2 p j))
    let wl := weightLayout a frame index
    let tl := teamLayout a R
    let labelTicks := labelPrefixCost frame (readings initialRAM)
    let ticks := ((labelTicks+publicBootCost a f.dst)+(minimumCost a.n+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks a frame
    BootPins pub f ext raw initialRAM → a.header=physical → frame+112 ≤ a.header.header → f.dst+raw.length ≤ a.header.header →
      2 ≤ a.header.d → 0 < a.header.blocks → 0 < bankWidth a.n a.b a.h a.K a.s → a.stop < 2^w →
      LabelPrefixFits frame w (readings initialRAM) → readings initialRAM (frame+11)=a.cells → f.teams=R+1 → a.teams=R+1 →
      (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w → controls+10 < a.header.header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=a.cellBank ∧
        readings initialRAM (controls+10)=a.cellStride →
      num+a.header.d.choose 2 ≤ a.maxRows →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelTicks ∧ (∀ x < a.publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage a f.dst (readings selected)
        let group := fun j : Fin a.header.d => TeamNative.owner R (wl.weight input) j.val
        let owner := a.receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        (declarationInRange rawDecl → (∑ i ∈ Finset.range a.header.d, wl.weight input i) < 2^w) →
          PublicSchedule a D pp lp owner decl group pins pub mac reg initialRAM (ticks+writerTicks num a.header.d) pass := by
  intro frame raw physical ext index axis decl wl tl labelTicks ticks boot shape low copied two blocks bank fit dirFit
    cellNum teams reserved budget million scaled control pointers rows
  obtain ⟨tr,mid,selected,run,cost,kept,full⟩ := P.pinned_schedule_with_sources f old fresh gates outputs width off ell controls
    mac reg G claims pad rawDecl R X boot shape low copied two blocks bank fit dirFit cellNum teams reserved budget million
    scaled control pointers rows
  exact ⟨tr,mid,selected,run,cost,kept,fun mass => (full mass).2⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepOwned

/-! # The owned-group fiber on its actual common row words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
open TeamContraction TeamRows Padding.Banks
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (owned_native)

variable {w R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

set_option quotPrecheck false in
local notation "Layout" => fun u : Fin (R+1) => ar.scanner (readings (pub u) 0) u.val decl.1.val ar.rowSelectorBits

/-- Actual owned-group histories starting after the cube constants have been installed. -/
abbrev OwnedRuns := ∀ u : Fin (R+1), Evaluator.Returns (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
  (pub u) (mac u) (bank u) (mem u)

/-- The joint scan, its physical bank outputs, and each team's original chronological trace. -/
def ownedHistory (z : OwnedRuns ar pub mac bank mem) : TeamRows.Returns (Fin (R+1)) ar w :=
  ⟨pub,mac,bank,mem,fun u => (z u).val.1,fun u => (z u).val.2.1,fun u => (z u).val.2.2,fun u => (z u).property⟩

/-- The two public parts of the encoding of an owned routed cube assignment. -/
abbrev Matching := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  (Routed.encode owners q).declaration=decl ∧ (Routed.encode owners q).shared=raw}

/-- True operand and arena conditions at the local scan entry, evaluated on
the specific complete assignment whose owned execution is being replayed. -/
def ownedFit (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) : Prop :=
  ∀ u : Fin (R+1), PhysicalSetup (l := Layout u)
    (bankData q.2 ar.header.packetBase ar.singleBank) (Fin.valEmbedding ∘ owners q.1) ar.powerBase ar.vertexBase
    ar.publicBase (ar.header.header+13) (ar.header.header+13+ar.header.entries) decl.2 (pub u) (mem u)

/-- On real physical input words, replay an assignment by its exact dispatcher tape.
The verified native computation constructs all the per-cell and vertex views. -/
theorem replay_owned (q : Matching ar owners decl raw) (ready : ownedFit ar owners decl pub mem q.val) :
    ∃ z : OwnedRuns ar pub mac bank mem, (ownedHistory ar pub mac bank mem z).observed ar decl raw = Routed.encode owners q.val := by
  have run (u : Fin (R+1)) := ownedGroups_physical_run (ready u) (mac u) (bank u)
  choose ev st m path tr _cost _image using run
  let z : OwnedRuns ar pub mac bank mem := fun u => ⟨(ev u,st u,m u),path u⟩
  refine ⟨z,Routed.Words.ext q.property.1.symm q.property.2.symm ?_⟩
  rw [Routed.encode_tapes owners Fin.valEmbedding Layout (fun _ => ar.header.packetBase)
    (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl)]
  funext u
  exact (tr u).2.1

/-- Every genuine owned-family return reads the private callback tapes of its
unique routed assignment. Conversely the installed physical operands run the
actual scanner once for every compatible assignment. -/
noncomputable def ownedEquiv
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val) :
    OwnedRuns ar pub mac bank mem ≃ Matching ar owners decl raw := by
  let F := ownedHistory ar pub mac bank mem
  let chosen (z : OwnedRuns ar pub mac bank mem) := (recover z).choose
  have encoded (z : OwnedRuns ar pub mac bank mem) : Routed.encode owners (chosen z) = (F z).observed ar decl raw :=
    (Routed.realizes_iff owners Fin.valEmbedding ((F z).layout ar Fin.valEmbedding decl)
      (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed
  let assign (z : OwnedRuns ar pub mac bank mem) : Matching ar owners decl raw :=
    ⟨chosen z,congrArg Routed.Words.declaration (encoded z),congrArg Routed.Words.shared (encoded z)⟩
  refine Equiv.ofBijective assign ⟨?_,?_⟩
  · intro x y eq
    have e : chosen x = chosen y := congrArg Subtype.val eq
    have obs := (encoded x).symm.trans ((congrArg (Routed.encode owners) e).trans (encoded y))
    funext u
    have tape := congrArg (fun z => z.tapes u) obs
    obtain ⟨he,hr,hm⟩ := DiagonalResidueRAM.unique_returns ((TeamRows.ownedGroups ..).program_tag_native (owned_native ..))
      (x u).property (y u).property (tail := []) (tail' := []) (congrArg (· ++ []) tape)
    exact Subtype.ext (Prod.ext he (Prod.ext hr hm))
  · intro q
    obtain ⟨z,obs⟩ := replay_owned ar owners decl raw pub mac bank mem q (ready q)
    have eq := (encoded z).trans obs
    have inj : Function.Injective (Routed.encode (b := ar.b) (s := ar.s) owners) := by
      intro x y he
      exact (Routed.wordsEquiv owners ar.b ar.s).injective (Subtype.ext he)
    exact ⟨z,Subtype.ext (inj eq)⟩

/-- The native tape, routed row words, physical end banks, real word-level
completion and cost bounds of the assignment selected by the bijection. -/
theorem ownedEquiv_receipt
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    let q := (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val
    ObservedOwned ar decl (owners q.1) (ownedHistory ar pub mac bank mem z) owners raw q :=
  (recover z).choose_spec

/-- The decoded assignment reproduces the original common rows and each team's
actual private callback tape, including the declared axis and all row totals. -/
theorem ownedEquiv_observed
    (recover : ∀ z : OwnedRuns ar pub mac bank mem, ∃ q, ObservedOwned ar decl (owners q.1)
      (ownedHistory ar pub mac bank mem z) owners raw q)
    (ready : ∀ q : Matching ar owners decl raw, ownedFit ar owners decl pub mem q.val)
    (z : OwnedRuns ar pub mac bank mem) :
    Routed.encode owners (ownedEquiv ar owners decl raw pub mac bank mem recover ready z).val =
      (ownedHistory ar pub mac bank mem z).observed ar decl raw := by
  let F := ownedHistory ar pub mac bank mem z
  change Routed.encode owners (recover z).choose=F.observed ar decl raw
  exact (Routed.realizes_iff owners Fin.valEmbedding (F.layout ar Fin.valEmbedding decl)
    (fun _ => ar.header.packetBase) (fun _ => ar.singleBank) (fun _ => rfl) (fun _ => rfl) _ _).mp
      (recover z).choose_spec.observed

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepArguments

/-! # Realization of the complete sparse argument builder on physical data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock CellDispatch CompactMachine DiagonalTallyCellReports

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The supplemental splice, sparse exterior construction and typed serialization
all return on their actual chronological memory images. -/
theorem sparseCall_returns {s : Bank w} {m : Memory w} (src : SparseCallInput pub m) :
    Nonempty (Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s m) := by
  let patched := CellPacket.Supplement.Batch.written m src.merge src.count
  obtain ⟨xs,u,first,_,_,_⟩ := CellPacket.Supplement.Batch.entry_run (pub := pub) (mac := mac) s m src.merge
    src.frame src.pointer src.length src.base src.indirect src.taskRoom src.controlRoom src.source src.apart
  obtain ⟨ys,v,mv,second,_,updated,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) u patched
    src.layout src.owned src.root src.loaded (src.root ▸ src.frame) src.header src.initial src.independent
  have equal : mv=src.compressed := funext fun i => Fin.ext (congrFun (updated.trans src.image.symm) i)
  subst mv
  obtain ⟨zs,z,last,_,_⟩ := TypedBatch.entry_run pub mac v src.compressed src.tasks src.typed.frame src.typed.width
    src.typed.base src.typed.length src.typed.space src.typed.allocated src.typed.stored src.typed.room
  exact ⟨⟨(_,_,_),first.seq (second.seq last)⟩⟩

/-- Actual fitted public inputs of the argument writers, at the post-report memory.
The first phase publishes the bucket directory. The task builder reads from its
return and writes the pure published memory used by the three final stages. -/
structure ArgumentInput (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- The real sparse rows and stable bucket on the post-report memory. -/
  fragments : FragmentDirectoryInput pub m
  /-- The native seven-word task directory and arena addresses. -/
  tasks : TypedTaskBuilder.Layout
  frame : (pub 0).val=tasks.frame
  fields : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Fields (readings x.val.2.2)
  room : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, tasks.Room (readings x.val.2.2) w
  /-- Supplemental and compressed task inputs on the published builder memory. -/
  sparse : ∀ x : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m, ∀ result : Memory w,
    readings result=tasks.published (readings x.val.2.2) → SparseCallInput pub result

/-- The native code, including the six sparse fragments, supplies the entire
serializer return from its actual numeric and memory conditions. -/
theorem arguments_returns {s : Bank w} {m : Memory w} (src : ArgumentInput pub mac s m) :
    Nonempty (Returns arguments pub mac s m) := by
  let fr := src.fragments
  obtain ⟨a,v,mv,ra,_,_⟩ := fragmentDirectory_run pub mac s m fr.layout fr.bucket fr.control fr.loaded fr.fit
    fr.base fr.rows fr.cells fr.room fr.header fr.frame fr.controlRoom
  let first : Returns (.seq FragmentRows.program FragmentBucket.program) pub mac s m := ⟨(a,v,mv),ra⟩
  obtain ⟨b,z,mz,rb,_,im⟩ := TypedTaskBuilder.program_run pub mac v mv src.tasks src.frame (src.fields first) (src.room first)
  let second : Returns TypedTaskBuilder.program pub mac v mv := ⟨(b,z,mz),rb⟩
  obtain ⟨endRun⟩ := sparseCall_returns (s := z) (mac := mac) (src.sparse first mz im)
  exact ⟨argumentVisitsEquiv pub mac s m ⟨first,second,endRun⟩⟩

/-- On these physical allocations every report contributes exactly one preparation
return. The checked per-cell report fiber therefore needs no accepted-tail predicate. -/
noncomputable def fittedReportTailEquiv {s : Bank w} {m : Memory w} (d : Returns controls pub mac s m)
    {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor} {description : ℕ}
    (seed : PreparedReportInput pub d.val.2.2 cs q description)
    (fitted : ∀ rows : ReportAssignments cs, let r := assignedReportReturnEquiv seed mac d.val.2.1 rows
      ArgumentInput pub mac r.val.2.1 r.val.2.2) :
    LocalTail pub mac s m ≃ ReportAssignments cs :=
  allReportTailEquiv pub mac d seed fun rows => arguments_returns (fitted rows)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDeploymentBase

/-! # The signed processor's initial ordinary operands before any public profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM Crossing TeamScales TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamSite Packing.RoutingOutputs
open PackedHistoryCircuit
open FieldProcessor (Scale freeWidth)
open scoped Classical
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

variable {D m : ℕ} {F K : Type} [Field F] [Field K] (paid : PaidIdentity F D m) (cube : FixedCube K)
    {n R r w ec : ℕ} {α ξ : ℝ}
    (geo : Scale (cube.signedSiteProgram paid) ((withStartup (signedBody (cube.cubeID paid))).slots+1)
      64 32 α ξ r n R w ec)
    (A : StartupArena) (task : SignedTaskArena.Layout) (origin inputs guesses gates : ℕ)
local notation "siteProgram" => Code.program (signedProgram (cube.cubeID paid))
local notation "lib" => siteLibrary SparseExterior.driver
local notation "clockMark" => fun _ : Fin 8 => some false

/-- Every team starts with the original fixed timed program, its true input
and gate ranges, empty registers, and the same reserved geometry output.
The startup literal subsequently supplies each team's field and reference packet. -/
noncomputable def FixedCube.signedTaskData :
    SiteData R r 64 32 w (freeWidth (cube.signedSiteProgram paid) α 32 64 r w n) :=
  TimedProcessor.scaleData siteProgram lib clockMark geo
    (fun _ => task.ordinary A origin 0 inputs guesses gates (fun _ => 0))
    (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

local notation "data" => cube.signedTaskData paid geo A task origin inputs guesses gates
local notation "blank" => TimedProcessor.scaleData siteProgram lib clockMark geo
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)

/-- This is the signed task overlay used by the lead reader and private calls.
The time and private burst limits are the selected physical integers. -/
theorem FixedCube.signedTaskData_actual :
    data = SignedTaskArena.withOrdinary blank (fun _ => task) A (fun _ => origin) (fun _ => 0)
      (fun _ => inputs) (fun _ => guesses) (fun _ => gates) ∧
    (data).limit.val = ticks ξ r n ∧ (data).burst.val = TeamScales.width n (1/2:ℝ) :=
  ⟨rfl,rfl,rfl⟩

/-- The same ordinary boot operands select the actual geometry's cable array
and its demand stream, as well as the residue circuit's entry word. -/
theorem FixedCube.signedTaskData_publication (u : Fin (R+1)) :
    (data).publicWords u = core (withDemandBase
      (task.routeBank A.frame (fun j : Arg => if j = 20 then TeamTapeInputEmit.word w (task.entry w inputs guesses gates) else 0)) A.next)
      origin task.cube.cables task.cube.cells := by
  funext j
  fin_cases j <;> rfl

end Diagonal

end BorderVNP
end Computability
end OAI

end
