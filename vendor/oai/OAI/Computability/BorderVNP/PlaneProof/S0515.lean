module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0326
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0198

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedGeometryReturn

/-! # Readback on each returning geometry prefix of the physical pin start -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins
open RoutingISA.CompactMachine PackedHistoryCircuit DiagonalResidueRAM CellMacro.Generator BorderVNP.Cube.Tally

variable {R r t d link inner n w : ℕ} {Edge : Type} {gen : Fragment IO}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {live : Fin d → Bool} {wire : Exterior R r link → Bool} {u : Fin (R+1)}
    (B : BootedPinStart gen G pub regs args live wire u)
local notation3 (prettyPrint := false) "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
local notation3 (prettyPrint := false) "installed" => install gen n mac
local notation3 (prettyPrint := false) "L" => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "f" => G.transferFrame u (args u).header (args u).dst
local notation3 (prettyPrint := false) "F" => G.processorFields u live wire (args u).ibase (args u).hbase (args u).starbase
local notation3 (prettyPrint := false) "initial" => processorMemory F w

/-- The true full returning startup obtained from this specific reconstructed
geometry. Every fact about the memory of all complete profile returns can be
used at this local prefix, including publication of a typed frozen packet. -/
theorem BootedPinStart.fullGeometryReturn (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial, run.val.2 = geo.val.2 := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨_,_,pre,head,_,start,copy⟩ := Runs.seq_iff.mp boot
  let es := dispatchPrefix f B.memory pre head ++ ((B.pins g).val.1 ++ geo.val.1)
  exact ⟨⟨(es,geo.val.2),(evaluation_startup_iff f pinGeometry start copy B.stable B.positive).mpr
    ⟨_,rfl,(B.pins g).property.seq geo.property⟩⟩,rfl⟩

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0481 (before_iff)

/-- Every successful pre-call visit contains this local reconstruction, the
following publisher, and the ensuing group scheduler on its actual memory.
The corresponding full booted return has precisely the reconstruction result. -/
theorem BootedPinStart.preparedGeometryReturn {dim box lanes selectors symbols : ℕ}
    (id : BorderVNP.Cube.TableEntry dim box lanes selectors symbols → ℕ) (prep : B.start.Prefix id) :
    let g := prep.1
    let visit := (SignedPrep.visitsEquiv id (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2).symm prep.2
    ∃ geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2,
    ∃ run : Returns (withStartup pinGeometry) (pub u) installed (regs u) initial,
    ∃ write : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) installed geo.val.2.1 geo.val.2.2,
    ∃ groups : Returns (scheduleGroups dim (selectorWidth dim selectors lanes)) (pub u) installed write.val.2.1 write.val.2.2,
      run.val.2=geo.val.2 ∧ visit.profile.val.2=groups.val.2 ∧
      visit.profile.val.1=geo.val.1++(write.val.1++groups.val.1) := by
  intro g visit
  obtain ⟨bank,mem,trace,tail,events,reconstruct,rest⟩ :=
    Runs.seq_iff.mp ((before_iff dim (selectorWidth dim selectors lanes)).mp visit.profile.property)
  obtain ⟨next,published,descs,sched,rfl,write,groups⟩ := Runs.seq_iff.mp rest
  let geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2 :=
    ⟨(trace,bank,mem),reconstruct⟩
  obtain ⟨run,state⟩ := B.fullGeometryReturn g geo
  exact ⟨geo,run,⟨(descs,next,published),write⟩,⟨(sched,visit.profile.val.2),groups⟩,state,rfl,events⟩

/-- Read the actual reconstruct result using the profile run for the same pin digits.
The clock includes the selected pin prefix and the real boot, and the returned memory
is compared to the pin start's own snapshot even if the profile enumerator obtained
its boot trace independently. -/
theorem BootedPinStart.geometryReadback
    (profile : (Fin (L).guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) installed (regs u) initial)
    (stream : ∀ g, (profile g).val.1.flatMap TeamRAM.Event.choices = List.ofFn g)
    {header : List Bool} {packet : ReferencePacket w d} {next : ℕ}
    (memory : ∀ g, ∃ trace z saved, Runs (pub u) installed JointHeader.bootHeader (regs u) initial trace z saved ∧
      JointHeader.BootHeaderState F f (args u).advice packet (pub u) header z saved ∧
      ∀ i < next, (profile g).val.2.2 i = Pins.preparedMemory L (extendGuess g) saved (L).count i)
    (g : Fin (L).guessWidth → Bool)
    (geo : Returns GeometryAdvice.reconstruct (pub u) installed (B.pins g).val.2.1 (B.pins g).val.2.2) :
    (profile g).val.2 = geo.val.2 ∧
    B.used + traceCost (B.pins g).val.1 + traceCost geo.val.1 = traceCost (profile g).val.1 ∧
    JointHeader.BootHeaderState F f (args u).advice packet (pub u) header B.out B.memory ∧
    ∀ i < next, geo.val.2.2 i = Pins.preparedMemory L (extendGuess g) B.memory (L).count i := by
  have boot : Runs (pub u) installed JointHeader.bootHeader (regs u) initial B.trace B.out B.memory := by
    rw [←siteLibrary_installed gen n]
    exact B.boot
  obtain ⟨eqn,_,cost⟩ := profile_at_pin_return f boot B.stable B.positive B.pins
    (fun a => (B.outputs a).1) profile stream g geo
  obtain ⟨tr,z,saved,runs,headerState,keep⟩ := memory g
  obtain ⟨_,registers,mem⟩ := boot.unique_of_deterministic (by decide) runs
  exact ⟨eqn,cost.symm,registers ▸ mem ▸ headerState,fun i hi => eqn ▸ mem ▸ keep i hi⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointVisitCalls

/-! # The private-call state at the end of an actual joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM BorderVNP.Cube TeamContraction CompactMachine CellMacro.Generator
open TeamContraction.ProcessorSlots

variable {R n w d b h K s : ℕ} (id : TableEntry d b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines

/-- The original full pre-call return and its last argument visit have the
same register and memory contents. -/
theorem visits_state {u} (p : (U u).Prefix id) : p.2.val.2=(visits id U p).arguments.val.2 := by
  have eq := SignedPrep.visitsEquiv_outState id (U u).pub mac(u) (visits id U p)
  simpa only [visits,Equiv.apply_symm_apply] using eq

/-- The very same private-call trace starting from the last actual argument
visit, with the same returned bank, memory and instruction transcript. -/
def callAtArguments {u} (p : (U u).Prefix id)
    (call : Returns callOwnedCells (U u).pub mac(u) p.2.val.2.1 p.2.val.2.2) :
    let v := visits id U p
    Returns callOwnedCells (U u).pub mac(u) v.arguments.val.2.1 v.arguments.val.2.2 :=
  ⟨call.val, by rw [← visits_state id U p]; exact call.property⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorRouteScheduleOwners

/-! # Advertised group ownership on the finite field network

The native histogram uses the advertised crossing lengths and the actual sparse delivery
columns. At the public cell enumeration the label scan picks the same labels as the mean
packet plan. Consequently the greedy team for each group agrees before the shared payload
has been checked. Vacant rows and deliveries of width zero make no contribution.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex

variable {l : Layout} {dir : LabelIndex.Layout} {before : ℕ → ℕ} {ep : Endpoints dir before}
variable {D n : ℕ} {P : Type*} {bits : P → ℕ} {C : Type} [Fintype C] [DecidableEq C]
variable {A : Type*} [Fintype A]

/-- Each native delivery contributes its exact width to the selected coordinate of
its original receiving cell. This includes zero-width rows with relocated dummy endpoints. -/
theorem directory_incoming_eq (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (size : A → ℕ)
    (number : C ≃ Fin dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount} (place : RowPlacement (networkRows N cell recv size)
      (fromTables dir before ep) number (edgeOrd.sumMap dataOrd)) (cells : l.cells=dir.cells)
    (positive : 0 < l.groups) (axis : Fin (n+1)) (s : Fin l.groups) :
    incomingWidth (directoryLabel cells positive ep n) (directoryRecv cells ep)
        (fun j => (deliveryAt dir before j.val).2) axis s =
      incomingWidth (meanPackedLabel N cell recv size ((List.finRange dir.cells).map number.symm) n l.groups positive)
        recv size axis s := by
  symm
  apply Fintype.sum_of_injective dataOrd dataOrd.injective
  · intro j miss
    have zero := place.unused (.inr j) (by
      rintro ⟨e|a,eq⟩
      · contradiction
      · exact miss ⟨a,Sum.inr.inj eq⟩)
    change (deliveryAt dir before j.val).2=0 at zero
    simp [zero]
  · intro a
    have row := place.live (.inr a)
    change rowEquivalent (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
      (.delivery (number (recv a)) (size a)) at row
    rcases row with eq | ⟨zs,zt⟩
    · obtain ⟨dst,sz⟩ := Traffic.delivery.inj eq
      have key : finCongr cells (directoryRecv cells ep (dataOrd a)) = number (recv a) :=
        Fin.ext (congrArg Fin.val dst)
      simp only [directoryLabel,key,sz,decoded_tableCodes N cell recv size dir before ep number place]
    · change (deliveryAt dir before (dataOrd a).val).2=0 at zs
      change size a=0 at zt
      simp [zs,zt]

end Cube.GroupWeights

namespace FiniteDiagonal.FieldRawLayout

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.GroupWeights Cube.LabelIndex Cube.Tally
open RoutingISA RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader
open VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0232 (loads_congr)

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R header profile cells cables maxRows stride : ℕ)
local notation "ar" => planArena L R header profile cells cables maxRows stride

/-- The native schedule on any in-range advertised declaration uses exactly the greedy
teams of the finite field plan. The placement refers to the original public RAM and the
label/interval run is the one returned by the public scheduling prefix. -/
theorem pinned_declared_team (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell : ℕ)
    (reg : Bank w) (mem : Memory w) (G : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (rawDecl : L.Declaration) {log mid selected}
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg mem log mid selected) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let dir := LabelIndex.layout frame (readings mem)
    let input := powerHeaderImage ar f.dst (readings selected)
    BootPins pub f ext raw mem → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ positive : 0 < L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings mem), readings mem (frame+11)=cells →
      declarationInRange rawDecl →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings mem) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm) L.dimension L.alphabet positive →
      (fun g : Fin L.alphabet => TeamNative.owner R ((weightLayout ar frame index).weight input) g.val) =
        declaredTeam ar decl L.label V.recv V.dataWidth R := by
  intro frame raw physical ext index axis decl dir input boot shape low copied positive blocks bank stop fit count
    valid number edgeOrd dataOrd placement labels
  obtain ⟨_,_,out,first,_,_,_,decoded⟩ := labelBoot_pinned pub f ar old fresh gates outputs width off ell
    mac reg mem G claims pad rawDecl boot shape low copied positive blocks bank stop fit
  have same := (first.unique_of_deterministic (by decide) run).2.2
  subst out
  obtain ⟨_,endRegs,endMem,_,_,read⟩ := decoded.complete valid
  have alphabetFit : (ar).alphabet < 2^w := by
    have bound : (ar).alphabet ≤ (ar).alphabet^2 := by
      rw [pow_two]; exact Nat.le_mul_of_pos_right _ (pow_pos positive _)
    obtain ⟨_,_,_,_,host,rec,pair,lim⟩ := (ar).writer_order
    omega
  let wl := weightLayout ar frame axis.val
  have image := groupImage_pinned pub mac f ar old fresh G.length gates outputs width off ell reg mem boot run
    fit stop alphabetFit count positive axis rawDecl (.ofWords endRegs endMem) read
  have weights (g : Fin L.alphabet) :
      wl.weight input g.val=declarationWeight L.blocks L.bitWidth L.alternatives L.copies decl L.label V.recv V.dataWidth g.val := by
    rw [image.weight_eq g]
    simp only [declarationWeight,dite_eq_left g.isLt,Fin.eta]
    apply congrArg (fun k => TeamNative.scaledWeight (incidentWidth L.blocks L.alternatives L.copies decl g) k
      (groupRaw (L.blocks*(L.copies*L.bitWidth)) axis g))
    exact (directory_incoming_eq N L.cell V.recv V.dataWidth number placement (l:=wl) count.symm positive axis g).trans
      (congrArg (fun lab => incomingWidth lab V.recv V.dataWidth axis g) labels.symm)
  have ordinal : axis.val=index := Nat.mod_eq_of_lt valid.1
  rw [← ordinal]
  funext g
  apply congrArg firstMinimum
  exact loads_congr R g.val _ _ (fun j hj => weights ⟨j,hj.trans g.isLt⟩)


open RoutingISA.Evaluator RoutingISA.Transmission

variable {dirLayout : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
variable {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
variable {I : Type*} [Fintype I] {cell : I → Fin cells} {id : I ↪ ℕ} {sizes : I → ℕ}
local notation "rows" => Packing.Directory.Layout.directory dirLayout pp lp
local notation "initialRAM" => Packing.Directory.ISA.publish slotted (Fin.val (pub 0)) base rows

/-- Run the complete native scheduling and descriptor-writing program at the declared
teams of the field network. Out-of-range candidates have no schedule return, even if
some decoded coordinate is represented by a wrapped machine index. -/
theorem field_schedule (placement : SlottedWriter ar dirLayout pp lp pins pub slotted base cell id sizes)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (mac : TeamOpcode.Macros w 8) (reg : Bank w) (G : List Bool) (claims : List (List Bool)) (pad X : ℕ)
    (rawDecl : L.Declaration) :
    let frame := (pub 0).val
    let raw := padded (spelling (G++DeclarationBits.spelling rawDecl) claims) pad
    let physical := geometryInputs fresh G.length gates outputs width w L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let ext := jointFields ((ar).extension old) fresh G.length gates outputs width off ell L.alphabet L.dimension L.blocks L.bitWidth L.copies L.supply
    let index := readCode (L.dimension+1) rawDecl.1
    let axis := Fin.ofNat (L.dimension+1) index
    let decl : LengthDeclaration L.dimension L.alphabet := (axis,fun p j => readCode ((ar).header.cap+1) (rawDecl.2 p j))
    let group := declaredTeam ar decl L.label V.recv V.dataWidth R
    let dir := LabelIndex.layout frame (readings initialRAM)
    let wl := weightLayout ar frame index
    let tl := teamLayout ar R
    let ticks := ((labelPrefixCost frame (readings initialRAM)+publicBootCost ar f.dst)+(minimumCost L.dimension+
      (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+
        (TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+directoryTicks ar frame
    BootPins pub f ext raw initialRAM → (ar).header=physical → frame+112 ≤ header → f.dst+raw.length ≤ header →
      ∀ alphabet : 2 ≤ L.alphabet, 0 < L.blocks → 0 < bankWidth L.dimension L.bitWidth L.copies L.alternatives L.supply →
      (ar).stop < 2^w → ∀ fit : LabelPrefixFits frame w (readings initialRAM), readings initialRAM (frame+11)=cells →
      f.teams=R+1 → (old 0).val=X → 1000000 < 2^w → 1000000*X*(R+1) < 2^w →
      controls+10 < header →
      readings initialRAM (frame+92)=controls ∧ readings initialRAM (controls+9)=(ar).cellBank ∧
        readings initialRAM (controls+10)=(ar).cellStride →
      0 < dirLayout.processors → 0 < dirLayout.block → dirLayout.fields ≤ 2 →
      1000000*((ar).stop+3*dirLayout.teams*(dirLayout.processors*dirLayout.literal))+2*(ar).stop < 2^w →
      (rows).length+L.alphabet.choose 2 ≤ maxRows →
      ∀ (number : L.Cell ≃ Fin dir.cells) (edgeOrd : N.CrossingEdge L.cell ↪ Fin dir.cableCount)
        (dataOrd : V.Operand ↪ Fin dir.deliveryCount),
      RowPlacement (networkRows N L.cell V.recv V.dataWidth) (fromTables dir (readings initialRAM) fit.endpoints)
        number (edgeOrd.sumMap dataOrd) →
      L.label = meanPackedLabel N L.cell V.recv V.dataWidth ((List.finRange dir.cells).map number.symm)
        L.dimension L.alphabet (by omega) →
      ∃ tr mid selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg initialRAM tr mid selected ∧
        traceCost tr ≤ labelPrefixCost frame (readings initialRAM) ∧
        (∀ x < (ar).publicBase, readings selected x=readings initialRAM x) ∧
        let input := powerHeaderImage ar f.dst (readings selected)
        let owner := (ar).receivingOwner frame axis R input
        let pass := declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ capacities wl tl X input
        TestRun pub mac (.block (beforeWriters L.dimension (selectorWidth L.dimension L.alternatives L.copies))) reg initialRAM
          ticks pass (fun z => WriterSources ar frame controls f.team R decl group (readings pub) input (readings initialRAM) z.mem w) ∧
        PublicSchedule ar dirLayout pp lp owner decl group pins pub mac reg initialRAM
          (ticks+writerTicks (rows).length L.alphabet) pass := by
  intro frame raw physical ext index axis decl group dir wl tl ticks boot shape low copied two blocks bank stop
    fit count team budget million scaled control pointers processors block fields rawRoom rowRoom number edgeOrd dataOrd
    traffic labels
  obtain ⟨tr,mid,selected,run,clock,keep,before,full⟩ := placement.raw_schedule f old fresh gates outputs
    width off ell controls mac reg G claims pad rawDecl R X boot shape low copied two blocks bank stop fit count team rfl
    budget million scaled control pointers processors block fields rawRoom rowRoom
  refine ⟨tr,mid,selected,run,clock,keep,?_⟩
  intro input owner pass
  by_cases valid : declarationInRange rawDecl
  · have same := V.pinned_declared_team R header profile cells cables maxRows stride pub mac f old fresh gates outputs
      width off ell reg initialRAM G claims pad rawDecl run boot shape low copied (by omega) blocks bank stop fit count
      valid number edgeOrd dataOrd traffic labels
    change (fun g : Fin L.alphabet => TeamNative.owner R (wl.weight input) g.val)=group at same
    rw [← same]
    exact ⟨before,full⟩
  · exact ⟨⟨fun h => (valid h.1).elim, fun h => (valid (before.sound h).1.1).elim⟩,
      fun h => (valid h.1).elim, fun h => (valid (full.2 h).1.1).elim⟩

end FiniteDiagonal.FieldRawLayout

namespace FiniteDiagonal.FieldPacketPlan

open Crossing _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Diagonal

/-- The plan used by the actual ascending mean scan satisfies the label identity
in the advertised-team schedule at its original, possibly permuted cell numbers. -/
theorem meanPlan_directory_labels {D m d cells : ℕ} {P : Type} {bits : P → ℕ} {F : Type*} [Field F]
    {C A : Type} [Fintype C] [DecidableEq C] [Fintype A] (N : Network D P bits)
    (cell : N.Site → C) (recv : A → C) (size : A → ℕ) (edgeOrd : N.CrossingEdge cell ≃ Fin m)
    (cs : List C) (unique : cs.Nodup) (cover : cs.toFinset=Finset.univ) (cube : FixedCube F)
    (positive : 0<d) {W : ℝ} {M : ℕ} (budget : PackedLabelBudget N cell recv size W M (d^(cube.pred+1)))
    (number : C ≃ Fin cells) (ascending : (List.finRange cells).map number.symm=cs) :
    (meanPlan N cell recv size edgeOrd cs unique cover cube positive budget).label =
      meanPackedLabel N cell recv size ((List.finRange cells).map number.symm) cube.pred d positive := by
  rw [ascending]
  rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorProducedCellMemory

/-! # The finite task's descriptor marker span and private prepass memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing.Inherited FrozenTape CellSparse Packet CellPacketGeometry.LiveWords

/-- The fixed chunk-label count is exactly the live physical reference count
after the row anchors regroup the site words. -/
theorem directory_chunk_count {R B U V O E Q : Type} {a C cap d t : ℕ}
    (S : FrozenTape.Schema R B) (L : FrozenTape.Schema U V) (boxes : Fin a → List (Source.Box O))
    (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
    (pointer : O → Q) :
    (template S L boxes sh lh priv rep).chunkLabels.length=
      ((directory S L boxes sh lh priv rep args x y cells off box).referenceRows pointer).length := by
  let T := template S L boxes sh lh priv rep
  let owner := cellOf S L x y cells
  let fields := fun i => scalarArgs (cap:=cap) S L x y off box ((roster a S L).get i)
  let D := T.directory owner args fields
  simpa only [directory,T,owner,fields,D,List.length_map] using congrArg List.length
    ((T.chunkLabels_eval owner args fields pointer).trans (D.regroup_owners (anchor S L x y) pointer).symm)

end CellPacketGeometry.History

namespace CellPacketGeometry.History.Native

open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords
open RoutingISA RoutingISA.CellPacket RoutingISA.CellPacket.Supplement RoutingISA.TypedTaskBuilder

variable {O : Type}

/-- The immutable prefix and its last four reserved triples have the full actual
descriptor span, even for the spare cell or an original site with an empty body. -/
theorem CellMemory.descriptor_span {p : Placed O} {geom exclusive : ℕ} {mem : ℕ → ℕ}
    (h : CellMemory p geom exclusive mem) : exclusive=p.descriptorBase+3*(p.parts.length+3) := by
  rw [h.endAddress,CellPacket.descriptors_length,Supplement.prefixChunks,Source.chunks_length]
  simp only [Supplement.prefixParts,Placed.parts,Source.plan,List.length_cons,List.length_append,List.length_map,
    List.length_nil]
  omega

/-- Changing the receiving, scratch, and burst pointers of the typed native row
preserves its entire immutable prepass image at the actual start descriptor. -/
theorem CellMemory.atTask {c geom exclusive : ℕ} {mem : ℕ → ℕ} (l : CellControlRows.Layout)
    (src : ℕ → ℕ) (p : ℕ → Placed O) (h : CellMemory (p c) geom exclusive mem)
    (base : l.sorted+src (l.sorted+l.padded+c)+1=(p c).descriptorBase) :
    CellMemory (l.atCell src p c) geom exclusive mem := by
  refine ⟨?_,h.prefixWords,h.geometry,h.count,?_,?_⟩
  · change WordsAt mem (l.sorted+src (l.sorted+l.padded+c)+1) _
    rw [base]
    exact h.prefixDescriptors
  · change WordsAt mem ((l.sorted+src (l.sorted+l.padded+c)+1)+_) _
    rw [base]
    exact h.tail
  · change exclusive=(l.sorted+src (l.sorted+l.padded+c)+1)+_+12
    rw [base]
    exact h.endAddress

variable {a C pb db dest hdr : ℕ} {E : Type}
    (G : SiteWords.Directory (Fin a) O (C+1)) (ptr : O → E)
    (fit : C+1+G.words.length+(C+1) ≤ 2^pb)
    (space : C+1+(Schema.coords (G.referenceRows ptr).length).length+(C+1) ≤ 2^db)
    (mem : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
    (ext scratch burst : Fin (C+1) → ℕ) (external : Fin (C+1) → List Bool)
local notation3 (prettyPrint := false) "places" => atRanges (dest:=dest) (H:=hdr) G ptr fit space mem slot fs
  ext scratch burst external
local notation3 (prettyPrint := false) "p" => Terminal.placeAt places
local notation3 (prettyPrint := false) "geometry" => fun c => (p c).publicBase+((Supplement.prefixParts (p c)).flatMap Part.publicBuffer).length
local notation "desc" => descriptorBank dest pb

/-- The public slice for every real or spare slot ends no later than its
descriptor bank. Its payload is a sublist of the first padded rectangle and
the inverse marker rank is a genuine index of that same rectangle. -/
theorem atRanges_public_end
    (rank : ∀ j : Fin (2^pb), mem (dest+(2^pb+j.val))<2^pb) (c : Fin (C+1)) :
    (places c).publicBase+((places c).parts.flatMap Part.publicBuffer).length≤descriptorBank dest pb := by
  have words := congrArg List.length (publicArray G fit c)
  simp only [List.length_map] at words
  have bound : ((places c).parts.flatMap Part.publicBuffer).length≤2^pb := by
    rw [←show ((CellSparse.Packet.Source.plan (G.privateWires c) (G.cellBoxes c) (G.cellRecords c)
      (G.reports c)).flatMap Part.publicBuffer).length=((places c).parts.flatMap Part.publicBuffer).length from rfl,
      ←words]
    exact (List.length_filter_le ..).trans_eq (List.length_finRange)
  have left := rank (Markers.start fit c)
  change dest+mem (dest+(2^pb+(Markers.start fit c).val))+1+_ ≤ dest+(2^pb+2^pb)
  omega

variable (l : CellControlRows.Layout) (src : ℕ → ℕ) (sorted : l.sorted = descriptorBank dest pb)
    (padded : l.padded=2^db) (stops : l.stops=C+1+(Schema.coords (G.referenceRows ptr).length).length)
    (markers : ∀ j : Fin (2^db),
      src (descriptorBank dest pb+(2^db+j.val))=mem (descriptorBank dest pb+(2^db+j.val)))

include sorted padded markers stops in
/-- The native task scans the same descriptor markers as the returned geometry,
including the spare marker. At each reached row it sees all prefix descriptors,
public words, record/report words and reserved triples at the producer's own
rebased addresses. Only the two marker banks need to survive the typed writes. -/
theorem atRanges_produced_memory
    (memory : ∀ c, CellMemory (places c) ((places c).publicBase+((Supplement.prefixParts (places c)).flatMap Part.publicBuffer).length)
      (desc+mem (desc+(2^db+(Markers.stop space c).val))) mem) :
    (∀ c : Fin (C+1), src (l.sorted+l.padded+(l.stops+c.val))-src (l.sorted+l.padded+c.val)-1 =
      3*((places c).parts.length+3)) ∧
    ∀ (i : ℕ) (c : Fin (C+1)), globalCell l.toLayout src i = c.val →
      let owned := Batch.produced l src p geometry (fun _ => []) i
      CellMemory owned.placed owned.geometry (l.sorted+src (l.sorted+l.padded+(l.stops+c.val))) mem := by
  have lo (c : Fin (C+1)) : src (l.sorted+l.padded+c.val)=mem (desc+(2^db+(Markers.start space c).val)) := by
    simpa only [sorted,padded,Nat.add_assoc,Markers.start] using markers (Markers.start space c)
  have hi (c : Fin (C+1)) : src (l.sorted+l.padded+(l.stops+c.val))=mem (desc+(2^db+(Markers.stop space c).val)) := by
    simpa only [sorted,padded,stops,Nat.add_assoc,Markers.stop] using markers (Markers.stop space c)
  have base (c : Fin (C+1)) : l.sorted+src (l.sorted+l.padded+c.val)+1=(places c).descriptorBase := by
    rw [lo,sorted]
    rfl
  constructor
  · intro c
    have h := (memory c).descriptor_span
    rw [←base,←hi,←sorted] at h
    omega
  · intro i c heq owned
    have cast : p c.val=places c := congrArg places (Fin.ext (Nat.min_eq_left (Nat.le_of_lt_succ c.isLt)))
    change CellMemory (l.atCell src p (globalCell l.toLayout src i)) (geometry (globalCell l.toLayout src i)) _ _
    rw [heq]
    apply CellMemory.atTask
    · rw [hi,sorted]
      dsimp only
      rw [cast]
      exact memory c
    · rw [cast]
      exact base c

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
