module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public import OAI.Computability.BorderVNP.PlaneProof.S0539
public import OAI.Computability.BorderVNP.PlaneProof.S0549B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalWriterProfileClock

/-! # The two front windows of a team's paid writer on its calibrated route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical TeamContraction ScheduleClock

/-- Use the paid writer at the paired placement/directory scan's own
registers and RAM, including the four native words in its clock. -/
theorem HeaderWriterReceipt.scheduleAt
    {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {R w : ℕ}
    {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {pins : Pins.Layout} {f : BroadcastFrame} {pub : Arg → Word w} {mac lib : TeamOpcode.Macros w 8}
    {s s' : Bank w} {m m' : Memory w} {frame : ℕ}
    (receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac s m)
    (installed : mac=lib) (returned : (s,m)=(s',m')) (base : (pub 0).val=frame) :
    PublicSchedule ar D pp lp owner decl group pins pub lib s' m'
      (rawScheduleTicks ar frame f.dst decl.1.val R (D.directory pp lp).length (readings m')) True := by
  cases installed
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj returned
  subst frame
  exact receipt.done.publicSchedule receipt.cost

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally PackedHistoryCircuit LocalRow
open Cube.MeanChoice Cube.LabelIndex Crossing RoutingISA.Evaluator.ScheduleClock TeamScales Finset

/-- The two front windows after calibrating the header, route rows and writer
on a joint prefix. The remaining measurements are the startup geometry and its
own directory scan; their output state fixes the subsequent group schedule. -/
def ProcessorSlots.BootedPinStart.ProfileClock {R r t d link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun k => (B k).start)) (u : Fin (R+1))
    (header count geometry scanTicks : ℕ) (published : Bank w × Memory w) (budget : PhaseCharges) : Prop :=
  let mac := install SparseExterior.driver n (B u).start.routines
  let f := G.transferFrame u (args u).header (args u).dst
  let fields := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
  let v := PinStart.visits id (fun k => (B k).start) (a u)
  ∀ (runs : (Fin (B u).start.guessWidth → Bool) ≃ Returns (withStartup pinGeometry) (pub u) mac (reg u)
      (processorMemory fields w))
    (scan : Returns (.seq PrivatePlacement.program Packing.Directory.ISA.program) (pub u) mac
      (runs (a u).1).val.2.1 (runs (a u).1).val.2.2),
    (args u).header=header → w≤count → count≤r →
    (∀ g,(runs g).val.1.flatMap TeamRAM.Event.choices=List.ofFn g) →
    traceCost (runs (a u).1).val.1≤jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry →
    scan.val.2=published → traceCost scan.val.1 ≤ scanTicks →
    (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      budget.core+budget.before


section Returned

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun i => (B i).start)) (u : Fin (R+1))
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {frame : ℕ} {wire : WireLayout (R+1) r link}
    {header : ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : Fin (D.directory pp lp).length → Fin ar.cells}
    {decl : LengthDeclaration ar.n ar.header.d} {α ξ : ℝ}
local notation3 (prettyPrint := false) "entries" => D.directory pp lp
local notation3 (prettyPrint := false) "amount" => fun i : Fin (entries).length => (entries)[i.val].width
local notation3 (prettyPrint := false) "group" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h decl label recv amount) j.val
local notation3 (prettyPrint := false) "owner" => fun c : ℕ => if h:c<ar.cells then (group) (label ⟨c,h⟩ decl.1) else 0
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow entries owner ar.header.blocks ar.K ar.h decl group
local notation3 (prettyPrint := false) "table" => ar.table frame ((entries).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "visit(" i ")" => PinStart.visits id (fun j => (B j).start) (a i)

/-- The admitted load and a real local writer pay the two initial phases on
any calibrated layout for the physical memory of the entire tuple. -/
theorem ProcessorSlots.BootedPinStart.profileClock_of_writer
    {guess : Fin (R+1) → ℕ → Bool}
    (ready : SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride table row pub
      (fun i => (visit(i)).profile.val.2.2) (fun i => (args i).dst) (fun i => (args i).ibase)
      (fun i => (args i).hbase) (fun i => (args i).starbase) guess)
    (same : wire.header=header) (linkFit : link=TeamScales.link ξ (R+1) n)
    (admitted : declarationCapacity R (exterior ξ r n) ar.header.blocks ar.b ar.K ar.h decl label recv amount)
    (hosts : ∀ i,(recv i).val=(entries)[i.val].cell) (pr : D.processors=r) (lit : D.literal=G.program.length+t)
    (literalRoom : D.literal≤TeamScales.literal α n)
    (pos : 0<D.processors) (fieldsPos : 0<D.fields) (two : D.fields≤2) (block : 0<D.block)
    {pins : Pins.Layout} {lib : TeamOpcode.Macros w 8} {published : Bank w × Memory w}
    (W : SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group pins (G.transferFrame u header (args u).dst)
      (pub u) lib published.1 published.2)
    (installed : lib=install SparseExterior.driver n (B u).start.routines)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(exterior ξ r n+(R+1+1)^3+(table).count+r+1)≤budget.core)
    (beforeRoom : geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst decl.1.val R (entries).length (readings published.2)≤budget.before) :
    BootedPinStart.ProfileClock (ar:=ar) id B a u header count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      published budget := by
  dsimp only [BootedPinStart.ProfileClock]
  intro runs scan hdr wc cr words runCost scanState scanCost
  have load (v : Fin (R+1)) :
      (∑ i ∈ range (table).count, endpointWidth ((row) i) v.val) ≤
        3*r*(TeamScales.literal α n)+exterior ξ r n/256 := by
    calc
      _ ≤ 3*D.processors*D.literal+exterior ξ r n/256 := admitted.row_endpoints D pp lp label recv hosts pos fieldsPos two block v
      _ ≤ 3*D.processors*(TeamScales.literal α n)+exterior ξ r n/256 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ literalRoom) _
      _ = _ := by rw [pr]
  have paid := W.scheduleAt installed scanState.symm (show (pub u 0).val=frame from ready.base u)
  exact BootedPinStart.early_on_joint_prefix id B a u bound ready runs words geometry count D.sites runCost
    scan scanCost _ _ paid (hdr.trans same.symm) ready.teams linkFit (lit.symm.trans_le literalRoom)
    wc cr load budget coreRoom (by rw [congrArg Prod.snd scanState]; exact beforeRoom)

end Returned

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointCalibratedFront

/-! # Calibrating the signed route on the joint prefix's own exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0460 (schedule_native)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "vst(" i ")" => PinStart.visits id (fun k => (B k).start) (a i)
local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "digits" => fun i => Pins.extendGuess (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
local notation3 (prettyPrint := false) "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h declared group

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- Calibrate the wire layout from the lead team's actual publication. The other
teams use their own returned row writers at their substituted pins. The shared
route is ready on the literal visit RAM and its entire profile trace is retained. -/
theorem joint_calibrated_front
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owner declared group (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word) :
    ∃ wire : WireLayout (R+1) r link, wire.header=hdr ∧
      SharedRoutePrepared G pin ext wire D pp lp owner ar.cellBank ar.cellStride tab row pub
        (fun u => (vst(u)).profile.val.2.2)
        (fun u => (args u).dst) (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) digits ∧
      ∀ u, (vst(u)).profile.val.2=((W u).endReg,(W u).out) ∧
        (vst(u)).profile.val.1=(epoch u).val.1++((published u).val.1++(W u).events) := by
  have scan := funext scanState
  subst atWriter
  let label := (W 0).labeling
  obtain ⟨wire,head,prepared⟩ := signed_reference_writer_layout (G:=G) (pin:=pin) (ext:=ext) (header:=hdr)
    (ib:=fun u => (args u).ibase) (hb:=fun u => (args u).hbase) (sb:=fun u => (args u).starbase)
    (dst:=fun u => (args u).dst) (guess:=digits) fit (fun u => (W u).history) base pointers
    (fun u => headers u ▸ sources u) (fun u => ((inputSize u).trans (base u)).le) subRoom
    (fun u => headers u ▸ frameFit u) cell key widths mid raw writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad word (headers 0 ▸ room) owner group
    valid label.val.2.2 label.property (fun c => by rw [←base 0]; exact (W 0).owners c)
    (by funext j; rw [←base 0]; exact (W 0).groups j) (fun u => (W u).done)
  have same (u : Fin (R+1)) := SignedPrep.return_eq_of_empty (pub u) (lib(u)) (schedule_native ..)
    (SignedPrep.returnedSchedule (epoch u) (published u) (W u).history) (vst(u)).profile
    (SignedPrep.returnedSchedule_empty (epoch u) (published u) (W u).history (empty u))
  have states (u : Fin (R+1)) : (vst(u)).profile.val.2=((W u).endReg,(W u).out) :=
    congrArg (fun p => p.val.2) (same u).symm
  have ram := funext fun u => congrArg Prod.snd (states u)
  refine ⟨wire,head,ram ▸ prepared,fun u => ⟨states u,?_⟩⟩
  exact congrArg (fun p => p.val.1) (same u).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSharedCubeReadback

/-! # The signed finite-field operands at the selected header writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally TeamContraction JointHeader
open PackedHistoryCircuit Packing Packing.Directory LocalRow Transmission

variable {w R X : ℕ} (task : SignedTaskArena.Layout)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    {D : Packing.Directory.Layout} {pp lp refP refL : ℕ → ℕ × ℕ} {pins : Pins.Layout}
    {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells}
    {id : I ↪ ℕ} {width : I → ℕ}
    (P : SlottedWriter task.cube D pp lp pins pub slotted base host id width)
    (f : BroadcastFrame) (old : Fin 81 → Word w) (origin edges cells raw subtotal fresh gates outputs bits off ell controls : ℕ)
    (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
    (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
local notation3 (prettyPrint := false) "prev" =>
  routingExtension (task.extension raw f.team subtotal old) D origin edges cells
local notation3 (prettyPrint := false) "idx" => readCode (task.cube.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (task.cube.n+1) idx
local notation3 (prettyPrint := false) "decl" => Prod.mk axis
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) =>
    readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "ram" => ISA.publish slotted (pub 0).val base (D.directory pp lp)

include P in
set_option maxHeartbeats 1200000 in
/-- The directory cells and interval scanner at the input of the data writer
are from the very label pass recorded on this exterior. -/
theorem HeaderWriterReceipt.native_entry
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X) :
    NativeEntry task.cube (pub 0).val controls axis R (powerHeaderImage task.cube f.dst (readings H.labeling.val.2.2))
      (readings m) (readings H.history.dataInput) := by
  subst m
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  rw [←same]
  exact ((cert.sound H.history.prefixRun).2).1

include P in
set_option maxHeartbeats 1800000 in
/-- For the writer that actually ran at this header, recover the symbols,
scanner words, lookup pointers, and field constants on its own shared-input
RAM. Its common record length includes all the reference directory's slots. -/
theorem HeaderWriterReceipt.shared_cube_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (range : declarationInRange word) (axes : task.cube.header.a=task.cube.n+1)
    (space : task.after.packed ≤ 2^w) {src : ℕ → ℕ} (selected : src=readings H.history.sharedInput) :
    SharedCubeWords task decl group f.team (readings pub) src (D.directory refP refL).length := by
  subst m
  rw [selected]
  obtain ⟨es,z,m₀,run,_,_,cert,_⟩ :=
    P.raw_schedule f prev fresh gates outputs bits off ell controls mac reg profile claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  obtain ⟨_,_,same⟩ := run.unique_of_deterministic (by decide) H.labeling.property
  have coordinate : (axis).val=idx := Nat.mod_eq_of_lt range.1
  have ownerMap :
      (fun j : Fin task.cube.header.d => TeamNative.owner R
        ((weightLayout task.cube (pub 0).val idx).weight (powerHeaderImage task.cube f.dst (readings m₀))) j.val)=group := by
    funext j
    rw [same]
    simpa only [coordinate] using H.groups j
  rw [ownerMap] at cert
  exact H.history.shared_cube_words task old D origin edges cells raw f.team subtotal fresh profile.length gates outputs
    bits off ell decl group H.done room.boot space room.frameSpace axes controls f.team _ cert

/-- The three scalar operands used by the private report setup are read from
the signed hardware packet by this same returned directory. -/
theorem HeaderWriterReceipt.report_input_words
    {owner : ℕ → Fin (R+1)} {group : Fin task.cube.header.d → Fin (R+1)}
    (H : HeaderWriterReceipt task.cube D refP refL owner decl group pins f pub mac reg m)
    (published : m=ram)
    (room : PinnedRawInput (ar := task.cube) (D := D) (pp := pp) (lp := lp) (pub := pub)
      (slotted := slotted) (base := base) f prev fresh gates outputs bits off ell controls profile claims pad word R X)
    (descriptors : task.after.descriptors<2^w) (parameters : task.p.parameters<2^w) :
    readings H.history.dataInput ((pub 0).val+44)=task.after.descriptors ∧
      readings H.history.dataInput ((pub 0).val+81)=task.cube.stop ∧
      readings H.history.dataInput ((pub 0).val+95)=task.p.parameters := by
  subst m
  have scalar (i : Fin 81) := congrArg Fin.val
    ((H.done.low ((pub 0).val+31+i.val) (by have := room.frameSpace; omega)).trans (room.boot.extension i))
  have d := scalar 13
  have z := scalar 50
  have p := scalar 64
  change _ = task.after.descriptors % 2^w at d
  change _ = task.cube.stop % 2^w at z
  change _ = task.p.parameters % 2^w at p
  refine ⟨d.trans (Nat.mod_eq_of_lt descriptors),?_,p.trans (Nat.mod_eq_of_lt parameters)⟩
  exact z.trans (Nat.mod_eq_of_lt room.arena)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
