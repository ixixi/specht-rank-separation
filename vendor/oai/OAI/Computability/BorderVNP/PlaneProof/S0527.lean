module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0521
public import OAI.Computability.BorderVNP.PlaneProof.S0494B
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0473B
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedPaddingFamily

/-! # Common native padding widths and the observed physical endpoint banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open BorderVNP.Crossing NativeIntervals HostAddress VPVNP.MotifBase

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ} {N : Network dim P bits} {cell : N.Site → Fin ar.cells}
variable {il : NativeIntervals.Layout} {before dir : Fin (R+1) → ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin (R+1) → Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
variable {hz : ar.header.d^(ar.n+1)=il.alphabet}
local notation "pad" u => Padding.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u))

/-- The endpoint banks of the recovered assignment have the two bases actually
read by the padding programs. The per-team true width tables also agree with
the original interval scan at any designated team, including empty bins. -/
theorem ObservedOwned.padding_family {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    {raw : Symbols ar.header.d → List Bool} (receipt : ObservedOwned ar decl group F owners raw q)
    (rows : ∀ u, PhysicalRows N cell il (before u) ord (row u) Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
    (images : ∀ u, il.Image (before u) il.count (dir u))
    (localWords : ∀ u, Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir u (il.widths+k)))
    (representative : Fin (R+1)) :
    EndBanks decl.1 group (fun u => (pad u).packets) (fun u => (pad u).singles) (fun u => readings (F.output u))
      (fun z => lookup q.2 (.inl z)) (demands q.2) ar.K ar.s ∧
    ∀ u, Padding.TailHeader decl.1 group Fin.valEmbedding u (pad u) (readings (F.output u))
      (fun k => dir representative (il.widths+k)) ar.header.blocks ar.b ar.h ar.K ar.s := by
  have axis : chosen ar.b ar.s q.1 = decl.1 := congrArg Prod.fst receipt.observed.1
  have packet : (fun u => (pad u).packets) = fun _ => ar.header.packetBase := funext fun u => by rw [(localWords u).layout]; rfl
  have single : (fun u => (pad u).singles) = fun _ => ar.singleBank := funext fun u => by rw [(localWords u).layout]; rfl
  refine ⟨?_,?_⟩
  · rw [packet,single,←axis,←receipt.allocation]
    exact receipt.recovered.endBanks
  · intro u
    have localTail := (localWords u).tail
    refine { localTail with widths := ?_ }
    intro k hk
    apply (localTail.widths k hk).trans
    apply (rows u).same_widths (rows representative) (images u) (images representative)
    change k < (pad u).labels*(pad u).labels at hk
    simpa only [←hz,pow_two,localTail.alphabet.1] using hk

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteProfileCommonLabels

/-! # One common delivery traffic array across positive finite exteriors -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM Crossing RoutingISA RoutingISA.Evaluator Packing.Directory
open BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open scoped Classical

private theorem transfer_rows {D C : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (r q : List Row) (same : r=q) (dest : Fin r.length → Fin C)
    (named : ∀ i,(dest i).val=r[i.val].cell) (l : LabelIndex.Layout) (m : ℕ → ℕ)
    (cn : l.cells=C) (ep : Endpoints l m) :
    (∃ (count : l.cells=C) (endpoints : Endpoints l m) (edges : N.CrossingEdge cell ↪ Fin l.cableCount)
      (data : Fin q.length ≃ Fin l.deliveryCount) (recv : Fin q.length → Fin C),
      (∀ i,(recv i).val=q[i.val].cell) ∧ RowPlacement (networkRows N cell recv (fun i => q[i.val].width))
        (fromTables l m endpoints) (finCongr count.symm) (edges.sumMap data.toEmbedding)) →
    ∃ (edges : N.CrossingEdge cell ↪ Fin l.cableCount) (data : Fin r.length ≃ Fin l.deliveryCount),
      RowPlacement (networkRows N cell dest (fun i => r[i.val].width)) (fromTables l m ep)
        (finCongr cn.symm) (edges.sumMap data.toEmbedding) := by
  subst q
  rintro ⟨_,_,edges,data,recv,atCell,placed⟩
  have eq : dest=recv := funext fun i => Fin.ext ((named i).trans (atCell i).symm)
  exact ⟨edges,data,eq.symm ▸ placed⟩

/-- From the actual publication certificates on arbitrary team/exterior
pairs, obtain a single canonical delivery domain, receiver, width and
slot key. The count casts are the ones consumed by the native group scheduler. -/
theorem common_published_labels {D C : ℕ} {P T I : Type*} {bits : P → ℕ} [Fintype I]
    (N : Network D P bits) (cell : N.Site → Fin C) (dir : Packing.Directory.Layout) (ref : T)
    (pp lp : T → ℕ → ℕ × ℕ) (sc : I → Fin C) (id : I ↪ ℕ) (sw : I → ℕ)
    (place : ∀ u, BankPlacement dir (pp u) (lp u) I sc id sw)
    (keys : ∀ u k,(place u).key k=(place ref).key k) (bounds : dir.DestinationBounds)
    (l : T → LabelIndex.Layout) (m : T → ℕ → ℕ) (count : ∀ u,(l u).cells=C) (ep : ∀ u, Endpoints (l u) (m u)) :
    let rows := fun u => dir.directory (pp u) (lp u)
    (∀ u, ∃ (n : (l u).cells=C) (endpoints : Endpoints (l u) (m u))
      (e : N.CrossingEdge cell ↪ Fin (l u).cableCount) (a : Fin (rows u).length ≃ Fin (l u).deliveryCount)
      (v : Fin (rows u).length → Fin C), (∀ i,(v i).val=(rows u)[i.val].cell) ∧
        RowPlacement (networkRows N cell v (fun i => (rows u)[i.val].width)) (fromTables (l u) (m u) endpoints)
          (finCongr n.symm) (e.sumMap a.toEmbedding)) →
    ∃ (dest : Fin (rows ref).length → Fin C) (edges : ∀ u,N.CrossingEdge cell ↪ Fin (l u).cableCount)
      (data : ∀ u,Fin (rows ref).length ↪ Fin (l u).deliveryCount), ∀ u,
      RowPlacement (networkRows N cell dest (fun i => (rows ref)[i.val].width)) (fromTables (l u) (m u) (ep u))
        (finCongr (count u).symm) ((edges u).sumMap (data u)) := by
  intro rows placed
  obtain ⟨_,_,_,_,dest,base,_⟩ := placed ref
  have same (u : T) : rows ref = rows u := ((place u).directory_eq (place ref) (keys u) bounds).symm
  choose e a localRows using fun u => transfer_rows N cell (rows ref) (rows u) (same u) dest base (l u) (m u)
    (count u) (ep u) (placed u)
  exact ⟨dest,e,fun u => (a u).toEmbedding,localRows⟩

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentTaskRetainedRanks

/-! # Task marker ranks on the native geometry and control returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open CellPacketGeometry CellPacketGeometry.LiveWords ParseBatchSort VPVNP.VerifierNetwork
open Packing Packing.CellAddressCircuit GeometryFrameEncoding
open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM RoutingISA.SignedTaskArena

variable {X Y V Z H E I Orig Pins : Type} [Fintype X] [Fintype Y] [Fintype V] [Fintype Z] [Fintype H]
    [Fintype E] [Fintype I] [Fintype Pins]
variable {s m n C d k w J P W active reserve v sites cells q : ℕ}
    (F : Fields s m n C d k w (Z ⊕ Bool)) (hk : k ≤ w) (old : Fin J → Fin s) (ports : Fin P → Fin n)
    (controls : Fin v → Fin (2^w)) (sewn : Frame ((X ⊕ Fin reserve) ⊕ V) (Z ⊕ Bool))
    (keep : Frame ((X ⊕ Fin reserve) ⊕ V) H) (hist : Frame (X ⊕ Y) (V ⊕ Unit))
    (ord : Y ≃ Fin active) (fit : active ≤ reserve) (x : X → Bool) (word : Fin reserve → Bool)
variable (T : Template E I Orig sites cells) (up : Frame Pins (Base sites k w E I))
    (anchors : Frame Pins (Fin sites × Fin q)) (baseOwner : Fin sites → Fin cells) (pin : Orig → T.Fields)
    (pad : sites < 2^q) (feed : Frame ((Z ⊕ Bool) ⊕ H) Pins) (hdr preceding bundleBits : ℕ)
variable {pub : Arg → Word W} {mac : TeamOpcode.Macros W 8} {reg after : RoutingISA.Bank W} {mem result : Memory W}
    {fresh dest clock : ℕ} {es : List (TeamRAM.Event W)}
local notation3 "wordBase" => packetBase dest m C J P v
local notation3 "packet" => (T.orderedFrame up anchors baseOwner pin pad wordBase hdr).subst feed

/-- The actual native return of the joined terminal emitter supplies the
numeric task bounds at the published descriptor inverse addresses. The
word-sorted and descriptor-sorted banks occupy different ranges in that
one physical output. -/
theorem packet_return_taskRanks (width : w≤W) (wide : 2^T.chunkDepth ≤ 2^w)
    (run : GeometryReturn pub mac reg mem fresh dest clock
      (emittedWords hist ord fit (emitter F hk old ports (privateControls F old controls packet) sewn keep) x word)
      es after result) :
    (GeometryDirectories.published wordBase T.publicDepth T.chunkDepth cells T.chunkLabels.length
      (RoutingOutputs.controlsBase dest m C J P) preceding bundleBits).MarkerBounds cells (readings result) := by
  let input := branch hist ord fit x word
  let words := (packet_return hk old ports keep hist ord fit x word F controls packet sewn width run).2
  apply T.publishedTaskRanks up anchors baseOwner pin pad wordBase hdr _ preceding bundleBits
    (feed.eval (Sum.elim (sewn.eval input) (keep.eval input))) wide
  intro i
  exact (words i).trans (congrArg value (funext fun j => Frame.subst_eval ..))

/-- The saved index and advice words end before both the 37-word controller
and the actual inverse descriptor bank written by this terminal emitter. -/
theorem packet_reader_floor (floor fresh profile gates words digit m C J P controls p d cells chunks preceding bundleBits : ℕ)
    (before : floor ≤ fresh) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d cells chunks ctl preceding bundleBits
    floor ≤ ctl ∧ floor ≤ dir.sorted := by
  intro origin ctl dir
  have freshOutput : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have controlsAfter : origin ≤ ctl := by dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]; omega
  have low := before.trans (freshOutput.trans controlsAfter)
  exact ⟨low, (low.trans (Nat.le_add_right ctl controls)).trans (Nat.le_add_right _ (2^p+2^p))⟩

/-- The native output count places the entire descriptor inverse array after
the controller and before the cube header at the end of reconstruction. -/
theorem packet_descriptor_room {fresh profile gates words digit W m C J P controls p d : ℕ}
    (head geomCells chunks preceding bundleBits : ℕ) (frame : head+112 ≤ fresh) (fixed : 37 ≤ controls)
    (emitted : m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d))) ≤ words) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates words digit
    let ctl := RoutingOutputs.controlsBase origin m C J P
    let dir := GeometryDirectories.published (packetBase origin m C J P controls) p d geomCells chunks ctl preceding bundleBits
    head+112 ≤ dir.sorted ∧ ctl+37 ≤ dir.sorted ∧ dir.sorted+2*dir.padded ≤ GeometryAdvice.Allocation.stop fresh profile gates words digit W := by
  intro origin ctl dir
  have first : fresh ≤ origin := by dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have originCtl : origin ≤ ctl := by
    dsimp only [ctl,RoutingOutputs.controlsBase,RoutingOutputs.bases]
    omega
  have afterCtl : ctl+37 ≤ dir.sorted := by
    change ctl+37 ≤ ctl+controls+(2^p+2^p)
    exact (Nat.add_le_add_left fixed ctl).trans (Nat.le_add_right ..)
  refine ⟨frame.trans (first.trans (originCtl.trans ((Nat.le_add_right ..).trans afterCtl))),afterCtl,?_⟩
  have finish : dir.sorted+2*dir.padded = origin+
      (m*3+(RoutingOutputs.count m C J P+((C+(J+C))+(controls+Total p d)))) := by
    dsimp only [dir,GeometryDirectories.published,packetBase,descriptorBank,ctl,RoutingOutputs.controlsBase,
      RoutingOutputs.bases,RoutingOutputs.count,Total]
    ring
  rw [finish]
  apply (Nat.add_le_add_left emitted origin).trans
  change origin+words ≤ origin+words+_+_
  exact (Nat.le_add_right ..).trans (Nat.le_add_right ..)

end PackedHistoryCircuit.Retained

namespace RoutingISA.SignedTaskArena

open FiniteEvaluator VPVNP.BurstRAM Packing

/-- The actual private-slot writes and the compacted seven-word demand rows
preserve the inverse bank, which follows all original and live pair slots. -/
theorem GeometryDirectories.MarkerBounds.after_directory {g : GeometryDirectories} {cells width frame origin edges C next gap : ℕ}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) {profile placed : Memory width}
    (ranks : g.MarkerBounds cells (readings profile))
    (slots : (RoutingOutputs.privateLayout frame origin edges C D.entries D.description gap).Image
      (readings profile) D.entries (readings placed))
    (low : frame+112 ≤ next) (reserve : next+7*D.candidates ≤ origin)
    (before : RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites) ≤ g.sorted) :
    g.MarkerBounds cells (readings (Directory.ISA.publish placed frame next (D.directory pp lp))) := by
  let ctl := RoutingOutputs.controlsBase origin edges C D.entries (D.teams*D.sites)
  change ctl ≤ g.sorted at before
  have used := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
  apply ranks.retained le_rfl
  intro a lower _
  have addr : a = ctl+(a-ctl) := by omega
  rw [addr]
  exact congrArg Fin.val (PackedHistoryCircuit.directoryPublished_control (live := D.teams*D.sites)
    (D.directory pp lp) slots low (by omega) (a-ctl))

variable {g : GeometryDirectories} {cells count w : ℕ} (t : Layout)
    {team frame offsets ctl live ports bundles b : ℕ} (owner : Fin bundles → Fin t.cube.cells)
    (header : Fin bundles → BottomReports.BundleHeader)
local notation3 "opening" => t.openInputs team frame offsets ctl live ports bundles b owner header

/-- Ownership, host scatter, the compact bundle writer and the actual cell
control writer preserve the earlier inverse descriptor rank columns. -/
theorem Layout.open_return_markerBounds {initial written : ℕ → ℕ} {input output : Memory w}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {regs endRegs : Bank w} {es : List (TeamRAM.Event w)}
    (base : (pub 0).val=frame)
    (retention : CubeAllocation.HostRetention t.cube frame initial written (readings input))
    (place : OpenSuffix.Placement opening t.cube t.before frame (readings input))
    (ready : OpenSuffix.Ready opening frame (readings input) w)
    (run : Runs pub mac OpenSuffix.code regs input es endRegs output)
    (ranks : g.MarkerBounds cells initial) (size : count ≤ cells)
    (lo : frame+112 ≤ g.sorted+g.padded) (hi : g.sorted+2*g.padded ≤ t.cube.header.header) :
    g.MarkerBounds count (readings output) := by
  have real : OpenSuffix.Ready opening (pub 0).val (readings input) w := base ▸ ready
  have image := ((OpenSuffix.run opening real).sound run).2
  change readings output= (opening).image (pub 0).val (readings input) at image
  have upper := t.open_table_order.1
  apply ranks.retained size
  intro a low high
  rw [image,base,t.open_image_low owner header place a (by omega) (by omega)]
  exact retention.lower a (high.trans_le hi) (by omega) (by omega)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedScannerNetwork

/-! # Scanner results at the original report's physical network addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows.SparseGeometry

open Packing.RoutingOutputs

/-- A returned fragment's sparse directory lies at the offsets and control
pointers of the physical network identified by the registered task. -/
theorem atPhysicalAddresses {physical planner : SignedTaskArena.Layout}
    (same : physical = planner) {f : FragmentRows.Layout} {origin entries ports : ℕ}
    (stored : SparseGeometry planner f (bases origin planner.cube.cables planner.cube.cells entries).ends
      (controlsBase origin planner.cube.cables planner.cube.cells entries ports)) :
    SparseGeometry planner f (bases origin physical.cube.cables physical.cube.cells entries).ends
      (controlsBase origin physical.cube.cables physical.cube.cells entries ports) := by
  subst physical
  exact stored

open Lean Meta Elab Term in
/-- Recover the emitted record's own directory and native port count when the
scanner is consumed at the original network. -/
elab "issuedAtPhysicalGeometry%" same:term:max record:term:max : term => do
  let same ← elabTerm same none
  let record ← elabTerm record none
  let some layouts ← whnfUntil (← inferType same) ``Eq | throwError "expected equality of native layouts"
  let some geometry ← whnfUntil (← inferType record) ``SparseGeometry | throwError "expected native fragment geometry"
  let fields := geometry.getAppArgs
  let some ends ← whnfUntil fields[2]! ``Bases.ends | throwError "expected directory offsets"
  let some rectangle ← whnfUntil ends.getAppArgs.back! ``bases | throwError "expected native routing addresses"
  let some controls ← whnfUntil fields[3]! ``controlsBase | throwError "expected the native control pointer"
  let layout := layouts.getAppArgs
  let base := rectangle.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``atPhysicalAddresses)
    #[layout[1]!, layout[2]!, same, fields[1]!, base[0]!, base[3]!, controls.getAppArgs.back!, record]

/-- All 37 words read on the original emission agree at the physical
routing rectangle of the same signed task. -/
theorem controlsAtPhysicalAddresses {w : ℕ} {physical planner : SignedTaskArena.Layout}
    (same : physical = planner) {m : VPVNP.BurstRAM.Memory w} {origin entries ports : ℕ}
    (words : ∀ i : Fin 37, readings m
      (controlsBase origin planner.cube.cables planner.cube.cells entries ports + i.val) =
      planner.controls i.val) :
    ∀ i : Fin 37, readings m (controlsBase origin physical.cube.cables physical.cube.cells entries ports + i.val) =
      planner.controls i.val := by
  subst physical
  exact words

open Lean Meta Elab Term in
/-- Recover the saved RAM and address from the quantified control-word proof
produced by the returning scanner. -/
elab "issuedControlsAtPhysicalNetwork%" same:term:max words:term:max : term => do
  let same ← elabTerm same none
  let words ← elabTerm words none
  let some layouts ← whnfUntil (← inferType same) ``Eq | throwError "expected equality of task layouts"
  forallBoundedTelescope (← inferType words) (some 1) fun _ point => do
    let some equality ← whnfUntil point ``Eq | throwError "expected a native control-word equality"
    let some read ← whnfUntil equality.getAppArgs[1]! ``readings | throwError "expected the returned report RAM"
    let some index ← whnfUntil read.getAppArgs.back! ``Nat.add | throwError "expected the control slot"
    let some address ← whnfUntil index.getAppArgs[0]! ``controlsBase | throwError "expected the actual control pointer"
    let layout := layouts.getAppArgs
    let ram := read.getAppArgs
    let coords := address.getAppArgs
    return mkAppN (←mkConstWithLevelParams ``controlsAtPhysicalAddresses)
      #[ram[1]!, layout[1]!, layout[2]!, same, ram[2]!, coords[0]!, coords[3]!, coords[4]!, words]


end RoutingISA.FragmentRows.SparseGeometry

end BorderVNP
end Computability
end OAI

end
