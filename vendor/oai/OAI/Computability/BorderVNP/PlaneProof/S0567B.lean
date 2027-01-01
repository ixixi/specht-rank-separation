module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0531
public import OAI.Computability.BorderVNP.PlaneProof.S0559B
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0510
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0456
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0561
public import OAI.Computability.BorderVNP.PlaneProof.S0518B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedOriginalOwnedBanks

/-! # Depositing the deployed boot fields on a joint prefix's actual owned banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000

/-- The complete boot, arbitrary local pin, public geometry and absolute
seven-word directory describe this very team's reached owned stage.
The two conclusions use the identical joint prefix consumed by the
physical post-call certificate, before any private report is checked. -/
theorem SharedWriters.banks_on_original_owned
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id rows history)
    {q : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (observed : ObservedOwned sa.cube decl group history owners (f.receivedRows g group) q)
    (A : StartupArena) {entries indices res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (copies : entries*w≤A.copied) (index : indices≤A.count)
    (posI : (args u).ibase=A.ibase) (posH : (args u).hbase=A.hbase) (frame : (pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width res side blocks hdrCap sa.cube.teams sa.dim digits)
    (seed : HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (B u).memory)
    {o fresh dest clock : ℕ} {out : Fin o → ℕ} {trace : List (TeamRAM.Event w)} {endReg : Bank w} {geo : Memory w}
    (geometry : GeometryReturn (pub u) (install SparseExterior.driver n (B u).start.routines) afterPin.1 afterPin.2
      fresh dest clock out trace endReg geo)
    (geometryAbove : A.next ≤ fresh) (outputAbove : A.next ≤ dest)
    {edges cells desc gap : ℕ} (directory : List Packing.Directory.Row) (placed : Memory w)
    (placement : (Packing.RoutingOutputs.privateLayout A.frame dest edges cells D.entries desc gap).Image
      (readings geo) D.entries (readings placed))
    {s z : Bank w} {after : Memory w} {es}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
      (install SparseExterior.driver n (B u).start.routines) s (Packing.Directory.ISA.publish placed A.frame A.next directory) es z after)
    (accepted : ReturnedWriters sa.cube D pp lp owner decl group (pins u) W)
    (atSource : src u=readings W.sharedInput) (secondary : A.next≤ sa.cube.header.header) :
    ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2 := by
  have unchanged (j : ℕ) (early : j<A.next) : geo j=preparedMemory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase) (extendGuess (active u).1) (B u).memory
      (G.pinLayout u (args u).ibase (args u).hbase (args u).starbase).count j := by
    rw [geometry.preserved j (early.trans_le geometryAbove),((B u).outputs (active u).1).2.2.2.2]
    rfl
  exact writer.boot_to_owned sa args reg u (B u) A p (active u).1 copies index posI posH frame size seed
    geo (B u).memory (B u).out (B u).trace (B u).boot unchanged directory placed placement outputAbove
    W accepted secondary atSource symbols handoff observed

/-- Source and output of the original returning writer at a chosen team's
local prefix. The names of the physical directory and all addressed private
and public writes stay visible when this proposition is specialized to a
deployed tape. -/
abbrev BootedPinStart.ReturnedWriterReadback (A : StartupArena)
    {res side blocks hdrCap digits : ℕ} (fields : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (D₀ : Packing.Directory.Layout) (fresh dest edges cells outputs entryWords indices : ℕ) : Prop :=
  ∀ {wire : WireLayout (R+1) r link} {pp₀ lp₀ : ℕ → ℕ × ℕ} {holder : ℕ → Fin (R+1)}
    {callBase spacing : ℕ} {hist : Fin (R+1) → TeamHistory w} {locations : Fin (R+1) → Pins.Layout}
    {del : ReturnedDelivery G pin ext wire D₀ pp₀ lp₀ holder callBase spacing hist locations}
    {shared : SharedRows.Layout} {prior : Fin (R+1) → ℕ → ℕ} {lead : Fin (R+1)}
    {lengths : LengthDeclaration sa.cube.n sa.cube.header.d} {groups : Fin sa.cube.header.d → Fin (R+1)}
    {who : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)}
    {proto : Frame} {nRows : ℕ} {original : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) who},
    SharedWriters del shared prior →
    SymbolFrame shared (prior lead) sa.cube.header.blocks sa.cube.K sa.cube.h lengths groups →
    OwnedHandoff del shared prior sa.cube lengths groups proto sa.id nRows history →
    ObservedOwned sa.cube lengths groups history who (del.receivedRows shared groups) original →
    ∀ {clock : ℕ} {values : Fin outputs → ℕ} {trace : List (TeamRAM.Event w)} {endReg : Bank w} {geo : Memory w},
    GeometryReturn (pub u) (install SparseExterior.driver n (B u).start.routines) afterPin.1 afterPin.2
      fresh dest clock values trace endReg geo →
    ∀ {gap : ℕ} {placed : Memory w},
    (Packing.RoutingOutputs.privateLayout A.frame dest edges cells D₀.entries D₀.description gap).Image
      (readings geo) D₀.entries (readings placed) →
    ∀ {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
      (W₁ : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u)
        (install SparseExterior.driver n (B u).start.routines) s
        (Packing.Directory.ISA.publish placed A.frame A.next (D₀.directory pp₀ lp₀)) es z after),
    ReturnedWriters sa.cube D₀ pp₀ lp₀ holder lengths groups (locations u) W₁ →
    prior u=readings W₁.sharedInput →
    ReaderKept A entryWords indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa fields (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceOwnedLookup

/-! # Reading the selected gadget deck at the actual source-owned return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Packing.Inherited.Placement
open Scatter.Assignment Diagonal.CellEntries
open scoped Classical

variable {D ne n d blocks b h K s : ℕ} {P Cell Team : Type} [Fintype P] [DecidableEq Cell]
  {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Cell) (edge : N.Edge ↪ Fin ne)
  (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
  (q : Routed (b:=b) (s:=s) owners)

omit [DecidableEq Cell] in
/-- The three physical payload arrays of the recovered path are exactly the
ones installed by the routed tape, at both native base addresses. -/
theorem rawPath_banks (bank : (c : Cell) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    (packet single : ℕ) :
    NativeLedger.pathBanks (rawPath N cell edge state owners q bank) packet single =
      bankData q.2 packet single := rfl

end Cube.Physical.NativeAssignments

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Scatter Scatter.Assignment SignedPrep TeamRows Tally
open DiagonalTallyPacketEmit CellMacro.Generator JointHeader ProcessorSlots SignedTaskArena FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0487 (recover_decoded)
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} (sa : SignedTaskArena.Layout) {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w}
    {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks →
      Selector sa.cube.n sa.cube.K sa.cube.h) → Fin sa.cube.header.d → Fin (R+1)}
    (S : SourceReports sa.cube owners) (F : PreparationFrame G L sa.cube decl header pin pub mac reg mem)
    (B : F.Builders fixed sa.id owners) (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared sa.cube owners decl // S.pins v.val}) (reports : S.actual q.val.val)

local notation3 (prettyPrint := false) "full" => (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
local notation3 (prettyPrint := false) "raw" => declaredWords sa.cube owners decl q.val
local notation3 (prettyPrint := false) "z" => F.replay fixed raw
local notation3 (prettyPrint := false) "physical" => (B raw).owned.symm ⟨q.val.val,q.val.property,rfl⟩
local notation3 (prettyPrint := false) "family" => ownedHistory sa.cube (pub z.1) (mac z.1)
  (fun u => ((B raw).constants u).val.2.1) (fun u => ((B raw).constants u).val.2.2) physical
local notation3 (prettyPrint := false) "visited" => fun u =>
  (visitsEquiv sa.id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)

local notation3 (prettyPrint := false) "data" => bankData q.val.val.2 sa.cube.header.packetBase sa.cube.singleBank
local notation3 (prettyPrint := false) "numbering" => Fin.valEmbedding ∘ owners q.val.val.1

private theorem declared_shared_image
    (v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners)
    (D : LengthDeclaration sa.cube.n sa.cube.header.d)
    (h : Routed.trueDeclaration sa.cube.b sa.cube.s v.1 = D) :
    let a : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s D :=
      h ▸ Routed.physicalShared owners v
    sharedWords D a=(Routed.encode owners v).shared ∧ a.1.val=v.1 := by
  subst D
  exact ⟨(Routed.encode_shared owners v).symm,rfl⟩

/-- Decode the public selector once and recover this very original assignment
from the replayed writer and its installed ownership scan. -/
theorem PreparationFrame.replay_observed_owned
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val := by
  have observed : ∃ path, ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) path := by
    let q₀ := q.val.val
    have declEq : Routed.trueDeclaration sa.cube.b sa.cube.s q₀.1 = decl := q.val.property
    let transported : DeclaredShared sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s decl :=
      declEq ▸ Routed.physicalShared owners q₀
    have restored := declared_shared_image sa q₀ decl declEq
    exact (recover_decoded sa.cube decl F.group family owners writer (F.frame z.1) handoff transported
      (restored.1.trans rows.symm) (groupMap.trans (congrArg owners restored.2.symm))).exists
  let seen (v : Symbols sa.cube.header.d → List Bool) := ∃ a, ObservedOwned sa.cube decl F.group family owners v a
  have exactReceipt := (B raw).observedReceipt physical ((congrArg seen rows).mp observed)
  simp only [Equiv.apply_symm_apply] at exactReceipt
  have actual : ObservedOwned sa.cube decl F.group family owners (f.receivedRows F.rows F.group) q.val.val :=
    (congrArg (fun v => ObservedOwned sa.cube decl F.group family owners v q.val.val) rows).mpr exactReceipt
  exact actual

/-- The live register bank and memory in the reconstructed ownership segment
carry the gadget IDs of the declared route, for arbitrary original report
guesses. The owner and packet lookups use the same routing witness. -/
theorem PreparationFrame.sourceEquiv_owned_lookup
    (template : Frame) (slots : ℕ) {teams : Fin (R+1) → TeamHistory w}
    (f : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride
      teams (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)))
    (writer : SharedWriters f F.rows (F.source z.1)) (rows : f.receivedRows F.rows F.group=(raw).val)
    (handoff : OwnedHandoff f F.rows (F.source z.1) sa.cube decl F.group template sa.id slots family)
    (groupMap : F.group = owners q.val.val.1)
    (u : Fin (R+1)) (demand : ℕ)
    (ptr : LookupPointers
      (sa.lookupFrame (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length)
      sa.after.ids (readings (pub z.1 u) 0) (F.source z.1 u))
    (room : sa.after.packed ≤ 2^w)
    (capacity : (CubeVisits.teamList (data).axis sa.cube.header.blocks numbering u.val).length ≤
      sa.p.report.vertices)
    (width : argumentWidth sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s ≤ sa.p.report.cubeWidth) :
    CubePacket.WordPrepared (gadgetLookup sa (pub full.1 u) numbering u.val demand data)
      sa.id (pub full.1 u) (visited u).owned.val.2.2 := by
  have actual := F.replay_observed_owned sa fixed S B q template slots f writer rows handoff groupMap
  have deck := writer.returned_gadget_lookup sa (F.frame z.1) handoff actual u demand ptr room capacity width
  have same := F.sourceEquiv_owned_history fixed S B agree q reports
  let good (a : TeamRows.Returns (Fin (R+1)) sa.cube w) :=
    CubePacket.WordPrepared (gadgetLookup sa (a.pub u) numbering u.val demand data) sa.id (a.pub u) (a.output u)
  exact Eq.mpr (congrArg good same) deck

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointWriterHost

/-! # Delivery and retained host words of the chosen writer on a joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open RoutingISA.CompactMachine ProcessorSlots BorderVNP.Cube Physical Tally Scatter Scatter.Assignment FiniteEvaluator

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {wire : WireLayout (R+1) r link} {header : List Bool} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {pin : Fin d → Bool}
    {pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior wire header → Fin (R+1) → Bank w}
    {mem : HeaderExterior wire header → Fin (R+1) → Memory w}
    (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (x : HeaderExterior wire header) {hardware : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (B : ∀ u, BootedPinStart SparseExterior.driver G (pub x) hardware args pin x.val u)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "V(" u ")" => PinStart.visits id (fun i => (B i).start) (a u)
local notation3 (prettyPrint := false) "pins" => fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)
local notation3 (prettyPrint := false) "lib" => fun u => install SparseExterior.driver n (B u).start.routines

set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

/-- The physical relay and shared writers of a joint return are recovered on its own
routed registers, memory, and shared word, for any of the later owned reports. -/
theorem PreparationFrame.jointDelivery
    (installed : ∀ u, mac x u=(lib) u)
    (start : ∀ u, (reg x u,mem x u)=((B u).pins (a u).1).val.2) :
    ∃ (H : Fin (R+1) → TeamHistory w)
      (f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H pins),
      f.table=F.tab ∧ f.row=F.row ∧ f.before=(fun u => readings (V(u)).profile.val.2.2) ∧
      SharedWriters f F.rows (F.source x) ∧
      (∀ u, (H u).pub=pub x u ∧ (H u).macros=(lib) u ∧ (H u).history.val.2=(V(u)).routing.val.2) ∧
      (∀ u, Pins.SubstitutionAt ((pins) u) (F.guess u) (H u).initial) ∧
      f.receivedRows F.rows F.group =
        readRouteRows F.row F.rows F.group (fun u => (V(u)).routing.val.2.2) := by
  have profiles := F.jointProfile x B id a installed start
  have ram := funext fun u => congrArg (fun z => z.2.2) (profiles u)
  have ready := F.initialized x
  rw [ram] at ready
  have emitted (u : Fin (R+1)) := F.emitted x u
  simp only [profiles] at emitted
  obtain ⟨H,f,table,rows,before,writer,actual,subst,read⟩ := ready.ownedDelivery lib (fun u => (V(u)).profile.val.2.1)
    (fun u => (V(u)).routing) emitted (F.fitted x) F.records F.count F.room
  exact ⟨H,f,table,rows,before,writer,actual,subst,read F.group⟩

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {group : Fin ar.header.d → Fin (R+1)} {frame : ℕ} {guess : Fin (R+1) → ℕ → Bool}
    {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ y u, Returns epochPlacement (pub y u) (mac y u) (reg y u) (mem y u)}
    {published : ∀ y u, Returns Packing.Directory.ISA.program (pub y u) (mac y u)
      (epoch y u).val.2.1 (epoch y u).val.2.2}
    {bootFrame : HeaderExterior wire header → Fin (R+1) → BroadcastFrame}
    (received : ∀ y u, SignedPrep.HeaderWriterReceipt ar D pp lp owner decl group (G.pinLayout u (ib u) (hb u) (sb u))
      (bootFrame y u) (pub y u) (mac y u) (published y u).val.2.1 (published y u).val.2.2)
    (chosen : PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
      pub mac reg mem epoch published (fun y u => (received y u).endReg) (fun y u => (received y u).out)
      (fun y u => (received y u).events) (fun y u => (received y u).history) F)

variable {H : Fin (R+1) → TeamHistory w}
    {f : ReturnedDelivery G pin x.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner F.origin F.stride H
      (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))}
    (writer : SharedWriters f F.rows (F.source x))
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    (handoff : OwnedHandoff f F.rows (F.source x) ar decl F.group template id count
      (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a))
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (observed : ObservedOwned ar decl F.group (PinStart.ownedVisits (ar:=ar) (fun i => (B i).start) a) owners
      (f.receivedRows F.rows F.group) q) (u : Fin (R+1))

include chosen writer handoff observed in
/-- The actual owned return retains the original publication below the header and
the data writer's output tables up to the routing records. The signed writer receipt
and the selected frame identify both input memories. -/
theorem PreparationFrame.WriterProjection.jointHostRetention :
    CubeAllocation.HostRetention ar (readings (pub x u) 0) (readings (published x u).val.2.2)
      (readings (received x u).history.dataInput) (readings (V(u)).owned.val.2.2) := by
  let W := (received x u).history
  have done := (received x u).done
  have primary : readings (pub x u) 0+112 ≤ ar.header.header := by
    have pubEq : pub x u=(H u).pub := handoff.pub u
    rw [pubEq]
    exact (handoff.room u).primary
  have rowFrame : F.rows.frame=readings (pub x u) 0 :=
    (handoff.frame u).trans (congrFun (congrArg readings (handoff.pub u)) 0).symm
  have keep (j : ℕ) (hj : j<ar.records) (extent : j<ar.header.header+13 ∨ ar.publicBase≤j)
      (not13 : j≠readings (pub x u) 0+13) (not46 : j≠readings (pub x u) 0+46) :
      readings (V(u)).owned.val.2.2 j=readings W.dataInput j := by
    have kept := writer.owned_output_static (F.frame x) handoff observed u j hj extent (rowFrame ▸ not13) not46
    have same : W.sharedInput j=W.dataInput j := by
      rw [W.dataImage done.emission.demand.ready,DataWriter.publish,Function.update_of_ne (show j≠(pub x u 0).val+13 from not13),
        Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (done.emission.demand.records ▸ hj))]
    exact kept.trans ((congrFun (chosen.image x u) j).trans (congrArg Fin.val same))
  obtain ⟨_,_,_,_,_,_,_,_⟩ := ar.writer_order
  refine ⟨primary,fun j hj n₁₃ n₄₆ => (keep j (by omega) (.inl (by omega)) n₁₃ n₄₆).trans
    (congrArg Fin.val (done.low j hj)),?_⟩
  intro j lo hi
  exact keep j hi (.inr lo) (by omega) (by omega)

open SignedTaskArena DiagonalTallyAllocation DiagonalTallyCellReports

include chosen writer handoff observed in
/-- On this prefix's own report memory, the native publisher, selected writer,
and signed reporter preserve the host pointers and compacted demand count. -/
theorem PreparationFrame.WriterProjection.jointReportWords
    (task : SignedTaskArena.Layout) (cube : task.cube=ar)
    {placed : Memory w} {base offsets ctl live ports bundles bits description : ℕ}
    (publishedAt : (published x u).val.2.2=Packing.Directory.ISA.publish placed
      (pub x u 0).val base (D.directory pp lp))
    (fits : (D.directory pp lp).length < 2^w)
    (host : Fin bundles → Fin task.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cs : List (ReportCell l)} {cur : ReportCursor} {banks : CellBanks.Layout}
    (seed : PreparedReportInput (pub x u) (V(u)).controls.val.2.2 cs cur description)
    (ready : OpenSuffix.Ready (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      (pub x u 0).val (readings (V(u)).owned.val.2.2) w)
    (position : OpenSuffix.Placement (task.openInputs u.val (pub x u 0).val offsets ctl live ports bundles bits host header)
      task.cube task.before (pub x u 0).val (readings (V(u)).owned.val.2.2))
    (alloc : ReportAllocation task.before task.after banks l cs cur) (start : banks.bankStart=task.cube.cellBank) :
    let ram := readings (V(u)).reports.val.2.2
    ReportWords task (pub x u 0).val
      (readings (Packing.Directory.ISA.publish placed (pub x u 0).val base (D.directory pp lp)))
      (readings (received x u).history.dataInput) ram true ∧
      (FragmentRows.Layout.fromFrame (pub x u 0).val ram).count=(D.directory pp lp).length := by
  intro ram
  have keep := PreparationFrame.WriterProjection.jointHostRetention F x B id a received chosen writer handoff observed u
  rw (occs := .pos [1]) [←cube] at keep
  rw (occs := .pos [1]) [publishedAt] at keep
  have words := task.signed_report_words host header (V(u)).controls (V(u)).reports seed keep ready position alloc start
  exact ⟨words,words.compacted_count fits⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSparseVisit

/-! # The sparse patch on the real signed argument history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM FragmentRows SignedTaskArena CellPacket

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "f" => FragmentRows.Layout.fromFrame (readings pub 0) (readings m)

/-- Split a genuine returning argument trace once. The emitter and the patch
obtained from its first two returns name exactly the live memory of its last
three native producers, for all original and supplemental cell descriptors. -/
theorem signed_argument_patch {ctl u v k team offsets live ports : ℕ} (x : Returns SignedPrep.arguments pub mac s m)
    (fit : (f).Fits w (readings m)) (pointer : readings m (head+92)=ctl)
    (words : ∀ i : Fin 37, readings m (ctl+i.val)=a.controls i.val)
    (before : head+112 ≤ ctl) (start : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count=a.cube.cables) (raw : readings m (head+9)≤a.cube.maxRows)
    (cells : readings m (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w) :
    let visits := (argumentVisitsEquiv pub mac s m).symm x
    let R := a.controlRows team head offsets ctl live ports
    ∃ e : SparseEmission a f m fit cells.symm, e.bank=visits.1.val.2.1 ∧ e.output=visits.1.val.2.2 ∧
      ∀ (Site : Type) (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record),
      R.toLayout.Fields (readings e.output) → R.toLayout.Room (readings e.output) w →
      (∀ c < R.cells, readings e.output (R.sorted+R.padded+(R.stops+c))-readings e.output (R.sorted+R.padded+c)-1 =
        3*((p c).parts.length+3)) →
      ∃ patch : SparsePatch (w:=w) Site R (readings e.output), patch.placed=p ∧ patch.geometry=geom ∧ patch.extra=extra ∧
        patch.built=visits.2.1.val.2.2 ∧ ∃ last : Returns
          (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac visits.2.1.val.2.1 patch.built,
          last.val.2.2=x.val.2.2 := by
  intro visits R
  obtain ⟨e,bank,mem⟩ := emission_of_return pub mac s m a fit pointer words before start cables raw cells high visits.1.property
  refine ⟨e,bank,mem,?_⟩
  intro Site p geom extra fields room span
  have checked := TypedTaskBuilder.program_run pub mac e.bank e.output R.toLayout rfl fields room
  obtain ⟨es,t,mt,run,_,image⟩ := checked
  rw [bank,mem] at run
  have state := (visits.2.1.property.unique_of_deterministic (by decide) run).2.2
  let patch : SparsePatch (w:=w) Site R (readings e.output) :=
    ⟨visits.2.1.val.2.2,p,geom,extra,room,(congrArg readings state).trans image,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,visits.2.2,?_⟩
  have finish := argumentVisitsEquiv_val pub mac s m visits
  rw [show argumentVisitsEquiv pub mac s m visits=x from Equiv.apply_symm_apply ..] at finish
  exact (congrArg (fun z => z.2.2) finish).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
