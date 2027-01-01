module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0514B
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0496B
public import OAI.Computability.BorderVNP.PlaneProof.S0509B
public import OAI.Computability.BorderVNP.PlaneProof.S0513
public import OAI.Computability.BorderVNP.PlaneProof.S0486B
public import OAI.Computability.BorderVNP.PlaneProof.S0462B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeRoutePackedExteriorLayouts

/-! # Physical wire-layout independence for genuine exterior-indexed public executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- All executions on the common packed network and copied header yield one compact data list, one ordered
routing table, and one typed wire layout. The common group and cell owners follow from the label and
directory programs on the separate processor memories. The calibrated layout fields are the actual
outputs of the public budget guard and descriptor writers. -/
theorem packed_exterior_layouts {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w)) (final : T → ℕ → ℕ)
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    {r link : ℕ} (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (L : T → WireLayout (R+1) r link) (teams : R+1=a.teams) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, NativeEntry a frame controls axis R (input u) (readings (mem u)) (final u)) →
      (∀ u, DirectorySources a frame controls axis (fun m => a.ScannerWords frame (team u).val axis.val
        (fun g => (group u g).val) (readings (pub u)) m rows) w (final u)) →
      (∀ u, (L u).header=raw.length ∧ (L u).width=tableWidth (exteriorTable a frame directory (pp u) (lp u))
        (exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u)) teams) →
      ∀ u, directory.directory (pp u) (lp u)=directory.directory (pp ref) (lp ref) ∧
        exteriorTable a frame directory (pp u) (lp u)=exteriorTable a frame directory (pp ref) (lp ref) ∧
        exteriorRows a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) =
          exteriorRows a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) ∧
        (L u).width=(L ref).width ∧ L u=L ref := by
  intro dir cells input group owner edges data labelPlace native sources calibrated
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace final
    f old fresh profile gates outputs bits off ell raw pins fit labelRun count room rows axes positive
    N cell recv width edges data labelPlace native sources
  exact exterior_tables_of_placement ref a directory pp lp frame hostCell id bitsAt placed keys bounds
    owner ⟨axis,rows⟩ group owners L raw.length teams calibrated

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedAdmittedWriters

/-! # The complete native group writer for an admitted signed broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing Packing TeamContraction CubeHeaderInstall VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LocalRow JointHeader

variable {w R X : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
  {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout}
  {slotted : Memory w} {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells}
  {id : I ↪ ℕ} {widths : I → ℕ} (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
  (f : BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
  (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (word : Broadcast ar.n ar.header.d ar.header.cap)

local notation3 (prettyPrint := false) "published" => Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "ix" => readCode (ar.n+1) word.1
local notation3 (prettyPrint := false) "axis" => Fin.ofNat (ar.n+1) ix
local notation3 (prettyPrint := false) "dec" => Prod.mk axis (fun p j => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "wl" => weightLayout ar (pub 0).val ix
local notation3 (prettyPrint := false) "tl" => teamLayout ar R
local notation3 (prettyPrint := false) "initial" m => powerHeaderImage ar f.dst (readings m)
local notation3 (prettyPrint := false) "labelTicks" => labelPrefixCost (pub 0).val (readings published)
local notation3 (prettyPrint := false) "ticks" => ((labelTicks+publicBootCost ar f.dst)+(minimumCost ar.n+
  (GroupWeights.ticks wl+TeamNative.assignmentTicks tl+(TeamBudget.setup.slots+(R+1)*(TeamBudget.row.slots+1)+1))))+
  directoryTicks ar (pub 0).val
local notation3 (prettyPrint := false) "owners" m => fun j : Fin ar.header.d => TeamNative.owner R ((wl).weight (initial m)) j.val

include P in
/-- A declaration passing the true label and histogram guards yields a physical
eleven-stage return with its writer receipts and measured charge. Its first
label memory is available for comparison across different exterior assignments. -/
theorem admitted_writers
    (room : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs width off ell controls G claims pad word R X)
    (range : declarationInRange word) (minimum : declaredMinimum word)
    (admitted : ∀ {es z m}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg
      published es z m → capacities wl tl X (initial m)) :
    ∃ es z selected, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published es z selected ∧
      traceCost es ≤ labelTicks ∧ (∀ j<ar.publicBase, readings selected j=readings published j) ∧
      TestRun pub mac (.block (beforeWriters ar.n (selectorWidth ar.n ar.K ar.h))) reg published
        ticks (declarationInRange word ∧ declaredMinimum word ∧ capacities wl tl X (initial selected))
        (fun h => WriterSources ar (pub 0).val controls f.team R dec (owners selected) (readings pub)
          (initial selected) (readings published) h.mem w) ∧
      ∃ events endReg out, ∃ H : WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) pub mac reg published events endReg out,
        ReturnedWriters ar D pp lp (ar.receivingOwner (pub 0).val axis R (initial selected)) dec (owners selected)
          pins H ∧ traceCost events ≤ ticks+writerTicks (D.directory pp lp).length ar.header.d := by
  obtain ⟨es,z,selected,run,cost,low,source,forward⟩ :=
    P.raw_schedule f old fresh gates outputs width off ell controls mac reg G claims pad word R X
      room.boot room.geometry room.frameSpace room.copied room.alphabet room.blocks room.bank room.arena
      room.labels room.cells room.teamCount room.teamArena room.budget room.million room.scaled room.controlLow
      room.pointers room.processors room.payload room.fields room.rawSpace room.records
  exact ⟨es,z,selected,run,cost,low,source,forward.1 ⟨range,minimum,admitted run⟩⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySignedHeaderRoute

/-! # The parsed signed claim at the genuine route and owned traversal return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots JointHeader SignedTaskArena
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)} (sa : SignedTaskArena.Layout)
variable {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
variable {F : TeamRows.Returns (Fin (R+1)) sa.cube w}
variable {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
  Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {count : ℕ}

set_option maxRecDepth 9000 in
/-- The original parsed header lies below all packet banks. Every genuine route,
fixed table installation and owned traversal preserves each of its physical words
except the two published frame counts. -/
theorem SharedWriters.returned_header_word (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (lo : x<sa.cube.header.header)
    (shared : x≠(F.pub u 0).val+13) (owned : x≠(F.pub u 0).val+46) :
    readings (F.output u) x=src u x := by
  have setup := writer.owned_setup symbols handoff receipt u
  let frame := CubeConstants.inArena template sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  let base := CubeConstants.idBase sa.cube.stop sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s
  obtain ⟨_,installed⟩ := handoff.install u
  have install := CubeConstants.install_run (H u).pub (H u).macros (H u).history.val.2.1 (H u).history.val.2.2
    frame base sa.id (handoff.fits u) (handoff.fields u)
  have image := ((install.asTest (detOfUnsigned _ (CubeConstants.install_unsigned sa.id).1)).sound installed).2
  have below : x<sa.cube.stop := by
    obtain ⟨_,_,_,publicBase,pair,cell⟩ := sa.cube.separated
    have primary := sa.cube.group_order.1
    omega
  have kept := ReaderKept.afterOwned_word sa.cube template sa.id image setup (F.path u) x ⟨by omega,below⟩ owned
  have old := writer.returned_static sa.cube (readings (H u).pub 0) count (handoff.table u) u x
    (lo.trans_le (Evaluator.secondary_le_records sa.cube)) (by rw [handoff.frame]; simpa only [handoff.pub,readings] using shared)
  exact (congrArg Fin.val kept).trans old

/-- On the positive branch the original arbitrary parsed claim, the descriptor
pointer and machine width all survive into the recovered owned return. -/
theorem SharedWriters.returned_header_seed {reserve axes groups cap width : ℕ}
    (A : StartupArena) (p : PositiveFields reserve axes groups cap sa.cube.teams sa.dim width)
    (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) sa.cube.header.blocks sa.cube.K sa.cube.h decl group)
    (handoff : OwnedHandoff f g src sa.cube decl group template sa.id count F)
    {q : NativeAssignments.Routed (b := sa.cube.b) (s := sa.cube.s) owners}
    (receipt : ObservedOwned sa.cube decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (prior : Memory w) (frame : (F.pub u 0).val=A.frame)
    (size : A.header=PositiveFields.width reserve axes groups cap sa.cube.teams sa.dim width)
    (position : A.next ≤ sa.cube.header.header) :
    let raw := rawAddress A reserve axes groups cap
    HeaderSeed sa p (F.pub u) raw u.val prior →
    (∀ x,headerSeedRead A.frame raw (sa.cube.teams*sa.dim*width) x → src u x=readings prior x) →
    HeaderSeed sa p (F.pub u) raw u.val (F.output u) := by
  intro raw seed before
  apply seed.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,endPins⟩ := rawAddress_room sa A size
  have under := (seedRead_before_pins sa A size hx).trans_le (endPins.trans position)
  exact Fin.ext ((writer.returned_header_word sa symbols handoff receipt u x under
    (frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide))
    (frame ▸ headerSeedRead_other hx lower (j:=46) (by decide) (by decide))).trans (before x hx))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedReaderClock

/-! # Charging the actual lead reader before agreement of all shared tallies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator DiagonalTallyRAM
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- On a returning lead-team finish the serialized sums of the actual common
claims supply binary inputs to this chosen reader. Its charged clock covers
every return, including a subtotal which a different team rejects. -/
theorem ChosenReader.leadTicks_after_finish {sites t link inner length : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (subt : ℕ) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) {loadedBank : Bank w} (boot : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    {pre : Bank w} {postCells : Memory w} (claims : List (List Bool))
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (h : PositiveFields.FinishInput 0 rows subt pub mac pre postCells claims) (arena : h.post=l.after)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre postCells) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr loadedBank boot →
    pub 20=word w start → (pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    (∀ k < l.after.start, k≠(pub 0).val+35 → h.selected k=postCells k) →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 postCells →
    ∀ ret : Returns leadEntry pub mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet source pins loaded op frame stride total width fits sep geometry index advice endFit protect before ret
  have packetLen : packet.entry.length=6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (packetLen ▸ advice) endFit
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have kept := ReaderKept.after_finish A packet.entry.length bits l h.raw (par+Fintype.card J) (T+1) 0 subt pub mac pre h.bank
    boot selected.val.2.2 postCells h.selected h.earlier h.operands claims h.prepare protect alloc z.property frame advice
    index geometry cap before
  have dimEq : l.dim=par+Fintype.card J := by rw [Layout.dim,pdim,←gdim]
  exact reader.returnedClaimTicks l A pdim gdim extension W star ext row col f off copied pub mac hdr bank boot
    z.val.2.2 selected tape h z rfl loaded op frame room.1 stride total width fits sep kept room.2.1 room.2.2.1
    room.2.2.2 endFit (by rw [arena,Layout.tallyBits,dimEq,teams]) ret

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalUniformPostReceipt

/-! # Uniform phase windows of actual local post-call receipts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open DiagonalTallyRAM DiagonalTallyMaterialize DiagonalTallyCellReports DiagonalResidueRAM
open TeamContraction.ProcessorSlots RoutingISA.SignedTaskArena

variable {teams dim subt w : ℕ} {team : Fin teams} {rows : Fin teams → Fin dim → ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {pre : Bank w} {mem : Memory w} {claim : List (List Bool)}
    (h : FinishInput team rows subt pub mac pre mem claim)

/-- All returning nonlead teams read their original team guard from the actual
post-call directory. Only the six-instruction branch is traversed by the reader. -/
theorem FinishInput.nonleadTicks (l : SignedTaskArena.Layout) (A : StartupArena)
    (arena : h.post=l.after) (protect : ∀ k<l.after.start, k≠(pub 0).val+35 → h.selected k=mem k)
    (frame : (pub 0).val=A.frame) (placement : A.next≤l.cube.header.header)
    (teamWord : (mem (pub 0).val).val = team.val) (off : team.val≠0)
    (z : Returns (finishExpansion signedOccurrences) pub mac pre mem)
    (v : Returns leadEntry pub mac z.val.2.1 z.val.2.2) : traceCost v.val.1≤7 := by
  have alloc := h.allocation
  have cap := h.capacity
  rw [arena] at alloc cap
  have initial : ReaderKept A 0 0 mem mem mem := ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl,fun _ _ => rfl⟩
  have kept := ReaderKept.after_finish A 0 0 l h.raw dim teams team.val subt pub mac pre h.bank mem mem mem
    h.selected h.earlier h.operands claim h.prepare protect alloc z.property frame (by simp) (Nat.zero_le _) placement cap initial
  have saved := kept.control 0 (by decide)
  rw [Nat.add_zero,←frame] at saved
  have other : z.val.2.2 (pub 0).val ≠ 0 := fun eqn => off (teamWord.symm.trans ((congrArg Fin.val saved).symm.trans (congrArg Fin.val eqn)))
  exact (lead_other_ticks other v.property).1 |>.le.trans (by decide)

/-- Convert the separately measured finish costs on an actual team to the
uniform physical phase. The complete rectangle shares the batch allowance
with the actual selected reader. -/
theorem uniform_finish_of_packet {batch R X P L fixed K F H units words powers rectangle cost : ℕ}
    (source : cost ≤ F*units+64*(words+powers+H*units)+rectangle)
    (global : words≤P) (localSize : powers≤L) (cube : units≤2*L) (bank : rectangle≤batch) :
    cost ≤ (uniformWindows batch R X P L K fixed F H).finish := by
  have paidF := Nat.mul_le_mul_left F cube
  have paidH := Nat.mul_le_mul_left H cube
  change cost ≤ 65*P+(64+2*F+128*H)*L+batch
  calc
    cost ≤ F*(2*L)+64*(P+L+H*(2*L))+batch :=
      source.trans (by gcongr)
    _ ≤ _ := by ring_nf; omega

end TeamContraction.JointHeader.PositiveFields

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction.JointHeader.PositiveFields
variable {w : ℕ}

/-- Local tagged rows and the true post-call accumulator at the end of a
returning team's fragment and typed private writer. The measured bound
uses this team's actual report cells, power slots and owned vertices. -/
structure PhysicalPost {teams d width : ℕ} (team : Fin teams) (l : SignedTaskArena.Layout)
    (P L F H : ℕ) (pub : Arg → Word w) (rt : TeamOpcode.Macros w 8)
    (pre : Bank w) (m : Memory w) (z : Returns (finishExpansion signedOccurrences) pub rt pre m) where
  /-- Bit fields of the shared subtotal claim presented to the tally suffix. -/
  claims : List (List Bool)
  /-- Natural subtotal in each team and coordinate, with the local row certified by `receipt`. -/
  rows : Fin teams → Fin d → ℕ
  /-- Inputs and execution witnessing the local operand counts and allocation for the tally suffix. -/
  receipt : FinishInput team rows width pub rt pre m claims
  location : receipt.post=l.after
  retained : ∀ k<l.after.start,k≠(pub 0).val+35 → receipt.selected k=m k
  /-- Allowance for the public gadget report fields in the finish cost. -/
  words : ℕ
  /-- Allowance for the weighted power slots in the team’s cell reports. -/
  powers : ℕ
  /-- Allowance for the cube work and the team’s owned vertex visits in the finish cost. -/
  units : ℕ
  occupied : words ≤ P
  slots : powers ≤ L
  localUnits : units ≤ 2*L
  measured : traceCost z.val.1 ≤ F*units+64*(words+powers+H*units)+512*(teams+1)*(d+1)*(w+1)

/-- Read the same local receipt at its canonical original team and coordinate
cardinalities. This changes indices only after proving both size identities. -/
def PhysicalPost.reindex {T T' d d' width P L F H : ℕ} {i : Fin T} {u : Fin T'}
    {l : SignedTaskArena.Layout} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {pre : Bank w} {m : Memory w} {z : Returns (finishExpansion signedOccurrences) pub mac pre m}
    (data : PhysicalPost (d:=d) (width:=width) i l P L F H pub mac pre m z)
    (count : T=T') (dimension : d=d') (slot : i.val=u.val) :
    PhysicalPost (d:=d') (width:=width) u l P L F H pub mac pre m z := by
  subst T'
  subst d'
  obtain rfl : i=u := Fin.ext slot
  exact data

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end
