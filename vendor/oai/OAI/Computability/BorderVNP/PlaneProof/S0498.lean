module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0403B
public import OAI.Computability.BorderVNP.PlaneProof.S0492B
public import OAI.Computability.BorderVNP.PlaneProof.S0401

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDemandPublication

/-! # The actual signed demand publication and its slotted writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
open scoped Classical BigOperators

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
/-- The same true terminal image produces the two native publication runs, their
time bound, their exact final RAM, and the bounded sparse writer for this team.
The global addressing extent and the local cell stride can be charged separately. -/
theorem signed_publication {D s p depth k b w d : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    {σ : Type*} [Fintype σ] (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (N : Network D P bits) (cell : N.Site → Fin task.cube.cells) (aux : N.Site → ℕ)
    (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (F : Fields s task.cube.cables p task.cube.cells depth k b σ) (x : σ → Bool)
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c, (F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ t, bits (live t)=dir.block) (arena : StartupArena) (u : Fin arena.teams)
    (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w) (origin gap : ℕ)
    {f : BroadcastFrame} {advice : AdviceLayout} {hdr : List Bool} {z : Bank w} {saved profile : Memory w}
    (guess : ℕ → Bool) (extent : ℕ) (mac : TeamOpcode.Macros w 8) (reg : Bank w) :
    let B := arena.operands u slot packet
    let args := core (withDemandBase (task.routeBank arena.frame other) arena.next) origin task.cube.cables task.cube.cells
    let pub := B.bank args
    let pl := privateLayout arena.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
    let lo := (bases origin task.cube.cables task.cube.cells dir.entries).livePairs
    let sc := Sum.elim (fun v : SuppliedWord N cell => v.1) (id : Fin task.cube.cells → Fin task.cube.cells)
    let sw := Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
    let si := reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
    B.Fits w → arena.next+7*dir.candidates ≤ origin → task.cube.records < 2^w →
    (packet.extension (41 : Fin 81)).val = task.cube.hostDirectory →
    arena.next+7*dir.candidates ≤ task.cube.header.header →
    dir.teams=arena.teams → dir.processors=arena.processors → dir.literal=arena.literal → dir.link=arena.link → 0<dir.fields →
    dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) → dir.DestinationBounds →
    (∀ c, suppliedSize N cell c+gap+(∑ j, if cell (original j)=c then dir.description else 0) ≤ task.cube.cellStride) →
    ∀ {fields : Pins.ProcessorFields B.layout}, JointHeader.BootHeaderState fields f advice packet pub hdr z saved →
    (∀ j < arena.next, profile j=Pins.preparedMemory B.layout guess saved B.layout.count j) →
    Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings profile) →
    Header arena.frame origin task.cube.cables task.cube.cells dir.entries (readings profile) →
    DirectoryHeader dir arena.frame profile →
    let controls := controlsBase origin task.cube.cables task.cube.cells dir.entries (dir.teams*dir.sites)
    readings profile (arena.frame+92) = controls → readings profile (controls+8) = gap →
    controls+8 < 2^w → 0 < dir.teams → dir.processors ≤ dir.sites → dir.entries ≤ dir.teams*dir.sites →
    (∀ c, suppliedSize N cell c+gap+dir.entries*dir.description ≤ extent) →
    Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw lo extent) < 2^w →
    ∃ (es fs : List (TeamRAM.Event w)) (r₁ r₂ : Bank w) (mid : Memory w),
      let pp := Directory.ISA.placement (readings mid) pl.raw
      let lp := Directory.ISA.placement (readings mid) lo
      let final := Directory.ISA.publish mid arena.frame arena.next (dir.directory pp lp)
      Runs pub mac PrivatePlacement.program reg profile es r₁ mid ∧
      pl.Fits w (readings profile) ∧ pl.Image (readings profile) dir.entries (readings mid) ∧
      Runs pub mac Directory.ISA.program r₁ mid fs r₂ final ∧
      Runs pub mac (.seq PrivatePlacement.program Directory.ISA.program) reg profile (es++fs) r₂ final ∧
      traceCost (es++fs) ≤ deliveryScanTicks dir.entries dir.teams dir.sites ∧
      (∀ e ∈ es++fs, e.choices = [] ∧ e.sign = .plus) ∧
      ∃ writer : SlottedWriter task.cube dir pp lp B.layout pub mid arena.next (Sum.elim sc (cell ∘ original))
        (numbered si) (Sum.elim sw (fun _ => dir.description)), ∀ key,
          writer.placement.key key = key.elim Sum.inr (fun j => Sum.inl (Sum.inl (suppliedPort N cell (live j)))) := by
  intro B args pub pl lo sc sw si fits reserve recordsFit host rawRoom dt dp dl link fieldsPos tail bound
    localCap fields boot resident img header directory controls ptr gapAt controlRoom teams sites originals globalCap enough
  have same : (pub 0).val = arena.frame := B.frameBase_word _ fits
  have start : arena.frame+112 ≤ arena.next := by
    dsimp [StartupArena.next,StartupArena.hbase,StartupArena.ibase,StartupArena.broadcastBase,StartupArena.dense]
    omega
  have prior : arena.next ≤ origin := (Nat.le_add_right ..).trans reserve
  have low : lo ≤ controls := by dsimp only [lo,controls,controlsBase]; omega
  have o : origin ≤ lo := by dsimp only [lo,bases]; omega
  have nextFit : arena.next < 2^w := (prior.trans (o.trans low)).trans_lt (by omega)
  let live₀ := live ∘ finProdFinEquiv.symm
  let num := Directory.ISA.placementBound dir pl.raw lo extent
  have small : num < 2^w := by
    refine lt_of_le_of_lt ?_ enough
    change num ≤ Directory.ISA.wordBound num
    unfold Directory.ISA.wordBound
    nlinarith [Nat.zero_le (num^4),Nat.zero_le (num^3),Nat.zero_le (num^2)]
  have extentRoom : extent < 2^w := (show extent ≤ num by dsimp only [num,Directory.ISA.placementBound]; omega).trans_lt small
  have frameRoom : arena.frame+92 < 2^w := by omega
  have fr := (resident_frames arena u slot packet guess same boot resident).1
  have dims : dir.teams=B.layout.teams ∧ dir.processors=B.layout.processors ∧
      dir.literal=B.layout.literal ∧ dir.link=B.layout.link := ⟨dt,dp,dl,link⟩
  obtain ⟨shape,base⟩ := decoded_demand_header dir B (task.routeBank arena.frame other) arena.next origin
    task.cube.cables task.cube.cells profile dims fits nextFit fieldsPos fr (same ▸ directory)
  have ready := img.privateFit N cell aux siteID edgeID portID F net ids wireFit original live₀ arena.frame origin
    dir.description gap (readings profile) frameRoom (ptr ▸ controlRoom) (low.trans_lt (by omega))
    (fun c => (globalCap c).trans_lt extentRoom)
  have made := img.publish_directory dir N cell aux siteID edgeID portID F net ids wireFit original live₀ origin
    arena.next gap extent pub mac reg profile (same ▸ header) shape base (by rw [same,ptr]; exact gapAt)
    (by rw [same,ptr]; exact controlRoom) (by rw [same]; omega) reserve bound teams fieldsPos sites originals globalCap enough
  rw [same] at made
  obtain ⟨es,fs,r₁,r₂,mid,first,middle,second,both,cost,events⟩ := made
  refine ⟨es,fs,r₁,r₂,mid,first,ready,middle,second,both,cost,events,?_⟩
  refine ⟨signedSlottedWriter task dir N cell aux siteID edgeID portID F x net ids wireFit original live liveWidth
    arena u slot packet other origin gap guess fits prior nextFit recordsFit host rawRoom dt dp dl fieldsPos tail
    bound localCap boot resident img ready middle,?_⟩
  intro key
  cases key <;> rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentDirectoryInputArena

/-! # The schedule clock's fragment inputs at the actual signed-arena addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

variable {w u v k ctl : ℕ} (pub : Arg → Word w) (m : Memory w) (a : SignedTaskArena.Layout)
local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem

/-- Construct the argument stage's real fragment input from its post-report RAM.
The emitter's three scans determine the occupied row count. Its count store and
the signed arena's preserved scalar controls supply the bucketer's header. -/
noncomputable def FragmentDirectoryInput.ofArena (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (low : head+112 ≤ ctl) (below : ctl+37 ≤ a.fragments.quads)
    (cables : (f).host.count = a.cube.cables) (raw : mem (head+9) ≤ a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k < 2^w) :
    FragmentDirectoryInput pub m := by
  let info := FragmentArena.bucket_after_emitter a mem ptr words low below cables raw high
  refine ⟨f,a.fragments.bucket ((f).stream mem).length,ctl,rfl,fit,?_,rfl,cellCount.symm,
    info.1,info.2.1,info.2.2.1,info.2.2.2⟩
  change a.fragments.quads = mem (mem (head+92)+28)
  rw [ptr]
  exact (words ⟨28,by decide⟩).symm

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterOwnedStaticWords

/-! # Transporting all earlier geometry and public table words to the physical host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator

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

/-- All source words below the public routing records that are outside the mutable
owned-group arrays survive the actual shared writer, transmission, constant installer,
and owned-group execution. This covers both the low geometric cable directory and the
higher public label, ordinal, pair and receiving-cell directories. -/
theorem SharedWriters.owned_output_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ g.frame+13) (directory : x ≠ readings (F.pub u) 0+46) :
    readings (F.output u) x = src u x := by
  have old : F.output u x = F.input u x := by
    rcases extent with low | high
    · exact CubeTriple.native_return_low (writer.owned_setup symbols handoff receipt u) (F.path u) x low directory
    · exact (writer.owned_readback symbols handoff receipt u).above x high
  have region := ar.writer_order
  have stop : ar.records ≤ ar.stop := (Nat.le_add_right ..).trans (region.2.2.2.2.2.2.1.trans region.2.2.2.2.2.2.2)
  obtain ⟨_,install⟩ := handoff.install u
  have kept := TeamHistory.install_before (H u) (CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s)
    (CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s) id (handoff.fits u) (handoff.fields u) install x (before.trans_le stop)
  exact (congrArg Fin.val old).trans ((congrArg Fin.val kept).trans
    (writer.returned_static ar (readings (H u).pub 0) count (handoff.table u) u x before emitter))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockNativeInput

/-! # Registering physical source rows for the three native argument writers

The typed memory is obtained by executing the genuine sparse writer after
the supplemental stores. Its directory, span bits, and report tail therefore
have the same physical origin as the subsequent packed private calls.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode
open CellPacket.Supplement.Batch

/-- Construct the complete private preparation input using the native word
image at the end of compression. The old geometric descriptors and original
chunks are the source fields that survive the sparse publications. -/
noncomputable def SparseCallInput.ofNative {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (controls : ℕ) (merge : ℕ → Cell) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task) (D : ℕ → Directory) (priv : ℕ → ℕ)
    (external : ℕ → SparseExterior.Field) (fp : (pub 0).val=l.frame) (frame : l.frame+92 < 2^w)
    (pointer : readings m (l.frame+92)+11 < 2^w) (len : readings m (l.frame+90)=l.count)
    (base : readings m (l.frame+89)=l.tasks) (ctrl : readings m (readings m (l.frame+92)+11)=controls)
    (space : l.tasks+7*l.count ≤ 2^w) (controlSpace : controls+4*l.count ≤ 2^w)
    (source : ∀ i < l.count, Stored (merge i) l.tasks controls i m ∧ Room (merge i) w)
    (apart : ∀ i < l.count, ∀ j < i, ∀ a ∈ (merge i).sources l.tasks controls i, (merge j).Outside a)
    (header : l.control+36 < 2^w) :
    let patched := written m merge l.count
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub patched
    l.Loaded (readings patched) → (∀ i < l.count, (owned i).Initial l i patched) →
    (∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a) →
    SparseExterior.Protected l owned original → readings patched (l.frame+30)=w →
    (∀ i < l.count, (original i).Stored patched l.tasks i ∧
      WordsAt (readings patched) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings patched)) →
    (∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k)) →
    (∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j)) →
    TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub patched tasks l.count →
    (∀ i < f.count, readings patched (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (priv i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) → SparseCallInput pub m := by
  intro patched tasks f loaded initial independent protect width prior registers owners allocation room control ordinals cap
  have produced : ∃ mt : Memory w, readings mt=SparseExterior.written l owned (readings patched) l.count := by
    obtain ⟨_,_,mt,_,_,post,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s patched l owned fp loaded frame
      header initial independent
    exact ⟨mt,post⟩
  let compressed := produced.choose
  have image : readings compressed=SparseExterior.written l owned (readings patched) l.count := produced.choose_spec
  have typed := (typedDirectory_of_sparseImage pub patched compressed l owned original D priv external fp loaded frame
    image protect width prior registers owners space allocation room control ordinals cap).1
  exact ⟨l.tasks,controls,l.count,n,merge,fp ▸ frame,fp ▸ pointer,fp ▸ len,fp ▸ base,fp ▸ ctrl,space,controlSpace,
    source,apart,l,owned,fp,header,loaded,initial,independent,compressed,image,tasks,_,typed⟩

private theorem codeWord_injective : Function.Injective RationalHitting.StackLanguage.codeWord := by
  intro a b
  induction a generalizing b with
  | nil => cases b <;> simp [RationalHitting.StackLanguage.codeWord]
  | cons x xs ih =>
    cases b with
    | nil => simp [RationalHitting.StackLanguage.codeWord]
    | cons y ys =>
      simp only [RationalHitting.StackLanguage.codeWord,List.cons.injEq,true_and]
      rintro ⟨rfl,h⟩
      exact ⟨rfl,ih h⟩

/-- The geometric and private sidecar fields determine the original packet
prefix, independently of the representation used for the exterior suffix. -/
theorem supplemented_packet {Site : Type} (l : CellPacket.Supplement.Layout) (p : Placed Site) (base : ℕ)
    (extra : List Record) :
    (CellPacket.Supplement.task l p base extra).packet =
      Packet.bits {p.directory with records:=p.rows++extra} p.privateWires := by
  have both := CellPacket.Supplement.payload_eq l p base extra
  apply codeWord_injective
  exact List.append_cancel_right both

/-- Each actual owned call word selects its unique compact task ordinal,
whose geometric prefix and sparse field correspond to that original cell. -/
theorem produced_ordinals {w : ℕ} {Site : Type} (pub : Arg → Word w) (patched : Memory w)
    (l : CellControlRows.Layout) (raw : ℕ → ℕ) (cells : ℕ → SparseExterior.Owned)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (roster : OwnerTable pub patched ⟨l.team,l.calls,l.cells⟩ (l.owner raw)) :
    let original := fun i => (produced l raw p geom extra i).typed
    let owned := fun i => cells (TypedTaskBuilder.globalCell l.toLayout raw i)
    let f := Frame.ofMemory pub patched
    ∀ i < f.count, readings patched (f.address i)=f.team →
      ∃ j < l.before raw l.cells, (original j).callRow=f.address i ∧
        (original j).cell.packet=Packet.bits (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).directory
          (TypedTaskBuilder.augmentedInput l.toLayout raw p extra i).privateWires ∧ (owned j).field=(cells i).field := by
  intro original owned f i hi assigned
  have hf : f=⟨l.team,l.calls,l.cells⟩ := roster.frame
  rw [hf] at hi assigned ⊢
  have own : l.owner raw i=l.team := (roster.atRow i hi).symm.trans assigned
  refine ⟨l.before raw i,l.before_strict raw hi own,?_⟩
  have ordinal := TypedTaskBuilder.global_at l.toLayout raw hi own
  simp only [original,owned,produced,ordinal,Owned.typed,TypedTaskBuilder.augmentedInput]
  exact ⟨by simp [TypedTaskBuilder.Layout.call,Frame.address,Nat.add_comm,Nat.mul_comm],supplemented_packet ..,True.intro⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedEmitted

/-! # The genuine geometry-emitted field validator in the numeric owned-cell table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
open FiniteEvaluator FiniteEvaluator.Merged RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}
    (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
    (sh : ∀ r, (S.tags r).length ≤ cap) (lh : ∀ r, (L.tags r).length ≤ cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → A) (number : A ≃ Fin C) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n)
    (portID : P ↪ Fin p) (state : N.Site → Site)
local notation3 "code" => number.toEmbedding.trans Fin.valEmbedding
local notation3 "key" => fun v => (number (cell v)).val
local notation3 "s₀" c => Merged.site N cell c siteID edgeID portID state

/-- The true sparse geometry compiler writes the merged validator of the
original field cell, even when that cell is named by an arbitrary semantic
type. Its literal box roster, immutable history records, rebased bindings
and bit-major report addresses are read in native row order. -/
theorem emitted_validator {F : Type*} [Fintype F] (c : A) (digits H : ℕ)
    (slot : Orig → ℕ) (fs : Orig → List Factor) (pub desc ext scratch burst : ℕ)
    (input : Fin (s₀ c).incoming → Bool) (claim : Fin (Fintype.card F) → Fin digits → Bool)
    (named : ∀ v, cells (siteID v)=number (cell v))
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N key siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs)=FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N key (key v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v)
    (privateWidth : (G₀).privateWires (number c).castSucc=(s₀ c).work)
    (report : (G₀).reports (number c).castSucc=Reports.fields (s₀ c).size (Fintype.card F) digits) :
    TypedBatch.cellInput ((G₀).placed (number c).castSucc H slot fs pub desc ext scratch burst
      (List.ofFn input++FiniteScalarRounds.stream F claim))=Merged.validator (s₀ c) digits input claim := by
  have body := placed_directory S L boxes sh lh priv rep args x y cells off box N key siteID edgeID portID state
    (number c) H slot fs pub desc ext scratch burst (List.ofFn input++FiniteScalarRounds.stream F claim)
    historical final table bitBase boxBase
  rw [report] at body
  have source := body.trans (CellKey.packet_directory N cell c siteID code (fun j => (cells j).val)
    (fun v => congrArg Fin.val (named v)) edgeID portID state _).symm
  rw [← Merged.report_directory] at source
  unfold TypedBatch.cellInput Merged.validator
  rw [source]
  exact congrArg (fun k => (⟨_,k,List.ofFn input++FiniteScalarRounds.stream F claim⟩ : CompactMachine.CellInput)) privateWidth

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end
