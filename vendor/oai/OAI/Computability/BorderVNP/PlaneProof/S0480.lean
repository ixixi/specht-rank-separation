module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0472B
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0228
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0473
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0293
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0473B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepPackets

/-! # The row and gate operands through owned rows, sparse exterior and typed calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows BorderVNP.Cube.Padding.Banks BorderVNP.FiniteEvaluator
open CellPacket.Supplement.Batch

variable {w : ℕ} {A : StartupArena} {entries pins : ℕ} {boot pinMem : Memory w}

/-- The fixed cube installer and genuine owned traversal retain every earlier word apart from the physical vertex count. -/
theorem afterOwned_word (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (x : ℕ) (low : x<actual ∧ x<a.stop) (ne : x≠l.frame+46) : final x=before x := by
  rw [CubeTriple.native_return_low P run x low.1 ne]
  apply Fin.ext
  change readings installed x=readings before x
  rw [image,a.constants_before f id (readings before) low.2]

/-- The genuine constant installer and an arbitrary returning owned traversal leave
the reader's ordinary controls and both pin arrays in place. The owned traversal
writes its result count at frame 46. -/
theorem afterOwned (a : CubeArena.Layout) (f : DiagonalTallyPacketEmit.Frame)
    (id : TableEntry a.n a.b a.h a.K a.s → ℕ) {before installed final : Memory w}
    (image : readings installed=CubeConstants.image (CubeConstants.inArena f a.stop a.n a.b a.h a.K a.s)
      (CubeConstants.idBase a.stop a.n a.b a.h a.K a.s) id (readings before))
    {l : TeamRowPrepare.Layout} {blocks : ℕ} {data : Data a.n l.d blocks a.b a.h a.K a.s}
    {owner : Fin l.d → ℕ} {power base stop actual claimed : ℕ}
    {rows : Sym2 (Fin l.d) → Fin (a.n+1) → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r es t} (P : PhysicalSetup data owner power base stop actual claimed rows pub installed)
    (run : Runs pub mac (ownedGroups a.n a.b a.h a.K a.s) r installed es t final)
    (old : ReaderKept A entries pins boot pinMem before) (frame : l.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (bounds : A.next ≤ actual ∧ A.next ≤ a.stop) : ReaderKept A entries pins boot pinMem final := by
  apply old.advance
  intro x hx
  have low := hx.below packet index
  exact afterOwned_word a f id image P run x ⟨low.trans_le bounds.1,low.trans_le bounds.2⟩
    (frame ▸ hx.ne_field (k:=46) (by decide) (by decide))

/-- The native task-row publisher and supplemental descriptor splice retain all lower words except the owned-cell count. -/
theorem afterSupplement_word {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (floor x : ℕ) (lo : x<floor) (ne : x≠rows.frame+90)
    (reserved : floor ≤ rows.calls ∧ floor ≤ rows.tasks ∧ floor ≤ rows.sorted ∧ floor ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    written m₁ (fun i => (owned i).cell) count x=m x := by
  intro owned count
  apply (preserve m₁ _ (i:=0) (Nat.zero_le count) x ?_).trans
  · apply Fin.ext
    change readings m₁ x=readings m x
    rw [image,task_published_outside _ _ x]
    change ¬((rows.tasks ≤ x ∧ x < rows.tasks+7*rows.cells) ∨
      (∃ c < rows.cells, x=rows.calls+3*c) ∨ x=rows.frame+90)
    rintro (⟨h,_⟩ | ⟨c,_,eq⟩ | eq) <;> omega
  · intro i _ hi
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows (readings m) placed geom extra room hi span
    change x≠(owned i).layout.merged ∧ (x<(owned i).layout.tail ∨ (owned i).layout.tail+12 ≤ x)
    change (owned i).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned i).layout.tail at tail
    omega

/-- The owned-row header and supplemental splice preserve the earlier advice and
indexes before exterior compression. They only alter high task, merged-count
and sorted descriptor tables, plus frame field 90. -/
theorem afterSupplement {Site : Type} (rows : CellControlRows.Layout) (m m₁ : Memory w)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (room : rows.toLayout.Room (readings m) w) (image : readings m₁=rows.toLayout.published (readings m))
    (span : ∀ c < rows.cells, readings m (rows.sorted+rows.padded+(rows.stops+c))-readings m (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (old : ReaderKept A entries pins boot pinMem m) (frame : rows.frame=A.frame)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (reserved : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged) :
    let owned := produced rows (readings m) placed geom extra
    let count := rows.before (readings m) rows.cells
    ReaderKept A entries pins boot pinMem (written m₁ (fun i => (owned i).cell) count) := by
  intro owned count
  apply old.advance
  intro x hx
  exact afterSupplement_word rows m m₁ placed geom extra room image span A.next x (hx.below packet index)
    (frame ▸ hx.ne_field (k:=90) (by decide) (by decide)) reserved

/-- All words below the sparse exterior compressor’s three output banks survive its exact write image. -/
theorem afterSparse_word (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (floor x : ℕ) (low : x<floor) (room : floor ≤ l.compact ∧ floor ≤ l.tasks ∧ floor ≤ l.counts) : mt x=m x := by
  apply Fin.ext
  change readings mt x=readings m x
  rw [image]
  apply SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le l.count) x
  intro i _ _
  simp only [SparseExterior.Owned.Outside,SparseExterior.Owned.dest]
  exact ⟨Or.inl (by omega),by omega,by omega,by omega⟩

/-- The real sparse exterior compressor only writes inside the per-cell byte
banks, two high task columns and the per-cell counts. -/
theorem afterSparse (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) {m mt : Memory w}
    (image : readings mt=SparseExterior.written l owned (readings m) l.count)
    (old : ReaderKept A entries pins boot pinMem m)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts) : ReaderKept A entries pins boot pinMem mt := by
  apply old.advance
  intro x hx
  exact afterSparse_word l owned image A.next x (hx.below packet index) room

/-- The true typed argument writer and every private call retain each addressed word below the call directory. -/
theorem afterTypedCalls_word (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (x : ℕ) (low : x<l.calls) : mf x=m x := by
  rw [CellDispatch.memory_after_owned_calls called]
  apply TypedBatch.preserve m tasks (i:=0) (Nat.zero_le _) x
  intro i _ hi
  exact TypedTaskBuilder.below l oldTable ar hi (by have := ar.calls; omega) (Or.inl low)

/-- Both the typed field packer and all possible private-call returns preserve
the lower words. This applies to the newly compressed exterior tasks as well. -/
theorem afterTypedCalls (l : TypedTaskBuilder.Layout) (oldTable : ℕ → ℕ) {tasks : ℕ → TypedBatch.Task}
    (ar : l.Arenas oldTable w tasks) {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {m : Memory w}
    {s es t mf} (called : Runs pub mac callOwnedCells s (TypedBatch.written m tasks (l.before oldTable l.cells)) es t mf)
    (old : ReaderKept A entries pins boot pinMem m) (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (room : A.next ≤ l.calls) : ReaderKept A entries pins boot pinMem mf := by
  apply old.advance
  intro x hx
  exact afterTypedCalls_word l oldTable ar called x ((hx.below packet index).trans_le room)

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsArenaBounds

/-! # The sparse fragment emitter in the signed cell and cube allocation

Every geometry operand and physical receiving-cell pointer precedes the
quad arena. The populated raw-row count controls the number of stores.
Both types of emitted intervals refer to addresses inside the true cell
bank, and control word 29 precedes the first output store.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open BorderVNP.Cube Packing RoutingOutputs Diagonal.ExternalSew.Fragments
open VPVNP.BurstRAM

/-- The public routing arrays, host directory and bank allocation all precede
the fragment output. The entire emitted capacity fits before the bucket
headers, including the reserved terminal row. -/
theorem arena_order (a : SignedTaskArena.Layout) :
    a.cube.header.header ≤ a.fragments.quads ∧ a.cube.hostDirectory+2*a.cube.cells ≤ a.fragments.quads ∧
    a.cube.stop ≤ a.fragments.quads ∧
    a.fragments.quads+4*(2*a.cube.cables+a.cube.maxRows) ≤ a.fragments.limit := by
  let c := a.cube
  have stop : c.stop ≤ a.fragments.quads := by
    change c.stop ≤ CubeConstants.arenaEnd c.stop a.id
    dsimp only [CubeConstants.arenaEnd,CubeConstants.idBase]; omega
  have pair : c.records ≤ c.pairBase := by dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]; omega
  have low := c.group_order.1
  have mid := c.separated.2.2.2.1
  have bank := c.separated.2.2.2.2.2
  have pairBank : c.pairBase ≤ c.cellBank := by dsimp only [CubeArena.Layout.cellBank]; omega
  refine ⟨low.trans (mid.trans (pairBank.trans (bank.trans stop))),pair.trans (pairBank.trans (bank.trans stop)),stop,?_⟩
  rw [a.fragments.footprint]
  change a.fragments.start+4*(2*c.cables+c.maxRows) ≤ a.fragments.start+
    7*(2*c.cables+c.maxRows+1)+4*c.cells+c.cells*a.p.scratchStride+1
  omega

/-- The actual contiguous geometry output puts all 37 controls before the
secondary cube header, from the native count of routing and suffix words. -/
theorem controls_before_header {fresh u k o b w m C J A tail : ℕ}
    (outputs : m*3+(RoutingOutputs.count m C J A+((C+(J+C))+(37+tail))) ≤ o) :
    let dest := GeometryAdvice.Allocation.dest fresh u k o b
    RoutingOutputs.controlsBase dest m C J A+37 ≤ GeometryAdvice.Allocation.stop fresh u k o b w := by
  intro dest
  dsimp only [controlsBase,bases,RoutingOutputs.count] at *
  unfold GeometryAdvice.Allocation.stop GeometryAdvice.Allocation.packed GeometryAdvice.Allocation.dense
  change dest+m*3+m*2+C+C+J*2+2*A+C+J+C+37 ≤ dest+o+_+_
  omega

/-- Any source within a populated cell's fixed-stride bank is below the
cube's end and therefore below the fragment output reservation. -/
theorem cell_address {a : CubeArena.Layout} {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    a.cellBank+c*a.cellStride+slot < a.stop := by
  have h := Nat.mul_le_mul_right a.cellStride (Nat.succ_le_of_lt hc)
  rw [Nat.succ_mul] at h
  unfold CubeArena.Layout.stop; omega

/-- Physical bound of the real per-cell pointer, obtained from the native
cell writer for every label, independently of its owner's team. -/
theorem actual_cell_source (a : CubeArena.Layout) (mem : ℕ → ℕ)
    (bank : ∀ c<a.cells, mem (a.hostDirectory+2*c+1) = a.cellBank+c*a.cellStride)
    {c slot : ℕ} (hc : c<a.cells) (hs : slot<a.cellStride) :
    mem (a.hostDirectory+2*c+1)+slot < a.stop := by
  rw [bank c hc]; exact cell_address hc hs

variable {w head origin J A : ℕ} (a : SignedTaskArena.Layout) (mem : ℕ → ℕ)
local notation "c" => a.cube
local notation "H" => HostScatter.Layout.fromFrame head mem
local notation "f" => Layout.fromFrame head mem

/-- True decoded scalar layout and real row geometry suffice for the native
fragment emission. All source-array separations are consequences of the
geometry-before-cube and cube-before-fragment reservations. -/
theorem fits_in_arena
    (header : RoutingOutputs.Header head origin (c).cables (c).cells J mem)
    (control : mem (head+92) = controlsBase origin (c).cables (c).cells J A)
    (quad : mem (mem (head+92)+28) = a.controls 28) (hosts : mem (head+72) = (c).hostDirectory)
    (base : head+112 ≤ origin) (deliveries : mem (head+8)+7*mem (head+9) ≤ origin)
    (lower : controlsBase origin (c).cables (c).cells J A+37 ≤ (c).header.header)
    (limit : a.fragments.limit < 2^w) (rows : mem (head+9) ≤ (c).maxRows)
    (ends : ∀ i < (H).count, ∀ side, (H).width mem i ≠ 0 →
      (H).cell mem i side < (c).cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ (c).cellStride)
    (data : LabelIndex.Endpoints (LabelIndex.layout head mem) mem)
    (sizes : ∀ i<(c).cells, mem ((f).supplied+i) ≤ (c).cellStride)
    (bank : ∀ i<(c).cells, mem ((c).hostDirectory+2*i+1) = (c).cellBank+i*(c).cellStride) :
    (f).Fits w mem := by
  have headID : (f).host.frame = head := rfl
  have cable : (f).host.cables = origin := header.cables
  have cnt : (f).host.count = (c).cables := header.edges
  have cells : (f).cells = (c).cells := header.cells
  have ptr : (f).host.cells = (c).hostDirectory := hosts
  have dr : (f).deliveries+7*(f).count ≤ origin := deliveries
  have nrows : (f).count ≤ (c).maxRows := rows
  have ct : (f).control = controlsBase origin (c).cables (c).cells J A := control
  have qq : (f).quads = a.fragments.quads := quad.trans rfl
  have sup : (f).supplied = origin+(c).cables*3+2*(c).cables := by
    change (H).relative+2*(H).count = _
    rw [show (H).relative = (bases origin (c).cables (c).cells J).ends from header.ends,
      show (H).count = (c).cables from header.edges]
    rfl
  have before : (f).control+37 ≤ a.fragments.quads := ct ▸ lower.trans (arena_order a).1
  have geom : origin+(c).cables*3+2*(c).cables+(c).cells ≤ (f).control := by
    rw [ct]; dsimp only [controlsBase,bases]; omega
  have endQ := (arena_order a).2.2.2
  have quadFit : (f).quads+4*(2*(f).host.count+(f).count) ≤ 2^w := by rw [qq,cnt]; omega
  have high := (arena_order a).2.2.1
  have hostRoom := (arena_order a).2.1
  have dataCells (i : ℕ) (hi : i<(f).count) : ((f).row mem i).cell < (c).cells := by
    rw [← cells]
    simpa only [Layout.row,Layout.fromFrame,LabelIndex.layout,LabelIndex.deliveryAt,Nat.mul_comm 7 i] using data.deliveries i hi
  constructor
  · rw [headID]; omega
  · omega
  · rw [cable,cnt]; omega
  · omega
  · rw [sup,cells]; omega
  · rw [ptr,cells]; omega
  · exact quadFit
  · intro i hi side nonzero _
    rw [cells]; exact (ends i hi side nonzero).1
  · intro i hi; rw [cells]; exact dataCells i hi
  · intro i hi side nonzero _
    change (H).width mem i ≠ 0 at nonzero
    obtain ⟨ci,off⟩ := ends i hi side nonzero
    have offSmall : mem ((H).relative+2*i+side.toNat) < (c).cellStride := by omega
    change mem ((H).cells+2*((H).cell mem i side)+1)+mem ((H).relative+2*i+side.toNat) < 2^w
    rw [show (H).cells = (c).hostDirectory from hosts]
    exact (actual_cell_source (c) mem bank ci offSmall).trans_le (by omega)
  · intro i hi q hq
    let row := (f).row mem i
    have ci : row.cell < (c).cells := dataCells i hi
    change live (fun j => mem ((f).supplied+j)) (fun j => mem ((f).host.cells+2*j+1)) row = some q at hq
    unfold live at hq
    split at hq
    next h =>
      cases Option.some.inj hq
      change mem ((f).host.cells+2*row.cell+1)+row.slot < 2^w
      rw [ptr]
      have bankFit := actual_cell_source (c) mem bank ci (h.1.trans_le (sizes row.cell ci))
      exact bankFit.trans_le (by omega)
    next => contradiction
  · intro z input
    left
    rcases input with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩
    · rw [cable,cnt] at h; omega
    · omega
    · rw [sup,cells] at h; omega
    · rw [ptr,cells] at h; omega
  · left; omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderImage

/-! # The chosen chart reader on the real signed post-tally memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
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

/-- Derive the complete reader receipt from the original loaded gate literal,
the actual chronological pin-preparation return, the protected source reads,
and the native serializer's column sums. Specializing `tally` to the routed
path tally gives the formal monomial and gadget multiplicities directly. -/
noncomputable def readerImageOfPacketTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (extension : Fin 81 → Word w)
    (W : Wiring T sites t bits link inner length Edge) (star : ℕ) (ext : Exterior T sites link → Bool)
    (row col : Fin bits → Bool) (f : BroadcastFrame) (off copied : ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (hdr : List Bool) (bank : Bank w) (boot out : Memory w)
    (selected : Pins.Return pub mac bank boot) (tape : selected.val.1.flatMap TeamRAM.Event.choices=List.ofFn row)
    (tally : Tally (Fin (T+1)) (Fin par) (Fin (Fintype.card J)) B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let source := W.processorFields 0 col ext A.ibase A.hbase star
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState source f ⟨off,copied,A.dense⟩ packet pub hdr bank boot →
    pub 20=word w start → (pub 0).val=A.frame → A.frame+30<2^w →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    ReaderKept A packet.entry.length bits boot selected.val.2.2 out →
    A.ibase+bits ≤ l.tallyBits → A.hbase+bits ≤ l.tallyBits →
    A.dense+(6+3*reader.gates+u)*w ≤ l.tallyBits → l.endAddress w u v reader.gates < 2^w →
    (∀ c : Fin (par+Fintype.card J), ∀ j<w,
      out (l.tallyBits+(c.val*w+j)) = word w (((∑ a : Fin (T+1),DiagonalTallyRAM.tallyRow tally a c).testBit j).toNat)) →
      ReaderImage reader pub out row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a (Fintype.equivFin J x)) := by
  intro u v start packet source pins loaded op frame fr stride total room fits sep kept rowRoom colRoom denseRoom endRoom sums
  have pklen : packet.entry.length = 6+3*reader.gates+u :=
    payload_length ..
  have small : readings pub 0+24<2^w := by change (pub 0).val+24<2^w; omega
  have pinSource := SignedTaskArena.lead_pin_words W col row ext A.ibase A.hbase star pub mac boot bank
    loaded.input loaded.frame.pins small stride total room fits sep selected tape
  have control := SignedTaskArena.reader_packet_after loaded op
    (fun k hk ↦ frame ▸ kept.control k (List.mem_cons_of_mem 0 hk)) (fun j hj ↦ kept.dense j hj)
  have addr := l.reader_layout (w:=w) (pin:=pin) (row:=A.ibase) (col:=A.hbase) (dense:=A.dense)
    (v:=v) (k:=reader.gates) gdim (by simpa only [pdim] using rowRoom) (by simpa only [pdim] using colRoom)
  rw [pdim] at addr
  refine ⟨l.valuation w,start,A.dense,A.ibase,A.hbase,l.tallyBits,extension,
    addr denseRoom endRoom,frame ▸ fr,pklen ▸ control.1,control.2,?_,?_,?_,?_⟩
  · intro j
    exact (kept.row j.val j.isLt).trans (pinSource.1 j)
  · intro j
    exact (kept.col j.val j.isLt).trans (pinSource.2 j)
  · intro i j
    have b := sums (Fin.castAdd (Fintype.card J) i) j.val j.isLt
    simpa only [Fin.val_castAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_parameter,word,wordBit] using b
  · intro x j
    have b := sums (Fin.natAdd par (Fintype.equivFin J x)) j.val j.isLt
    simpa only [Fin.val_natAdd,Nat.add_assoc,DiagonalTallyRAM.tallyRow_gadget,word,wordBit] using b

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfTally {sites t link inner length B : ℕ} {Edge : Type}
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (raw team subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketTally (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader l A pdim gdim (l.extension raw team subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnPhysicalHistoryCost

/-! # Charged chronological source of the signed terminal emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0440 (rawFrame oldAmount earlier)

/-- The saved chronological rows and the previous per-site widths are projections
of the installed terminal state. Only the raw fragments and the new sewing rows
add gates when these two banks are joined. -/
theorem terminalHistory_cubic {Z Geo : Type} [Fintype Z] [Fintype Geo] {s n w rows W : ℕ}
    (previous : Format) (code : Fin s ↪ Fin (2^w)) (raw : Frame Z (Fragment.Pin n w))
    (fit : s+n+1 ≤ rows) (indexWidth : Nat.clog 2 rows ≤ W) (wordWidth : w ≤ W) :
    (terminalHistory (Geo:=Geo) previous code raw).size ≤ raw.size+27000*rows*(W+1)^3 := by
  simpa only [terminalHistory,complete_size,earlier,Frame.initial_size,Nat.zero_add,rawFrame,
    Frame.subst_size] using tape_cubic code (rawFrame (Geo:=Geo) previous raw) (oldAmount previous) fit indexWidth wordWidth

end Packing.Inherited.FrozenTape.Sewn

namespace Packing.SewnField.Grid

open Crossing Inherited FrozenTape TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open CellAddressCircuit VPVNP.VerifierNetwork Shortening.PublicCapacity PackedHistoryCircuit.Normalized.SelectedSchedule

variable {R r t pins link inner n V groups copies : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
    {σ Geo : Type} [Fintype σ] [Fintype Geo] (shape : Shape) {C k w W : ℕ}
    (F : Fields shape.sites shape.edges (groups*V) C w k w σ) (name : ℕ → ℕ → ℕ)
    (present : Fin shape.edges → σ) (previous : Format) (original : ℕ)

/-- Cost in the actual routing rectangle of the old-cable pass, the six
team/tile fragment slots, their stable merge and the appended chronological
records consumed by the signed terminal packet. -/
theorem terminal_physical_history_cubic (hw : w≤W)
    (logs : Nat.clog 2 (routingRows shape C original ((R+1)*V)) ≤ W) :
    let raw := physicalOperands G hV count hg small F name present
    (Sewn.terminalHistory (Geo:=Geo) previous F.sites raw).size ≤
      1463400*routingRows shape C original ((R+1)*V)*(W+1)^3 := by
  intro raw
  let rows := routingRows shape C original ((R+1)*V)
  have mult : 0 < copies := by
    by_contra! no
    rw [show copies = 0 by omega,Nat.mul_zero] at count
    omega
  have ports : groups*V ≤ (R+1)*V := Nat.mul_le_mul_right V
    ((Nat.le_mul_of_pos_right groups mult).trans_eq count)
  have before : 1+CellAddressCircuit.count shape.sites shape.edges (groups*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    omega
  have after : 1+CellAddressCircuit.count shape.sites (shape.edges+4*(R+1)*V) ((R+1)*V) shape.sites ≤ 4*rows := by
    dsimp only [rows,routingRows,CellAddressCircuit.count]
    rw [Nat.mul_assoc 4]
    omega
  have addr : Nat.clog 2 (4*rows) ≤ W+2 := by
    apply Nat.clog_le_of_le_pow
    have bound := (Nat.le_pow_clog (by decide : 1<2) rows).trans (Nat.pow_le_pow_right (by decide) logs)
    simpa only [pow_add,pow_two,Nat.reduceMul,Nat.mul_comm 4] using Nat.mul_le_mul_left 4 bound
  have fragment := physicalOperands_cubic G hV count hg small F name present before after (by omega : w ≤ W+2) addr
  have compare : (W+2+1)^3 ≤ 27*(W+1)^3 :=
    (Nat.pow_le_pow_left (by omega : W+2+1≤3*(W+1)) 3).trans_eq (by ring)
  have frag : raw.size ≤ 1436400*rows*(W+1)^3 :=
    fragment.trans ((Nat.mul_le_mul_left (13300*(4*rows)) compare).trans_eq (by ring))
  have tape := Sewn.terminalHistory_cubic (Geo:=Geo) previous F.sites raw
    (Sewn.fragment_slots_le shape C original R V) logs hw
  exact tape.trans ((Nat.add_le_add_right frag _).trans_eq (by change _ = 1463400*rows*(W+1)^3; ring))

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end
