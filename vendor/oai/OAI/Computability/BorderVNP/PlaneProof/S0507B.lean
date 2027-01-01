module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0500B
public import OAI.Computability.BorderVNP.PlaneProof.S0502
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0369

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenEmitterWiring

/-! # Fixing the emitted gate list before the physical literals are chosen -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {n r d T copies : ℕ}
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (σ : Type) [Fintype σ] {reserve : ℕ}
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d

local notation "w" => 60*logWidth r n
local notation "sh" => boundaryShape S (d+1) T
local notation "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) w fmt T
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "J" => (fan S)^T * tiles
local notation "g₁" => inputBlockWidth r n axes d
variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (extend : 60*logWidth r n ≤ packetWidth)
    (dir : Directory.Layout) (number : e.Entry → ℕ) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (ownerFits : k ≤ packetWidth)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J → Fin (sh).sites)
local notation3 (prettyPrint := false) "schema₁" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) w)
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((sh).edges+4*(R+1)*tiles) ((R+1)*tiles) packetWidth

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ) (controls : Fin control → Fin (2^packetWidth))
    (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
    (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits) (dest hdr : ℕ)

local notation3 (prettyPrint := false) "emitter" G' => frozenPacketEmitter (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr

omit [Fintype Edge] in
/-- Every gate and output pin of the emitter is fixed before the late wiring is
filled. Changing its literal bits, pin alphabet or interior wire data preserves
the public program as long as the common validator prefix is the same. -/
theorem frozenPacketEmitter_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (emitter other) = (emitter actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ)
    (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "allWords" G' => frozenPacketWithBundles (reserve := reserve) S G order position σ G'
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

omit [Fintype Edge] in
/-- Both appended sorted banks and the primary cell program can be frozen
before filling any task or valuation literal. The pin alphabet and the type
of private wires may also change when the final wiring is deployed. -/
theorem frozenPacketWithBundles_congr_program {rPins' rInner' : ℕ} {Wire' : Type}
    (other : Wiring R r rTime rPins' ell rInner' n Wire') (same : other.program=actual.program) :
    (allWords other) = (allWords actual) := by
  cases actual with
  | mk program₁ literal₁ interior₁ fit₁ =>
    cases other with
    | mk program₂ literal₂ interior₂ fit₂ =>
      change program₂=program₁ at same
      subst program₂
      rfl

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderKeepArguments

/-! # Every true argument-building stage of the signed machine preserves the residue reader -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.ReaderKept

open VPVNP.BurstRAM TeamContraction.ProcessorSlots DiagonalTallyCellReports
open CellPacket.Supplement.Batch

/-- From the report return to the end of all private calls. The intermediate
states are the native fragment and bucket output, compact task publication,
supplemental patch, sparse exterior encoding and typed serialization. -/
theorem afterArguments {w : ℕ} (A : StartupArena) (entries pins : ℕ)
    {boot pinMem before emitted bucketed tasksAt encoded : Memory w}
    (old : ReaderKept A entries pins boot pinMem before)
    (packet : entries*w ≤ A.copied) (index : pins ≤ A.count)
    (frags : FragmentRows.Layout) (b : FragmentBucket.Layout) {tag : Fin b.rows → Fin b.cells}
    {payload : Fin b.rows → Fin 3 → ℕ} {afterEmit afterBucket : Bank w}
    (emit : readings emitted=frags.image (readings before))
    (bucket : FragmentBucket.Result b tag payload (.ofWords afterEmit emitted) (.ofWords afterBucket bucketed))
    (placedFragments : A.next ≤ frags.control ∧ A.next ≤ frags.quads ∧ A.next ≤ b.pairs ∧
      A.next ≤ b.triples ∧ A.next ≤ b.cursors)
    {Site : Type} (rows : CellControlRows.Layout) (p : ℕ → CellPacket.Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fit : rows.toLayout.Room (readings bucketed) w)
    (taskImage : readings tasksAt=rows.toLayout.published (readings bucketed))
    (span : ∀ c < rows.cells, readings bucketed (rows.sorted+rows.padded+(rows.stops+c))-
      readings bucketed (rows.sorted+rows.padded+c)-1=3*((p c).parts.length+3))
    (frame : rows.frame=A.frame)
    (placedTasks : A.next ≤ rows.calls ∧ A.next ≤ rows.tasks ∧ A.next ≤ rows.sorted ∧ A.next ≤ rows.merged)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned)
    (placedExterior : A.next ≤ l.compact ∧ A.next ≤ l.tasks ∧ A.next ≤ l.counts)
    (typed : ℕ → TypedBatch.Task) (arena : rows.toLayout.Arenas (readings bucketed) w typed)
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} :
    let expanded := produced rows (readings bucketed) p geom extra
    let count := rows.before (readings bucketed) rows.cells
    let patched := written tasksAt (fun i => (expanded i).cell) count
    readings encoded=SparseExterior.written l owned (readings patched) l.count →
      ∀ {s es t final}, Runs pub mac callOwnedCells s (TypedBatch.written encoded typed count) es t final →
        ReaderKept A entries pins boot pinMem final := by
  intro expanded count patched sparse s es t final calls
  have bucketKeep := afterFragments frags b emit bucket old packet index placedFragments
  have supKeep := afterSupplement rows bucketed tasksAt p geom extra fit taskImage span bucketKeep frame packet index placedTasks
  have exteriorKeep := afterSparse l owned sparse supKeep packet index placedExterior
  exact afterTypedCalls rows.toLayout (readings bucketed) arena calls exteriorKeep packet index placedTasks.1

end RoutingISA.ReaderKept

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalFinishImage

/-! # Concrete signed finish receipts for canonical common fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open scoped BigOperators

variable {T dim digits w reserve axes groups cap : ℕ} (fields : PositiveFields reserve axes groups cap T dim digits)
    {t : Fin T} {rows : Fin T → Fin dim → ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {state : Bank w} {mem : Memory w} (receipt : FinishInput t rows digits pub mac state mem fields.tallyWords)

/-- The actual native serializer destination, common to every accepted
operand list fitting the reserved arena. -/
def FinishInput.outputBase := receipt.post.localBase+dim+T*dim+dim+dim+1

/-- For canonical transmitted subtotals, the real native suffix has one
chronological positive return and writes the true current-owner totals. -/
theorem FinishInput.canonical_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w) :
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((∑ i,rows i c).testBit j).toNat) := by
  have canonical : fields.tallyWords=broadcast digits rows := by
    change splitFields digits (T*dim) (List.ofFn fields.subtotals)=_
    rw [honest,ofFn_canonicalSubtotals,splitFields_broadcast]
  exact receipt.complete canonical small sumFit


/-- Chronological successful execution with its real signed event trace, cost,
fixed output address and specified natural column values. -/
def FinishInput.ColumnRun (column : Fin dim → ℕ) : Prop :=
    ∃ z : Returns (finishExpansion signedOccurrences) pub mac state mem,
      let arena := receipt.post.arenaFor receipt.operands.length receipt.raw dim T t.val digits
      traceCost z.val.1 ≤ traceCost receipt.earlier+(alignTallies.slots+allocateTallies.slots+arena.work w receipt.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim, ∀ j<w, z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) =
        word w (((column c).testBit j).toNat)

/-- The selected returned memory reads the binary digit of its real column
at the fixed address reserved by the input arena. -/
def FinishInput.ColumnBit (column : Fin dim → ℕ) (z : Returns (finishExpansion signedOccurrences) pub mac state mem)
    (c : Fin dim) (j : ℕ) : Prop :=
  z.val.2.2 (receipt.outputBase fields+(c.val*w+j)) = word w (((column c).testBit j).toNat)

/-- The canonical native return written at its exact fixed address, with a
caller-specified column total proved equal to the actual current-owner sum. -/
theorem FinishInput.column_run (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c) :
    receipt.ColumnRun fields column := by
  obtain ⟨z,cost,positive,out⟩ := receipt.canonical_run fields honest small sumFit
  exact ⟨z,cost,positive,fun c j hj => (out c j hj).trans (congrArg (fun x : ℕ => word w (x.testBit j).toNat) (totals c))⟩

/-- A caller's arbitrary returned suffix has the same serialized columns as
the canonical native run from its initial post-cell state. -/
theorem FinishInput.column_bits (honest : fields.subtotals=canonicalSubtotals digits rows)
    (small : ∀ i c, rows i c < 2^digits) (sumFit : ∀ c,(∑ i, rows i c) < 2^w)
    (column : Fin dim → ℕ) (totals : ∀ c, (∑ i,rows i c)=column c)
    (z : Returns (finishExpansion signedOccurrences) pub mac state mem) (c : Fin dim) (j : ℕ) (hj : j<w) :
    receipt.ColumnBit fields column z c j := by
  obtain ⟨u,_,_,out⟩ := receipt.column_run fields honest small sumFit column totals
  exact (finish_eq u z) ▸ out c j hj

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedLocatedWriterRoom

/-! # Writer address bounds for the selected seven-word directory and signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Packing Packing.RoutingOutputs PackedHistoryCircuit.TerminalCells RoutingISA GeometryAdvice

/-- The appended output word count covers every routing operand, including
the control prefix read on the local dictionary branch. The same frontier
bounds every candidate and its full native cell stride. -/
theorem SelectedRawWriterRoom.located_writer_fields {ar : CubeArena.Layout} {dir : Directory.Layout}
    {w X next profile gates outputs field : ℕ}
    (room : SelectedRawWriterRoom ar dir w X next profile gates outputs field)
    (pack depth : ℕ) (words : outputs=signedGridOutputCount ar.cables ar.cells dir.entries (dir.teams*dir.sites) 37 pack+
      (2^depth+2^depth)) (short : dir.description≤dir.literal) :
    let origin := Allocation.dest (next+7*dir.candidates) profile gates outputs field
    let control := controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)
    let table := bases origin ar.cables ar.cells dir.entries
    control+37≤ar.header.header ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir table.privatePairs table.livePairs ar.cellStride)<2^w := by
  intro origin control table
  have prefixSize : ar.cables*3+count ar.cables ar.cells dir.entries (dir.teams*dir.sites)+
      (ar.cells+(dir.entries+ar.cells)+37)≤outputs := by
    rw [words]
    unfold signedGridOutputCount
    have positive : 0<(2:ℕ)^depth := by positivity
    omega
  have frontier : control+37≤origin+outputs := by
    dsimp only [control,controlsBase,bases,count] at *
    omega
  have top := congrArg CubeHeaderInstall.Inputs.header room.template
  change ar.header.header=Allocation.stop (next+7*dir.candidates) profile gates outputs field w at top
  refine ⟨frontier.trans ?_,room.placement short prefixSize _ le_rfl⟩
  rw [top]
  change origin+outputs ≤ origin+outputs+_+_
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedScheduleWords

/-! # Schedule parameters read from the real published signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots RoutingISA.LocalRow
open Packing RoutingOutputs DiagonalResidueRAM GeometryAdvice BorderVNP.Cube

set_option maxRecDepth 6000 in
/-- The placement and directory opcodes preserve the original geometry frame;
the count consumed by the chooser is exactly the length of the array they wrote.
The original signed bootstrap supplies its product-label alphabet at frame 56. -/
theorem signed_published_label_layout {w : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
    (frame origin next gap : ℕ) (profile placed : Memory w) (pp lp : ℕ → ℕ × ℕ)
    (old : Fin 81 → Word w) (raw team subtotal fresh reserve gates outputs width off ell : ℕ)
    (pub : Arg → Word w) (f : BroadcastFrame) (hdr : List Bool) :
    let ar := task.cube
    let pl := privateLayout frame origin ar.cables ar.cells dir.entries dir.description gap
    let rows := dir.directory pp lp
    let out := Directory.ISA.publish placed frame next rows
    let l := LabelIndex.layout frame (readings out)
    (pub 0).val=frame → frame+112 ≤ next → next+7*dir.candidates ≤ origin → origin < 2^w →
    0 < ar.header.d → 0 < ar.header.blocks → ar.stop < 2^w →
    Header frame origin ar.cables ar.cells dir.entries (readings profile) →
    pl.Image (readings profile) dir.entries (readings placed) →
    BootPins pub f (signedProfileExtension task old dir origin ar.cables ar.cells raw team subtotal fresh reserve
      gates outputs width off ell) hdr out →
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=rows.length ∧ l.labels=ar.alphabet := by
  intro ar pl rows out l same low span endFit symbols blocks fit header slots boot
  have keep {j : ℕ} (hj : j<112) (skip : j≠9) : readings out (frame+j)=readings profile (frame+j) := by
    have first := CableTriples.published_outside placed frame next rows (frame+j) (by omega) (Or.inl (by omega))
    have before := slots.outside (frame+j) (fun i _ => by dsimp only [pl,privateLayout,bases]; omega)
      (by dsimp only [pl,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]; left; omega)
    exact (congrArg Fin.val first).trans before
  have count : rows.length < 2^w := by
    have := dir.directory_length_le pp lp
    dsimp only [rows]
    omega
  have product := (bootScalars_of_arena ar w symbols blocks fit).2
  have lab := congrArg Fin.val (boot.extension (25 : Fin 81))
  rw [same] at lab
  change readings out (frame+31+25)=ar.alphabet % 2^w at lab
  refine ⟨(keep (by decide : 11<112) (by decide)).trans header.cells,
    (keep (by decide : 7<112) (by decide)).trans header.edges,?_,?_⟩
  · change (Directory.ISA.publish placed frame next rows (frame+9)).val=_
    rw [Directory.ISA.publish,Function.update_self]
    exact Nat.mod_eq_of_lt count
  · change readings out (frame+56)=ar.alphabet
    simpa only [Nat.add_assoc] using lab.trans (Nat.mod_eq_of_lt product)

/-- Even the largest raw declaration fits the decoder's two logarithmic width
fields. Both widths are paid by the same cube arena used by the signed route. -/
theorem signed_decoder_widths {w : ℕ} (ar : CubeArena.Layout) (saved : ℕ) (symbols : 2 ≤ ar.header.d)
    (blocks : 0 < ar.header.blocks) (axes : ar.header.a=ar.n+1) (fit : ar.stop < 2^w) :
    (ar.header.decoder saved).cw ≤ w ∧ (ar.header.decoder saved).rw ≤ w := by
  have sym : 0<ar.header.d := by omega
  have product := (bootScalars_of_arena ar w sym blocks fit).2
  have a : ar.header.a ≤ 2^w := by
    rw [axes]
    have pow := Nat.pow_le_pow_left symbols (ar.n+1)
    have base : ar.n+1 < 2^(ar.n+1) := Nat.lt_two_pow_self
    omega
  have c : ar.header.cap+1 ≤ ar.pairStride := by unfold CubeArena.Layout.pairStride; omega
  have positive : 0 < ar.header.d^2 := Nat.pow_pos sym
  have stride : ar.pairStride ≤ ar.header.d^2*ar.pairStride := Nat.le_mul_of_pos_left _ positive
  have room : ar.header.d^2*ar.pairStride ≤ ar.stop := by unfold CubeArena.Layout.stop CubeArena.Layout.cellBank; omega
  exact ⟨Nat.clog_le_of_le_pow a,Nat.clog_le_of_le_pow (c.trans (stride.trans (room.trans fit.le)))⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
