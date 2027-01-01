module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0415B
public import OAI.Computability.BorderVNP.PlaneProof.S0439B
public import OAI.Computability.BorderVNP.PlaneProof.S0405
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0334
public import OAI.Computability.BorderVNP.PlaneProof.S0440
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0429

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderClaims

/-! # Header fields forced by actual distributed declaration and subtotal scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Physical.Owned Cube.TeamRows DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand)

variable {reserve axes groups cap teams dim tally w : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Numerical contents of the proposed physical subtotal words, including guesses
that a subsequent tally check will reject. -/
def rawCounts (p : Fields) (u : Fin teams) (c : Fin dim) : ℕ :=
  (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).val

/-- Every exact-width raw subtotal suffix is already the little-endian encoding
of its unverified numerical values. This allows geometry reconstruction to run
on an arbitrary parsed header before any claimed subtotal has been checked. -/
theorem tallyWords_rawCounts (p : Fields) : p.tallyWords = DiagonalTallyRAM.broadcast tally p.rawCounts := by
  have bound (u : Fin teams) (c : Fin dim) : p.rawCounts u c < 2^tally :=
    (DiagonalTallyRAM.fieldWord tally p.tallyWords u c).isLt
  have eq (u : Fin teams) (c : Fin dim) : DiagonalTallyRAM.fieldWord tally p.tallyWords u c = word tally (p.rawCounts u c) :=
    Fin.ext (word_val _ _ (bound u c)).symm
  apply (DiagonalTallyRAM.unique_broadcast p.rawCounts le_rfl bound).unique
  · exact ⟨p.tallyWords_length,p.tallyWords_width,eq⟩
  · exact ⟨field_count p.rawCounts tally,field_width p.rawCounts tally,DiagonalTallyRAM.fieldWord_broadcast _ bound⟩

/-- No extra bit follows the last subtotal digit in the parsed positive branch. -/
theorem bits_eq_emitted (p : Fields) :
    p.bits = Cube.RouteRecords.emittedHeader p.profile p.cube tally p.rawCounts 0 := by
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,← tallyWords_rawCounts,tallyWords_flatten]

/-- Native signed allocator and subtotal returns at every team force all of the
original received words, including every transmitted digit of every local count. -/
theorem tally_of_returns (p : Fields) (rows : Fin teams → Fin dim → ℕ)
    (fit : tally ≤ w) (bounded : ∀ i c, rows i c < 2^tally) (arenas : Fin teams → DiagonalTallyRAM.Arena)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8) (state : Fin teams → Bank w)
    (mem : Fin teams → Memory w) (os : Fin teams → List Operand) (ptr : Fin teams → ℕ)
    (dimensions : ∀ i, (arenas i).dim = dim) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, DiagonalTallyRAM.AlignedAllocationInput (arenas i) (pub i) (mem i) (os i) p.tallyWords (ptr i))
    (actual : ∀ i (c : Fin dim), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) DiagonalTallyRAM.alignedAllocateAndEvaluate (state i) (mem i) es t mt) :
    List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten := by
  rw [← tallyWords_flatten]
  exact congrArg List.flatten (DiagonalTallyRAM.broadcast_of_aligned_runs rows p.tallyWords p.tallyWords_length
    p.tallyWords_width fit bounded arenas pub mac state mem os ptr dimensions team source actual returns)

variable {blocks b h K s : ℕ}
local notation "cubeCap" => declarationCap axes groups blocks b h s

/-- The native row checks and the returned public least-coordinate scan force
every raw cube declaration bit, including when a code word has surplus range. -/
theorem cube_of_returns (p : PositiveFields reserve axes groups cubeCap teams dim tally)
    (select : Packet axes groups blocks → Selector axes K h) (axis : Fin (axes+1))
    (coord : readCode (axes+1) p.cube.1 = axis.val) (owner : Fin groups → Fin teams)
    (pub : Fin teams → Arg → Word w) (mac : Fin teams → TeamOpcode.Macros w 8)
    (checks : CheckedScans owner pub mac (axis,fun row j => readCode _ (p.cube.2 row j)) select b s)
    (labels : groups^(axes+1) ≤ 2^w) (packets : packetTrials axes groups blocks*(h*s) < 2^w)
    (capacity : cubeCap < 2^w) {arg : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt}
    (minimum : Runs arg routines CubeLengths.publicMinimum r m es t mt) (fit : CubeLengths.Fits w (readings arg) (readings m))
    (shape : (CubeLengths.layout (readings arg) (readings m)).entries = groups*groups*(axes+1))
    (directions : (CubeLengths.layout (readings arg) (readings m)).coordinates = axes+1)
    (index : (CubeLengths.layout (readings arg) (readings m)).chosen = axis.val)
    (table : CubeLengths.StoredRows (readings m) (CubeLengths.layout (readings arg) (readings m)).claimed
      (fun row j => readCode _ (p.cube.2 row j))) : p.cube = Cube.Physical.broadcast b s select :=
  (passesBroadcast_iff b s select p.cube).mp ⟨axis,coord,
    (checks.passes labels packets capacity minimum fit shape directions index table).1⟩

/-- Fixed reconstructed source history, selector tuple and actual subtotal rows
determine the entire physical header. -/
theorem emitted_of_checked {I : Type*} {valid : (Fin reserve → Bool) → Prop} (encode : I ≃ {x // valid x})
    (p : PositiveFields reserve axes groups cubeCap teams dim tally) (history : I) (accept : valid p.profile)
    (source : encode.symm ⟨p.profile,accept⟩ = history) (select : Packet axes groups blocks → Selector axes K h)
    (rows : Fin teams → Fin dim → ℕ) (cube : p.cube = Cube.Physical.broadcast b s select)
    (bank : List.ofFn p.subtotals = (DiagonalTallyRAM.broadcast tally rows).flatten) :
    p.bits = Cube.RouteRecords.emittedHeader (encode history).val (Cube.Physical.broadcast b s select) tally rows 0 := by
  have profile := congrArg Subtype.val ((encode.symm_apply_eq).mp source).symm
  simp only [bits,Cube.RouteRecords.emittedHeader,padded,evaluation,JointHeader.spelling,
    List.replicate_zero,List.append_nil,List.append_assoc,profile,cube,bank]

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteNativePlacement

/-! # Native descriptor placement in the physical pair-before-cell allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM RoutingISA.Transmission BorderVNP.Cube BorderVNP.TeamContraction
open Packing.Directory BorderVNP.Cube.Physical

variable {w R n bits q a blocks K h : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
variable {r t : Bank w} {m mt : Memory w} {es : List (TeamRAM.Event w)}

/-- All seven descriptor words fit. The team number and width are original machine words;
the new source and destination addresses have already been checked by the data writer. -/
theorem DataReady.record_fitted {m : Memory w} (ok : DataReady pub m) (i : ℕ)
    (hi : i < (DataWriter.layout (readings pub) (readings m)).count) (raw : Row)
    (atRow : DataWriter.demandAt (readings m) ((DataWriter.layout (readings pub) (readings m)).input+i*7) = raw) :
    ∀ x ∈ DataWriter.record (DataWriter.layout (readings pub) (readings m)) (readings m) raw, x < 2^w := by
  let d := DataWriter.layout (readings pub) (readings m)
  have fit := ok.rows i hi
  have dest := fit.destination
  have src := fit.source
  have lt (z : ℕ) : readings m z < 2^w := (m z).isLt
  have one : 1 < 2^w := by have := ok.frame; omega
  subst raw
  intro x hx
  simp only [DataWriter.record,List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact one
  · exact lt _
  · exact lt _
  · exact lt _
  · exact src
  · omega
  · exact dest

/-- The decoded populated demand prefix and true receiving bank of each record at the actual data-writer entry. -/
structure DemandInput (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (owner : ℕ → Fin (R+1)) (pub : Arg → Word w) (m : Memory w) : Prop where
  ready : DataReady pub m
  records : (DataWriter.layout (readings pub) (readings m)).output = ar.records
  count : (D.directory pp lp).length = (DataWriter.layout (readings pub) (readings m)).count
  raw : ∀ i : Fin (D.directory pp lp).length, DataWriter.demandAt (readings m)
    ((DataWriter.layout (readings pub) (readings m)).input+i.val*7) = (D.directory pp lp)[i.val]
  cells : ∀ i : Fin (D.directory pp lp).length, let emit := DataWriter.layout (readings pub) (readings m)
    let c := (D.directory pp lp)[i.val].cell
    readings m (emit.owners+c*2) = (owner c).val ∧ readings m (emit.owners+c*2+1) = ar.cellBank+c*ar.cellStride

variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
variable {owner : ℕ → Fin (R+1)} {g : SharedRows.Layout} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {frame : ℕ}
local notation "items" => D.directory pp lp
local notation "count" => g.dataCount+g.groups.choose 2
local notation "table" => ar.table frame (g.dataCount+g.groups.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner blocks K h decl group

/-- The actual seven-word writers determine both the common scheduler records and
the full cell placement read later by the evaluator's routing pass. -/
theorem WriterHistory.placed (H : WriterHistory n bits pub mac r m es t mt)
    (demand : DemandInput ar D pp lp owner pub H.dataInput)
    (base : (pub 0).val = frame) (gFrame : g.frame = frame) (gRecords : g.records = ar.records)
    (gCount : g.dataCount = (items).length) (gBanks : g.banks = ar.pairBase)
    (gStride : g.stride = ar.pairStride) (gGroups : g.groups = ar.header.d)
    (enough : 2 < ar.teams) (frameLow : frame+31 ≤ ar.records) (countFit : count ≤ ar.maxRows) (arenaFit : ar.stop < 2^w)
    (fields : g.Fields (readings H.sharedInput)) (fitted : g.Fits w (readings H.sharedInput))
    (symbols : SymbolFrame g (readings H.sharedInput) blocks K h decl group)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (id : I ↪ ℕ) (width : I → ℕ)
    (placement : BankPlacement D pp lp I cell id width) (bound : D.DestinationBounds)
    (cellRoom : ∀ c, DataSlabs.size cell width c ≤ ar.cellStride)
    (procs : D.processors = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.processors)
    (literal : D.literal = (DataWriter.layout (readings pub) (readings H.dataInput)).pins.literal)
    (inputLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.processors*p.stride ≤ ar.pairBase)
    (subLow : let p := (DataWriter.layout (readings pub) (readings H.dataInput)).pins; p.ibase+p.count ≤ ar.pairBase) :
    let emit := DataWriter.layout (readings pub) (readings H.dataInput)
    g.Emitted (readings H.sharedInput) (readings mt) ∧ (table).recordsMatch row (readings mt) ∧
      WrittenPlacement table row mt pub D pp lp (fun c => (owner c).val) ar.cellBank ar.cellStride emit.pins := by
  intro emit
  have im := H.dataImage demand.ready
  have shared := (((SharedRows.run_program pub mac g H.sharedRegs H.sharedInput fitted (base.trans gFrame.symm) fields).asTest
    (by decide)).sound H.sharedRun).2
  refine ⟨shared,?_⟩
  rw [im] at shared fitted symbols
  have fr := gFrame.trans base.symm
  have output := gRecords.trans demand.records.symm
  have sched : (table).records = emit.output := demand.records.symm
  have prefixCount := gCount.trans demand.count
  have sep : (pub 0).val+13 < emit.output := by rw [base,demand.records]; omega
  have recFit (i : Fin (items).length) := demand.ready.record_fitted i.val (demand.count ▸ i.isLt) (items)[i.val] (demand.raw i)
  have allocated := ar.table_allocated enough frameLow countFit arenaFit
  have bounds := ar.bank_bounds frame count w emit.pins countFit inputLow subLow arenaFit.le
  have pairLow : ar.pairBase ≤ ar.cellBank := (Nat.le_add_right ..).trans bounds.1
  have pairFit : g.banks+g.stride*g.groups^2 ≤ 2^w := by
    rw [gBanks,gStride,gGroups]
    exact bounds.1.trans ((Nat.le_add_right ..).trans bounds.2.1)
  have hw : 0 < w := by
    by_contra! zero
    have hz := Nat.eq_zero_of_le_zero zero
    have high := demand.ready.frame
    have tiny : 2^w = 1 := by simp [hz]
    omega
  constructor
  · exact RouteRecords.recordsMatch_of_writers (D.directory pp lp) owner blocks K h decl group table g emit pub H.dataInput (readings mt) shared symbols fr output sched
      prefixCount demand.count rfl (.inl sep) demand.raw recFit (fun i => (demand.cells i).1)
  · apply WrittenPlacement.of_disjoint_writers pub allocated.1 emit g shared fitted fr output sched prefixCount D pp lp
      (fun c => (owner c).val) ar.cellBank ar.cellStride demand.count rfl (.inl sep) demand.raw recFit demand.cells
      placement bound cellRoom hw procs literal (inputLow.trans pairLow) (subLow.trans pairLow) (allocated.2.trans pairLow)
    · exact Or.inr (by simpa only [gBanks,gStride,gGroups] using bounds.1)
    · exact bounds.2.1
    · exact gBanks.symm ▸ bounds.2.2
    · exact pairFit

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSharedArenaLayout

/-! # The actual shared interval emitter's ABI and word capacity -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open CubeHeaderInstall CubeLengths

/-- Shared interval writer layout, directly from the native cube allocation,
the selected coordinate, and the number of preceding data records. -/
def Layout.sharedRows (a : Layout) (frame axis dataCount : ℕ) : SharedRows.Layout :=
  ⟨frame,a.header.d,a.n+1,axis,a.header.header,a.header.header+13+a.header.entries,
    a.rowSelectorBits,a.ownerBase,a.pairBase,a.pairStride,a.records,dataCount⟩

/-- The group scanner addresses exactly the directed views that this writer emits. -/
theorem Layout.shared_scanner (a : Layout) (frame team axis dataCount : ℕ) :
    TeamRowPrepare.Layout.ofShared (a.sharedRows frame axis dataCount) team =
      a.scanner frame team axis a.rowSelectorBits := rfl

/-- The record array extends over both the data prefix and the triangular symbol-pair suffix. -/
private theorem records_end (a : Layout) : a.records+7*a.maxRows ≤ a.pairBase := by
  unfold Layout.pairBase TableLayout.reserveEnd; omega

/-- A bounded physically decoded declaration and the allocated high-water word
supply all size, disjointness and word-arithmetic obligations of the seven-column writer. -/
theorem Layout.shared_fits (a : Layout) (w frame dataCount : ℕ) (axis : Fin (a.n+1))
    (mem : ℕ → ℕ) (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ)
    (table : StoredRows mem (a.header.header+13+a.header.entries) rows)
    (cap : ∀ p j, rows p j ≤ a.header.cap)
    (low : frame+112 ≤ a.header.header) (axes : a.header.a = a.n+1)
    (space : dataCount+a.header.d.choose 2 ≤ a.maxRows) (fit : a.stop < 2^w) :
    (a.sharedRows frame axis.val dataCount).Fits w mem := by
  let l := a.sharedRows frame axis.val dataCount
  have dec : a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ a.header.packetBase := by
    simp only [Inputs.packetBase,Inputs.entries,axes,pow_two]; omega
  have pkt : a.header.packetBase ≤ a.packetEnd := Nat.le_add_right _ _
  obtain ⟨scratch,single,_,vp,pair,stop⟩ := a.separated
  have vpub : a.vertexBase ≤ a.publicBase := Nat.le_add_right _ _
  obtain ⟨power,own,_⟩ := a.source_order
  have dir : a.ownerBase+a.header.d ≤ a.records := by
    unfold Layout.records Layout.hostDirectory Layout.pairDirectory; omega
  have rend := records_end a
  have plen := a.orderedViews_before_tables
  have positive : 0 < a.pairStride := by unfold Layout.pairStride; omega
  have square : a.header.d^2 < 2^w :=
    (Nat.le_mul_of_pos_left (a.header.d^2) positive).trans_lt ((Nat.le_add_left _ _).trans_lt (plen.trans_lt fit))
  have groupFit : a.header.d < 2^w := by
    rcases Nat.eq_zero_or_pos a.header.d with zero|pos
    · rw [zero]; positivity
    · rw [pow_two] at square
      exact (Nat.le_mul_of_pos_right _ pos).trans_lt square
  have ps : a.pairBase ≤ a.stop := (Nat.le_add_right _ _).trans plen
  have count := Nat.mul_le_mul_left 7 space
  have idx (t : ℕ) (ht : t < a.header.d) (s : ℕ) (hs : s < t) :
      (s*a.header.d+t)*(a.n+1)+axis.val < a.header.d^2*(a.n+1) := by
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    simpa only [entryOrder_val,x,y,pow_two] using (entryOrder a.header.d (a.n+1) ((x,y),axis)).isLt
  refine ⟨⟨?_,?_⟩,groupFit,axis.isLt,square,?_,?_,?_,plen.trans fit.le,?_,?_,?_⟩
  · change frame+86 < 2^w; omega
  · change a.header.header+6 < 2^w; omega
  · change a.header.header+13+a.header.entries+a.header.d^2*(a.n+1) ≤ _; omega
  · change a.ownerBase+a.header.d ≤ _; omega
  · intro t ht s hs
    let x : Fin a.header.d := ⟨s,hs.trans ht⟩
    let y : Fin a.header.d := ⟨t,ht⟩
    have row := table x y axis
    rw [entryOrder_val,ite_eq_left (show x ≤ y from hs.le),← Nat.add_assoc] at row
    change a.rowSelectorBits+mem (a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val) ≤ a.pairStride
    rw [row]
    have declared := cap (Sym2.mk x y) axis
    unfold Layout.pairStride Layout.rowSelectorBits
    omega
  · change dataCount+a.header.d.choose 2 < 2^w; omega
  · change a.records+7*(dataCount+a.header.d.choose 2) ≤ 2^w; omega
  · intro t ht s hs j hj
    have key := idx t ht s hs
    have src : j ∈ [a.ownerBase+s,a.ownerBase+t,
        a.header.header+13+a.header.entries+(s*a.header.d+t)*(a.n+1)+axis.val,frame+13] := hj
    apply Or.inl
    change j < a.records+7*dataCount
    simp only [List.mem_cons,List.not_mem_nil,or_false] at src
    change t < a.header.d at ht
    rcases src with rfl|rfl|rfl|rfl <;> omega

end RoutingISA.CubeArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedScannerWords

/-! # Retaining the actual scanner inputs through shared transmission and lookup installation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeArena

open VPVNP.BurstRAM CubeHeaderInstall BorderVNP.Cube

/-- All metadata and the immutable declared row array are below the pair
directory. The shared writer may update the physical row count at frame 13. -/
theorem Layout.ScannerWords.transfer {a : Layout} {frame team axis : ℕ} {owner : Fin a.header.d → ℕ}
    {p : Arg → ℕ} {orig out : ℕ → ℕ} {rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ}
    (words : a.ScannerWords frame team axis owner p orig rows) (axes : a.header.a = a.n+1)
    (frameLow : frame+112 ≤ a.header.header)
    (same : ∀ x < a.pairDirectory, x ≠ frame+13 → out x = orig x) :
    a.ScannerWords frame team axis owner p out rows := by
  have bank := LocalRow.arenaExtents a
  have powers := a.source_order.2.1
  have dir : a.pairDirectory = a.ownerBase+a.header.d := rfl
  have cap : a.packetEnd+8+a.h ≤ a.powerBase := bank.2.1
  have H : a.header.header+13+2*a.header.entries+a.header.a = a.header.packetBase := rfl
  have primary (j : ℕ) (hj : j < 112) (different : j ≠ 13) : out (frame+j) = orig (frame+j) := by
    exact same _ (by omega) (by omega)
  have primary' (j : ℕ) (hj : j < 112) (different : j ≠ 13) :
      frameField p out j = frameField p orig j := by
    simp only [frameField,words.frameBase]
    exact primary _ hj different
  have hWord (j : ℕ) (hj : j < 13) : out (a.header.header+j) = orig (a.header.header+j) :=
    same _ (by omega) (by omega)
  have entry (s t : Fin a.header.d) (j : Fin (a.n+1)) :
      out (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) =
      orig (a.header.header+13+a.header.entries+(CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).val) := by
    have hk := (CubeLengths.entryOrder a.header.d (a.n+1) ((s,t),j)).isLt
    change _ < a.header.d*a.header.d*(a.n+1) at hk
    have shape : a.header.d*a.header.d*(a.n+1) = a.header.entries := by simp [Inputs.entries,axes]
    have hke := hk.trans_le shape.le
    exact same _ (by omega) (by omega)
  have inputs := words.setup
  have loaded : (LocalRow.rowLayout a.header a.b a.h a.powerBase).Loaded a.n p out :=
    ⟨(primary' 59 (by decide) (by decide)).trans inputs.d,(primary' 60 (by decide) (by decide)).trans inputs.axes,
     (primary' 61 (by decide) (by decide)).trans inputs.bc,(primary' 62 (by decide) (by decide)).trans inputs.power,
     (primary' 63 (by decide) (by decide)).trans inputs.header,(hWord 7 (by decide)).trans inputs.blocks,
     (hWord 8 (by decide)).trans inputs.bank,fun j hj =>
       (same (a.powerBase+j) (by omega) (by omega)).trans (inputs.powers j hj)⟩
  exact ⟨words.frameBase,loaded,(hWord 0 (by decide)).trans words.actual,(hWord 1 (by decide)).trans words.claimed,
    fun u v j => (entry u v j).trans (words.table u v j),(primary 0 (by decide) (by decide)).trans words.teamID,
    (primary 56 (by decide) (by decide)).trans words.labelCount,(primary 77 (by decide) (by decide)).trans words.ownersBase,
    (primary 78 (by decide) (by decide)).trans words.triples,(primary 85 (by decide) (by decide)).trans words.views,
    (primary 86 (by decide) (by decide)).trans words.spacing,(primary 88 (by decide) (by decide)).trans words.singleBase,
    (hWord 5 (by decide)).trans words.chosen,(hWord 6 (by decide)).trans words.selectorCount,
    fun g => (same (a.ownerBase+g.val) (by have := g.isLt; omega) (by omega)).trans (words.owners g)⟩

end RoutingISA.CubeArena

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Tally DiagonalTallyPacketEmit

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
  {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}

/-- A real returning team delivery and the following native lookup installation
preserve all the scanner metadata of the shared writer's physical input. -/
theorem SharedWriters.scannerWords_after_install (writer : SharedWriters f g src) (ar : CubeArena.Layout)
    (frame count axis : ℕ) (u : Fin (R+1)) (group : Fin ar.header.d → ℕ)
    (rows : Sym2 (Fin ar.header.d) → Fin (ar.n+1) → ℕ) (template : Frame)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (table : f.table = ar.table frame count)
    (physicalFrame : g.frame = frame) (frameLow : frame+112 ≤ ar.header.header)
    (axes : ar.header.a = ar.n+1)
    (source : ar.ScannerWords frame u.val axis group (readings (H u).pub) (src u) rows) :
    let layout := CubeConstants.inArena template ar.stop ar.n ar.b ar.h ar.K ar.s
    let idBase := CubeConstants.idBase ar.stop ar.n ar.b ar.h ar.K ar.s
    CubeConstants.Fits layout w (readings (H u).pub 0) idBase id →
      CubeConstants.Fields layout (readings (H u).pub 0) idBase (readings (H u).history.val.2.2) →
      ∀ {es out mem}, Runs (H u).pub (H u).macros (CubeConstants.install id)
        (H u).history.val.2.1 (H u).history.val.2.2 es out mem →
        ar.ScannerWords frame u.val axis group (readings (H u).pub) (readings mem) rows := by
  intro layout idBase fit fields es out mem run
  apply source.transfer axes frameLow
  intro x hx different
  have records : ar.pairDirectory ≤ ar.records := by unfold CubeArena.Layout.records CubeArena.Layout.hostDirectory; omega
  have post : ar.pairDirectory ≤ ar.stop := by
    unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega
  have kept := TeamHistory.install_before (H u) layout idBase id fit fields run x (hx.trans_le post)
  have prior := writer.returned_static ar frame count table u x (hx.trans_le records) (physicalFrame ▸ different)
  exact (congrArg Fin.val kept).trans prior

end TeamContraction

end BorderVNP
end Computability
end OAI

end
