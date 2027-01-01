module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0492
public import OAI.Computability.BorderVNP.PlaneProof.S0458B
public import OAI.Computability.BorderVNP.PlaneProof.S0492B
public import OAI.Computability.BorderVNP.PlaneProof.S0447
public import OAI.Computability.BorderVNP.PlaneProof.S0444

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOwnedProduct

/-! # All-team field value at the received routing words

The complete native installer and owned-group histories have weight one.
Reindexing their bounded chronological tuples by the distributed assignment
dictionary leaves the product of the actual continuations. Each continuation
starts at its own reached memory and spends its own remaining ticks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.OwnedContinuation

open VPVNP.BurstRAM RoutingISA TeamContraction BorderVNP.Cube
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (owned_native)

variable {n b h K s w : ℕ} {F : Type*} [Field F] [Fintype F]
variable (table : TableEntry n b h K s → F) (N : ℕ)

local notation "lib" => Cells.library F
local notation "ret" => Cells.terminals F
local notation "fuel" => CompactMachine.nativeClock N
local notation "mac" => TeamSiteEvents.macros (w:=w) lib fuel
local notation "head" => CubeTriple.installGroups table
local notation "whole" => Code.seq (openCells table) (Code.seq prepareTasks privateReturns)

omit [Field F] in
/-- The constant deck installation and the actual owned-group scan contain
only ordinary native instructions, including the true local assignment guesses. -/
theorem installGroups_nativeOnly : (head).nativeOnly=true := by
  have fixed := (CubeDeck.install table).nativeOnly_of_unsigned (CubeConstants.install_unsigned (CubeDeck.entry table)).1
  exact Bool.and_eq_true_iff.mpr ⟨fixed,owned_native n b h K s⟩

section Codec

variable (codec : Cells.Codec)
local notation "clib" => Cells.library F codec
local notation "cret" => Cells.terminals F codec
local notation "cmac" => TeamSiteEvents.macros (w:=w) clib fuel

section Preparation

variable (prep : Code)
local notation "assembled" => Code.seq (openCells table) (Code.seq prep privateReturns)
local notation "continuation" => codeFor prep

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_stage (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel assembled bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel continuation p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock := by
  apply (at_owned_stage pub N bank mem codec prep table ticks burst clock).trans
  apply (reassociate_boundedWeight pub clib cret fuel [CubeDeck.install table] (TeamRows.ownedGroups n b h K s)
    continuation bank mem ticks burst clock).trans
  apply (boundedWeight_seq pub clib head continuation bank mem ticks burst clock cret fuel).trans
  apply Finset.sum_congr rfl
  intro x _
  rw [weight_native pub clib cret fuel x.val.property (installGroups_nativeOnly table),one_mul]

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_stage (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel assembled (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel continuation p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock := by
  let (t : Team) := Fintype.ofFinite (CodecBounded t)
  let checked (i : I) (t : Team) : CodecBounded t := ⟨dictionary i t,
    ((dictionary i t).property.nativeOnly_limits (installGroups_nativeOnly table)).mono (time i t) (Nat.zero_le _) choose⟩
  let E : I ≃ ((t : Team) → CodecBounded t) := Equiv.ofBijective checked (by
    constructor
    · intro i j h
      exact dictionary.injective (funext fun t => congrArg Subtype.val (congrFun h t))
    · intro x
      obtain ⟨i,hi⟩ := dictionary.surjective (fun t => (x t).val)
      exact ⟨i,funext fun t => Subtype.ext (congrFun hi t)⟩)
  let value (t : Team) (p : CodecBounded t) := boundedWeight (pub t) clib cret fuel continuation p.val.val.2.1 p.val.val.2.2
    (ticks t-traceCost p.val.val.1) burst clock
  calc
    _ = ∏ t, ∑ p : CodecBounded t, value t p := Finset.prod_congr rfl (fun t _ => group_sum_stage table N codec prep (pub t) (bank t) (mem t) (ticks t) burst clock)
    _ = ∑ z : (t : Team) → CodecBounded t, ∏ t, value t (z t) := Fintype.prod_sum value
    _ = _ := (E.sum_comp (fun z => ∏ t, value t (z t))).symm

end Preparation

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum_for (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock)
    boundedWeight pub clib cret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub cmac bank mem ticks burst clock,
        boundedWeight pub clib cret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_stage table N codec prepareTasks pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "CodecHist" => (fun t => Evaluator.Returns head (pub t) cmac (bank t) (mem t))
local notation "CodecBounded" => (fun t => Evaluator.BoundedReturns head (pub t) cmac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product_for (dictionary : I ≃ ((t : Team) → CodecHist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) clib cret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) clib cret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_stage table N codec prepareTasks pub bank mem ticks burst clock dictionary time choose

end Codec

/-- The local bounded word-program sum over genuine installer and group returns
with the residual native budget. -/
theorem group_sum (pub : Arg → Word w) (bank : Bank w) (mem : Memory w) (ticks burst clock : ℕ) :
    letI := Fintype.ofFinite (Evaluator.BoundedReturns head pub mac bank mem ticks burst clock)
    boundedWeight pub lib ret fuel whole bank mem ticks burst clock =
      ∑ p : Evaluator.BoundedReturns head pub mac bank mem ticks burst clock,
        boundedWeight pub lib ret fuel code p.val.val.2.1 p.val.val.2.2 (ticks-traceCost p.val.val.1) burst clock :=
  group_sum_for table N .dense pub bank mem ticks burst clock

variable {Team I : Type*} [Fintype Team] [Fintype I]
variable (pub : Team → Arg → Word w) (bank : Team → Bank w) (mem : Team → Memory w)
variable (ticks : Team → ℕ) (burst clock : ℕ)

local notation "Hist" => (fun t => Evaluator.Returns head (pub t) mac (bank t) (mem t))
local notation "Bounded" => (fun t => Evaluator.BoundedReturns head (pub t) mac (bank t) (mem t) (ticks t) burst clock)

/-- The distributed private assignment dictionary exhausts the product of
native team histories at the actual received routing words. The cutoffs are
checked on every distributed assignment and retained on every continuation. -/
theorem routed_product (dictionary : I ≃ ((t : Team) → Hist t))
    (time : ∀ i t, traceCost (dictionary i t).val.1 ≤ ticks t) (choose : 1 ≤ clock) :
    (∏ t, boundedWeight (pub t) lib ret fuel whole (bank t) (mem t) (ticks t) burst clock) =
      ∑ i : I, ∏ t, let p := dictionary i t
        boundedWeight (pub t) lib ret fuel code p.val.2.1 p.val.2.2 (ticks t-traceCost p.val.1) burst clock :=
  routed_product_for table N .dense pub bank mem ticks burst clock dictionary time choose

end FiniteEvaluator.OwnedContinuation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedLogicalRows

/-! # Host factors on decoded logical cells for both real argument formats -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped BigOperators Classical

variable {F : Type*} [Field F] [Fintype F] {Orig : Type} {w : ℕ}

/-- The true global owner scan and compact scalar scan on any physical
memory with the current frame and owner-column readback. -/
theorem hostFactor_rows_for (X : Cells.Inputs F) (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after = ∏ i : Fin X.count,
      ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  let val := fun j => (X.cells (TypedTaskBuilder.globalCell l raw j)).weight
  have owned : ((f.ownedRows after 0 f.count).map (fun c => (X.cells c).weight)).prod =
      ∏ i : Fin X.count, val i.val := by
    refine (congrArg List.prod (List.map_congr_left ?_)).trans (owned_product l raw after val owners)
    intro c hc
    obtain ⟨pos,test⟩ := List.mem_filter.mp hc
    obtain ⟨j,hj,eq⟩ := List.mem_range'.mp pos
    have cn : c < l.cells := by simpa [eq,f] using hj
    have addr : f.address c=l.call c := by simp [f,CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
    have ownedHere := of_decide_eq_true test
    change (after (f.address c)).val=l.team at ownedHere
    rw [addr,owners c cn] at ownedHere
    simp only [val,TypedTaskBuilder.global_at l raw cn ownedHere]
  change X.hostFactor pub after=_
  rw [Cells.Inputs.hostFactor,frame,owned,Int.cast_prod]
  have rng : List.range X.count=List.ofFn (fun i : Fin X.count => i.val) := by
    apply List.ext_getElem <;> simp
  rw [Cells.Inputs.outputs,rng,List.map_ofFn,List.prod_ofFn,← Finset.prod_mul_distrib]
  rfl

/-- The native signed and scalar scans use the same globally numbered logical
cell for every compact owned task. This result applies to the actual sparse
decoder and to dense packets. -/
theorem hostFactor_after_splice_for (X : Cells.Inputs F) (codec : Cells.Codec) (pub : Arg → Word w) (m : Memory w)
    (owned : ℕ → Batch.Owned Orig) (published : readings m=X.layout.published X.publicMem)
    (apart : MetaOutside X.layout X.count owned) {n : ℕ}
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
        Merged.reportScalar (X.digits i.val) (X.claim i.val) := by
  let l := X.layout
  let raw := X.publicMem
  let after := Batch.written m (fun j => (owned j).cell) X.count
  let f := (⟨l.team,l.calls,l.cells⟩ : CellDispatch.Frame)
  have frame : CellDispatch.Frame.ofMemory pub after=f := by
    unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  have owners (c : ℕ) (hc : c < l.cells) : (after (l.call c)).val=l.owner raw c := by
    have kept := Batch.preserve m (fun j => (owned j).cell) (i:=0) (Nat.zero_le X.count)
      (l.call c) (fun j _ hj => ((apart j hj).2.2 c hc).2)
    change readings after (l.call c)=_
    rw [show readings after (l.call c)=readings m (l.call c) from congrArg Fin.val kept,published]
    exact l.published_owner raw ready.room hc
  exact hostFactor_rows_for X pub after frame owners

end FiniteEvaluator.Reports

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c = u})
  (X : Cells.Inputs F) (claim : ∀ _ : Fin rows.length, Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation "cell₀" i => X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem (Fin.val i))

/-- Logical field inputs at their real compact task ordinals. Sparse packet bytes
are decoded before taking the logical supplied bank below. -/
structure RowInputs : Prop where
  /-- Number of true owned cells, published in frame word 90. -/
  count : X.count=rows.length
  /-- Genuine boxes, rebased bindings and field count addresses of each merged cell. -/
  directory : ∀ i : Fin rows.length, (cell₀ i).directory=Placement.packet N L.cell (order i).val
    V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits)
  /-- Exact count of internal and staged private bits. -/
  wires : ∀ i : Fin rows.length, (cell₀ i).privateWires=(site₀ i).work
  /-- The physical endpoint values and true chronological report suffix after decoding. -/
  external : ∀ i : Fin rows.length, (cell₀ i).external=List.ofFn (input₀ i)++FiniteScalarRounds.stream F (claim i)
  /-- The scalar scanner uses the fixed number of binary places of these reports. -/
  digitsAt : ∀ i : Fin rows.length, X.digits i.val=digits
  /-- Every physical report digit is the corresponding bit of the indexed matrix. -/
  claimsAt : ∀ (i : Fin rows.length) v j, X.claim i.val v j=claim i v (Fin.cast (digitsAt i) j)

private theorem cast_scalar {a b : ℕ} (h : a=b) (p : Fin (Fintype.card F) → Fin a → Bool)
    (q : Fin (Fintype.card F) → Fin b → Bool) (same : ∀ v j, p v j=q v (Fin.cast h j)) :
    reportScalar a p=reportScalar b q := by
  subst b
  exact congrArg _ (funext fun v => funext fun j => same v j)

private theorem rowProduct (h : RowInputs V R bank z u digits rows order X claim) :
    (∏ i : Fin X.count, ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem i.val)).weight : F) *
      reportScalar (X.digits i.val) (X.claim i.val)) =
    ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  let term := fun j => ((X.cells (TypedTaskBuilder.globalCell X.layout X.publicMem j)).weight : F) *
    reportScalar (X.digits j) (X.claim j)
  change (∏ i : Fin X.count, term i.val)=_
  refine ((finCongr h.count).prod_comp (fun i => term i.val)).trans (Finset.prod_congr rfl ?_)
  intro i _
  have dir := h.directory i
  rw [← report_directory N L.cell (order i).val V.siteID S.edgeID S.portID S.site] at dir
  have hv : (cell₀ i)=validator (site₀ i) digits (input₀ i) (claim i) := by
    cases eq : (cell₀ i) with
    | mk d k bs =>
      have work := h.wires i
      have ext := h.external i
      rw [eq] at dir work ext
      unfold validator
      change d=_ at dir
      change k=_ at work
      change bs=_ at ext
      rw [dir,work,ext]
      rfl
  change ((cell₀ i).weight : F)*reportScalar (X.digits i.val) (X.claim i.val)=_
  rw [hv,cast_scalar (h.digitsAt i) _ (claim i) (h.claimsAt i)]
  rfl

/-- Host field weight on an arbitrary genuine runtime memory, including
the rewritten external task pointers produced by the sparse prepass. -/
theorem hostFactor_rowScore_memory (h : RowInputs V R bank z u digits rows order X claim)
    {w : ℕ} (pub : Arg → Word w) (after : Memory w)
    (frame : CellDispatch.Frame.ofMemory pub after=⟨X.layout.team,X.layout.calls,X.layout.cells⟩)
    (owners : ∀ c < X.layout.cells, (after (X.layout.call c)).val=X.layout.owner X.publicMem c) :
    X.hostFactor pub after=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_rows_for X pub after frame owners]
  exact rowProduct V R bank z u digits rows order X claim h

/-- Full owned host weight on the real post-splice memory for either decoder,
using decoded endpoint and field-matrix data at their true physical rows. -/
theorem hostFactor_rowScore_for (h : RowInputs V R bank z u digits rows order X claim) (codec : Cells.Codec)
    {w n : ℕ} {Orig : Type} (pub : Arg → Word w) (m : Memory w) (owned : ℕ → Batch.Owned Orig)
    (published : readings m=X.layout.published X.publicMem) (apart : Reports.MetaOutside X.layout X.count owned)
    (ready : Cells.Prepared X pub (Batch.written m (fun j => (owned j).cell) X.count) n codec) :
    X.hostFactor pub (Batch.written m (fun j => (owned j).cell) X.count) =
      ∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i) := by
  rw [Reports.hostFactor_after_splice_for X codec pub m owned published apart ready]
  exact rowProduct V R bank z u digits rows order X claim h

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveFinishInput

/-! # The shared subtotal field at a genuine post-cell native state -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader.PositiveFields

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM DiagonalTallyRAM DiagonalTallyAllocation
open DiagonalTallyMaterialize (Operand)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0242 (finish_det)
open scoped BigOperators

variable {T dim width w : ℕ}

/-- The canonical finite bit vector for the actual natural subtotal rows, in
the public team/coordinate/little-endian order. -/
def canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) (i : Fin (T*dim*width)) : Bool :=
  (DiagonalTallyRAM.broadcast width rows).flatten[i.val]'(i.isLt.trans_eq (flat_length rows width).symm)

theorem ofFn_canonicalSubtotals (width : ℕ) (rows : Fin T → Fin dim → ℕ) :
    List.ofFn (canonicalSubtotals width rows) = (DiagonalTallyRAM.broadcast width rows).flatten := by
  apply List.ext_getElem (List.length_ofFn.trans (flat_length rows width).symm)
  intro i hi _
  simp only [canonicalSubtotals,List.getElem_ofFn]

/-- Real state and input of the selected-ID and aligned tally suffix. The claim
bank is arbitrary. Its comparison with the local row is performed by the native
program. The operand order and counts come from the actual completed cell path. -/
structure FinishInput (t : Fin T) (rows : Fin T → Fin dim → ℕ) (width : ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (state : Bank w) (mem : Memory w)
    (fields : List (List Bool)) where
  /-- The reserved output arena for this team. -/
  post : AfterTasks
  /-- Address of its copied common subtotal field. -/
  raw : ℕ
  /-- The ordered cell and cube occurrences actually supplied. -/
  operands : List Operand
  /-- Events of the selected-ID and operand producer. -/
  earlier : List (TeamRAM.Event w)
  /-- Registers at entry to the aligned allocator. -/
  bank : Bank w
  /-- Memory at entry to the aligned allocator. -/
  selected : Memory w
  prepare : Runs pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
    state mem earlier bank selected
  allocation : AlignedAllocationInput (post.arenaFor operands.length raw dim T t.val width)
    pub selected operands fields post.descriptors
  counts : ∀ c : Fin dim, (post.arenaFor operands.length raw dim T t.val width).localRow operands c = rows t c
  capacity : operands.length ≤ post.bound.operands

variable {t : Fin T} {rows : Fin T → Fin dim → ℕ}
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {state : Bank w} {mem : Memory w} {xs : List (List Bool)}
local notation "Finish" => finishExpansion signedOccurrences
local notation "Result" => Returns Finish pub mac state mem

/-- Every successful finish at this actual native start constrains its own
transmitted row, also on subsequent zero-valued matrix continuations. -/
theorem FinishInput.sound (h : FinishInput t rows width pub mac state mem xs) (z : Result) (c : Fin dim) :
    fieldWord w xs t c = word w (rows t c) := by
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  have check := signedFinish_sound a pub mac state h.bank mem h.selected h.earlier h.operands xs h.post.descriptors
    h.prepare h.allocation z.property c.val c.isLt
  rw [h.counts c,show a.team=t.val from rfl,claimWord_fieldWord a.frame (show a.dim=dim from rfl) xs t c] at check
  exact check.symm

/-- On the canonical subtotal word the linked finish really runs. Its result
retains the complete chronological unsigned trace and all serialized totals at
the fixed, count-independent address read by the residue stage. -/
theorem FinishInput.complete (h : FinishInput t rows width pub mac state mem xs)
    (canonical : xs = DiagonalTallyRAM.broadcast width rows)
    (bounded : ∀ i c, rows i c < 2^width) (sumFit : ∀ c, ∑ i, rows i c < 2^w) :
    ∃ z : Result, let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
      traceCost z.val.1 ≤ traceCost h.earlier+(alignTallies.slots+allocateTallies.slots+a.work w h.operands) ∧
      (∀ e∈z.val.1,e.choices=[] ∧ e.sign=.plus ∧ e.action.extra=0) ∧
      ∀ c : Fin dim,∀ j<w, z.val.2.2 (h.post.localBase+dim+T*dim+dim+dim+1+(c.val*w+j)) =
        word w (((∑ i, rows i c).testBit j).toNat) := by
  subst xs
  let a := h.post.arenaFor h.operands.length h.raw dim T t.val width
  obtain ⟨es,z,mz,run,ticks,neutral,output⟩ := signedFinish_runs a pub mac state h.bank mem h.selected
    h.earlier h.operands h.post.descriptors (traceCost h.earlier) rows h.prepare le_rfl h.allocation h.counts bounded sumFit
  refine ⟨⟨(es,z,mz),run⟩,ticks,neutral,?_⟩
  intro c j hj
  exact (h.post.fixed_outputs h.capacity h.raw dim T t.val width w).2.2.2 ▸ output c j hj

/-- All true finish returns of a fixed post-cell state coincide, down to the
complete event sequence, registers and shared output memory. -/
theorem finish_eq (x y : Result) : x=y := by
  obtain ⟨trace,reg,ram⟩ := x.property.unique_of_deterministic
    (finish_det signedOccurrences signedOccurrences_deterministic) y.property
  exact Subtype.ext (Prod.ext trace (Prod.ext reg ram))

end TeamContraction.JointHeader.PositiveFields

end BorderVNP
end Computability
end OAI

end
