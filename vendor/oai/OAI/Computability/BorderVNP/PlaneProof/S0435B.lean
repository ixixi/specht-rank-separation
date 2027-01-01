module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0428
public import OAI.Computability.BorderVNP.PlaneProof.S0428B
public import OAI.Computability.BorderVNP.PlaneProof.S0430
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0306
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0363

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGroupRoom

/-! # Address and word bounds of the native histogram and team assignment

The histogram writes above both its claimed-row input and the data returned by
the label chooser. Each team's total and each group's owner occupy their own
intervals above the histogram. The aggregate scaled load bounds all histogram
words before the allocator runs.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube Finset

private theorem groupIntervals (a : CubeArena.Layout) :
    a.header.packetBase ≤ a.publicBase ∧ a.publicBase+a.cells ≤ a.demands ∧
    a.demands+a.cells ≤ a.powerBase ∧ 2*a.alphabet ≤ a.powerBase ∧ a.pairDirectory ≤ a.stop := by
  have header := (arenaExtents a).1
  have ⟨raw,single,vertex,_,_,_⟩ := a.separated
  have twice := Nat.le_self_pow (by decide : 2 ≠ 0) a.alphabet
  refine ⟨by omega,?_,?_,?_,?_⟩
  · unfold CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
      CubeArena.Layout.dataMean CubeArena.Layout.cableMean
    omega
  · unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase CubeArena.Layout.widthBase
    omega
  · unfold CubeArena.Layout.stop CubeArena.Layout.cellBank CubeArena.Layout.pairBase TableLayout.reserveEnd
      CubeArena.Layout.records CubeArena.Layout.hostDirectory
    omega

private theorem groupPointers (a : CubeArena.Layout) :
    a.powerBase+(a.n+1) = a.groupWeights ∧ a.groupWeights+a.header.d = a.teamTotals ∧
    a.teamTotals+a.teams = a.ownerBase ∧ a.ownerBase+a.header.d = a.pairDirectory :=
  ⟨rfl,rfl,rfl,rfl⟩

private theorem row_before_public (a : CubeArena.Layout) (frame axis s t : ℕ)
    (axes : a.header.a = a.n+1) (valid : axis < a.n+1) (hs : s < a.header.d) (ht : t < a.header.d) :
    (weightLayout a frame axis).rowAddr s t < a.publicBase := by
  have minLt := (min_le_left s t).trans_lt hs
  have maxLt := max_lt hs ht
  have row : min s t*a.header.d+max s t < a.header.d*a.header.d := by
    have step := Nat.mul_le_mul_right a.header.d minLt
    rw [Nat.succ_mul] at step
    omega
  have cell := Nat.mul_le_mul_right (a.n+1) row
  rw [Nat.succ_mul] at cell
  have head := (groupIntervals a).1
  unfold CubeHeaderInstall.Inputs.packetBase at head
  have count : a.header.entries = a.header.d*a.header.d*(a.n+1) := by simp [CubeHeaderInstall.Inputs.entries,axes]
  change a.header.header+13+a.header.entries+(min s t*a.header.d+max s t)*(a.n+1)+axis < a.publicBase
  omega

/-- The checked aggregate histogram bounds every intermediate group sum.
The compact rows, chosen labels, and incoming demands all precede the histogram. -/
theorem weightFits_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (axes : a.header.a = a.n+1) (alphabet : 0 < a.header.d) (valid : axis < a.n+1)
    (high : a.stop < 2^w)
    (mass : ∑ i ∈ range a.header.d, (weightLayout a frame axis).weight mem i < 2^w) :
    (weightLayout a frame axis).Fits w mem := by
  let l := weightLayout a frame axis
  obtain ⟨head,labels,data,_,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have square : a.header.d*a.header.d ≤ a.header.entries := by
    change _ ≤ a.header.d*a.header.d*a.header.a
    apply Nat.le_mul_of_pos_right
    omega
  have hdr : a.header.entries ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  refine ⟨alphabet,by change a.header.d*a.header.d < 2^w; omega,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro s hs
    change s < a.header.d at hs
    change a.groupWeights+s < 2^w
    omega
  · intro s hs t ht
    exact (row_before_public a frame axis s t axes valid hs ht).trans (by omega)
  · intro c hc
    change c < a.cells at hc
    change a.publicBase+c < 2^w
    omega
  · intro c hc
    change c < a.cells at hc
    change a.demands+c < 2^w
    omega
  · intro s hs t ht u _
    have row := row_before_public a frame axis s t axes valid hs ht
    change (weightLayout a frame axis).rowAddr s t ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.publicBase+c ≠ a.groupWeights+u
    omega
  · intro c hc u _
    change c < a.cells at hc
    change a.demands+c ≠ a.groupWeights+u
    omega
  · intro s hs
    exact (single_le_sum (f := l.weight mem) (fun _ _ => Nat.zero_le _) (mem_range.mpr hs)).trans_lt mass

/-- Frame reads, the power lookup at the selected axis, and twice the label
alphabet all fit; the histogram bounds the remaining intermediate products. -/
theorem weightSetup_of_arena (a : CubeArena.Layout) (w frame axis : ℕ) (mem : ℕ → ℕ)
    (primary : frame+112 ≤ a.header.header) (valid : axis < a.n+1) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (fit : (weightLayout a frame axis).Fits w mem) :
    (weightLayout a frame axis).SetupRoom w := by
  obtain ⟨head,labels,data,twice,stop⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,owners⟩ := groupPointers a
  have hHead : a.header.header+13 ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  apply GroupWeights.Layout.setupRoom_of_fits fit rfl (Nat.succ_pos _)
  · change frame+75 < 2^w
    omega
  · change a.header.header+7 < 2^w
    omega
  · change a.powerBase+axis < 2^w
    omega
  · exact million
  · change 2*a.alphabet < 2^w
    omega

/-- The native assignment's two writable intervals are disjoint and follow
the exact range of input group words. -/
theorem teamAllocated_of_arena (a : CubeArena.Layout) (w r : ℕ)
    (teams : a.teams = r+1) (high : a.stop < 2^w) : (teamLayout a r).Allocated w := by
  have stop := (groupIntervals a).2.2.2.2
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  constructor <;> dsimp only [teamLayout] <;> intros <;> (try have hj := (‹Fin (r+1)›).isLt) <;> omega

/-- The fixed scale constant and the scaled volume fit before either capacity
division. All team total addresses come from the actual allocated table. -/
theorem budgetFits_of_arena (a : CubeArena.Layout) (w frame r X : ℕ)
    (teams : a.teams = r+1) (primary : frame+112 ≤ a.header.header) (high : a.stop < 2^w)
    (million : 1000000 < 2^w) (scaled : 1000000*X*(r+1) < 2^w) :
    (⟨r+1,X,a.teamTotals⟩ : TeamBudget.Layout).Fits frame w := by
  have head := (groupIntervals a).1
  have below := a.separated
  have ext := (groupIntervals a).2.2.2.2
  have hh : a.header.header ≤ a.header.packetBase := by unfold CubeHeaderInstall.Inputs.packetBase; omega
  obtain ⟨_,weights,totals,owners⟩ := groupPointers a
  refine ⟨?_,million,(Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt scaled,scaled,?_⟩
  · have pub := below.2.2.2.1
    have pair := below.2.2.2.2.1
    have endCell := below.2.2.2.2.2
    omega
  · intro i hi
    change i < r+1 at hi
    change a.teamTotals+i < 2^w
    omega

/-- The full primary frame survives all group-weight, team-total, and owner
stores, including the frame fields subsequently read by the guard. -/
theorem groupFrame_before (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header) :
    frame+112 ≤ a.groupWeights ∧ frame+112 ≤ a.teamTotals ∧ frame+112 ≤ a.ownerBase := by
  obtain ⟨head,labels,data,_,_⟩ := groupIntervals a
  obtain ⟨powers,weights,totals,_⟩ := groupPointers a
  unfold CubeHeaderInstall.Inputs.packetBase at head
  omega

/-- Every addressed primary field lies outside all three scheduling arrays. -/
theorem groupFrame_ne (a : CubeArena.Layout) (frame : ℕ) (primary : frame+112 ≤ a.header.header)
    (k : ℕ) (hk : k < 112) :
    (∀ i, frame+k ≠ a.groupWeights+i) ∧ (∀ j, frame+k ≠ a.teamTotals+j) ∧
      (∀ i, frame+k ≠ a.ownerBase+i) := by
  obtain ⟨hw,ht,ho⟩ := groupFrame_before a frame primary
  exact ⟨fun i => by omega, fun j => by omega, fun i => by omega⟩

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepReportRows

/-! # Reindexing report returns by the actual cell count and use fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

private theorem redecodeBundles (a b : ℕ → Bool) (bs : List ReportBundle) (p r : ℕ) :
    tapeBundles a p (tapeBundles b r bs)=tapeBundles a p bs := by
  induction bs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeBundles,ReportBundle.withTape,ReportBundle.useCount,ih]

private theorem redecodeCell {l : ReportLayout} (a b : ℕ → Bool) (c : ReportCell l) (p r : ℕ) :
    (c.withTape b r).withTape a p=c.withTape a p := by simp [ReportCell.withTape,redecodeBundles]

private theorem redecode {l : ReportLayout} (a b : ℕ → Bool) (cs : List (ReportCell l)) (p r : ℕ) :
    tapeCells a p (tapeCells b r cs)=tapeCells a p cs := by
  induction cs generalizing p r with
  | nil => rfl
  | cons c cs ih => simp [tapeCells,redecodeCell,ih]

private theorem recoverBundles (a : ℕ → Bool) (bs : List ReportBundle) (p : ℕ)
    (eqBits : (tapeBundles a p bs).flatMap (fun b => List.ofFn b.uses)=bs.flatMap (fun b => List.ofFn b.uses)) :
    tapeBundles a p bs=bs := by
  induction bs generalizing p with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,List.flatMap_cons] at eqBits ⊢
    have split := List.append_inj eqBits (by simp [ReportBundle.withTape])
    have uses := List.ofFn_injective split.1
    have same : b.withTape a p=b := by
      cases b
      simp only [ReportBundle.withTape,ReportBundle.mk.injEq,true_and]
      exact heq_of_eq uses
    rw [same,ih _ split.2]

private theorem countFields_injective {n d : ℕ} :
    Function.Injective (fun f : Fin n → Fin d → Bool => (List.ofFn fun i => List.ofFn (f i)).flatten) := by
  induction n with
  | zero => intro f g _; funext i; exact i.elim0
  | succ n ih =>
    intro f g h
    simp only [List.ofFn_succ,List.flatten_cons] at h
    obtain ⟨head,tail⟩ := List.append_inj h (by simp)
    have same := ih tail
    funext i
    exact Fin.cases (List.ofFn_injective head) (fun j => congrFun same j) i

private theorem recoverCell {l : ReportLayout} (a : ℕ → Bool) (c : ReportCell l) (p : ℕ)
    (eqBits : (c.withTape a p).bits=c.bits) : c.withTape a p=c := by
  unfold ReportCell.bits at eqBits
  have split := List.append_inj eqBits (by simp [List.length_flatten,List.map_ofFn,Function.comp_def])
  have counts := countFields_injective split.1
  have bundles := recoverBundles a c.bundles _ split.2
  cases c
  simp only [ReportCell.withTape,ReportCell.mk.injEq,true_and] at counts ⊢
  exact ⟨bundles,counts⟩

private theorem recover {l : ReportLayout} (a : ℕ → Bool) (cs : List (ReportCell l)) (p : ℕ)
    (eqBits : reportBits (tapeCells a p cs)=reportBits cs) : tapeCells a p cs=cs := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    change (c.withTape a p).bits ++ reportBits (tapeCells a (p+c.tailWidth) cs)=c.bits ++ reportBits cs at eqBits
    obtain ⟨head,tail⟩ := List.append_inj eqBits (by simp only [ReportCell.bits_length,ReportCell.withTape_tailWidth])
    exact congrArg₂ List.cons (recoverCell a c p head) (ih _ tail)

/-- Clear the sampled gadget digits and use flags while retaining the ordered physical
cell headers, bundle geometry, original private factor strings and marked positions. -/
def eraseReportBits {l : ReportLayout} (cs : List (ReportCell l)) := tapeCells (fun _ => false) 0 cs

/-- Exactly the count and use assignments to this list of actual received cells. -/
abbrev ReportAssignments {l : ReportLayout} (cs : List (ReportCell l)) :=
  {rows : List (ReportCell l) // eraseReportBits rows=eraseReportBits cs}

/-- The native stream is bijective with all count-digit and expanded use fields on the
given immutable cells. There is one assignment per bit sequence even for zero-width
counts, unmarked bundles, empty site lists and an owner with no cells. -/
noncomputable def reportAssignmentEquiv {l : ReportLayout} (cs : List (ReportCell l)) :
    ReportTape cs ≃ ReportAssignments cs := by
  apply Equiv.ofBijective (fun tape => ⟨cellsOfTape cs tape,redecode ..⟩)
  constructor
  · intro a b eq
    have bits := congrArg (fun r : ReportAssignments cs => reportBits r.val) eq
    exact List.ofFn_injective (by simpa only [cellsOfTape_bits] using bits)
  · intro rows
    have len := congrArg (fun xs => (reportBits xs).length) rows.property
    simp only [eraseReportBits,tapeCells_bits,reportSlice,List.length_ofFn] at len
    let tape : ReportTape cs := fun i => (reportBits rows.val)[i.val]'(i.isLt.trans_eq len.symm)
    have bits : List.ofFn tape=reportBits rows.val := by
      apply List.ext_getElem
      · simpa using len.symm
      · intro i hi hj; simp [tape]
    let a : ℕ → Bool := fun i => if h : i<(reportBits cs).length then tape ⟨i,h⟩ else false
    have aligned : cellsOfTape cs tape=tapeCells a 0 rows.val := by
      change tapeCells a 0 cs=_
      rw [← redecode a (fun _ => false) cs 0 0]
      change tapeCells a 0 (eraseReportBits cs)=_
      exact (congrArg (tapeCells a 0) rows.property.symm).trans (redecode ..)
    have restored := recover a rows.val 0 (by rw [←aligned,cellsOfTape_bits,bits])
    exact ⟨tape,Subtype.ext (aligned.trans restored)⟩

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w}

/-- Reindex the actual program return by its chronological, physically addressed report
cells. This keeps the supplied fields in the same representation used by tallying. -/
noncomputable def assignedReportReturnEquiv (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    ReportAssignments cs ≃ Returns prepareCellReports pub mac s m :=
  (reportAssignmentEquiv cs).symm.trans (reportReturnEquiv seed mac s)

/-- The post-memory and chronological choice stream for an assignment use its own
gadget bits and marked-copy flags on the original rows. -/
theorem assignedReportReturnEquiv_spec (seed : PreparedReportInput pub m cs q description)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (rows : ReportAssignments cs) :
    let x := assignedReportReturnEquiv seed mac s rows
    TraceOK x.val.1 (reportBits rows.val) x.val.1.length ∧
      readings x.val.2.2=Function.update (cellImages rows.val q (readings m))
        (l.frame+35) (cellOperands rows.val q).length := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have bits := (cellsOfTape_bits cs tape).symm
  obtain ⟨tr,_,image⟩ := reportReturnEquiv_spec seed mac s tape
  rw [bits,same] at tr
  rw [same] at image
  exact ⟨tr,image⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCorePaths

/-! # Bijection between actual guarded private cores and the tagged cube paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries CellSparse
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d blocks b h K s : ℕ} {P J Param Gadget Team : Type} [Fintype P]
    {bits' : P → ℕ} (N : Network D P bits') (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits')
    (number : Gadget ↪ ℕ) (tags : BottomChoices slabs mult → N.Tables (Entry Param Gadget))
    (model : ∀ z, TagModels N edgeID portID state (tags z) number (carryPred host (birthPredicate slabs mult z)))

local notation3 "size" => placedSize N state
local notation3 "supply" => pathSupply N cell edgeID portID owners slot ports
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "passes" => CorePassed N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model

variable (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The actual zero padding and successful compact cell guards on a
complete distributed choice and its initially unchecked private vectors. -/
def GuardedCores (q : Routed (b:=b) (s:=s) owners) (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    Prop :=
  Path.Pins N cell slot (rawPath N cell edgeID state owners q raw) ∧ ∀ c : Fin C, ∃ out,
    (FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program)
      c.val (reports c)).guardedObservations (lookup (bank N cell c size (privateWires N cell size c (raw c))
        (privateStaging N cell size c (raw c)) (supply q c))) = some out

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
variable (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)

include ho birthLocal schema relative in
/-- All emitted private directories pass exactly on the canonical staged
vectors of the nonzero mathematical source sites. -/
theorem guardedCores_iff (q : Routed (b:=b) (s:=s) owners) (raw : Bank) :
    guard q raw ↔ passes q raw := by
  constructor
  · rintro ⟨pads,guarded⟩
    refine ⟨pads,?_⟩
    intro c v
    obtain ⟨out,ok⟩ := guarded c
    have result := (tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mp ok
    exact ⟨result.2.1 v,congrFun result.2.2 v⟩
  · rintro ⟨pads,sites⟩
    refine ⟨pads,?_⟩
    intro c
    let z := extractBottom N cell siteID size owners slabs mult (fun _ j => retainedLocation N state host slabs mult birthWidth j) q raw
    let g := privateWires N cell size c (raw c)
    let read := tagReadAt N cell edgeID portID state host slabs mult owners supply number tags model z q c g
    let out := (FinalCell.sites siteID owner c.val).flatMap (fun v => if hv : cell v=c then (read ⟨v,hv⟩).observations else [])
    refine ⟨out,(tagged_native_cell_guard N cell siteID edgeID portID state host slabs mult birthWidth owners supply
      number tags model q c raw owner (reports c) ho birthLocal schema relative out).mpr ?_⟩
    exact ⟨rfl,fun v => (sites c v).1,funext fun v => (sites c v).2⟩

variable (pos : Packet n d blocks → TableEntry n b h K s → Gadget)

/-- Reindex the genuine physical cell-core domain by precisely the passing
tagged paths of (11.2). Every private original and every allocated packet
choice appears once, even when its eventual field coefficient is zero. -/
noncomputable def nativeCoreEquiv :
    {a : Routed (b:=b) (s:=s) owners × Bank // guard a.1 a.2} ≃
      (Σ z : BottomChoices slabs mult, {p : Path N cell n d blocks b h K s // pathTag N cell slot (tags z) ports pos p ≠ 0}) :=
  (Equiv.subtypeEquivRight (p:=fun a : Routed (b:=b) (s:=s) owners × Bank => guard a.1 a.2)
    (q:=fun a : Routed (b:=b) (s:=s) owners × Bank => passes a.1 a.2) fun a => guardedCores_iff N cell siteID edgeID portID state host slabs mult birthWidth
    owners slot ports number tags model owner reports ho birthLocal schema relative a.1 a.2).trans
    (coreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owners slot ports number tags model pos)

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCheckedCellReport

/-! # Exact positive signed weight on the unique checked cell report bit string -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports VPVNP.TapeWord
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0323 (append_blocks)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0430 (bank_words)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0421B (count_bits)

/-- Count words as delivered by the physical count-first report bank. -/
def countPart {g d : ℕ} (v : Fin g → Fin d → Bool) : List Bool := (List.ofFn fun i => List.ofFn (v i)).flatten

@[simp] theorem countPart_length {g d : ℕ} (v : Fin g → Fin d → Bool) : (countPart v).length = g*d := by
  simp [countPart,List.length_flatten,List.map_ofFn,Function.comp_def,List.ofFn_const]

private theorem countPart_injective {g d : ℕ} : Function.Injective (@countPart g d) := by
  intro a b eqn
  let m := fun i => (lookup (countPart a) i).toNat
  have ha : literalBitsAt m 0 (countPart a) := by simpa [m] using bank_words [] (countPart a)
  have hb : literalBitsAt m 0 (countPart b) := eqn ▸ ha
  funext i j
  have e := (count_bits m 0 a ha i j).symm.trans (count_bits m 0 b hb i j)
  cases ha : a i j <;> cases hb : b i j <;> simp_all

/-- Actual checked report chosen by a fixed core: exact row counts followed
by the copied original weighted-source choices. -/
noncomputable def canonicalTail (obs : List (Bool × Option ℕ)) (g d : ℕ) (pre : List Bool) (bs : List Bundle) : List Bool :=
  countPart (observationCounts obs g d) ++ useTape pre bs

private theorem append_checked {D : Directory} (extra : List Record) (wire : ∀ r ∈ extra, Wiring r)
    (bank : ℕ → Bool) (os : List (Bool × Option ℕ)) :
    (appendRows D extra).guardedObservations bank = some os ↔
      D.guardedObservations bank = some os ∧ ∀ r ∈ extra, r.Valid D.boxes bank := by
  have eq : (appendRows D extra).occurrences=D.occurrences := by
    rw [← Directory.blocks_visits,← Directory.blocks_visits,append_blocks _ _ wire]
  simp only [Directory.guarded_some,appendRows,List.forall_mem_append]
  change ((_ ∧ _) ∧ (appendRows D extra).observations bank=some os) ↔ ((_ ∧ _) ∧ _)
  have ho : (appendRows D extra).observations bank=D.observations bank := by unfold Directory.observations; rw [eq]
  rw [ho]
  tauto

/-- Conditional on a fixed passing core, the actual typed packet has integer
weight one on its unique report spelling and zero on every other spelling. -/
theorem checked_report_weight {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts = countFields pre.length l.gadgets l.countWidth)
    (seen : D.guardedObservations (lookup (pre++c.bits)) = some obs)
    (core : ∀ b ∈ bs, b.CorePass pre)
    (width : (c.bundles.map ReportBundle.useCount).sum = (bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) =
      if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  let uses := c.bundles.flatMap fun b => List.ofFn b.uses
  have unsigned' : (appendRows D extra).SignFree := unsigned
  have huse : uses.length=(bs.map Bundle.useBits).sum := by
    simp only [uses,List.length_flatMap,List.length_ofFn]
    exact width
  have useIff : (∀ r ∈ extra, r.Valid D.boxes bank) ↔ uses=useTape pre bs := by
    have result := supplements_iff_useTape pre (countPart c.counts) uses bs D.boxes core huse
    rw [countPart_length] at result
    simpa only [List.append_assoc,ReportCell.bits,bank,extra,countPart,uses] using result
  have check : (∃ os, (appendRows D extra).guardedObservations bank = some os ∧
      countsValid bank (appendRows D extra).reportedCounts os) ↔ c.bits=canonicalTail obs l.gadgets l.countWidth pre bs := by
    constructor
    · rintro ⟨os,pass,counts⟩
      obtain ⟨orig,extraPass⟩ := (append_checked extra (supplements_wiring _ _) bank os).mp pass
      have eq := Option.some.inj (seen.symm.trans orig)
      subst os
      change countsValid bank D.reportedCounts obs at counts
      rw [layout] at counts
      have digit := (c.checkedCounts pre obs range fit).mp counts
      exact congrArg₂ List.append (congrArg countPart digit) (useIff.mp extraPass)
    · intro spell
      have parts := List.append_inj (show countPart c.counts ++ uses =
        countPart (observationCounts obs l.gadgets l.countWidth) ++ useTape pre bs from spell)
        (by rw [countPart_length,countPart_length])
      refine ⟨obs,(append_checked extra (supplements_wiring _ _) bank obs).mpr ⟨seen,useIff.mpr parts.2⟩,?_⟩
      change countsValid bank D.reportedCounts obs
      rw [layout]
      exact (c.checkedCounts pre obs range fit).mpr (countPart_injective parts.1)
  change (appendRows D extra).weight bank = if c.bits=canonicalTail obs l.gadgets l.countWidth pre bs then 1 else 0
  rw [unsigned'.weight_guarded]
  exact if_congr check rfl rfl

/-- On a failing original core every count and use spelling is rejected by
the same positive native checker. -/
theorem checked_report_absent {l : ReportLayout} (c : ReportCell l) (D : Directory) (pre : List Bool)
    (bs : List Bundle) (unsigned : D.SignFree)
    (none_ : D.guardedObservations (lookup (pre++c.bits)) = none) :
    let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
    (appendRows D extra).weight (lookup (pre++c.bits)) = 0 := by
  let extra := supplements (pre.length+l.gadgets*l.countWidth) bs
  let bank := lookup (pre++c.bits)
  have h : (appendRows D extra).SignFree := unsigned
  change (appendRows D extra).weight bank = 0
  rw [h.weight_guarded]
  apply ite_eq_right
  rintro ⟨os,pass,_⟩
  have orig := ((append_checked extra (supplements_wiring _ _) bank os).mp pass).1
  have absurd : none = some os := none_.symm.trans orig
  cases absurd

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellFixedUse

/-! # Unique compact use payload of an actual merged physical cell

The owner list can be in any prescribed stable order. Each listed original
has its actual birth and retention proof, and therefore resolves to a checked
box in the pre-supplement directory. The resulting unique payload reads the
same original unary bits in the order consumed by the native reporter.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse CellAddresses BottomReports
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0363 (mem_padded)
open scoped Classical

variable {D n m p : ℕ} {P J : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin n) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin p)
    (owner : Fin n → ℕ) (aligned : ∀ v, owner (siteID v) = cell v) (state : N.Site → Site)
    (c : ℕ) (reports : List (List ℕ)) (pre : List Bool) (sources : List J) (host : J → N.Site)
    (bundle : J → BottomReports.Bundle) (birth : J → Site)
    (belongs : ∀ j ∈ sources, cell (host j) = c)
    (original : ∀ j ∈ sources, (bundle j).Birth (birth j))
    (retained : ∀ j ∈ sources, Nonempty ((birth j).Retention (state (host j))))
    (start : ∀ j ∈ sources, (bundle j).header.boxBase =
      siteBase N cell (cell (host j)) siteID (fun v => (state v).size) ⟨host j,rfl⟩)
    (room : guessedSize N cell c + siteSize N cell c (fun v => (state v).size) ≤ pre.length)
    {os : List (Bool × Option ℕ)} (pass : (directory owner N cell siteID edgeID portID state c reports).guardedObservations
      (lookup pre) = some os)

include aligned belongs original retained start room pass in
/-- Each real source bundle inherits the passed original stages and private
zero padding from its own stable relocated box in the final directory. -/
theorem retained_use_cores : ∀ b ∈ sources.map bundle, b.CorePass pre := by
  intro b hb
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hb
  obtain ⟨ret⟩ := retained j hj
  have hc := belongs j hj
  exact (bundle j).corePass_of_retained N cell siteID edgeID portID owner state (host j) reports
    (birth j) (original j hj) ret ((mem_padded N cell (cell (host j)) siteID owner aligned (host j)).mpr rfl)
    (start j hj) pre (by simpa only [hc] using room) (by simpa only [hc] using pass)

include aligned belongs original retained start room pass in
/-- On the genuine checked prefix, the real supplemental rows select exactly
one use list for any fixed preceding count digits. -/
theorem retained_supplements_iff (counts uses : List Bool)
    (width : uses.length = ((sources.map bundle).map BottomReports.Bundle.useBits).sum) :
    (∀ row ∈ supplements (pre.length+counts.length) (sources.map bundle), row.Valid
      (directory owner N cell siteID edgeID portID state c reports).boxes (lookup (pre++counts++uses))) ↔
      uses=useTape pre (sources.map bundle) :=
  supplements_iff_useTape pre counts uses _ _ (retained_use_cores N cell siteID edgeID portID owner aligned
    state c reports pre sources host bundle birth belongs original retained start room pass) width

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end
