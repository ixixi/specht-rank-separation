module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0434
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0305

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeBatchArena

/-! # Independence of all sparse exterior writes in the genuine task arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open DiagonalTallyAllocation VPVNP.BurstRAM

/-- Actual task and six-word directories, together with the controller's
published fragment arenas and the run-time number of owned cells. -/
noncomputable def batchLayout (a : SignedTaskArena.Layout) (frame control count : ℕ) : Layout :=
  ⟨frame,control,count,(a.tasks 0 0 0 0).tasks,a.before.six,a.fragments.pairs,a.fragments.triples,
    a.fragments.external,a.fragments.stride,a.fragments.counts⟩

/-- Both the true compact six-word and seven-word source headers lie above
all sparse outputs. Each later task begins beyond every earlier task row. -/
private theorem batch_regions (a : SignedTaskArena.Layout) :
    a.fragments.limit ≤ a.before.six ∧ a.before.six+6*a.p.report.cells ≤ (a.tasks 0 0 0 0).tasks := by
  constructor
  · dsimp only [SignedTaskArena.Layout.before,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged,
      BeforeTasks.counters,BeforeTasks.supplement,BeforeTasks.tailWidths]; omega
  · change a.before.six+6*a.before.bound.cells ≤ a.before.limit+3*a.cube.cells
    dsimp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges]; omega

/-- The previously serialized compact fields, count words and task updates
are disjoint from the complete read footprint of each subsequent owned task. -/
theorem batch_independent (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
    (bounded : count ≤ a.p.report.cells) (global : ∀ i < count, (owned i).global<a.fragments.cells)
    (tables : ∀ i < count, (owned i).first+(owned i).field.spans.length≤a.fragments.capacity)
    (outputs : ∀ i < count, (owned i).field.bytes.length≤a.fragments.stride)
    (reports : ∀ i < count, (owned i).dense+(owned i).field.width+(owned i).field.tail.length≤a.fragments.start)
    (data : ∀ i < count, ∀ r ∈ (owned i).field.spans, r.source+r.bits.length≤a.fragments.start) :
    let l := batchLayout a frame ctl count
    ∀ i < count, ∀ j < i, ∀ addr, (owned i).Source l i addr → (owned j).Outside l j addr := by
  intro l i hi j hj addr source
  have hjc := hj.trans hi
  have gc := global i hi
  have gj := global j hjc
  have size := outputs j hjc
  have rowBound := Nat.mul_le_mul_left 3 (tables i hi)
  rw [Nat.mul_add] at rowBound
  have limit := batch_regions a
  have actual : (owned j).dest l=a.fragments.external+(owned j).global*a.fragments.stride := rfl
  have dstLow : a.fragments.external≤(owned j).dest l := by rw [actual]; omega
  have dstHigh : (owned j).dest l+(owned j).field.bytes.length≤a.fragments.counts := by
    have h := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt gj)
    rw [Nat.succ_mul] at h
    rw [actual,FragmentArena.Layout.counts]; omega
  have high : a.fragments.counts+(owned j).global < a.fragments.limit := by
    rw [FragmentArena.Layout.limit]; omega
  have early : a.fragments.start≤a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads]; omega
  have middle : a.fragments.triples+3*a.fragments.capacity ≤ a.fragments.external := by
    simp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors]; omega
  have pair : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have later : a.fragments.external≤a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  change (_ ∨ _) ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+2 ∧ addr≠(a.tasks 0 0 0 0).tasks+7*j+3 ∧
    addr≠a.fragments.counts+(owned j).global
  rcases source with keys | triples | report | ⟨r,mem,lower,upper⟩
  · simp only [Owned.addresses,List.mem_cons,List.not_mem_nil,or_false] at keys
    change addr=a.before.six+6*i ∨ addr=a.before.six+6*i+2 ∨ addr=(a.tasks 0 0 0 0).tasks+7*i+2 ∨
      addr=(a.tasks 0 0 0 0).tasks+7*i+3 ∨ addr=a.fragments.pairs+2*(owned i).global ∨
      addr=a.fragments.pairs+2*(owned i).global+1 at keys
    rcases keys with h|h|h|h|h|h <;> omega
  · change _ ∧ addr<a.fragments.triples+3*((owned i).first+(owned i).field.spans.length) at triples
    rw [Nat.mul_add] at triples
    omega
  · have := reports i hi; omega
  · have := data i hi r mem; omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPinnedGuards

/-! # The padded routed domain of the physical private-cell checks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))

/-- The exact two native padding checks on the shared/private words of a
distributed selector assignment. This is the predicate used by the physical
control-family cut before report and private choices are indexed. -/
def RoutedPins (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (q : Routed (b:=b) (s:=s) owners) : Prop :=
  ∀ i ∉ Set.range slot,readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
    (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) false i=false ∧
    readEnd (fun z => Scatter.Assignment.lookup q.2 (.inl z))
      (fun v e j => Scatter.Assignment.lookup q.2 (.inr (.inl (v,e,j)))) true i=false

/-- All proposed original private core vectors at the already pinned routed
assignments. No staging or private cell guard is tested in this domain. -/
abbrev PinnedRaw := {q : Routed (b:=b) (s:=s) owners // RoutedPins N cell owners slot q} ×
  ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)

theorem routedPins_iff (q : Routed (b:=b) (s:=s) owners)
    (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    RoutedPins N cell owners slot q ↔ Path.Pins N cell slot (rawPath N cell edgeID state owners q z) := Iff.rfl

local notation3 (prettyPrint := false) "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports

/-- Subtotal address lists are consumed by the subsequent count check.
The endpoint and local factor guards depend only on the private bank,
the factor boxes, and their ordered records. -/
theorem guardedCores_report_irrel (other : Fin C → List (List ℕ))
    (a : Routed (b := b) (s := s) owners) (z : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    guard a z ↔ GuardedCores N cell siteID edgeID portID state owners slot ports owner other a z := Iff.rfl

/-- The successful private directory already certifies the endpoint padding of
its routed input. Forgetting the repeated proof preserves both the whole routed
assignment and the original unchecked bank on each physical cell. -/
def pinnedGuardsEquiv :
    {a : PinnedRaw (s := s) N cell state owners slot // guard a.1.val a.2} ≃
      {a : Routed (b:=b) (s:=s) owners × ((c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) //
        guard a.1 a.2} where
  toFun a := ⟨(a.val.1.val,a.val.2),a.property⟩
  invFun a := ⟨(⟨a.val.1,(routedPins_iff N cell edgeID state owners slot a.val.1 a.val.2).mpr a.property.1⟩,a.val.2),a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeMeanPaths

/-! # Recovered original witnesses and passing paths on the selected native cube placement -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs Diagonal.CellEntries
open scoped Classical

set_option maxHeartbeats 1600000

variable {D C ns ne np n d b h K s exp r : ℕ} {P J Param Gadget Team Hidden A : Type}
    [Fintype P] [Fintype Team] [Fintype Param] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (host : J ↪ N.Site) (slabs : J → Slab) (mult : J → ℕ)
    (birthWidth : ∀ j, (state (host j)).birth.work = mult j*(slabs j).stride)
    (teams : Fin (r+1) ≃ Team) (recv : A → Fin C) (w : A → ℕ)
    {eCount : ℕ} (ord : N.CrossingEdge cell ≃ Fin eCount) (cs : List (Fin C)) (nodup : cs.Nodup)
    (cover : cs.toFinset=Finset.univ) (hd : 0<d) (hb : 0<h*b) {W : ℝ} {M : ℕ}
    (budget : PackedLabelBudget N cell recv w W M (d^(n+1)))
    (ports : Ports bits) (number : Gadget ↪ ℕ) (hidden : BottomChoices slabs mult ≃ Hidden)
    (terms : Hidden → Tracked Team Param Gadget exp N)
    (model : ∀ z, TagModels N edgeID portID state (terms (hidden z)).tags number (carryPred host (birthPredicate slabs mult z)))
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (ho : ∀ v, owner (siteID v)=(cell v).val) (birthLocal : ∀ v, (state v).birth.Local)
    (schema : ∀ v, (state v).program.Schema) (relative : ∀ v, (state v).program.RelativeBoxes)
    (pos : TableEntry n b h K s → Gadget)

local notation3 "packet" => PacketPlacement.ofNativeMean (K:=K) teams s N cell recv w ord cs nodup cover hd hb budget
local notation3 "slot" => meanPackedEmbedding N cell recv w ord cs nodup cover n d hd hb budget
local notation3 "owns" => (fun sel : Packet n d (blocksFor W (h*b) (d^(n+1))) → Selector n K h => greedyOwner r b s (meanPackedLabel N cell recv w cs n d hd) recv w sel)
local notation3 "size" => placedSize N state
local notation3 "Bank" => (c : Fin C) → Fin (externalBase N cell c size) → Bool
local notation3 "checks" => GuardedCores N cell siteID edgeID portID state owns slot ports owner reports

/-- For the exact bins and first-minimum ownership scanned by the native
program, recover the original fine witnesses and the full passing packet path.
The team numbering belongs to the mathematical tensor. The routed payloads
use the actual physical team numbers. -/
noncomputable def nativeMeanCoreEquiv :
    {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2} ≃
      (Σ z : Hidden, PacketPlacement.Passing packet (terms z) ports pos) := by
  let changeWitness := Equiv.sigmaCongrLeft (β:=fun z : Hidden => PacketPlacement.Passing packet (terms z) ports pos) hidden
  exact (nativeCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth owns slot ports
    number (fun z => (terms (hidden z)).tags) model owner reports ho birthLocal schema relative (fun _ => pos)).trans changeWitness

local notation3 "decoded" => nativeMeanCoreEquiv N cell siteID edgeID portID state host slabs mult birthWidth teams recv w
  ord cs nodup cover hd hb budget ports number hidden terms model owner reports ho birthLocal schema relative pos

/-- The map reads the actual independent original fine bits from the retained
physical work prefixes, in the selected bottom witness enumeration. -/
theorem nativeMeanCoreEquiv_hidden (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).1 = hidden (extractBottom N cell siteID size owns slabs mult
      (fun _ j => retainedLocation N state host slabs mult birthWidth j) a.val.1 a.val.2) := rfl

/-- The recovered path uses the received payload itself and the actually
guessed private wires of every cell. -/
theorem nativeMeanCoreEquiv_path (a : {a : Routed (b:=b) (s:=s) owns × Bank // checks a.1 a.2}) :
    (decoded a).2.val = rawPath N cell edgeID state owns a.val.1 a.val.2 := rfl

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCheckedCellNative

/-! # Unique real report and auxiliary return tape for one fixed passing cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports FiniteDiagonal.CellTrace
open scoped Classical

variable {l : ReportLayout}

/-- Feeding a finite native choice vector to the true decoder reconstructs
exactly that vector in the cell's count-and-use report section. -/
theorem ReportCell.finiteTape_bits (c : ReportCell l) (x : Fin c.tailWidth → Bool) :
    (c.withTape (lookup (List.ofFn x)) 0).bits = List.ofFn x := by
  rw [ReportCell.withTape_bits,reportSlice]
  apply congrArg List.ofFn
  funext i
  simpa only [List.append_nil,Nat.zero_add] using CellSparse.lookup_prefix x [] i

private theorem exists_spelling {xs : List Bool} {n : ℕ} (h : xs.length=n) :
    ∃ x : Fin n → Bool, List.ofFn x=xs := by
  subst n
  exact ⟨xs.get,by simp⟩

/-- The original report vector and the genuine residual bytecode choices
are both forced. Every surviving native choice has positive sign. This
statement classifies every candidate tape, including all malformed reports. -/
theorem fixed_native_cell {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle)
    (obs : List (Bool × Option ℕ)) (unsigned : D.SignFree)
    (layout : D.reportedCounts=countFields (privateWires+boundary.length) l.gadgets l.countWidth)
    (seen : ∀ t, D.guardedObservations (lookup (List.ofFn g ++ boundary ++ t))=some obs)
    (core : ∀ b ∈ bs, b.CorePass (List.ofFn g ++ boundary))
    (width : (c.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum)
    (range : ∀ i ∈ obs.filterMap Prod.snd, i < l.gadgets)
    (fit : ∀ i : Fin l.gadgets, (obs.filterMap Prod.snd).count i.val < 2^l.countWidth)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let pre := List.ofFn g ++ boundary
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∃ u : List Bool, ∀ (x : Fin c.tailWidth → Bool) (tail : List Bool) (sg : Bool),
      Copied.Accepted result w order g (boundary++List.ofFn x) tail sg ↔
        List.ofFn x=canonicalTail obs l.gadgets l.countWidth pre bs ∧ tail=u ∧ sg=false := by
  let pre := List.ofFn g ++ boundary
  let start := privateWires+boundary.length+l.gadgets*l.countWidth
  let extra := supplements start bs
  let result := appendRows D extra
  let correct := canonicalTail obs l.gadgets l.countWidth pre bs
  let tails := fun x : Fin c.tailWidth → Bool => Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have clen : correct.length=c.tailWidth := by
    simp only [correct,canonicalTail,List.length_append,countPart_length,useTape_length,ReportCell.tailWidth,width]
  have actualUnsigned : result.SignFree := unsigned
  have fits := append_profile profile extra (supplements_wiring start bs)
  have accept (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool) :
      Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ (t,sg) ∈ tails x :=
    Compact.typed_native_assignment result _ _ positiveWord fits (clock x) g t sg
  have weight (x : Fin c.tailWidth → Bool) : ((tails x).card : ℤ) = if List.ofFn x=correct then 1 else 0 := by
    let row := c.withTape (lookup (List.ofFn x)) 0
    have bits : row.bits=List.ofFn x := c.finiteTape_bits x
    have widths : (row.bundles.map ReportBundle.useCount).sum=(bs.map Bundle.useBits).sum := by
      simpa only [row,ReportCell.withTape,tapeBundles_useCount] using width
    have obs0 : D.guardedObservations (lookup (pre++row.bits)) = some obs := seen row.bits
    have h := checked_report_weight row D pre bs obs unsigned (plen ▸ layout) obs0 core widths range fit
    dsimp only at h
    rw [plen,bits] at h
    rw [unsigned_card result actualUnsigned]
    simpa only [pre,List.append_assoc,correct,result,extra,start] using h
  obtain ⟨x₀,hx₀⟩ := exists_spelling clen
  have size : (tails x₀).card=1 := by
    have he := weight x₀
    rw [ite_eq_left_iff.mpr (by intro no; exact False.elim (no hx₀))] at he
    exact_mod_cast he
  obtain ⟨u,hu⟩ := Finset.card_eq_one.mp size
  have huMem : u ∈ tails x₀ := by simp [hu]
  have plus : u.2=false := unsigned_positive result actualUnsigned [] (List.ofFn g) (boundary++List.ofFn x₀) u.1 u.2 huMem
  refine ⟨u.1,fun x t sg => ?_⟩
  change Copied.Accepted result w order g (boundary++List.ofFn x) t sg ↔ List.ofFn x=correct ∧ t=u.1 ∧ sg=false
  rw [accept]
  by_cases hx : List.ofFn x=correct
  · have ex : x=x₀ := List.ofFn_injective (hx.trans hx₀.symm)
    subst x
    rw [hu,Finset.mem_singleton]
    simp only [hx₀,true_and]
    constructor
    · rintro rfl
      exact ⟨rfl,plus⟩
    · rintro ⟨rfl,hsg⟩
      exact Prod.ext rfl (hsg.trans plus.symm)
  · have eq := weight x
    simp only [hx,ite_false] at eq
    have empty : tails x=∅ := Finset.card_eq_zero.mp (show (tails x).card=0 by exact_mod_cast eq)
    simp [empty,hx]

/-- A failing fixed core has no accepted native report or residual choice tape.
This excludes every positive and negative return without a cancellation argument. -/
theorem fixed_native_absent {w order privateWires : ℕ} (c : ReportCell l) (D : Directory)
    (g : Fin privateWires → Bool) (boundary : List Bool) (bs : List Bundle) (unsigned : D.SignFree)
    (absent : ∀ t, D.guardedObservations (lookup (List.ofFn g++boundary++t))=none)
    (positiveWord : 0<w) (profile : D.ProfileWidths)
    (clock : ∀ x : Fin c.tailWidth → Bool,
      Copied.FitsClock (appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs))
        w order privateWires (boundary++List.ofFn x)) :
    let result := appendRows D (supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs)
    ∀ (x : Fin c.tailWidth → Bool) (t : List Bool) (sg : Bool),
      ¬ Copied.Accepted result w order g (boundary++List.ofFn x) t sg := by
  let pre := List.ofFn g++boundary
  let extra := supplements (privateWires+boundary.length+l.gadgets*l.countWidth) bs
  let result := appendRows D extra
  dsimp only
  intro x t sg accepted
  let row := c.withTape (lookup (List.ofFn x)) 0
  have bits : row.bits=List.ofFn x := c.finiteTape_bits x
  have plen : pre.length=privateWires+boundary.length := by simp [pre]
  have weight := checked_report_absent row D pre bs unsigned (absent row.bits)
  dsimp only at weight
  rw [plen,bits,List.append_assoc] at weight
  have sign : result.SignFree := unsigned
  let T := Compact.assignmentTails result [] (List.ofFn g) (boundary++List.ofFn x)
  have size : (T.card : ℤ)=0 := (unsigned_card result sign [] (List.ofFn g) (boundary++List.ofFn x)).trans weight
  have empty := Finset.card_eq_zero.mp (show T.card=0 by exact_mod_cast size)
  have mem : (t,sg) ∈ T := (Compact.typed_native_assignment result _ _ positiveWord
    (append_profile profile extra (supplements_wiring _ _)) (clock x) g t sg).mp accepted
  rw [empty] at mem
  exact Finset.notMem_empty _ mem

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGuardedOwnerCongr

/-! # Guard evaluation is independent of unused public owner rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Crossing CellSparse BankBoxOrdinal
open scoped Classical

variable {V : Type} {ns : ℕ} (row : V ↪ Fin ns) (owner owner' : Fin ns → ℕ)
    (same : ∀ v, owner (row v) = owner' (row v))

include same in
/-- Reading a physical owner table in row order selects the same site list
whenever its entries at occupied indices agree. -/
theorem sites_congr_occupied (c : ℕ) : sites row owner c = sites row owner' c := by
  unfold sites
  generalize List.finRange ns = indices
  induction indices with
  | nil => rfl
  | cons i is ih =>
    cases hi : Function.partialInv row i with
    | none =>
      by_cases h : owner i = c <;> by_cases h' : owner' i = c <;> simp [h,h',hi,ih]
    | some v =>
      have live : row v = i := (row.injective.isPartialInv v i).mp hi
      have eqn : owner i = owner' i := live ▸ same v
      by_cases h : owner' i = c <;> simp [eqn,h,hi,ih]

include same in
/-- The stable prefix of boxes counts only occupied slots preceding the
selected site and therefore has the same absolute directory ordinal. -/
theorem firstBox_congr_occupied (state : V → Site) (v : V) :
    firstBox row owner state v = firstBox row owner' state v := by
  unfold firstBox base
  apply Finset.sum_congr rfl
  intro i _
  cases hi : Function.partialInv row i with
  | none => simp [slots,hi]
  | some u =>
    have live : row u = i := (row.injective.isPartialInv u i).mp hi
    rw [←live,same u,same v]

variable {D ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : N.Site → Site)

/-- The whole compiled cell directory is unchanged on varying owner bits
outside the physical site's image. All merged box references remain correct. -/
theorem directory_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports : List (List ℕ)) :
    directory owner N cell siteID edgeID portID state c reports =
      directory owner' N cell siteID edgeID portID state c reports := by
  unfold directory
  rw [sites_congr_occupied siteID owner owner' agree,funext (firstBox_congr_occupied siteID owner owner' agree state)]

/-- The private record guard reads the compiled box and record sections;
changing the later subtotal address vectors leaves its observations equal. -/
theorem guardedObservations_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (c : ℕ) (reports reports' : List (List ℕ)) (bank : ℕ → Bool) :
    (directory owner N cell siteID edgeID portID state c reports).guardedObservations bank =
      (directory owner' N cell siteID edgeID portID state c reports').guardedObservations bank := by
  rw [directory_congr_occupied N cell siteID edgeID portID state owner owner' agree c reports]
  rfl

end Packing.Inherited.FinalCell

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited Diagonal.CellEntries CellSparse
open scoped Classical

variable {D C ns ne np n d blocks b h K s : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np) (state : Site.Programs N)
    (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)

/-- The joint raw-bank guard on each real cell can be frozen at the true
owner of each occupied vertex; all unused owner rows and all later tally
address vectors are immaterial to this exact Boolean path predicate. -/
theorem guardedCores_congr_occupied (owner owner' : Fin ns → ℕ) (agree : ∀ v, owner (siteID v) = owner' (siteID v))
    (reports reports' : Fin C → List (List ℕ)) (q : Routed (b:=b) (s:=s) owners)
    (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool) :
    GuardedCores N cell siteID edgeID portID state owners slot ports owner reports q raw ↔
      GuardedCores N cell siteID edgeID portID state owners slot ports owner' reports' q raw := by
  unfold GuardedCores
  apply and_congr_right
  intro _
  apply forall_congr'
  intro c
  rw [FinalCell.guardedObservations_congr_occupied N (fun v => (cell v).val) siteID edgeID portID
    (fun v => (state v).program) owner owner' agree c.val (reports c) (reports' c)]

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
