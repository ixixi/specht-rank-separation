module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0130
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0052
public import OAI.Computability.BorderVNP.PlaneProof.S0062
public import OAI.Computability.VPVNP.RAMTapeWord
public import Mathlib.Data.Nat.Size

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementImage

/-! # Running counts and output slots in the private placement pass -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

/-- Concrete frame words needed to initialize the placement registers. -/
structure Layout.Fields (l : Layout) (before : ℕ → ℕ) : Prop where
  /-- Placement pointer, number of original sites, and description width. -/
  raw : before (l.frame+64) = l.raw ∧ before (l.frame+66) = l.entries ∧ before (l.frame+69) = l.desc
  /-- Incidence pointer, cell count, and cable count. -/
  geometry : before (l.frame+87) = l.incidence ∧ before (l.frame+11) = l.cells ∧ before (l.frame+7) = l.cables
  /-- The task-control subdirectory stores the reserved tail capacity at offset eight. -/
  gap : before (before (l.frame+92)+8) = l.gap

/-- Word fit and separation of the three addressed arrays. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame fields fit their physical addresses. -/
  frame : l.frame+92 < 2^w
  /-- The tail-capacity word in the secondary control directory is addressable. -/
  control : before (l.frame+92)+8 < 2^w
  /-- The initialized scratch pointer fits even when its array is empty. -/
  base : l.scratch < 2^w
  /-- Both count arrays fit, including the last scratch cell. -/
  counts : l.scratch+l.cells ≤ 2^w
  /-- Every two-word raw placement record is addressable. -/
  raw : l.raw+2*l.entries ≤ 2^w
  /-- Placements are outside both consecutive count arrays. -/
  apart : l.scratch+l.cells ≤ l.raw ∨ l.raw+2*l.entries ≤ l.supplied
  /-- Each genuine record names a final cell. -/
  owners : ∀ i < l.entries, l.owner before i < l.cells
  /-- The two values stored for this record are representable machine words. -/
  values : ∀ i < l.entries, let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    before (l.supplied+c)+l.gap+n < 2^w ∧ n+l.desc < 2^w

/-- Exact partial output, running count for every cell, and every untouched word. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Every counter is the total width of the already visited descriptions for that cell. -/
  counters : ∀ c < l.cells, mem (l.scratch+c) = prefixCounts (l.owner before) l.desc i c
  /-- Completed slots follow the supplied inputs and the reserved report-tail capacity for each cell. -/
  slots : ∀ j < i, let c := l.owner before j
    mem (l.raw+2*j+1) = before (l.supplied+c)+l.gap+prefixCounts (l.owner before) l.desc j c
  /-- The entire complement of the counters and populated slot words is preserved. -/
  outside : ∀ x, (∀ j < i, x ≠ l.raw+2*j+1) → (x < l.scratch ∨ l.scratch+l.cells ≤ x) → mem x = before x

private theorem apart (l : Layout) {w : ℕ} {before : ℕ → ℕ} (fit : l.Fits w before)
    {x : ℕ} (lo : l.raw ≤ x) (hi : x < l.raw+2*l.entries) :
    x < l.supplied ∨ l.scratch+l.cells ≤ x := by rcases fit.apart with h|h <;> omega

/-- The first word of each record retains its original destination cell. -/
theorem Layout.Image.owner_eq {l : Layout} {before mem : ℕ → ℕ} {i j w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hj : j < l.entries) :
    mem (l.raw+2*j) = l.owner before j := by
  apply image.outside _ (fun k _ => by omega)
  have := apart l fit (x := l.raw+2*j) (by omega) (by omega)
  dsimp only [Layout.scratch] at *
  omega

/-- The supplied-count array survives all writes by the placement pass. -/
theorem Layout.Image.supplied_eq {l : Layout} {before mem : ℕ → ℕ} {i w c : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i ≤ l.entries) (hc : c < l.cells) :
    mem (l.supplied+c) = before (l.supplied+c) := by
  apply image.outside
  · intro j hj
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  · left; dsimp only [Layout.scratch]; omega

private theorem prefix_next (owner : ℕ → ℕ) (desc i c : ℕ) :
    prefixCounts owner desc (i+1) c = prefixCounts owner desc i c + if owner i=c then desc else 0 :=
  Finset.sum_range_succ ..

/-- The two stores extend the exact placement image by one original site. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {i w : ℕ}
    (image : l.Image before i mem) (fit : l.Fits w before) (hi : i < l.entries) :
    let c := l.owner before i
    let n := prefixCounts (l.owner before) l.desc i c
    l.Image before (i+1) (Function.update (Function.update mem (l.raw+2*i+1)
      (before (l.supplied+c)+l.gap+n)) (l.scratch+c) (n+l.desc)) := by
  intro c n
  have hc : c < l.cells := fit.owners i hi
  have sep {j b : ℕ} (hj : j < l.entries) (hb : b < l.cells) : l.raw+2*j+1 ≠ l.scratch+b := by
    have := apart l fit (x := l.raw+2*j+1) (by omega) (by omega)
    dsimp only [Layout.scratch] at *
    omega
  constructor
  · intro b hb
    rw [prefix_next]
    by_cases eq : c=b
    · subst b
      rw [Function.update_self,ite_eq_left (show l.owner before i = c from rfl)]
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega : l.scratch+b ≠ l.scratch+c),
        Function.update_of_ne (sep hi hb).symm,image.counters b hb]
      exact (Nat.add_zero _).symm
  · intro j hj
    rw [Function.update_of_ne (sep (by omega : j < l.entries) hc)]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj|rfl
    · rw [Function.update_of_ne (by omega : l.raw+2*j+1 ≠ l.raw+2*i+1)]
      exact image.slots j hj
    · exact Function.update_self ..
  · intro x notSlot notCounter
    rw [Function.update_of_ne (by omega : x ≠ l.scratch+c),Function.update_of_ne (notSlot i i.lt_succ_self)]
    exact image.outside x (fun j hj => notSlot j (hj.trans i.lt_succ_self)) notCounter

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableIntervalKernel

/-! # The seven-word transmission scan on the physical instruction table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private theorem width_increment_fits {w i : ℕ} {l : TableLayout} {row : ℕ → TableRow}
    (fit : l.RowsFit w row) (hi : i < l.count) (hn : (row i).first ≠ (row i).second) :
    l.pairWidth row i (l.pairKey (row i).first (row i).second) + (row i).width < 2^w := by
  have h := (l.pairWidth_le_sum row (i := i+1) hi (l.pairKey (row i).first (row i).second)).trans_lt fit.widths
  simpa [TableLayout.pairWidth, Finset.sum_range_succ, hn] using h

set_option maxHeartbeats 2000000 in
/-- The actual record kernel saves the previous pair width in the ordinal array and
increments the indicated pair. All arithmetic is certified from the allocated intervals
and the global width bound, including the carry check on a nonlocal interval. -/
theorem run_tabulateInterval {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before) (i : ℕ) (hi : i < l.count)
    (s : Bank w) (m : Memory w) (hreg : l.ready (.ofWords s m)) (h13 : (s 13).val = i)
    (image : l.IntervalImage row before i (readings m)) :
    BoundedRun pub macros tabulateInterval s m tabulateInterval.slots (fun z =>
      l.ready z ∧ z.reg 13 = i+1 ∧ z.mem = l.storeRecord (row i) i (readings m)) := by
  let z := NatState.ofWords s m
  have h0 : z.reg 0 = 0 := hreg 0 (by decide)
  have h1 : z.reg 1 = 1 := hreg 1 (by decide)
  have h2 : z.reg 2 = 2 := hreg 2 (by decide)
  have h3 : z.reg 3 = l.teams := hreg 3 (by decide)
  have h6 : z.reg 6 = l.records := hreg 6 (by decide)
  have h8 : z.reg 8 = l.widths := hreg 8 (by decide)
  have h11 : z.reg 11 = l.ordinals := hreg 11 (by decide)
  have h12 : z.reg 12 = 7 := hreg 12 (by decide)
  have h13' : z.reg 13 = i := h13
  have hm := image.recordsMatch al initial i hi
  dsimp only at hm
  obtain ⟨hk,hx,hy,hw⟩ := hm
  change z.mem (7*i+l.records) = (row i).kind at hk
  change z.mem (7*i+l.records+1) = (row i).first at hx
  change z.mem (7*i+l.records+2) = (row i).second at hy
  change z.mem (7*i+l.records+3) = (row i).width at hw
  have hmul : i*7 = 7*i := Nat.mul_comm _ _
  have hr2 : 7*i+l.records+1+1 = 7*i+l.records+2 := by omega
  have hr3 : 7*i+l.records+2+1 = 7*i+l.records+3 := by omega
  obtain ⟨hkind,hfirst,hsecond⟩ := fit.labels i hi
  have headroom := al.address (l.contains_record (q := 3) hi (by decide))
  have ordinalroom := al.address (l.contains_offset (a := .ordinals) hi)
  change l.ordinals+i < 2^w at ordinalroom
  have incroom : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.countFits
  have pairroom := al.address (l.contains_offset (a := .widths) (l.pairKey_lt hfirst hsecond))
  let key := l.pairKey (row i).first (row i).second
  have widthroom (hn : (row i).first ≠ (row i).second) : z.mem (l.widths+key)+(row i).width < 2^w := by
    rw [show z.mem (l.widths+key) = _ from image.widths key (l.pairKey_lt hfirst hsecond)]
    exact width_increment_fits fit hi hn
  have calcIndex : (min (row i).first (row i).second)*l.teams+max (row i).first (row i).second+l.widths =
      l.widths+key := Nat.add_comm _ _
  have safe : tabulateInterval.fixedSafe w (readings pub) z := by
    by_cases eq : (row i).first = (row i).second
    · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedSafe,
        Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
        h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,eq]
      omega
    · have hwfit := widthroom eq
      by_cases ord : (row i).first < (row i).second
      · have hidx := calcIndex
        simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
      · have hidx := calcIndex
        simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
        simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
          Code.fixedSafe, Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
          h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,hkind,hfirst,hsecond,eq,ord,hidx]
        change l.widths+key < 2^w at pairroom
        omega
  apply (tabulateInterval.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨TableLayout.ready_fixed hreg (c := tabulateInterval) (by decide) _, ?_⟩
  change (tabulateInterval.fixedEval (readings pub) z).reg 13 = i+1 ∧
    (tabulateInterval.fixedEval (readings pub) z).mem = l.storeRecord (row i) i z.mem
  by_cases eq : (row i).first = (row i).second
  · simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, Code.fixedEval,
      Code.evalNat, addressOp, h0,h1,h2,h3,h6,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hkind,hsecond,
      eq, TableLayout.storeRecord]
  · by_cases ord : (row i).first < (row i).second
    · have hidx := calcIndex
      simp only [min_eq_left ord.le, max_eq_right ord.le] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]
    · have hidx := calcIndex
      simp only [min_eq_right (le_of_not_gt ord), max_eq_left (le_of_not_gt ord)] at hidx
      simp (config := { decide := true }) [tabulateInterval, Code.block, requireLt, orderPair, pairAddress,
        Code.fixedEval, Code.evalNat, addressOp, h1,h2,h3,h6,h8,h11,h12,h13',hmul,hr2,hr3,hk,hx,hy,hw,
        hkind,hfirst,hsecond,eq,ord,hidx, TableLayout.storeRecord,key]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableClear

/-! # Clearing the upper and lower triangles of the pair-width table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Overwrite the first `n` words of the given interval with zero. -/
def zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a < base+n then 0 else mem a

/-- One native zero store extends the cleared prefix by precisely one word. -/
theorem extend_zeroPrefix (base n : ℕ) (mem : ℕ → ℕ) :
    Function.update (zeroPrefix base n mem) (base+n) 0 = zeroPrefix base (n+1) mem := by
  funext a
  by_cases h : a = base+n
  · simp [h,zeroPrefix]
  · rw [Function.update_of_ne h]
    have he : (base ≤ a ∧ a < base+n) ↔ (base ≤ a ∧ a < base+(n+1)) := by omega
    simp only [zeroPrefix, he]

/-- The entire square pair-width array is zeroed by native word stores. Every
other shared-memory address, including all record and frame words, is preserved. -/
theorem run_clearPairWidths {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (al : l.Allocated w) (s : Bank w) (m : Memory w)
    (ready : l.ready (.ofWords s m)) :
    BoundedRun pub macros clearPairWidths s m (4*l.teams^2+2)
      (fun z => l.ready z ∧ z.mem = zeroPrefix l.widths (l.teams^2) (readings m)) := by
  let b := Code.block [.binary .add 14 8 13, .store 14 0, .binary .add 13 13 1]
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ z.mem = zeroPrefix l.widths i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 4 = l.teams^2 :=
    ⟨h.2.1, (h.1 4 (by decide)).trans (pow_two _).symm⟩
  have step (i : ℕ) (hi : i < l.teams^2) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1 0 (by decide)
    have h1 : z.reg 1 = 1 := h.1 1 (by decide)
    have h8 : z.reg 8 = l.widths := h.1 8 (by decide)
    have h13 : z.reg 13 = i := h.2.1
    have fit : l.widths+i < 2^w := al.address (l.contains_offset (a := .widths) hi)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi al.square
    have hs : b.fixedSafe w (readings pub) z := by
      simp (config := { decide := true }) [b, Code.block, Code.fixedSafe, Code.fixedEval,
        Code.safeReadOnly, Code.evalNat, addressOpFits, h1,h8,h13,fit,inc]
    apply (b.runFixed pub macros u mu hs).mono (by decide)
    rintro y rfl
    refine ⟨TableLayout.ready_fixed h.1 (c := b) (by decide) _, ?_, ?_⟩
    · change (b.fixedEval (readings pub) z).reg 13 = i+1
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h13,h1]
    · change (b.fixedEval (readings pub) z).mem = _
      simp (config := { decide := true }) [b, Code.block, Code.fixedEval, Code.evalNat, addressOp,h8,h13,h0]
      rw [show z.mem = _ from h.2.2, extend_zeroPrefix]
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 4 b) (t := (l.teams^2-0)*(3+1)+1) (Q := P (l.teams^2))
    (fun u mu hu => run_counted_loop pub macros 13 4 b (l.teams^2) 3 P regs step 0 (Nat.zero_le _) u mu (by
      rw [hu]
      refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, ?_⟩
      · simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]
      · funext a
        simp [zeroPrefix, Code.fixedEval, NatState.ofWords]))
  exact run.mono (by change 1+(l.teams^2-0)*(3+1)+1 ≤ _; omega) fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALengthCode

/-! # Native row and coordinate checks for cube length declarations

Frame word 63 points to six secondary words, in order: the computed and declared
row-array bases, the number of entries, the column-total base, the number of
coordinates, and the declared coordinate. The two read-only scans use registers
56 through 63. All arithmetic is unsigned word arithmetic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM

/-- Layout read from the six words of the secondary header. -/
structure Layout where
  /-- Base of the row entries recomputed from the selectors. -/
  actual : ℕ
  /-- Base of the claimed row entries. -/
  claimed : ℕ
  /-- Number of row entries compared by this team. -/
  entries : ℕ
  /-- Base of the directional width totals. -/
  totals : ℕ
  /-- Number of coordinate directions. -/
  coordinates : ℕ
  /-- Raw decoded coordinate claim, prior to checking its range. -/
  chosen : ℕ

/-- Read the secondary header through the addressed primary frame. -/
def layout (pub : Arg → ℕ) (mem : ℕ → ℕ) : Layout :=
  let h := frameField pub mem 63
  ⟨mem (h+0), mem (h+1), mem (h+2), mem (h+3), mem (h+4), mem (h+5)⟩

/-- All physical header and array addresses used by the two scans fit the word width. -/
structure Fits (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Address of the primary pointer. -/
  primary : pub 0 + 63 < 2^w
  /-- Address of the last secondary word. -/
  header : frameField pub mem 63 + 5 < 2^w
  /-- Exclusive end of the computed row array. -/
  actual : (layout pub mem).actual + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the declaration array. -/
  claimed : (layout pub mem).claimed + (layout pub mem).entries ≤ 2^w
  /-- Exclusive end of the column array. -/
  totals : (layout pub mem).totals + (layout pub mem).coordinates ≤ 2^w

/-- Read a secondary header field. The two scratch registers carry real addresses. -/
def field (dst : Reg) (offset : Word 8) : Code := .block [
  readFrame 62 62 63 63, .constant 63 offset, .binary .add 62 62 63, .load dst 62]

/-- Registers loaded at the start of the row-equality scan. -/
def rowSetup : Code := .block [field 58 0, field 59 1, field 57 2,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Compare the two addressed entries and advance one position. -/
def rowBody : Code := .block [
  .binary .add 62 58 56, .load 62 62, .binary .add 63 59 56, .load 63 63,
  requireEq 62 63, .binary .add 56 56 60]

/-- Reject any difference in the computed and declared contiguous row entries. -/
def rows : Code := .seq rowSetup (.whileLt 56 57 rowBody)

/-- Read the base of the totals, the number of coordinates and the raw coordinate claim. -/
def minSetup : Code := .block [field 58 3, field 57 4, field 59 5,
  .constant 56 0, .constant 60 1, .constant 61 0]

/-- Load the candidate's width once after the range check. -/
def pivot : Code := .block [.binary .add 62 58 59, .load 61 62]

/-- The comparison at one coordinate, using a strict test only before the claimed index. -/
def minGuard : Code := .ifLt 56 59 (requireLt 61 62) (.ifLt 62 61 .reject .nop)

/-- Test strict minimality against all earlier indices and weak minimality against
the declared coordinate and later indices. -/
def minBody : Code := .block [
  .binary .add 62 58 56, .load 62 62,
  minGuard, .binary .add 56 56 60]

/-- Native coordinate verifier. An out-of-range claim rejects before the pivot load. -/
def minimum : Code := .seq minSetup
  (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject)

/-- Full row and coordinate test. Neither scan writes to memory. -/
def check : Code := .seq rows minimum

/-- The computed and declared row entries agree at every addressed position. -/
def RowsAgree (l : Layout) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.entries, mem (l.actual+i) = mem (l.claimed+i)

/-- The claim is in range and the width at every earlier position is strictly larger. -/
def Least (l : Layout) (mem : ℕ → ℕ) : Prop :=
  l.chosen < l.coordinates ∧ ∀ j < l.coordinates,
    if j < l.chosen then mem (l.totals+l.chosen) < mem (l.totals+j)
    else mem (l.totals+l.chosen) ≤ mem (l.totals+j)

/-- The native comparison rule picks precisely the manuscript's first minimizer. -/
theorem least_iff_first {n : ℕ} (l : Layout) (mem : ℕ → ℕ)
    (size : l.coordinates = n+1) :
    Least l mem ↔ l.chosen = (Cube.firstMinimum (fun i : Fin (n+1) => mem (l.totals+i.val))).val := by
  let widths (i : Fin (n+1)) := mem (l.totals+i.val)
  constructor
  · rintro ⟨valid,checkWidth⟩
    let i : Fin (n+1) := ⟨l.chosen, size ▸ valid⟩
    have he : Cube.firstMinimum widths = i := (Cube.firstMinimum_eq_iff_scan widths i).mpr
      ⟨fun j hj => by simpa [widths,i,show j.val < l.chosen from hj] using checkWidth j (by rw [size]; exact j.isLt),
       fun j hj => by simpa [widths,i,show ¬ j.val < l.chosen from hj.not_gt] using checkWidth j (by rw [size]; exact j.isLt)⟩
    exact (congrArg Fin.val he).symm
  · intro he
    let i := Cube.firstMinimum widths
    have hi : l.chosen = i.val := he
    refine ⟨by rw [size,hi]; exact i.isLt, ?_⟩
    intro j hj
    let k : Fin (n+1) := ⟨j,size ▸ hj⟩
    obtain ⟨le,first⟩ := (Cube.firstMinimum_eq_iff widths i).mp rfl
    rw [hi]
    split
    · exact lt_of_not_ge fun bad => (show k < i from ‹j < i.val›).not_ge (first k bad)
    · exact le k

/-- Caller-visible data preserved by both scans. -/
def Kept (regs : Reg → ℕ) (mem : ℕ → ℕ) (z : NatState) : Prop :=
  z.mem = mem ∧ ∀ i : Reg, i.val < 56 → z.reg i = regs i

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketLoop

/-! # Running a native counting-sort pass over its actual finite input bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Start the actual loop index at zero; the pass body advances it by one. -/
def forEach (idx limit : Reg) (step : Code) : Code :=
  (Code.constant idx 0).seq (.whileLt idx limit step)

/-- Execute a complete bounded native pass with a common constant row charge. -/
theorem forEach_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (idx limit : Reg) (step : Code) (n ticks : ℕ) (I : ℕ → NatState → Prop)
    (s : Bank w) (m : Memory w)
    (init : I 0 ((Code.constant idx 0).fixedEval (readings pub) (.ofWords s m)))
    (fields : ∀ i z, I i z → z.reg idx = i ∧ z.reg limit = n)
    (advance : ∀ i : Fin n, ∀ t : Bank w, ∀ mt : Memory w, I i.val (.ofWords t mt) →
      BoundedRun pub macros step t mt ticks (I (i.val+1))) :
    BoundedRun pub macros (forEach idx limit step) s m (2+n*(ticks+1)) (I n) := by
  have zero := (Code.constant idx 0).runFixed pub macros s m (by
    simp [Code.fixedSafe,Code.safeReadOnly])
  obtain ⟨es,t,mt,first,hcost,eq⟩ := zero
  obtain ⟨fs,u,mu,rest,done,sc⟩ := Transmission.loop_runs idx limit step n (fun _ => ticks)
    (fun i t mt => I i (.ofWords t mt)) (fun i t mt => fields i (.ofWords t mt))
    (fun i hi t mt h => by obtain ⟨fs,u,mu,hr,ht,hp⟩ := advance ⟨i,hi⟩ t mt h; exact ⟨fs,u,mu,hr,hp,ht⟩)
    0 (Nat.zero_le _) t mt (eq ▸ init)
  refine ⟨es++fs,u,mu,.seq first rest,?_,done⟩
  change traceCost es ≤ 1 at hcost
  rw [Transmission.cost_append]
  simp only [Nat.Ico_zero_eq_range,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id] at sc
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketPrefixSteps

/-! # Native histogram and prefix-scan instructions for sparse interval rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The count field in the header is one word after the start field. -/
def Layout.countAddr (l : Layout) (c : ℕ) := l.pairs + (c+c) + 1

/-- The first word of a cell header holds its exclusive prefix. -/
def Layout.startAddr (l : Layout) (c : ℕ) := l.pairs + (c+c)

/-- All caller-visible register values and all memory outside the two writable arrays survive. -/
structure Layout.Preserved (l : Layout) (before z : NatState) : Prop where
  ready : l.Ready z
  root : z.reg 0 = before.reg 0
  frame : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
    (a < l.cursors ∨ l.cursors+l.cells ≤ a) → z.mem a = before.mem a

/-- Postcondition after counting and exclusive prefixing, before stable scatter. -/
structure Layout.PrefixReady (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (before z : NatState) : Prop extends l.Preserved before z where
  counts : ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c
  starts : ∀ c : Fin l.cells, z.mem (l.startAddr c.val) = start tag c.val
  cursors : ∀ c : Fin l.cells, z.mem (l.cursors+c.val) = start tag c.val

/-- One cell's histogram entry is zeroed before the input scan. -/
def clearStep : Code := .block [
  .constant 11 1, .constant 12 0, .binary .add 13 10 10, .binary .add 13 5 13,
  .binary .add 13 13 11, .store 13 12, .binary .add 10 10 11]

/-- Read the cell from a four-word row and increment the selected histogram word. -/
def countStep : Code := .block [
  .constant 11 1, .constant 12 4, .binary .mul 13 12 10, .binary .add 13 2 13, .load 14 13,
  .binary .add 13 14 14, .binary .add 13 5 13, .binary .add 13 13 11, .load 14 13,
  .binary .add 14 14 11, .store 13 14, .binary .add 10 10 11]

/-- Install the exclusive prefix in the header and cursor, then add this cell's count. -/
def scanStep : Code := .block [
  .constant 11 1, .binary .add 12 10 10, .binary .add 12 5 12, .binary .add 13 12 11,
  .load 13 13, .store 12 15, .binary .add 14 7 10, .store 14 15,
  .binary .add 15 15 13, .binary .add 10 10 11]

private theorem ready_fixed (l : Layout) {z : NatState} (h : l.Ready z) (c : Code)
    (pub : Arg → ℕ) (keep : c.protects 8 = true) : l.Ready (c.fixedEval pub z) := by
  obtain ⟨h2,h3,h4,h5,h6,h7⟩ := h
  exact ⟨(c.fixedEval_protected pub z keep 2 (by decide)).trans h2,
    (c.fixedEval_protected pub z keep 3 (by decide)).trans h3,
    (c.fixedEval_protected pub z keep 4 (by decide)).trans h4,
    (c.fixedEval_protected pub z keep 5 (by decide)).trans h5,
    (c.fixedEval_protected pub z keep 6 (by decide)).trans h6,
    (c.fixedEval_protected pub z keep 7 (by decide)).trans h7⟩

/-- A protected fragment whose writes stay in the two working arrays preserves the caller. -/
theorem preserved_fixed {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (c : Code) (pub : Arg → ℕ) (keep : c.protects 8 = true)
    (unchanged : ∀ a, (a < l.pairs ∨ l.pairs+2*l.cells ≤ a) →
      (a < l.cursors ∨ l.cursors+l.cells ≤ a) → (c.fixedEval pub z).mem a = z.mem a) :
    l.Preserved before (c.fixedEval pub z) := by
  exact ⟨ready_fixed _ p.ready c pub keep, (c.fixedEval_protected pub z keep 0 (by decide)).trans p.root,
    fun a hp hc => (unchanged a hp hc).trans (p.frame a hp hc)⟩

/-- Clearing a cell executes within its straight-line slot bound, with exactly one memory write. -/
theorem clearStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (c : Fin l.cells)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val) :
    BoundedRun pub mac clearStep s m clearStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr c.val) 0) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have bounds := fit.pairEnd
  have cap := fit.cellCount
  have hi := c.isLt
  have safe : clearStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, idx]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (clearStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (clearStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr c.val) 0 := by
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr c.val by unfold Layout.countAddr; omega)]
  · change (clearStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [clearStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- A prefix cursor cannot exceed the total number of input records. -/
theorem prior_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) (i : ℕ) (c : Fin cells) :
    prior tag i c ≤ n := by
  simpa only [prior, Crossing.Profile.prefixCount, Fintype.card_fin] using ((Crossing.Profile.positions tag c).filter (fun j => j.val < i)).card_le_univ

/-- Each input step increments its cell in place, preserving the source quadruples. -/
theorem countStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (i : Fin l.rows) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = i.val)
    (cell : readings m (l.quads+4*i.val) = (tag i).val)
    (seen : readings m (l.countAddr (tag i).val) = prior tag i.val (tag i)) :
    BoundedRun pub mac countStep s m countStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = i.val+1 ∧
      z.mem = Function.update (readings m) (l.countAddr (tag i).val) (prior tag i.val (tag i)+1)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = i.val at idx
  have quad : z.reg 2 = l.quads := p.ready.1
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  change z.mem (l.quads+4*i.val) = (tag i).val at cell
  change z.mem (l.pairs+((tag i).val+(tag i).val)+1) = _ at seen
  have bQ := fit.quadEnd
  have bP := fit.pairEnd
  have bR := fit.rowCount
  have bL := fit.literals
  have hi := i.isLt
  have hc := (tag i).isLt
  have lim := prior_le_rows tag (i.val+1) (tag i)
  rw [prior_step, ite_eq_left rfl] at lim
  have safe : countStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, quad, pair, idx, cell, seen]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (countStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (countStep.fixedEval (readings pub) z).mem =
      Function.update z.mem (l.countAddr (tag i).val) (prior tag i.val (tag i)+1) := by
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, quad, pair, idx, cell, seen, Layout.countAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp _ => ?_), ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.countAddr (tag i).val by unfold Layout.countAddr; omega)]
  · change (countStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [countStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]

/-- Every cell prefix is bounded by the total histogram. -/
theorem start_le_rows {n cells : ℕ} (tag : Fin n → Fin cells) {k : ℕ} (hk : k ≤ cells) :
    start tag k ≤ n := by
  apply le_trans (b := start tag cells) _ (le_of_eq (start_end tag))
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hk) (fun _ _ _ => Nat.zero_le _)

/-- A prefix step publishes both starting addresses and advances the accumulator. -/
theorem scanStep_run {l : Layout} {w : ℕ} (fit : l.Fits w) (tag : Fin l.rows → Fin l.cells)
    (c : Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (p : l.Preserved before (.ofWords s m)) (idx : (s 10).val = c.val)
    (acc : (s 15).val = start tag c.val) (seen : readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac scanStep s m scanStep.slots (fun z =>
      l.Preserved before z ∧ z.reg 10 = c.val+1 ∧ z.reg 15 = start tag (c.val+1) ∧
      z.mem = Function.update (Function.update (readings m) (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val)) := by
  let z := NatState.ofWords s m
  change z.reg 10 = c.val at idx
  change z.reg 15 = start tag c.val at acc
  have pair : z.reg 5 = l.pairs := p.ready.2.2.2.1
  have curs : z.reg 7 = l.cursors := p.ready.2.2.2.2.2
  change z.mem (l.pairs+(c.val+c.val)+1) = _ at seen
  have bP := fit.pairEnd
  have bC := fit.cursorEnd
  have bN := fit.cellCount
  have bR := fit.rowCount
  have hi := c.isLt
  have sumFits := start_le_rows tag (k := c.val+1) c.isLt
  rw [start_step tag c] at sumFits
  have safe : scanStep.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, pair, curs, idx, seen, acc]
    have nz : w ≠ 0 := fun h => by have := fit.literals; simp [h] at this
    omega
  apply (scanStep.runFixed pub mac s m safe).mono le_rfl
  rintro u rfl
  have mem : (scanStep.fixedEval (readings pub) z).mem =
      Function.update (Function.update z.mem (l.startAddr c.val) (start tag c.val))
        (l.cursors+c.val) (start tag c.val) := by
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, curs, idx, acc, Layout.startAddr]
  refine ⟨preserved_fixed p _ _ (by decide) (fun a hp hcur => ?_), ?_, ?_, mem⟩
  · rw [mem, Function.update_of_ne (show a ≠ l.cursors+c.val by omega),
      Function.update_of_ne (show a ≠ l.startAddr c.val by unfold Layout.startAddr; omega)]
  · change (scanStep.fixedEval (readings pub) z).reg 10 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat, addressOp, idx]
  · change (scanStep.fixedEval (readings pub) z).reg 15 = _
    simp (config := {decide := true}) [scanStep, Code.block, Code.fixedEval, Code.evalNat,
      addressOp, pair, idx, seen, acc, start_step tag c]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellBanks

/-! # Assigning physical receiving banks to the chosen cell owners

The label digit in the declared coordinate selects the greedy group owner.
The native loop writes both this team number and the address of the cell's
fixed-stride scratch bank to the two-word table in frame position 72.
Only the addresses of the banks are constructed. Unused space in the
reserved stride is never traversed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

/-- Layout of cell labels, team assignments and destination bank directory. -/
structure Layout where
  /-- Primary scratch frame. -/
  frame : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Coordinate alphabet size. -/
  groups : ℕ
  /-- Base of the cell label codes. -/
  labels : ℕ
  /-- Base of the greedy owner word for each group. -/
  owners : ℕ
  /-- Output table of pairs of words. -/
  dest : ℕ
  /-- Base of the receiving bank arena. -/
  bankStart : ℕ
  /-- Fixed address stride between two consecutive cell banks. -/
  stride : ℕ
  /-- Base of the powers of the coordinate alphabet. -/
  powers : ℕ
  /-- Cube control block holding the chosen coordinate. -/
  header : ℕ
  /-- Shared address controls for the cell bank and task directories. -/
  controls : ℕ
  /-- Publicly declared coordinate index. -/
  axis : ℕ
  /-- The positional factor used to decode this coordinate. -/
  place : ℕ

/-- The actual values and pointers read from the previously constructed memory. -/
def Layout.Fields (l : Layout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+11)=l.cells ∧ mem (l.frame+74)=l.groups ∧ mem (l.frame+48)=l.labels ∧
  mem (l.frame+77)=l.owners ∧ mem (l.frame+72)=l.dest ∧ mem (l.frame+62)=l.powers ∧
  mem (l.frame+63)=l.header ∧ mem (l.frame+92)=l.controls ∧ mem (l.header+5)=l.axis ∧
  mem (l.powers+l.axis)=l.place ∧ mem (l.controls+9)=l.bankStart ∧ mem (l.controls+10)=l.stride

/-- Numeric bounds ensure every addressed word and every intermediate product fits. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  /-- Nonempty group alphabet. -/
  positive : 0 < l.groups
  /-- Nonzero place value. -/
  divisor : 0 < l.place
  /-- All fixed frame offsets and immediate constants fit. -/
  frameRoom : l.frame+93 < 2^w
  /-- The declared coordinate word is accessible. -/
  headerRoom : l.header+5 < 2^w
  /-- Its precomputed positional divisor is accessible. -/
  powerRoom : l.powers+l.axis < 2^w
  /-- Both bank controls are accessible. -/
  controlRoom : l.controls+10 < 2^w
  /-- All labels are accessible. -/
  labelRoom : l.labels+l.cells ≤ 2^w
  /-- All group owners are accessible. -/
  ownerRoom : l.owners+l.groups ≤ 2^w
  /-- The table has two words per cell and its end counter fits. -/
  tableRoom : l.dest+2*l.cells < 2^w
  /-- The entire physical cell-bank allocation fits. -/
  bankRoom : l.bankStart+l.cells*l.stride < 2^w
  /-- Writes cannot affect labels still to be processed. -/
  labelsOff : l.labels+l.cells ≤ l.dest ∨ l.dest+2*l.cells ≤ l.labels
  /-- Writes cannot affect the owner lookups. -/
  ownersOff : l.owners+l.groups ≤ l.dest ∨ l.dest+2*l.cells ≤ l.owners

/-- The group owning one cell, read as a base-alphabet digit of its actual label. -/
def Layout.group (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := (mem (l.labels+c)/l.place)%l.groups

/-- The owner's team word for one cell. -/
def Layout.owner (l : Layout) (mem : ℕ → ℕ) (c : ℕ) : ℕ := mem (l.owners+l.group mem c)

/-- Address of this cell's first supplied input word. -/
def Layout.bank (l : Layout) (c : ℕ) : ℕ := l.bankStart+c*l.stride

/-- Load all static and dynamically produced words before any directory writes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,
  readFrame 3 62 63 11,readFrame 4 62 63 74,readFrame 5 62 63 48,
  readFrame 6 62 63 77,readFrame 7 62 63 72,readFrame 17 62 63 92,
  .constant 18 9,.binary .add 17 17 18,.load 8 17,
  .binary .add 17 17 1,.load 9 17,
  readFrame 17 62 63 63,.constant 18 5,.binary .add 17 17 18,.load 18 17,
  readFrame 17 62 63 62,.binary .add 17 17 18,.load 10 17,
  requireLt 0 4,requireLt 0 10,.copy 11 0]

/-- Compute one group digit, fetch its true owner, and emit the two destination
words before advancing the cell cursor. -/
def step : Code := .block [
  .binary .add 13 5 11,.load 12 13,.binary .div 12 12 10,.binary .mod 12 12 4,
  .binary .add 13 6 12,.load 14 13,.binary .mul 15 11 2,.binary .add 15 7 15,
  .store 15 14,.binary .add 15 15 1,.binary .mul 16 11 9,.binary .add 16 8 16,
  .store 15 16,.binary .add 11 11 1]

/-- Complete native construction of the two-word cell receiving directory. -/
def install : Code := .seq setup (.whileLt 11 3 step)

/-- Exact output memory on the completed prefix, including all outside words. -/
def Layout.written (l : Layout) (orig : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => orig
  | i+1 => Function.update (Function.update (l.written orig i) (l.dest+2*i) (l.owner orig i))
      (l.dest+2*i+1) (l.bank i)

/-- Reads outside the output prefix still see the original word. -/
theorem Layout.written_outside (l : Layout) (orig : ℕ → ℕ) (i a : ℕ)
    (off : a < l.dest ∨ l.dest+2*i ≤ a) : l.written orig i a = orig a := by
  induction i with
  | zero => rfl
  | succ j ih =>
    rw [written, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact ih (by omega)

/-- Both physical words of every processed cell have the prescribed values. -/
theorem Layout.written_at (l : Layout) (orig : ℕ → ℕ) {i c : ℕ} (h : c < i) :
    l.written orig i (l.dest+2*c) = l.owner orig c ∧
      l.written orig i (l.dest+2*c+1) = l.bank c := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases he : c=i
    · subst c
      simp only [written, Function.update_self, Function.update_of_ne (by omega : l.dest+2*i ≠ l.dest+2*i+1)]
      exact ⟨trivial,trivial⟩
    · have hi : c < i := by omega
      simpa only [written, Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c ≠ l.dest+2*i),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i+1),
        Function.update_of_ne (by omega : l.dest+2*c+1 ≠ l.dest+2*i)] using ih hi

/-- Registers retained throughout the counted scan. -/
def Layout.Ready (l : Layout) (z : NatState) (i : ℕ) : Prop :=
  z.reg 0=0 ∧ z.reg 1=1 ∧ z.reg 2=2 ∧ z.reg 3=l.cells ∧ z.reg 4=l.groups ∧
  z.reg 5=l.labels ∧ z.reg 6=l.owners ∧ z.reg 7=l.dest ∧ z.reg 8=l.bankStart ∧
  z.reg 9=l.stride ∧ z.reg 10=l.place ∧ z.reg 11=i

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACubePowers

/-! # Installing the positional divisors for cube labels

For an alphabet of size d and a coordinates the fixed loop writes d^j in
position j of the table named by frame 62. The last multiplication also
fits because the full label count is d^a.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubePowers

open VPVNP.BurstRAM

/-- Read the public dimension, alphabet and destination; start at the zeroth power. -/
def setup : Code := .block [readFrame 30 62 63 59,readFrame 31 62 63 60,readFrame 32 62 63 62,
  .constant 33 0,.constant 34 1,.constant 35 1]

/-- Write one power and advance both the number and its position. -/
def step : Code := .block [.binary .add 36 32 33,.store 36 34,
  .binary .mul 34 34 30,.binary .add 33 33 35]

/-- Initialize every divisor used for decoding label coordinates. -/
def install : Code := .seq setup (.whileLt 33 31 step)

/-- The exact table after the first k consecutive powers have been stored. -/
def image (d base k : ℕ) (m : ℕ → ℕ) (a : ℕ) : ℕ :=
  if base ≤ a ∧ a-base < k then d^(a-base) else m a

private theorem image_succ (d base i : ℕ) (m : ℕ → ℕ) :
    Function.update (image d base i m) (base+i) (d^i) = image d base (i+1) m := by
  funext a
  by_cases e : a=base+i
  · subst a; simp [image]
  · rw [Function.update_of_ne e]
    unfold image
    split_ifs <;> first | rfl | omega

/-- On a real fitted primary frame the fixed program writes the entire base-d
power table, retains the outside words, and uses at most 16+5a ticks. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d a base : ℕ)
    (hd : readings m (readings pub 0+59)=d) (ha : readings m (readings pub 0+60)=a)
    (hb : readings m (readings pub 0+62)=base) (dpos : 1 ≤ d)
    (fr : readings pub 0+62 < 2^w) (room : base+a < 2^w) (count : d^a < 2^w) :
    BoundedRun pub mac install s m (16+5*a) (fun z ↦ z.mem=image d base a (readings m)) := by
  let I (i : ℕ) (z : NatState) :=
    z.reg 30=d ∧ z.reg 31=a ∧ z.reg 32=base ∧ z.reg 33=i ∧ z.reg 34=d^i ∧ z.reg 35=1 ∧
      z.mem=image d base i (readings m)
  have hw : 1 < 2^w := by omega
  have fs (k : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 62) :
      (readFrame k 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe _ _ _ _ _ (by omega)
  have start : BoundedRun pub mac setup s m setup.slots (I 0) := by
    apply (setup.runFixed pub mac s m ?_).mono le_rfl
    · rintro z rfl
      simp (config := {decide:=true}) [I,setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
        NatState.ofWords,hd,ha,hb]
      funext addr; simp [image]
    · simp (disch := decide) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,fs,hw]
  have body (i : ℕ) (hi : i<a) (t : Bank w) (mt : Memory w) (inv : I i (.ofWords t mt)) :
      BoundedRun pub mac step t mt step.slots (I (i+1)) := by
    let z := NatState.ofWords t mt
    change I i z at inv
    obtain ⟨r30,r31,r32,r33,r34,r35,mem⟩ := inv
    have powFit : d^i*d < 2^w := by
      rw [← pow_succ]
      exact (pow_le_pow_right₀ dpos hi).trans_lt count
    apply (step.runFixed pub mac t mt ?_).mono le_rfl
    · rintro z' rfl
      change I (i+1) (step.fixedEval _ z)
      simp (config := {decide:=true}) [I,step,Code.block,Code.fixedEval,Code.evalNat,addressOp,r30,
        r31,r32,r33,r34,r35,mem,pow_succ,image_succ]
    · change step.fixedSafe w _ z
      simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        Code.evalNat,addressOpFits,r30,r32,r33,r34,r35,powFit]
      omega
  have run := start.seq (fun t mt init ↦ run_counted_loop pub mac 33 31 step a step.slots I
    (fun _ _ hz ↦ ⟨hz.2.2.2.1,hz.2.1⟩) body 0 (Nat.zero_le _) t mt init)
  exact run.mono (by change 15+((a-0)*5+1) ≤ _; omega) fun _ h ↦ h.2.2.2.2.2.2

end RoutingISA.CubePowers

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAConstants

/-! # Installing a fixed finite table through ordinary word instructions

Fixed gadget tables may be larger than the instruction set's immediate
literals. Each entry is constructed one binary digit at a time and stored
at its consecutive allocated address. The code depends only on the fixed
finite table. Its instruction count is independent of the processor input,
team count and runtime word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Constants

open VPVNP VPVNP.BurstRAM

/-- Digits for a natural number, using its own minimal binary width. -/
def digits (x : ℕ) : List Bool := BurstRAM.wordBits (⟨x,Nat.lt_size_self x⟩ : Word x.size)

/-- Build one fixed value in register 58; register 57 holds one. -/
def literal : List Bool → Code
  | [] => .constant 58 0
  | b::bs => .seq (literal bs) (.seq (.binary .add 58 58 58)
      (if b then .binary .add 58 58 57 else .nop))

/-- Emit the indicated word, then advance the memory cursor. -/
def emitWord (x : ℕ) : Code :=
  .seq (literal (digits x)) (.seq (.store 56 58) (.binary .add 56 56 57))

/-- Statically linked word construction and consecutive stores. -/
def emitWords : List ℕ → Code
  | [] => .nop
  | x::xs => .seq (emitWord x) (emitWords xs)

/-- Set the output cursor from the real frame and install the table. -/
def atField (field : Word 8) (xs : List ℕ) : Code :=
  .block [readFrame 56 62 63 field,.constant 57 1,emitWords xs]

/-- The digits used to synthesize an entry decode to the prescribed natural. -/
theorem digits_value (x : ℕ) : TapeWord.value (digits x) = x := TapeWord.value_wordBits _

private theorem literal_eval (bits : List Bool) (pub : Arg → ℕ) (z : NatState) (one : z.reg 57 = 1) :
    (literal bits).fixedEval pub z =
      ⟨Function.update z.reg 58 (TapeWord.value bits),z.mem⟩ := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp (config := {decide:=true}) [literal, Code.fixedEval, Code.evalNat,
      ih, addressOp, TapeWord.value, one, Nat.two_mul, Nat.add_comm]

private theorem literal_safe (bits : List Bool) (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57=1) (room : TapeWord.value bits < 2^w) :
    (literal bits).fixedSafe w pub z := by
  induction bits with
  | nil => exact Nat.two_pow_pos w
  | cons b bs ih =>
    have tail : TapeWord.value bs < 2^w := by cases b <;> simp [TapeWord.value] at room <;> omega
    have head := ih tail
    cases b <;> simp (config := {decide:=true}) [literal,Code.fixedSafe,Code.fixedEval,Code.evalNat,
      Code.safeReadOnly,addressOpFits,addressOp,literal_eval bs pub z one,one,head] <;>
      simp [TapeWord.value] at room <;> omega

/-- Synthesizing a representable natural with register 57 set to one safely writes
that natural to register 58 and preserves the rest of the state. -/
theorem literal_word_effect (x w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 57 = 1) (room : x < 2^w) :
    (literal (digits x)).fixedSafe w pub z ∧
      (literal (digits x)).fixedEval pub z = ⟨Function.update z.reg 58 x, z.mem⟩ := by
  rw [← digits_value x] at room
  refine ⟨literal_safe _ w pub z one room, ?_⟩
  simpa only [digits_value] using literal_eval (digits x) pub z one

/-- The full resulting memory after storing all the prescribed values. -/
def image : ℕ → List ℕ → (ℕ → ℕ) → ℕ → ℕ
  | _, [], m => m
  | p, a::«as», m => image (p+1) «as» (Function.update m p a)

/-- The installed natural at every index is the prescribed finite-table word. -/
theorem image_at (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (i : Fin xs.length) :
    image p xs m (p+i.val) = xs[i.val] := by
  have off (ys : List ℕ) (q a : ℕ) (h : a < q) (m' : ℕ → ℕ) : image q ys m' a = m' a := by
    induction ys generalizing q m' with
    | nil => rfl
    | cons y ys ih => rw [image,ih _ (by omega) _,Function.update_of_ne (by omega)]
  induction xs generalizing p m with
  | nil => exact Fin.elim0 i
  | cons a «as» ih =>
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp [image,off «as» (p+1) p (by omega)]
    · simpa [image,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (p+1) (Function.update m p a) j

/-- Outside the actual table, installing it preserves the old word. -/
theorem image_outside (p : ℕ) (xs : List ℕ) (m : ℕ → ℕ) (a : ℕ)
    (h : a < p ∨ p+xs.length ≤ a) : image p xs m a = m a := by
  induction xs generalizing p m with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons] at h
    rw [image, ih _ _ (by omega), Function.update_of_ne (by omega)]

private theorem emitWords_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (xs : List ℕ) (p : ℕ) (s : Bank w) (m : Memory w)
    (cursor : readings s 56 = p) (one : readings s 57 = 1)
    (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (emitWords xs) s m (emitWords xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  induction xs generalizing p s m with
  | nil => exact ⟨_,s,m,Runs.localStep m rfl rfl,le_rfl,rfl⟩
  | cons x xs ih =>
    have vx := values x (by simp)
    have succ : p+1 < 2^w := by simp at room; omega
    let z := NatState.ofWords s m
    have r56 : z.reg 56 = p := cursor
    have r57 : z.reg 57 = 1 := one
    have orig : z.mem = readings m := rfl
    have lit := literal_safe (digits x) w (readings pub) z one (by rwa [digits_value])
    have val := literal_eval (digits x) (readings pub) z one
    have safe : (emitWord x).fixedSafe w (readings pub) z := by
      simp (config := {decide:=true}) [emitWord,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
        addressOpFits,lit,val,r57,r56,succ]
    apply ((emitWord x).runFixed pub mac s m safe).seq
    intro t mt h
    change NatState.ofWords t mt = (emitWord x).fixedEval (readings pub) z at h
    have result : readings t 56 = p+1 ∧ readings t 57 = 1 ∧ readings mt = Function.update (readings m) p x := by
      change (NatState.ofWords t mt).reg 56 = _ ∧ (NatState.ofWords t mt).reg 57 = _ ∧
        (NatState.ofWords t mt).mem = _
      rw [h]
      simp (config := {decide:=true}) [emitWord, Code.fixedEval, Code.evalNat,val,r56,r57,orig,addressOp,digits_value]
    obtain ⟨next,kept,updated⟩ := result
    have tail := ih (p+1) t mt next kept (by simp at room; omega) (fun y hy ↦ values y (by simp [hy]))
    exact tail.mono le_rfl (fun st hs ↦ by simpa only [image,←updated] using hs)

/-- On a real addressed destination and representable table entries, the
emitted finite program constructs the exact table within its fixed slot count. -/
theorem atField_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (field : Word 8) (xs : List ℕ) (p : ℕ)
    (hf : readings pub 0+field.val < 2^w) (hp : readings m (readings pub 0+field.val) = p)
    (hw : 1 < 2^w) (room : p+xs.length < 2^w) (values : ∀ x ∈ xs, x < 2^w) :
    BoundedRun pub mac (atField field xs) s m (atField field xs).slots
      (fun z ↦ z.mem = image p xs (readings m)) := by
  apply ((readFrame 56 62 63 field).runFixed pub mac s m (readFrame_fixedSafe _ _ _ _ _ hf)).seq
  intro t mt h
  have cur : readings t 56=p ∧ readings mt = readings m := by
    change (NatState.ofWords t mt).reg 56=p ∧ (NatState.ofWords t mt).mem=_
    rw [h,readFrame_fixedEval]
    simp [NatState.ofWords,hp]
  let u := Function.update t 57 (Fin.ofNat (2^w) 1)
  have init : Runs pub mac (.constant 57 1) t mt [tick w] u mt := Runs.localStep mt rfl rfl
  have one : readings u 57=1 := by simp [readings,u,Nat.mod_eq_of_lt hw]
  have start : readings u 56=p := by simpa (config := {decide:=true}) [readings,u] using cur.1
  obtain ⟨fs,v,mv,tail,cost,out⟩ := emitWords_run pub mac xs p u mt start one room values
  refine ⟨_,v,mv,init.seq tail,?_,by simpa only [cur.2] using out⟩
  change 1 + traceCost fs ≤ 1 + (emitWords xs).slots
  omega

end RoutingISA.Constants

end BorderVNP
end Computability
end OAI

end
