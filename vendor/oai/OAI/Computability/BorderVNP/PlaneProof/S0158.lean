module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0148
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import Mathlib.Data.Nat.Choose.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0149
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import Mathlib.Data.Sym.Sym2.Order
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0150
public import OAI.Computability.BorderVNP.PlaneProof.S0121

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedInterval

/-! # Directed label-pair intervals in the physical cable directory

The three words in each processed cable row are its source cell, destination
cell and width. A live row adds its width to the directed pair of its cell
labels, even when the two labels coincide. A cable internal to one cell has
already been absorbed, and receives a dummy ordinal of zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Addresses of the processed geometry, chosen cell labels and the two public output arrays. -/
structure Layout where
  /-- The address of the shared frame. -/
  frame : ℕ
  /-- Base of the three-word processed cable rows. -/
  cables : ℕ
  /-- Number of processed cable rows. -/
  count : ℕ
  /-- Base of the per-cell label array. -/
  labels : ℕ
  /-- Number of product-alphabet labels. -/
  alphabet : ℕ
  /-- Base of the directed square width table. -/
  widths : ℕ
  /-- Base of the cable-order interval start table. -/
  ordinals : ℕ

/-- The three processed columns and their label codes are read directly from the caller's RAM. -/
def Layout.src (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i)

/-- Destination cell number in the processed cable row. -/
def Layout.dst (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+1)

/-- Public width of the processed cable. -/
def Layout.width (l : Layout) (m : ℕ → ℕ) (i : ℕ) := m (l.cables+3*i+2)

/-- Row-major directed pair address; the orientation is the cable's public source order. -/
def Layout.key (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  m (l.labels+l.src m i)*l.alphabet + m (l.labels+l.dst m i)

/-- Total width of the live cables in one directed bin up to a given row. -/
def Layout.prefix (l : Layout) (m : ℕ → ℕ) (j k : ℕ) :=
  ∑ i ∈ Finset.range j, if l.src m i ≠ l.dst m i ∧ l.key m i = k then l.width m i else 0

/-- The stored ordinal is the prefix width of the cable's ordered pair, for a live cable. -/
def Layout.ordinal (l : Layout) (m : ℕ → ℕ) (i : ℕ) :=
  if l.src m i = l.dst m i then 0 else l.prefix m i (l.key m i)

/-- Configuration words read by the native setup. -/
def Layout.Fields (l : Layout) (m : ℕ → ℕ) : Prop :=
  m (l.frame+6) = l.cables ∧ m (l.frame+7) = l.count ∧ m (l.frame+48) = l.labels ∧
    m (l.frame+56) = l.alphabet ∧ m (l.frame+57) = l.widths ∧ m (l.frame+58) = l.ordinals

/-- Register values reserved throughout the native scan. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 3 | 3 => l.cables | 4 => l.count
  | 5 => l.labels | 6 => l.alphabet | 7 => l.widths | 8 => l.ordinals | 9 => l.alphabet^2 | _ => 0

/-- Ready configuration with all cable and scratch pointers loaded. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop := ∀ j : Reg, j.val ≤ 9 → z.reg j = l.regValue j.val

/-- A scratch-only instruction block retains the persistent setup registers. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 10 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Input addresses, scratch allocations, and total directed widths fit the native word. -/
structure Layout.Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Frame pointer addition and its largest field offset fit. -/
  frameFit : l.frame+58 < 2^w
  /-- Cable scanning counter fits. -/
  countFit : l.count < 2^w
  /-- Clearing the square table uses a word-sized limit. -/
  squareFit : l.alphabet^2 < 2^w
  /-- Each three-word cable interval is addressable. -/
  cableFit : l.cables + 3*l.count ≤ 2^w
  /-- Every label read is addressable and contains an in-range product-alphabet code. -/
  labelsFit : ∀ i < l.count, ∀ c ∈ [l.src m i, l.dst m i], l.labels+c < 2^w ∧ m (l.labels+c) < l.alphabet
  /-- Width output interval fits. -/
  widthsFit : l.widths + l.alphabet^2 ≤ 2^w
  /-- Ordinal output interval fits. -/
  ordinalsFit : l.ordinals+l.count ≤ 2^w
  /-- The two output intervals are disjoint. -/
  disjoint : ∀ k < l.alphabet^2, ∀ i < l.count, l.widths+k ≠ l.ordinals+i
  /-- Every processed row and label lookup avoids both output intervals. -/
  input : ∀ i < l.count, ∀ a ∈ [l.cables+3*i,l.cables+3*i+1,l.cables+3*i+2,
    l.labels+l.src m i,l.labels+l.dst m i],
    (¬(l.widths ≤ a ∧ a < l.widths+l.alphabet^2)) ∧ (¬(l.ordinals ≤ a ∧ a < l.ordinals+l.count))
  /-- Cumulative bin widths do not overflow in the selected word size. -/
  volume : ∀ i ≤ l.count, ∀ k, l.prefix m i k < 2^w

/-- An exact prefix image of both output arrays, retaining all other memory. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (j : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Width after the first `j` descriptors. -/
  widths : ∀ k < l.alphabet^2, mem (l.widths+k) = l.prefix before j k
  /-- Ordinal of each completed descriptor. -/
  ordinals : ∀ i < j, mem (l.ordinals+i) = l.ordinal before i
  /-- Contents away from both output arrays. -/
  outside : ∀ x, ¬(l.widths ≤ x ∧ x < l.widths+l.alphabet^2) →
    ¬(l.ordinals ≤ x ∧ x < l.ordinals+l.count) → mem x = before x

/-- The directed ordered-pair index lies inside its square, even for matching labels. -/
theorem Layout.key_lt {l : Layout} {w : ℕ} {m : ℕ → ℕ} (h : l.Fits w m) {i : ℕ} (hi : i < l.count) :
    l.key m i < l.alphabet^2 := by
  have hs := (h.labelsFit i hi (l.src m i) (by simp)).2
  have hd := (h.labelsFit i hi (l.dst m i) (by simp)).2
  calc
    _ < (m (l.labels+l.src m i)+1)*l.alphabet := by dsimp [Layout.key]; rw [Nat.add_mul,one_mul]; omega
    _ ≤ _ := (Nat.mul_le_mul_right _ hs).trans_eq (pow_two l.alphabet).symm

/-- Saving the start and advancing a bin count only for a live crossing. -/
def Layout.store (l : Layout) (before mem : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if l.src before i = l.dst before i then Function.update mem (l.ordinals+i) 0 else
    let a := l.widths+l.key before i
    Function.update (Function.update mem (l.ordinals+i) (mem a)) a (mem a+l.width before i)

/-- Prefix and ordinal identities are preserved by both genuine native stores. -/
theorem Layout.Image.store {l : Layout} {w j : ℕ} {before mem : ℕ → ℕ} (h : l.Image before j mem)
    (fit : l.Fits w before) (hj : j < l.count) : l.Image before (j+1) (l.store before mem j) := by
  have hkey := l.key_lt fit hj
  constructor
  · intro k hk
    have sep := fit.disjoint k hk j hj
    by_cases hc : l.src before j = l.dst before j
    · simp [Layout.store,hc, Function.update_of_ne sep, h.widths k hk, Layout.prefix, Finset.sum_range_succ]
    · by_cases he : k = l.key before j
      · subst k
        simp [Layout.store,hc,h.widths _ hkey,Layout.prefix,Finset.sum_range_succ]
      · have ha : l.widths+k ≠ l.widths+l.key before j := by omega
        simp [Layout.store,hc,Function.update_of_ne ha,Function.update_of_ne sep,
          h.widths k hk,Layout.prefix,Finset.sum_range_succ,Ne.symm he]
  · intro i hi
    have sep := (fit.disjoint _ hkey i (by omega)).symm
    by_cases eq : i = j
    · subst i
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,Layout.ordinal,hc,Function.update_of_ne sep,h.widths _ hkey]
    · have ha : l.ordinals+i ≠ l.ordinals+j := by omega
      have hv := h.ordinals i (by omega)
      by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne sep,Function.update_of_ne ha,hv]
  · intro x hx hy
    have hxo : x ≠ l.ordinals+j := by intro he; apply hy; omega
    have hxw : x ≠ l.widths+l.key before j := by intro he; apply hx; omega
    by_cases hc : l.src before j = l.dst before j <;> simp [Layout.store,hc,Function.update_of_ne hxo,
      Function.update_of_ne hxw,h.outside x hx hy]

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSharedRows

/-! # Shared routing intervals for distinct symbol groups

Each unordered distinct pair of symbols gets one descriptor, with a separate
ordered address at each endpoint. The two addresses remain distinct when
both groups belong to the same team. Previously emitted data rows stay at
the beginning of the same seven-word buffer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.SharedRows

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Layout supplied by the public declaration, group-assignment and data passes. -/
structure Layout where
  /-- Common frame address. -/
  frame : ℕ
  /-- Alphabet size at the chosen coordinate. -/
  groups : ℕ
  /-- Number of cube coordinates. -/
  axes : ℕ
  /-- The chosen coordinate. -/
  axis : ℕ
  /-- Header of the declaration block. -/
  header : ℕ
  /-- Address of the declared crossing widths. -/
  lengths : ℕ
  /-- Fixed selector width of each distinct group pair. -/
  selectors : ℕ
  /-- Address of the symbol-to-team array. -/
  owners : ℕ
  /-- Base of the ordered endpoint buffers. -/
  banks : ℕ
  /-- Fixed spacing between successive endpoint buffers. -/
  stride : ℕ
  /-- The seven-word transmission array. -/
  records : ℕ
  /-- Count of data records at the beginning of the array. -/
  dataCount : ℕ

/-- Public, ordered endpoint view of the shared list. -/
def Layout.view (l : Layout) (s t : ℕ) := l.banks + l.stride*(s*l.groups+t)

/-- The crossing width read from the declared row at the chosen coordinate. -/
def Layout.crossWidth (l : Layout) (m : ℕ → ℕ) (s t : ℕ) :=
  m (l.lengths+(s*l.groups+t)*l.axes+l.axis)

/-- All seven words in the actual shared record. Its kind and source-base fields are zero. -/
def Layout.row (l : Layout) (m : ℕ → ℕ) (s t : ℕ) : Fin 7 → ℕ :=
  ![0,m (l.owners+s),m (l.owners+t),l.selectors+l.crossWidth m s t,0,l.view s t,l.view t s]

/-- Count of completed rows before visiting ordered inner index `s` in outer group `t`. -/
def Layout.rowIndex (l : Layout) (s t : ℕ) := l.dataCount + t.choose 2 + s

/-- Base word address of an output record. -/
def Layout.address (l : Layout) (i : ℕ) := l.records+7*i

/-- Seven actual scalar word stores for a descriptor. -/
def writeRow (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update m a (f 0)) (a+1) (f 1)) (a+2) (f 2)) (a+3) (f 3))
    (a+4) (f 4)) (a+5) (f 5)) (a+6) (f 6)

/-- Read back any of the seven words after the native store sequence. -/
theorem writeRow_inside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (j : Fin 7) :
    writeRow m a f (a+j.val) = f j := by
  fin_cases j <;> simp [writeRow]

/-- The store sequence changes no memory outside its single output record. -/
theorem writeRow_outside (m : ℕ → ℕ) (a : ℕ) (f : Fin 7 → ℕ) (x : ℕ) (h : x < a ∨ a+7 ≤ x) :
    writeRow m a f x = m x := by
  unfold writeRow
  repeat rw [Function.update_of_ne (by omega)]

/-- Persistent frame registers throughout emission. -/
def Layout.regValue (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 7 | 3 => l.groups | 4 => l.axes | 5 => l.axis | 6 => l.owners
  | 7 => l.lengths | 8 => l.selectors | 9 => l.banks | 10 => l.stride | 11 => l.records
  | 12 => l.dataCount | _ => 0

/-- Public setup fields are resident in registers zero through twelve. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → z.reg j = l.regValue j.val

/-- Scratch-only row operations preserve the loaded frame. -/
theorem Layout.Ready.fixed {l : Layout} {z : NatState} (h : l.Ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.Ready (c.fixedEval pub z) :=
  fun j hj => (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- Square addresses and the extent of the compact descriptor array fit the word size.
Input words are outside the output region. The view stride covers every declared list. -/
structure Layout.Fits (l : Layout) (w : ℕ) (before : ℕ → ℕ) : Prop where
  /-- Frame and the secondary declaration header are addressable. -/
  headers : l.frame+86 < 2^w ∧ l.header+6 < 2^w
  /-- Group count fits the outer loop counter. -/
  groupFit : l.groups < 2^w
  /-- The chosen axis is a legal coordinate. -/
  axisFit : l.axis < l.axes
  /-- Numeric pair indices fit. -/
  square : l.groups^2 < 2^w
  /-- The entire declared width matrix is addressable. -/
  lengthsFit : l.lengths+l.groups^2*l.axes ≤ 2^w
  /-- The group-owner map is addressable. -/
  ownersFit : l.owners+l.groups ≤ 2^w
  /-- The width of one shared list fits and does not exceed its reserved stride. -/
  widthFit : ∀ t < l.groups, ∀ s < t, l.selectors + l.crossWidth before s t ≤ l.stride
  /-- Each possible ordered endpoint buffer is addressable. -/
  viewsFit : l.banks+l.stride*l.groups^2 ≤ 2^w
  /-- Output record count and byte extent. -/
  countFit : l.dataCount+l.groups.choose 2 < 2^w
  /-- Seven consecutive words are reserved for every data and shared row. -/
  recordsFit : l.address (l.dataCount+l.groups.choose 2) ≤ 2^w
  /-- All width, owner and frame words needed during emission are outside the output records. -/
  separate : ∀ t < l.groups, ∀ s < t, ∀ x ∈ [l.owners+s,l.owners+t,l.lengths+(s*l.groups+t)*l.axes+l.axis,l.frame+13],
    x < l.address l.dataCount ∨ l.address (l.dataCount+l.groups.choose 2) ≤ x

/-- Every completed output row is correct and addresses outside the completed prefix
retain their original values, including the input data records. -/
structure Layout.Image (l : Layout) (before : ℕ → ℕ) (next : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The seven actual fields of each completed pair. -/
  rows : ∀ t < l.groups, ∀ s < t, l.rowIndex s t < next → ∀ j : Fin 7,
    mem (l.address (l.rowIndex s t)+j.val) = l.row before s t j
  /-- All words outside the completed interval. -/
  outside : ∀ x, x < l.address l.dataCount ∨ l.address next ≤ x → mem x = before x

/-- Triangular numbering reserves precisely the distinct symbol pairs before each outer group. -/
theorem choose_succ_two (t : ℕ) : (t+1).choose 2 = t.choose 2 + t := by
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Distinct oriented pairs occupy distinct compact descriptor indices. -/
theorem Layout.rowIndex_inj {l : Layout} {s t s' t' : ℕ} (hs : s < t) (hs' : s' < t')
    (he : l.rowIndex s t = l.rowIndex s' t') : s = s' ∧ t = t' := by
  dsimp [rowIndex] at he
  have ht : t = t' := by
    rcases lt_trichotomy t t' with h | h | h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
    · exact h
    · have hh := Nat.choose_le_choose 2 h
      rw [choose_succ_two] at hh
      omega
  subst t'
  exact ⟨by omega,rfl⟩

/-- Completed rows and outside words remain exact after emitting the next pair. -/
theorem Layout.Image.step {l : Layout} {before mem : ℕ → ℕ} {s t : ℕ} (ht : t < l.groups) (hs : s < t)
    (h : l.Image before (l.rowIndex s t) mem) :
    l.Image before (l.rowIndex s t+1) (writeRow mem (l.address (l.rowIndex s t)) (l.row before s t)) := by
  constructor
  · intro t' _ s' hs' hnext j
    by_cases he : l.rowIndex s' t' = l.rowIndex s t
    · obtain ⟨rfl,rfl⟩ := l.rowIndex_inj hs' hs he
      exact writeRow_inside ..
    · rw [writeRow_outside]
      · exact h.rows t' (by assumption) s' hs' (by omega) j
      · left
        dsimp [Layout.address]
        have := j.isLt
        omega
  · intro x hx
    have hge : l.dataCount ≤ l.rowIndex s t := by dsimp [Layout.rowIndex]; omega
    rw [writeRow_outside]
    · apply h.outside
      dsimp [Layout.address] at *
      omega
    · dsimp [Layout.address] at *
      omega

end Cube.SharedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALengthImage

/-! # The row-array and coordinate checks on physical cube declarations

Unordered pairs use their smaller symbol first. A full array has one row
at each square-grid position and a zero row at every unused position below
the diagonal. A single local row can also be checked separately by the same code.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical

variable {n d : ℕ}

/-- Row-major ordinal, with the coordinate varying fastest. -/
def entryOrder (d a : ℕ) : (Fin d × Fin d) × Fin a ≃ Fin (d*d*a) :=
  (finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv

/-- Ordinary word offset of the entry in the square symbol-pair table. -/
theorem entryOrder_val (s t : Fin d) (j : Fin (n+1)) :
    (entryOrder d (n+1) ((s,t),j)).val = (s.val*d+t.val)*(n+1)+j.val := by
  change j.val+(n+1)*(t.val+d*s.val) = _
  ac_rfl

/-- Image of an unordered-pair row array, including its zero padding. -/
def StoredRows (mem : ℕ → ℕ) (base : ℕ) (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) : Prop :=
  ∀ (s t : Fin d) (j : Fin (n+1)), mem (base + (entryOrder d (n+1) ((s,t),j)).val) =
    if s ≤ t then rows (Sym2.mk s t) j else 0

/-- A word-by-word scan of the two dense arrays agrees precisely on the finite
unordered-pair declarations, including diagonal pairs and an empty alphabet. -/
theorem rowsAgree_iff (l : Layout) (mem : ℕ → ℕ) {actual claimed : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (count : l.entries = d*d*(n+1)) (left : StoredRows mem l.actual actual)
    (right : StoredRows mem l.claimed claimed) :
    RowsAgree l mem ↔ ∀ r j, claimed r j = actual r j := by
  constructor
  · intro eq r j
    let p := Sym2.sortEquiv r
    let k := entryOrder d (n+1) (p.val,j)
    have hk : k.val < l.entries := by rw [count]; exact k.isLt
    have h := eq k.val hk
    have hr : Sym2.mk p.val.1 p.val.2 = r := Sym2.sortEquiv.symm_apply_apply r
    have a := left p.val.1 p.val.2 j
    have b := right p.val.1 p.val.2 j
    rw [ite_eq_left p.property,hr] at a b
    exact b.symm.trans (h.symm.trans a)
  · intro eq i hi
    have range : i < d*d*(n+1) := count ▸ hi
    obtain ⟨⟨⟨s,t⟩,j⟩,h⟩ := (entryOrder d (n+1)).surjective ⟨i,range⟩
    have e : (entryOrder d (n+1) ((s,t),j)).val = i := congrArg Fin.val h
    rw [← e,left,right,eq]

/-- On a single symbol row the local scan checks exactly its coordinate entries. -/
theorem localRowsAgree_iff (l : Layout) (mem : ℕ → ℕ) (actual claimed : Fin (n+1) → ℕ)
    (count : l.entries = n+1) (left : ∀ j : Fin (n+1), mem (l.actual+j.val) = actual j)
    (right : ∀ j : Fin (n+1), mem (l.claimed+j.val) = claimed j) :
    RowsAgree l mem ↔ ∀ j, claimed j = actual j := by
  constructor
  · intro h j
    simpa [left,right] using (h j.val (by rw [count]; exact j.isLt)).symm
  · intro h j hj
    let k : Fin (n+1) := ⟨j,count ▸ hj⟩
    exact (left k).trans ((h k).symm.trans (right k).symm)

variable {blocks K h : ℕ}

/-- The physical table stores the actual selector subtotals, the claimed rows and
the crossing counts of the selected packets and singleton wires. -/
structure PhysicalImage (l : Layout) (mem : ℕ → ℕ) (b s : ℕ)
    (select : Packet n d blocks → Selector n K h) (D : LengthDeclaration n d) : Prop where
  /-- Number of entries in the full padded array. -/
  count : l.entries = d*d*(n+1)
  /-- Number of coordinates. -/
  dimension : l.coordinates = n+1
  /-- Coordinate word carried by the public declaration. -/
  coordinate : l.chosen = D.1.val
  /-- Row values recomputed from the actual packet and singleton contributions. -/
  actual : StoredRows mem l.actual (Cube.subtotals itemRow (crossCount b s select) D.1)
  /-- Advertised pair rows as addressed by the scan. -/
  claimed : StoredRows mem l.claimed D.2
  /-- Actual directional crossing counts. -/
  totals : ∀ j : Fin (n+1), mem (l.totals+j.val) = cutWidth b s select j

/-- The native equality and minimum tests are precisely the paper's passing
declaration predicate on its concrete physical table. -/
theorem PhysicalImage.passes {l : Layout} {mem : ℕ → ℕ} {b s : ℕ}
    {select : Packet n d blocks → Selector n K h} {D : LengthDeclaration n d}
    (image : PhysicalImage l mem b s select D) :
    RowsAgree l mem ∧ Least l mem ↔ passesLengths b s select D := by
  rw [rowsAgree_iff l mem image.count image.actual image.claimed,least_iff_first l mem image.dimension,
    image.coordinate, show (fun i : Fin (n+1) => mem (l.totals+i.val)) = cutWidth b s select from
      funext image.totals, Fin.val_inj]
  change _ ↔ (∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j) ∧ _
  constructor <;> rintro ⟨row,minimal⟩ <;> refine ⟨row,?_⟩
  · simpa only [row,sum_pair_lengths] using minimal
  · simpa only [row,sum_pair_lengths] using minimal

/-- Full native verification of the physical declaration, with measured word
ticks, preservation of memory, and rejection of every incorrect declaration. -/
theorem physical_check_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (image : PhysicalImage (layout (readings pub) (readings m)) (readings m) b s select D) :
    TestRun pub mac check regs m
      (rowSetup.slots + (d*d*(n+1))*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (passesLengths b s select D) (Kept (readings regs) (readings m)) :=
  (check_run regs m fit).mono (by rw [image.count,image.dimension]) image.passes (fun _ hp => hp)

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeAssignment

/-! # The finite native group assignment pass of Section 8.2

The native pass scans the current team totals, records the selected team and
increments its scaled weight. Its work is linear in the number of groups
times the number of teams.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Commit one owner and its increased load, then advance the group cursor. -/
def commitGroup : Code := .block [
  .binary .add 14 5 8, .load 15 14, .binary .add 16 11 15,
  .binary .add 17 7 8, .store 17 10, .binary .add 18 6 10, .store 18 16,
  .binary .add 8 8 1]

/-- Process all groups in numeric symbol order. -/
def assignmentLoop : Code := .seq (.copy 8 0) (.whileLt 8 4 (teamMinimum.seq commitGroup))

/-- Section 8.2's native frame read, team initialization, and group traversal. -/
def assignGroupsNative : Code := loadTeamLayout.seq (clearTotals.seq assignmentLoop)

/-- Total tick bound, including the setup and both terminating guards. -/
def assignmentTicks (l : Layout) : ℕ :=
  loadTeamLayout.slots + (4*(l.r+1)+2 + (l.groups*(12*(l.r+1)+9)+2))

private theorem run_commitGroup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (k : ℕ) (hk : k < l.groups)
    (al : l.Allocated w) (hr : l.Ready (.ofWords s m)) (t : Tables l ws orig k (readings m))
    (h8 : readings s 8 = k) (h10 : readings s 10 = (owner l.r ws k).val)
    (h11 : readings s 11 = loads l.r ws k (owner l.r ws k))
    (hw : orig (l.weights+k) = ws k) (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros commitGroup s m 8 (fun z =>
      l.Ready z ∧ z.reg 8 = k+1 ∧ Tables l ws orig (k+1) z.mem) := by
  let z := NatState.ofWords s m
  let j := owner l.r ws k
  have h1 : z.reg 1 = 1 := hr.oneReg
  have h5 : z.reg 5 = l.weights := hr.weightBase
  have h6 : z.reg 6 = l.totals := hr.totalBase
  have h7 : z.reg 7 = l.owners := hr.ownerBase
  change z.reg 8 = k at h8
  change z.reg 10 = j.val at h10
  change z.reg 11 = loads l.r ws k j at h11
  have hread : z.mem (l.weights+k) = ws k :=
    (t.other _ (al.weightsTotals k hk) (al.weightsOwners k hk)).trans hw
  have hweight := al.weightsFit k hk
  have howner := al.ownersFit k hk
  have htotal := al.totalsFit j
  have inc : k+1 < 2^w := Nat.lt_of_le_of_lt hk (hr.groupCount ▸ (s 4).isLt)
  have hsum' : loads l.r ws k j + ws k < 2^w := by
    apply lt_of_le_of_lt _ hsum
    apply (Nat.add_le_add_right (loads_le _ _ _ _) _).trans
    rw [← Finset.sum_range_succ]
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  have safe : commitGroup.fixedSafe w (readings pub) z := by
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,h1,h5,h6,h7,h8,h10,h11,hread,
      inc,hweight,howner,htotal,hsum']
  apply (commitGroup.runFixed pub macros s m safe).mono (by decide)
  rintro y rfl
  refine ⟨hr.congr (fun a ha => commitGroup.fixedEval_protected _ _ (by decide) a ha), ?_, ?_⟩
  · change (commitGroup.fixedEval _ z).reg 8 = k+1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h1,h8]
  · change Tables l ws orig (k+1) (commitGroup.fixedEval _ z).mem
    convert t.commit al hk using 1
    simp (config := {decide := true}) [commitGroup,Code.block,Code.fixedEval,Code.evalNat,
      addressOp,h5,h6,h7,h8,h10,h11,hread,commitWords,j]
    rfl

/-- The loop consumes a linearly bounded minimum scan per group and returns all
actual owners and loads while preserving every other word. -/
theorem run_assignmentLoop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws orig : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) (initial : Tables l ws orig 0 (readings m))
    (hw : ∀ i < l.groups, orig (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignmentLoop s m (l.groups*(12*(l.r+1)+9)+2)
      (fun z => l.Ready z ∧ Tables l ws orig l.groups z.mem) := by
  let b := teamMinimum.seq commitGroup
  let cost := 12*(l.r+1)+8
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 8 = i ∧ Tables l ws orig i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 8 = i ∧ z.reg 4 = l.groups :=
    ⟨h.2.1,h.1.groupCount⟩
  have step (i : ℕ) (hi : i < l.groups) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu cost (P (i+1)) := by
    have run := run_teamMinimum pub macros u mu l.totals (loads l.r ws i)
      h.1.zeroReg h.1.oneReg h.1.teamCount h.1.totalBase h.2.2.totals al.totalsFit
    apply run.seq
    rintro v mv ⟨hp,hm,h10,h11⟩
    change readings mv = readings mu at hm
    exact run_commitGroup pub macros v mv l ws orig i hi al (h.1.congr fun a ha =>
      hp a (by omega)) (by rw [hm]; exact h.2.2) ((hp 8 (by decide)).trans h.2.1)
      h10 h11 (hw i hi) hsum
  have run := ((Code.copy 8 0).runFixed pub macros s m trivial).seq (b := .whileLt 8 4 b)
    (t := (l.groups-0)*(cost+1)+1) (Q := P l.groups) (fun u mu hu =>
    run_counted_loop pub macros 8 4 b l.groups cost P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj), ?_, initial⟩
      simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg))
  exact run.mono (by
    change 1+(l.groups-0)*(12*(l.r+1)+8+1)+1 ≤ _
    rw [Nat.sub_zero, show 12*(l.r+1)+8+1 = 12*(l.r+1)+9 by omega]
    omega)
    fun _ h => ⟨h.1,h.2.2⟩

/-- The full native program from a physical input frame. It implements the public
group assignment for every admissible word array, including an empty group list. -/
theorem run_assignGroupsNative {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (fit : readings pub 0+77 < 2^w) (frame : l.Frame (readings pub 0) (readings m))
    (hw : ∀ i < l.groups, readings m (l.weights+i) = ws i)
    (hsum : ∑ i ∈ Finset.range l.groups, ws i < 2^w) :
    BoundedRun pub macros assignGroupsNative s m (assignmentTicks l)
      (fun z => l.Ready z ∧ Tables l ws (readings m) l.groups z.mem) := by
  apply (run_loadTeamLayout pub macros s m l fit frame).seq
  rintro u mu ⟨hr,hm⟩
  apply (run_clearTotals pub macros u mu l ws al hr).seq
  rintro v mv ⟨hr',ht⟩
  change readings mu = readings m at hm
  rw [hm] at ht
  exact run_assignmentLoop pub macros v mv l ws (readings m) al hr' ht hw hsum

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamBudgetFrame

/-! # Exact word limits for the team budgets in Section 8.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamBudget

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Number of teams, crossing scale from (7.2), and the team-total array. -/
structure Layout where
  /-- Physical team count. -/
  teams : ℕ
  /-- Public length-dependent scale, frame 31. -/
  X₀ : ℕ
  /-- Pointer to the total weight of each team. -/
  totals : ℕ

/-- Maximum integer team weight in millionths. -/
def Layout.teamLimit (l : Layout) := 1000000*l.X₀/256

/-- Maximum aggregate integer weight in millionths. -/
def Layout.totalLimit (l : Layout) := 1000000*l.X₀*l.teams/1024

/-- The individual integer comparison expresses exactly the paper's rational limit. -/
theorem Layout.le_teamLimit (l : Layout) (v : ℕ) :
    v ≤ l.teamLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)/256 := by
  rw [Layout.teamLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [Nat.mul_comm 1000000 l.X₀]

/-- The aggregate integer comparison expresses the rational aggregate cap. -/
theorem Layout.le_totalLimit (l : Layout) (v : ℕ) :
    v ≤ l.totalLimit ↔ TeamNative.unscale v ≤ (l.X₀ : ℚ)*l.teams/1024 := by
  rw [Layout.totalLimit,Nat.le_div_iff_mul_le (by decide),TeamNative.unscale,
    div_le_div_iff₀ (by norm_num) (by norm_num)]
  norm_cast
  rw [mul_comm (l.X₀*l.teams) 1000000, ← Nat.mul_assoc]

/-- Public frame words read at entry. -/
structure Layout.Fields (l : Layout) (frame : ℕ) (m : ℕ → ℕ) : Prop where
  teams : m (frame+1) = l.teams
  X₀ : m (frame+31) = l.X₀
  totals : m (frame+76) = l.totals

/-- Word bounds for preparing limits and addressing all the total words. -/
structure Layout.Fits (l : Layout) (frame w : ℕ) : Prop where
  frameFit : frame+76 < 2^w
  million : 1000000 < 2^w
  scaled : 1000000*l.X₀ < 2^w
  allScaled : 1000000*l.X₀*l.teams < 2^w
  address : ∀ i < l.teams, l.totals+i < 2^w

/-- Start the two budget tests from the actual allocated frame.
Register 5 holds the remaining aggregate allowance. -/
def setup : Code := .block [.constant 0 0,.constant 1 1,
  readFrame 2 62 63 1, readFrame 3 62 63 76, readFrame 7 62 63 31,
  .constant 8 100,.binary .mul 9 8 8,.binary .mul 9 9 8,.binary .mul 9 9 7,
  .constant 10 128,.binary .add 10 10 10,.binary .div 4 9 10,
  .binary .add 10 10 10,.binary .add 10 10 10,.binary .mul 9 9 2,.binary .div 5 9 10]

/-- Sum of the initial segment of actual team-total words. -/
def Layout.prefix (l : Layout) (mem : ℕ → ℕ) (i : ℕ) := ∑ k ∈ Finset.range i, mem (l.totals+k)

/-- Successful scan state, including exact remaining budget and all memory words. -/
structure Prefix (l : Layout) (m : ℕ → ℕ) (i : ℕ) (z : NatState) : Prop where
  mem : z.mem = m
  cursor : z.reg 0 = i
  one : z.reg 1 = 1
  teams : z.reg 2 = l.teams
  totals : z.reg 3 = l.totals
  limit : z.reg 4 = l.teamLimit
  remaining : z.reg 5 = l.totalLimit - l.prefix m i
  within : l.prefix m i ≤ l.totalLimit

/-- Actual frame reads return both integer caps and the empty prefix. -/
theorem run_setup {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w)
    (h : l.Fields (readings pub 0) (readings m)) (fit : l.Fits (readings pub 0) w) :
    BoundedRun pub macros setup s m setup.slots (Prefix l (readings m) 0) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 76) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by have := fit.frameFit; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    constructor <;>
      simp (config := {decide := true}) [setup,Code.block,Code.fixedEval,readFrame_fixedEval,
        Code.evalNat,addressOp,NatState.ofWords,Layout.teamLimit,Layout.totalLimit,Layout.prefix,
        h.teams,h.totals,h.X₀]
  · simp (config := {decide := true}) [setup,Code.block,Code.fixedSafe,Code.safeReadOnly,
      Code.fixedEval,readFrame_fixedEval,Code.evalNat,addressOp,addressOpFits,NatState.ofWords,
      safe _ _ _ (by decide : (1:Word 8).val ≤ 76),safe _ _ _ (by decide : (76:Word 8).val ≤ 76),
      safe _ _ _ (by decide : (31:Word 8).val ≤ 76), h.teams,h.X₀,fit.million,fit.scaled,fit.allScaled]
    have hv := fit.million
    have hw : w ≠ 0 := by rintro rfl; simp at hv
    omega

end Cube.TeamBudget

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketScatter

/-! # Stable native scatter into consecutive per-cell triples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- An address is outside this half-open allocation. -/
def Outside (a size addr : ℕ) : Prop := addr < a ∨ a+size ≤ addr

private theorem outside_of_apart {a n b m i : ℕ} (h : apart a n b m) (hi : i < n) :
    Outside b m (a+i) := by rcases h with h|h <;> unfold Outside <;> omega

/-- All words outside the two scatter destinations retain their initial contents. -/
def Layout.Unchanged (l : Layout) (before after : ℕ → ℕ) : Prop :=
  ∀ addr, Outside l.triples (3*l.rows) addr → Outside l.cursors l.cells addr → after addr = before addr

theorem Layout.Unchanged.input {l : Layout} {tag : Fin l.rows → Fin l.cells} {p : Fin l.rows → Fin 3 → ℕ}
    {before after} {w : ℕ} (h : l.Unchanged before after) (fit : l.Fits w) (input : l.Input tag p before) :
    l.Input tag p after := by
  have eq (i : Fin l.rows) (j : ℕ) (hj : j < 4) :
      after (l.quads+4*i.val+j) = before (l.quads+4*i.val+j) := by
    rw [Nat.add_assoc]
    have lt : 4*i.val+j < 4*l.rows := by have := i.isLt; omega
    exact h _ (outside_of_apart fit.qt lt) (outside_of_apart fit.qc lt)
  refine ⟨fun i => (eq i 0 (by decide)).trans (input.cell i),fun i j => ?_⟩
  rw [Nat.add_assoc,eq i (1+j.val) (by have := j.isLt; omega),← Nat.add_assoc]
  exact input.field i j

private theorem read_other (mem : ℕ → ℕ) (base cursor next addr : ℕ) (p : Fin 3 → ℕ)
    (slot : Outside base 3 addr) (away : addr ≠ cursor) :
    scatterWrites mem base cursor next p addr = mem addr := by
  have h0 : addr ≠ base := by rcases slot with h|h <;> omega
  have h1 : addr ≠ base+1 := by rcases slot with h|h <;> omega
  have h2 : addr ≠ base+2 := by rcases slot with h|h <;> omega
  simp [scatterWrites,Function.update_of_ne,h0,h1,h2,away]

private theorem read_field (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ)
    (j : Fin 3) (apart : base+j.val ≠ cursor) :
    scatterWrites mem base cursor next p (base+j.val) = p j := by
  fin_cases j <;> simp_all [scatterWrites,Function.update_of_ne]

variable {l : Layout} (tag : Fin l.rows → Fin l.cells) (p : Fin l.rows → Fin 3 → ℕ)

/-- At prefix length i the cell cursor is its exclusive base plus the occurrences
read so far. All earlier physical triples are already at their stable addresses. -/
structure ScatterState (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  cursor : ∀ c : Fin l.cells, mem (l.cursors+c.val) = start tag c.val + prior tag i c
  written : ∀ j : Fin l.rows, j.val < i → ∀ k : Fin 3,
    mem (l.triples+3*(dest tag j).val+k.val) = p j k
  other : l.Unchanged before mem

theorem ScatterState.first {before : ℕ → ℕ} (starts : ∀ c : Fin l.cells, before (l.cursors+c.val) = start tag c.val) :
    ScatterState tag p before 0 before :=
  ⟨fun c => by rw [prior_zero,Nat.add_zero,starts],fun _ h => by omega,fun _ _ _ => rfl⟩

theorem ScatterState.next {w : ℕ} (fit : l.Fits w) (i : Fin l.rows) {before mem : ℕ → ℕ}
    (old : ScatterState tag p before i.val mem) :
    ScatterState tag p before (i.val+1) (scatterWrites mem (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
      ((dest tag i).val+1) (p i)) := by
  let dst := (dest tag i).val
  have di : dst < l.rows := (dest tag i).isLt
  have sep (j : Fin l.rows) (k : Fin 3) (c : Fin l.cells) : l.triples+3*j.val+k.val ≠ l.cursors+c.val := by
    rw [Nat.add_assoc]
    exact apart_ne fit.tc (by have := j.isLt; have := k.isLt; omega) c.isLt
  constructor
  · intro c
    rw [prior_step]
    by_cases eq : tag i = c
    · subst c
      simp only [scatterWrites,Function.update_self,ite_true,dest_val]
      omega
    · have neq : l.cursors+c.val ≠ l.cursors+(tag i).val := by
        intro h; exact eq (Fin.ext (Nat.add_left_cancel h).symm)
      have out : Outside (l.triples+3*dst) 3 (l.cursors+c.val) := by
        have h := fit.tc; have hc := c.isLt
        rcases h with h|h <;> unfold Outside <;> omega
      rw [read_other mem _ _ _ _ _ out neq,ite_eq_right eq,Nat.add_zero,old.cursor]
  · intro j hj k
    by_cases eq : j = i
    · subst j; exact read_field mem _ _ _ (p i) k (sep (dest tag i) k (tag i))
    · have ne : (dest tag j).val ≠ dst := by
        intro same; exact eq ((dest tag).injective (Fin.ext same))
      have oldi : j.val < i.val := by have := Fin.val_ne_of_ne eq; omega
      have out : Outside (l.triples+3*dst) 3 (l.triples+3*(dest tag j).val+k.val) := by
        have hk := k.isLt; unfold Outside; omega
      rw [read_other mem _ _ _ _ _ out (sep (dest tag j) k (tag i)),old.written j oldi]
  · intro addr ha hb
    have out : Outside (l.triples+3*dst) 3 addr := by rcases ha with h|h <;> unfold Outside <;> omega
    have away : addr ≠ l.cursors+(tag i).val := by have := (tag i).isLt; rcases hb with h|h <;> omega
    exact (read_other mem _ _ _ _ _ out away).trans (old.other addr ha hb)

/-- Scatter the chronological quadruple directory once, copying only its three
actual words per retained interval and charging one constant per input row. -/
def scatter : Code := forEach 13 3 scatterStep

/-- Native postcondition giving exact stable output, final cursors, the untouched
physical source and every unrelated memory address, including both cell header words. -/
theorem scatter_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (fit : l.Fits w) (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m))
    (input : l.Input tag p (readings m)) (starts : ∀ c : Fin l.cells, readings m (l.cursors+c.val) = start tag c.val) :
    BoundedRun pub macros scatter s m (2+l.rows*(scatterStep.slots+1)) (fun z =>
      l.Ready z ∧ z.reg 0 = (s 0).val ∧ ScatterState tag p (readings m) l.rows z.mem) := by
  let I (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 13 = i ∧ z.reg 0 = (s 0).val ∧
    ScatterState tag p (readings m) i z.mem
  have init : I 0 ((Code.constant 13 0).fixedEval (readings pub) (.ofWords s m)) := by
    simpa (config := {decide := true}) [I,Layout.Ready,Code.fixedEval,Code.evalNat,NatState.ofWords,readings] using
      And.intro ready (ScatterState.first tag p starts)
  have step (i : Fin l.rows) (t : Bank w) (mt : Memory w) (h : I i.val (.ofWords t mt)) :
      BoundedRun pub macros scatterStep t mt scatterStep.slots (I (i.val+1)) := by
    obtain ⟨rd,idx,r0,prev⟩ := h
    have cursor := (prev.cursor (tag i)).trans (dest_val tag i).symm
    apply (scatterStep_run pub macros l tag p fit i t mt rd idx (prev.other.input fit input) cursor).mono le_rfl
    rintro z ⟨idx',low,mem⟩
    refine ⟨?_,idx',(low 0 (by decide)).trans r0,mem ▸ prev.next tag p fit i⟩
    rcases rd with ⟨a,b,c,d,e,f⟩
    exact ⟨(low 2 (by decide)).trans a,(low 3 (by decide)).trans b,(low 4 (by decide)).trans c,
      (low 5 (by decide)).trans d,(low 6 (by decide)).trans e,(low 7 (by decide)).trans f⟩
  apply (forEach_run pub macros 13 3 scatterStep l.rows scatterStep.slots I s m init
    (fun _ _ h => ⟨h.2.1,h.1.2.1⟩) step).mono le_rfl
  exact fun _ h => ⟨h.1,h.2.2.1,h.2.2.2⟩

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexAllocation

/-! # Physical label-index initialization from disjoint arrays and total width bounds -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Widening a prefix and its nonnegative weights can only increase its volume. -/
theorem sumWidth_le {f g : ℕ → ℕ} {i j : ℕ} (hij : i ≤ j) (h : ∀ k < j, f k ≤ g k) :
    sumWidth f i ≤ sumWidth g j := by
  induction j generalizing i with
  | zero =>
    have eq : i = 0 := by omega
    simp [eq,sumWidth]
  | succ j ih =>
    by_cases eq : i = j+1
    · subst i
      exact Nat.add_le_add (ih le_rfl (fun k hk => h k (by omega))) (h j (by omega))
    · exact (ih (by omega) (fun k hk => h k (by omega))).trans (Nat.le_add_right ..)

/-- Physical word bounds on the allocated directory and the two aggregate input volumes. -/
structure Fits (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop where
  /-- Address of the end of the final allocated array. -/
  addresses : l.dataMean+l.labels ≤ 2^w
  /-- Sum of cable widths including any absorbed row. -/
  cableWidth : sumWidth (Cable.width ∘ cableAt l m) l.cableCount < 2^w
  /-- Sum of all delivery widths. -/
  dataWidth : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount < 2^w
  /-- Largest scaled initial demand. -/
  dataScaled : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels < 2^w

/-- The declared array allocations and input volumes bound every intermediate
address, subtotal and scaled mean, without any execution-dependent assumption. -/
theorem room_of_fits (l : Layout) (m : ℕ → ℕ) (w : ℕ) (al : Allocated l)
    (ep : Endpoints l m) (fit : Fits l w m) : room l w m := by
  let a : Acc := ⟨m,0,0⟩
  have v0 (i : ℕ) (hi : i ≤ l.cells) := Phase.clear.prefix_view l a (fun j b => View l m b j 0 0 0 0)
    (View.empty l m) (fun _ hj _ v => v.clear al hj) hi
  have v1 (i : ℕ) (hi : i ≤ l.cableCount) := Phase.cable.prefix_view l _
    (fun j b => View l m b l.cells j 0 0 0) (v0 _ le_rfl) (fun _ hj _ v => v.cable al ep hj) hi
  have v2 (i : ℕ) (hi : i ≤ l.deliveryCount) := Phase.delivery.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount j 0 0) (v1 _ le_rfl)
    (fun _ hj _ v => v.delivery al ep hj) hi
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    (v2 _ le_rfl) (fun _ _ _ v => v.cableBin al) le_rfl
  have v4 (i : ℕ) (hi : i ≤ l.labels) := Phase.dataBins.prefix_view l _
    (fun j b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) j)
    v3 (fun _ _ _ v => v.dataBin al) hi
  obtain ⟨ac,ad,ah,an,aData,ab⟩ := al
  have endBound := fit.addresses
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro i hi
    exact ⟨by omega,by omega⟩
  · intro i hi
    let e := cableAt l m i
    have v := v1 i hi.le
    have same := v.input.cable ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hs := congrArg Cable.src same
    have hd := congrArg Cable.dst same
    have hw := congrArg Cable.width same
    have ends := ep.cables i hi
    change e.src < l.cells ∧ e.dst < l.cells at ends
    let b := Phase.cable.prefix l (Phase.clear.prefix l a l.cells) i
    change b.mem (l.cables+i*3) = e.src at hs
    change b.mem (l.cables+i*3+1) = e.dst at hd
    change b.mem (l.cables+i*3+2) = e.width at hw
    have low := sumWidth_le (f := liveWidth ∘ cableAt l m) (g := Cable.width ∘ cableAt l m)
      (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply,liveWidth]; split <;> omega)
    have high := (sumWidth_le (f := Cable.width ∘ cableAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.cableWidth
    change sumWidth (Cable.width ∘ cableAt l m) i+e.width < 2^w at high
    refine ⟨by omega,?_,?_,by omega,by omega,?_⟩
    · rw [hs]; omega
    · rw [hd]; omega
    · rw [v.cableTotal,hw]; omega
  · intro i hi
    let d := deliveryAt l m i
    have v := v2 i hi.le
    have same := v.input.delivery ⟨ac,ad,ah,an,aData,ab⟩ hi
    have hd := congrArg Prod.fst same
    have hw := congrArg Prod.snd same
    let b := Phase.delivery.prefix l (Phase.cable.prefix l (Phase.clear.prefix l a l.cells) l.cableCount) i
    change b.mem (l.deliveries+i*7+4) = d.1 at hd
    change b.mem (l.deliveries+i*7+6) = d.2 at hw
    have hc : d.1 < l.cells := ep.deliveries i hi
    have low := sumWidth_le (f := fun j => if (deliveryAt l m j).1 = d.1 then (deliveryAt l m j).2 else 0)
      (g := Prod.snd ∘ deliveryAt l m) (i := i) le_rfl (fun _ _ => by simp only [Function.comp_apply]; split <;> omega)
    have high := (sumWidth_le (f := Prod.snd ∘ deliveryAt l m) hi (fun _ _ => le_rfl)).trans_lt fit.dataWidth
    change sumWidth (Prod.snd ∘ deliveryAt l m) i+d.2 < 2^w at high
    refine ⟨by omega,?_,?_,?_⟩
    · rw [hd]; omega
    · rw [hd,hw,v.data _ hc]; omega
    · rw [hw,v.dataTotal]; exact high
  · intro i hi
    change l.cableMean+i < 2^w
    omega
  · intro i hi
    have v := v4 i hi.le
    exact ⟨by omega,v.dataTotal ▸ fit.dataScaled⟩

/-- From the actual frame and input rows, the physical program produces both
oriented linked lists, aggregate cell demands, and scaled initial moments with
a linear native tick bound. -/
theorem initializeDirectory {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → Allocated l → Endpoints l (readings m) →
    Fits l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (fun z => let a : Acc := ⟨z.mem,z.reg 18,z.reg 19⟩
        View l (readings m) a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels) := by
  intro l hf hz al ep fit
  apply (program_runs pub macros s m hf hz (room_of_fits l _ w al ep fit)).mono le_rfl
  intro z h
  have eq : Acc.mk z.mem (z.reg 18) (z.reg 19) = image l (readings m) := by
    rw [h.2.2.2,h.2.1,h.2.2.1]
  rw [eq]
  exact image_view l _ al ep

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISARealization

/-! # Physical execution of the complete sparse label scan

The hypotheses refer only to the decoded frame, incidence lists, and the unbounded
natural memory images. The conclusion runs the single fixed instruction table with
arbitrary initial registers and reads back every chosen label and final bin word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Natural-word room for the reachable label and mean tables, including separation
of the output label array from all cache writes. -/
structure Frame.Fitted (p : Frame) (w z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) : Prop where
  /-- Number of legal labels. -/
  alphabet : p.Z = z+1
  /-- Last counted bin ordinal fits in a word. -/
  count : p.Z^2+p.Z < 2^w
  /-- Addresses of the final chosen labels. -/
  labels : ∀ c < p.cells, p.labels+c < 2^w
  /-- The label array is disjoint from the conditional-mean cache. -/
  distinct : ∀ c < p.cells, ∀ i < p.Z^2+p.Z, p.labels+c ≠ p.cacheAddr i
  /-- All candidate queries are safe on the natural prefix image. -/
  trials : ∀ c < p.cells, ∀ v : Fin (z+1),
    PassRoom p w c v.val (p.prefix z rows m c) (rows c) false
  /-- Updating the winning cache preserves its own incident input arrays. -/
  commits : ∀ c < p.cells, let t := p.prefix z rows m c
    PassRoom p w c (p.winner z c t (rows c)).val t (rows c) true

private theorem commit_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v : ℕ) (s : Bank w) (m : Memory w) (rows : List Incident)
    (h : p.registers s) (hc : (s 1).val = c) (hv : (s 2).val = v)
    (room : PassRoom p w c v (readings m) rows true) :
    ∃ tr t mt, Runs pub macros commit s m tr t mt ∧ traceCost tr ≤ p.passTicks rows ∧
      p.registers t ∧ readings mt = (p.bins c v (readings m) rows).image (readings m) (p.Z^2+p.Z) := by
  obtain ⟨tr,t,mt,run,cost,_,_,mem⟩ := framePass_run pub macros true p c v s m rows h hc hv
    room.room room.same room.fit
  exact ⟨_,_,_,run,cost,p.registers_run h run (by decide),mem⟩

private theorem readings_update {w : ℕ} (m : Memory w) (k : ℕ) (v : Word w) :
    readings (Function.update m k v) = Function.update (readings m) k v.val := by
  funext j
  by_cases eq : j = k <;> simp [readings,eq]

private theorem assignment {w z : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (rows : ℕ → List Incident) (m₀ : ℕ → ℕ) (fit : p.Fitted w z rows m₀) :
    let pref := p.prefix z rows m₀
    let score := fun c (v : Fin (z+1)) => p.score c (pref c) (rows c) v.val
    AssignmentPass pub macros candidate commit p.cells p.labels
      (fun c => p.passTicks (rows c)+1) (fun c => p.passTicks (rows c)) score p.registers
      (fun c m => readings m = pref c) (fun c m => readings m = p.updated z c (pref c) (rows c)) := by
  intro pref score
  refine ⟨fun s h => ⟨h 19 (by decide), h 20 (by decide), h 21 (by decide)⟩,?_,fit.labels,?_,
    by decide,?_,?_⟩
  · intro s h k hk u
    apply p.registers_update h
    rcases hk with rfl|rfl|rfl <;> decide
  · intro c hc m image
    refine ⟨fun s h => ⟨(h.1 0 (by decide)).trans fit.alphabet, h.1 20 (by decide),h.1 23 (by decide)⟩,
      ?_,?_,?_⟩
    · intro s hs k hk u
      have off : k ∉ params := by rcases hk with rfl|rfl|rfl <;> decide
      have ne : (1 : Reg) ≠ k := by rcases hk with rfl|rfl|rfl <;> decide
      exact ⟨p.registers_update hs.1 off u,by rw [Function.update_of_ne ne]; exact hs.2⟩
    · intro k hk
      rcases hk with rfl|rfl|rfl <;> decide
    · intro v s hs hv
      obtain ⟨tr,t,run,cost,ht,cell,result⟩ := candidate_run pub macros p c v s m (rows c)
        hs.1 hs.2 hv (image ▸ fit.trials c hc v)
      rw [image] at result
      exact ⟨_,_,run,cost,⟨ht,cell⟩,result⟩
  · intro c hc s m hs cell image hv
    let v := p.winner z c (pref c) (rows c)
    change (s 2).val = v.val at hv
    obtain ⟨tr,t,mt,run,cost,ht,mem⟩ := commit_run pub macros p c v s m (rows c) hs cell hv
      (image ▸ fit.commits c hc)
    refine ⟨_,_,_,run,cost,ht,by simpa only [image,Frame.updated,v] using mem,?_⟩
    intro j hj
    apply Fin.ext
    change readings mt (p.labels+j) = readings m (p.labels+j)
    rw [mem]
    exact PassBins.image_off _ _ _ _ (fun i hi => fit.distinct j (hj.trans hc) i hi)
  · intro c _ m after v hv
    rw [readings_update,after,hv]
    rfl

/-- The actual native table returns the complete memory image, including the same first
minimizer as the unbounded natural calculation for each visited cell. The upper bound
counts the linked visits, arithmetic, all trials and commits, and frame reads. -/
theorem program_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (z : ℕ) (rows : ℕ → List Incident) (s : Bank w) (m : Memory w)
    (hf : (pub 0).val+56 < 2^w)
    (fit : (Frame.decode (pub 0).val (readings m)).Fitted w z rows (readings m)) :
    let p := Frame.decode (pub 0).val (readings m)
    let pref := p.prefix z rows (readings m)
    ∃ tr t mt, Runs pub macros program s m tr t mt ∧
      traceCost tr ≤ assignmentTicks setup.slots z p.cells (fun c => (rows c).length) ∧
      (t 1).val = p.cells ∧ readings mt = pref p.cells ∧
      ∀ c < p.cells, (mt (p.labels+c)).val = (p.winner z c (pref c) (rows c)).val := by
  intro p pref
  obtain ⟨gs,b,load,setupCost,params,zero⟩ := setup_run pub macros s m hf fit.count
  have ctx := assignment pub macros p rows (readings m) fit
  obtain ⟨fs,t,mt,run,cost,_,cells,mem,labels⟩ := assign_run ctx (c := 0) (Nat.zero_le _)
    b m params zero rfl (fun _ hj => (Nat.not_lt_zero _ hj).elim)
  refine ⟨_,t,mt,load.seq run,?_,cells,mem,labels⟩
  unfold assignmentTicks
  apply (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add setupCost ?_)
  have hz : p.Z = z+1 := fit.alphabet
  simpa only [Frame.passTicks,hz,scoreTicks,commitTicks,Nat.add_assoc] using cost

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
