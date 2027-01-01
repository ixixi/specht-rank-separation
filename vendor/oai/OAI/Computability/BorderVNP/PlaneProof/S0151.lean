module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0142
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0141
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0083
public import OAI.Computability.BorderVNP.PlaneProof.S0137

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSuppliedOffsets

/-! # Actual supplied offsets and sizes for the routing directory

A second batched lookup resolves each endpoint's private-region end from its
current cell label. Subtraction computes a relative supplied-slot address for
every cable end and every grouped external port. The per-cell count is the
difference of the supplied and private end markers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SuppliedOffsets

open Crossing PackedHistogram ParseBatchSort VPVNP.VerifierNetwork CellAddressCircuit CellAddressViews
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0050 (formula eval_formula formula_size)
open scoped Classical

variable {s m n C d k w : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Joint (s m n C k w : ℕ) := (View s m n C × Fin w) ⊕ (End m n × Fin k)
private abbrev Pins (s m n C k w : ℕ) := Joint s m n C k w ⊕ (End m n × Fin w)

private noncomputable def joint : Frame σ (Joint s m n C k w) := parallelFrame (CellAddressViews.frame F) (labels F)

private def marker (r : Fin 3) (c : Fin C) (j : Fin w) : Expr (Joint s m n C k w) :=
  .input (.inl (.inr (.inr (r,c)),j))

private def query (e : End m n) (j : Fin k) : Expr (Joint s m n C k w) := .input (.inr (e,j))

private noncomputable def fetch (codes : Fin C ↪ Fin (2^k)) :
    Frame (Joint s m n C k w) (End m n × Fin w) :=
  PackedLookup.lookup (layout (Fin C) (End m n)) codes (marker 1) query

private noncomputable def prepared : Frame σ (Pins s m n C k w) :=
  ((fetch F.cells).withInput).subst (joint F)

/-- Output numbers are endpoint-relative slots followed by per-cell supplied sizes. -/
abbrev Result (m n C : ℕ) := End m n ⊕ Fin C

private def operand (i : Result m n C) : Fin w ⊕ Fin w → Expr (Pins s m n C k w)
  | .inl j => .input (.inl (.inl (i.elim Sum.inl (fun c => .inr (.inr (2,c))),j)))
  | .inr j => .input (i.elim (fun e => .inr (e,j)) (fun c => .inl (.inl (.inr (.inr (1,c)),j))))

private def relative (i : Result m n C × Fin w) : Expr (Pins s m n C k w) :=
  plugExpr (operand i.1) (formula w Word.Op.sub i.2)

/-- Fixed shared Boolean program for every requested supplied slot and cell size. -/
noncomputable def frame : Frame σ (Result m n C × Fin w) := (prepared F).step relative

private theorem difference (x : σ → Bool) (i : Result m n C) :
    let y := (prepared F).eval x
    let z (a : Fin w ⊕ Fin w) := (operand i a).eval y
    value (fun j => (frame F).eval x (i,j)) = value (z ∘ Sum.inl) - value (z ∘ Sum.inr) := by
  intro y z
  simp only [frame,Frame.step_eval,relative,plugExpr_eval]
  exact eval_formula w Word.Op.sub z ((Nat.sub_le ..).trans_lt (value_lt _))

/-- The public relative offset uses precisely the private-end marker of the
owner resolved by the physical site-pointer lookup. -/
theorem endpoint_value (x : σ → Bool) (e : End m n) (c : Fin C)
    (owner : (data F x).loc e = (F.cells c).val) :
    value (fun j => (frame F).eval x (.inl e,j)) = suppliedSlot F x c (.inl e) 0 := by
  have addr : wordValue ((joint F).eval x) (query e) = (F.cells c).val := by
    simpa [joint,query,wordValue,StatementCircuit.Expr.eval,data] using owner
  have selected := PackedLookup.lookup_value (layout (Fin C) (End m n)) F.cells
    (marker (s:=s) (w:=w) 1) query ((joint F).eval x) e c addr
  rw [difference]
  simp only [Function.comp_def,operand,Sum.elim_inl,StatementCircuit.Expr.eval,
    prepared,Frame.subst_eval,Frame.withInput_eval_inl,Frame.withInput_eval_inr,
    joint,parallelFrame_eval_inl,suppliedSlot,Nat.add_zero]
  apply congrArg (_ - ·)
  simpa only [fetch,wordValue,marker,StatementCircuit.Expr.eval,joint,parallelFrame_eval_inl] using selected

/-- The size of a cell's supplied bank uses its exact two exported markers. -/
theorem size_value (x : σ → Bool) (c : Fin C) :
    value (fun j => (frame F).eval x (.inr c,j)) =
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (2,c)),j)) -
      value (fun j => (CellAddressViews.frame F).eval x (.inr (.inr (1,c)),j)) := by
  rw [difference]
  simp [operand,StatementCircuit.Expr.eval,Function.comp_def,prepared,joint]

/-- Sparse lookup and fixed-width subtraction are linear in padded row count
times a polynomial in the encoded address and offset widths. -/
theorem frame_size :
    let z := Nat.clog 2 (C+((m+m)+n))
    (frame F).size ≤ (CellAddressViews.frame F).size+(labels F).size+
      2^z*((k+1+w)+((w+z)+1+k)+z^2*(24*((w+z)+1+k)+1)+w*(60*k+16*w+33)+z^2*(24*(w+z)+1))+
      (((m+m)+n)+C)*w*(100*(w+1)) := by
  intro z
  have sub (i : Result m n C × Fin w) : (relative (s:=s) (k:=k) i).size ≤ 100*(w+1) := by
    have tiny (j : Fin w ⊕ Fin w) : (operand (s:=s) (k:=k) i.1 j).size ≤ 1 := by cases j <;> exact le_rfl
    exact (plugExpr_size _ _ (by decide : 1 ≤ 1) tiny).trans (by simpa using formula_size w Word.Op.sub i.2)
  have q := queries_size (layout (Fin C) (End m n)) (fun u => fixed (F.cells u))
    (marker (s:=s) (w:=w) 1) (query (m:=m) (n:=n)) 1 (by decide)
    (fun _ _ => le_rfl) (fun _ _ => le_rfl) (fun _ _ => le_rfl)
  have h := Frame.step_size_le (prepared F) relative _ sub
  simp only [Result,End,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,prepared,Frame.subst_size,
    Frame.withInput_size,joint,parallelFrame_size,fetch,PackedLookup.lookup] at h
  simp only [End,Fintype.card_fin,Fintype.card_sum,Nat.mul_one] at q
  change (frame F).size ≤ _ at h
  dsimp only [z]
  omega

end Packing.SuppliedOffsets

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCableTriples

/-! # Exporting the three cable words for the cube chooser

The source and destination cells come from the batched lookup of the actual site
pointers. The last word is the compressed width. Empty and cell-internal cables
produce the canonical zero triple. Thus neither can add nodes to a cell's incidence
list, and surviving edges retain their stable physical edge order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0058 (extend extend_value extend_map)
open scoped Classical

variable {s m n C d k w b : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

private abbrev Work (σ : Type*) (m n k : ℕ) := σ ⊕ (End m n × Fin k)
private def label (e : Fin m) (left : Bool) (j : Fin k) : Expr (Work σ m n k) :=
  .input (.inr (.inl (if left then .inl e else .inr e),j))
private def width (e : Fin m) (j : Fin w) : Expr (Work σ m n k) := .input (.inl (F.edgeWidth e j))

private def live (e : Fin m) : Expr (Work σ m n k) :=
  ((eqWord (label e true) (label e false)).not).and ((eqWord (width F e) (fun _ => .const false)).not)

private def pad {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) : Fin b → Expr ι :=
  fun j => extend (.const false) xs (b-a) (Fin.cast (by omega) j)

private theorem pad_value {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι) (x : ι → Bool) :
    wordValue x (pad h xs) = wordValue x xs := by
  have castValue (v : ℕ) (eq : b = a+v) :
      wordValue x (fun j : Fin b => extend (.const false) xs v (Fin.cast eq j)) = wordValue x xs := by
    subst b
    have eq := extend_map (fun e : Expr ι => e.eval x) (.const false) xs v
    change value ((fun e : Expr ι => e.eval x) ∘ extend (.const false) xs v) = _
    rw [eq]
    exact extend_value _ _
  exact castValue (b-a) (by omega)

private theorem pad_size {a b : ℕ} {ι : Type*} (h : a ≤ b) (xs : Fin a → Expr ι)
    (hs : ∀ j, (xs j).size = 1) (j : Fin b) : (pad h xs j).size = 1 := by
  have eq := extend_map (fun e : Expr ι => e.size) (.const false) xs (b-a)
  have one : (fun e : Expr ι => e.size) ∘ xs = fun _ => 1 := funext hs
  rw [one] at eq
  have all (v : ℕ) (j : Fin (a+v)) : extend 1 (fun _ : Fin a => (1 : ℕ)) v j = 1 := by
    induction v with
    | zero => rfl
    | succ v ih => exact Fin.cases rfl ih j
  exact (congrFun eq _).trans (all ..)

private def column (hk : k ≤ b) (hw : w ≤ b) (i : Fin m) (c : Fin 3) : Fin b → Expr (Work σ m n k) :=
  if c = 0 then pad hk (label i true) else if c = 1 then pad hk (label i false) else pad hw (width F i)

private def masked (hk : k ≤ b) (hw : w ≤ b) (p : (Fin m × Fin 3) × Fin b) : Expr (Work σ m n k) :=
  (live F p.1.1).and (column F hk hw p.1.1 p.1.2 p.2)

/-- The exported rows form a contiguous, row-major array of triples. -/
noncomputable def frame (hk : k ≤ b) (hw : w ≤ b) : Frame σ (Fin (m*3) × Fin b) :=
  ((labels F).withInput.step (masked F hk hw)).select fun ij => (finProdFinEquiv.symm ij.1,ij.2)

/-- Word offset in the flat cable array. -/
def index (i : Fin m) (c : Fin 3) : Fin (m*3) := finProdFinEquiv (i,c)

/-- Cable word offset is three times the stable row plus its column. -/
theorem index_val (i : Fin m) (c : Fin 3) : (index i c).val = i.val*3+c.val := by
  change c.val+3*i.val = _
  omega

/-- Decode the numerical triple from the genuine physical cell lookup and width column. -/
noncomputable def row (x : σ → Bool) (i : Fin m) : Cube.LabelIndex.Cable :=
  let a := data F x
  let l := a.loc (.inl (.inl i))
  let r := a.loc (.inl (.inr i))
  if l = r ∨ a.edge i = 0 then ⟨0,0,0⟩ else ⟨l,r,a.edge i⟩

/-- Interpret each of the three output words in the native ABI. -/
def get (r : Cube.LabelIndex.Cable) (c : Fin 3) := if c=0 then r.src else if c=1 then r.dst else r.width

private theorem zero_value : ∀ a, value (fun _ : Fin a => false) = 0
  | 0 => rfl
  | a+1 => by simp [value,zero_value a]

/-- Every output word has the value specified by the original cable directory. -/
theorem frame_value (hk : k ≤ b) (hw : w ≤ b) (x : σ → Bool) (i : Fin m) (c : Fin 3) :
    value (fun j => (frame F hk hw).eval x (index i c,j)) = get (row F x i) c := by
  let y := (labels F).withInput.eval x
  let a := data F x
  have hl : wordValue y (label i true) = a.loc (.inl (.inl i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have hr : wordValue y (label i false) = a.loc (.inl (.inr i)) := by
    simp [y,a,wordValue,label,StatementCircuit.Expr.eval,data]
  have he : wordValue y (width F i) = a.edge i := by
    simp [y,a,wordValue,width,StatementCircuit.Expr.eval,data,Function.comp_def]
  have hz : wordValue y (fun _ : Fin w => .const false) = 0 := zero_value w
  have flag : (live F i).eval y = true ↔ ¬ (a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0) := by
    simp only [live,StatementCircuit.Expr.eval,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,
      eqWord_eval,hl,hr,he,hz,not_or]
  simp only [frame,Frame.select_eval,index,Equiv.symm_apply_apply,Frame.step_eval,masked,
    StatementCircuit.Expr.eval]
  change value (fun j => (live F i).eval y && (column F hk hw i c j).eval y) = get (row F x i) c
  by_cases h : a.loc (.inl (.inl i)) = a.loc (.inl (.inr i)) ∨ a.edge i = 0
  · have hfalse := Bool.eq_false_iff.mpr (fun ht => flag.mp ht h)
    simp only [hfalse,Bool.false_and,zero_value]
    have rowEq : row F x i = ⟨0,0,0⟩ := ite_eq_left h
    simp [rowEq,get]
  · rw [show (live F i).eval y = true from flag.mpr h]
    have rowEq : row F x i = ⟨a.loc (.inl (.inl i)),a.loc (.inl (.inr i)),a.edge i⟩ := ite_eq_right h
    simp only [Bool.true_and,rowEq]
    change wordValue y (column F hk hw i c) = _
    fin_cases c <;> simp [column,get,pad_value,hl,hr,he]

/-- The export is linear in the number of sparse rows, times the word arithmetic
widths. The only nonlocal step is the shared batched endpoint lookup. -/
theorem frame_size (hk : k ≤ b) (hw : w ≤ b) :
    (frame F hk hw).size ≤ labelBound s m n d k + (m*3)*b*(30*k+30*w+11) := by
  have hs (i : Fin m) : (live F i).size ≤ 30*k+30*w+9 := by
    have a := eqWord_size (label (σ:=σ) (k:=k) (n:=n) i true) (label i false) (fun _ => le_rfl) (fun _ => le_rfl)
    have b := eqWord_size (width F i) (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [live,StatementCircuit.Expr.size]; omega
  have bound (p : (Fin m × Fin 3) × Fin b) : (masked F hk hw p).size ≤ 30*k+30*w+11 := by
    have hcol : (column F hk hw p.1.1 p.1.2 p.2).size = 1 := by
      unfold column
      split <;> first | apply pad_size _ _ (fun _ => rfl) | (split <;> apply pad_size _ _ (fun _ => rfl))
    simp only [masked,StatementCircuit.Expr.size,hcol]
    have := hs p.1.1
    omega
  have hh := Frame.step_size_le (labels F).withInput (masked F hk hw) _ bound
  simp only [Frame.withInput_size,Fintype.card_prod,Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (labels_size F) _)

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAOffsetLoops

/-! # Iterating the partner-prefix calculation over all three team coordinates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- The single-partner instruction fragment returns the next prefix and cursor and
writes precisely the prefix at the current triple address. -/
def PartnerKernel {w : ℕ} (l : TableLayout) (row : ℕ → TableRow)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) : Prop :=
  ∀ (u v j : ℕ), u < l.teams → v < l.teams → j < l.teams → ∀ (s : Bank w) (m : Memory w),
    l.ready (.ofWords s m) → (∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i) →
    readings s 21 = u → readings s 22 = v → readings s 23 = j →
    readings s 20 = l.legPrefix row u v j →
    BoundedRun pub macros tabulatePartner s m tabulatePartner.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j+1 ∧
        z.reg 20 = l.legPrefix row u v (j+1) ∧
        z.mem = Function.update (readings m) (tripleIndex l.offsets l.teams u v j) (l.legPrefix row u v j))

variable {w : ℕ} {l : TableLayout} {row : ℕ → TableRow} {old : ℕ → ℕ}
  {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private def Inner (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v j : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧ z.reg 23 = j ∧ z.reg 20 = l.legPrefix row u v j ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams+j) (u*l.teams+v)

private def Middle (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u v : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v ∧
    OffsetMemory l row old z.mem ((u*l.teams+v)*l.teams) (u*l.teams+v)

private def Outer (l : TableLayout) (row : ℕ → TableRow) (old : ℕ → ℕ) (u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.reg 21 = u ∧ OffsetMemory l row old z.mem (u*l.teams*l.teams) (u*l.teams)

private theorem inner_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Inner l row old u v 0 (.ofWords s m)) :
    BoundedRun pub macros (.whileLt 23 3 tabulatePartner) s m
      (l.teams*(tabulatePartner.slots+1)+1) (Inner l row old u v l.teams) := by
  have inc (j : ℕ) (hj : j < l.teams) (t : Bank w) (mt : Memory w)
      (inv : Inner l row old u v j (.ofWords t mt)) :
      BoundedRun pub macros tabulatePartner t mt tabulatePartner.slots (Inner l row old u v (j+1)) := by
    obtain ⟨hr,hr21,hr22,hr23,hr20,hm⟩ := inv
    have hw i hi := (hm.width ha hi).trans (hwidth i hi)
    apply (step u v j hu hv hj t mt hr hw hr21 hr22 hr23 hr20).mono le_rfl
    rintro z ⟨hready,h21,h22,h23,h20,hmem⟩
    refine ⟨hready,h21,h22,h23,h20,?_⟩
    rw [hmem]
    simpa only [NatState.ofWords, Nat.add_assoc] using hm.store_front hu hv hj ha
  exact run_counted_loop pub macros 23 3 _ l.teams tabulatePartner.slots (Inner l row old u v)
    (fun _ _ hi => ⟨hi.2.2.2.1, hi.1 3 (by decide)⟩) inc 0 (Nat.zero_le _) s m h

/-- Time allowance for processing one oriented pair of teams, including both loop resets. -/
def legCost (R : ℕ) := 1+(1+((R*(tabulatePartner.slots+1)+1)+legTail.slots))

private theorem leg_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u v : ℕ} (hu : u < l.teams) (hv : v < l.teams)
    (s : Bank w) (m : Memory w) (h : Middle l row old u v (.ofWords s m)) :
    BoundedRun pub macros tabulateLeg s m (legCost l.teams) (Middle l row old u (v+1)) := by
  obtain ⟨hr,h21,h22,hm⟩ := h
  apply (reset_cursor pub macros 20 (by decide) s m hr).seq
  rintro t mt ⟨hr',h20,p₁,m₁⟩
  apply (reset_cursor pub macros 23 (by decide) t mt hr').seq
  rintro t' mt' ⟨hr'',h23,p₂,m₂⟩
  have i21 := (p₂ 21 (by decide)).trans ((p₁ 21 (by decide)).trans h21)
  have i22 := (p₂ 22 (by decide)).trans ((p₁ 22 (by decide)).trans h22)
  have start : Inner l row old u v 0 (.ofWords t' mt') := by
    refine ⟨hr'',i21,i22,h23,?_,?_⟩
    · simpa [TableLayout.legPrefix] using (p₂ 20 (by decide)).trans h20
    · change OffsetMemory l row old (readings mt') _ _
      change readings mt' = readings mt at m₂
      change readings mt = readings m at m₁
      rw [Nat.add_zero, m₂, m₁]
      exact hm
  apply (inner_run ha hwidth step hu hv t' mt' start).seq
  rintro t₁ m₃ ⟨hr₁,h₂₁,h₂₂,_,h₂₀,hm₁⟩
  apply (legTail_image pub macros t₁ m₃ hr₁ ha hu hv h₂₁ h₂₂ h₂₀).mono le_rfl
  rintro z ⟨hrz,rz21,rz22,mz⟩
  refine ⟨hrz,rz21,rz22,?_⟩
  rw [mz, ← Nat.add_assoc, Nat.add_mul, Nat.one_mul]
  exact hm₁.store_total hu hv ha

private def oneEndpoint : Code := .block [.copy 22 0, .whileLt 22 3 tabulateLeg, .binary .add 21 21 1]

/-- Tick allowance for completing all relays of one endpoint. -/
def endpointCost (R : ℕ) := 1+((R*(legCost R+1)+1)+1)

private theorem endpoint_run (ha : l.Allocated w)
    (hwidth : ∀ i < l.teams^2, old (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) {u : ℕ} (hu : u < l.teams)
    (s : Bank w) (m : Memory w) (h : Outer l row old u (.ofWords s m)) :
    BoundedRun pub macros oneEndpoint s m (endpointCost l.teams) (Outer l row old (u+1)) := by
  obtain ⟨hr,h21,hm⟩ := h
  apply (reset_cursor pub macros 22 (by decide) s m hr).seq
  rintro t mt ⟨hr',h22,p₁,m₁⟩
  have start : Middle l row old u 0 (.ofWords t mt) := by
    refine ⟨hr', (p₁ 21 (by decide)).trans h21, h22, ?_⟩
    change OffsetMemory l row old (readings mt) _ _
    change readings mt = readings m at m₁
    rw [m₁]
    simpa only [Nat.add_zero,NatState.ofWords] using hm
  have loop := run_counted_loop pub macros 22 3 tabulateLeg l.teams (legCost l.teams)
    (Middle l row old u) (fun _ _ z => ⟨z.2.2.1,z.1 3 (by decide)⟩)
    (fun _ hv _ _ z => leg_run ha hwidth step hu hv _ _ z) 0 (Nat.zero_le _) t mt start
  apply loop.seq
  rintro t' mt' ⟨hr'',h₂₁,_,hm'⟩
  apply (advance_cursor pub macros 21 (by decide) t' mt' u hr'' h₂₁
    (lt_of_le_of_lt (show u+1 ≤ l.teams from hu) ha.teamsFit)).mono le_rfl
  rintro z ⟨hrz,rz,_,mz⟩
  refine ⟨hrz,rz,?_⟩
  rw [mz,Nat.add_mul,Nat.one_mul]
  exact hm'

/-- End-to-end native iteration of the certified one-partner instruction block,
with both output tables complete and all other words preserved. -/
theorem offsetPass_of_partnerKernel (s : Bank w) (m : Memory w) (ha : l.Allocated w)
    (hready : l.ready (.ofWords s m))
    (hwidth : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (step : PartnerKernel l row pub macros) :
    BoundedRun pub macros offsetPass s m (128*(l.teams+1)^3) (fun z =>
      l.ready z ∧ (∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
        z.mem (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j) ∧
      (∀ u < l.teams, ∀ v < l.teams,
        z.mem (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams) ∧
      ∀ i, ¬l.contains .offsets i → ¬l.contains .used i → z.mem i = readings m i) := by
  let old := readings m
  have r := (reset_cursor pub macros 21 (by decide) s m hready).seq (Q := Outer l row old l.teams)
    (b := Code.whileLt 21 3 oneEndpoint) (t := l.teams*(endpointCost l.teams+1)+1) (by
      rintro t mt ⟨hr,h21,_,hm⟩
      have start : Outer l row old 0 (.ofWords t mt) := by
        refine ⟨hr,h21,?_⟩
        change OffsetMemory l row old (readings mt) _ _
        change readings mt = readings m at hm
        simpa [hm,old] using (OffsetMemory.empty (l := l) (row := row) (old := readings m))
      exact run_counted_loop pub macros 21 3 oneEndpoint l.teams (endpointCost l.teams)
        (Outer l row old) (fun _ _ z => ⟨z.2.1,z.1 3 (by decide)⟩)
        (fun _ hu _ _ z => endpoint_run ha hwidth step hu _ _ z) 0 (Nat.zero_le _) t mt start)
  apply r.mono
  · have hp : tabulatePartner.slots ≤ 100 := by decide
    have ht : legTail.slots ≤ 10 := by decide
    dsimp only [endpointCost,legCost]
    nlinarith only [Nat.mul_le_mul_left (l.teams^3) hp, Nat.mul_le_mul_left (l.teams^2) ht]
  · rintro z ⟨hr,_,hm⟩
    refine ⟨hr,fun u hu v hv j hj => hm.front u hu v hv j hj ?_,
      fun u hu v hv => hm.total u hu v hv ?_,hm.other⟩
    · simpa [pow_succ] using tripleKey_bound hu hv hj
    · simpa [pow_two] using pairKey_bound hu hv

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressExecution

/-! # Private wire guessing with uniquely forced site staging words

The actual sparse bytecode guesses one flat vector. Splitting that vector at
the private wire end realizes a pair of compact vectors. Whenever all the
staging checks force one word at each site, the bytecode therefore sums the
original local table product once for each wire assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing CellSparse CellMacro
open scoped Classical

private def splitGuess (m n : ℕ) : (Fin m → Bool) × (Fin n → Bool) ≃ (Fin (m+n) → Bool) where
  toFun p := Fin.append p.1 p.2
  invFun f := (fun i => f (Fin.castAdd n i),fun i => f (Fin.natAdd m i))
  left_inv p := by ext i <;> simp
  right_inv f := by
    funext i
    cases i using Fin.addCases <;> simp

variable {D m n s : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (aux : N.Site → ℕ)

/-- Local sparse bytecode sums precisely the product on the true shared wires, provided
its records check the site staging values and evaluate the constituent site tables. -/
theorem program_factor (dir : Directory) (table : N.Tables ℤ)
    (x : Fin (suppliedSize N cell c) → Bool)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (check : ∀ g a, dir.weight (lookup (bank N cell c aux g a x)) =
      if siteWords N cell c siteID aux a = expected g then factor N cell c edgeID portID table g x else 0)
    (env : List ℕ) :
    value ((dir.program (externalBase N cell c aux)).expand env) ⟨true,false⟩ (List.ofFn x) =
      ∑ g, factor N cell c edgeID portID table g x := by
  rw [Directory.value_program,externalBase,
    ← (splitGuess (guessedSize N cell c) (siteSize N cell c aux)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ g, ∑ a, dir.weight (lookup (List.ofFn (Fin.append g a) ++ List.ofFn x))) = _
  simp only [List.ofFn_fin_append,List.append_assoc]
  change (∑ g, ∑ a, dir.weight (lookup (bank N cell c aux g a x))) = _
  simp only [check]
  exact sum_staged N cell c siteID aux expected _

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end
