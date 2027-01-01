module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.VPVNP.VerifierMachineSplice
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import Mathlib.Data.Fintype.BigOperators
public import OAI.Computability.BorderVNP.PlaneProof.S0020
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.RingTheory.DedekindDomain.IntegralClosure
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFieldCount

/-! # Public exterior cable records at an initial site

Physical fields are named by team, processor, and skipped partner rank.
A block of at most a link width meets at most two such fields. For each
of those fields, the corresponding offsets at the partner meet at most
two of its blocks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F T : Type} {r R : ℕ} (ends : Bool × F ↪ T × (Fin r × Fin R))
variable (literal stride link g : ℕ)

/-- Absolute start of the exterior field, in processor and partner-rank order. -/
def endStart (f : F) (s : Bool) : ℕ :=
  (ends (s,f)).2.1.val * stride + literal + (ends (s,f)).2.2.val * link

/-- One cable descriptor at the indicated end, including the team name of its block. -/
def endBlock (c : Pieces (endStart ends literal stride link) g link) (s : Bool) : T × ℕ :=
  ((ends (s,c.1)).1, if s then c.2.val.2 else c.2.val.1)

/-- Lexicographic processor and partner-rank ordinal. -/
def fieldOrdinal (v : Fin r × Fin R) : ℕ := v.1.val*R + v.2.val

private theorem ordinal_inj : Function.Injective (fieldOrdinal (r := r) (R := R)) := by
  intro v w h
  apply finProdFinEquiv.injective
  apply Fin.ext
  simpa [fieldOrdinal,finProdFinEquiv_apply_val,Nat.add_comm,Nat.mul_comm] using h

private theorem proc_le {v w : Fin r × Fin R} (h : fieldOrdinal v ≤ fieldOrdinal w) : v.1.val ≤ w.1.val := by
  by_contra! hz
  have hx := Nat.mul_le_mul_right R (Nat.succ_le_of_lt hz)
  rw [Nat.succ_mul] at hx
  have := w.2.isLt
  dsimp [fieldOrdinal] at h
  omega

private theorem gap (fits : R*link ≤ stride) (a b : Bool × F) (k : ℕ)
    (h : fieldOrdinal (ends a).2 + k ≤ fieldOrdinal (ends b).2) :
    endStart ends literal stride link a.2 a.1 + k*link ≤ endStart ends literal stride link b.2 b.1 := by
  have hz (x : Bool × F) : endStart ends literal stride link x.2 x.1 =
      fieldOrdinal (ends x).2 * link + (ends x).2.1.val*(stride-R*link) + literal := by
    rcases x with ⟨s,f⟩
    unfold endStart fieldOrdinal
    rw [show stride = (stride-R*link)+R*link from (Nat.sub_add_cancel fits).symm] at ⊢
    rw [Nat.add_sub_cancel]
    ring
  have hl := Nat.mul_le_mul_right link h
  have hp := Nat.mul_le_mul_right (stride-R*link) (proc_le (show fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 by omega))
  rw [Nat.add_mul] at hl
  rw [hz a,hz b]
  omega

private theorem same_block_lt {x y b : ℕ} (hb : 0 < b) (he : x/b = y/b) : x < y+b := by
  have hx := Nat.div_add_mod' x b
  have hy := Nat.div_add_mod' y b
  have hm := Nat.mod_lt x hb
  rw [he] at hx
  omega

private def sample (c : Pieces (endStart ends literal stride link) g link) : Fin link :=
  pieceOffset _ _ c ⟨0,pieceWidth_pos _ _ c⟩

private theorem sample_block (c : Pieces (endStart ends literal stride link) g link) (s : Bool) :
    (endStart ends literal stride link c.1 s + (sample ends literal stride link g c).val)/g =
      (endBlock ends literal stride link g c s).2 := by
  have h := pieceOffset_blocks _ _ c ⟨0,pieceWidth_pos _ _ c⟩
  cases s
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

variable {ends literal stride link g}

/-- One fixed-width block meets at most two successive fields in the actual
processor-major order, including the gap for literal and additional pin fields. -/
theorem field_ordinal_le_succ {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link)
    (he : (endStart ends literal stride link a.2 a.1 + i.val)/g =
      (endStart ends literal stride link b.2 b.1 + j.val)/g) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2+1 := by
  by_contra! h
  have hh := gap ends literal stride link fits b a 2 (by omega)
  have hc := same_block_lt hg he
  have hj := j.isLt
  omega

/-- The public descriptors for positive exterior cables at one site of one
team number at most four. Empty intervals receive no descriptors. -/
theorem ends_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (small : g ≤ link) (u : T) (s : ℕ) :
    (univ.filter fun x : Bool × Pieces (endStart ends literal stride link) g link =>
      endBlock ends literal stride link g x.2 x.1 = (u,s)).card ≤ 4 := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let code (x : A) : Fin 2 × Fin 2 :=
    (⟨fieldOrdinal (ends (x.val.1,x.val.2.1)).2 % 2, Nat.mod_lt _ (by decide)⟩,
     ⟨(endBlock ends literal stride link g x.val.2 (!x.val.1)).2 % 2, Nat.mod_lt _ (by decide)⟩)
  have inj : Function.Injective code := by
    rintro ⟨⟨a,c⟩,ha⟩ ⟨⟨b,d⟩,hb⟩ he
    have hx := congrArg (fun y : Fin 2 × Fin 2 => y.1.val) he
    have hy := congrArg (fun y : Fin 2 × Fin 2 => y.2.val) he
    dsimp only [code] at hx hy
    let i := sample ends literal stride link g c
    let j := sample ends literal stride link g d
    have site : (L c.1 a + i.val)/g = (L d.1 b + j.val)/g :=
      (sample_block _ _ _ _ _ c a).trans ((congrArg Prod.snd (ha.trans hb.symm)).trans
        (sample_block _ _ _ _ _ d b).symm)
    have h₁ := field_ordinal_le_succ (a := (a,c.1)) (b := (b,d.1)) fits hg small site
    have h₂ := field_ordinal_le_succ (a := (b,d.1)) (b := (a,c.1)) fits hg small site.symm
    have hv : fieldOrdinal (ends (a,c.1)).2 = fieldOrdinal (ends (b,d.1)).2 := by omega
    have hteam := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,c.1)).1 = (ends (b,d.1)).1 at hteam
    have hfield := ends.injective (Prod.ext hteam (ordinal_inj hv))
    rcases c with ⟨f,c,hc⟩
    rcases d with ⟨z,d,hd⟩
    change (a,f) = (b,z) at hfield
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have ij := same_block_lt hg site
    have ji := same_block_lt hg site.symm
    change L f a + i.val < L f a + j.val + g at ij
    change L f a + j.val < L f a + i.val + g at ji
    have nr (v w : Fin link) (h : v.val < w.val+g) :
        (L f (!a)+v.val)/g ≤ (L f (!a)+w.val)/g + 1 := by
      rw [← Nat.add_div_right _ hg]
      exact Nat.div_le_div_right (by omega)
    have rem₁ := nr i j (by omega)
    have rem₂ := nr j i (by omega)
    have hi := sample_block ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)
    have hj := sample_block ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)
    change (L f (!a)+i.val)/g = _ at hi
    change (L f (!a)+j.val)/g = _ at hj
    rw [hi,hj] at rem₁ rem₂
    have hremote : (endBlock ends literal stride link g (⟨f,⟨c,hc⟩⟩ : Pieces L g link) (!a)).2 =
      (endBlock ends literal stride link g (⟨f,⟨d,hd⟩⟩ : Pieces L g link) (!a)).2 := by omega
    have hlocal := congrArg Prod.snd (ha.trans hb.symm)
    have hcd : c = d := by
      cases a
      · exact Prod.ext hlocal hremote
      · exact Prod.ext hremote hlocal
    subst d
    rfl
  simpa [A,Fintype.card_subtype] using Fintype.card_le_of_injective code inj

private theorem ordinal_le_of_raw {a b : Bool × F} {i j : Fin link}
    (fits : R*link ≤ stride)
    (he : endStart ends literal stride link a.2 a.1 + i.val =
      endStart ends literal stride link b.2 b.1 + j.val) :
    fieldOrdinal (ends a).2 ≤ fieldOrdinal (ends b).2 := by
  by_contra! h
  have hz := gap ends literal stride link fits b a 1 (by omega)
  have := j.isLt
  omega

/-- All bits in the incident exterior intervals at one team and block together
fit in its actual `g` raw slots. Distinct intervals cannot claim the same bit. -/
theorem width_per_block [Fintype F] [DecidableEq T] (fits : R*link ≤ stride) (hg : 0 < g) (u : T) (s : ℕ) :
    (∑ x : {x : Bool × Pieces (endStart ends literal stride link) g link //
      endBlock ends literal stride link g x.2 x.1 = (u,s)}, pieceWidth _ _ x.val.2) ≤ g := by
  let L := endStart ends literal stride link
  let A := {x : Bool × Pieces L g link // endBlock ends literal stride link g x.2 x.1 = (u,s)}
  let Bits := Σ x : A, Fin (pieceWidth L g x.val.2)
  let pos (x : Bits) := L x.1.val.2.1 x.1.val.1 + (pieceOffset L g x.1.val.2 x.2).val
  let loc (x : Bits) : Fin g := ⟨pos x % g,Nat.mod_lt _ hg⟩
  have addr (x : Bits) : pos x / g = s := by
    have h := pieceOffset_blocks L g x.1.val.2 x.2
    have he := congrArg Prod.snd x.1.property
    rcases x with ⟨⟨⟨a,c⟩,ha⟩,i⟩
    cases a
    · exact (congrArg Prod.fst h).trans he
    · exact (congrArg Prod.snd h).trans he
  have hi : Function.Injective loc := by
    intro x y h
    have hx := Nat.div_add_mod' (pos x) g
    have hy := Nat.div_add_mod' (pos y) g
    have hm := congrArg Fin.val h
    change pos x % g = pos y % g at hm
    rw [addr x,hm] at hx
    rw [addr y] at hy
    have he := hx.symm.trans hy
    rcases x with ⟨⟨⟨a,⟨f,⟨c,hc⟩⟩⟩,ha⟩,i⟩
    rcases y with ⟨⟨⟨b,⟨z,⟨d,hd⟩⟩⟩,hb⟩,j⟩
    let ci : Pieces L g link := ⟨f,⟨c,hc⟩⟩
    let cj : Pieces L g link := ⟨z,⟨d,hd⟩⟩
    change L f a + (pieceOffset L g ci i).val = L z b + (pieceOffset L g cj j).val at he
    have hv := Nat.le_antisymm (ordinal_le_of_raw (a := (a,f)) (b := (b,z)) fits he)
      (ordinal_le_of_raw (a := (b,z)) (b := (a,f)) fits he.symm)
    have ht := congrArg Prod.fst (ha.trans hb.symm)
    change (ends (a,f)).1 = (ends (b,z)).1 at ht
    have hfield := ends.injective (Prod.ext ht (ordinal_inj hv))
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj hfield
    have hoff := Fin.ext (Nat.add_left_cancel he)
    have hcd := (pieceOffset_blocks L g ci i).symm.trans
      ((congrArg (blockPair L g f) hoff).trans (pieceOffset_blocks L g cj j))
    change c = d at hcd
    subst d
    have hij := (pieceOffset_strictMono L g ci).injective hoff
    subst j
    rfl
  simpa [Bits,A,Fintype.card_sigma] using Fintype.card_le_of_injective loc hi

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedScan

/-! # Boolean circuit for segmented prefix sums of sorted wire records

Each row appends just its new sum bits. The input pins and all old sum pins are
retained by wire selection, so their arithmetic gates are shared by later rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {σ : Type*} {k w : ℕ}

/-- Read one unsigned, most-significant-bit-first field in the raw table. -/
def read {σ : Type*} {w : ℕ} (x : σ → Bool) (pins : ℕ → Fin w → σ) (i : ℕ) : ℕ :=
  value (x ∘ pins i)

private def equalKey {ι : Type*} (a b : Fin k → ι) : Expr ι := .and (leExpr a b) (leExpr b a)

private theorem equalKey_eval {ι : Type*} (a b : Fin k → ι) (x : ι → Bool) :
    (equalKey a b).eval x = decide (value (x ∘ a) = value (x ∘ b)) := by
  simp only [equalKey, StatementCircuit.Expr.eval, leExpr_eval]
  by_cases h : value (x ∘ a) = value (x ∘ b)
  · simp [h]
  · simp [h]
    omega

private abbrev Previous (σ : Type*) (rows w : ℕ) := σ ⊕ (Fin rows × Fin w)

private def rowExpr (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (t : ℕ) → Fin w → Expr (Previous σ t w)
  | 0, b => .input (.inl (width 0 b))
  | t+1, b =>
    let flag := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
    let cur := fun i => StatementCircuit.Expr.input (.inl (width (t+1) i))
    let prev := fun i => StatementCircuit.Expr.input (.inr (Fin.last t, i))
    mux flag (addWord cur prev b) (cur b)

private theorem row_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) (b : Fin w) :
    (rowExpr key width t b).size ≤ 60*k+16*w+33 := by
  cases t with
  | zero => simp [rowExpr, StatementCircuit.Expr.size]
  | succ t =>
    have h := sumWord_size_le false
      (fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w)))
      (fun i : Fin w => StatementCircuit.Expr.input (.inr (Fin.last t,i))) 1
      (fun _ => le_rfl) (fun _ => le_rfl) b
    simp only [rowExpr, mux, equalKey, StatementCircuit.Expr.size, leExpr_size, addWord]
    omega

private def retain (t w : ℕ) (row : Fin (t+1) × Fin w) : Previous σ t w ⊕ Fin w :=
  Fin.lastCases (.inr row.2) (fun i => .inl (.inr (i, row.2))) row.1

variable [Fintype σ]

private noncomputable def advance (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (t : ℕ) :
    Frame (Previous σ t w) (Fin (t+1) × Fin w) :=
  (((Frame.initial id).step (rowExpr key width t)).withInput).select (retain t w)

/-- Compile all inclusive per-key prefix totals. Each earlier row remains a live block of wires. -/
noncomputable def scan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) :
    (rows : ℕ) → Frame σ (Fin rows × Fin w)
  | 0 => Frame.initial (fun p => p.1.elim0)
  | t+1 => (advance key width t).subst (scan key width t).withInput

private theorem scan_old (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (i : Fin t) (b : Fin w) :
    (scan key width (t+1)).eval x (i.castSucc,b) = (scan key width t).eval x (i,b) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_castSucc,
    Frame.withInput_eval_inl, Frame.withInput_eval_inr]

private theorem scan_new (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ)
    (t : ℕ) (x : σ → Bool) (b : Fin w) :
    (scan key width (t+1)).eval x (Fin.last t,b) =
      (rowExpr key width t b).eval ((scan key width t).withInput.eval x) := by
  simp only [scan, Frame.subst_eval, advance, Frame.select_eval, retain, Fin.lastCases_last,
    Frame.withInput_eval_inr, Frame.step_eval]
  congr 1
  funext p
  exact Frame.initial_eval id _ p

/-- A table of `rows` wire records needs only `rows*w*(60*k+16*w+33)` Boolean gates. -/
theorem scan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (scan key width rows).size ≤ rows * (w*(60*k+16*w+33)) := by
  induction rows with
  | zero => simp [scan]
  | succ t ih =>
    have h := Frame.step_size_le (Frame.initial (id : Previous σ t w → _))
      (rowExpr key width t) _ (row_size key width t)
    simp only [Frame.initial_size, zero_add, Fintype.card_fin] at h
    simpa only [scan, Frame.subst_size, Frame.withInput_size, advance, Frame.select_size,
      Nat.succ_mul] using Nat.add_le_add ih h

/-- When run totals fit in the output word, every row gives its exact inclusive run total.
No assumption on sorting is needed for this contiguous-run version. -/
theorem scan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (i : Fin rows) : value (fun b => (scan key width rows).eval x (i,b)) =
      segmentTotal (read x key) (read x width) i.val := by
  induction rows with
  | zero => exact i.elim0
  | succ t ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.val_last, scan_new]
      cases t with
      | zero => simp [rowExpr, segmentTotal, StatementCircuit.Expr.eval, read, Function.comp_def]
      | succ t =>
        let f := scan key width (t+1)
        let z := f.withInput.eval x
        let flag : Expr (Previous σ (t+1) w) := equalKey (Sum.inl ∘ key (t+1)) (Sum.inl ∘ key t)
        let cur := fun i : Fin w => (StatementCircuit.Expr.input (.inl (width (t+1) i)) : Expr (Previous σ (t+1) w))
        let prev := fun i : Fin w => (StatementCircuit.Expr.input (.inr (Fin.last t, i)) : Expr (Previous σ (t+1) w))
        have hf : flag.eval z = decide (read x key (t+1) = read x key t) := by
          simp [flag, z, equalKey_eval, read, Function.comp_def]
          rfl
        have hc : wordValue z cur = read x width (t+1) := by
          simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
        have hp : wordValue z prev = segmentTotal (read x key) (read x width) t := by
          simpa [wordValue, z, prev, StatementCircuit.Expr.eval, f] using
            ih (fun j hj => fits j (by omega)) (Fin.last t)
        change value (fun b => (mux flag (addWord cur prev b) (cur b)).eval z) = _
        by_cases he : read x key (t+1) = read x key t
        · simp only [mux_eval, hf, he, decide_true, ite_true, segmentTotal]
          have hfit := fits (t+1) (by omega)
          rw [segmentTotal, ite_eq_left he, ← hc, ← hp] at hfit
          exact (addWord_value z cur prev hfit).trans (congrArg₂ Nat.add hc hp)
        · simp only [mux_eval, hf, he, decide_false, Bool.false_eq_true, ite_false,
            segmentTotal, Nat.add_zero]
          exact hc
    · simpa only [scan_old, Fin.val_castSucc] using ih (fun j hj => fits j (by omega)) j

private def offsetBits (width : ℕ → Fin w → σ) (rows : ℕ) (i : Fin rows × Fin w) :
    Expr (Previous σ rows w) :=
  subWord (fun b => .input (.inr (i.1,b))) (fun b => .input (.inl (width i.1 b))) i.2

/-- Compile the first wire offset of each bundle within its key bucket. -/
noncomputable def offsetScan (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    Frame σ (Fin rows × Fin w) :=
  (scan key width rows).withInput.step (offsetBits width rows)

/-- Reading exclusive offsets adds only one subtraction per row. -/
theorem offsetScan_size (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ) :
    (offsetScan key width rows).size ≤ rows * (w*(60*k+40*w+63)) := by
  have h := Frame.step_size_le (scan key width rows).withInput (offsetBits width rows)
    (24*w+30) (fun i => subWord_size_le _ _ 1 (fun _ => le_rfl) (fun _ => le_rfl) i.2)
  simp only [Frame.withInput_size, Fintype.card_prod, Fintype.card_fin] at h
  have hs := scan_size key width rows
  change (offsetScan key width rows).size ≤ _ at h
  calc
    _ ≤ (scan key width rows).size + rows*w*(24*w+30) := h
    _ ≤ rows*(w*(60*k+16*w+33)) + rows*w*(24*w+30) := Nat.add_le_add_right hs _
    _ = _ := by ring

/-- For a sorted table the exclusive offset sums precisely the widths of earlier rows
in the same bucket. -/
theorem offsetScan_value (key : ℕ → Fin k → σ) (width : ℕ → Fin w → σ) (rows : ℕ)
    (x : σ → Bool) (fits : ∀ j < rows, segmentTotal (read x key) (read x width) j < 2^w)
    (sorted : ∀ i j, i ≤ j → j < rows → read x key i ≤ read x key j) (i : Fin rows) :
    value (fun b => (offsetScan key width rows).eval x (i,b)) =
      ∑ j ∈ Finset.range i.val, if read x key j = read x key i then read x width j else 0 := by
  let z := (scan key width rows).withInput.eval x
  let total := fun b : Fin w => (StatementCircuit.Expr.input (.inr (i,b)) : Expr (Previous σ rows w))
  let cur := fun b : Fin w => (StatementCircuit.Expr.input (.inl (width i b)) : Expr (Previous σ rows w))
  have ht : wordValue z total = segmentTotal (read x key) (read x width) i := by
    simpa [wordValue, z, total, StatementCircuit.Expr.eval] using scan_value key width rows x fits i
  have hc : wordValue z cur = read x width i := by
    simp [wordValue, z, cur, StatementCircuit.Expr.eval, read, Function.comp_def]
  have hle : wordValue z cur ≤ wordValue z total := by
    rw [hc, ht]
    exact width_le_total _ _ _
  simp only [offsetScan, Frame.step_eval, offsetBits]
  change wordValue z (subWord total cur) = _
  rw [subWord_value _ _ _ hle, hc, ht]
  exact total_sub_eq_sum _ _ _ (fun a b hab hbi => sorted a b hab (lt_of_le_of_lt hbi i.isLt))

end PackedScan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedResources

/-! # Local storage and public traversal budgets of Proposition 7.2

A bottom bundle holds `⌊n^α⌋` copies at identical positions. The local size is allowed to grow
by `C` per epoch, but the public reconstruction traverses descriptors rather than individual
bit slots. The estimates below distinguish these two measures and keep the team size uniform.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open TeamScales Filter

private theorem epoch_le_logWidth {τ : ℝ} (hτ : 0 ≤ τ) (hτ' : τ ≤ 1) {n r : ℕ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) : (epochs τ n : ℝ) ≤ logWidth r n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hl := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hn'
  calc
    _ ≤ τ * Real.logb 2 n := Nat.floor_le (mul_nonneg hτ hl)
    _ ≤ 1 * Real.logb 2 n := mul_le_mul_of_nonneg_right hτ' hl
    _ ≤ Real.logb 2 (2 * (n : ℝ) * r) := by
      rw [one_mul]
      apply (Real.logb_le_logb (by norm_num) (zero_lt_one.trans_le hn') (by positivity)).mpr
      nlinarith
    _ ≤ _ := Nat.le_ceil _

/-- Cost per tile and reconstruction time in Proposition 7.2 (i)–(ii). The factor `n^(1/10+Δ)`
is the scale `s/V`. All fixed constants implicit in local routing, the site count, and the growth
of retained histories can be absorbed in `A`. The same choice of `ω` works for every `A`. -/
theorem eventually_sparse_resources_below {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ γ := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget (D + 1) (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A hA => ?_⟩
  have hw := eventually_le_rounded_width
    (show α / 10 + α + (1 / 10 + τ / 20) + τ / 2000 < 1 / 5 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have hd := eventually_le_rounded_width (show α / 10 + α < 1 / 100 by linarith)
    (by norm_num) (by norm_num : (0 : ℝ) < 1) A
  have ht := VPVNP.Compression.eventually_absorb_polylog A 0
    hγ
    (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [hw, hd, ht, hpoly, eventually_ge_atTop 2] with n hnw hnd hnt hp hn
  intro r hr hrmax
  dsimp only
  have hn1 : 1 ≤ n := by omega
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hr0 : 0 < (r : ℝ) := by exact_mod_cast hr
  let L := (logWidth r n : ℝ)
  have hL : 1 ≤ L := by
    have harg : 2 ≤ (2 * (n : ℝ) * r) := by
      have hn' : 2 ≤ (n : ℝ) := by exact_mod_cast hn
      have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
      nlinarith
    calc
      _ = Real.logb 2 2 := (Real.logb_self_eq_one (by norm_num)).symm
      _ ≤ _ := ((Real.logb_le_logb (by norm_num : 1 < (2 : ℝ)) (by norm_num) (by positivity)).mpr harg)
      _ ≤ _ := Nat.le_ceil _
  have hD : L ^ D ≤ (n : ℝ) ^ (τ / 2000) :=
    (pow_le_pow_right₀ hL (Nat.le_succ D)).trans (hp r hr hrmax)
  have he := epoch_growth_le hC hn1 hτ.le hgrowth
  have hb : (width n α : ℝ) ≤ (n : ℝ) ^ α := Nat.floor_le (Real.rpow_nonneg hn0.le _)
  have hpre : A * C ^ epochs τ n * width n α ≤ A * (n : ℝ) ^ (α / 10 + α) := by
    rw [Real.rpow_add hn0]
    calc
      _ ≤ A * (n : ℝ) ^ (α / 10) * (n : ℝ) ^ α := by gcongr
      _ = _ := by ring
  refine ⟨?_, hpre.trans (by simpa using hnd), ?_⟩
  · calc
      _ ≤ A * (n : ℝ) ^ (α / 10 + α) * (n : ℝ) ^ (1 / 10 + τ / 20) * (n : ℝ) ^ (τ / 2000) := by
        gcongr
      _ = A * (n : ℝ) ^ (α / 10 + α + (1 / 10 + τ / 20) + τ / 2000) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 (α / 10 + α) _]; ring
      _ ≤ _ := by simpa using hnw
  · have hR := teams_le hK hn1 hτ.le hteams
    have hT := epoch_le_logWidth hτ.le (by linarith) hn1 hr
    have hTL : (epochs τ n : ℝ) * L ^ D ≤ (n : ℝ) ^ (τ / 2000) := by
      calc
        _ ≤ L * L ^ D := mul_le_mul_of_nonneg_right hT (by dsimp [L]; positivity)
        _ = L ^ (D + 1) := (pow_succ' L D).symm
        _ ≤ _ := hp r hr hrmax
    simp only [pow_zero, mul_one] at hnt
    calc
      _ = (r : ℝ) * (A * teams α τ K n * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          ((epochs τ n : ℝ) * L ^ D)) := by dsimp [L]; ring
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (2 * α) * (n : ℝ) ^ (9 / 10 : ℝ) * (n : ℝ) ^ (1 / 100 : ℝ) *
          (n : ℝ) ^ (τ / 2000)) := by gcongr
      _ = (r : ℝ) * (A * (n : ℝ) ^ (2 * α + 9 / 10 + 1 / 100 + τ / 2000)) := by
        rw [Real.rpow_add hn0 _ (τ / 2000), Real.rpow_add hn0 _ (1 / 100), Real.rpow_add hn0 _ (9 / 10)]; ring
      _ ≤ (r : ℝ) * (1 / 2 * (n : ℝ) ^ γ) := mul_le_mul_of_nonneg_left hnt hr0.le
      _ < _ := by nlinarith [mul_pos hr0 (Real.rpow_pos_of_pos hn0 γ)]

/-- The paper's public traversal exponent for the same expanded and sparse bounds. -/
theorem eventually_sparse_resources {α τ C : ℝ} {K : ℕ}
    (hα' : α < 1 / 1000) (hτ : 0 < τ) (hτ' : τ < α / 100)
    (hK : 1 ≤ K) (hteams : τ * Real.logb 2 K ≤ α) (hC : 1 ≤ C)
    (hgrowth : τ * Real.logb 2 C ≤ α / 10) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
      let L := (logWidth r n : ℝ)
      let T := epochs τ n
      A * C ^ T * width n α * (n : ℝ) ^ (1 / 10 + τ / 20) * L ^ D ≤ width n (1 / 5) ∧
      A * C ^ T * width n α ≤ width n (1 / 100) ∧
      A * T * teams α τ K n * (r * (n : ℝ) ^ (9 / 10 : ℝ)) * (n : ℝ) ^ (1 / 100 : ℝ) *
        L ^ D < r * (n : ℝ) ^ (93 / 100 : ℝ) :=
  eventually_sparse_resources_below hα' hτ hτ' hK hteams hC hgrowth D (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckScoreMath

/-! # Comparing the natural dot products with the exact conditional variance score

The old centered array is its nonnegative physical count minus a binwise rational mean.
The omitted mean contributes the same amount for every possible translation. Thus
sorting by unsigned integer dot products orders the actual rational conditional scores.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckScore

open CoverDeck Finset

variable {B G H : Type*} [Fintype B] [Fintype G] [Fintype H] [DecidableEq H] [Group G] [Group H]

/-- The natural numerator formed from raw physical count arrays. -/
def numerator (π : G →* H) (A C : B → G → ℕ) (c : H) : ℕ :=
  ∑ b, ∑ v, histogram π (C b) (c*v) * histogram π (A b) v

omit [Fintype B] [Fintype H] in
private theorem shifted_hist (π : G →* H) (hπ : Function.Surjective π) (f : G → ℕ)
    (s : ℚ) (v : H) : histogram π (fun g => (f g : ℚ) - s) v =
      ((histogram π f v : ℕ) : ℚ) - (fiber π 1).card * s := by
  simp only [histogram, sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.cast_sum]
  rw [fiber_card_eq_kernel π hπ v]

omit [Fintype B] [Fintype H] in
private theorem cast_hist (π : G →* H) (f : G → ℕ) (v : H) :
    histogram π (fun g => (f g : ℚ)) v = ((histogram π f v : ℕ) : ℚ) := by
  simp [histogram]

private theorem dot_shift (π : G →* H) (hπ : Function.Surjective π) (A C : G → ℕ) (s : ℚ) (c : H) :
    (∑ v, histogram π (fun g => (C g : ℚ)) (c*v) * histogram π (fun g => (A g : ℚ) - s) v) =
      ((∑ v, histogram π C (c*v)*histogram π A v : ℕ) : ℚ) -
        (∑ v, ((histogram π C v : ℕ) : ℚ)) * ((fiber π 1).card * s) := by
  simp only [cast_hist, shifted_hist π hπ, mul_sub, sum_sub_distrib, ← sum_mul, Nat.cast_sum, Nat.cast_mul]
  have he : (∑ i, ((histogram π C (c*i) : ℕ) : ℚ)) = ∑ i, ((histogram π C i : ℕ) : ℚ) :=
    Equiv.sum_comp (Equiv.mulLeft c) (fun v => ((histogram π C v : ℕ) : ℚ))
  rw [he]

/-- For a fixed candidate the exact rational score equals a translation-independent
offset plus a positive multiple of the nonnegative integer numerator. -/
theorem score_affine (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) :
    ∃ K : ℚ, ∀ c, conditionalScore π (fun b g => (A b g : ℚ) - base b)
      (fun b g => (C b g : ℚ)) mean c = K + 2 * (numerator π A C c : ℚ) / (fiber π 1).card := by
  let den : ℚ := (fiber π 1).card
  refine ⟨offset (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean -
    2 * (∑ b, (∑ v, ((histogram π (C b) v : ℕ) : ℚ)) * (den * base b)) / den, ?_⟩
  intro c
  simp only [conditionalScore, dot_shift π hπ, div_eq_mul_inv, ← sum_mul, sum_sub_distrib,
    numerator, Nat.cast_sum, Nat.cast_mul, den]
  ring

/-- The order computed from the unsigned dot products is exactly the order used by
the paper's conditional-expectation rule on centered arrays, ties included. -/
theorem score_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean c ≤
      conditionalScore π (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean d ↔
      numerator π A C c ≤ numerator π A C d := by
  obtain ⟨K,h⟩ := score_affine π hπ A C base mean
  have hn : 0 < (fiber π 1).card := Finset.card_pos.mpr ⟨1, by simp [fiber]⟩
  rw [h c, h d, add_le_add_iff_left, div_le_div_iff_of_pos_right (show (0:ℚ) < (fiber π 1).card by exact_mod_cast hn),
    mul_le_mul_iff_right₀ (show (0:ℚ) < 2 by norm_num), Nat.cast_le]

/-- The same comparison orders the actual conditional expected squared deviations. -/
theorem expected_le_iff (π : G →* H) (hπ : Function.Surjective π) (A C : B → G → ℕ)
    (base mean : B → ℚ) (c d : H) :
    residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) c ≤
      residueMean π (increment (fun b g => (A b g : ℚ) - base b) (fun b g => (C b g : ℚ)) mean) d ↔
      numerator π A C c ≤ numerator π A C d := by
  rw [← conditionalScore_eq π hπ, ← conditionalScore_eq π hπ]
  exact score_le_iff π hπ A C base mean c d

end PackedDeckScore

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeConditioning

/-!
# Conditional scores of cable and data counts

Fixing labels one cell at a time uses conditional means and covariances. A
pattern's mean reads only its own endpoint labels. A pair covariance vanishes
unless the two supports overlap, even after conditioning. Thus the conditional
score for a count has exactly the local records described in Section 8.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- Keep the labels of the fixed cells and assign the free cells using `y`. -/
def fill (s : Finset C) (x y : C → L) (c : C) : L := if c ∈ s then x c else y c

/-- Conditional probability of a bit-pattern given labels on a fixed set. -/
noncomputable def pinnedChance (p : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ s, x c = p.value c then
    (Fintype.card L : ℝ)⁻¹ ^ (p.sites \ s).card else 0

private def freePart (p : Pattern C L) (s : Finset C) : Pattern C L :=
  ⟨p.sites \ s, p.value⟩

omit [Fintype L] [Nonempty L] in
private theorem split_hit (p : Pattern C L) (s : Finset C) (x y : C → L) :
    hit p (fill s x y) =
      if ∀ c ∈ p.sites ∩ s, x c = p.value c then hit (freePart p s) y else 0 := by
  have iff : (∀ c ∈ p.sites, fill s x y c = p.value c) ↔
      (∀ c ∈ p.sites ∩ s, x c = p.value c) ∧ (∀ c ∈ p.sites \ s, y c = p.value c) := by
    constructor
    · intro h
      exact ⟨fun c hc ↦ by simpa [fill,(mem_inter.mp hc).2] using h c (mem_inter.mp hc).1,
        fun c hc ↦ by simpa [fill,(mem_sdiff.mp hc).2] using h c (mem_sdiff.mp hc).1⟩
    · rintro ⟨h₁,h₂⟩ c hc
      by_cases hs : c ∈ s
      · simpa [fill,hs] using h₁ c (mem_inter.mpr ⟨hc,hs⟩)
      · simpa [fill,hs] using h₂ c (mem_sdiff.mpr ⟨hc,hs⟩)
  simp only [hit, freePart, iff]; split_ifs <;> simp_all

/-- The conditional mean uses only the pattern's own cell labels and the
number of them still unfixed. -/
theorem expect_pinned_hit (p : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y)) = pinnedChance p s x := by
  simp_rw [split_hit]
  by_cases h : ∀ c ∈ p.sites ∩ s, x c = p.value c
  · simp only [pinnedChance,ite_eq_left h,expect_hit,chance,freePart]
  · simp only [pinnedChance,ite_eq_right h,Fintype.expect_const]

private def combine (p q : Pattern C L) : Pattern C L :=
  ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩

/-- Conditional joint probability for a pair of bit-patterns. -/
noncomputable def jointChance (p q : Pattern C L) (s : Finset C) (x : C → L) : ℝ :=
  if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then pinnedChance (combine p q) s x else 0

omit [Fintype L] [Nonempty L] in
private theorem combined_hit (p q : Pattern C L) (y : C → L) :
    hit p y * hit q y =
      if ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c then hit (combine p q) y else 0 := by
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · have iff : (∀ c ∈ (combine p q).sites, y c = (combine p q).value c) ↔
        (∀ c ∈ p.sites, y c = p.value c) ∧ (∀ c ∈ q.sites, y c = q.value c) := by
      constructor
      · intro h
        refine ⟨fun c hcp ↦ by simpa [combine,hcp] using h c (mem_union_left _ hcp), ?_⟩
        intro c hcq
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp,hc c (mem_inter.mpr ⟨hcp,hcq⟩)] using h c (mem_union_right _ hcq)
        · simpa [combine,hcp] using h c (mem_union_right _ hcq)
      · rintro ⟨hp,hq⟩ c h
        by_cases hcp : c ∈ p.sites
        · simpa [combine,hcp] using hp c hcp
        · simpa [combine,hcp] using hq c ((mem_union.mp h).resolve_left hcp)
    simp only [hit, iff]; split_ifs <;> simp_all
  · simp only [hc, ↓reduceIte, hit]
    split_ifs with hp hq
    · exact (hc (fun c h ↦ (hp c (mem_inter.mp h).1).symm.trans (hq c (mem_inter.mp h).2))).elim
    all_goals simp

/-- The joint conditional mean reads only the union of the two endpoint sets. -/
theorem expect_pinned_product (p q : Pattern C L) (s : Finset C) (x : C → L) :
    (𝔼 y, hit p (fill s x y) * hit q (fill s x y)) = jointChance p q s x := by
  simp_rw [combined_hit]
  by_cases hc : ∀ c ∈ p.sites ∩ q.sites, p.value c = q.value c
  · simp only [jointChance,ite_eq_left hc,expect_pinned_hit]
  · simp only [jointChance,ite_eq_right hc,Fintype.expect_const]

/-- After conditioning on fixed cell labels, patterns with disjoint endpoint sets
still have zero covariance. -/
theorem pinned_independent (p q : Pattern C L) (s : Finset C) (x : C → L)
    (hd : Disjoint p.sites q.sites) :
    jointChance p q s x = pinnedChance p s x * pinnedChance q s x := by
  rw [← expect_pinned_product]
  simp_rw [split_hit]
  have hfree : Disjoint (freePart p s).sites (freePart q s).sites :=
    hd.mono sdiff_subset sdiff_subset
  by_cases hp : ∀ c ∈ p.sites ∩ s, x c = p.value c <;>
    by_cases hq : ∀ c ∈ q.sites ∩ s, x c = q.value c <;>
      unfold pinnedChance
  · simp only [ite_eq_left hp,ite_eq_left hq]
    exact expect_hit_mul _ _ hfree
  · simp only [ite_eq_right hq,mul_zero,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]
  · simp only [ite_eq_right hp,zero_mul,Fintype.expect_const]

variable {E : Type*} [Fintype E]

/-- The conditional squared deviation uses the squared mean shift and one covariance
per ordered pair of descriptors sharing a cell. The widths are the multiplicities
of cable or data bits represented by each descriptor. -/
theorem sparse_conditional_score (p : E → Pattern C L) (w : E → ℝ) (m : ℝ)
    (s : Finset C) (x : C → L) :
    (𝔼 y, ((∑ i, w i * hit (p i) (fill s x y)) - m)^2) =
      ((∑ i, w i * pinnedChance (p i) s x) - m)^2 +
      ∑ i, ∑ j with ¬ Disjoint (p i).sites (p j).sites,
        w i * w j * (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x) := by
  let X (i : E) (y : C → L) := w i * hit (p i) (fill s x y)
  let M (i : E) := w i * pinnedChance (p i) s x
  have hx (i : E) : (𝔼 y, X i y) = M i := by
    dsimp [X,M]; rw [← Finset.mul_expect, expect_pinned_hit]
  have hp (i j : E) : (𝔼 y, X i y * X j y) = w i * w j * jointChance (p i) (p j) s x := by
    simp only [X, mul_mul_mul_comm (w i) _ (w j)]
    rw [← Finset.mul_expect, expect_pinned_product]
  have hm : (𝔼 y, ∑ i, X i y) = ∑ i, M i := by rw [Finset.expect_sum_comm]; simp only [hx]
  have hsq : (𝔼 y, (∑ i, X i y)^2) = ∑ i, ∑ j, w i*w j*jointChance (p i) (p j) s x := by
    simp only [sq, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.expect_sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.expect_sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ by simpa only [mul_comm (X i _) (X j _)] using hp i j
  have localRow (i : E) :
      (∑ j with ¬ Disjoint (p i).sites (p j).sites, w i*w j *
        (jointChance (p i) (p j) s x - pinnedChance (p i) s x * pinnedChance (p j) s x)) =
      (∑ j, w i*w j * jointChance (p i) (p j) s x) - M i * ∑ j, M j := by
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    by_cases h : Disjoint (p i).sites (p j).sites
    · simp [h,M,pinned_independent _ _ _ _ h]; ring
    · simp [h,M]; ring
  change (𝔼 y, ((∑ i, X i y)-m)^2) = ((∑ i, M i)-m)^2 + _
  simp_rw [localRow]
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  simp_rw [sub_sq]
  rw [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
    ← Finset.expect_mul, ← Finset.mul_expect, hm, hsq]
  ring

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePackets

/-!
# Cube packets and coordinate selection

Section 8.2 assigns every ordered label pair differing in all coordinates to its
unique binary cube. Its first coordinate fixes the orientation, leaving one bit per
remaining coordinate to index the antipodal pairs in the packet. Pairs agreeing in
some coordinate are charged separately. Averaging the new edge widths over the cuts
gives the bound (8.1).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- The two distinct symbols in one coordinate of a binary subcube, in increasing order. -/
abbrev Symbols (d : ℕ) := {p : Fin d × Fin d // p.1 < p.2}

/-- A label in a product of equal alphabets. -/
abbrev Label (a d : ℕ) := Fin a → Fin d

/-- The ordered label pairs that belong to a binary cube packet. -/
abbrev FullPair (a d : ℕ) := {p : Label a d × Label a d // ∀ i, p.1 i ≠ p.2 i}

private def ordered {d : ℕ} (u v : Fin d) (h : u ≠ v) : Symbols d :=
  if hlt : u < v then ⟨(u,v), hlt⟩ else ⟨(v,u), lt_of_le_of_ne (le_of_not_gt hlt) h.symm⟩

/-- Full pairs correspond to one unique binary subcube and one corner of it. -/
def fullPairEquiv (a d : ℕ) : FullPair a d ≃ (Fin a → Symbols d) × (Fin a → Bool) where
  toFun p := (fun i ↦ ordered (p.val.1 i) (p.val.2 i) (p.property i),
    fun i ↦ decide (p.val.2 i < p.val.1 i))
  invFun q :=
    ⟨(fun i ↦ if q.2 i then (q.1 i).val.2 else (q.1 i).val.1,
      fun i ↦ if q.2 i then (q.1 i).val.1 else (q.1 i).val.2),
      fun i ↦ by
        cases hi : q.2 i
        · simpa [hi] using (q.1 i).property.ne
        · simpa [hi] using (q.1 i).property.ne'⟩
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext <;> funext i <;> rcases lt_or_gt_of_ne (p.property i) with h | h <;>
      simp [ordered, h, h.not_gt]
  right_inv q := by
    rcases q with ⟨box,corner⟩
    apply Prod.ext <;> funext i <;> cases hi : corner i <;>
      simp [ordered, hi, (box i).property, (box i).property.not_gt]

/-- Every block of full-pair wires is enumerated by packet (cube, orientation, block),
antipodal pair within that packet, and bit position. -/
def packetEquiv (n d blocks b : ℕ) :
    FullPair (n+1) d × (Fin blocks × Fin b) ≃
      (((Fin (n+1) → Symbols d) × Bool) × Fin blocks) × ((Fin n → Bool) × Fin b) :=
  calc
    _ ≃ ((Fin (n+1) → Symbols d) × (Fin (n+1) → Bool)) × (Fin blocks × Fin b) :=
      (fullPairEquiv _ _).prodCongr (Equiv.refl _)
    _ ≃ ((Fin (n+1) → Symbols d) × (Bool × (Fin n → Bool))) × (Fin blocks × Fin b) :=
      ((Equiv.refl _).prodCongr (Fin.consEquiv (fun _ ↦ Bool)).symm).prodCongr (Equiv.refl _)
    _ ≃ _ := Equiv.prodAssoc .. |>.trans (by
      exact
        { toFun := fun ⟨box,⟨o,c⟩,k,j⟩ ↦ (((box,o),k),c,j)
          invFun := fun ⟨⟨⟨box,o⟩,k⟩,c,j⟩ ↦ (box,⟨o,c⟩,k,j)
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl })

/-- The labels sharing a coordinate with a specified source are precisely the
possible singleton destinations. -/
def singletons {a d : ℕ} (u : Label a d) : Finset (Label a d) :=
  Finset.univ.filter fun v ↦ ∃ i, v i = u i

/-- The union bound counts at most `a*d^(a-1)` singleton destinations per label. -/
theorem singleton_count {n d : ℕ} (u : Label (n+1) d) :
    (singletons u).card ≤ (n+1) * d^n := by
  let agree (i : Fin (n+1)) := Finset.univ.filter (fun v : Label (n+1) d ↦ v i = u i)
  have h (i : Fin (n+1)) : (agree i).card = d^n := by
    simpa only [agree, Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ (u i))
  have hu : singletons u = Finset.univ.biUnion agree := by ext v; simp [singletons, agree]
  rw [hu]
  exact Finset.card_biUnion_le.trans (by simp [h])

/-- Padded singleton wires occupy at most the fraction `(n+1)/d` of all padded wires. -/
theorem singleton_fraction (n d S : ℕ) (hd : 0 < d) :
    (∑ u : Label (n+1) d, ((S * (singletons u).card : ℕ) : ℝ)) ≤
      (S * (d^(n+1))^2 : ℕ) * ((n+1 : ℕ) / (d : ℝ)) := by
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  calc
    _ ≤ ∑ _u : Label (n+1) d, ((S * ((n+1) * d^n) : ℕ) : ℝ) :=
      Finset.sum_le_sum fun u _ ↦ by exact_mod_cast Nat.mul_le_mul_left S (singleton_count u)
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, hc, nsmul_eq_mul]
      push_cast
      rw [pow_succ (d : ℝ) n]
      field_simp [show (d : ℝ) ≠ 0 by exact_mod_cast hd.ne']

/-- If each packet edge is charged to its unique coordinate and the singleton and
selector budgets are bounded as in Section 8.2, a minimizing coordinate satisfies (8.1). -/
theorem minimizing_coordinate {n : ℕ} (edge single : Fin (n+1) → ℝ) {P d η sel : ℝ}
    (hwidth : ∑ i, edge i ≤ 2 * Real.sqrt (n+1) * P)
    (hsingle : ∀ i, single i ≤ P * ((n+1)/d))
    (hsel : sel ≤ P * η) :
    ∃ i, (∀ j, edge i + single i ≤ edge j + single j) ∧
      edge i + single i + sel ≤ P * (2 / Real.sqrt (n+1) + (n+1)/d + η) := by
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ
    (fun i : Fin (n+1) ↦ edge i + single i) Finset.univ_nonempty
  refine ⟨i, fun j ↦ hi j (Finset.mem_univ _), ?_⟩
  have lower := Finset.sum_le_sum (s := Finset.univ) hi
  have upper := Finset.sum_le_sum (s := Finset.univ) (fun j _ ↦ hsingle j)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, Finset.sum_add_distrib] at lower upper
  have hs := Real.sq_sqrt (show 0 ≤ (n : ℝ) + 1 by positivity)
  have hroot : 0 < Real.sqrt ((n : ℝ)+1) := Real.sqrt_pos.mpr (by positivity)
  have hfirst : edge i + single i ≤ P*(2 / Real.sqrt (n+1) + (n+1)/d) := by
    apply (mul_le_mul_iff_right₀ (show (0 : ℝ) < n+1 by positivity)).mp
    calc
      _ ≤ _ := lower
      _ ≤ 2 * Real.sqrt (n+1) * P + (n+1)*(P*((n+1)/d)) := add_le_add hwidth upper
      _ = _ := by
        have hr : 2 * Real.sqrt (n+1) = (n+1) * (2 / Real.sqrt (n+1)) := by
          field_simp
          linarith only [hs]
        rw [hr]; ring
  linarith only [hfirst, hsel]

/-- Every antipodal pair meets both selected symbol groups of its binary packet. -/
theorem packet_meets_group {a d : ℕ} (p : FullPair a d) (i : Fin a) (s : Fin d) :
    let box := ((fullPairEquiv a d) p).1 i
    (s = box.val.1 ∨ s = box.val.2) ↔ s = p.val.1 i ∨ s = p.val.2 i := by
  dsimp [fullPairEquiv]
  rcases lt_or_gt_of_ne (p.property i) with h | h
  · simp [ordered,h]
  · simp [ordered,h.not_gt,or_comm]

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelBaseChange

/-!
# Extending scalars in the geometric border model

The equations of the degree-component circuit image extend over an infinite field by
specializing a generic scalar at each scalar label. Conversely, an equation with coefficients
in the larger field restricts to equations over the base by taking linear coordinates of its
coefficients. Consequently the geometric gate bound is invariant under every field extension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

variable {K E σ : Type*} [Field K] [Field E] [Algebra K E]

private theorem specialization {k e a σ : Type*} [Field k] [Field a] {d m : ℕ}
    (g : VPVNP.Circuit (MvPolynomial e k) σ m) (t : MvPolynomial (DegreeMonomial σ d) k)
    (f : MvPolynomial e k →+* a) :
    eval₂ (f.comp C) (coeffVector d (g.mapConstants f).polynomial) t =
      f (eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t) := by
  rw [hom_eval₂, VPVNP.Circuit.map_polynomial]
  congr 1

/-- An equation holding on the degree component of every size-bounded circuit over an
infinite base field holds over an arbitrary extension field, at the same gate count. -/
theorem circuitImage_equation_baseChange [Infinite K] {d s : ℕ}
    (t : MvPolynomial (DegreeMonomial σ d) K)
    (ht : ∀ x ∈ circuitImage K σ d s, eval x t = 0) :
    ∀ x ∈ circuitImage E σ d s, eval x (map (algebraMap K E) t) = 0 := by
  rintro _ ⟨m, hm, c, rfl⟩
  let g := c.mapConstants (X : E → MvPolynomial E K)
  let u := eval₂ C (fun j : DegreeMonomial σ d => g.polynomial.coeff j.val) t
  have hu : u = 0 := by
    apply MvPolynomial.funext
    intro a
    rw [map_zero, ← specialization g t (eval a)]
    have ha : (eval a).comp C = RingHom.id K := by ext x; simp
    simpa only [ha, eval₂_id] using ht _ ⟨m, hm, g.mapConstants (eval a), rfl⟩
  let f := (aeval (id : E → E) : MvPolynomial E K →ₐ[K] E).toRingHom
  have hc : g.mapConstants f = c := by
    rw [VPVNP.Circuit.mapConstants_comp]
    apply VPVNP.Circuit.mapConstants_self
    intro x _
    simp [f]
  have hf : f.comp C = algebraMap K E := by ext a; simp [f]
  rw [eval_map, ← hf, ← hc, specialization]
  change f u = 0
  rw [hu, map_zero]

/-- Degree-component border membership over an infinite field descends from the extended
circuit image. This direction extends the equations by specializing generic scalar inputs. -/
theorem geometricApprox_of_baseChange [Infinite K] {d s : ℕ} {p : MvPolynomial σ K}
    (h : geometricApprox d s (map (algebraMap K E) p)) : geometricApprox d s p := by
  intro t ht
  have he := h (map (algebraMap K E) t) (circuitImage_equation_baseChange t ht)
  rw [coeffVector_map, ← map_eval] at he
  exact (algebraMap K E).injective (he.trans (map_zero _).symm)

/-- Ground points have the same degree-component image-closure membership over any extension
of an infinite field. Both the equations and the circuit scalar labels may be extended. -/
theorem geometricApprox_map_iff [Infinite K] (d s : ℕ) (p : MvPolynomial σ K) :
    geometricApprox d s (map (algebraMap K E) p) ↔ geometricApprox d s p := by
  refine ⟨geometricApprox_of_baseChange, fun h => ?_⟩
  unfold geometricApprox
  rw [coeffVector_map]
  apply map_mem_imageClosure _ h
  rintro _ ⟨m, hm, c, rfl⟩
  exact ⟨m, hm, c.mapConstants (algebraMap K E), by rw [c.map_polynomial, coeffVector_map]⟩

/-- For any base field, comparing geometric approximations passes to an embedding of its
algebraic closure into an algebraic closure of the extension. -/
theorem borderApprox_map_iff (d s : ℕ) (p : MvPolynomial σ K) :
    BorderApprox d s (map (algebraMap K E) p) ↔ BorderApprox d s p := by
  let : Algebra K (AlgebraicClosure E) :=
    ((algebraMap E (AlgebraicClosure E)).comp (algebraMap K E)).toAlgebra
  let i : AlgebraicClosure K →ₐ[K] AlgebraicClosure E := IsAlgClosed.lift
  let : Algebra (AlgebraicClosure K) (AlgebraicClosure E) := i.toRingHom.toAlgebra
  have hcomp : (algebraMap (AlgebraicClosure K) (AlgebraicClosure E)).comp
      (algebraMap K (AlgebraicClosure K)) =
      (algebraMap E (AlgebraicClosure E)).comp (algebraMap K E) := by
    ext x
    exact i.commutes x
  simpa only [BorderApprox, map_map, hcomp] using
    (geometricApprox_map_iff (E := AlgebraicClosure E) d s (map (algebraMap K (AlgebraicClosure K)) p))

/-- The geometric border size of a polynomial is invariant under extension of the scalar
field. -/
theorem borderSize_map (d : ℕ) (p : MvPolynomial σ K) :
    borderSize d (map (algebraMap K E) p) = borderSize d p := by
  apply Nat.le_antisymm
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mpr (borderSize_spec _ _))
  · exact borderSize_le_iff.mpr ((borderApprox_map_iff _ _ _).mp (borderSize_spec _ _))

/-- The geometric border size of an integer polynomial depends on the characteristic
alone. In positive characteristic it is the value over the prime field, and in characteristic
zero it is the value over the rationals. -/
theorem borderSize_intCast_eq {K F σ : Type*} [Field K] [Field F] (q d : ℕ)
    [CharP K q] [CharP F q] (p : MvPolynomial σ ℤ) :
    borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
  have through (k : Type) [Field k] [Algebra k K] [Algebra k F] :
      borderSize d (map (Int.castRingHom K) p) = borderSize d (map (Int.castRingHom F) p) := by
    have hK : (algebraMap k K).comp (Int.castRingHom k) = Int.castRingHom K := Subsingleton.elim ..
    have hF : (algebraMap k F).comp (Int.castRingHom k) = Int.castRingHom F := Subsingleton.elim ..
    simpa only [map_map, hK, hF] using (borderSize_map (E := K) d (map (Int.castRingHom k) p)).trans
      (borderSize_map (E := F) d (map (Int.castRingHom k) p)).symm
  rcases CharP.char_is_prime_or_zero K q with hp | rfl
  · let : Fact q.Prime := ⟨hp⟩
    let := ZMod.algebra K q
    let := ZMod.algebra F q
    exact through (ZMod q)
  · let := CharP.charP_to_charZero K
    let := CharP.charP_to_charZero F
    exact through ℚ

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveDVR

/-!
# The discrete place of a separably parametrized curve

A valuation of a finite separable extension of the rational function field
centered above zero on the parameter line is the localization at its center
of the integral closure of the line. This gives a discrete valuation ring
even when the original affine parameter coordinates have poles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

/-- A valuation subring centered at a nonzero prime of a Dedekind subring with
the same fraction field is the local ring at its center. -/
theorem valuation_eq_localization {L : Type*} [Field L] (B : Subring L)
    [IsDedekindDomain B] [IsFractionRing B L]
    (V : ValuationSubring L) (hBV : B ≤ V.toSubring)
    (hne : (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV) ≠ ⊥) :
    (LocalSubring.ofPrime B ((IsLocalRing.maximalIdeal V).comap
      (Subring.inclusion hBV))).toSubring = V.toSubring := by
  let i := Subring.inclusion hBV
  let P := (IsLocalRing.maximalIdeal V).comap i
  let W := (LocalSubring.ofPrime B P).toSubring
  have : IsDiscreteValuationRing W :=
    IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain B hne W
  have : IsFractionRing W L :=
    IsFractionRing.isFractionRing_of_isDomain_of_isLocalization P.primeCompl W L
  have hu (a : P.primeCompl) : IsUnit (i a.val) := by
    by_contra h
    exact a.property h
  let f : W →+* V := IsLocalization.lift (S := W) hu
  have hf (x : B) : f (algebraMap B W x) = i x := IsLocalization.lift_eq hu x
  have incl : V.subtype.comp f = W.subtype := by
    apply IsLocalization.ringHom_ext P.primeCompl
    ext x
    change (f (algebraMap B W x) : L) = x.val
    rw [hf]
    rfl
  have : IsLocalHom f := by
    constructor
    intro w hw
    obtain ⟨x, y, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl w
    apply (IsLocalization.AtPrime.isUnit_mk'_iff W P x y).mpr
    have hmul : f (IsLocalization.mk' W x y) * i y.val = i x := by
      rw [← hf, ← hf, ← map_mul, IsLocalization.mk'_spec]
    change ¬ ¬ IsUnit (i x)
    exact not_not.mpr (hmul ▸ hw.mul (hu y))
  have surj := (bijective_rangeRestrict_comp_of_valuationRing f V.subtype incl).surjective
  change W = V.toSubring
  apply le_antisymm
  · intro x hx
    have e : (f ⟨x, hx⟩ : L) = x := RingHom.congr_fun incl ⟨x, hx⟩
    rw [← e]
    exact (f ⟨x, hx⟩).property
  · intro x hx
    obtain ⟨y, hy⟩ := surj (V.subtype.rangeRestrict ⟨x, hx⟩)
    have e : y.val = x := (RingHom.congr_fun incl y).symm.trans (congrArg Subtype.val hy)
    exact e ▸ y.property

/-- The normalization of the parameter line in the curve function field,
as an actual subring of that field. -/
noncomputable abbrev lineNormalization (K L : Type*) [Field K] [Field L] [Algebra (Polynomial K) L] :
    Subring L := (integralClosure (Polynomial K) L).toSubring

/-- A place above zero is the local ring at a nonzero prime of the normalization
of the parameter line. -/
theorem exists_normalized_center {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    ∃ (P : Ideal (lineNormalization K L)) (_ : P.IsPrime), P ≠ ⊥ ∧
      (LocalSubring.ofPrime (lineNormalization K L) P).toSubring = V.toSubring := by
  let B := (integralClosure (Polynomial K) L).toSubring
  have : IsDedekindDomain B := inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  have : IsFractionRing B L := IsIntegralClosure.isFractionRing_of_finite_extension
    (Polynomial K) (FractionRing (Polynomial K)) L (integralClosure (Polynomial K) L)
  have : IsIntegrallyClosedIn V.toSubring L := inferInstanceAs (IsIntegrallyClosedIn V L)
  have hBV : B ≤ V.toSubring := Subring.integralClosure_le_iff.mpr hregular
  let P := (IsLocalRing.maximalIdeal V).comap (Subring.inclusion hBV)
  let t : B := ⟨algebraMap (Polynomial K) L Polynomial.X, isIntegral_algebraMap⟩
  have hne : P ≠ ⊥ := by
    have hm : t ∈ P := V.coe_mem_nonunits_iff.mp hzero
    have h : t ≠ 0 := by
      apply mt (congrArg Subtype.val)
      change algebraMap (Polynomial K) L Polynomial.X ≠ 0
      rw [IsScalarTower.algebraMap_apply (Polynomial K) (FractionRing (Polynomial K)) L]
      let j := algebraMap (FractionRing (Polynomial K)) L
      let k := algebraMap (Polynomial K) (FractionRing (Polynomial K))
      intro hz
      exact Polynomial.X_ne_zero ((IsFractionRing.injective _ _ : Function.Injective k)
        ((j.injective (hz.trans (map_zero j).symm)).trans (map_zero k).symm))
    exact fun e => h (show t ∈ (⊥ : Ideal B) from e ▸ hm)
  exact ⟨P, inferInstance, hne, valuation_eq_localization B V hBV hne⟩

/-- Above `t = 0` a valuation ring of a finite separable one-variable function
field is discrete. The regularity of any outputs in the ring is preserved. -/
theorem discrete_place_over_parameter {K L : Type*} [Field K] [Field L]
    [Algebra (Polynomial K) L] [Algebra (FractionRing (Polynomial K)) L]
    [IsScalarTower (Polynomial K) (FractionRing (Polynomial K)) L]
    [FiniteDimensional (FractionRing (Polynomial K)) L]
    [Algebra.IsSeparable (FractionRing (Polynomial K)) L]
    (V : ValuationSubring L) (hregular : ∀ a : Polynomial K, algebraMap _ L a ∈ V)
    (hzero : algebraMap (Polynomial K) L Polynomial.X ∈ V.nonunits) :
    IsDiscreteValuationRing V := by
  obtain ⟨P, _, hne, eq⟩ := exists_normalized_center V hregular hzero
  change IsDiscreteValuationRing V.toSubring
  rw [← eq]
  have : IsDedekindDomain (lineNormalization K L) :=
    inferInstanceAs (IsDedekindDomain (integralClosure (Polynomial K) L))
  exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain _ hne _

end Branch

end BorderVNP
end Computability
end OAI

end
