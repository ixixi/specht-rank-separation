module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0158
public import OAI.Computability.BorderVNP.PlaneProof.S0160
public import OAI.Computability.BorderVNP.PlaneProof.S0123
public import OAI.Computability.BorderVNP.PlaneProof.S0157
public import OAI.Computability.BorderVNP.PlaneProof.S0159

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISALengthVerified

/-! # Distributed declaration checks with untrusted public totals

Each pair can verify its own row. The common public scan checks the natural
column sums of all advertised rows, including padding, before it checks the
minimum. Therefore any tuple of passing local checks and any passing public
check force the unique physical declaration and every auxiliary total word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM VPVNP.MotifBase Cube Cube.Physical Finset

variable {n d blocks K h : ℕ}

/-- The physical row-major column sum counts each unordered row exactly once. -/
theorem StoredRows.column_sum {l : Layout} {mem : ℕ → ℕ} {rows : Sym2 (Fin d) → Fin (n+1) → ℕ}
    (image : StoredRows mem l.claimed rows) (dim : l.coordinates = n+1) (j : Fin (n+1)) :
    columnPrefix l mem j.val (d*d) = ∑ r, rows r j := by
  classical
  let sorted (p : Fin d × Fin d) := p.1 ≤ p.2
  let value (p : Fin d × Fin d) := rows (Sym2.mk p.1 p.2) j
  let rowValue (k : Fin (d*d)) := mem (l.claimed+(k.val*l.coordinates+j.val))
  have hit (p : Fin d × Fin d) : rowValue (finProdFinEquiv p) =
      if sorted p then value p else 0 := by
    have offset : (entryOrder d (n+1) (p,j)).val = (finProdFinEquiv p).val*l.coordinates+j.val := by
      rw [dim]
      change j.val + (n+1)*(finProdFinEquiv p).val = (finProdFinEquiv p).val*(n+1)+j.val
      ac_rfl
    simpa only [rowValue,← offset] using image p.1 p.2 j
  calc
    columnPrefix l mem j.val (d*d) = ∑ k, rowValue k :=
      (Fin.sum_univ_eq_sum_range (fun k => mem (l.claimed+(k*l.coordinates+j.val))) (d*d)).symm
    _ = ∑ p, rowValue (finProdFinEquiv p) := (Equiv.sum_comp finProdFinEquiv rowValue).symm
    _ = ∑ p, if sorted p then value p else 0 := sum_congr rfl (fun p _ => hit p)
    _ = ∑ p : {p // sorted p}, value p.val := by
      rw [← sum_filter, sum_subtype (p := sorted) (univ.filter sorted) (fun _ => by simp) value]
    _ = ∑ r, rows r j := Fintype.sum_equiv Sym2.sortEquiv.symm _ _ fun _ => rfl

/-- Public acceptance pins every auxiliary total word to the actual declared
column sum, and selects the exact first minimum of these mathematical sums. -/
theorem public_iff {l : Layout} {mem : ℕ → ℕ} {D : LengthDeclaration n d}
    (stored : StoredRows mem l.claimed D.2) (dim : l.coordinates = n+1) (index : l.chosen = D.1.val) :
    ColumnsAgree l mem (d*d) ∧ Least l mem ↔
      (∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j) ∧
      D.1 = firstMinimum (fun j => ∑ r, D.2 r j) := by
  have col : ColumnsAgree l mem (d*d) ↔ ∀ j : Fin (n+1), mem (l.totals+j.val) = ∑ r, D.2 r j := by
    constructor
    · intro ok j
      exact (ok j.val (by rw [dim]; exact j.isLt)).trans (stored.column_sum dim j)
    · intro ok j hj
      let k : Fin (n+1) := ⟨j,dim ▸ hj⟩
      exact (ok k).trans (stored.column_sum dim k).symm
  rw [col,least_iff_first l mem dim,index,Fin.val_inj]
  constructor <;> rintro ⟨table,i⟩ <;> refine ⟨table,?_⟩ <;>
    simpa only [table] using i

/-- Check the columns and minimum on the common declaration, and the actual
pair rows on the recomputed selector data. -/
def verified : RoutingISA.Code := .seq rows publicMinimum

/-- All local rows and the global declaration pass precisely when the paper's
predicate passes and the auxiliary totals equal its forced column sums. This
statement imposes no assumption on the values of the supplied total words. -/
theorem verified_run {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (regs : Bank w) (m : Memory w) (b s : ℕ) (select : Packet n d blocks → Selector n K h)
    (D : LengthDeclaration n d) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = D.1.val)
    (actual : StoredRows (readings m) (layout (readings pub) (readings m)).actual
      (Cube.subtotals itemRow (crossCount b s select) D.1))
    (declared : StoredRows (readings m) (layout (readings pub) (readings m)).claimed D.2) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac verified regs m
      (rowSetup.slots + d*d*(n+1)*(rowBody.slots+1)+1 +
        (columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2)))
      (passesLengths b s select D ∧ ∀ j : Fin (n+1), readings m (l.totals+j.val) = ∑ r, D.2 r j)
      (Kept (readings regs) (readings m)) := by
  let l := layout (readings pub) (readings m)
  have row : RowsAgree l (readings m) ↔ ∀ r j, D.2 r j = Cube.subtotals itemRow (crossCount b s select) D.1 r j :=
    rowsAgree_iff l (readings m) shape actual declared
  have stage (t : Bank w) (mt : Memory w) (kept : Kept (readings regs) (readings m) (.ofWords t mt)) := by
    have hm : readings mt = readings m := kept.1
    have shape' : (layout (readings pub) (readings mt)).entries =
        d*d*(layout (readings pub) (readings mt)).coordinates := by rw [hm,shape,dim]
    have pos : 0 < (layout (readings pub) (readings mt)).coordinates := by rw [hm,dim]; omega
    have run := publicMinimum_run (mac := mac) t mt (hm ▸ fit) (d*d) shape' pos
    refine run.mono (ok' := ColumnsAgree l (readings m) (d*d) ∧ Least l (readings m))
      (Q := Kept (readings regs) (readings m))
      (cost' := columnSetup.slots+(n+1)*(columnCost (d*d)+1)+1 +
          (minSetup.slots+pivot.slots+(n+1)*(minBody.slots+1)+2))
      (by rw [hm,dim]) (by rw [hm]) ?_
    intro z hz
    exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩
  apply ((rows_run regs m fit).seq stage).mono (by rw [shape]) ?_ (fun _ hp => hp)
  rw [row,public_iff declared dim index]
  change (_ ∧ (_ ∧ _)) ↔ (_ ∧ _) ∧ _
  tauto

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubePlan

/-! # The fixed field cube and the deterministically balanced host labels -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) [DecidableEq N.Edge] (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ)
  (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (hcs : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Build the actual plan from the finite-field cube, incoming operand loads
and the public search for balanced product labels. -/
noncomputable def publicPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := publicPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (publicPackedLoads N cell recv dataWidth cs hcs cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- Each bit is read at the same deterministic address as the real public
slot embedding in the packet geometry. -/
theorem publicPlan_slot :
    (publicPlan N cell recv dataWidth ord cs hcs cube hd budget).slot =
      publicPackedEmbedding N cell recv dataWidth ord cs hcs cube.pred d hd cube.block_pos budget := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCellTracePower

/-! # A terminal field return for the cell multiplicity scanner

The scanner multiplies field factors along its deterministic count-bit loop.
The compiled finite control carries this accumulator into its sole possible
successful native terminal. At a nonzero output the consumed choice tape is empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.CellTrace

open VPVNP.RAMTape CellMacro.StackTape TeamPrivateTape

private theorem deterministicLeaves {K Q : Type} [DecidableEq K] {V : Type*}
    (C : StackCode K Q) (weight : Q → V) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K) :
    FieldReplay.leaves C weight fuel q s = ∅ ∨ ∃ v, FieldReplay.leaves C weight fuel q s = {([],v)} := by
  classical
  induction fuel generalizing q s with
  | zero => exact Or.inl rfl
  | succ t ih =>
    rw [FieldReplay.leaves]
    cases h : C q with
    | push | pop | goto => exact ih _ _
    | choose l r => exact (hd q l r h).elim
    | halt b => cases b <;> simp

private theorem nonzero_deterministic_return {K Q : Type} [DecidableEq K] {F : Type*} [Field F]
    (C : StackCode K Q) (weight : Q → F) (hd : ∀ q l r, C q ≠ .choose l r) (fuel : ℕ) (q : Q) (s : Stacks K)
    (bs : List Bool) {z : F} (hz : z ≠ 0) :
    (bs,z) ∈ FieldReplay.leaves C weight fuel q s ↔ bs = [] ∧ z = FieldStack.paths C weight fuel q s := by
  rw [FieldReplay.paths_eq_sum]
  rcases deterministicLeaves C weight hd fuel q s with h | ⟨v,h⟩ <;> simp [h,hz]

variable {F : Type*} [Field F] [Fintype F] {k : ℕ}

/-- The weighted scanner becomes a finite, deterministic program with an actual field ID
in its terminal state. The accumulator starts at the ID of one. -/
noncomputable def powerCode (v : Fin k → F) :=
  FieldStack.productCode (FieldPowers.program v) FieldPowers.factor

/-- Scalar emitted on the private machine's accepting terminal. -/
noncomputable def powerOutput (q : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F) :=
  FieldStack.productOutput FieldPowers.factor (fun _ => 1) q

private theorem powerDeterministic (v : Fin k → F) (q l r) : powerCode v q ≠ .choose l r := by
  rcases q with ⟨q,a⟩
  cases q with
  | visit left => by_cases h : left.val = 0 <;> simp [powerCode,FieldStack.productCode,FieldPowers.program,h,StackOp.rename]
  | read | useBit => simp [powerCode,FieldStack.productCode,FieldPowers.program,StackOp.rename]

/-- At the physical two-tick compilation clock and fixed scalar table, exactly the empty
private tape can return a nonzero product, and the product equals the decoded field powers. -/
theorem power_native_return (v : Fin k → F) (t : Fin k → SymbolTape (Option Bool)) (bs : List Bool)
    {z : F} (hz : z ≠ 0) :
    let counts := values (Equiv.refl (Fin k)) t
    let fuel := 1 + ∑ i, (2*(counts i).length+2)
    let start : FieldStack.ProductState (FieldPowers.State k (Fintype.card F)) F :=
      (.visit (Fin.last k),Fintype.equivFin F 1)
    FieldSelect.nativeReturn (table (Equiv.refl (Fin k)) (powerCode v) (fun _ => false)) none
      (terminalOutput powerOutput) (2*fuel) (.ready start) t bs = some z ↔
      bs = [] ∧ z = ∏ i, v i ^ FieldPowers.digits (counts i) := by
  intro counts fuel start
  rw [nativeReturn_iff,nonzero_deterministic_return _ _ (powerDeterministic v) _ _ _ _ hz]
  have h := FieldStack.productCode_value (FieldPowers.program v) FieldPowers.factor (fun _ => 1)
    fuel (.visit (Fin.last k)) counts (1 : F)
  change FieldStack.paths (powerCode v) powerOutput fuel start counts = _ at h
  rw [one_mul, FieldPowers.evaluate] at h
  rw [h]

end FiniteDiagonal.CellTrace

end BorderVNP
end Computability
end OAI

end
