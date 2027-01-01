module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0097
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import Mathlib.Data.List.GetD
public import OAI.Computability.BorderVNP.PlaneProof.S0111
public import OAI.Computability.BorderVNP.PlaneProof.S0180
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0110

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellScanCost

/-! # Cost of traversing the compact cell descriptor

A command visit scans at most the stored input and the current lexical environment. A read
additionally emits one unary symbol per offset. These symbols are charged to the actual output
stream. Empty loop bodies and the terminal scans still receive a charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0170 (fixedJob readJob)

/-- One local visit has space for the entire compact descriptor, the binary expression
procedures, and the lexical environment. -/
noncomputable def visitSize (d H M J S : ℕ) :=
  S + (visitClock d H).eval (visitWidth M M J) + H*(2*M.size+1) + M.size + 1

private theorem scan_single (j : Job) : scanCost [j] = 14*j.input.length+j.ticks+22 := by
  simp [scanCost]; omega

private theorem record_single (row : List Bool) : (records [row]).length = 2*row.length+2 := by
  simp [records,codeWord_length]

private theorem scan_append (xs ys : List Job) : scanCost (xs++ys) ≤ scanCost xs + scanCost ys := by
  simp [scanCost]; omega

private theorem loop_sweep_le (body env : List Bool) (cost weight : ℕ → ℕ) (B cap i n : ℕ)
    (hover : ∀ j, i ≤ j → j < i+n → 1 + Loop.overhead body env j ≤ B)
    (hchild : ∀ j, i ≤ j → j < i+n → cost j ≤ B*(cap+weight j)) :
    Loop.sweepCost body env cost i n ≤ 1+B*(n*(1+cap)+((List.range' i n).map weight).sum) := by
  induction n generalizing i with
  | zero => simp [Loop.sweepCost]
  | succ n ih =>
    have ho := hover i le_rfl (by omega)
    have hc := hchild i le_rfl (by omega)
    have hh := ih (i+1) (fun j hj hk => hover j (by omega) (by omega))
      (fun j hj hk => hchild j (by omega) (by omega))
    simp only [Loop.sweepCost, List.range'_succ, List.map_cons, List.sum_cons, Nat.succ_mul]
    simp only [Nat.mul_add,Nat.mul_one] at hc hh ⊢
    omega

private theorem read_cost (d : ℕ) (e : NatExpr) (env : List ℕ) (X : ℕ)
    (h₁ : ([false,false,true] ++ exprBits d e).length ≤ X)
    (h₂ : (clocks d).expr e env ≤ X) (h₃ : (e.eval env).bits.length ≤ X) (hX : 1 ≤ X) :
    scanCost (jobs (clocks d) d (.read e) env) ≤ 1000*X*(1+work (.read e) env) := by
  let n := e.eval env
  have hc := Nat.mul_le_mul_left (7*n+8) h₃
  have hx := Nat.mul_le_mul_left n hX
  change scanCost [readJob _ _ _ _] ≤ _
  rw [scan_single]
  change 14*([false,false,true] ++ exprBits d e).length +
    (3+(clocks d).expr e env+(7*n+8)*n.bits.length+4*n+9)+22 ≤ _
  have hw : work (.read e) env = n+4 := by simp [work,stream,Stmt.expand,Op.bits,n]
  rw [hw]
  nlinarith only [h₁,h₂,hc,hx,hX]

private theorem fixed_cost (o : Op) (X : ℕ) (hX : 1 ≤ X)
    (hrow : ([false,false,false] ++ o.bits).length ≤ X) :
    scanCost [fixedJob o] ≤ 1000*X := by
  rw [scan_single]
  change 14*([false,false,false] ++ o.bits).length+(3+4*o.bits.length+2)+22 ≤ _
  simp only [List.length_append,List.length_cons,List.length_nil] at *
  omega

private theorem loop_charge {expr body : List Bool} {k X costExpr : ℕ}
    (hin : ([true,false] ++ Loop.payload expr body).length ≤ X) (he : expr.length ≤ X)
    (hb : body.length ≤ X) (hk : k.bits.length ≤ X) (hc : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,false] ++ Loop.payload expr body).length +
      (2+Loop.overheadDispatch expr body k+costExpr)+22+1 ≤ 1000*X*(k+1) := by
  have hh := Nat.mul_le_mul_left (7*k+8) hk
  unfold Loop.overheadDispatch
  nlinarith only [hin,he,hb,hk,hc,hX,hh]

private theorem branch_charge {cond yes no : List Bool} {X vlen costExpr : ℕ}
    (hin : ([true,true] ++ branchPayload cond yes no).length ≤ X) (hc : cond.length ≤ X)
    (hy : yes.length ≤ X) (hn : no.length ≤ X) (hv : vlen ≤ X) (hcost : costExpr ≤ X) (hX : 1 ≤ X) :
    14*([true,true] ++ branchPayload cond yes no).length + 2+costExpr+
      20*(cond.length+yes.length+no.length+vlen+3)+22 ≤ 1000*X := by omega

private theorem scan_bound {d H M J S : ℕ} (s : Stmt) (h : ℕ) (env : List ℕ)
    (fit : s.FitsDepth d h) (lit : s.LiteralLoops) (depthEnv : env.length+h ≤ H)
    (vals : ∀ i ∈ env, i ≤ M) (fields : s.field ≤ M) (lex : s.lexical ≤ J)
    (serial : (serialized d s).length ≤ S) :
    scanCost (jobs (clocks d) d s env) ≤
      1000*visitSize d H M J S * ((M+2)^h*s.mass + work s env) := by
  let X := visitSize d H M J S
  let B := 1000*X
  have hX : 1 ≤ X := by dsimp [X,visitSize]; omega
  have hS : S ≤ X := by dsimp [X,visitSize]; omega
  have hV : (visitClock d H).eval (visitWidth M M J) ≤ X := by dsimp [X,visitSize]; omega
  have hB : 1 ≤ B := by dsimp [B]; omega
  change scanCost _ ≤ B*((M+2)^h*s.mass+work s env)
  induction s generalizing h env with
  | nil =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    change 1 ≤ B*((M+2)^h*1+0)
    simp only [Nat.mul_one,Nat.add_zero]
    exact one_le_mul_of_one_le_of_one_le hB hpow
  | fixed o =>
    have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
    cases o with
    | read k =>
      have hrow : ([false,false,true] ++ exprBits d (.lit k)).length ≤ X := by
        simp only [serialized,wire,record_single] at serial; omega
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) fields (Nat.zero_le _)
      have hh := read_cost d (.lit k) env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
      change scanCost (jobs _ d (.read (.lit k)) env) ≤ _
      exact hh.trans (Nat.mul_le_mul_left _ (by change 1+work (.read (.lit k)) env ≤ (M+2)^h*1+work (.read (.lit k)) env; omega))
    | literal b | guess | nand | sign | guard =>
      apply (fixed_cost _ X hX ?_).trans
      · exact Nat.le_mul_of_pos_right B (by change 0 < (M+2)^h*1+_; omega)
      · simp only [serialized,wire,record_single] at serial; omega
  | read e =>
    have hrow : ([false,false,true] ++ exprBits d e).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    have hv := expression_visit (d := d) (h := H) (by omega) vals e fit fields lex
    have hh := read_cost d e env X hrow (hv.2.1.trans hV) (hv.2.2.trans hV) hX
    exact hh.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_; omega)) _))
  | bit v i =>
    have hb := bit_visit (d := d) (h := H) (by omega) vals v i (max_le_iff.mp fields).1
      (max_le_iff.mp fields).2 (max_le_iff.mp lex).1 (max_le_iff.mp lex).2
    have hcost := hb.2.trans hV
    change scanCost [_] ≤ _
    rw [scan_single]
    have hrow : ([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length ≤ X := by
      simp only [serialized,wire,record_single] at serial; omega
    change 14*([false,true] ++ Coding.code (Address.pack d v,Address.pack d i)).length+
      (2+(clocks d).bit v i env)+22 ≤ _
    have hbase : 1 ≤ (M+2)^h*(Stmt.bit v i).mass+work (.bit v i) env :=
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_pow _ _ (by omega)) (by change 1 ≤ 1+_+_; omega)).trans (Nat.le_add_right ..)
    apply le_trans _ (Nat.mul_le_mul_left B hbase)
    change _ ≤ 1000*X*1; rw [Nat.mul_one]; omega
  | seq a b ha hb =>
    have hs : (serialized d a).length+(serialized d b).length ≤ S := by
      simpa only [serialized,wire,records_append,List.length_append] using serial
    have h₁ := ha h env fit.1 lit.1 depthEnv vals (max_le_iff.mp fields).1 (max_le_iff.mp lex).1 (by omega)
    have h₂ := hb h env fit.2 lit.2 depthEnv vals (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 (by omega)
    apply (scan_append ..).trans ((Nat.add_le_add h₁ h₂).trans ?_)
    simp only [Stmt.mass,work_seq,Nat.mul_add,Nat.mul_one]
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      obtain ⟨⟨k,rfl⟩,hchild⟩ := lit
      let expr := exprBits d (.lit k)
      let body := serialized d s
      have hs : (records [[true,false] ++ Loop.payload expr body]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,false] ++ Loop.payload expr body).length ≤ X := by omega
      simp only [Loop.payload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hsBody : body.length ≤ S := by omega
      have he : expr.length ≤ X := by omega
      have hk : k ≤ M := (max_le_iff.mp fields).1
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals
        (.lit k) (Nat.zero_le _) hk (Nat.zero_le _)
      have hkbits : k.bits.length ≤ X := hv.2.2.trans hV
      have base := loop_charge hin he (hsBody.trans hS) hkbits (hv.2.1.trans hV) hX
      have hEnv : (Coding.code env).length ≤ X := (env_length env H M (by omega) vals).trans (by dsimp [X,visitSize]; omega)
      let cap := (M+2)^h*s.mass
      let weights := fun i => work s (i::env)
      have hsweep := loop_sweep_le body (Coding.code env)
        (fun i => scanCost (jobs (clocks d) d s (i::env))) weights B cap 0 k
        (fun j _ hj => by
          have hj' := Nat.size_le_size (show j ≤ k by omega)
          rw [← Nat.size_eq_bits_len j, ← Nat.size_eq_bits_len k] at hj'
          dsimp [Loop.overhead,B]; omega)
        (fun j _ hj => ih h (j::env) fit.2.2 hchild (by simp; omega)
          (by intro i hi; rcases List.mem_cons.mp hi with rfl|hh; omega; exact vals _ hh)
          (max_le_iff.mp fields).2 (max_le_iff.mp lex).2 hsBody)
      rw [← List.range_eq_range'] at hsweep
      change scanCost [_] ≤ _
      rw [scan_single,work_loop]
      change 14*([true,false] ++ Loop.payload expr body).length+
        (2+Loop.overheadDispatch expr body k+(clocks d).expr (.lit k) env+
        Loop.sweepCost body (Coding.code env) _ 0 k)+22 ≤
        B*((M+2)^(h+1)*(1+1+s.mass)+((List.range k).map weights).sum)
      have room : k+1+k*(1+cap) ≤ (M+2)^(h+1)*(1+1+s.mass) := by
        have hpow := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hcap := Nat.mul_le_mul_right cap hk
        have hmul := Nat.mul_le_mul_left (M+2) hpow
        rw [pow_succ']; dsimp [cap] at hcap ⊢
        nlinarith only [hcap,hmul,hk]
      have htotal := Nat.mul_le_mul_left B (Nat.add_le_add_right room ((List.range k).map weights).sum)
      dsimp only [B] at base hsweep htotal ⊢
      simp only [Nat.mul_add,Nat.mul_one] at base hsweep htotal ⊢
      omega
  | ifEq a b y n iy ino =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      let e := difference a b
      let cond := exprBits d e
      let yes := serialized d y
      let no := serialized d n
      have hs : (records [[true,true] ++ branchPayload cond yes no]).length ≤ S := serial
      rw [record_single] at hs
      have hin : ([true,true] ++ branchPayload cond yes no).length ≤ X := by omega
      simp only [branchPayload,List.length_append,List.length_cons,List.length_nil,codeWord_length] at hs
      have hv := expression_visit (d := d) (h := H) (M := M) (U := M) (J := J) (by omega) vals e
        (by rw [show e = difference a b from rfl,depth_difference]; exact fit.2.1)
        (by rw [show e = difference a b from rfl,difference_field]; exact (max_le_iff.mp fields).1)
        (by rw [show e = difference a b from rfl,difference_lexical]; exact (max_le_iff.mp lex).1)
      have base := branch_charge hin (by omega) (by omega) (by omega) (hv.2.2.trans hV) (hv.2.1.trans hV) hX
      have h₁ := iy h env fit.2.2.1 lit.1 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).1
        (max_le_iff.mp (max_le_iff.mp lex).2).1 (show yes.length ≤ S by omega)
      have h₂ := ino h env fit.2.2.2 lit.2 (by omega) vals (max_le_iff.mp (max_le_iff.mp fields).2).2
        (max_le_iff.mp (max_le_iff.mp lex).2).2 (show no.length ≤ S by omega)
      have room (m : ℕ) (hm : m ≤ (Stmt.ifEq a b y n).mass-1) :
          1+(M+2)^h*m ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass := by
        have hp := Nat.one_le_pow h _ (show 0 < M+2 by omega)
        have hmass : m+1 ≤ (Stmt.ifEq a b y n).mass := by simp only [Stmt.mass] at *; omega
        have hmul := Nat.mul_le_mul_left ((M+2)^h) hmass
        have hstep := Nat.mul_le_mul_right (Stmt.ifEq a b y n).mass
          (Nat.pow_le_pow_right (show 0 < M+2 by omega) (Nat.le_succ h))
        change (M+2)^h*(Stmt.ifEq a b y n).mass ≤ (M+2)^(h+1)*(Stmt.ifEq a b y n).mass at hstep
        simp only [Nat.mul_add,Nat.mul_one] at hmul
        omega
      change scanCost [_] ≤ _
      rw [scan_single]
      change 14*([true,true] ++ branchPayload cond yes no).length + (2+(clocks d).expr e env+
        (if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env) else scanCost (jobs (clocks d) d n env))+
        20*(cond.length+yes.length+no.length+(e.eval env).bits.length+3))+22 ≤ _
      by_cases hab : a.eval env = b.eval env
      · rw [ite_eq_left hab,show work (.ifEq a b y n) env = work y env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room y.mass (by simp [Stmt.mass]; omega)) (work y env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₁ ⊢; omega
      · rw [ite_eq_right hab,show work (.ifEq a b y n) env = work n env by simp [work,Stmt.expand,hab]]
        have hroom := Nat.mul_le_mul_left B (Nat.add_le_add_right (room n.mass (by simp [Stmt.mass]; omega)) (work n env))
        change _ ≤ B at base; simp only [Nat.mul_add,Nat.mul_one] at hroom h₂ ⊢; omega

/-- The generator clock for a bounded-depth program with literal loop bounds. The descriptor
mass pays for repeated empty scans. The emitted stream pays for all unary read offsets. -/
theorem scanCost_le (s : Stmt) (d H : ℕ) (fit : s.FitsDepth d H) (lit : s.LiteralLoops) :
    scanCost (jobs (clocks d) d s []) ≤
      1000*visitSize d H s.field s.lexical (serialized d s).length *
        ((s.field+2)^H*s.mass + work s []) :=
  scan_bound s H [] fit lit (by simp) (by simp) le_rfl le_rfl le_rfl

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryLexical

/-! # Lexical index bound for the complete sparse cell generator

Absolute positions, widths and counts use binary literal fields. Only lexical
loop references contribute to the unary index length in the address evaluator.
No command in the complete cell generator refers to an index larger than two.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

private theorem all_lexical (l : List Term) {bound : ℕ} (h : ∀ t ∈ l, t.lexical ≤ bound) :
    (Term.all l).lexical ≤ bound := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons t ts ih => exact max_le (h t List.mem_cons_self) (ih (fun u hu => h u (.tail _ hu)))

/-- Scratch allocation and disposal contain only a binary bound and fixed opcodes. -/
theorem localFlags_lexical (len : ℕ) (s : Stmt) : (localFlags len s).lexical = s.lexical := by
  simp [localFlags, Stmt.lexical, NatExpr.lexical]

/-- Every public record uses at most three nested counter positions, indexed from zero. -/
theorem recordGuard_lexical_le (boxes : List (List Factor)) (r : Record) :
    (recordGuard boxes r).lexical ≤ 2 := by
  cases r with
  | zero c l p => simp [recordGuard, zeroRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | equal c l p q => simp [recordGuard, equalRow, Stmt.lexical, Term.lexical, NatExpr.lexical]
  | profile c s w hist routes =>
    rw [recordGuard, profileRow, localFlags_lexical]
    exact Profile.profileGen_lexical_le ..
  | box id base c stride => simp [recordGuard, Term.lexical]

/-- The whole stream of public guards preserves the absolute index bound. -/
theorem Directory.recordGuards_lexical_le (D : Directory) : D.recordGuards.lexical ≤ 2 := by
  apply sequence_lexical_le
  intro s hs
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hs
  exact recordGuard_lexical_le D.boxes r

/-- The comparison to each supplied count bit uses the innermost lexical counter. -/
theorem finishCount_lexical_le (base off cap : ℕ) (bits : List ℕ) :
    (finishCount base off cap bits).lexical ≤ 2 := by
  have hb : (digitChecks off bits (.index 0)).lexical ≤ 2 := by
    apply all_lexical
    intro t ht
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp ht
    simp [Term.lexical, NatExpr.lexical]
  simpa [finishCount, Stmt.lexical, NatExpr.lexical, Term.lexical] using hb

/-- Complete subtotal rows retain the bound, including their signed-box traversal. -/
theorem Gadget.row_lexical_le (D : Directory) (id : ℕ) (bits : List ℕ) :
    (Gadget.row D id bits).lexical ≤ 2 := by
  rw [Gadget.row, localFlags_lexical]
  simp only [Gadget.checker, Stmt.lexical, max_le_iff]
  exact ⟨by simp, Gadget.steps_lexical_le D _ _ id, finishCount_lexical_le 0 _ _ bits⟩

/-- At most two is stored in any unary lexical-reference field in a full
cell program, independently of all loop trip counts and private data. -/
theorem Directory.program_lexical_le (D : Directory) (privateWires : ℕ) :
    (D.program privateWires).lexical ≤ 2 := by
  simp only [Directory.program, Directory.checkAssignment, Directory.countGuards,
    Stmt.lexical, NatExpr.lexical, max_le_iff]
  refine ⟨⟨by decide, by decide⟩, D.recordGuards_lexical_le, factorSweep_lexical_le D 0,
    D.rangeGuard_lexical_le, sequence_lexical_le _ ?_⟩
  intro s hs
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp hs
  exact Gadget.row_lexical_le D z.2 z.1

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellVisitWidth

/-! # Binary width of polynomially bounded private loop and address fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting

/-- Bounding a natural by a fixed polynomial costs only linearly many digits in the
binary width of its argument, with the actual leading coefficient and exponent accounted for. -/
theorem size_of_polynomial_field {x n C k : ℕ} (hx : x ≤ C*(n+2)^k) :
    x.size ≤ C.size + k*(n.size+1) := by
  have hb : n+2 ≤ 2^(n.size+1) := by
    have h := Nat.lt_size_self n
    have hp : 0 < 2^n.size := pow_pos (by decide) _
    rw [pow_succ]
    omega
  rw [Nat.size_le,pow_add,Nat.mul_comm k (n.size+1),pow_mul]
  exact hx.trans_lt ((Nat.mul_le_mul_left C (Nat.pow_le_pow_left hb k)).trans_lt
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self C) (pow_pos (pow_pos (by decide) _) _)))

/-- One polynomial in the base parameter's binary width suffices for all lexical and
arithmetic visits when the largest literal and largest actual counter have polynomial bounds. -/
theorem visitClock_polynomial_fields (d h J C₁ k₁ C₂ k₂ : ℕ) :
    ∃ A k : ℕ, 0 < A ∧ 0 < k ∧ ∀ n M U : ℕ,
      M ≤ C₁*(n+2)^k₁ → U ≤ C₂*(n+2)^k₂ →
      (visitClock d h).eval (visitWidth M U J) ≤ A*(n.size+1)^k := by
  let B := 1+J+C₁.size+C₂.size+k₁+k₂
  obtain ⟨A,k,hA,hk,growth⟩ := (visitClock d h).growth
  refine ⟨A*B^k,k,Nat.mul_pos hA (pow_pos (show 0 < B by dsimp [B]; omega) _),hk,?_⟩
  intro n M U hM hU
  have bm := size_of_polynomial_field hM
  have bu := size_of_polynomial_field hU
  have w : visitWidth M U J ≤ B*(n.size+1) := by
    dsimp [B,visitWidth]
    simp only [Nat.add_mul,Nat.one_mul,Nat.mul_add,Nat.mul_one] at *
    omega
  have h := growth (visitWidth M U J) (by dsimp [visitWidth]; omega)
  apply h.trans
  calc A*(visitWidth M U J)^k ≤ A*(B*(n.size+1))^k :=
         Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
       _ = _ := by rw [mul_pow,Nat.mul_assoc]

/-- Every input dimension fits in the physical logarithmic width, for every positive batch
count, including the zero-dimensional input. -/
theorem size_le_logWidth (n r : ℕ) (hr : 1 ≤ r) : n.size ≤ TeamScales.logWidth r n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have npos : 0 < (n : ℝ) := by exact_mod_cast hn
  have rone : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have x : 0 < 2*(n : ℝ)*r := by positivity
  have ceil : Real.logb 2 (2*(n : ℝ)*r) ≤ (TeamScales.logWidth r n : ℝ) := Nat.le_ceil _
  have bound := (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) x).mp ceil
  rw [Real.rpow_natCast] at bound
  have strict : (n : ℝ) < 2*(n : ℝ)*r := by nlinarith only [npos, mul_nonneg npos.le (sub_nonneg.mpr rone)]
  rw [Nat.size_le]
  exact_mod_cast strict.trans_le bound

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACompactPacket

/-!
# Compiling a genuine typed sparse packet entirely inside its private call

The burst carries a single framed metadata packet and an address-ordered list of
external wire values. The private translator consumes the metadata once, preserving
the external values. Literal preparation and sparse command expansion then execute on
the private stacks; neither instruction stream is supplied on the exterior RAM.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactPacket

open CellMacro CellMacro.Generator CellSparse VPVNP.RAMTape VPVNP.BurstRAM
open RationalHitting.StackLanguage

private def translatorPorts : IO → Port
  | .row => scratch | .env => row | .out => env

private def generatorPorts : IO → Port
  | .row => env | .env => row | .out => out

private theorem translator_inj : Function.Injective translatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [translatorPorts,row,env,scratch]
private theorem generator_inj : Function.Injective generatorPorts := by
  intro x y h; cases x <;> cases y <;> simp_all [generatorPorts,row,env,out]

/-- A fixed driver splits the packet from its external bank, invokes the private
translator, seeds the signed bytecode and expands the translated sparse directory. -/
noncomputable def driver (translate : Fragment IO) (d h : ℕ) : Fragment IO :=
  ((Fragment.split row scratch).seq ((translate.mount translatorPorts).seq
    (seed.seq ((generate d h).mount generatorPorts)))).hide

/-- Cost before the physical word decoder, final reversal and signed bytecode interpreter. -/
noncomputable def generationCost (d : ℕ) (metadata external : List Bool) (body : Stmt)
    (translatorCost : ℕ) :=
  2*(7*metadata.length+10) + translatorCost + (5*external.length+2) +
    scanCost (jobs (clocks d) d body [])

/-- The driver supplies the physical external suffix to its translator, which may
restore a sparse encoding to the logical assignment before seeding the bytecode. -/
theorem driver_run_external (translate : Fragment IO) (d h : ℕ) (metadata physical external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata physical []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ physical) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) := by
  let cmds := serialized d body
  let first := bank (codeWord metadata ++ physical) [] [] []
  obtain ⟨a,ha,split⟩ := Fragment.split_run (src := row) (dst := scratch) (by decide)
    first metadata physical rfl rfl
  have mid : Function.update (Function.update first row physical) scratch metadata = bank physical [] [] metadata := by
    funext i; rcases i with (j|u)
    · cases j <;> rfl
    · cases u; rfl
  rw [mid] at split
  have translation : (translate.mount translatorPorts).Runs t
      (bank physical [] [] metadata) (bank external cmds [] []) := by
    apply translate.runs_mount translator_inj compiled
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => exact (hi .env rfl).elim
        | env => exact (hi .out rfl).elim
        | out => rfl
      · cases u; exact (hi .row rfl).elim
  let rev := (stream (external.reverse.map Op.literal)).reverse
  have hs : seed.Runs (5*external.length+2) (bank external cmds [] []) (bank [] cmds rev []) := by
    simpa only [List.append_nil] using seed_run external cmds []
  obtain ⟨b,hb,generated⟩ := generate_run d h body [] rev depth
  have gen : ((generate d h).mount generatorPorts).Runs b (bank [] cmds rev [])
      (bank [] [] ((stream (body.expand [])).reverse ++ rev) []) := by
    apply Fragment.runs_mount _ generator_inj generated
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · rintro (i|u) hi
      · cases i with
        | row => rfl
        | env => exact (hi .row rfl).elim
        | out => exact (hi .out rfl).elim
      · rfl
  have target : (stream ((CompactMachine.withExternal external body).expand [])).reverse =
      (stream (body.expand [])).reverse ++ rev := by
    unfold CompactMachine.withExternal
    simp [CompactMachine.expand_push,stream,rev]
  refine ⟨a+(t+((5*external.length+2)+b)),?_,?_⟩
  · unfold generationCost
    omega
  · rw [target]
    exact Fragment.runs_hide (Fragment.runs_seq _ _ split
      (Fragment.runs_seq _ _ translation (Fragment.runs_seq _ _ hs gen)))

/-- The driver preserves every external assignment bit while materializing the true
sparse bytecode on the private output stack. The translator may use its own scratch. -/
theorem driver_run (translate : Fragment IO) (d h : ℕ) (metadata external : List Bool)
    (body : Stmt) (depth : body.FitsDepth d h) {t : ℕ}
    (compiled : translate.Runs t (io metadata external []) (io [] external (serialized d body))) :
    ∃ cost ≤ generationCost d metadata external body t, (driver translate d h).Runs cost
      (io (codeWord metadata ++ external) [] [])
      (io [] [] (stream ((CompactMachine.withExternal external body).expand [])).reverse) :=
  driver_run_external translate d h metadata external external body depth compiled

/-- The finite table installed at slot zero consumes the packed typed packet, runs
the private translator, and counts all internal assignments with their local weights. -/
theorem typed_cell_sum {w n d h : ℕ} (translate : Fragment IO) (D : Directory)
    (k : ℕ) (ext : List Bool) (hw : 0 < w) (depth : (D.program k).FitsDepth d h)
    {t : ℕ} (compiled : translate.Runs t (io (Packet.bits D k) ext [])
      (io [] ext (serialized d (D.program k))))
    (time : let input := Packet.input D k ext
      let ops := (CompactMachine.withExternal ext (D.program k)).expand []
      2*(3*((CompactFrame.pack w input).length*w) + generationCost d (Packet.bits D k) ext (D.program k) t +
        (2*(stream ops).length+1) + budget ops) ≤ n^25) :
    ∑ o ∈ CompactMachine.choices (driver translate d h) n
        (CompactFrame.pack w (Packet.input D k ext)), o.2.value =
      ∑ x : Fin k → Bool, D.weight (lookup (List.ofFn x ++ ext)) := by
  obtain ⟨cost,hc,run⟩ := driver_run translate d h (Packet.bits D k) ext (D.program k) depth compiled
  exact (CompactMachine.sum_choices_packed _ n hw _ _ run (by dsimp only [Packet.input] at time; omega)).trans
    (CompactMachine.value_external_directory ..)

end RoutingISA.CompactPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxDirectory

/-! # Box ordinals in the transmitted sparse cell packet

The chunk schedule mixes opaque original-site strings with fixed paid-term
factors. The public stable count scan indexes this mixed list. Resolving the
private strings and then traversing the actual directory selects the factors
specified by the corresponding paid tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankBoxOrdinal

open CellSparse CellSparse.Packet.Source ParseBatchSort Crossing
open scoped Classical

variable {Site : Type} {s k w : ℕ}
variable (x : Input s k w → Bool) (owner : Fin s → ℕ) (boxes : Fin s → List (Box Site))
variable (ho : ∀ i, ownerWord x i = owner i) (hc : ∀ i, countWord x i = (boxes i).length)
variable (room : ∀ c, (table owner boxes c).length < 2^w)

/-- Physical box entries in the order read by the chunk encoder's directory. -/
def resolved (fs : Site → List Factor) (c : ℕ) : List (List Factor) :=
  (table owner boxes c).map (factors fs)

/-- The complete bit packet assembled from these merged boxes is the encoding
of the directory indexed by the public scan. -/
theorem packet_bits (fs : Site → List Factor) (c : ℕ) (slot : Site → ℕ)
    (header wires : ℕ) (rows : List Record) (reports : List (List ℕ)) (start : ℕ) :
    (chunks slot header fs start (plan wires (table owner boxes c) rows reports)).flatMap
      RoutingISA.CellPacket.Chunk.bits =
      CellSparse.Packet.bits ⟨resolved owner boxes fs c,rows,reports⟩ wires :=
  CellSparse.Packet.Source.packet_bits _ _ _ _ _ _ _ _

include ho hc room in
/-- The stable public ordinal resolves the genuine one-copy factors, including
for an inherited box whose bits arrived in a private site string. -/
theorem resolved_getD (fs : Site → List Factor) (r : Fin s) (j : Fin (boxes r).length) :
    (resolved owner boxes fs (owner r)).getD
      (value (fun b => (frame s k w).eval x (r,b)) + j.val) [] =
      factors fs ((boxes r).get j) := by
  have h := frame_getD x owner boxes ho hc room r j (Sum.inl [] : Box Site)
  exact (List.getD_map (table owner boxes (owner r)) (.inl []) (factors fs)).trans (congrArg (factors fs) h)

variable {D m : ℕ} {K : Type*} [Field K]
variable (e : PaidIdentity K D m) (position : e.Entry → ℕ) (a : Fin e.count) (v : (e.net a).Site)

include ho hc room in
/-- The emitted public box ID and the mixed directory discharge the lookup
in the paid site's actual occurrence traversal. -/
theorem paid_observations (fs : Site → List Factor) (r : Fin s)
    (atSite : boxes r = [.inl [PaidBox.tableFactor e position a v]]) (copies off : ℕ)
    (physical : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)) → ℕ) (bank : ℕ → Bool) :
    let id := value (fun b => (frame s k w).eval x (r,b))
    let merged := resolved owner boxes fs (owner r)
    let dir := PaidBinding.fragment (PaidBox.widths (e.net a) v) copies off id physical merged
    (∀ rec ∈ dir.records, rec.Valid merged bank) →
      dir.observations bank =
        some (List.ofFn fun i => (false,some (position (PaidBinding.entryAt copies e a v physical bank i)))) := by
  intro id merged dir valid
  let j : Fin (boxes r).length := ⟨0,by simp [atSite]⟩
  have hread := resolved_getD x owner boxes ho hc room fs r j
  have hj : (boxes r).get j = .inl [PaidBox.tableFactor e position a v] := by
    change (boxes r)[0]'j.isLt = _
    simp only [atSite,List.getElem_cons_zero]
  have hbox : merged.getD id [] = [PaidBox.tableFactor e position a v] := by
    simpa only [j,Nat.add_zero,hj,factors,Sum.elim_inl,id_eq,merged,id] using hread
  exact PaidBinding.observations copies off id e position a v physical merged bank hbox valid

end Packing.BankBoxOrdinal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryBoxRebase

/-! # Relocating site-local box references into the merged cell directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Move the box ordinal into its cell-wide interval. All physical wire addresses,
copy counts, strides, selector data and route descriptions stay on the same rows. -/
def Record.rebaseBox (offset : ℕ) : Record → Record
  | .box id base copies stride => .box (offset+id) base copies stride
  | r => r

/-- Every reference made by this row belongs to the given box directory. -/
def Record.BoxRefFits (r : Record) (len : ℕ) : Prop :=
  match r with
  | .box id .. => id < len
  | _ => True

/-- Prefix relocation maps each valid local ordinal into the enlarged directory. -/
theorem Record.rebaseBox_refFits (r : Record) {offset n total : ℕ} (h : r.BoxRefFits n)
    (span : offset+n ≤ total) : (r.rebaseBox offset).BoxRefFits total := by
  cases r <;> simp_all [rebaseBox,BoxRefFits]; omega

/-- The public guard's structural weight is independent of the numerical box ordinal. -/
theorem Record.rebaseBox_guardMassBound (r : Record) (offset : ℕ) :
    (r.rebaseBox offset).guardMassBound = r.guardMassBound := by cases r <;> rfl

/-- At a common numeric field scale, valid local ordinals remain within range after
prefix relocation. The other scalar and list fields retain their original bounds. -/
theorem Packet.recordFields_rebaseBox (r : Record) {offset n U : ℕ} (h : RecordFields r U)
    (href : r.BoxRefFits n) (span : offset+n ≤ U+1) : RecordFields (r.rebaseBox offset) U := by
  cases r with
  | box id base copies stride =>
    obtain ⟨_,_,hb,hc,hs⟩ := h
    change id < n at href
    exact ⟨trivial, by omega, hb, hc, hs⟩
  | _ => exact h

/-- Rebase all rows of one site against the common box table. -/
def Directory.rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ) : Directory :=
  ⟨merged,D.records.map (Record.rebaseBox offset),D.reportedCounts⟩

/-- Relocated ordinals select the original one-copy factors, including in a directory
assembled by an arbitrary stable site scan. The factor sweeps therefore retain their
physical bases, multiplicities, strides, local order, and signed table contents. -/
theorem Directory.blocks_rebaseBoxes_of_getD (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (get : ∀ i < D.boxes.length, merged.getD (offset+i) [] = D.boxes.getD i []) :
    (D.rebaseBoxes merged offset).blocks = D.blocks := by
  simp only [rebaseBoxes,blocks,List.filterMap_map]
  apply List.filterMap_congr
  intro r hr
  cases r with
  | box id base copies stride =>
    have eq := get id (h _ hr)
    change some (⟨base,copies,stride,merged.getD (offset+id) []⟩ : BoxBlock) =
      some ⟨base,copies,stride,D.boxes.getD id []⟩
    rw [eq]
  | _ => rfl

/-- Every local block is resolved identically after inserting earlier and later
sites into the cell packet. The ordinal offset is exactly the preceding list length. -/
theorem Directory.blocks_rebaseBox (D : Directory) (pre post : List (List Factor))
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).blocks = D.blocks := by
  apply D.blocks_rebaseBoxes_of_getD _ _ h
  intro i hi
  rw [List.append_assoc,List.getD_append_right _ _ _ _ (Nat.le_add_right ..),
    Nat.add_sub_cancel_left,List.getD_append _ _ _ _ hi]

/-- The list of public record validity checks before and after relocation agrees on
every physical bank. A valid reference still denotes an actual directory entry. -/
theorem Directory.records_valid_rebaseBoxes (D : Directory) (merged : List (List Factor)) (offset : ℕ)
    (bank : ℕ → Bool) (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length)
    (span : offset+D.boxes.length ≤ merged.length) :
    (∀ r ∈ (D.rebaseBoxes merged offset).records, r.Valid merged bank) ↔
      ∀ r ∈ D.records, r.Valid D.boxes bank := by
  have hr (r : Record) (hm : r ∈ D.records) : (r.rebaseBox offset).Valid merged bank ↔ r.Valid D.boxes bank := by
    cases r with
    | box id base copies stride =>
      have hi : id < D.boxes.length := h _ hm
      change offset+id < merged.length ↔ id < D.boxes.length
      omega
    | _ => rfl
  constructor
  · intro yes r hm; exact (hr r hm).mp (yes _ (List.mem_map.mpr ⟨r,hm,rfl⟩))
  · intro yes r hm
    change r ∈ D.records.map (Record.rebaseBox offset) at hm
    obtain ⟨orig,horig,rfl⟩ := List.mem_map.mp hm
    exact (hr orig horig).mpr (yes orig horig)

/-- The site contribution to the signed cell weight is invariant under genuine
prefix rebasing, with identical incoming physical bits and advertised subtotals. -/
theorem Directory.weight_rebaseBox (D : Directory) (pre post : List (List Factor)) (bank : ℕ → Bool)
    (h : ∀ r ∈ D.records, r.BoxRefFits D.boxes.length) :
    (D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length).weight bank = D.weight bank := by
  let E := D.rebaseBoxes (pre ++ D.boxes ++ post) pre.length
  have ho : E.occurrences = D.occurrences := by
    rw [← E.blocks_visits,← D.blocks_visits]
    exact congrArg (List.flatMap BoxBlock.visits) (D.blocks_rebaseBox pre post h)
  have hv := D.records_valid_rebaseBoxes (pre ++ D.boxes ++ post) pre.length bank h (by simp)
  change E.weight bank = D.weight bank
  unfold Directory.weight Directory.observations
  rw [ho]
  change (∀ r ∈ E.records, r.Valid E.boxes bank) ↔ _ at hv
  cases D.occurrences.mapM (fun occ => occ.factor.observe bank occ.offset occ.copy) with
  | none => rfl
  | some obs =>
    dsimp only
    by_cases cond : (∀ r ∈ D.records, r.Valid D.boxes bank) ∧ countsValid bank D.reportedCounts obs
    · have yes : (∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs :=
        ⟨hv.mpr cond.1,cond.2⟩
      rw [ite_eq_left yes, ite_eq_left cond]
    · have no : ¬ ((∀ r ∈ E.records, r.Valid E.boxes bank) ∧ countsValid bank E.reportedCounts obs) :=
        fun yes => cond ⟨hv.mp yes.1,yes.2⟩
      rw [ite_eq_right no, ite_eq_right cond]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankSiteHooks

/-! # Physical site acceptance for an emitted seed and its clipped hooks

The seed compiler's actual origin packet and terminal packets read the public
site offsets and canonical cable starts. The terminal assignments may belong to
different cells. Each clipped wire supplies its own side of the gathered word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open Crossing Crossing.Profile Crossing.Profile.Cell Shortening Shortening.SeedIntervals
open BankPacket BankCircuit CellSparse
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
variable (raw : Raw e → ℕ)

/-- The public operands of the seed's origin packet. -/
noncomputable def originWords : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inl ()) i)

/-- The public operands of one actual terminal of the seed. -/
noncomputable def terminalWords (t : Fin D × Bool) : SiteInput D e.count → ℕ :=
  fun i => word e raw (pin e (.inr (.inl t)) i)

variable (first : Fin D × Bool)

/-- The returned origin records test the selector words at the physical bases
and fix all allocated bits behind the emitted origin offset. -/
theorem emitted_origin_accept (j : ℕ) (p : Fin e.count → ℕ)
    (hcount : ∀ i, raw (.inl i) = i.elim j p) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    let x := originWords e raw
    let L := originLayout (Fin D × Bool) j e.count
    let phys := fun u => physicalPort m x (.inl u)
    (∀ r ∈ emitted e first raw (.inl ()),r.Valid boxes bank) ↔
      Stages L (fun t => bank (x none+t)) (fun u i k => bank ((phys u).atBit i k)) ∧
        originTest first p (fun u => selector (j := j) bank (phys u)) := by
  apply origin_accept_iff
  change headerWord (D := D) m (fun i => raw (.inl i)) = _
  rw [funext hcount]

/-- The linear terminal destination addressed by all clipped hooks of this orientation. -/
noncomputable def gatheredPort (j : ℕ) (p : Fin e.count → ℕ) (t : Fin D × Bool) : Port :=
  ((terminalLayout j m p).port (.inr (.inl ()))).shift (terminalWords e raw t none)

variable [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {S : Type} (bin : N.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (siteName : N.Site → ℕ) (positive : N.Edge → Bool) (a : S)
variable (cuts : Ports ((layout N bin perm m).cutWidths ((partition N bin perm m).part a)))
variable (hooks : ∀ d, {z : N.Edge // bin z = some (perm d a)} → Bool → Port)
variable (boxes : Fin D × Bool → List (List Factor)) (bank : Fin D × Bool → ℕ → Bool)

/-- All emitted terminal packets and all clipped-hook rows accept exactly the
physical terminal predicates on the true gathered exterior words. Each accepted
assignment has the prescribed padded auxiliary bits at every terminal. -/
theorem emitted_terminals_hooks_accept (p : Fin e.count → ℕ)
    (hp : ∑ t, p t = blocks N bin perm m a)
    (hcount : ∀ i, raw (.inl i) = i.elim (blocks N bin perm m a) p)
    (hread : ∀ d z src k, let r := endpointRecord N bin perm m binName siteName positive a d z src
      bank (d,r.side) ((hooks d z src).atBit 0 k.val) = hookBit N bin perm m a cuts d z src k) :
    let j := blocks N bin perm m a
    let L := terminalLayout j m p
    let gathered := (bundle N bin perm m positive a).gather cuts
    ((∀ t r, r ∈ emitted e first raw (.inr (.inl t)) → r.Valid (boxes t) (bank t)) ∧
      ∀ d z src, let r := endpointRecord N bin perm m binName siteName positive a d z src
        (directHook r.wire (hooks d z src) (gatheredPort e raw j p (d,r.side))).Valid
          (boxes (d,r.side)) (bank (d,r.side))) ↔
    ∀ t, let x := terminalWords e raw t
      let phys := fun r => physicalPort m x (.inr r)
      let s := selector (A := e.count) (j := j) (bank t) (phys (.inl ()))
      let f := feeders (b := m) p (bank t) (fun a' => phys (.inr (.inr a')))
      Stages L (fun i => bank t (x none+i)) (terminalData p s f (gathered t)) ∧
        terminalTest p s f (gathered t) := by
  intro j L gathered
  rw [directHooksAt_iff N bin perm m binName siteName positive a cuts hooks
    (gatheredPort e raw j p) boxes bank hread]
  have hh (t : Fin D × Bool) :
      localHeader (terminalWords e raw t) = headerWord m (fun i => i.elim j p) := by
    change headerWord (D := D) m (fun i => raw (.inl i)) = _
    rw [funext hcount]
  have one (t : Fin D × Bool) := terminal_accept_iff m j p (terminalWords e raw t) (hh t)
    (boxes t) (bank t) hp (gathered t)
  constructor
  · rintro ⟨hrec,hhook⟩ t
    exact (one t).mp ⟨hrec t,hhook t⟩
  · intro h
    exact ⟨fun t => ((one t).mpr (h t)).1,fun t => ((one t).mpr (h t)).2⟩

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxPhysical

/-! # Actual cable bases of a sewn paid-term site

Each paid-site input row names either an original term edge or a feeder
from a physical terminal. Its public base is the shared internal or supplied
wire address of that cable in the owning cell. The resulting box reads the
same paid-table addresses as the actual sewn output factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidPhysical

open Crossing Crossing.CellBox PaidBox CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0069 (bundleWidth)
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
  {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

private noncomputable abbrev G := (output e p bin perm positive first q).layout

variable (s : A) (a : Fin e.count) (v : (e.net a).Site)

/-- The sewn site's name in the actual combining-step output. -/
def site : (G e p bin perm positive first q).Site := .inr ⟨s,.inr (.inr ⟨a,v⟩)⟩

/-- Incidence of a physical internal term cable or feeder at this bank site. -/
def cable (r : PaidBox.Bundle (e.net a) v) :
    {u : (G e p bin perm positive first q).Edge // (G e p bin perm positive first q).src u =
      site e p bin perm positive first q s a v ∨ (G e p bin perm positive first q).dst u =
        site e p bin perm positive first q s a v} := by
  rcases r with ⟨u,hu⟩ | ⟨u,hu⟩
  · refine ⟨.inr (.inr ⟨s,.inr (.inr ⟨a,u⟩)⟩), hu.imp ?_ ?_⟩ <;> exact congrArg (site e p bin perm positive first q s a)
  · exact ⟨.inr (.inr ⟨s,.inr (.inl (a,u))⟩),Or.inr (congrArg (site e p bin perm positive first q s a) hu)⟩

omit [Fintype P] in
private theorem cable_width (r : PaidBox.Bundle (e.net a) v) :
    (G e p bin perm positive first q).width (cable e p bin perm positive first q s a v r).val =
      (q s).val a * bundleWidth (e.net a) v r := by cases r <;> rfl

/-- The actual profile-internal cable words as a restriction of the complete sewn assignment. -/
def profileWires (y : (G e p bin perm positive first q).Assignment) :
    (e.profile (blocks p.layout bin perm m s) (q s).val).Assignment :=
  fun u => y (.inr (.inr ⟨s,u⟩))

omit [Fintype P] in
/-- Exact local factor of the sewn pack, read directly at the old one-copy table addresses. -/
theorem site_read (y : (G e p bin perm positive first q).Assignment) (x : Ports bits) :
    (G e p bin perm positive first q).read (output e p bin perm positive first q).table y x
      (site e p bin perm positive first q s a v) =
    ∏ i : Fin ((q s).val a), e.entry (selectedEntry e a v (q s).val (profileWires e p bin perm positive first q s y) i) :=
  rfl

private def oneLane (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    Lane (e.net a) v := Equiv.sumSigmaDistrib (fun r => Fin (bundleWidth (e.net a) v r)) ⟨r,k⟩

omit [NeZero D] in
private theorem orderedLane (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v)))
    (k : Fin (widths (e.net a) v r)) :
    (laneOrder (e.net a) v).symm (finSigmaFinEquiv ⟨r,k⟩) =
      oneLane e a v ((Fintype.equivFin _).symm r) k := by
  let read (z : Σ t, Fin (widths (e.net a) v t)) := oneLane e a v ((Fintype.equivFin _).symm z.1) z.2
  exact congrArg read ((finSigmaFinEquiv (n := widths (e.net a) v)).symm_apply_apply ⟨r,k⟩)

omit [Fintype P] in
private theorem readLane (y : (G e p bin perm positive first q).Assignment) (i : Fin ((q s).val a))
    (r : PaidBox.Bundle (e.net a) v) (k : Fin (bundleWidth (e.net a) v r)) :
    y (cable e p bin perm positive first q s a v r).val
      (Fin.cast (cable_width e p bin perm positive first q s a v r).symm (finProdFinEquiv (i,k))) =
    bankLanes e.net antipodalPosition (fun u => by obtain ⟨i,b⟩ := u; cases b <;> simp [antipodalPosition])
      (q s).val (profileWires e p bin perm positive first q s y) a v i (oneLane e a v r k) := by
  cases r <;> rfl

variable {C : Type} (cell : (G e p bin perm positive first q).Site → C)
  {edges ports sites : ℕ} (edgeID : (G e p bin perm positive first q).Edge ↪ Fin edges)
  (portID : P ↪ Fin ports) (aux : (G e p bin perm positive first q).Site → ℕ)

private abbrev V := site e p bin perm positive first q s a v
private abbrev c := cell (V e p bin perm positive first q s a v)

/-- Canonical cable-base column for the site's frozen public packet. -/
noncomputable def bases (r : Fin (Fintype.card (PaidBox.Bundle (e.net a) v))) : ℕ :=
  CellAddresses.wireBase (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)
    edgeID portID aux ⟨V e p bin perm positive first q s a v,rfl⟩
      (cable e p bin perm positive first q s a v ((Fintype.equivFin _).symm r))

/-- With the actual shared cable bases installed, every copied lane is the
one selected by the paid profile network on the cell's physical wire assignment. -/
theorem physical_data
    (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
    (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
    (i : Fin ((q s).val a)) (k : Fin (arity e a v)) :
    let G := G e p bin perm positive first q
    let c := cell (V e p bin perm positive first q s a v)
    let b := bases e p bin perm positive first q s a v cell edgeID portID aux
    let bank := lookup (CellAddresses.bank G cell c aux g z x)
    let y := CellAddresses.assignment G cell c edgeID portID g x
    PaidBinding.data (widths (e.net a) v) ((q s).val a) b bank i k =
      PaidBox.data e a v (q s).val (profileWires e p bin perm positive first q s y) i k := by
  dsimp only
  let G := G e p bin perm positive first q
  let u := V e p bin perm positive first q s a v
  let c := cell u
  let w := widths (e.net a) v
  let b := bases e p bin perm positive first q s a v cell edgeID portID aux
  let bank := lookup (CellAddresses.bank G cell c aux g z x)
  let y := CellAddresses.assignment G cell c edgeID portID g x
  obtain ⟨⟨r,k⟩,rfl⟩ := (finSigmaFinEquiv (n := w)).surjective k
  let u' := (Fintype.equivFin (PaidBox.Bundle (e.net a) v)).symm r
  let edge := cable e p bin perm positive first q s a v u'
  let lane := Fin.cast (cable_width e p bin perm positive first q s a v u').symm (finProdFinEquiv (i,k))
  have hv := CellAddresses.assignment_at G cell c edgeID portID aux g z x ⟨u,rfl⟩ edge lane
  have hpos : lane.val = i.val*w r+k.val := by simp [lane,u',w,widths,Nat.mul_comm,Nat.add_comm]
  change PaidBinding.data w ((q s).val a) b bank i (finSigmaFinEquiv ⟨r,k⟩) = _
  rw [PaidBinding.data,(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,k⟩, PaidBox.data,orderedLane]
  exact (by simpa only [hpos,Nat.add_assoc,b,bases,bank,u',edge] using hv :
    bank (b r + i.val*w r+k.val) = y edge.val lane).trans
    (readLane e p bin perm positive first q s a v y i u' k)

local notation3 "G₀" => G e p bin perm positive first q
local notation3 "v₀" => V e p bin perm positive first q s a v
local notation3 "c₀" => cell v₀
local notation3 "copies₀" => Subtype.val (q s) a
local notation3 "bases₀" => bases e p bin perm positive first q s a v cell edgeID portID aux
local notation3 "widths₀" => widths (e.net a) v

variable (g : Fin (CellAddresses.guessedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)
  (z : Fin (CellAddresses.siteSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell) aux) → Bool)
  (x : Fin (CellAddresses.suppliedSize (G e p bin perm positive first q) cell (c e p bin perm positive first q s a v cell)) → Bool)

local notation3 "bank₀" => lookup (CellAddresses.bank G₀ cell c₀ aux g z x)
local notation3 "y₀" => CellAddresses.assignment G₀ cell c₀ edgeID portID g x
local notation3 "profile₀" => profileWires e p bin perm positive first q s y₀

private theorem entry_eq (i : Fin copies₀) :
    PaidBinding.entryAt copies₀ e a v bases₀ bank₀ i = selectedEntry e a v (q s).val profile₀ i := by
  let encode (b : Lane (e.net a) v → Bool) : e.Entry :=
    ⟨a,v,(fun u k => b (.inl ⟨u,k⟩)),(fun u k => b (.inr ⟨u,k⟩))⟩
  let incoming := fun l => PaidBinding.data widths₀ copies₀ bases₀ bank₀ i (laneOrder (e.net a) v l)
  let exactBits := bankLanes e.net antipodalPosition (fun u => by obtain ⟨j,b⟩ := u; cases b <;> simp [antipodalPosition])
    (q s).val profile₀ a v i
  change encode incoming = encode exactBits
  apply congrArg encode
  funext l
  have h := physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i
    (laneOrder (e.net a) v l)
  exact h.trans (congrArg exactBits ((laneOrder (e.net a) v).symm_apply_apply l))

private theorem canonical_eq :
    PaidBinding.canonical widths₀ copies₀ bases₀ bank₀ = siteBank e a v (q s).val profile₀ := by
  have hd := funext fun i => funext fun k =>
    physical_data e p bin perm positive first q s a v cell edgeID portID aux g z x i k
  unfold PaidBinding.canonical siteBank
  rw [hd]

variable (siteID : (G e p bin perm positive first q).Site ↪ Fin sites) (id : ℕ) (boxes : List (List Factor))
local notation3 "off₀" => CellAddresses.siteBase G₀ cell c₀ siteID aux ⟨v₀,rfl⟩
local notation3 "dir₀" => PaidBinding.fragment widths₀ copies₀ off₀ id bases₀ boxes

/-- The emitted merged segment accepts exactly the intended private site word. Its
canonical value depends solely on the shared guessed and supplied cables, so it
can be used directly in the unique-staging sum for the entire cell. -/
theorem staging_iff (hsize : aux v₀ = copies₀*arity e a v + copies₀*arity e a v) :
    (∀ r ∈ (dir₀).records, r.Valid boxes bank₀) ↔ id < boxes.length ∧
      ∀ k : Fin (aux v₀), CellAddresses.siteWords G₀ cell c₀ siteID aux z ⟨v₀,rfl⟩ k =
        siteBank e a v (q s).val profile₀ k.val := by
  change (∀ r ∈ (BankPacket.Paid.rows widths₀).map
    (BankPacket.RecordCode.read (PaidBinding.fields widths₀ copies₀ off₀ id bases₀)), r.Valid boxes bank₀) ↔ _
  rw [PaidBinding.valid_iff, canonical_eq e p bin perm positive first q s a v cell edgeID portID aux g z x]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun k => ?_⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).symm.trans
      (h k.val (k.isLt.trans_le hsize.le))
  · rintro ⟨hi,h⟩
    refine ⟨hi,fun t ht => ?_⟩
    let k : Fin (aux v₀) := ⟨t,ht.trans_le hsize.symm.le⟩
    exact (CellAddresses.site_at G₀ cell c₀ aux siteID g z x ⟨v₀,rfl⟩ k).trans (h k)

/-- The actual merged-ID packet reads precisely the entries whose product is the
physical paid-term table of the sewn pack on this cell's wire assignment. -/
theorem observations_and_read (position : e.Entry → ℕ)
    (hbox : boxes.getD id [] = [tableFactor e position a v])
    (hvalid : ∀ r ∈ (dir₀).records, r.Valid boxes bank₀) (ports : Ports bits) :
    let entries := fun i => selectedEntry e a v (q s).val profile₀ i
    (dir₀).observations bank₀ = some (List.ofFn fun i => (false,some (position (entries i)))) ∧
    (G₀).read (output e p bin perm positive first q).table y₀ ports v₀ = ∏ i, e.entry (entries i) := by
  refine ⟨?_,site_read e p bin perm positive first q s a v y₀ ports⟩
  rw [PaidBinding.observations _ _ _ _ _ _ _ _ _ _ hbox hvalid]
  congr 2
  funext i
  rw [entry_eq e p bin perm positive first q s a v cell edgeID portID aux g z x i]

omit [NeZero D] in
/-- The slot supplied by the stable merged-ordinal frame resolves to the paid
factor when the fixed one-copy site directory is installed at that public row. -/
theorem box_lookup {S k w : ℕ} (position : e.Entry → ℕ) (input : BankBoxOrdinal.Input S k w → Bool)
    (owner : Fin S → ℕ) (table : Fin S → List (List Factor)) (site : Fin S)
    (ho : ∀ i, BankBoxOrdinal.ownerWord input i = owner i)
    (hc : ∀ i, BankBoxOrdinal.countWord input i = (table i).length)
    (room : ∀ c, (BankBoxOrdinal.table owner table c).length < 2^w)
    (paid : table site = [[tableFactor e position a v]]) :
    (BankBoxOrdinal.table owner table (owner site)).getD
      (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b))) [] =
        [tableFactor e position a v] := by
  let j : Fin (table site).length := ⟨0,by simp [paid]⟩
  have h := BankBoxOrdinal.frame_getD input owner table ho hc room site j []
  have hj : (table site).get j = [tableFactor e position a v] := by
    change (table site)[0]'j.isLt = _
    simp [paid]
  change (BankBoxOrdinal.table owner table (owner site)).getD
    (ParseBatchSort.value (fun b => (BankBoxOrdinal.frame S k w).eval input (site,b)) + 0) [] = _ at h
  rw [Nat.add_zero] at h
  exact h.trans hj

end Packing.PaidPhysical

end BorderVNP
end Computability
end OAI

end
