module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0170
public import OAI.Computability.BorderVNP.PlaneProof.S0163
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0090
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0171
public import OAI.Computability.BorderVNP.PlaneProof.S0152
public import OAI.Computability.BorderVNP.PlaneProof.S0110

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellGeneratorMachine

/-! # The private sparse command generator on finite named stacks

Its finite control depends on the permitted address and block nesting depths. Input fields,
copy counts, site metadata and profile descriptors stay on the tapes. Only a selected
conditional child runs. Repetition calls its stored body in ascending occurrence order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open VPVNP.RAMTape CellSparse RationalHitting.StackLanguage

/-- Actual binary arithmetic clocks of the installed address and bit procedures. -/
noncomputable def clocks (d : ℕ) : Clocks where
  expr a env := (evalClock d).eval ((Coding.code (Address.pack d a,env)).length+1)
  bit v i env := (bitClock d).eval ((Coding.code ((Address.pack d v,Address.pack d i),env)).length+1)

private def reject : Fragment IO := .plain (.ofRoutine (.halt false))

private noncomputable def leaves (d : ℕ) : Fragment IO :=
  Fragment.select .row (Fragment.select .row fixedLeaf (readLeaf (eval d))) (bitLeaf d)

/-- Finite command dispatcher. The two nested constructs can call only the next smaller
nesting depth, while a sequence has no effect on that depth. -/
noncomputable def handler (d : ℕ) : ℕ → Fragment IO
  | 0 => Fragment.select .row (leaves d) reject
  | h+1 => let child := scan (handler d h)
           Fragment.select .row (leaves d) (Fragment.select .row
             (Loop.dispatch (eval d) child) (Branch.dispatch (eval d) child))

/-- Executable fixed private generator on compact framed input. -/
noncomputable def generate (d h : ℕ) : Fragment IO := scan (handler d h)

private theorem set_input (r e o z : List Bool) :
    Function.update (io r e o) .row z = io z e o := by funext i; cases i <;> simp [io]

private theorem zeroTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : lo.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_false (s := io (false::r) env out) rfl
  rwa [set_input]

private theorem oneTag {lo hi : Fragment IO} {r env out emitted : List Bool} {t : ℕ}
    (h : hi.Runs t (io r env out) (io [] env emitted)) :
    (Fragment.select .row lo hi).Runs (t+1) (io (true::r) env out) (io [] env emitted) := by
  apply Fragment.runs_select_true (s := io (true::r) env out) rfl
  rwa [set_input]

private theorem low {d h t : ℕ} {r env out emitted : List Bool}
    (hr : (leaves d).Runs t (io r env out) (io [] env emitted)) :
    (handler d h).Runs (t+1) (io (false::r) env out) (io [] env emitted) := by
  cases h <;> exact zeroTag hr

private def checked (d h : ℕ) (env : List ℕ) (j : Job) : Prop :=
  ∀ acc, ∃ t ≤ j.ticks, (handler d h).Runs t (io j.input (Coding.code env) acc)
    (io [] (Coding.code env) (j.output.reverse ++ acc))

private theorem scan_checked {d h : ℕ} {s : Stmt} {env : List ℕ} (acc : List Bool)
    (ok : ∀ j ∈ jobs (clocks d) d s env, checked d h env j) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env),
      (generate d h).Runs t (io (serialized d s) (Coding.code env) acc)
        (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ acc)) := by
  obtain ⟨t, ht, hr⟩ := scan_run (handler d h) Job.input Job.output Job.ticks (Coding.code env)
    (jobs (clocks d) d s env) acc ok
  rw [job_inputs, job_outputs] at hr
  exact ⟨t,ht,hr⟩

private theorem fixed_ok (d h : ℕ) (env : List ℕ) (o : Op) :
    checked d h env ⟨[false,false,false] ++ o.bits,o.bits,3+4*o.bits.length+2⟩ := by
  intro out
  obtain ⟨t,ht,hr⟩ := fixedLeaf_run o.bits (Coding.code env) out
  exact ⟨t+1+1+1, show t+1+1+1 ≤ 3+4*o.bits.length+2 by omega, low (zeroTag (zeroTag hr))⟩

private theorem read_ok (d h : ℕ) (a : NatExpr) (env : List ℕ) (ha : Address.depth a ≤ d) :
    ∀ j ∈ jobs (clocks d) d (.read a) env, checked d h env j := by
  intro j hj
  obtain rfl := List.mem_singleton.mp hj
  intro out
  obtain ⟨e,he,run⟩ := eval_run d a env out ha
  obtain ⟨t,ht,hr⟩ := readLeaf_run (eval d) (exprBits d a) (Coding.code env) out (a.eval env) run
  refine ⟨t+1+1+1, ?_, low (zeroTag (oneTag hr))⟩
  change t+1+1+1 ≤ 3+_+(7*(a.eval env)+8)*(a.eval env).bits.length+4*(a.eval env)+9
  change e ≤ (clocks d).expr a env at he
  omega

private theorem all_checked (d h : ℕ) (s : Stmt) (env : List ℕ) (hs : s.FitsDepth d h) :
    ∀ j ∈ jobs (clocks d) d s env, checked d h env j := by
  induction s generalizing h env with
  | nil => simp [jobs]
  | fixed o =>
    cases o with
    | read k => exact read_ok d h (.lit k) env (Nat.zero_le _)
    | literal b | guess | nand | guard | sign =>
      intro j hj; obtain rfl := List.mem_singleton.mp hj; exact fixed_ok d h env _
  | read a => exact read_ok d h a env hs
  | bit v i =>
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨t,ht,hr⟩ := bitLeaf_run d v i env acc hs.1 hs.2
    refine ⟨t+1+1, ?_, low (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).bit v i env
    change t ≤ (clocks d).bit v i env at ht
    omega
  | seq a b iha ihb =>
    intro j hj
    rcases List.mem_append.mp hj with h | h
    · exact iha _ env hs.1 j h
    · exact ihb _ env hs.2 j h
  | loop a b ih =>
    obtain ⟨hh, ha, hb⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    obtain ⟨e,he,evalRun⟩ := eval_run d a env acc ha
    let emit (i : ℕ) := stream (b.expand (i::env))
    let cost (i : ℕ) := scanCost (jobs (clocks d) d b (i::env))
    have child (i : ℕ) (_hi : i < a.eval env) (out : List Bool) :
        ∃ t ≤ cost i, (generate d h).Runs t (io (serialized d b) (codeWord i.bits ++ Coding.code env) out)
          (io [] (codeWord i.bits ++ Coding.code env) ((emit i).reverse ++ out)) :=
      scan_checked out (ih h (i::env) hb)
    obtain ⟨t,ht,hr⟩ := Loop.dispatch_run (eval d) (generate d h) (exprBits d a) (serialized d b)
      (Coding.code env) acc (a.eval env) emit cost evalRun child
    have hemit : (List.range (a.eval env)).flatMap emit = stream ((Stmt.loop a b).expand env) := by
      simp [Stmt.expand,emit,stream,List.flatMap_assoc]
    rw [hemit] at hr
    refine ⟨t+1+1, ?_, oneTag (zeroTag hr)⟩
    change t+1+1 ≤ 2+Loop.overheadDispatch (exprBits d a) (serialized d b) (a.eval env)+
      (clocks d).expr a env+Loop.sweepCost (serialized d b) (Coding.code env) cost 0 (a.eval env)
    change e ≤ (clocks d).expr a env at he
    omega
  | ifEq a b y n ihy ihn =>
    obtain ⟨hh, hd, hy, hn⟩ := hs
    obtain ⟨h,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : h ≠ 0)
    intro j hj; obtain rfl := List.mem_singleton.mp hj
    intro acc
    let branch := Stmt.ifEq a b y n
    let answer := (stream (branch.expand env)).reverse ++ acc
    let c := if a.eval env = b.eval env then scanCost (jobs (clocks d) d y env)
      else scanCost (jobs (clocks d) d n env)
    have choice : ∃ t ≤ c, (generate d h).Runs t
        (io (if a.eval env = b.eval env then serialized d y else serialized d n) (Coding.code env) acc)
        (io [] (Coding.code env) answer) := by
      by_cases eq : a.eval env = b.eval env
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_true] using
          scan_checked acc (ihy h env hy)
      · simpa only [c,answer,branch,Stmt.expand,eq,ite_false] using
          scan_checked acc (ihn h env hn)
    obtain ⟨tc,htc,hc⟩ := choice
    obtain ⟨t,ht,hr⟩ := Branch.eval_dispatch d (generate d h) a b env (serialized d y)
      (serialized d n) acc answer hd hc
    refine ⟨t+1+1, ?_, oneTag (oneTag hr)⟩
    change t+1+1 ≤ 2+(clocks d).expr (difference a b) env+c+Branch.overhead _ _ _ _
    change t ≤ (clocks d).expr (difference a b) env+tc+Branch.overhead _ _ _ _ at ht
    dsimp only [exprBits]
    omega

/-- The actual fixed finite private generator expands every compact input satisfying its
declared syntax depths into exactly the required chronological instruction stream, within
the sum of the individual field, iteration, and command scan bounds. -/
theorem generate_run (d h : ℕ) (s : Stmt) (env : List ℕ) (out : List Bool) (hs : s.FitsDepth d h) :
    ∃ t ≤ scanCost (jobs (clocks d) d s env), (generate d h).Runs t
      (io (serialized d s) (Coding.code env) out)
      (io [] (Coding.code env) ((stream (s.expand env)).reverse ++ out)) :=
  scan_checked out (all_checked d h s env hs)

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSerializedLength

/-! # Length of the sparse program actually consumed by the private machine

The serialized record stream keeps one copy of each loop body, and one copy of each
branch. Framing multiplies length only when a program crosses a control level.
Sequences are simply concatenated, independent of their nesting.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open CellSparse RationalHitting.StackLanguage

/-- Concatenating two command directories concatenates their framed streams. -/
theorem records_append (s t : List (List Bool)) : records (s++t) = records s ++ records t := by
  induction s with
  | nil => rfl
  | cons i s ih => simp [records, ih]

private theorem single_length (w : List Bool) : (records [w]).length = 2*w.length+2 := by
  simp [records, codeWord_length, Nat.add_assoc]

private theorem bounded_expr (d M J : ℕ) (e : NatExpr) (hm : e.field ≤ M) (hj : e.lexical ≤ J) :
    (exprBits d e).length ≤ 64^(d+1)*(1+M.size+J) :=
  (Address.pack_length d e).trans (Nat.mul_le_mul_left _ (by have := Nat.size_le_size hm; omega))

private theorem bounded_stream (d M J : ℕ) (s : Stmt) (h : ℕ)
    (fit : s.FitsDepth d h) (hf : s.field ≤ M) (hj : s.lexical ≤ J) :
    (serialized d s).length ≤ (16^(h+1)*(64^(d+1)*(1+M.size+J)))*s.mass := by
  let B := 64^(d+1)*(1+M.size+J)
  have hB : 2 ≤ B := by
    have hpow : 64^1 ≤ 64^(d+1) := Nat.pow_le_pow_right (by decide) (by omega)
    have := Nat.mul_le_mul (show 2 ≤ 64^(d+1) by norm_num at hpow; omega) (show 1 ≤ 1+M.size+J by omega)
    simpa [B] using this
  have hframe (k : ℕ) : 16*B ≤ 16^(k+1)*B := by
    have hh : 16^1 ≤ 16^(k+1) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.mul_le_mul_right B (by simpa using hh)
  have addr (e : NatExpr) (hm : e.field ≤ M) (he : e.lexical ≤ J) : (exprBits d e).length ≤ B :=
    bounded_expr d M J e hm he
  change (serialized d s).length ≤ (16^(h+1)*B)*s.mass
  induction s generalizing h with
  | nil => simp [serialized,wire,records,Stmt.mass]
  | fixed op =>
    cases op <;> simp only [serialized, wire, Stmt.mass, single_length, List.length_append,
      List.length_cons, List.length_nil, Op.bits, Nat.mul_one] at *
    case read k =>
      have := addr (.lit k) hf (Nat.zero_le _)
      have := hframe h
      omega
    all_goals have := hframe h; omega
  | read e =>
    have := addr e hf hj
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one]
    omega
  | bit a b =>
    have ha := addr a (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := addr b (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    have := hframe h
    simp only [serialized, wire, single_length, List.length_append, List.length_cons,
      List.length_nil, Stmt.mass, Nat.mul_add, Nat.mul_one, prod_code_length]
    unfold exprBits at ha hb
    omega
  | seq a b ia ib =>
    have ha := ia h fit.1 (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
    have hb := ib h fit.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
    simp only [serialized, wire, records_append, List.length_append, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
    omega
  | loop e s ih =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have ha := addr e (max_le_iff.mp hf).1 (max_le_iff.mp hj).1
      have hs := ih h fit.2.2 (max_le_iff.mp hf).2 (max_le_iff.mp hj).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, Loop.payload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ⊢
      omega
  | ifEq a b s t ihs iht =>
    cases h with
    | zero => exact (Nat.lt_irrefl 0 fit.1).elim
    | succ h =>
      have hab := addr (difference a b) (by rw [difference_field]; exact (max_le_iff.mp hf).1)
        (by rw [difference_lexical]; exact (max_le_iff.mp hj).1)
      have hs := ihs h fit.2.2.1 (max_le_iff.mp (max_le_iff.mp hf).2).1
        (max_le_iff.mp (max_le_iff.mp hj).2).1
      have ht := iht h fit.2.2.2 (max_le_iff.mp (max_le_iff.mp hf).2).2
        (max_le_iff.mp (max_le_iff.mp hj).2).2
      have := hframe h
      simp only [serialized, wire, single_length, List.length_append, List.length_cons,
        List.length_nil, branchPayload, codeWord_length, Stmt.mass, Nat.mul_add, Nat.mul_one] at *
      rw [pow_succ (16 : ℕ) (h+1), Nat.mul_right_comm (16^(h+1)) 16 B,
        Nat.mul_comm (16^(h+1)*B) 16]
      simp only [Nat.mul_assoc] at hs ht ⊢
      omega

/-- Binary size of the entire compact record stream used by the actual finite dispatcher. -/
theorem serialized_length (d h : ℕ) (s : Stmt) (fit : s.FitsDepth d h) :
    (serialized d s).length ≤ (16^(h+1)*64^(d+1))*s.mass*(1+s.field.size+s.lexical) := by
  have H := bounded_stream d s.field s.lexical s h fit le_rfl le_rfl
  convert H using 1
  ring

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectoryCompact

/-! # Static description size of the complete sparse cell validator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- One static site-box sweep. Only the one-copy tables and per-block headers enter
this quantity. The private copy multiplicity is stored as a single literal. -/
def Directory.boxMass (D : Directory) : ℕ := sweepMass (fun f => 10000*f.staticMass) D.blocks

/-- One range scan, one scan per reported gadget ID, and their binary count digits. -/
def Directory.gadgetMass (D : Directory) : ℕ :=
  (D.reportedCounts.length+1)*D.boxMass + 1000*(D.reportWidth+D.reportedCounts.length+1)

/-- Static nodes in the complete validator, including private-wire guessing, all
public wiring guards, the signed factor checks, and all reported subtotal checks. -/
theorem Directory.program_mass_le (D : Directory) (p : ℕ) :
    (D.program p).mass ≤ D.recordMass + D.boxMass + D.gadgetMass + 10 := by
  have hf : (sweep (factorBody 0) D.blocks 0).mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ idx off copy _ ho hi => factorBody_mass_le 0 f idx off copy ho hi)
  have hr : D.rangeGuard.mass ≤ D.boxMass :=
    sweep_mass_le _ _ _ _ (fun _ _ f _ _ off _ _ ho _ => rangeBody_mass_le D.reportedCounts.length f off ho)
  have ht := D.subtotalGuards_mass_le D.boxMass (fun id => sweep_mass_le _ _ _ _
    (fun _ _ f _ idx off copy hj ho _ => Gadget.stepBody_mass_le _ _ id f idx off copy hj ho))
  have hp := D.recordGuards_mass_le
  simp only [program,checkAssignment,countGuards,Stmt.mass,NatExpr.mass,gadgetMass]
  rw [Nat.succ_mul D.reportedCounts.length D.boxMass]
  omega

/-- Source-level numeric restrictions on the complete sparse directory. Bounds on
table arities and row counts control generated Boolean temporary addresses. -/
structure Directory.CompactFields (D : Directory) (p M : ℕ) : Prop where
  /-- Number of initial private wire guesses. -/
  privateWires : p ≤ M
  /-- End of the global occurrence index range for the sparse box traversal. -/
  visits : D.visitCount ≤ M
  /-- Numeric data of public zero, equality and profile descriptors. -/
  records : ∀ r ∈ D.records, r.GuardBound M
  /-- Numeric fields on each resolved one-copy box and its local factor tables. -/
  boxes : ∀ b ∈ D.blocks, b.HeaderBound M ∧ ∀ f ∈ b.factors, f.FieldBound M
  /-- Each binary report has at most the stated number of digits and its wire
  addresses are within the supplied numeric scale. -/
  reports : ∀ bits ∈ D.reportedCounts, bits.length ≤ M ∧ ∀ a ∈ bits, a ≤ M

/-- Each literal in the complete generator is polynomially bounded by the physical
directory parameters, including fields introduced by the private flag rectangles. -/
theorem Directory.program_field_le (D : Directory) (p : ℕ) {M : ℕ} (h : D.CompactFields p M) :
    (D.program p).field ≤ 10000*(M+2)^3 := by
  let B := 10000*(M+2)^3
  have hM : M ≤ B := by dsimp [B]; nlinarith [Nat.zero_le (M^2),Nat.zero_le (M^3)]
  have hbox := fun b hb => (h.boxes b hb).1
  have visit : 0+(D.blocks.map fun b => b.copies*b.factors.length).sum ≤ M := by simpa only [Nat.zero_add,Directory.visitCount] using h.visits
  have hf := sweep_field_le D.blocks (factorBody 0) 0 hM visit hbox
    (fun b hb f hf idx off copy _ ho hi => factorBody_field_le 0 f idx off copy ((h.boxes b hb).2 _ hf)
      (Nat.zero_le _) ho hi)
  have hr : D.rangeGuard.field ≤ B := sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf _ off _ _ ho _ => rangeBody_field_le D.reportedCounts.length f off ((h.boxes b hb).2 _ hf) ho)
  have ht := D.subtotalGuards_field_le h.visits h.reports (fun id => sweep_field_le _ _ _ hM visit hbox
    (fun b hb f hf idx off copy hj ho _ => Gadget.stepBody_field_le _ _ id f idx off copy ((h.boxes b hb).2 _ hf)
      h.visits (by gcongr; exact h.visits) hj ho))
  have hrec := D.recordGuards_field_le h.records
  have hsmall : 100*(M+2)^3+1 ≤ B := by
    dsimp [B]; nlinarith [Nat.zero_le (M^2), Nat.zero_le (M^3)]
  exact max_le (max_le (h.privateWires.trans hM) (Nat.zero_le _))
    (max_le (hrec.trans hsmall) (max_le hf (max_le hr ht)))

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrefixLexical

/-! # Lexical indices of prefix counters and Boolean tests

Only de Bruijn counter references occupy unary index fields in the native address
decoder. Literal strides, table dimensions, and absolute bank offsets contribute
zero to this measure.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- Largest referenced loop counter index in a Boolean expression. -/
def Term.lexical : Term → ℕ
  | .lit _ => 0
  | .wire a => a.lexical
  | .paramBit a b => max a.lexical b.lexical
  | .not a => a.lexical
  | .and a b | .or a b => max a.lexical b.lexical

/-- The value-stack adjustments inserted by compilation reference no extra lexical counters. -/
@[simp] theorem Term.emit_lexical (a : Term) (tmp : ℕ) : (a.emit tmp).lexical = a.lexical := by
  induction a generalizing tmp <;>
    simp [emit,sequence,flip,Stmt.lexical,lexical,NatExpr.lexical, *]

@[simp] theorem Term.guard_lexical (a : Term) : a.guard.lexical = a.lexical := by simp [guard,Stmt.lexical]
@[simp] theorem Term.sign_lexical (a : Term) : a.sign.lexical = a.lexical := by simp [sign,Stmt.lexical]

@[simp] theorem Term.equal_lexical (a b : Term) : (a.equal b).lexical = max a.lexical b.lexical := by
  simp [equal,lexical]

@[simp] theorem Term.implies_lexical (a b : Term) : (a.implies b).lexical = max a.lexical b.lexical := rfl

/-- A disjunction uses precisely the counters available to its components. -/
theorem Term.any_lexical_le («as» : List Term) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) : (Term.any «as»).lexical ≤ k := by
  induction «as» with
  | nil => exact Nat.zero_le _
  | cons a «as» ih => exact max_le (h _ List.mem_cons_self) (ih (fun t ht => h _ (.tail _ ht)))

/-- Entering one additional loop raises referenced indices by at most one. -/
theorem NatExpr.weaken_lexical_le (a : NatExpr) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a <;> simp only [weaken,lexical,max_le_iff] <;> omega

theorem Term.weaken_lexical_le (a : Term) : a.weaken.lexical ≤ a.lexical+1 := by
  induction a with
  | lit _ => exact Nat.zero_le _
  | wire a => exact a.weaken_lexical_le
  | paramBit a b =>
    simp only [weaken,lexical,max_le_iff]
    have := a.weaken_lexical_le; have := b.weaken_lexical_le; omega
  | not _ ih => exact ih
  | and a b iha ihb | or a b iha ihb => simp only [weaken,lexical,max_le_iff]; omega

@[simp] theorem Port.expr_lexical (p : Port) (i k : NatExpr) : (p.expr i k).lexical = max i.lexical k.lexical := by
  simp [expr,NatExpr.lexical]

/-- A word equality against a static number mentions only its bit-address counters. -/
theorem wordIs_lexical_le («as» : List NatExpr) (j : ℕ) {k : ℕ} (h : ∀ a ∈ «as», a.lexical ≤ k) :
    (wordIs «as» j).lexical ≤ k := by
  induction «as» generalizing j with
  | nil => exact Nat.zero_le _
  | cons a «as» ih =>
    simp only [wordIs,Term.equal_lexical,Term.lexical,max_zero,max_le_iff]
    exact ⟨h _ List.mem_cons_self, ih _ (fun t ht => h _ (.tail _ ht))⟩

namespace Prefix

@[simp] theorem flagTerm_lexical (base cap : ℕ) (i k : NatExpr) :
    (flagTerm base cap i k).lexical = max i.lexical k.lexical := by simp [flagTerm,Term.lexical,NatExpr.lexical]

/-- Initializing a prefix table only refers to the innermost candidate counter. -/
@[simp] theorem initGen_lexical (base cap : ℕ) : (initGen base cap).lexical = 0 := by
  simp [initGen,Stmt.lexical,NatExpr.lexical,Term.lexical]

/-- One row check embeds the caller's copy expression and predicate under a single fresh candidate loop. -/
theorem stepGen_lexical_le (base cap : ℕ) (i : NatExpr) (m : Term) :
    (stepGen base cap i m).lexical ≤ max i.lexical m.lexical + 1 := by
  simp only [stepGen,Stmt.lexical,NatExpr.lexical,Term.guard_lexical, rowTest,Term.equal_lexical,
    Term.lexical,flagTerm_lexical,zero_max,max_zero,max_le_iff]
  have := i.weaken_lexical_le
  have := m.weaken_lexical_le
  omega

/-- A complete prefix table only needs one index beyond those used by its match expression. -/
theorem generator_lexical_le (base copies cap : ℕ) (m : NatExpr → Term) :
    (generator base copies cap m).lexical ≤ (m (.index 0)).lexical+1 := by
  simpa [generator,Stmt.lexical,NatExpr.lexical] using stepGen_lexical_le base cap (.index 0) (m (.index 0))

end Prefix
end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAExternalBank

/-!
# Seeding a cell's actual external assignment bank

The incoming boundary, delivery and subtotal bits occur in address order in the cell's
external bank. A fixed literal command for each bit, emitted in reverse order, places
that bank in precisely the state expected by the private assignment checker. This
initialization makes no nondeterministic choices and contributes positive sign.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CompactMachine

open CellSparse CellMacro CellMacro.Generator

/-- Emit literal pushes in the specified chronological order, then enter the body. -/
def pushLiterals : List Bool → Stmt → Stmt
  | [], s => s
  | b :: bs, s => .seq (.fixed (.literal b)) (pushLiterals bs s)

/-- Install an address-ordered external stack before the private-cell body starts. -/
def withExternal (external : List Bool) (body : Stmt) : Stmt := pushLiterals external.reverse body

/-- The physical command encoding of one fixed literal. Its only varying digit is at offset ten. -/
def literalRecord (b : Bool) : List Bool :=
  [true,false,false,false,false,false,false,false,false,false,b,true]

/-- Chronological compact literal records supplied to the private generator by the outer team. -/
def externalRecords (external : List Bool) : List Bool := external.reverse.flatMap literalRecord

private theorem serialized_push (d : ℕ) (bits : List Bool) (s : Stmt) :
    serialized d (pushLiterals bits s) = bits.flatMap literalRecord ++ serialized d s := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    change literalRecord b ++ serialized d (pushLiterals bits s) = _
    rw [ih, List.flatMap_cons, List.append_assoc]

/-- Serialization stores the private directory body once after the ordered external records. -/
theorem serialized_withExternal (d : ℕ) (external : List Bool) (s : Stmt) :
    serialized d (withExternal external s) = externalRecords external ++ serialized d s :=
  serialized_push ..

private theorem length_literalRecords (bits : List Bool) :
    (bits.flatMap literalRecord).length = 12*bits.length := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.mul_succ]
    exact Nat.add_comm 12 _

/-- Adding one external assignment bit costs twelve bits in the compact descriptor. -/
theorem length_externalRecords (external : List Bool) : (externalRecords external).length = 12*external.length := by
  rw [externalRecords, length_literalRecords, List.length_reverse]

/-- The actual expansion emits one chronological literal instruction per specified bit. -/
theorem expand_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (pushLiterals bits s).expand env = bits.map Op.literal ++ s.expand env := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.expand,ih]

private theorem value_literal_stack (bits : List Bool) (ops : List Op) (f : Flags) (bank : List Bool) :
    value (bits.map Op.literal ++ ops) f bank = value ops f (bits.reverse ++ bank) := by
  induction bits generalizing bank with
  | nil => rfl
  | cons b bits ih => simp [value, Op.effect, ih]

/-- The literal records reconstruct the specified bank without changing either Boolean flag. -/
theorem value_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) (f : Flags) :
    value ((withExternal external s).expand env) f [] = value (s.expand env) f external := by
  rw [withExternal,expand_push,value_literal_stack,List.reverse_reverse,List.append_nil]

/-- The actual seeded sparse cell computes the sum over its private assignments, retaining
the exact supplied boundary values at their original offsets. -/
theorem value_external_directory (D : Directory) (privateWires : ℕ) (external : List Bool) (env : List ℕ) :
    value ((withExternal external (D.program privateWires)).expand env) ⟨true,false⟩ [] =
      ∑ x : Fin privateWires → Bool, D.weight (lookup (List.ofFn x ++ external)) := by
  rw [value_withExternal, D.value_program]

private theorem fits_push (bits : List Bool) (s : Stmt) (d h : ℕ) :
    (pushLiterals bits s).FitsDepth d h ↔ s.FitsDepth d h := by
  induction bits with
  | nil => rfl
  | cons b bits ih => simp [pushLiterals,Stmt.FitsDepth,ih]

/-- Literal commands consume no address or lexical depth of the fixed interpreter. -/
theorem fits_withExternal (external : List Bool) (s : Stmt) (d h : ℕ) :
    (withExternal external s).FitsDepth d h ↔ s.FitsDepth d h := fits_push ..

private theorem ticks_push (bits : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (pushLiterals bits s) env) = 104*bits.length + scanCost (jobs cl d s env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    change 104 + ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _
    change _ = 104*(bits.length+1) + _
    rw [Nat.mul_succ]
    change ((jobs cl d (pushLiterals bits s) env).map _).sum + 1 = _ at ih
    omega

/-- A literal row costs exactly 104 elementary steps in the generator's scan allowance. -/
theorem scanCost_withExternal (external : List Bool) (s : Stmt) (cl : Clocks) (d : ℕ) (env : List ℕ) :
    scanCost (jobs cl d (withExternal external s) env) = 104*external.length + scanCost (jobs cl d s env) := by
  rw [withExternal,ticks_push,List.length_reverse]

private theorem byte_push (bits : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((pushLiterals bits s).expand env)).length =
        2*bits.length + (stream (s.expand env)).length ∧
      budget ((pushLiterals bits s).expand env) = 3*bits.length + budget (s.expand env) := by
  induction bits with
  | nil => simp [pushLiterals]
  | cons b bits ih =>
    obtain ⟨x,y⟩ := ih
    change ((Op.literal b).bits ++ stream ((pushLiterals bits s).expand env)).length = _ ∧
      (3+(((pushLiterals bits s).expand env).map Op.ticks).sum)+2 = _
    rw [List.length_append, show (Op.literal b).bits.length = 2 from rfl, List.length_cons]
    change (((pushLiterals bits s).expand env).map Op.ticks).sum+2 = _ at y
    omega

/-- Two emitted bits and three interpreter ticks suffice for each supplied external bit. -/
theorem byteCosts_withExternal (external : List Bool) (s : Stmt) (env : List ℕ) :
    (stream ((withExternal external s).expand env)).length =
        2*external.length + (stream (s.expand env)).length ∧
      budget ((withExternal external s).expand env) = 3*external.length + budget (s.expand env) := by
  simpa only [withExternal, List.length_reverse] using byte_push external.reverse s env

end RoutingISA.CompactMachine

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankPacketCharges

/-! # Static word counts of the emitted seed-site packets

The shapes used here are the actual frozen record emitters. Their operand
values may vary with the history, multiplicity, and relocation, while their
numbers of words are fixed. A paid site's private factor explicitly includes
all entries of its little-endian truth-table directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankCharges

open Crossing CellSparse BankPacket BankCircuit Shortening Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- The concrete record-emitting tape and its operand type at each seed site. -/
noncomputable def format (first : Fin D × Bool) : TemplateSite e → Σ I : Type, List (RecordCode I)
  | .inl _ => ⟨SiteInput D e.count,origin m first⟩
  | .inr (.inl _) => ⟨SiteInput D e.count,terminal m⟩
  | .inr (.inr ⟨i,v⟩) =>
    let w := PaidBox.widths (e.net i) v
    ⟨Paid.Input (Fintype.card (PaidBox.Bundle (e.net i) v)) (∑ r,w r), Paid.rows w⟩

/-- Actual one-copy private box-directory fragment. -/
noncomputable def metadata (position : e.Entry → ℕ) : TemplateSite e → List (List Factor)
  | .inl _ | .inr (.inl _) => []
  | .inr (.inr ⟨i,v⟩) => [[PaidBox.tableFactor e position i v]]

/-- The single factor contains its tag, two lengths, the lane addresses, and all
two-to-the-arity gadget positions. Its length is independent of the IDs' values. -/
theorem factor_length (position : e.Entry → ℕ) (i : Fin e.count) (v : (e.net i).Site) :
    (Packet.factor (PaidBox.tableFactor e position i v)).length =
      3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v) := by
  simp [PaidBox.tableFactor,CellBox.factor,CellBox.rows,Packet.factor,Packet.vector,PaidBox.arity]
  omega

private noncomputable def metadataSize : TemplateSite e → ℕ
  | .inl _ | .inr (.inl _) => 1
  | .inr (.inr ⟨i,v⟩) => 2 + (3 + PaidBox.arity e i v + 2^(PaidBox.arity e i v))

/-- Length-prefixed public records and one-copy box metadata at a single site. -/
noncomputable def wordCount (first : Fin D × Bool) (v : TemplateSite e) : ℕ :=
  (tape (format e first v).2).length + metadataSize e v

/-- Equality with the two length-prefixed parts of the private packet wire format,
for every possible setting of the public arithmetic operands. -/
theorem encoded_words (position : e.Entry → ℕ) (first : Fin D × Bool) (v : TemplateSite e)
    (x : (format e first v).1 → ℕ) :
    (Packet.fieldList Packet.record ((format e first v).2.map (RecordCode.read x))).length +
      (Packet.fieldList (Packet.fieldList Packet.factor) (metadata e position v)).length =
        wordCount e first v := by
  rw [← tape_eval, List.length_map,wordCount]
  congr 1
  rcases v with _ | _ | ⟨i,v⟩
  · rfl
  · rfl
  · simp [metadata,metadataSize,Packet.fieldList,factor_length]
    omega

/-- The three frozen record emitters have the exact counts used by the sparse
per-tile estimate, including one whole-cable tie for each fixed incident bundle. -/
theorem row_count (first : Fin D × Bool) (v : TemplateSite e) :
    (format e first v).2.length = sparse e v := by
  rcases v with _ | u | ⟨i,v⟩
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (origin_read m x first)
    simpa [format,sparse,allRows,originList_length] using h.trans (by
      simp [allRows,originList_length]; omega)
  · let x : SiteInput D e.count → ℕ := fun _ => 0
    have h := congrArg List.length (terminal_read m x)
    simpa [format,sparse,terminalList_length] using h
  · simp [format,sparse,Paid.rows,PaidBox.arity]
    omega

variable [NeZero D] {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)

/-- In any physical output tile, the complete frozen public packets and their
full private one-copy gadget tables use at most a fixed number of words per
physical public record, with no factor from the matched multiplicities. -/
theorem packet_tile_le (prior payload : (output e p bin perm positive first q).layout.Site → ℕ)
    (test : (output e p bin perm positive first q).layout.Site → Prop) :
    testedWidth (Sum.elim (fun _ : p.layout.Site => 0)
      (fun z : Σ _ : A, TemplateSite e => wordCount e first z.2)) test ≤
      (∑ v, wordCount e first v) * localRecords (output e p bin perm positive first q).layout
        false prior payload test :=
  static_tile_le e p bin perm positive first q (wordCount e first) false prior payload test

end Packing.BankCharges

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxBinding

/-! # Binding paid-site staging to the shared cable bank

The relocated equality records tie each input bundle to its canonical physical
word and each staged lane to the corresponding input bit. Their valid
assignments are exactly the one canonical two-region bit string, regardless
of which directory slot contains the site's private matrix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBinding

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0133 (affine)
open BankPacket BankPacket.Paid PaidBox CellSparse Crossing.CellBox

variable {n : ℕ} (w : Fin n → ℕ) (copies off id : ℕ) (physical : Fin n → ℕ)

/-- The complete actual operands of the merged paid-site emitter. -/
def fields : Input n (∑ r,w r) → ℕ :=
  Sum.elim (fun _ => off) (Sum.elim (fun _ => id) (Sum.elim (PaidBox.header w copies) physical))

/-- Physical cable-major bits in the shared cell bank, reindexed to single-copy
lane order, prior to the staging guesses. -/
def data (bank : ℕ → Bool) (i : Fin copies) (k : Fin (∑ r,w r)) : Bool :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  bank (physical b.1 + i.val*w b.1 + b.2.val)

/-- The unique canonical bit string in this site's auxiliary slab. -/
def canonical (bank : ℕ → Bool) : ℕ → Bool :=
  stageBank (copies := copies) (inputBank w (data w copies physical bank)) (copies*∑ r,w r) (src w copies)

private theorem decode_shape :
    decode w (PaidBox.header w copies) =
      stageRecords copies (copies * ∑ r,w r) (src w copies) ++ [.box 0 (copies*∑ r,w r) copies (∑ r,w r)] := by
  unfold decode
  simp only [PaidBox.header,affine,stageRecords,stagePort,src,Nat.mul_comm copies,Nat.add_zero]

private theorem rows_shape :
    (rows w).map (RecordCode.read (fields w copies off id physical)) =
      ((stageRecords copies (copies * ∑ r,w r) (src w copies)).map (fun r => r.shift off) ++
        [.box id (off + copies*∑ r,w r) copies (∑ r,w r)]) ++
      List.ofFn (bundleTie w (fields w copies off id physical)) := by
  rw [read_rows]
  change ((decode w (PaidBox.header w copies)).map (fun r => withBoxID id (r.shift off))) ++ _ = _
  rw [decode_shape,List.map_append]
  congr 2
  simp [stageRecords,List.map_ofFn,Record.shift,withBoxID,Function.comp_def]

private theorem tie_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r, (bundleTie w (fields w copies off id physical) r).Valid boxes bank) ↔
    ∀ (i : Fin copies) (k : Fin (∑ r,w r)), bank (off + (src w copies k).atBit i.val 0) =
      data w copies physical bank i k := by
  constructor
  · intro h i k
    let b := (finSigmaFinEquiv (n := w)).symm k
    have hv := h b.1 i.val i.isLt b.2.val b.2.isLt
    change bank (physical b.1 + i.val*w b.1 + b.2.val*1) =
      bank (off+start w b.1 * copies+i.val*w b.1+b.2.val*1) at hv
    change bank (off+(copies*start w b.1+b.2.val+i.val*w b.1+0*1)) = _
    dsimp only [data]
    simpa only [Nat.mul_one,Nat.zero_mul,Nat.add_zero,Nat.zero_add,Nat.mul_comm copies,
      Nat.add_assoc,Nat.add_left_comm,Nat.add_comm,b] using hv.symm
  · intro h r i hi l hl
    let k := finSigmaFinEquiv (n := w) ⟨r,⟨l,hl⟩⟩
    have hv := h ⟨i,hi⟩ k
    change bank (off + (copies*start w ((finSigmaFinEquiv (n := w)).symm k).1 +
      ((finSigmaFinEquiv (n := w)).symm k).2.val + i*w ((finSigmaFinEquiv (n := w)).symm k).1 + 0*1)) =
      bank (physical ((finSigmaFinEquiv (n := w)).symm k).1 + i*w ((finSigmaFinEquiv (n := w)).symm k).1 +
        ((finSigmaFinEquiv (n := w)).symm k).2.val) at hv
    have hback : (finSigmaFinEquiv (n := w)).symm k = ⟨r,⟨l,hl⟩⟩ :=
      (finSigmaFinEquiv (n := w)).symm_apply_apply _
    rw [hback] at hv
    simp only [Nat.zero_mul,Nat.add_zero] at hv
    change bank (physical r+i*w r+l*1) = bank (off+start w r*copies+i*w r+l*1)
    simpa only [Nat.mul_one,Nat.mul_comm copies,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hv.symm

private theorem stage_lt {d c : ℕ} (i : Fin c) (k : Fin d) : i.val*d+k.val < c*d := by
  simpa only [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm] using
    (finProdFinEquiv (i,k)).isLt

/-- Validity of the merged paid-site rows, expressed solely in terms of the box
ID's presence and the unique allocation of auxiliary bits. Canonical wire
addresses may refer to internal or supplied storage. -/
theorem valid_iff (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ (rows w).map (RecordCode.read (fields w copies off id physical)), r.Valid boxes bank) ↔
      id < boxes.length ∧ ∀ t < copies*(∑ r,w r) + copies*(∑ r,w r),
        bank (off+t) = canonical w copies physical bank t := by
  let base := copies*(∑ r,w r)
  let source := src w copies
  let old := inputBank w (data w copies physical bank)
  let localBank := fun t => bank (off+t)
  have hsrc (i : Fin copies) (k : Fin (∑ r,w r)) := src_lt w i k
  have hcanonical := stageBank_valid old base source hsrc boxes
  rw [rows_shape]
  simp only [List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,List.forall_mem_ofFn_iff,
    Record.valid_shift]
  constructor
  · rintro ⟨⟨hs,hid⟩,ht⟩
    have hi := (tie_iff w copies off id physical boxes bank).mp ht
    refine ⟨hid, stageBank_unique old localBank base source hsrc (fun t h => ?_) boxes hs⟩
    obtain ⟨i,k,rfl⟩ := src_cover w h
    exact (hi i k).trans (inputBank_read w _ i k).symm
  · rintro ⟨hid,he⟩
    refine ⟨⟨(stageRecords_valid_iff _ _ _ _).2 ?_,hid⟩,(tie_iff w copies off id physical boxes bank).2 ?_⟩
    · intro i k
      have hlt := stage_lt i k
      have hp : base + (i.val*(∑ r,w r)+k.val) < base+base := Nat.add_lt_add_left hlt base
      have hr := (hsrc i k).trans_le (Nat.le_add_right base base)
      rw [he _ hp, he _ hr]
      exact (stageRecords_valid_iff _ _ _ _).1 hcanonical.2 i k
    · intro i k
      rw [he _ ((hsrc i k).trans_le (Nat.le_add_right base base))]
      exact (hcanonical.1 _ (hsrc i k)).trans (inputBank_read w _ i k)

end Packing.PaidBinding

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketChunk

/-!
# Public address descriptors for sparse private-cell packets

A public descriptor carries a source address and a length field. For public natural
words this is a word count. For a private site the length field is the fixed width of
the binary length header in the delivered opaque slice. Only the physical payload tells
the team how many private bits to copy. Copy multiplicities stay inside the private
packet's strided records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open CellPacketEncode

/-- One compact packet source and its mathematical interpretation. The public directory
contains `descriptor`, which omits the private body and its length. -/
inductive Chunk
  | words (base : ℕ) (xs : List ℕ)
  | box (base headerWidth : ℕ) (payload : List Bool)

/-- The sparse packet bits contributed by a single input range. -/
def Chunk.bits : Chunk → List Bool
  | .words _ xs => packet xs
  | .box _ _ bs => bs

/-- A fixed three-word public descriptor. Private payload size is read from the opaque
header at runtime. -/
def Chunk.descriptor : Chunk → List ℕ
  | .words a xs => [0,a,xs.length]
  | .box a h _ => [1,a,h]

/-- Actual source representation in shared memory, independently of any destination
or other packet fields. An opaque box begins with its little-endian length header. -/
def Chunk.Stored (mem : ℕ → ℕ) : Chunk → Prop
  | .words a xs => ∀ i : Fin xs.length, mem (a+i.val) = xs[i.val]
  | .box a h bs => bs.length < 2^h ∧
      (∀ i : Fin h, mem (a+i.val) = (bs.length.testBit i.val).toNat) ∧
      ∀ i : Fin bs.length, mem (a+h+i.val) = bs[i].toNat

/-- Exclusive end of all physically consumed input data for a chunk. -/
def Chunk.endSource : Chunk → ℕ
  | .words a xs => a+xs.length
  | .box a h bs => a+h+bs.length

/-- Charge in the sparse loop, depending on actual public word count and private bytes
but independent of every represented repetition count. -/
def Chunk.work (w : ℕ) : Chunk → ℕ
  | .words _ xs => 60*(xs.length+1)*(w+1)
  | .box _ h bs => 60*(h+bs.length+1)

/-- Words for the array scanned by the outer fixed program. -/
def descriptors (cs : List Chunk) : List ℕ := cs.flatMap Chunk.descriptor

/-- An array of descriptors has three words for each sparse chunk. -/
theorem descriptors_length (cs : List Chunk) : (descriptors cs).length = 3*cs.length := by
  induction cs with
  | nil => rfl
  | cons c cs ih => cases c <;> simp [descriptors, Chunk.descriptor] at ih ⊢ <;> omega

/-- A contiguous list of natural words at its actual shared-memory addresses. -/
def WordsAt (mem : ℕ → ℕ) (base : ℕ) (xs : List ℕ) : Prop :=
  ∀ i : Fin xs.length, mem (base+i.val) = xs[i.val]

/-- Reading the leading portion of a contiguous array of actual words. -/
theorem WordsAt.left {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem a xs := by
  intro i
  simpa only [List.getElem_append_left i.isLt] using h ⟨i.val,by simp; omega⟩

/-- The remaining words begin immediately after the leading portion. -/
theorem WordsAt.right {mem : ℕ → ℕ} {a : ℕ} {xs ys : List ℕ} (h : WordsAt mem a (xs++ys)) :
    WordsAt mem (a+xs.length) ys := by
  intro i
  simpa only [Nat.add_assoc, List.getElem_append_right (by omega : xs.length ≤ xs.length+i.val),
    Nat.add_sub_cancel_left] using h ⟨xs.length+i.val, by simp⟩

/-- Writing scratch bits after a reserved source range leaves the entire chunk readable. -/
theorem Chunk.Stored.putDigits {m : ℕ → ℕ} {c : Chunk} (h : c.Stored m)
    {a : ℕ} (apart : c.endSource ≤ a) (bs : List Bool) : c.Stored (putDigits m a bs) := by
  cases c with
  | words x xs =>
    intro i
    rw [putDigits_outside _ _ _ _ (Or.inl (by change x+xs.length ≤ a at apart; have := i.isLt; omega))]
    exact h i
  | box x hd ys =>
    change x+hd+ys.length ≤ a at apart
    refine ⟨h.1, fun i => ?_, fun i => ?_⟩
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.1 i
    · rw [putDigits_outside _ _ _ _ (Or.inl (by have := i.isLt; omega))]
      exact h.2.2 i

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankJoint

/-! # Shared preparation of all sparse packets in one seed bank

The public location columns are the site prefixes, merged box IDs and the bases
of the canonical physical cable words. The matched size and histogram compute
the remaining operands. All sites of a seed share those arithmetic gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BankJoint

open BankCircuit Shortening.StaticRows Crossing ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Actual number of incident physical bundles in a paid site. -/
noncomputable abbrev bundles (a : Fin e.count) (v : (e.net a).Site) :=
  Fintype.card (PaidBox.Bundle (e.net a) v)

/-- Physical bundle-base references needed at a fixed site. -/
noncomputable def Bases : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => Slice D e.count
  | .inr (.inr ⟨a,v⟩) => Fin (bundles e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Bases e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Bases] <;> infer_instance

/-- The absent field is the site offset, the second absent field is its merged box ID.
A present physical reference supplies the base of a canonical cable. -/
abbrev Location (v : TemplateSite e) := Option (Option (Bases e v))

/-- Counts and concrete physical addresses supplied by earlier public passes. -/
abbrev Raw := Option (Fin e.count) ⊕ Σ v : TemplateSite e, Location e v

/-- Shared, computed header and paid-box pins, together with the original addresses. -/
abbrev Prepared := Header D e.count ⊕ PaidBox.Pin e ⊕ Σ v : TemplateSite e, Location e v

/-- Numeric semantics of each shared preparation pin. -/
noncomputable def word (raw : Raw e → ℕ) : Prepared e → ℕ
  | .inl h => headerWord m (fun i => raw (.inl i)) h
  | .inr (.inl ⟨a,v,h⟩) => PaidBox.header (PaidBox.widths (e.net a) v) (raw (.inl (some a))) h
  | .inr (.inr z) => raw (.inr z)

/-- The preparation passes use only the physical origin/terminal bank sizes and the
affine input/staging addresses of a one-copy paid table. -/
def Fits (w : ℕ) (raw : Raw e → ℕ) : Prop :=
  HeaderFits (D := D) m w (fun i => raw (.inl i)) ∧
    ∀ u : PaidBox.Pin e, word e raw (.inr (.inl u)) < 2^w

/-- Evaluate all shared preparation gates from the actual source frame, retaining
the address columns without additional gates. -/
theorem exists_prepare {S σ : Type*} [Fintype S] [Fintype σ] (w : ℕ)
    (source : Frame σ (S × Raw e × Fin w)) :
    ∃ f : Frame σ (S × Prepared e × Fin w),
      f.size ≤ source.size + 2 + Fintype.card S *
        ((headerNodes D e.count m + PaidBox.nodeBound e) * (100*(w+1)^2)) ∧
      ∀ x s, let raw := fun r => value (fun j => source.eval x (s,r,j))
        Fits e w raw → ∀ r, value (fun j => f.eval x (s,r,j)) = word e raw r := by
  classical
  let C : Frame (S × Raw e × Fin w) (S × Option (Fin e.count) × Fin w) :=
    Frame.initial (fun i => (i.1,.inl i.2.1,i.2.2))
  let P : Frame (S × Raw e × Fin w) (S × Fin e.count × Fin w) :=
    Frame.initial (fun i => (i.1,.inl (some i.2.1),i.2.2))
  let L : Frame (S × Raw e × Fin w) (S × (Σ v : TemplateSite e, Location e v) × Fin w) :=
    Frame.initial (fun i => (i.1,.inr i.2.1,i.2.2))
  obtain ⟨head,hh,he⟩ := exists_headerFrame D e.count m w C
  obtain ⟨paid,hp,pe⟩ := PaidBox.exists_frame e w P
  let joined := Crossing.parallelFrame head (Crossing.parallelFrame paid L)
  let select (i : S × Prepared e × Fin w) := match i.2.1 with
    | .inl h => Sum.inl (i.1,h,i.2.2)
    | .inr (.inl p) => Sum.inr (Sum.inl (i.1,p,i.2.2))
    | .inr (.inr l) => Sum.inr (Sum.inr (i.1,l,i.2.2))
  refine ⟨(joined.select select).subst source, ?_, ?_⟩
  · simp only [Frame.subst_size,Frame.select_size,joined,Crossing.parallelFrame_size,L,Frame.initial_size,add_zero]
    simp only [C,P,Frame.initial_size,zero_add] at hh hp
    rw [Nat.add_mul,Nat.mul_add]
    omega
  · intro x s raw hfit r
    let input := source.eval x
    have hraw : (fun i => value (fun j => C.eval input (s,i,j))) = (fun i => raw (.inl i)) := by
      funext i
      simp [C,input,raw]
    rcases r with h | u | v
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inl h,j)) =
          (fun j => head.eval input (s,h,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have h := he input s (hraw.symm ▸ hfit.1) h
      rw [hraw] at h
      exact h
    · have hv : (fun j => ((joined.select select).subst source).eval x (s,.inr (.inl u),j)) =
          (fun j => paid.eval input (s,u,j)) := by funext j; simp [joined,select,input]
      rw [hv]
      have hpin : value (fun j => P.eval input (s,u.1,j)) = raw (.inl (some u.1)) := by simp [P,input,raw]
      have h := pe input s u
      dsimp only at h
      rw [hpin] at h
      exact h (hfit.2 u)
    · simp [joined,select,L,word,raw]

/-- Operand type of a physical site's sparse packet. -/
noncomputable def Operands : TemplateSite e → Type
  | .inl _ | .inr (.inl _) => BankPacket.SiteInput D e.count
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.Input (bundles e a v) (PaidBox.arity e a v)

noncomputable instance (v : TemplateSite e) : Fintype (Operands e v) := by
  rcases v with _ | _ | ⟨a,v⟩ <;> dsimp [Operands] <;> infer_instance

/-- Static word tape shape selected by the actual site tag of a paid seed bank. -/
noncomputable def rows (first : Fin D × Bool) : (v : TemplateSite e) → List (BankPacket.RecordCode (Operands e v))
  | .inl _ => BankPacket.origin m first
  | .inr (.inl _) => BankPacket.terminal m
  | .inr (.inr ⟨a,v⟩) => BankPacket.Paid.rows (PaidBox.widths (e.net a) v)

private def profilePin (v : TemplateSite e) (p : Slice D e.count → Bases e v) :
    BankPacket.SiteInput D e.count → Prepared e
  | none => .inr (.inr ⟨v,none⟩)
  | some (.inl h) => .inl h
  | some (.inr b) => .inr (.inr ⟨v,some (some (p b))⟩)

/-- Input pin wiring of the particular site template. It involves no query or search
over a histogram branch. -/
noncomputable def pin : (v : TemplateSite e) → Operands e v → Prepared e
  | .inl u => profilePin e (.inl u) id
  | .inr (.inl u) => profilePin e (.inr (.inl u)) id
  | .inr (.inr ⟨a,v⟩) => fun i => match i with
    | .inl _ => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),none⟩)
    | .inr (.inl _) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some none⟩)
    | .inr (.inr (.inl h)) => .inr (.inl ⟨a,v,h⟩)
    | .inr (.inr (.inr z)) => .inr (.inr ⟨.inr (.inr ⟨a,v⟩),some (some z)⟩)

end Packing.BankJoint

end BorderVNP
end Computability
end OAI

end
