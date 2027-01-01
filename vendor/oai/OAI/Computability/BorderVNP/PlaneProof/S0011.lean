module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.QuantumFactoring.BooleanNetworkFurther
public import OAI.Computability.VPVNP.BooleanTranscript
public import OAI.Computability.QuantumFactoring.BooleanAlgebra
public import OAI.Computability.VPVNP.VerifierMachineNetwork
public import OAI.Computability.BinPacking.CookLevin.BoundedExecution
public import OAI.Computability.FiniteCompiler.Machines
public import OAI.Computability.RationalHitting.Procedures
public import OAI.Computability.QuantumFactoring.BitStackListMapIdx
public import OAI.Computability.QuantumFactoring.BitStackListMapWith
public import OAI.Computability.QuantumFactoring.BitStackListWords

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryFieldTranscript

/-! # Boolean arithmetic networks in the residue-entry interpreter

Translate the project's bounded fan-in word networks to the shared AND/NOT transcript
used by the live processor. The translation emits one gate per source node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring VPVNP
namespace Transcript

private def liftRef {n k : ℕ} : Ref Bool (Fin n) k → Ref Bool (Fin n) (k+1)
  | .const b => .const b
  | .var i => .var i
  | .gate i => .gate i.castSucc

private theorem liftRef_read {n k : ℕ} (r : Ref Bool (Fin n) k) (x : Fin n → Bool)
    (v : Fin k → Bool) (b : Bool) : (liftRef r).read id x (Fin.snoc v b) = r.read id x v := by
  cases r <;> simp [liftRef, Ref.read]

private def node {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k) :
    BoolNode m → BooleanTranscript.Gate (Fin n) k
  | .constant b => .and (.const b) (.const true)
  | .copy i => .and (r i) (.const true)
  | .neg i => .not (r i)
  | .conj i j => .and (r i) (r j)

private theorem node_eval {n k m : ℕ} (r : Fin m → Ref Bool (Fin n) k)
    (x : Fin n → Bool) (v : Fin k → Bool) (o : BoolNode m) :
    (node r o).eval x v = o.eval (fun i => (r i).read id x v) := by
  cases o <;> simp [node, BoolNode.eval, BooleanTranscript.Gate.eval, Ref.read]

private structure Translation {n m : ℕ} (net : BoolNet n m) where
  program : BooleanTranscript.Program (Fin n) net.count
  refs : Fin m → Ref Bool (Fin n) net.count
  correct (x : Fin n → Bool) (i : Fin m) : (refs i).read id x (program.run x) = net.eval x i

private noncomputable def translate {n m : ℕ} (net : BoolNet n m) : Translation net := by
  induction net with
  | input => exact ⟨.nil, .var, fun _ _ => rfl⟩
  | @add k net o ih =>
    let refs : Fin (k+1) → Ref Bool (Fin n) (net.count+1) :=
      Fin.snoc (fun i => liftRef (ih.refs i)) (.gate (Fin.last net.count))
    refine ⟨ih.program.snoc (node ih.refs o), refs, ?_⟩
    intro x i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · have hr : refs (Fin.last k) = .gate (Fin.last net.count) := Fin.snoc_last ..
      rw [hr, BoolNet.eval_add_last]
      simp only [Ref.read, BooleanTranscript.Program.run]
      rw [Fin.snoc_last, node_eval]
      congr 1
      funext j
      exact ih.correct x j
    · have hr : refs j.castSucc = liftRef (ih.refs j) := Fin.snoc_castSucc ..
      rw [hr, BoolNet.eval_add_castSucc]
      exact (liftRef_read _ _ _ _).trans (ih.correct x j)

/-- Select any output of a shared word network in the AND/NOT circuit model of §11. -/
noncomputable def circuit {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) :
    BooleanTranscript.Circuit (Fin n) N.net.count :=
  ⟨(translate N.net).program, (translate N.net).refs (N.output i)⟩

/-- The designated output bit agrees on every assignment. -/
theorem circuit_eval {n m : ℕ} (N : BooleanNetwork n m) (i : Fin m) (x : Fin n → Bool) :
    (circuit N i).eval x = N.eval x i := (translate N.net).correct x _

end Transcript
end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryFrame

/-! # Compiling a shared verifier frame into a Boolean network

The residue index frame computes one validity flag and all binary exponent differences.
Translate its gate list once and expose the same live outputs to the field evaluator.
An OR gate costs four AND/NOT gates by De Morgan's law. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryFrame

open ExactQuantumFactoring (BooleanNetwork)
open ExactQuantumFactoring.BooleanNetwork
open BinPackingGames.Foundations.Complexity.CookLevin
open VPVNP.VerifierNetwork (Frame)

private def gate {n : ℕ} : (g : Gate) → g.Bounded n → BooleanNetwork n 1
  | .const b, _ => constant b
  | .not j, h => (bit ⟨j,h⟩).bnot
  | .and j k, h => (bit ⟨j,h.1⟩).band (bit ⟨k,h.2⟩)
  | .or j k, h => (bit ⟨j,h.1⟩).bor (bit ⟨k,h.2⟩)

private theorem gate_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (gate g h).eval (fun i => a i) 0 = g.eval a := by
  cases g <;> simp [gate, Gate.eval]

private theorem gate_count {n : ℕ} (g : Gate) (h : g.Bounded n) :
    (gate g h).net.count ≤ 4 := by
  cases g <;> simp [gate]

private def push {n : ℕ} (g : Gate) (h : g.Bounded n) : BooleanNetwork n (n+1) :=
  (select id).pair (gate g h)

private theorem push_eval {n : ℕ} (g : Gate) (h : g.Bounded n) (a : ℕ → Bool) :
    (push g h).eval (fun i => a i) = fun j : Fin (n+1) => Function.update a n (g.eval a) j := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun k => ?_) j
  · simp only [push, eval_pair, Fin.append_left, eval_select, Function.comp_apply, id_eq,
      Fin.val_castAdd]
    exact (Function.update_of_ne (Nat.ne_of_lt i.isLt) _ _).symm
  · have hk : k = 0 := Subsingleton.elim ..
    subst k
    simp only [push, eval_pair, Fin.append_right, gate_eval, Fin.val_natAdd, Fin.val_zero,
      Nat.add_zero, Function.update_self]

private def gates (n : ℕ) : (gs : List Gate) → Ordered n gs →
    BooleanNetwork n (n + gs.length)
  | [], _ => select id
  | g :: gs, h =>
    let hs := (ordered_cons n g gs).mp h
    ((push g hs.1).comp (gates (n+1) gs hs.2)).rewire (Fin.cast (by simp; omega))

private theorem gates_eval (gs : List Gate) (n : ℕ) (h : Ordered n gs) (a : ℕ → Bool)
    (i : Fin (n+gs.length)) : (gates n gs h).eval (fun j => a j) i = run n gs a i := by
  induction gs generalizing n a with
  | nil => rfl
  | cons g gs ih =>
    simp only [gates, eval_rewire, Function.comp_apply, eval_comp, push_eval, run]
    exact ih _ _ _ _

private theorem gates_count (gs : List Gate) (n : ℕ) (h : Ordered n gs) :
    (gates n gs h).net.count ≤ 4*gs.length := by
  induction gs generalizing n with
  | nil => simp [gates]
  | cons g gs ih =>
    obtain ⟨hg,hs⟩ := (ordered_cons n g gs).mp h
    have := gate_count g hg
    have := ih (n+1) hs
    simp only [gates, count_rewire, count_comp, push, count_pair, count_select, zero_add,
      List.length_cons, Nat.mul_succ]
    omega

variable {σ τ : Type*} [Fintype σ] [Fintype τ]

/-- Compile a frame with named wires to one shared ordinal-indexed network. -/
def network (f : Frame σ τ) : BooleanNetwork (Fintype.card σ) (Fintype.card τ) :=
  (gates _ f.core.fragment.gates f.core.fragment.ordered).rewire f.core.wires

/-- The compiled network retains all named output values under the canonical wire numbering. -/
theorem network_eval (f : Frame σ τ) (x : σ → Bool) (i : τ) :
    (network f).eval (x ∘ (Fintype.equivFin σ).symm) (Fintype.equivFin τ i) = f.eval x i := by
  let a := inputEnv (x ∘ (Fintype.equivFin σ).symm)
  have hx : x ∘ (Fintype.equivFin σ).symm = fun i : Fin (Fintype.card σ) => a i := by
    funext j
    simp [a,inputEnv,j.isLt]
  unfold network
  rw [eval_rewire, Function.comp_apply, hx, gates_eval]
  rfl

/-- No gate is duplicated across frame outputs; at most four Boolean nodes suffice per gate. -/
theorem network_count (f : Frame σ τ) : (network f).net.count ≤ 4*f.size :=
  gates_count _ _ _

end ResidueEntryFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.StackFrameMachine

/-!
# Finite-control execution of a binary stack program

The support computed from the syntax contains every reachable continuation,
including those reached by returning to a loop. Restricting labels to this
support preserves each transition and hence the exact execution time.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open Turing RationalHitting.StackLanguage RationalHitting.TMTime
open BinPackingGames.Foundations.Complexity.CookLevin
open FiniteAlgebraicEnvelopes.MachineRealization

variable {K : Type} [DecidableEq K] [Fintype K]

/-- Finite binary-stack machine obtained by restricting the control of a program
to its syntactic support. Input and output registers may coincide. -/
abbrev finiteMachine (p : Program K) (ki ko : K) : FinTM2 where
  K := K
  k₀ := ki
  k₁ := ko
  Γ := fun _ => Bool
  Λ := ↥(support p)
  main := ⟨none, (machine_supported p).1⟩
  σ := Option Bool
  initialState := none
  m := FiniteTM2.machine (machine p) (support p) (machine_supported p)

private theorem absorbing_of_exec {A : Type*} (step : A → Option A)
    (n : ℕ) {a b : A} (he : exec step n a = some b) :
    (BoundedExecution.absorbingNext step)^[n] a = b := by
  induction n generalizing a with
  | zero => exact Option.some.inj he
  | succ n ih =>
    cases hs : step a with
    | none => simp [exec, hs] at he
    | some c =>
      rw [Function.iterate_succ_apply, BoundedExecution.absorbingNext_of_some step hs]
      exact ih (by simpa [exec, hs] using he)

private theorem embed_sticky (p : Program K) (ki ko : K) :
    Function.Semiconj (FiniteTM2.embedCfg (support p))
      (BoundedExecution.stickyNext (finiteMachine p ki ko))
      (BoundedExecution.absorbingNext (TM2.step (machine p))) := by
  intro c
  let f := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  let step := TM2.step (FiniteTM2.machine (machine p) (support p) (machine_supported p))
  have hs : (step c).map f = TM2.step (machine p) (f c) :=
    FiniteTM2.embed_step (machine p) (support p) (machine_supported p) c
  change f ((step c).getD c) = (TM2.step (machine p) (f c)).getD (f c)
  rw [← hs]
  cases step c <;> rfl

/-- After a successful stack evaluation, the finite machine halts with exactly
the prescribed output and stays there at any later clock horizon. There are two
additional steps, for entry and halt. -/
theorem run_of_eval (p : Program K) (ki ko : K) {w y : List Bool} {t T : ℕ}
    (h : Eval p (single ki w) (single ko y) t) (ht : t ≤ T) :
    BoundedExecution.run (finiteMachine p ki ko) w (T+2) = haltList (finiteMachine p ki ko) y := by
  let tm := finiteMachine p ki ko
  let embed := FiniteTM2.embedCfg (Γ := fun _ : K => Bool) (σ := Option Bool) (support p)
  have hi : embed (initList tm w) = ⟨some none, none, single ki w⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ki
    · subst k; simp [initList, tm, finiteMachine, single]
    · simp [initList, tm, finiteMachine, single, hk]
  have ho : embed (haltList tm y) = ⟨none, none, single ko y⟩ := by
    apply congrArg (TM2.Cfg.mk _ _)
    funext k
    by_cases hk : k = ko
    · subst k; simp [haltList, tm, finiteMachine, single]
    · simp [haltList, tm, finiteMachine, single, hk]
  apply FiniteTM2.embedCfg_injective (support p)
  let raw := BoundedExecution.absorbingNext (TM2.step (machine p))
  change embed ((BoundedExecution.stickyNext tm)^[T+2] (initList tm w)) = embed (haltList tm y)
  calc
    _ = raw^[T+2] (embed (initList tm w)) :=
      (embed_sticky p ki ko).iterate_right (T+2) (initList tm w)
    _ = raw^[T+2] ⟨some none, none, single ki w⟩ := congrArg raw^[T+2] hi
    _ = ⟨none, none, single ko y⟩ := by
      have hs : raw^[t+2] ⟨some none, none, single ki w⟩ = ⟨none, none, single ko y⟩ :=
        absorbing_of_exec _ _ (complete_run h)
      rw [show T+2 = (T-t)+(t+2) by omega, Function.iterate_add_apply, hs]
      exact Function.iterate_fixed (BoundedExecution.absorbingNext_of_none _ rfl) _
    _ = embed (haltList tm y) := ho.symm

end StackFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellEmitRange

/-! # Native iteration for concatenating compact descriptor fragments

The counter for tabulation is unary, so no loop here requests a number of visits
exponential in a binary input length. Each visit sees the original environment
and its actual binary index. The output concatenates the separately generated
binary fragments in the given order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Emit

open ExactQuantumFactoring.BitStackProgram

variable {α β : Type} {ea : α → List Bool} {eb : β → List Bool}

/-- Tabulate a word-valued function at all smaller indices and concatenate the results. -/
noncomputable def flatRange {n : α → ℕ} {f : α → ℕ → List Bool}
    (hn : Procedure ea unaryCode n) (hf : Procedure (prodCode ea Nat.bits) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (List.range (n x)).flatMap (f x)) := by
  let i := Procedure.first unaryCode ea
  let env := Procedure.second unaryCode ea
  let step := hf.comp (env.pair (Procedure.unaryToBits.comp i))
  let items := (Procedure.tabulate (f := f) [] step).comp (hn.pair (Procedure.identity ea))
  exact (Procedure.listJoinWords.comp items).congrFun (fun _ => List.flatMap_def.symm)

/-- Generate a word for each entry of a named data list, then concatenate. -/
noncomputable def flatMapList (b : β) {items : α → List β} {f : α → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea eb) id (fun x => f x.1 x.2)) :
    Procedure ea id (fun x => (items x).flatMap (f x)) := by
  let q := (Procedure.listMapWith b [] hf).comp ((Procedure.identity ea).pair hl)
  exact (Procedure.listJoinWords.comp q).congrFun (fun _ => List.flatMap_def.symm)

/-- Use each entry's zero-based binary index together with the original list data. -/
noncomputable def flatMapIdxList (b : β) {items : α → List β} {f : α → ℕ → β → List Bool}
    (hl : Procedure ea (listCode eb) items)
    (hf : Procedure (prodCode ea (prodCode Nat.bits eb)) id (fun x => f x.1 x.2.1 x.2.2)) :
    Procedure ea id (fun x => ((items x).mapIdx (f x)).flatten) :=
  Procedure.listJoinWords.comp ((Procedure.listMapIdxWith b [] hf).comp ((Procedure.identity ea).pair hl))

end CellSparse.Packet.Emit

end BorderVNP
end Computability
end OAI

end
