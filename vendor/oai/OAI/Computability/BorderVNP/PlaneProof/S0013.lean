module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.VPVNP.RAMTapeSuccessorCap
public import OAI.Computability.VPVNP.RAMTapePublicExprArithmetic
public import Mathlib.Tactic.FinCases
public import OAI.Computability.VPVNP.RAMTapeInputFields
public import OAI.Computability.VPVNP.CircuitGrammar
public import OAI.Computability.VPVNP.GrammarSize
public import OAI.Computability.VPVNP.ParseHistogram
public import OAI.Computability.BorderVNP.PlaneProof.S0001
public import OAI.Computability.VPVNP.PairedFamily
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.VPVNP.CompressionBudget
public import Mathlib.FieldTheory.Finite.Basic

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamTapeHandoffCapacity

/-!
# Physical charge tests and clock updates before a team instruction

An ordinary instruction has burst length zero. A subroutine with burst length
`q` costs `q+1`. Comparing `q` against the two *remaining* capacities avoids
overflow in the guard itself. A local refusal performs neither the subroutine
nor any clock updates. Otherwise exceeding the global cap rejects.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeHandoff

open VPVNP RAMTape BurstRAM TapeWord

/-- Local refusal hands off the unchanged state. Global overrun rejects. -/
inductive Decision where
  | handoff | reject | execute
  deriving DecidableEq

instance : Fintype Decision := derive_fintype% _

/-- Classification with the paper's strict post-instruction overflow rule. -/
def decision (remaining global burst : ℕ) : Decision :=
  if remaining ≤ burst then .handoff else if global ≤ burst then .reject else .execute

/-- A greedy handoff occurs exactly when the next instruction would exceed this processor's block. -/
theorem decision_handoff_iff (remaining global burst : ℕ) :
    decision remaining global burst = .handoff ↔ remaining < 1 + burst := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Both remaining budgets suffice on the execution branch. -/
theorem decision_execute_iff (remaining global burst : ℕ) :
    decision remaining global burst = .execute ↔ 1+burst ≤ remaining ∧ 1+burst ≤ global := by
  unfold decision
  split_ifs <;> simp_all <;> omega

/-- Scratch and read-only operands for the two fixed binary comparison scans. -/
inductive GuardPort where
  | remaining | global | burst | tmp | out
  deriving DecidableEq

instance : Fintype GuardPort := derive_fintype% _

/-- Switch to the global comparison only when the instruction fits locally. -/
inductive GuardState where
  | scan (global : Bool) (q : SuccessorCap.State)
  | done (d : Decision)
  deriving Fintype

private def guardPorts (global : Bool) : ScanPort → GuardPort
  | .left => if global then .global else .remaining
  | .right => .burst
  | .tmp => .tmp
  | .out => .out

private theorem guardPorts_injective (global : Bool) : Function.Injective (guardPorts global) := by
  intro x y h
  cases global <;> cases x <;> cases y <;> simp_all [guardPorts]

private def guardLabel (global : Bool) : SuccessorCap.State → GuardState
  | .done noSpace => if global then .done (if noSpace then .reject else .execute)
    else if noSpace then .done .handoff else .scan true (.left true)
  | q => .scan global q

/-- A single finite table, independent of word width. The comparison loops restore every operand. -/
def guardCode : StackCode GuardPort GuardState
  | .scan b q => (SuccessorCap.code q).rename (guardPorts b) (guardLabel b)
  | .done d => .halt (d != .reject)

/-- Layout of the charged counts on the three read-only input ports. -/
def guardBank {w : ℕ} (remaining global burst : Word w) : Stacks GuardPort
  | .remaining => wordBits remaining
  | .global => wordBits global
  | .burst => wordBits burst
  | .tmp | .out => []

private theorem guardScan {w : ℕ} (b : Bool) (l g q : Word w) :
    StackRuns guardCode (8*w+2) (.scan b (.left true)) (guardBank l g q)
      (guardLabel b (.done (decide ((if b then g.val else l.val) ≤ q.val)))) (guardBank l g q) := by
  have h := SuccessorCap.run_lift (guardPorts b) (guardPorts_injective b) (guardLabel b)
    (target := guardCode) (by intro u hu; cases u <;> first | rfl | simp [SuccessorCap.code] at hu)
    (guardBank l g q) (by cases b <;> simp [guardBank, guardPorts])
    (by rfl) (by rfl)
  cases b <;> simpa [guardLabel, guardBank, guardPorts, value_wordBits] using h

/-- The actual bit scans compute the pre-burst branch. Both scans leave the complete
bank unchanged, so a refused instruction hands off its original state. -/
theorem guard_run {w : ℕ} (l g q : Word w) :
    StackRuns guardCode (if l.val ≤ q.val then 8*w+2 else 2*(8*w+2)) (.scan false (.left true))
      (guardBank l g q) (.done (decision l.val g.val q.val)) (guardBank l g q) := by
  have h := guardScan false l g q
  by_cases hl : l.val ≤ q.val
  · simpa [guardLabel, hl, decision] using h
  · have h' : StackRuns guardCode (8*w+2) (.scan false (.left true)) (guardBank l g q)
        (.scan true (.left true)) (guardBank l g q) := by simpa [guardLabel, hl] using h
    simpa [guardLabel, decision, hl, two_mul] using h'.trans (guardScan true l g q)

open RAMTape.PublicExprMachine

/-- Physical register file for a clock update. Slots zero and one hold remaining local and
global ticks, slot two holds elapsed global ticks, slots three and four are the burst length
and one, and slot five receives the charge. -/
def chargeRegisters {w : ℕ} (l g elapsed q : Word w) : Fin 6 → Word w := ![l,g,elapsed,q,1,0]

/-- Four physical word operations, with an exact unit increment even when the burst is empty. -/
def chargeCode : FiniteRoutine (ISA.Port 6 0) :=
  (((Arithmetic.add.code 5 3 4).followedBy (Arithmetic.sub.code 0 0 5)).followedBy
    (Arithmetic.sub.code 1 1 5)).followedBy (Arithmetic.add.code 2 2 5)

/-- The word updates after a passing guard are mathematical (unwrapped) additions and
subtractions. The outer clock plus remaining global capacity is represented by a word. -/
theorem charge_run {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute)
    (persist : Word w) (log : BurstRAM.PrivateRAM.WriteLog w) :
    ∃ T ≤ 600*(w+1)^2, chargeCode.Runs T
      (ISA.bank Fin.elim0 persist (chargeRegisters l g elapsed q) log)
      (ISA.bank Fin.elim0 persist
        ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)), packed w (elapsed.val+(1+q.val)),
          q, (1 : Word w), packed w (1+q.val)] log) := by
  obtain ⟨hl, hg⟩ := (decision_execute_iff ..).mp pass
  have hcharge : 1+q.val < 2^w := hl.trans_lt l.isLt
  have hunit : (1 : Word w).val = 1 := by
    change 1 % (2^w) = 1
    exact Nat.mod_eq_of_lt (by omega)
  let reg := chargeRegisters l g elapsed q
  let c := packed w (1+q.val)
  have hc : c.val = 1+q.val := packed_val hcharge
  let r₁ := Function.update reg 5 c
  let r₂ := Function.update r₁ 0 (packed w (l.val-(1+q.val)))
  let r₃ := Function.update r₂ 1 (packed w (g.val-(1+q.val)))
  let r₄ := Function.update r₃ 2 (packed w (elapsed.val+(1+q.val)))
  obtain ⟨t₁, h₁, s₁⟩ := Arithmetic.runs Arithmetic.add 5 3 4 Fin.elim0 persist reg log
  have ha : (Arithmetic.add.eval (reg 3).val (reg 4).val) = 1+q.val := by
    change q.val + (1 : Word w).val = _; rw [hunit, Nat.add_comm]
  rw [ha] at s₁
  obtain ⟨t₂, h₂, s₂⟩ := Arithmetic.runs Arithmetic.sub 0 0 5 Fin.elim0 persist r₁ log
  have hb : Arithmetic.sub.eval (r₁ 0).val (r₁ 5).val = l.val - (1+q.val) := by
    simp [r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hb] at s₂
  obtain ⟨t₃, h₃, s₃⟩ := Arithmetic.runs Arithmetic.sub 1 1 5 Fin.elim0 persist r₂ log
  have hd : Arithmetic.sub.eval (r₂ 1).val (r₂ 5).val = g.val - (1+q.val) := by
    simp [r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [hd] at s₃
  obtain ⟨t₄, h₄, s₄⟩ := Arithmetic.runs Arithmetic.add 2 2 5 Fin.elim0 persist r₃ log
  have he : Arithmetic.add.eval (r₃ 2).val (r₃ 5).val = elapsed.val + (1+q.val) := by
    simp [r₃, r₂, r₁, Arithmetic.eval, hc, reg, chargeRegisters]
  rw [he] at s₄
  have hfinal : r₄ = ![packed w (l.val-(1+q.val)), packed w (g.val-(1+q.val)),
        packed w (elapsed.val+(1+q.val)), q, (1 : Word w), c] := by
    funext j; fin_cases j <;> rfl
  refine ⟨t₁+t₂+t₃+t₄, by omega, ?_⟩
  rw [← hfinal]
  exact ((s₁.followedBy s₂).followedBy s₃).followedBy s₄

/-- No information is lost in the three updated counter words. -/
theorem charge_values {w : ℕ} (l g elapsed q : Word w)
    (pass : decision l.val g.val q.val = .execute) (safe : elapsed.val+g.val < 2^w) :
    (packed w (l.val-(1+q.val))).val = l.val-(1+q.val) ∧
      (packed w (g.val-(1+q.val))).val = g.val-(1+q.val) ∧
      (packed w (elapsed.val+(1+q.val))).val = elapsed.val+(1+q.val) := by
  obtain ⟨_, hg⟩ := (decision_execute_iff ..).mp pass
  exact ⟨packed_val ((Nat.sub_le ..).trans_lt l.isLt), packed_val ((Nat.sub_le ..).trans_lt g.isLt),
    packed_val (by omega)⟩

end TeamTapeHandoff

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamTapeInput

/-! # Extracting all input-memory bits from a team processor tape

The literal (including the processor's own machine prefix), exterior inputs and any extra
pins initialize successive RAM addresses. Interior routing bits follow them and go to
a separate stack. The final physical padding must be zero. The cut lengths are decoded
from pinned binary public parameters in the literal and the cutter operates on the
original complete tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamTapeInput

open VPVNP RAMTape InputReader

/-- After the two public counters have been decoded, separate the whole RAM initialization
stream and the interior routing bits. Finally scan the remaining input as zero padding. -/
def cutData : FiniteRoutine Port :=
  (((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy
    (FiniteRoutine.ofRoutine InputReader.padding)).onPorts Port.cut

/-- Complete tape splitter, including the physical copy and public parameter reads. -/
def program : FiniteRoutine Port := header.followedBy cutData

/-- Final stacks keep the complete initialized data and the separate routing input, in their
original orders, as well as the peek parser's saved machine prefix and suffix. -/
def loaded (savedPrefix suffix data routing : List Bool) : Stacks Port
  | .peek .prefix => savedPrefix
  | .peek .input => suffix
  | .cut .header => data
  | .cut .incident => routing
  | _ => []

private theorem cut_runs (pref rest data routing : List Bool) (z : ℕ) :
    let raw := data ++ routing ++ List.replicate z false
    cutData.Runs (5*data.length+5*routing.length+2*z+5)
      (prepared raw pref rest data.length routing.length) (loaded pref rest data routing) := by
  intro raw
  let s := prepared raw pref rest data.length routing.length
  let a := fieldResult (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
  let b := fieldResult a .incident routing (List.replicate z false)
  have first := readField_runs (s ∘ Port.cut) .header data (routing ++ List.replicate z false)
    (by simp [s, prepared, raw, List.append_assoc]) rfl rfl
  have second := readField_runs a .incident routing (List.replicate z false) rfl rfl rfl
  have last := padding_runs b z rfl
  let src := ((FiniteRoutine.ofRoutine (InputReader.readField .header)).followedBy
    (FiniteRoutine.ofRoutine (InputReader.readField .incident))).followedBy (FiniteRoutine.ofRoutine InputReader.padding)
  have run : src.Runs ((5*data.length+2)+(5*routing.length+2)+(2*z+1))
      (s ∘ Port.cut) (Function.update b .input []) :=
    (FiniteRoutine.Runs.followedBy (a := FiniteRoutine.ofRoutine (InputReader.readField .header))
      (b := FiniteRoutine.ofRoutine (InputReader.readField .incident)) first second).followedBy last
  change (src.onPorts Port.cut).Runs _ _ _
  rw [show 5*data.length+5*routing.length+2*z+5 = (5*data.length+2)+(5*routing.length+2)+(2*z+1) by omega]
  apply src.runs_onPorts_framed (by decide : Function.Injective Port.cut) run
  · exact fun _ => rfl
  · intro k
    cases k <;> simp [b, a, s, fieldResult, Field.output, Field.counter, prepared, loaded]
  · intro k hk
    rcases k with p | p | _ | _ | _
    · exact (hk p rfl).elim
    · cases p <;> rfl
    all_goals rfl

/-- Physical field order inside a processor's initialized RAM segment. Each exterior
field retains its own bit order; the last list gives the optional extra pins. -/
def inputData (literal : List Bool) (exterior : List (List Bool)) (pins : List Bool) : List Bool :=
  literal ++ exterior.flatten ++ pins

/-- On every data and routing assignment with pinned field lengths, the fixed machine
extracts exactly the four-field layout, checks the canonical trailing zeros, and returns
in time linear in the whole input and in the public width parameters. -/
theorem runs (table mem inc literalRest pins routing : List Bool)
    (exterior : List (List Bool)) (z : ℕ) :
    let pref := UniversalMachine.unary table.length ++ table
    let literal := pref ++ parameters mem inc ++ literalRest
    let data := inputData literal exterior pins
    let raw := data ++ routing ++ List.replicate z false
    let rest := literalRest ++ exterior.flatten ++ pins ++ routing ++ List.replicate z false
    TapeWord.value mem = data.length → TapeWord.value inc = routing.length →
      ∃ t ≤ 5*raw.length + 10*table.length + 12*(data.length+routing.length) +
        9*(mem.length+inc.length) + 2*z + 19,
      program.Runs t (initial raw) (loaded pref rest data routing) := by
  intro pref literal data raw rest hm hi
  obtain ⟨t, ht, run⟩ := header_runs table mem inc rest
  change t ≤ 5*(pref ++ parameters mem inc ++ rest).length + 10*table.length +
    7*(TapeWord.value mem + TapeWord.value inc) + 9*(mem.length+inc.length) + 14 at ht
  have hr : pref ++ parameters mem inc ++ rest = raw := by
    simp [raw, data, inputData, literal, rest, List.append_assoc]
  rw [hr, hm, hi] at ht run
  have cut := cut_runs pref rest data routing z
  exact ⟨_, by omega, run.followedBy cut⟩

end TeamTapeInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseTable

/-! # The integral coefficient map of Lemma 2.2

The same table describes every degree-`k + 1` coefficient, including monomials with
repeated variables. The number of states accommodates every shared circuit of size at
most the gate bound. Each coordinate is a sum of the parameter monomials of its parses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {V H : Type*} [Fintype V] [Fintype H]

/-- A full output coordinate of a universal integral grammar. -/
noncomputable def coordinate {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    MvPolynomial (GrammarLabel V H n) ℤ :=
  ((universalGrammar V H n).eval d h).coeff e

/-- Every coefficient polynomial has degree at most the number of nodes in its parses. -/
theorem coordinate_degree {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    (coordinate d h e).totalDegree ≤ 2 * d.val + 1 :=
  (universalGrammar_coeff_isHomogeneous d h e).totalDegree_le

/-- Every parse with the requested leaf exponents contributes exactly its label monomial. -/
theorem coordinate_eq_sum {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    coordinate d h e =
      ∑ p : OrderedParse V H d.val,
        if (p.leaves.map (fun i => Finsupp.single i 1)).sum = e then
          monomial (histogram d h p) (1 : ℤ) else 0 := by
  classical
  rw [coordinate, eval_eq_sum, coeff_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [coeff_C_mul, list_prod_X_eq_monomial, coeff_monomial, universalGrammar_weight_eq_histogram]
  split_ifs <;> simp_all

/-- The coefficients count parses, so their absolute values sum to at most the number of
labelled parse trees. This gives the logarithmic coefficient norm bound in Lemma 2.2. -/
theorem coordinate_norm_le {n : ℕ} (d : Fin n) (h : H) (e : V →₀ ℕ) :
    ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| ≤
      ((4 ^ d.val * Fintype.card H ^ (2 * d.val) * Fintype.card V ^ (d.val + 1) : ℕ) : ℤ) := by
  classical
  have hpos (a) : 0 ≤ (coordinate d h e).coeff a := by
    rw [coordinate_eq_sum, coeff_sum]
    apply Finset.sum_nonneg
    intro p _
    split_ifs <;> simp [coeff_monomial, apply_ite]
  have hval : (eval (fun _ => (1 : ℤ))) (coordinate d h e) =
      ∑ a ∈ (coordinate d h e).support, |(coordinate d h e).coeff a| := by
    simp [eval_eq, abs_of_nonneg (hpos _)]
  rw [← hval, coordinate_eq_sum, map_sum]
  calc
    _ ≤ ∑ _ : OrderedParse V H d.val, (1 : ℤ) := by
      apply Finset.sum_le_sum
      intro p _
      split_ifs <;> simp [eval_monomial]
    _ ≤ _ := by simpa using (Int.ofNat_le.mpr (card_orderedParse_le V H d.val))

/-- Number of states for a table accepting circuits with at most `s` gates. -/
abbrev State (V : Type*) [Fintype V] (s : ℕ) := Fin (Fintype.card V + s + 1)

/-- The simultaneous polynomial map to all degree-`k + 1` coefficients. -/
noncomputable def table (V : Type*) [Fintype V] (k s : ℕ) (e : DegreeMonomial V (k + 1)) :
    MvPolynomial (GrammarLabel V (State V s) (k + 1)) ℤ :=
  coordinate (Fin.last k) (0 : State V s) e.val

/-- The table uses polynomially many parameters in the arity, size and output degree. -/
theorem parameter_count_le (V : Type*) [Fintype V] (k s : ℕ) :
    Fintype.card (GrammarLabel V (State V s) (k + 1)) ≤
      (Fintype.card V + s + 1) * Fintype.card V +
        (k + 1) ^ 2 * (Fintype.card V + s + 1) ^ 3 := by
  simpa only [State, Fintype.card_fin] using card_grammarLabel_le V (State V s) (k + 1)

/-- Every degree-component vector attainable with at most `s` gates has one simultaneous
parameter assignment to the universal table. This includes circuits with arbitrary constants. -/
theorem circuitImage_subset {K : Type*} [Field K] (V : Type*) [Fintype V] (k s : ℕ) :
    circuitImage K V (k + 1) s ⊆
      Set.range (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e)) := by
  rintro y ⟨m, hm, c, rfl⟩
  obtain ⟨g, hg⟩ := c.exists_parseGrammar_fin (k + 1) (Fintype.card V + s + 1) (by omega)
  refine ⟨g.labelValue, funext fun e => ?_⟩
  change g.specializeLabels (((universalGrammar V (State V s) (k+1)).eval (Fin.last k) 0).coeff e.val)
    = c.polynomial.coeff e.val
  rw [g.specialize_coefficient]
  have h : g.eval (Fin.last k) 0 = homogeneousComponent (k + 1) c.polynomial :=
    hg (Fin.last k)
  exact (congrArg (fun p : MvPolynomial V K => p.coeff e.val) h).trans
    (congrFun (coeffVector_homogeneousComponent (k + 1) c.polynomial) e)

/-- A border-size bound places the whole coefficient vector in the table's image closure. -/
theorem geometricApprox_mem_tableClosure {K : Type*} [Field K] (V : Type*) [Fintype V]
    {k s : ℕ} {p : MvPolynomial V K} (hp : geometricApprox (k + 1) s p) :
    coeffVector (k + 1) p ∈ imageClosure (Set.range
      (fun v : GrammarLabel V (State V s) (k + 1) → K =>
        fun e => eval₂ (Int.castRingHom K) v (table V k s e))) :=
  imageClosure_mono (circuitImage_subset V k s) hp

end ParseTable

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.SignedFamily

/-!
# The signed polynomial of equation (2.1)

Every monomial chooses one variable at each bit position. Its integer coefficient
counts positive halts minus negative halts under the `n ^ 100` simulated-step clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open MvPolynomial

/-- The signed universal path-count polynomial on the paired bit variables. -/
noncomputable def Pstar (n : ℕ) : MvPolynomial (Fin n × Bool) ℤ :=
  VPVNP.pairedPolynomial signedCount

/-- Base change sends the integer path sums to their images in the coefficient ring. -/
theorem map_Pstar {R : Type*} [CommRing R] (n : ℕ) :
    MvPolynomial.map (Int.castRingHom R) (Pstar n) =
      VPVNP.pairedPolynomial (fun x => (signedCount x : R)) :=
  VPVNP.map_pairedPolynomial _ _

/-- The coefficient query addressed by a bit word is its signed path sum. -/
@[simp] theorem coeff_Pstar {n : ℕ} (x : Fin n → Bool) :
    (Pstar n).coeff (VPVNP.pairedExponent x) = signedCount x :=
  VPVNP.coeff_pairedPolynomial _ _

/-- Each term has one variable from each pair and hence is homogeneous of degree `n`. -/
theorem Pstar_isHomogeneous (n : ℕ) : (Pstar n).IsHomogeneous n :=
  VPVNP.pairedPolynomial_isHomogeneous _

/-- A single bit-position variable has exponent at most one. -/
theorem Pstar_multilinear (n : ℕ) (z : Fin n × Bool) : (Pstar n).degreeOf z ≤ 1 :=
  VPVNP.pairedPolynomial_multilinear _ _

/-- The all-zero nonempty word starts already halted with value one. Its monomial
survives in every nontrivial coefficient ring, even when signed path counts cancel. -/
theorem totalDegree_map_Pstar {R : Type*} [CommRing R] [Nontrivial R] (n : ℕ) :
    (MvPolynomial.map (Int.castRingHom R) (Pstar n)).totalDegree = n := by
  rw [map_Pstar]
  by_cases hn : n = 0
  · subst n
    exact Nat.le_zero.mp (VPVNP.pairedPolynomial_isHomogeneous _).totalDegree_le
  · apply VPVNP.pairedPolynomial_totalDegree _ (fun _ => false)
    simp [signedCount_allFalse (Nat.pos_of_ne_zero hn)]

/-- The structural assertions of Theorem 1.1 hold after arbitrary field specialization. -/
theorem Pstar_structure (F : Type*) [Field F] (n : ℕ) :
    Fintype.card (Fin n × Bool) = 2 * n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).IsHomogeneous n ∧
    (MvPolynomial.map (Int.castRingHom F) (Pstar n)).totalDegree = n ∧
    ∀ z, (MvPolynomial.map (Int.castRingHom F) (Pstar n)).degreeOf z ≤ 1 := by
  have h := totalDegree_map_Pstar (R := F) n
  rw [map_Pstar] at h ⊢
  exact ⟨by simp [Nat.mul_comm], VPVNP.pairedPolynomial_isHomogeneous _, h,
    VPVNP.pairedPolynomial_multilinear _⟩

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingMessages

/-!
# Broadcast agreement and the multiplicity of routed link assignments

Section 8.3 fixes an epoch path, selectors, all contraction bits, and the
literal sources of deliveries. A physical block carries a common broadcast and
round-robin bits. A chosen endpoint of each demand checks its own copy, so
a literal delivery can originate at either end. The relay compares its two copies. These local tests and the zero
padding force the entire physical assignment, also on the unit branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

variable {R : ℕ}

/-- A physical block joins two distinct teams. -/
abbrev Block (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}

/-- An endpoint of the given physical block. -/
def Incident (u : Fin R) (b : Block R) : Prop := u = b.val.1 ∨ u = b.val.2

/-- Each team checks equality of the prefixes in all of its incident blocks. -/
def LocalBroadcast {Header : Type*} (broadcast : Block R → Header) : Prop :=
  ∀ (u : Fin R) (b c : Block R), Incident u b → Incident u c → broadcast b = broadcast c

/-- Connectedness of the complete team graph propagates the common broadcast
between any two physical blocks. -/
theorem broadcast_eq {Header : Type*} {broadcast : Block R → Header}
    (h : LocalBroadcast broadcast) (b c : Block R) : broadcast b = broadcast c := by
  rcases lt_trichotomy b.val.1 c.val.1 with hlt | heq | hgt
  · let d : Block R := ⟨(b.val.1, c.val.1), hlt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inl rfl)).trans
      (h c.val.1 d c (Or.inr rfl) (Or.inl rfl))
  · exact h b.val.1 b c (Or.inl rfl) (Or.inl heq)
  · let d : Block R := ⟨(c.val.1, b.val.1), hgt⟩
    exact (h b.val.1 b d (Or.inl rfl) (Or.inr rfl)).trans
      (h c.val.1 d c (Or.inl rfl) (Or.inl rfl))

/-- The ordinal positions in the `u` to `v` block with `u` an endpoint of
the demand and `v` its intermediate team. -/
abbrev Hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :=
  (w : Fin R) × ↥(pairBits hR u w v (demand width u w))

/-- The physical indices for both directions occupy exactly the load used in (8.2). -/
theorem card_hop (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Fintype.card (Hop hR width u v) = legLoad hR width u v := by
  simp [Hop, legLoad, pairLoad]

private theorem pairBits_swap (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u w v : Fin R) :
    pairBits hR u w v (demand width u w) = pairBits hR w u v (demand width w u) := by
  by_cases h : u = w
  · subst w
    rfl
  · rw [pairBits, pairBits, dite_eq_left h, dite_eq_left (Ne.symm h)]
    simp only [demand, ite_eq_right h, ite_eq_right (Ne.symm h), min_comm w u, max_comm w u]
    simp_rw [relay_swap hR h]

/-- The other hop of a transmission, as inspected by its relay `v`. -/
def otherHop (hR : 2 < R) (width : Fin R → Fin R → ℕ) {u v : Fin R}
    (p : Hop hR width u v) : Hop hR width p.1 v :=
  ⟨u, ⟨p.2.val, (pairBits_swap hR width u p.1 v) ▸ p.2.property⟩⟩

variable {Header Pad : Type*}

/-- A physical assignment with one header per unordered block, one bit in
each used hop position, and one bit in each remaining padding position. -/
structure Messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (Header Pad : Type*) where
  /-- Broadcast prefix on each physical team block. -/
  broadcast : Block R → Header
  /-- One physical value per used leg of a routed transmission. -/
  hop : (u v : Fin R) → Hop hR width u v → Bool
  /-- Remaining physical bits, checked against zero. -/
  padding : Pad → Bool

/-- The source of a bit is specified relative to the increasing order on its
unordered demand pair. Either endpoint can hold a literal to be delivered. -/
def sourceTeam (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) : Fin R :=
  if high (min u w) (max u w) j then max u w else min u w

private theorem source_swap (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    sourceTeam high u w j = sourceTeam high w u j := by simp [sourceTeam, min_comm, max_comm]

private theorem source_endpoint (high : Fin R → Fin R → ℕ → Bool) (u w : Fin R) (j : ℕ) :
    u = sourceTeam high u w j ∨ w = sourceTeam high u w j := by
  rcases le_total u w with h | h <;> unfold sourceTeam <;> split <;> simp [h]

/-- Local validators for a completely assigned contraction term. The argument
`payload lo hi j` is the fixed value of crossing bit or delivery number `j` on
that demand list. The first leg checks it and the relay checks equality. -/
def Checks (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) (m : Messages hR width Header Pad) :
    Prop :=
  LocalBroadcast m.broadcast ∧ m.broadcast fixedBlock = header ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), u = sourceTeam high u p.1 p.2.val →
    m.hop u v p = payload (min u p.1) (max u p.1) p.2.val) ∧
  (∀ (u v : Fin R) (p : Hop hR width u v), m.hop u v p = m.hop p.1 v (otherHop hR width p)) ∧
  (∀ a, m.padding a = false)

/-- Multiplicity one for all physical communications of a fully assigned
expansion term, including deliveries forced by a literal. Taking a constant
zero payload and the unit-branch header gives the unique unit-branch assignment. -/
theorem existsUnique_messages (hR : 2 < R) (width : Fin R → Fin R → ℕ) (fixedBlock : Block R)
    (header : Header) (high payload : Fin R → Fin R → ℕ → Bool) :
    ∃! m : Messages hR width Header Pad, Checks hR width fixedBlock header high payload m := by
  let m : Messages hR width Header Pad := {
    broadcast := fun _ ↦ header
    hop := fun u _ p ↦ payload (min u p.1) (max u p.1) p.2.val
    padding := fun _ ↦ false }
  refine ⟨m, ⟨fun _ _ _ _ _ ↦ rfl, rfl, ?_, ?_, fun _ ↦ rfl⟩, ?_⟩
  · intro u v p _
    rfl
  · intro u v p
    simp [m, otherHop, min_comm, max_comm]
  · intro n hn
    obtain ⟨hb, hf, hs, hr, hp⟩ := hn
    have hprefix : n.broadcast = m.broadcast :=
      funext fun b ↦ (broadcast_eq hb b fixedBlock).trans hf
    have hhop : n.hop = m.hop := by
      funext u v p
      rcases source_endpoint high u p.1 p.2.val with hu | hw
      · exact hs u v p hu
      · have hsource := hw.trans (source_swap high u p.1 p.2.val)
        rw [hr u v p, hs p.1 v (otherHop hR width p) hsource]
        simp [m, otherHop, min_comm, max_comm]
    have hpad : n.padding = m.padding := funext hp
    change Messages.mk n.broadcast n.hop n.padding = Messages.mk m.broadcast m.hop m.padding
    rw [hprefix, hhop, hpad]

end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectory

/-! # Public interval directory for the deliveries in Proposition 7.2

One row describes a positive-width intersection of a public field with a block. The private
directory crosses blocks of reserved processor-tail bits. The literal and additional-pin
directories cross blocks of consecutive slots at the initial sites.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

/-- Half-open intersection of the field starting at `start` with one block. The first
coordinate is the absolute start, and the second is the number of occupied bits. -/
def slice (start len block step : ℕ) : ℕ × ℕ :=
  let left := (start / block + step) * block
  let beginAt := max start left
  (beginAt, min (start + len) (left + block) - beginAt)

/-- The actual occupied positions are exactly the positions common to field and block. -/
theorem mem_slice_iff (start len block step i : ℕ) :
    let p := slice start len block step
    (p.1 ≤ i ∧ i < p.1 + p.2) ↔
      (start ≤ i ∧ i < start + len ∧
        (start / block + step)*block ≤ i ∧ i < (start / block + step)*block + block) := by
  dsimp [slice]
  omega

/-- Each field bit belongs to a unique intersecting block. At most `len / block + 2`
candidate intervals must be examined. -/
theorem slice_cover {start len block : ℕ} (hb : 0 < block) (i : Fin len) :
    ∃! k : Fin (len / block + 2), let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  have hstart := Nat.div_le_div_right (c := block) (Nat.le_add_right start i)
  have ha := Nat.mod_add_div start block
  have hx := Nat.mod_add_div (start+i) block
  have hl := Nat.mod_add_div len block
  have h1 := Nat.mod_lt start hb
  have h2 := Nat.mod_lt (start+i) hb
  have h3 := Nat.mod_lt len hb
  have h4 : (start+i)/block < start/block + len/block + 2 := by
    apply (Nat.div_lt_iff_lt_mul hb).mpr
    rw [Nat.add_mul, Nat.add_mul, Nat.mul_comm (start/block), Nat.mul_comm (len/block)]
    omega
  let k : Fin (len / block + 2) := ⟨(start+i)/block - start/block, by omega⟩
  have hk : start/block + k.val = (start+i)/block := Nat.add_sub_of_le hstart
  refine ⟨k, (mem_slice_iff ..).mpr ?_, fun j hj ↦ ?_⟩
  · rw [hk, Nat.mul_comm]
    have := i.isLt
    omega
  · have h := (mem_slice_iff ..).mp hj
    have hi : (start+i)/block = start/block + j.val := by
      apply Nat.le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hb).mpr (by simpa [Nat.succ_mul] using h.2.2.2))
      · exact (Nat.le_div_iff_mul_le hb).mpr h.2.2.1
    exact Fin.ext (by omega)

/-- With one padded string at most as long as a processor tail, the third candidate is
unnecessary, even for a string beginning at the last bit of its tail. -/
theorem short_slice_cover {start len block : ℕ} (hb : 0 < block) (hs : len ≤ block) (i : Fin len) :
    ∃! k : Fin 2, let p := slice start len block k
      p.1 ≤ start + i ∧ start + i < p.1 + p.2 := by
  obtain ⟨k,hk,hu⟩ := slice_cover (start := start) hb i
  have hin := (mem_slice_iff ..).mp hk
  have lo := (Nat.le_div_iff_mul_le hb).mpr hin.2.2.1
  have hi := interval_two_blocks start len block hs i
  have small : k.val < 2 := by omega
  refine ⟨⟨k.val,small⟩,hk,fun j hj => ?_⟩
  have hj2 : j.val < len / block + 2 := lt_of_lt_of_le j.isLt (Nat.le_add_left 2 _)
  have h := hu ⟨j.val,hj2⟩ hj
  exact Fin.ext (congrArg (fun a : Fin (len / block + 2) => a.val) h)

/-- The fields fixed in the public placement frame. `fields` is one for ordinary literal
pins and two when the additional pinned field is also present. -/
structure Layout where
  /-- Number of teams. -/
  teams : ℕ
  /-- Number of processors per team. -/
  processors : ℕ
  /-- Width of a processor's literal field. -/
  literal : ℕ
  /-- Width of one exterior field in a processor's slots. -/
  link : ℕ
  /-- Number of initial sites per copy of the batch network. -/
  sites : ℕ
  /-- Number of raw slots in a site block. -/
  block : ℕ
  /-- Padded length of one private site description. -/
  description : ℕ
  /-- Number of bottom bundle/site pairs. -/
  entries : ℕ
  /-- Literal and optional extra pin fields per processor. -/
  fields : ℕ

/-- Seven public words consumed by the routing table builder. -/
structure Row where
  /-- Team supplying the live value. -/
  team : ℕ
  /-- Processor within that team. -/
  processor : ℕ
  /-- Zero for a literal, one for an additional pinned field. -/
  field : ℕ
  /-- First bit within the source field. -/
  offset : ℕ
  /-- Final cell receiving the data. -/
  cell : ℕ
  /-- First receiving slot within the chosen cell's bank. -/
  slot : ℕ
  /-- Number of consecutive bits copied. -/
  width : ℕ
  deriving DecidableEq

/-- Order used by the wire router's seven-word ABI. -/
def Row.words (row : Row) : List ℕ :=
  [row.team, row.processor, row.field, row.offset, row.cell, row.slot, row.width]

/-- Consecutive initial slots between the starts of successive processors' literal fields. -/
def Layout.stride (d : Layout) : ℕ := d.fields*d.literal + (d.teams-1)*d.link

/-- Padded descriptions are enumerated by bundle, site, and then tail piece. -/
def Layout.privateRow (d : Layout) (placed : ℕ → ℕ × ℕ) (j step : ℕ) : Row :=
  let tail := d.literal/2
  let start := j*d.description
  let p := slice start d.description tail step
  let processor := start/tail + step
  ⟨processor/d.processors, processor%d.processors, 0,
    d.literal-tail + (p.1-processor*tail), (placed j).1, (placed j).2+(p.1-start), p.2⟩

/-- Live deliveries are enumerated by team, processor, field and intersected site block.
The slot within the cell's bank advances by the bit's offset inside that site block. -/
def Layout.liveRow (d : Layout) (placed : ℕ → ℕ × ℕ) (team proc field step : ℕ) : Row :=
  let start := proc*d.stride + field*(d.literal+(d.teams-1)*d.link)
  let p := slice start d.literal d.block step
  let site := start/d.block + step
  let dest := placed (team*d.sites + site)
  ⟨team, proc, field, p.1-start, dest.1, dest.2+(p.1-site*d.block), p.2⟩

/-- Row-major candidate counts. Empty intersections are omitted by the writer. -/
def Layout.candidates (d : Layout) : ℕ :=
  2*d.entries + d.teams*d.processors*d.fields*(d.literal/d.block+2)

/-- Decode one candidate in directory order. The private placements are indexed by
bottom bundle and site and the live placements by team and initial site. -/
def Layout.row (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) (i : ℕ) : Row :=
  if i < 2*d.entries then d.privateRow privatePlace (i/2) (i%2)
  else
    let j := i-2*d.entries
    let k := d.literal/d.block+2
    let slot := j/k
    let proc := slot/d.fields
    d.liveRow livePlace (proc/d.processors) (proc%d.processors) (slot%d.fields) (j%k)

/-- Reading the actual rows in order visits exactly the positive intersections. -/
def Layout.directory (d : Layout) (privatePlace livePlace : ℕ → ℕ × ℕ) : List Row :=
  ((List.range d.candidates).map (d.row privatePlace livePlace)).filter (fun r => 0 < r.width)

/-- Sparse output never exceeds the number of candidates. -/
theorem Layout.directory_length_le (d : Layout) (p l : ℕ → ℕ × ℕ) :
    (d.directory p l).length ≤ d.candidates := by
  unfold directory
  simpa only [List.length_map, List.length_range] using List.length_filter_le _ ((List.range d.candidates).map (d.row p l))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedPotential

/-! # Charged cables after repeated shortening

Proposition 7.2 divides the cost in (6.1) by the number of original copies represented by a
pack. The maximum normalized potential then halves at each epoch up to an additive term
proportional to the initial site count. The resulting bound is uniform in the batch size,
even when that size grows as a stretched exponential in the processor length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Iterating the per-original-copy version of (6.1). -/
theorem normalized_potential_le (I : ℕ → ℝ) {A : ℝ} (hA : 0 ≤ A) (T : ℕ)
    (step : ∀ j < T, I (j + 1) ≤ I j / 2 + A) :
    I T ≤ I 0 / 2 ^ T + 2 * A := by
  induction T with
  | zero => simp; linarith
  | succ T ih =>
    have hj := ih (fun j h => step j (by omega))
    calc
      _ ≤ I T / 2 + A := step T (by omega)
      _ ≤ (I 0 / 2 ^ T + 2 * A) / 2 + A := by linarith
      _ = _ := by rw [pow_succ]; ring

/-- A positive gap between exponents absorbs constants even when the target power is rounded
to an integral processor width. -/
theorem eventually_le_rounded_width {a b ε : ℝ} (hab : a < b) (hb : 0 < b) (hε : 0 < ε)
    (A : ℝ) : ∀ᶠ n : ℕ in atTop, A * (n : ℝ) ^ a ≤ ε * width n b := by
  have hgap := VPVNP.Compression.eventually_absorb_polylog A 0 hab
    (show 0 < ε / 2 by positivity)
  have hbig := ((tendsto_rpow_atTop hb).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop 2
  filter_upwards [hgap, hbig] with n hn hn'
  simp only [pow_zero, mul_one] at hn
  have hf := Nat.lt_floor_add_one ((n : ℝ) ^ b)
  change _ < (width n b : ℝ) + 1 at hf
  change 2 ≤ (n : ℝ) ^ b at hn'
  exact hn.trans (by nlinarith [mul_nonneg hε.le (show 0 ≤ 2 * (width n b : ℝ) - (n : ℝ)^b by linarith)])

/-- The charged width per original copy is little-o of the exterior budget in (7.2).
The integer epoch count is rounded down and the exterior capacity is rounded down before it is
multiplied by the number of processors. `A` bounds the initial routing overhead and `B`
includes the fixed multiple of the initial site count. -/
theorem eventually_charged_width {τ : ℝ} (hτ : 0 < τ) (hτ' : τ < 1 / 2) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ (A B ε : ℝ), 0 ≤ A → 0 ≤ B → 0 < ε →
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
    ∀ I : ℕ → ℝ,
      I 0 ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
      (∀ j < epochs τ n, I (j + 1) ≤ I j / 2 + B * r * (n : ℝ) ^ (9 / 10 : ℝ)) →
      I (epochs τ n) ≤ ε * exterior (τ / 5) r n := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, ?_⟩
  intro A B ε hA hB hε
  have hex : 0 < 1 - τ / 5 := by linarith
  have hpart := eventually_le_rounded_width
    (show (1 + τ / 20 + τ / 2000) + (-τ) < 1 - τ / 5 by linarith) hex
    (show 0 < ε / 2 by positivity) (2 * A)
  have hsites := eventually_le_rounded_width (show 9 / 10 < 1 - τ / 5 by linarith) hex
    (show 0 < ε / 2 by positivity) (2 * B)
  filter_upwards [hlog, hpart, hsites, eventually_ge_atTop 1] with n hl h1 h2 hn
  intro r hr hr' I hstart hstep
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcharged : I 0 / (2 : ℝ) ^ epochs τ n ≤ (r : ℝ) * (ε / 2 * width n (1 - τ / 5)) := by
    calc
      _ = I 0 * (1 / (2 : ℝ) ^ epochs τ n) := by ring
      _ ≤ (A * (r * (n : ℝ) ^ (1 + τ / 20)) * (n : ℝ) ^ (τ / 2000)) *
          (2 * (n : ℝ) ^ (-τ)) := by
        apply mul_le_mul _ (VPVNP.Compression.inv_two_pow_blockCount τ hn) (by positivity)
          (by positivity)
        exact hstart.trans (mul_le_mul_of_nonneg_left (hl r hr hr') (by unfold volume; positivity))
      _ = (r : ℝ) * ((2 * A) * (n : ℝ) ^ ((1 + τ / 20 + τ / 2000) + (-τ))) := by
        rw [Real.rpow_add hp (1 + τ / 20 + τ / 2000) (-τ), Real.rpow_add hp (1 + τ / 20) (τ / 2000)]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hsum := (normalized_potential_le I (by positivity) (epochs τ n) hstep).trans
    (add_le_add hcharged le_rfl)
  have h2' := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (r : ℝ) by positivity)
  simp only [exterior, Nat.cast_mul]
  linarith only [hsum, h2']

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueBoxIndex

/-! # Finite indexing of the Laurent monomial tests in §10.2 -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueBox

variable {σ : Type*}

/-- Index the signed parameter exponent by shifting it up by `H`, and retain the
nonnegative polynomial exponents as bounded natural numbers. -/
def boxEquiv (H : ℕ) :
    {e : Exponent σ // InBox H e} ≃ Fin (2 * H + 1) × (σ → Fin (H + 1)) where
  toFun x :=
    (⟨(x.1 none + H).toNat, by have := x.2.1.2; omega⟩,
     fun i => ⟨(x.1 (some i)).toNat, by have := (x.2.2 i).2; omega⟩)
  invFun y := ⟨fun i => match i with
    | none => (y.1.val : ℤ) - H
    | some k => (y.2 k).val, by
      constructor
      · have := y.1.isLt
        change - (H : ℤ) ≤ (y.1.val : ℤ) - H ∧ (y.1.val : ℤ) - H ≤ H
        omega
      · intro i
        have := (y.2 i).isLt
        change 0 ≤ ((y.2 i).val : ℤ) ∧ ((y.2 i).val : ℤ) ≤ H
        omega⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    cases i with
    | none =>
      change ((x.1 none + H).toNat : ℤ) - H = x.1 none
      have := x.2.1.1
      omega
    | some k =>
      change ((x.1 (some k)).toNat : ℤ) = x.1 (some k)
      exact Int.toNat_of_nonneg (x.2.2 k).1
  right_inv y := by
    apply Prod.ext
    · apply Fin.ext
      change (((y.1.val : ℤ) - H + H).toNat) = y.1.val
      simp
    · funext i
      apply Fin.ext
      exact Int.toNat_natCast _

/-- Finiteness of the actual subtype of box monomials used as row and column indices. -/
noncomputable instance boxFintype [Fintype σ] (H : ℕ) :
    Fintype {e : Exponent σ // InBox H e} := by
  classical
  exact Fintype.ofEquiv _ (boxEquiv H).symm

/-- The number of Laurent monomial tests in the residue pin vector. -/
theorem box_card [Fintype σ] (H : ℕ) :
    Fintype.card {e : Exponent σ // InBox H e} =
      (2 * H + 1) * (H + 1) ^ Fintype.card σ := by
  classical
  rw [Fintype.card_congr (boxEquiv H), Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin]

end ResidueBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueFourier

/-!
# Coefficient extraction for the residue matrices

The interpolation formula in §10.2 (page 38) reads a coefficient of a Laurent polynomial
using evaluations on the multiplicative grid of a finite extension. Each exponent lies in
a translated coordinate interval. Only its width matters, including in the Laurent
parameter where the translation can be negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open scoped BigOperators Classical

variable {ι E K : Type*} [Fintype ι] [Field E] [Field K]

/-- Evaluation of one Laurent monomial on a tuple of nonzero field elements. -/
def monomialValue (x : ι → Kˣ) (a : ι → ℤ) : K := ∏ i, (x i : K) ^ (a i)

/-- Evaluation after extending the field of coefficients. Exponents are signed in every
coordinate, so the last coordinate can represent the Laurent parameter. -/
noncomputable def gridValue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (x : ι → Kˣ) : K :=
  ∑ a ∈ v.support, φ (v a) * monomialValue x a

/-- The product of a monomial and an inverse monomial has their exponent difference. -/
theorem monomialValue_mul_neg (x : ι → Kˣ) (a j : ι → ℤ) :
    monomialValue x a * monomialValue x (-j) = monomialValue x (a - j) := by
  unfold monomialValue
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  exact (zpow_add₀ (x i).ne_zero (a i) (-j i)).symm

variable [Fintype K]

/-- An integer power sums to zero on the nonzero field elements unless its exponent is
divisible by the group order. This includes inverse powers. -/
theorem sum_units_zpow (k : ℤ) :
    ∑ x : Kˣ, (x : K) ^ k =
      if (Fintype.card Kˣ : ℤ) ∣ k then (Fintype.card Kˣ : K) else 0 := by
  classical
  let χ : Kˣ →* K :=
    { toFun := fun x => (x : K) ^ k
      map_one' := by simp
      map_mul' := by intro x y; simp [mul_zpow] }
  have trivial : χ = 1 ↔ (Fintype.card Kˣ : ℤ) ∣ k := by
    constructor
    · intro h
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
      have horder : orderOf g = Fintype.card Kˣ :=
        (orderOf_eq_card_of_forall_mem_zpowers hg).trans Nat.card_eq_fintype_card
      rw [← horder, orderOf_dvd_iff_zpow_eq_one]
      apply Units.ext
      rw [Units.val_zpow_eq_zpow_val]
      exact DFunLike.congr_fun h g
    · intro h
      ext x
      have hd : (orderOf x : ℤ) ∣ k :=
        (Int.natCast_dvd_natCast.mpr orderOf_dvd_card).trans h
      simp only [χ, MonoidHom.coe_mk, OneHom.coe_mk, MonoidHom.one_apply,
        ← Units.val_zpow_eq_zpow_val, orderOf_dvd_iff_zpow_eq_one.mp hd, Units.val_one]
  change ∑ x : Kˣ, χ x = _
  rw [sum_hom_units, trivial]
  split_ifs <;> simp

/-- Character orthogonality on the product grid. -/
theorem sum_monomialValue (a : ι → ℤ) :
    ∑ x : ι → Kˣ, monomialValue x a =
      if ∀ i, (Fintype.card Kˣ : ℤ) ∣ a i
      then (Fintype.card Kˣ : K) ^ Fintype.card ι else 0 := by
  classical
  change (∑ x : ι → Kˣ, ∏ i, (x i : K) ^ (a i)) = _
  rw [← Fintype.prod_sum (fun (i : ι) (u : Kˣ) => (u : K) ^ a i)]
  simp_rw [sum_units_zpow]
  split_ifs with h
  · simp [h]
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The order of the multiplicative grid is invertible in its field, including in
characteristic two. -/
theorem card_units_ne_zero : (Fintype.card Kˣ : K) ≠ 0 := by
  have h : 1 ≤ Fintype.card K := Fintype.card_pos
  rw [Fintype.card_units, Nat.cast_sub h, FiniteField.cast_card_eq_zero, Nat.cast_one,
    zero_sub]
  exact neg_ne_zero.mpr one_ne_zero

/-- Extract a Laurent coefficient from grid values when its exponent is the unique
representative of its residue class in the support. The exponent being queried may
lie outside the support, in which case both sides vanish. -/
theorem coefficient_of_unique_residue (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j : ι → ℤ)
    (unique : ∀ a ∈ v.support, (∀ i, (Fintype.card Kˣ : ℤ) ∣ a i - j i) → a = j) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  classical
  let c : K := (Fintype.card Kˣ : K) ^ Fintype.card ι
  have hc : c ≠ 0 := pow_ne_zero _ card_units_ne_zero
  have sum_eq : (∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j)) =
      c * φ (v j) := by
    simp only [gridValue, Finset.sum_mul, mul_assoc, monomialValue_mul_neg]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, sum_monomialValue]
    rw [Finset.sum_eq_single j]
    · simp [c, mul_comm]
    · intro a ha hne
      have h : ¬∀ i, (Fintype.card Kˣ : ℤ) ∣ (a - j) i :=
        fun hdiv => hne (unique a ha hdiv)
      simp only [ite_eq_right_iff.mpr (fun h' => (h h').elim), mul_zero]
    · intro hj
      simp [Finsupp.notMem_support_iff.mp hj]
  rw [sum_eq]
  change φ (v j) = c⁻¹ * (c * φ (v j))
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Page 38's multiplicative interpolation formula for a box of coordinate width less
than the number of nonzero field elements, allowing arbitrary signed translations. -/
theorem coefficient_on_box (φ : E →+* K) (v : (ι → ℤ) →₀ E) (j lo : ι → ℤ) (width : ℕ)
    (hwidth : width < Fintype.card Kˣ)
    (hj : ∀ i, lo i ≤ j i ∧ j i ≤ lo i + width)
    (hv : ∀ a ∈ v.support, ∀ i, lo i ≤ a i ∧ a i ≤ lo i + width) :
    φ (v j) = ((Fintype.card Kˣ : K) ^ Fintype.card ι)⁻¹ *
      ∑ x : ι → Kˣ, gridValue φ v x * monomialValue x (-j) := by
  apply coefficient_of_unique_residue
  intro a ha hdiv
  funext i
  exact ResidueBox.eq_of_modEq_of_mem_interval (by exact_mod_cast hwidth) (hv a ha i) (hj i)
    (Int.modEq_of_dvd (hdiv i)).symm

end ResidueFourier

end BorderVNP
end Computability
end OAI

end
