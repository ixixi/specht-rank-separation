module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic
public import OAI.Computability.VPVNP.ShiftedCrossing
public import Lemmata.FockCircuits.Families
public import OAI.Computability.VPVNP.VerifierMachineNetwork
public import OAI.Computability.VPVNP.BooleanTranscript
public import OAI.Computability.VPVNP.HardnessWeights
public import OAI.Computability.VPVNP.MatchClauses
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Ring
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.List.Sort
public import Mathlib.Data.List.FinRange
public import Mathlib.Init

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingRate

/-!
# Rate of the orthogonal-wire construction

Section 4 takes `m = ⌊c₁ log₂ n⌋` bits per wire and
`D = ⌊c₀ √m⌋` directions.  These estimates include both floor errors and
compare the resulting threshold (4.2) with the conclusion of the stretch lemma.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- Width of a single antipodal wire at input length `n`. -/
noncomputable def width (c₁ : ℝ) (n : ℕ) : ℕ := ⌊c₁ * Real.logb 2 n⌋₊

/-- Number of orthogonal directions at the given wire width. -/
noncomputable def directions (c₀ : ℝ) (m : ℕ) : ℕ := ⌊c₀ * Real.sqrt m⌋₊

private theorem times_sqrt_sqrt {a x : ℝ} (ha : 0 ≤ a) (hx : 0 ≤ x) :
    x * Real.sqrt (a * Real.sqrt x) = Real.sqrt a * x ^ (5 / 4 : ℝ) := by
  rw [Real.sqrt_mul ha, Real.sqrt_eq_rpow (Real.sqrt x), Real.sqrt_eq_rpow x, ← Real.rpow_mul hx]
  rw [show (5 / 4 : ℝ) = 1 + (1 / 2) * (1 / 2) by norm_num]
  rcases eq_or_lt_of_le hx with rfl | h
  · norm_num
  · rw [Real.rpow_add h, Real.rpow_one]
    ring

private theorem nat_floor_ge_half {x : ℝ} (hx : 2 ≤ x) : x / 2 ≤ (⌊x⌋₊ : ℝ) := by
  have h := Nat.lt_floor_add_one x
  linarith

/-- Both floors cost at most a factor of two eventually. The implied constants
in `m √D = Θ((log₂ n)^(5/4))` depend only on the two numerical parameters. -/
theorem width_sqrt_directions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) :
    ∀ᶠ n : ℕ in atTop,
      Real.sqrt (c₀ / 2) * (c₁ / 2) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) ≤
        width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ∧
      width c₁ n * Real.sqrt (directions c₀ (width c₁ n)) ≤
        Real.sqrt c₀ * c₁ ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
  have hl : Tendsto (fun n : ℕ => Real.logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
  have hwidth := hl.const_mul_atTop h₁
  filter_upwards [hwidth.eventually_ge_atTop (max 2 (2 * (2 / c₀) ^ 2)),
    hl.eventually_ge_atTop 0] with n hn hx
  let x := Real.logb 2 n
  let m : ℝ := width c₁ n
  have hm : c₁ * x / 2 ≤ m := nat_floor_ge_half ((le_max_left ..).trans hn)
  have hm' : m ≤ c₁ * x := Nat.floor_le (mul_nonneg h₁.le hx)
  have hbig : (2 / c₀) ^ 2 ≤ m := by
    have h := (le_max_right ..).trans hn
    linarith
  have hD : 2 ≤ c₀ * Real.sqrt m := by
    have h := Real.sqrt_le_sqrt hbig
    rw [Real.sqrt_sq (by positivity : 0 ≤ 2 / c₀)] at h
    simpa [mul_comm] using (div_le_iff₀ h₀).mp h
  have hDlo : c₀ / 2 * Real.sqrt m ≤ (directions c₀ (width c₁ n) : ℝ) := by
    simpa [directions, m, div_mul_eq_mul_div] using nat_floor_ge_half hD
  have hDhi : (directions c₀ (width c₁ n) : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  have hmlo : (c₁ / 2) * x ≤ m := by linarith
  have hmnn : 0 ≤ m := Nat.cast_nonneg _
  constructor
  · calc
      _ = Real.sqrt (c₀ / 2) * ((c₁ / 2) * x) ^ (5 / 4 : ℝ) := by
        rw [Real.mul_rpow (by positivity : 0 ≤ c₁ / 2) hx]; ring
      _ ≤ Real.sqrt (c₀ / 2) * m ^ (5 / 4 : ℝ) := by gcongr
      _ = m * Real.sqrt ((c₀ / 2) * Real.sqrt m) := (times_sqrt_sqrt (by positivity) hmnn).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDlo) hmnn
  · calc
      _ ≤ m * Real.sqrt (c₀ * Real.sqrt m) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hDhi) hmnn
      _ = Real.sqrt c₀ * m ^ (5 / 4 : ℝ) := times_sqrt_sqrt h₀.le hmnn
      _ ≤ Real.sqrt c₀ * (c₁ * x) ^ (5 / 4 : ℝ) := by gcongr
      _ = _ := by rw [Real.mul_rpow h₁.le hx]; ring

/-- A positive stretched-exponential exponent eventually dominates every
fixed multiple of the exponent in (4.2), even when the stretch depends on
the characteristic or the selected identity. -/
theorem log_rate_lt_power {ε : ℝ} (hε : 0 < ε) (a : ℝ) :
    ∀ᶠ n : ℕ in atTop, a * (Real.logb 2 n) ^ (5 / 4 : ℝ) < (n : ℝ) ^ ε := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C := (max a 0 + 1) / (Real.log 2) ^ (5 / 4 : ℝ)
  have hC : 0 < C := div_pos (by positivity) (Real.rpow_pos_of_pos h₂ _)
  have hO := ((isLittleO_log_rpow_rpow_atTop (5 / 4 : ℝ) hε).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).bound (show 0 < 1 / (2 * C) by positivity)
  filter_upwards [hO, eventually_ge_atTop (1 : ℕ)] with n hn hn₁
  have h1 : (1 : ℝ) ≤ n := by exact_mod_cast hn₁
  have hlog := Real.log_nonneg h1
  change ‖Real.log n ^ (5 / 4 : ℝ)‖ ≤ (1 / (2 * C)) * ‖(n : ℝ) ^ ε‖ at hn
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlog _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hn
  have h := mul_le_mul_of_nonneg_left hn hC.le
  have hh : C * (1 / (2 * C)) = 1 / 2 := by field_simp
  rw [← mul_assoc, hh] at h
  have hnpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le h1) ε
  calc
    _ ≤ (max a 0 + 1) * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
      exact mul_le_mul_of_nonneg_right ((le_max_left a 0).trans (le_add_of_nonneg_right zero_le_one))
        (Real.rpow_nonneg (Real.logb_nonneg (by norm_num) h1) _)
    _ = C * Real.log n ^ (5 / 4 : ℝ) := by
      rw [Real.logb, Real.div_rpow hlog h₂.le]; dsimp [C]; ring
    _ < _ := by linarith

/-- A single exceptional large length that yields a stretch estimate rules
out infinitely many exceptional lengths. This is the quantifier step on page 14. -/
theorem eventually_large_of_stretch {s : ℕ → ℝ} {a : ℝ}
    (stretch : (∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ))) →
      ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ s n) :
    ∀ᶠ n : ℕ in atTop, (2 : ℝ) ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) ≤ s n := by
  by_contra h
  have hbad : ∃ᶠ n : ℕ in atTop, s n < 2 ^ (a * (Real.logb 2 n) ^ (5 / 4 : ℝ)) := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨ε, hε, hstretch⟩ := stretch hbad
  apply h
  filter_upwards [hstretch, log_rate_lt_power hε a] with n hs hn
  exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hn.le).trans hs

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingIntegral

/-!
# The two-wire identity with integral coefficients

Section 4.1 of *An explicit VNP family requires superpolynomial border circuit size over every
field* uses a wire carrying a subset of the modes, together with a wire carrying an element of
`Fin q`. The paper's energy is half the integer `doubledEnergy`. The shared index is a pair
consisting of a mode and an actual occupation state, which can serve as the state wire for
the next application of the identity.

The homogeneous dual family and marked-mode identity come from Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit Lemmata.FockCircuits.Families
open VPVNP.Crossing (cutoffCount IntegralCrossing integralCrossing_of_factors)
open scoped BigOperators

/-- A subset of modes of energy at most `E`, in the manuscript's half-integral units. -/
abbrev EnergyState (E : ℕ) := ↥(fullCutoff E)

/-- Conversion between the cutoffs used by the two papers. -/
theorem energyState_card (E : ℕ) : Fintype.card (EnergyState E) = cutoffCount (2 * E) :=
  (Fintype.card_coe _).trans (card_fullCutoff_eq_sum E)

/-- The wire labels are represented by distinct states of the same positive energy. One
choice works for every incoming state energy bound `E`. -/
structure WireStates (H q : ℕ) where
  /-- Twice the common energy of the states, also the number of mode labels. -/
  weight : ℕ
  /-- Positivity excludes the vacuum slice. -/
  positive : 0 < weight
  /-- The number of modes is at most `2H`. -/
  weight_le : weight ≤ 2 * H
  /-- Distinct wire labels select distinct occupation states. -/
  states : Fin q ↪ EnergyState H
  /-- All chosen states belong to the indicated homogeneous slice. -/
  energy_eq : ∀ i, doubledEnergy (states i).val = weight

/-- Pigeonholing the nonvacuum states into positive half-integral energy levels yields the
choice of states used by the crossing. -/
theorem exists_wireStates (H q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (WireStates H q) := by
  have hcount : stateCount H = cutoffCount (2 * H) := card_fullCutoff_eq_sum H
  obtain ⟨W, S, hW, hWH, hcard, hS⟩ := exists_homogeneous_family H q hH (by omega)
  let e := (Finset.equivFinOfCardEq hcard).symm
  let toState (s : ↥S) : EnergyState H :=
    ⟨s.val, mem_fullCutoff.mpr ((hS s.val s.property).le.trans hWH)⟩
  have inj : Function.Injective toState := fun _ _ h => Subtype.ext (congrArg (fun z : EnergyState H => z.val) h)
  exact ⟨⟨W, hW, hWH, e.toEmbedding.trans ⟨toState, inj⟩, fun i => hS _ (e i).property⟩⟩

namespace WireStates

variable {H q : ℕ} (w : WireStates H q) (E : ℕ)

/-- Regard the input labels as states in the common `E + H`-mode Fock space. -/
def labels : Fin q ↪ Index (E + H) :=
  w.states.trans (cutoffEmbedding (Nat.le_add_left H E))

private abbrev action : EnergyState E ↪ Index (E + H) := cutoffEmbedding (Nat.le_add_right E H)
private abbrev middle : EnergyState (E + H) ↪ Index (E + H) := cutoffEmbedding le_rfl

/-- Coefficients for the two cuts. Each entry is an integral fermionic mode matrix entry.
The reverse-cut sign is included in its left factor. -/
noncomputable def factors (reverse left : Bool) :
    Fin w.weight × EnergyState (E + H) → Fin q → EnergyState E → ℤ :=
  match reverse, left with
  | false, true => coefficientA ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | false, false => coefficientB ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))
  | true, true => fun s i I => -sigma w.weight *
      coefficientC ℤ (dualFamily ℤ (w.labels E)) (action E) (middle (E := E)) s i I
  | true, false => coefficientD ℤ (bareFamily ℤ (w.labels E)) (action E) (middle (E := E))

/-- Lemma 4.1 on actual occupation states. Both matrix products in (A.2) have the same
intermediate cutoff. The second product reverses the assignments of the two endpoint states. -/
theorem coefficient_identity (i j : Fin q) (I J : EnergyState E) :
    (∑ k, w.factors E false true k i I * w.factors E false false k j J) +
      (∑ k, w.factors E true true k i J * w.factors E true false k j I) =
      (if i = j then 1 else 0) * (if I = J then 1 else 0) := by
  have h := family_coefficient_identity ℤ (w.labels E) (action E) (middle (E := E)) w.positive
    w.energy_eq (cutoffEmbedding_energy _) (cutoffEmbedding_covers _) (by have := w.weight_le; omega)
    i j I J
  simp only [Int.cast_id] at h
  simp only [factors, mul_assoc, ← Finset.mul_sum]
  rw [neg_mul, ← sub_eq_add_neg, h]
  split_ifs <;> simp

end WireStates

/-- Numbered-wire form of the integral crossing in Section 4.1, ready for iteration.
There are `2H` mode labels after padding and `Q(E+H)` intermediate states on each cut. -/
theorem integralCrossing (H E q : ℕ) (hH : 0 < H) (hcap : 2 * H * q < cutoffCount (2 * H)) :
    Nonempty (IntegralCrossing q (cutoffCount (2 * E))
      ((2 * H) * cutoffCount (2 * (E + H))) ((2 * H) * cutoffCount (2 * (E + H)))) := by
  obtain ⟨w⟩ := exists_wireStates H q hH hcap
  have hcard : Fintype.card (Fin w.weight × EnergyState (E + H)) ≤
      2 * H * cutoffCount (2 * (E + H)) := by
    rw [Fintype.card_prod, Fintype.card_fin, energyState_card]
    exact Nat.mul_le_mul_right _ w.weight_le
  exact integralCrossing_of_factors (Fintype.card_fin q) (energyState_card E) hcard hcard
    (w.factors E false true) (w.factors E false false)
    (w.factors E true true) (w.factors E true false) (w.coefficient_identity E)

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingRankAdder

/-!
# Adding a fixed table entry to a binary rank

The include-or-exclude ranking table has fixed integer entries. Each output bit of
addition by such a constant has a formula of linear size in its position. The ripple
carry through a constant bit uses either a single AND or a single OR.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

variable {σ : Type*}

/-- Carry from all lower-order positions in a binary addition by the constant `a`. -/
def carryExpr (wire : ℕ → Expr σ) (a : ℕ) : ℕ → Expr σ
  | 0 => .const false
  | j+1 => if a.testBit j then .or (wire j) (carryExpr wire a j)
           else .and (wire j) (carryExpr wire a j)

/-- Output bit `j` after adding the fixed natural number `a`. -/
def addConstBit (wire : ℕ → Expr σ) (a j : ℕ) : Expr σ :=
  let c := carryExpr wire a j
  let v := Expr.mux (wire j) (.not c) c
  if a.testBit j then .not v else v

private theorem carryExpr_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x w j : ℕ) (hj : j ≤ w)
    (h : ∀ i < j, (wire i).eval input = x.testBit i) :
    (carryExpr wire a j).eval input = BitVec.carry j (BitVec.ofNat w x) (BitVec.ofNat w a) false := by
  induction j with
  | zero => simp [carryExpr, Expr.eval]
  | succ j ih =>
    have hjw : j < w := by omega
    have prev := ih (by omega) (fun i hi => h i (by omega))
    rw [BitVec.carry_succ]
    simp only [BitVec.getLsbD_ofNat, hjw, decide_true, Bool.true_and]
    cases ha : a.testBit j <;> cases hx : x.testBit j <;>
      simp [carryExpr, ha, Expr.eval, h j (by omega), hx, prev, Bool.atLeastTwo]

/-- The formula computes the requested bit of the ordinary natural-number sum. -/
theorem addConstBit_eval (wire : ℕ → Expr σ) (input : σ → Bool) (a x j : ℕ)
    (h : ∀ i ≤ j, (wire i).eval input = x.testBit i) :
    (addConstBit wire a j).eval input = (a+x).testBit j := by
  let w := j+1
  have hj : j < w := by dsimp [w]; omega
  have hc := carryExpr_eval wire input a x w j hj.le (fun i hi => h i hi.le)
  have hsum := BitVec.getLsbD_add hj (BitVec.ofNat w x) (BitVec.ofNat w a)
  rw [BitVec.ofNat_add_ofNat, Nat.add_comm x a] at hsum
  simp only [BitVec.getLsbD_ofNat, hj, decide_true, Bool.true_and] at hsum
  rw [hsum, ← hc]
  cases ha : a.testBit j <;> cases hx : x.testBit j <;>
    simp [addConstBit, ha, hx, Expr.eval, h j le_rfl]

private theorem carryExpr_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (carryExpr wire a j).size ≤ 2*j+1 := by
  induction j with
  | zero => simp [carryExpr, Expr.size]
  | succ j ih =>
    have := h j
    cases ha : a.testBit j <;> simp only [carryExpr, ha, Bool.false_eq_true, ↓reduceIte, Expr.size] <;> omega

/-- At most four formula nodes per lower bit and ten further nodes for the selected bit. -/
theorem addConstBit_size (wire : ℕ → Expr σ) (a j : ℕ) (h : ∀ i, (wire i).size ≤ 1) :
    (addConstBit wire a j).size ≤ 4*j+10 := by
  have hc := carryExpr_size wire a j h
  have hw := h j
  cases ha : a.testBit j <;>
    simp only [addConstBit, ha, Bool.false_eq_true, ↓reduceIte, Expr.mux, Expr.size] <;> omega

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.UnsignedTranscript

/-! # Clause constraints for the signed path transcript

The unsigned tabular verifier reads a proposed transcript. Each gate contributes
at most seven literals. The two constant slots are pinned to their Boolean values
by the caller. Thus the proof applies even when a gate references a constant.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TranscriptCNF

open VPVNP VPVNP.BooleanTranscript VPVNP.HardnessCNF

variable {k g : ℕ} {σ : Type*}

/-- The payload slot supplying a constant, input, or earlier gate. -/
def address (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k) :
    Ref Bool σ g → Fin k
  | .const b => constant b
  | .var i => input i
  | .gate j => wire j

/-- Reading the slot agrees with reading the reference after the constants have been pinned. -/
theorem address_read (constant : Bool → Fin k) (input : σ → Fin k) (wire : Fin g → Fin k)
    (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) (r : Ref Bool σ g) :
    x (address constant input wire r) = r.read id (x ∘ input) (x ∘ wire) := by
  cases r with
  | const b => exact hc b
  | var | gate => rfl

private noncomputable def gateClauses (a : Ref Bool σ g → Fin k) (o : Fin k) : Gate σ g → CNF k
  | .and u v => matchClauses o (fun b : Bool => if b then a v else a u) (fun _ => true)
  | .not u => matchClauses o (fun _ : Unit => a u) (fun _ => false)

private theorem gateClauses_correct (c : Bool → Fin k) (i : σ → Fin k) (w : Fin g → Fin k)
    (o : Fin k) (h : Gate σ g) (x : Fin k → Bool) (hc : ∀ b, x (c b) = b) :
    Satisfies (gateClauses (address c i w) o h) x ↔ x o = h.eval (x ∘ i) (x ∘ w) := by
  cases h with
  | and a b =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.and a b).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]
  | not a =>
    rw [gateClauses, satisfies_matchClauses]
    rw [Bool.eq_iff_iff (a := x o) (b := (Gate.not a).eval (x ∘ i) (x ∘ w))]
    simp [Gate.eval, address_read _ _ _ _ hc]

/-- Clause conjunction has additive literal count. -/
theorem literalCount_append (a b : CNF k) : literalCount (a ++ b) = literalCount a + literalCount b := by
  simp [literalCount]

/-- Conjunction of the gate clauses splits at a list concatenation. -/
theorem satisfies_append (a b : CNF k) (x : Fin k → Bool) :
    Satisfies (a ++ b) x ↔ Satisfies a x ∧ Satisfies b x := by
  exact List.forall_mem_append

/-- The local truth-table clauses of a shared Boolean program. -/
noncomputable def programClauses (constant : Bool → Fin k) (input : σ → Fin k) :
    {g : ℕ} → Program σ g → (Fin g → Fin k) → CNF k
  | _, .nil, _ => []
  | j+1, .snoc p h, w =>
    programClauses constant input p (w ∘ Fin.castSucc) ++
      gateClauses (address constant input (w ∘ Fin.castSucc)) (w (Fin.last j)) h

/-- The only satisfying assignment to the gate slots is the computed transcript. -/
theorem satisfies_programClauses (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) (x : Fin k → Bool) (hc : ∀ b, x (constant b) = b) :
    Satisfies (programClauses constant input p wire) x ↔ x ∘ wire = p.run (x ∘ input) := by
  induction p with
  | nil => simpa [programClauses, Satisfies] using (Subsingleton.elim (x ∘ wire) (Program.nil.run (x ∘ input)))
  | @snoc j p h ih =>
    rw [programClauses, satisfies_append, ih, gateClauses_correct _ _ _ _ _ _ hc]
    change (Fin.init (x ∘ wire) = p.run (x ∘ input) ∧
      x (wire (Fin.last j)) = h.eval (x ∘ input) (Fin.init (x ∘ wire))) ↔
      x ∘ wire = Fin.snoc (p.run (x ∘ input)) (h.eval (x ∘ input) (p.run (x ∘ input)))
    constructor
    · rintro ⟨hw,hl⟩
      rw [← hw, ← hl]
      exact (Fin.snoc_init_self (x ∘ wire)).symm
    · intro e
      have hw := congrArg Fin.init e
      have hl := congrFun e (Fin.last j)
      simp only [Fin.init_snoc] at hw
      exact ⟨hw, by simpa only [hw, Fin.snoc_last, Function.comp_apply] using hl⟩

/-- The conjunction uses at most seven literal occurrences per gate. -/
theorem literalCount_programClauses_le (constant : Bool → Fin k) (input : σ → Fin k)
    (p : Program σ g) (wire : Fin g → Fin k) :
    literalCount (programClauses constant input p wire) ≤ 7 * g := by
  induction p with
  | nil => simp [programClauses, literalCount]
  | @snoc j p h ih =>
    rw [programClauses, literalCount_append, Nat.mul_succ]
    apply Nat.add_le_add (ih _)
    cases h <;> simp [gateClauses, literalCount_matchClauses]

end TranscriptCNF

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingSignedModes

/-!
# Signed witnesses for the fermionic modes

For a fixed derivative order, one witness selects creation or deletion and a mode.
Reading the choices in the order of the normally ordered recursion erases one mode from
the desired output (creation) or from the input (deletion). The integer weight records the
binomial coefficient and the signs of the interchanges. This gives an explicit signed
expansion of the finite operator matrices in Appendix A.

The proofs use the exterior-algebra basis and its creation and contraction operators from
Kirill Khoruzhii's Lemmata entry
[Crossing Decomposition for Subquadratic Noncommutative Circuits](https://github.com/ZIB-IOL/lemmata/blob/a2dd430f283febd755a6ee6932d0b0fdabfb330c/docs/crossing-decomposition/index.md),
licensed under [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Sign for moving the mode `k` past all earlier occupied modes. -/
def insertionSign (k : ℕ) (S : Finset ℕ) : ℤ := (-1) ^ (S.filter (· < k)).card

private theorem sign_sq (k : ℕ) (S : Finset ℕ) :
    insertionSign k S * insertionSign k S = 1 := by
  simp [insertionSign, ← mul_pow]

private theorem basis_insert_min (k : ℕ) (S : Finset ℕ) (h : ∀ j ∈ S, k < j) :
    Fock.basis ℤ (insert k S) = Fock.create ℤ k (Fock.basis ℤ S) := by
  rw [Fock.basis_eq_sorted_prod, Finset.sort_insert (· ≤ ·) (fun j hj => (h j hj).le)
    (fun hk => (h k hk).false), Fock.basis_eq_sorted_prod]
  rfl

/-- Creation on an unoccupied mode, with the explicit sign in the sorted basis. -/
theorem create_basis {k : ℕ} {S : Finset ℕ} (hk : k ∉ S) :
    Fock.create ℤ k (Fock.basis ℤ S) = insertionSign k S • Fock.basis ℤ (insert k S) := by
  induction S using Finset.induction_on_min with
  | empty => simp [insertionSign]
  | insert a S ha ih =>
    have haS : a ∉ S := fun h => (ha a h).false
    have hkS : k ∉ S := fun h => hk (Finset.mem_insert_of_mem h)
    have hka : k ≠ a := fun h => hk (h ▸ Finset.mem_insert_self a S)
    by_cases h : k < a
    · have hall : ∀ j ∈ insert a S, k < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact h
        · exact h.trans (ha j hj)
      have hf : (insert a S).filter (· < k) = ∅ := Finset.filter_eq_empty_iff.mpr
        (fun j hj => (hall j hj).not_gt)
      rw [basis_insert_min k _ hall]
      simp [insertionSign, hf]
    · have hak : a < k := by omega
      have hsmall : ∀ j ∈ insert k S, a < j := by
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hak
        · exact ha j hj
      rw [basis_insert_min a S ha, eq_neg_of_add_eq_zero_left (Fock.create_anticommute ℤ k a _),
        ih hkS, map_smul, Finset.insert_comm k a, basis_insert_min a _ hsmall]
      simp [insertionSign, Finset.filter_insert, hak, haS, pow_succ, neg_smul]

/-- Deletion on an occupied mode has the same sign as its inverse creation. -/
theorem contract_basis {k : ℕ} {S : Finset ℕ} (hk : k ∈ S) :
    Fock.contract ℤ k (Fock.basis ℤ S) =
      insertionSign k (S.erase k) • Fock.basis ℤ (S.erase k) := by
  have h := create_basis (k := k) (S := S.erase k) (Finset.notMem_erase _ _)
  rw [Finset.insert_erase hk] at h
  have hinv : Fock.basis ℤ S =
      insertionSign k (S.erase k) • Fock.create ℤ k (Fock.basis ℤ (S.erase k)) := by
    rw [h, smul_smul, sign_sq, one_smul]
  rw [hinv, map_smul, Fock.contract_create, Fock.contract_basis_of_not_mem ℤ
    (Finset.notMem_erase k S)]
  simp

private theorem repr_create (x : Fock ℤ) (k : ℕ) (I : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.create ℤ k x) I =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr x (I.erase k) else 0 := by
  let coord (J : Finset ℕ) := (Finsupp.lapply J).comp (Fock.basis ℤ).repr.toLinearMap
  let lhs := (coord I).comp (Fock.create ℤ k)
  let rhs : Fock ℤ →ₗ[ℤ] ℤ :=
    if k ∈ I then insertionSign k (I.erase k) • coord (I.erase k) else 0
  have hr (y : Fock ℤ) : rhs y =
      if k ∈ I then insertionSign k (I.erase k) * (Fock.basis ℤ).repr y (I.erase k) else 0 := by
    by_cases hi : k ∈ I <;> simp [rhs, coord, hi]
  have h : lhs = rhs := by
    apply (Fock.basis ℤ).ext
    intro J
    change (Fock.basis ℤ).repr (Fock.create ℤ k (Fock.basis ℤ J)) I = rhs _
    rw [hr]
    by_cases hk : k ∈ J
    · have hn : J ≠ I.erase k := fun h => Finset.notMem_erase k I (h ▸ hk)
      rw [Fock.create_basis_of_mem ℤ hk, Module.Basis.repr_self_apply]
      simp [hn]
    · by_cases he : insert k J = I
      · subst I
        rw [create_basis hk, map_smul]
        simp [Finset.erase_insert hk]
      · have hn (hI : k ∈ I) : J ≠ I.erase k := fun h => he (h ▸ Finset.insert_erase hI)
        rw [create_basis hk, map_smul]
        by_cases hi : k ∈ I <;>
          simp [he, hi, hn]
  exact (LinearMap.congr_fun h x).trans (hr x)

/-- A word of `n` choices. Each choice takes one mode among `L`, with one bit for deletion. -/
def ModePath (L : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => (Bool × Fin L) × ModePath L n

instance instFintypeModePath (L : ℕ) (n : ℕ) : Fintype (ModePath L n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype Unit)
  | succ n ih => exact inferInstanceAs (Fintype ((Bool × Fin L) × ModePath L n))

/-- Integer weight of a particular path through a list of creation/deletion fields. -/
def modeWeight {L : ℕ} : (s : List ((Fin L → ℤ) × (Fin L → ℤ))) →
    ModePath L s.length → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | a :: s, ((del, k), tail), I, J =>
    if del then
      if (k : ℕ) ∈ J then
        (-1 : ℤ) ^ s.length * a.2 k * insertionSign k (J.erase k) * modeWeight s tail I (J.erase k)
      else 0
    else
      if (k : ℕ) ∈ I then
        a.1 k * insertionSign k (I.erase k) * modeWeight s tail (I.erase k) J
      else 0

/-- The path sum equals the corresponding coefficient of the normally ordered operator. -/
theorem sum_modeWeight {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (I J : Finset ℕ) :
    (Fock.basis ℤ).repr (Fock.normalList ℤ (plainList ℤ L s) (Fock.basis ℤ J)) I =
      ∑ p : ModePath L s.length, modeWeight s p I J := by
  induction s generalizing I J with
  | nil =>
    change _ = ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp [plainList, Finsupp.single_apply]
  | cons a s ih =>
    change _ = ∑ p : (Bool × Fin L) × ModePath L s.length, _
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [plainList, List.map_cons, Fock.normalList_cons, List.length_map, createVector_finiteVector,
      contractVector_finiteVector, map_sum, map_add, map_smul, Finsupp.smul_apply,
      Finsupp.finsetSum_apply, Finsupp.add_apply, smul_eq_mul, repr_create]
    rw [add_comm, Finset.mul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ J
      · simp only [contract_basis h, map_smul, Finsupp.smul_apply, smul_eq_mul, modeWeight, h,
          ite_true, ← Finset.mul_sum, ← ih, plainList]
        ring
      · simp [Fock.contract_basis_of_not_mem ℤ h, modeWeight, h]
    · apply Finset.sum_congr rfl
      intro k _
      by_cases h : (k : ℕ) ∈ I
      · simp only [modeWeight, h, ite_true, Bool.false_eq_true, ite_false, ← Finset.mul_sum,
          ← ih, plainList]
        ring
      · simp [modeWeight, h]

/-- A pure derivative state gives the signed mode-path expansion of its matrix entry. -/
theorem matrix_single_paths {L : ℕ} (A I J : Index L) (c : ℤ) :
    matrix ℤ L (Pi.single A c) I J =
      c * ∑ p : ModePath L (sourceWord ℤ L A).length, modeWeight (sourceWord ℤ L A) p I.val J.val := by
  rw [matrix_single_eq_normalList, sum_modeWeight]

/-- The finite derivative field word with executable integer coefficient functions. -/
def derivativeWord {L : ℕ} (A : Index L) : List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  A.val.sort.map fun m =>
    ((fun k => positiveCoefficient m k), (fun k => negativeCoefficient m k))

/-- The guessed normal word uses at most one mode choice per available derivative. -/
theorem derivativeWord_length_le {L : ℕ} (A : Index L) : (derivativeWord A).length ≤ L := by
  simpa [derivativeWord] using Finset.card_le_card (Finset.mem_powerset.mp A.property)

/-- The number of possible mode paths, before the integer multiplicity witness. -/
theorem card_modePath (L n : ℕ) : Fintype.card (ModePath L n) = (2 * L) ^ n := by
  induction n with
  | zero => change Fintype.card Unit = _; simp
  | succ n ih =>
    change Fintype.card ((Bool × Fin L) × ModePath L n) = _
    simp [ih, pow_succ, mul_comm]

/-- A bound on each path separately. Every recursive factor is consumed exactly once. -/
theorem modeWeight_bound {L : ℕ} (s : List ((Fin L → ℤ) × (Fin L → ℤ))) (d : ℕ)
    (hs : ∀ a ∈ s, ∀ k : Fin L, (a.1 k).natAbs ≤ 2 ^ d ∧ (a.2 k).natAbs ≤ 2 ^ d)
    (p : ModePath L s.length) (I J : Finset ℕ) :
    (modeWeight s p I J).natAbs ≤ 2 ^ (d * s.length) := by
  induction s generalizing I J with
  | nil => by_cases h : J = I <;> simp [modeWeight, h]
  | cons a s ih =>
    obtain ⟨⟨del, k⟩, tail⟩ := p
    have htail := ih (fun b hb => hs b (List.mem_cons_of_mem _ hb)) tail
    have h := hs a List.mem_cons_self k
    cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_false, ite_true]
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.1 (htail (I.erase k) J)
      · simp
    · split_ifs with hk
      · simpa [insertionSign, Int.natAbs_mul, Int.natAbs_pow, List.length_cons,
          Nat.mul_succ, pow_add, Nat.mul_comm] using Nat.mul_le_mul h.2 (htail I (J.erase k))
      · simp

/-- The integral multiplicity on a pure mode path has at most a quadratic number of bits. -/
theorem derivativeWeight_bound {L : ℕ} (A : Index L) (p : ModePath L (derivativeWord A).length)
    (I J : Finset ℕ) : (modeWeight (derivativeWord A) p I J).natAbs ≤ 2 ^ (2 * L * L) := by
  apply (modeWeight_bound _ (2 * L) ?_ p I J).trans
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (derivativeWord_length_le A)))
  intro a ha k
  obtain ⟨m, hm, rfl⟩ := List.mem_map.mp ha
  have hmem : m ∈ A.val := (Finset.mem_sort _).mp hm
  have hmL := Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) hmem)
  have hkL := k.isLt
  simp only [positiveCoefficient, negativeCoefficient, Int.natAbs_natCast,
    Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one, one_pow, one_mul]
  exact ⟨(Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))⟩

/-- A single bounded binary guess replaces an integer weight by signs. -/
def signedGuess (z : ℤ) (guess : ℕ) : ℤ := if guess < z.natAbs then z.sign else 0

/-- Summing the accepting signed guesses recovers the exact integer multiplicity. -/
theorem sum_signedGuess {z : ℤ} {b : ℕ} (h : z.natAbs ≤ b) :
    ∑ x ∈ Finset.range b, signedGuess z x = z := by
  rw [← Finset.sum_subset (Finset.range_mono h)]
  · calc
      _ = ∑ _ ∈ Finset.range z.natAbs, z.sign := Finset.sum_congr rfl fun x hx =>
        ite_eq_left (Finset.mem_range.mp hx)
      _ = z := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm, Int.sign_mul_natAbs]
  · intro x _ hx
    simp [signedGuess, Finset.mem_range.mpr.mt hx]

/-- Every individual guess contributes a sign or zero. -/
theorem signedGuess_values (z : ℤ) (x : ℕ) :
    signedGuess z x = -1 ∨ signedGuess z x = 0 ∨ signedGuess z x = 1 := by
  unfold signedGuess
  split_ifs
  · rcases lt_trichotomy z 0 with h | h | h
    · exact Or.inl (Int.sign_eq_neg_one_of_neg h)
    · simp [h]
    · exact Or.inr (Or.inr (Int.sign_eq_one_of_pos h))
  · simp

/-- A signed-count formula with an explicit bit budget for the multiplicity witness. -/
theorem matrix_single_signed {L : ℕ} (A I J : Index L) :
    matrix ℤ L (Pi.single A 1) I J =
      ∑ p : ModePath L (derivativeWord A).length,
        ∑ x ∈ Finset.range (2 ^ (2 * L * L)), signedGuess (modeWeight (derivativeWord A) p I.val J.val) x := by
  rw [matrix_single_paths, one_mul]
  apply Finset.sum_congr rfl
  intro p _
  exact (sum_signedGuess (derivativeWeight_bound A p I.val J.val)).symm

end Crossing.Signed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFactorBudget

/-! # Polynomial resource bounds for the signed crossing queries

The finite mode checker is compiled with polynomial gate and witness bounds in
the cutoff and homogeneous-slice weight. Its wrapper translates the exposed
one-hot labels to occupation masks. A single polynomial in the wire alphabet
bounds every stage of the iterated crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

/-- The label and padding logic around a local mode checker preserves a uniform polynomial
bound on both the number of private choices and the number of Boolean gates. -/
theorem factorChecker_budget {q H E W gates guesses size : ℕ} (hw : W ≤ 2*H)
    (hg : gates ≤ (E+H+W+2)^100) (hu : guesses ≤ (E+H+W+2)^100)
    (hs : size ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3)) :
    guesses ≤ (q+H+E+2)^210 ∧ size ≤ (q+H+E+2)^210 := by
  let N := q+H+E+2
  have hN : 2 ≤ N := by dsimp [N]; omega
  have hbase : E+H+W+2 ≤ N^2 := by dsimp [N]; ring_nf; omega
  have h100 := Nat.pow_le_pow_left hbase 100
  rw [← pow_mul] at h100
  have a : gates ≤ N^200 := hg.trans h100
  have b : guesses ≤ N^200 := hu.trans h100
  have c : N ≤ N^200 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0<N by omega) (show 1≤200 by decide)
  have lead : W+3*(E+H)+guesses ≤ 6*N^200 := by dsimp [N] at c ⊢; dsimp [N] at b; omega
  have mul : 2*q+1 ≤ 2*N := by dsimp [N]; omega
  have tail : 2*(2*W+3) ≤ 8*N := by dsimp [N]; omega
  have top : N^200 ≤ N^201 := Nat.pow_le_pow_right (by omega) (by decide)
  have absorb : 21 ≤ N^9 := (show 21 ≤ 2^9 by decide).trans (Nat.pow_le_pow_left hN 9)
  refine ⟨b.trans (Nat.pow_le_pow_right (by omega) (by decide : 200 ≤ 210)), ?_⟩
  change size ≤ N^210
  calc
    _ ≤ gates + (W+3*(E+H)+guesses)*(2*q+1) + 2*(2*W+3) := hs
    _ ≤ N^200 + (6*N^200)*(2*N) + 8*N := by gcongr
    _ ≤ 21*N^201 := by
      have hN' := c.trans top
      have prod : (6*N^200)*(2*N) = 12*N^201 := by
        rw [pow_succ N 200]
        change (6*N^200)*(2*N) = (6*2)*(N^200*N)
        exact mul_mul_mul_comm 6 (N^200) 2 N
      rw [prod]
      omega
    _ ≤ N^9 * N^201 := Nat.mul_le_mul_right _ absorb
    _ = N^210 := (pow_add N 9 201).symm

/-- At any of the `D ≤ m` crossing stages, `q + H + E + 2` is at most `(q+2)^2`.
Consequently a bound from the local checker applies with the same polynomial in `q`
to every stage, every orientation, and both sides. -/
theorem factorChecker_stage_budget {q H E D m s : ℕ}
    (hD : D ≤ m) (hm : m ≤ q) (hH : 2*H ≤ q) (hE : E ≤ D*H)
    (h : s ≤ (q+H+E+2)^210) : s ≤ (q+2)^420 := by
  have hE' : E ≤ q^2 := by
    rw [pow_two]
    exact hE.trans (Nat.mul_le_mul (hD.trans hm) (by omega))
  have hb : q+H+E+2 ≤ (q+2)^2 := by ring_nf; omega
  calc
    _ ≤ (q+H+E+2)^210 := h
    _ ≤ ((q+2)^2)^210 := Nat.pow_le_pow_left hb 210
    _ = (q+2)^(2*210) := (pow_mul (q+2) 2 210).symm
    _ = (q+2)^420 := congrArg (fun t : ℕ => (q+2)^t) (by decide : 2*210=420)

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransferRate

/-!
# Quantitative transfer through projections and padding

Section 12 selects a source length fitting into every sufficiently large matrix order.
Both the reduction dimension and the cost of degree extraction are polynomial. The
lemma below absorbs these losses into a smaller absolute constant in the exponent.
It also allows polynomial dependence on the candidate size, as needed for
determinantal complexity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

/-- The quantitative lower bound of Theorem 1.1, with base-two logarithms. -/
noncomputable def rate (c : ℝ) (n : ℕ) : ℝ :=
  (2 : ℝ) ^ (c * (Real.logb 2 n) ^ (5 / 4 : ℝ))

/-- Every fixed positive rate eventually strictly dominates every fixed polynomial power. -/
theorem eventually_pow_lt_rate {c : ℝ} (hc : 0 < c) (d : ℕ) :
    ∃ N : ℕ, ∀ n : ℕ, n ≥ N → (n : ℝ) ^ d < rate c n := by
  have grows : Filter.Tendsto (fun n : ℕ => (Real.logb 2 n) ^ (1 / 4 : ℝ))
      Filter.atTop Filter.atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 (grows.eventually (Filter.eventually_gt_atTop ((d : ℝ) / c)))
  refine ⟨max M 2, ?_⟩
  intro n hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2)
    ((le_max_right M 2).trans hn))
  have hx := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn'
  have hroot := (div_lt_iff₀ hc).mp (hM n ((le_max_left M 2).trans hn))
  have exp_lt : (d : ℝ) * Real.logb 2 n < c * (Real.logb 2 n) ^ (5 / 4 : ℝ) := by
    rw [show (5 / 4 : ℝ) = 1 / 4 + 1 by norm_num, Real.rpow_add_one hx.ne']
    linarith only [mul_lt_mul_of_pos_right hroot hx]
  calc
    (n : ℝ) ^ d = (2 : ℝ) ^ ((d : ℝ) * Real.logb 2 n) := by
      rw [mul_comm, Real.rpow_mul_natCast (by norm_num),
        Real.rpow_logb (by norm_num) (by norm_num) (by linarith)]
    _ < rate c n := Real.rpow_lt_rpow_of_exponent_lt (by norm_num) exp_lt

private theorem one_le_rate {c : ℝ} (hc : 0 ≤ c) {n : ℕ} (hn : 1 ≤ n) : 1 ≤ rate c n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.one_le_rpow (by norm_num) (mul_nonneg hc (Real.rpow_nonneg hx _))

private theorem rate_add (a b : ℝ) (n : ℕ) : rate (a + b) n = rate a n * rate b n := by
  simp only [rate, add_mul, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]

private theorem rate_pow {c : ℝ} {n : ℕ} (f : ℕ) : rate c n ^ f = rate (c * f) n := by
  unfold rate
  rw [← Real.rpow_mul_natCast (by norm_num)]
  ring_nf

private theorem rate_mono_coeff {a b : ℝ} (hab : a ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    rate a n ≤ rate b n := by
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_right hab (Real.rpow_nonneg hx _))

/-- For any polynomial reindexing bound, all sufficiently large target orders admit a
fitting source order, with the target order also polynomially bounded in the source. -/
theorem exists_fitting_order (A b n₀ : ℕ) :
    ∃ N₀, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2, A * (n + 1) ^ b ≤ N ∧ N ≤ n ^ (2 * (b + 1) + 1) := by
  let length (n : ℕ) := (A + 1) * (n + 1) ^ (b + 1)
  have growth (n : ℕ) : n < length n := by
    refine (Nat.lt_succ_self n).trans_le ?_
    exact (Nat.le_self_pow (Nat.succ_ne_zero b) _).trans
      (Nat.le_mul_of_pos_left _ (Nat.succ_pos A))
  let H := max (max n₀ 2) (A + 1)
  refine ⟨length H, ?_⟩
  intro N hN
  have hHN := (growth H).le.trans hN
  let n := Nat.findGreatest (fun j => length j ≤ N) N
  have hn : H ≤ n := Nat.le_findGreatest hHN hN
  have fits : length n ≤ N := Nat.findGreatest_spec (P := fun j => length j ≤ N) hHN hN
  have succ_large : N < length (n + 1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => length j ≤ N)
      (Nat.lt_succ_self n) ((growth n).trans_le fits))
  have hn2 : max n₀ 2 ≤ n := (le_max_left _ _).trans hn
  have ha : A + 1 ≤ n := (le_max_right _ _).trans hn
  refine ⟨n, hn2, ?_, ?_⟩
  · exact (Nat.mul_le_mul (Nat.le_succ A)
      (Nat.pow_le_pow_right (Nat.succ_pos _) (Nat.le_succ b))).trans fits
  · have htwo : 2 ≤ n := (le_max_right n₀ 2).trans hn2
    have hsq : n + 1 + 1 ≤ n ^ 2 := by nlinarith [Nat.mul_le_mul htwo htwo]
    calc
      N ≤ length (n + 1) := succ_large.le
      _ ≤ n * (n ^ 2) ^ (b + 1) := Nat.mul_le_mul ha (Nat.pow_le_pow_left hsq _)
      _ = n ^ (2 * (b + 1) + 1) := by rw [pow_succ n (2 * (b + 1)), pow_mul, mul_comm]

/-- Reindexing through a fixed power rescales the coefficient by its exact five-fourths power. -/
theorem rate_reindex {c : ℝ} (hc : 0 ≤ c) {n N k : ℕ}
    (hn : 1 ≤ n) (hN : 1 ≤ N) (hk : 0 < k) (h : N ≤ n ^ k) :
    rate (c / (k : ℝ) ^ (5 / 4 : ℝ)) N ≤ rate c n := by
  have hkr : (0 : ℝ) < k := by exact_mod_cast hk
  have hx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ N by exact_mod_cast hN)
  have hy := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  have hlog : Real.logb 2 N ≤ (k : ℝ) * Real.logb 2 n := by
    rw [← Real.logb_pow]
    apply Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast Nat.zero_lt_of_lt hN)
    exact_mod_cast h
  have hp := Real.rpow_le_rpow hx hlog (by norm_num : (0 : ℝ) ≤ 5 / 4)
  rw [Real.mul_rpow hkr.le hy] at hp
  have hd := Real.rpow_pos_of_pos hkr (5 / 4 : ℝ)
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  calc
    c / (k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 N) ^ (5 / 4 : ℝ)
        ≤ c / (k : ℝ) ^ (5 / 4 : ℝ) * ((k : ℝ) ^ (5 / 4 : ℝ) * (Real.logb 2 n) ^ (5 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left hp (div_nonneg hc hd.le)
    _ = _ := by field_simp

/-- A polynomial overhead in dimension and candidate size preserves a positive
rate coefficient. This form applies to the simulation of affine determinants. -/
theorem absorb_polynomial_cost {a : ℝ} (ha : 0 < a) (f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ D e : ℕ, ∃ M : ℕ, ∀ N ≥ M, ∀ s : ℕ,
      rate a N ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let c' := (a / 2) / (f + 1 : ℝ)
  have hc' : 0 < c' := div_pos (by linarith) (by positivity)
  refine ⟨c', hc', ?_⟩
  intro D e
  obtain ⟨M, hM⟩ := eventually_pow_lt_rate (show 0 < a / 2 by linarith) (1 + 2 * e + f)
  refine ⟨max M (max D 2), ?_⟩
  intro N hN s hs
  have hM' := (le_max_left M (max D 2)).trans hN
  have hD := ((le_max_left D 2).trans (le_max_right M (max D 2))).trans hN
  have htwo := ((le_max_right D 2).trans (le_max_right M (max D 2))).trans hN
  by_contra! small
  have hrate := one_le_rate hc'.le (show 1 ≤ N by omega)
  have hNreal : (2 : ℝ) ≤ N := by exact_mod_cast htwo
  have hDreal : (D : ℝ) ≤ N := by exact_mod_cast hD
  have hsize : (s : ℝ) + 1 ≤ (N : ℝ) * rate c' N := by nlinarith
  have hsquare : (N : ℝ) + 1 ≤ (N : ℝ) ^ 2 := by nlinarith
  have hf : c' * f ≤ a / 2 := by
    have hpos : (0 : ℝ) < f + 1 := by positivity
    dsimp only [c']
    calc
      (a / 2) / (f + 1) * f ≤ (a / 2) / (f + 1) * (f + 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hc'.le
      _ = a / 2 := div_mul_cancel₀ _ hpos.ne'
  have hf' : rate c' N ^ f ≤ rate (a / 2) N := by
    rw [rate_pow]
    exact rate_mono_coeff hf (by omega)
  have bound := hs
  push_cast at bound
  have cost :
      (D : ℝ) * ((N : ℝ) + 1) ^ e * ((s : ℝ) + 1) ^ f
        ≤ (N : ℝ) ^ (1 + 2 * e + f) * rate c' N ^ f := by
    calc
      _ ≤ (N : ℝ) * ((N : ℝ) ^ 2) ^ e * ((N : ℝ) * rate c' N) ^ f := by
        gcongr
      _ = _ := by rw [pow_add, pow_add, pow_one, pow_mul, mul_pow]; ring
  have final_lt := mul_lt_mul_of_pos_right (hM N hM') (show 0 < rate c' N ^ f by positivity)
  have : rate a N < rate a N := calc
    rate a N ≤ _ := bound.trans cost
    _ < _ := final_lt
    _ ≤ rate (a / 2) N * rate (a / 2) N := by
      apply mul_le_mul_of_nonneg_left hf'
      exact (one_le_rate (by linarith : 0 ≤ a / 2) (show 1 ≤ N by omega)).trans' (by norm_num)
    _ = rate a N := by rw [← rate_add]; congr 1; ring
  exact (lt_irrefl _ this)
/-- A polynomial reindexing and polynomial costs in both the target dimension and its
candidate size preserve the paper's quantitative lower bound. The new positive constant
is fixed before the input threshold, so it is uniform across characteristics whenever
the reduction bounds and the original constant are uniform. -/
theorem quantitative_all_orders {c : ℝ} (hc : 0 < c) (A b D e f : ℕ) :
    ∃ c' : ℝ, 0 < c' ∧ ∀ n₀ : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀, ∃ n ≥ max n₀ 2,
      A * (n + 1) ^ b ≤ N ∧ ∀ s : ℕ,
        rate c n ≤ (D * (N + 1) ^ e * (s + 1) ^ f : ℕ) → rate c' N ≤ s := by
  let k := 2 * (b + 1) + 1
  let a := c / (k : ℝ) ^ (5 / 4 : ℝ)
  have hk : 0 < k := Nat.succ_pos _
  have ha : 0 < a := div_pos hc (Real.rpow_pos_of_pos (by exact_mod_cast hk) _)
  obtain ⟨c', hc', hcost⟩ := absorb_polynomial_cost ha f
  refine ⟨c', hc', ?_⟩
  intro n₀
  obtain ⟨L, hL⟩ := exists_fitting_order A b n₀
  obtain ⟨M, hM⟩ := hcost D e
  refine ⟨max L (max M 1), ?_⟩
  intro N hN
  have hL' := (le_max_left L (max M 1)).trans hN
  have hM' := ((le_max_left M 1).trans (le_max_right L (max M 1))).trans hN
  have hN' := ((le_max_right M 1).trans (le_max_right L (max M 1))).trans hN
  obtain ⟨n, hn, fits, hdim⟩ := hL N hL'
  have hcomp : rate a N ≤ rate c n := rate_reindex hc.le (by omega) hN' hk hdim
  exact ⟨n, hn, fits, fun s hs => hM N hM' s (hcomp.trans hs)⟩

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAPassImage

/-! # Prefix images of the cache of conditional label means -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open scoped BigOperators

/-- Directory address and the two incident contributions for each bin ordinal. -/
structure PassBins where
  /-- Address of the current total in the shared cache. -/
  addr : ℕ → ℕ
  /-- Contribution to remove from the current total on committing a label. -/
  before : ℕ → ℕ
  /-- Contribution to add after committing the label. -/
  after : ℕ → ℕ

/-- Committing the first bins replaces their old incident contributions by the new ones. -/
def PassBins.image (b : PassBins) (m : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => m
  | i+1 => Function.update (b.image m i) (b.addr i)
      (b.image m i (b.addr i) - b.before i + b.after i)

/-- A bin pass leaves each address outside the visited prefix intact. -/
theorem PassBins.image_off (b : PassBins) (m : ℕ → ℕ) (i a : ℕ)
    (outside : ∀ j < i, a ≠ b.addr j) : b.image m i a = m a := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [PassBins.image, Function.update_of_ne (outside i (Nat.lt_succ_self _))]
    exact ih fun j hj => outside j (Nat.lt_succ_of_lt hj)

/-- On a directory of distinct addresses, every visited cache word has its new total. -/
theorem PassBins.image_at (b : PassBins) (m : ℕ → ℕ) (i j : ℕ) (hj : j < i)
    (distinct : ∀ x < i, ∀ y < i, b.addr x = b.addr y → x = y) :
    b.image m i (b.addr j) = m (b.addr j) - b.before j + b.after j := by
  induction i with
  | zero => omega
  | succ i ih =>
    by_cases h : j = i
    · subst j
      rw [PassBins.image, Function.update_self, b.image_off m i (b.addr i)]
      intro k hk eq
      have := distinct i (by omega) k (by omega) eq
      omega
    · have ne : b.addr j ≠ b.addr i := fun he => h (distinct j hj i (by omega) he)
      rw [PassBins.image, Function.update_of_ne ne]
      exact ih (by omega) fun x hx y hy => distinct x (by omega) y (by omega)

/-- Sum of cached mean times the trial's new incident contribution on the visited prefix. -/
def PassBins.score (b : PassBins) (m : ℕ → ℕ) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, m (b.addr j) * b.after j

/-- One new score term is added by advancing the bin ordinal. -/
theorem PassBins.score_succ (b : PassBins) (m : ℕ → ℕ) (i : ℕ) :
    b.score m (i+1) = b.score m i + m (b.addr i) * b.after i := by
  simp [score, Finset.sum_range_succ]

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedDigits

/-! # Inserting the fixed row symbol in a product-alphabet address

A row cursor traverses the other coordinates in little-endian order. One division
and one remainder split that address at the chosen grouping coordinate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.Owned

/-- Insert a digit at the place with weight `place`, retaining both parts of the old address. -/
def insertDigit (radix place digit tail : ℕ) : ℕ :=
  tail % place + place * (digit + radix * (tail / place))

private theorem consRank {r n : ℕ} (x : Fin r) (f : Fin n → Fin r) :
    (finFunctionFinEquiv (Fin.cons x f) : ℕ) = x.val + r * (finFunctionFinEquiv f : ℕ) := by
  rw [finFunctionFinEquiv_apply, Fin.sum_univ_succ, finFunctionFinEquiv_apply, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_zero, Fin.val_succ, pow_zero, mul_one, pow_succ']
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem insertDigit_step {r : ℕ} (x : Fin r) (place digit tail : ℕ) :
    insertDigit r (r * place) digit (x.val + r * tail) =
      x.val + r * insertDigit r place digit tail := by
  have hx := x.isLt
  have hr : 0 < r := Nat.zero_lt_of_lt hx
  have hm : (x.val + r * tail) % r = x.val := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]
  have hd : (x.val + r * tail) / r = tail := by
    rw [Nat.add_mul_div_left _ _ hr, Nat.div_eq_of_lt hx, Nat.zero_add]
  unfold insertDigit
  rw [Nat.mod_mul, hm, hd, ← Nat.div_div_eq_div_mul, hd]
  ring

/-- The ordinary word-arithmetic formula is the exact `finFunctionFinEquiv` code
of the full tuple with its specified coordinate inserted. -/
theorem rank_insertNth {r n : ℕ} (i : Fin (n+1)) (digit : Fin r) (tail : Fin n → Fin r) :
    (finFunctionFinEquiv (i.insertNth (α := fun _ => Fin r) digit tail) : ℕ) =
      insertDigit r (r^i.val) digit.val (finFunctionFinEquiv tail).val := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := Fin.ext (by have := i.isLt; omega)
    rw [Fin.insertNth_zero', consRank]
    simp [insertDigit, Nat.mod_one]
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      rw [Fin.insertNth_zero', consRank]
      simp [insertDigit, Nat.mod_one]
    | succ i =>
      rw [← Fin.cons_self_tail tail, Fin.insertNth_succ_cons, consRank, ih, consRank,
        Fin.val_succ, pow_succ', insertDigit_step]

end Cube.Physical.Owned

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometrySiteOrder

/-! # Stable site order of padded public geometry records

The native sorting key consists of the physical site and the original row
ordinal. Consequently it keeps all records of one site in their original
order, even when several records carry identical payloads.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteOrder

open scoped Classical

private def score {s M : ℕ} (tag : Fin M → Fin s) (i : Fin M) :=
  (tag i).val*(2*M) + i.val

private def bucket {s M : ℕ} (tag : Fin M → Fin s) (site : Fin s) :=
  (List.finRange M).filter fun i => decide (tag i = site)

private theorem higher_score {s M : ℕ} {tag : Fin M → Fin s} {i j : Fin M} (h : tag i < tag j) :
    score tag i < score tag j := by
  have hi := i.isLt
  calc
    score tag i < ((tag i).val+1)*(2*M) := by unfold score; rw [Nat.add_mul]; omega
    _ ≤ (tag j).val*(2*M) := Nat.mul_le_mul_right _ h
    _ ≤ score tag j := Nat.le_add_right _ _

private theorem score_injective {s M : ℕ} (tag : Fin M → Fin s) : Function.Injective (score tag) := by
  intro i j he
  have hi : i.val < 2*M := by have := i.isLt; omega
  have hj : j.val < 2*M := by have := j.isLt; omega
  apply Fin.ext
  simpa [score,Nat.add_mod,Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] using congrArg (· % (2*M)) he

private theorem bucket_sorted {s M : ℕ} (tag : Fin M → Fin s) :
    ((List.finRange s).flatMap (bucket tag)).Pairwise (fun i j => score tag i < score tag j) := by
  apply List.pairwise_flatMap.mpr
  constructor
  · intro site _
    apply ((List.pairwise_lt_finRange M).filter _).imp_of_mem
    intro i j hi hj h
    have hi' : tag i = site := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = site := by simpa [bucket] using (List.mem_filter.mp hj).2
    simp only [score,hi',hj',Nat.add_lt_add_iff_left]
    exact h
  · apply (List.pairwise_lt_finRange s).imp
    intro a b hab i hi j hj
    have hi' : tag i = a := by simpa [bucket] using (List.mem_filter.mp hi).2
    have hj' : tag j = b := by simpa [bucket] using (List.mem_filter.mp hj).2
    exact higher_score (hi' ▸ hj' ▸ hab)

/-- A genuine sorting permutation with the physical radix key enumerates
the same row IDs as the site-by-site stable grouping. -/
theorem sorted_ordinals {s M : ℕ} (tag : Fin M → Fin s) (π : Equiv.Perm (Fin M))
    (sorted : Monotone fun i => 2*(tag (π i)).val*M+(π i).val) :
    List.ofFn π = (List.finRange s).flatMap (fun t => (List.finRange M).filter fun i => decide (tag i = t)) := by
  let out := (List.finRange s).flatMap (bucket tag)
  have hstrict := bucket_sorted tag
  have hp : (List.ofFn π).Perm out := by
    apply (List.perm_ext_iff_of_nodup ?_ ?_).mpr
    · intro i
      have hin : i ∈ List.ofFn π := List.mem_ofFn.mpr ⟨π.symm i,π.apply_symm_apply i⟩
      have hout : i ∈ out := List.mem_flatMap.mpr ⟨tag i,List.mem_finRange _,by simp [bucket]⟩
      exact iff_of_true hin hout
    · rw [List.ofFn_eq_map]
      exact (List.nodup_finRange _).map π.injective
    · exact hstrict.imp (fun h he => by subst he; exact (lt_irrefl _ h))
  apply hp.eq_of_pairwise (le := fun i j => score tag i ≤ score tag j)
  · intro i j _ _ h₁ h₂
    exact score_injective tag (le_antisymm h₁ h₂)
  · apply List.pairwise_ofFn.mpr
    intro i j h
    simpa only [score,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using sorted h.le
  · exact hstrict.imp le_of_lt

/-- Carry any payload through the stable index sort, without needing it to be
comparable or injective. -/
theorem sorted_payloads {X : Type*} {s M : ℕ} (site : X → Fin s) (data : Fin M → X)
    (π : Equiv.Perm (Fin M)) (sorted : Monotone fun i => 2*(site (data (π i))).val*M+(π i).val) :
    List.ofFn (fun i => data (π i)) =
      (List.finRange s).flatMap fun t => (List.ofFn data).filter fun x => decide (site x = t) := by
  have h := congrArg (List.map data) (sorted_ordinals (fun i => site (data i)) π sorted)
  simpa only [List.map_ofFn,List.map_flatMap,List.ofFn_eq_map,List.filter_map,List.map_map,Function.comp_def] using h

end CellPacketGeometry.SiteOrder

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRemainingRequest

/-! # Dependent continuation after a verified prefix

An issued execution takes a boot followed by its dependent time receipt.
Naming the type after these arguments allows an application to retain the
remaining native requests without expanding their dependent telescope.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

universe ua ub uc

/-- Remaining requests after supplying the actual boot and its charged time. -/
def remainingRequest {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (_request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) : Sort uc := C a b

/-- Supply a verified input and its receipt, keeping the remaining
dependent requests grouped in the result type. -/
def supplyReceipt {A : Sort ua} {B : A → Sort ub} {C : (a : A) → B a → Sort uc}
    (request : (a : A) → (b : B a) → C a b) (a : A) (b : B a) :
    remainingRequest request a b := request a b

end Diagonal

end BorderVNP
end Computability
end OAI

end
