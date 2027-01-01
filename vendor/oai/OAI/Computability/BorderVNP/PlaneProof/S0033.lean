module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import OAI.Computability.VPVNP.PolynomialBounds
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0000
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.Data.List.GetD
public import Mathlib.Algebra.Polynomial.AlgebraMap

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingMaskCounter

/-!
# Counting the occupied fermion modes in Boolean circuits

Each layer reads one occupancy bit. A one-hot counter either stays in place or shifts by a
fixed nonnegative weight. This computes the doubled energy used in the shift test and the
occupation parities used in the signs, with one circuit for all possible occupation masks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.MaskCounter

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- The occupancy bits for a Fock space matrix index. -/
def mask {L : ℕ} (A : Index L) (i : Fin L) : Bool := decide (i.val ∈ A.val)

/-- The natural-number total of the weights at the set occupancy bits. -/
def total {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) : ℕ := ∑ i, if x i then w i else 0

private abbrev Ports (L B : ℕ) := Fin L ⊕ Fin (B+1)

private def partialTotal {L : ℕ} (w : Fin L → ℕ) (x : Fin L → Bool) (t : ℕ) :=
  ∑ i ∈ Finset.range t, if h : i < L then if x ⟨i,h⟩ then w ⟨i,h⟩ else 0 else 0

private def initial {L B : ℕ} : Ports L B → Expr (Fin L)
  | .inl i => .input i
  | .inr j => .const (decide (0 = j.val))

private def layer {L B : ℕ} (w : Fin L → ℕ) (t : ℕ) : Ports L B → Expr (Ports L B)
  | .inl i => .input (.inl i)
  | .inr j =>
    if h : t < L then
      let a := w ⟨t,h⟩
      let prev := if a ≤ j.val then .input (.inr ⟨j.val-a, by omega⟩) else .const false
      Expr.mux (.input (.inl ⟨t,h⟩)) prev (.input (.inr j))
    else .input (.inr j)

private noncomputable def scan {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) : Frame (Fin L) (Ports L B) :=
  ((Frame.initial id).step initial).steps (layer w) t

private theorem scan_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (t : ℕ) (x : Fin L → Bool) :
    (∀ i, (scan B w t).eval x (.inl i) = x i) ∧
    ∀ j, (scan B w t).eval x (.inr j) = decide (partialTotal w x t = j.val) := by
  induction t with
  | zero =>
    constructor
    · intro i; simp [scan, initial, Expr.eval]
    · intro j; simp [scan, partialTotal, initial, Expr.eval]; rfl
  | succ t ih =>
    have hs : scan B w (t+1) = (scan B w t).step (layer w t) := rfl
    constructor
    · intro i
      simpa [hs, layer, Expr.eval] using ih.1 i
    · intro j
      rw [hs, Frame.step_eval]
      have hp : partialTotal w x (t+1) = partialTotal w x t +
        (if h : t < L then if x ⟨t,h⟩ then w ⟨t,h⟩ else 0 else 0) := Finset.sum_range_succ _ _
      rw [hp]
      by_cases ht : t < L
      · cases hx : x ⟨t,ht⟩ <;> simp [layer, ht, hx, Expr.eval, ih.1, ih.2]
        split_ifs with h <;> simp only [Expr.eval, ih.2] <;> apply Bool.eq_iff_iff.mpr <;> simp <;> omega
      · simp [layer, ht, Expr.eval, ih.2]

/-- One-hot weighted sum up to a specified output bound. -/
noncomputable def counters {L : ℕ} (B : ℕ) (w : Fin L → ℕ) : Frame (Fin L) (Fin (B+1)) :=
  (scan B w L).select Sum.inr

/-- Every output tests the claimed value of the weighted sum. -/
theorem counters_eval {L : ℕ} (B : ℕ) (w : Fin L → ℕ) (x : Fin L → Bool) (j : Fin (B+1)) :
    (counters B w).eval x j = decide (total w x = j.val) := by
  rw [counters, Frame.select_eval, (scan_eval B w L x).2]
  exact congrArg (fun v => decide (v = j.val)) (Finset.sum_fin_eq_sum_range (fun i => if x i then w i else 0)).symm

/-- Polynomial gate bound for a scan. -/
theorem counters_size {L : ℕ} (B : ℕ) (w : Fin L → ℕ) :
    (counters B w).size ≤ (L+B+1) + L*((L+B+1)*8) := by
  let first : Frame (Fin L) (Ports L B) := (Frame.initial id).step initial
  have hi : first.size ≤ L+B+1 := by
    have h := Frame.step_size_le (Frame.initial id) (initial (L := L) (B := B)) 1
      (by rintro (i|i) <;> rfl)
    simpa [first, Ports, Nat.add_assoc] using h
  have hs := Frame.steps_size_le first (layer w) L 8 (by
    intro t ht p
    cases p with
    | inl i => change 1 ≤ 8; decide
    | inr j =>
      by_cases hj : w ⟨t,ht⟩ ≤ j.val <;> simp [layer, ht, hj, Expr.mux, Expr.size])
  simp only [Ports, Fintype.card_sum, Fintype.card_fin, ← Nat.add_assoc] at hs
  exact hs.trans (Nat.add_le_add_right hi _)

/-- The weighted counter computes a sum over the actual occupied modes. -/
theorem total_index {L : ℕ} (w : ℕ → ℕ) (A : Index L) :
    total (fun i : Fin L => w i) (mask A) = ∑ i ∈ A.val, w i := by
  rw [total, Finset.sum_fin_eq_sum_range]
  have he : A.val = (Finset.range L).filter (· ∈ A.val) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => ⟨Finset.mem_range.mp ((Finset.mem_powerset.mp A.property) h), h⟩, And.right⟩
  conv_rhs => rw [he, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i hi
  simp [Finset.mem_range.mp hi, mask]

/-- The one-hot doubled-energy circuit for a mask of `L` modes. -/
noncomputable def energy (L : ℕ) : Frame (Fin L) (Fin (L*(2*L+1)+1)) :=
  counters _ fun i => 2*i.val+1

/-- The natural-valued energy used by the integral field modes. -/
theorem energy_eval {L : ℕ} (A : Index L) (j : Fin (L*(2*L+1)+1)) :
    (energy L).eval (mask A) j = decide (doubledEnergy A.val = j.val) := by
  rw [energy, counters_eval, total_index (fun i => 2*i+1)]
  rfl

/-- Parity of the selected occupied modes, used for insertion and deletion signs. -/
noncomputable def parity {L : ℕ} (pick : Fin L → Bool) : Frame (Fin L) Unit :=
  (counters L (fun i => (pick i).toNat)).step (fun _ =>
    Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))

/-- The selected population fits in the `L + 1` counter cells. -/
private theorem population_bound {L : ℕ} (pick x : Fin L → Bool) :
    total (fun i => (pick i).toNat) x ≤ L := by
  have h : ∀ i : Fin L, (if x i then (pick i).toNat else 0) ≤ 1 := fun i => by cases x i <;> cases pick i <;> decide
  calc
    _ ≤ ∑ _ : Fin L, 1 := Finset.sum_le_sum fun i _ => h i
    _ = _ := by simp

/-- The parity circuit outputs the oddness of the selected population. -/
theorem parity_eval {L : ℕ} (pick x : Fin L → Bool) :
    (parity pick).eval x () = decide (total (fun i => (pick i).toNat) x % 2 = 1) := by
  apply Bool.eq_iff_iff.mpr
  simp only [parity, Frame.step_eval, Expr.eval_disjoin_true, List.mem_map, Finset.mem_toList,
    Finset.mem_univ, true_and, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨j,rfl⟩, hj⟩
    split_ifs at hj with h
    · rw [Expr.eval, counters_eval, decide_eq_true_eq] at hj
      rw [hj, h]
    · contradiction
  · intro h
    let j : Fin (L+1) := ⟨_, Nat.lt_succ_of_le (population_bound pick x)⟩
    refine ⟨_, ⟨j,rfl⟩, ?_⟩
    rw [ite_eq_left (show j.val % 2 = 1 from h), Expr.eval, counters_eval]
    simp [j]

/-- Oddness of an arbitrary predicate restricted to the actual source state. -/
theorem parity_eval_index {L : ℕ} (pick : ℕ → Bool) (A : Index L) :
    (parity (fun i : Fin L => pick i)).eval (mask A) () =
      decide ((A.val.filter (fun i => pick i)).card % 2 = 1) := by
  rw [parity_eval, total_index (fun i => (pick i).toNat), Finset.card_filter]
  congr 3
  apply Finset.sum_congr rfl
  intro i _
  cases pick i <;> rfl

/-- Polynomial gate bound for all parity tests. -/
theorem parity_size {L : ℕ} (pick : Fin L → Bool) :
    (parity pick).size ≤ (L+L+1) + L*((L+L+1)*8) + (L+1)*2+1 := by
  have hs := Frame.step_size_le (counters L (fun i => (pick i).toNat)) (ρ := Unit)
    (fun _ => Expr.disjoin (Finset.univ.toList.map fun j : Fin (L+1) => if j.val % 2 = 1 then .input j else .const false))
    ((L+1)*2+1) (by
      intro _
      apply (Expr.size_disjoin_le _ 1 ?_).trans
      · simp
      · intro e he
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp he
        split_ifs <;> rfl)
  simp only [Fintype.card_unit, one_mul] at hs
  exact hs.trans (by have := counters_size L (fun i => (pick i).toNat); omega)

end Crossing.Signed.MaskCounter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingPaddedModes

/-!
# Fixed-width witnesses for a variable derivative word

The order mask is input to the verifier. One fixed-width packet is reserved for every
possible derivative order. Inactive orders admit just the all-zero packet. This padding
allows a single Boolean circuit to evaluate any word while counting each witness once.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.Padded

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open scoped BigOperators

/-- Number of bits reserved for each of the mode and multiplicity guesses. -/
abbrev width (L : ℕ) := 2 * L + 1

/-- One mode guess, deletion bit, and multiplicity guess. -/
abbrev Packet (L : ℕ) := Bool × Fin (2 ^ width L) × Fin (2 ^ width L)

/-- Unique legal padding for an unused derivative order. -/
def padding (L : ℕ) : Packet L := (false, 0, 0)

/-- Select a creation or a deletion coefficient in either the Pascal word or the derivative word. -/
def coefficient (dual del : Bool) (m k : ℕ) : ℤ :=
  if dual then (if del then 0 else pascalCoefficient m k)
  else (if del then negativeCoefficient m k else positiveCoefficient m k)

/-- Each local coefficient fits in the prescribed multiplicity width. -/
theorem coefficient_le {L m k : ℕ} (dual del : Bool) (hm : m < L) (hk : k < L) :
    (coefficient dual del m k).natAbs ≤ 2 ^ width L := by
  have hc (a b : ℕ) (ha : a ≤ width L) : a.choose b ≤ 2 ^ width L :=
    (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) ha)
  cases dual <;> cases del <;>
    simp only [coefficient, Bool.false_eq_true, ite_true, ite_false, pascalCoefficient, negativeCoefficient,
      positiveCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
      Int.natAbs_natCast, one_pow, one_mul, Int.natAbs_zero, Nat.zero_le]
  all_goals apply hc; unfold width; omega

/-- A packet updates the appropriate endpoint by erasing its mode if the order is active. -/
def next {L : ℕ} (active : Bool) (g : Packet L) (I J : Finset ℕ) : Finset ℕ × Finset ℕ :=
  if active then
    if g.1 then (I, J.erase g.2.1.val) else (I.erase g.2.1.val, J)
  else (I, J)

/-- Local signed acceptance of a packet, including exterior and normal-ordering signs. -/
def localWeight {L : ℕ} (dual active : Bool) (m remaining : ℕ)
    (g : Packet L) (I J : Finset ℕ) : ℤ :=
  if active then
    let k := g.2.1.val
    let S := if g.1 then J else I
    if k < L ∧ k ∈ S then
      (if g.1 then (-1 : ℤ) ^ remaining else 1) * insertionSign k (S.erase k) *
        signedGuess (coefficient dual g.1 m k) g.2.2.val
    else 0
  else if g = padding L then 1 else 0

private theorem truncate {L M : ℕ} (h : L ≤ M) (f : ℕ → ℤ) :
    (∑ k : Fin M, if k.val < L then f k.val else 0) = ∑ k : Fin L, f k.val := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.sum_univ_add]
  simp [Fin.natAdd, Fin.castAdd]

private theorem sum_packet {L m : ℕ} (hm : m < L) (dual : Bool) (remaining : ℕ) (I J : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℤ) :
    (∑ g : Packet L, localWeight dual true m remaining g I J *
      f (next true g I J).1 (next true g I J).2) =
    ∑ dk : Bool × Fin L,
      if dk.1 then
        (if dk.2.val ∈ J then (-1 : ℤ)^remaining * coefficient dual true m dk.2.val *
          insertionSign dk.2.val (J.erase dk.2.val) * f I (J.erase dk.2.val) else 0)
      else
        (if dk.2.val ∈ I then coefficient dual false m dk.2.val * insertionSign dk.2.val
          (I.erase dk.2.val) * f (I.erase dk.2.val) J else 0) := by
  have hL : L ≤ 2 ^ width L := (Nat.lt_two_pow_self).le.trans
    (Nat.pow_le_pow_right (by decide) (by unfold width; omega))
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro del _
  rw [Fintype.sum_prod_type]
  let S := if del then J else I
  let v (k : ℕ) := (if del then (-1 : ℤ)^remaining else 1) * insertionSign k (S.erase k)
  let cont (k : ℕ) := if del then f I (J.erase k) else f (I.erase k) J
  have single (k : Fin (2 ^ width L)) :
      (∑ u : Fin (2 ^ width L), localWeight dual true m remaining (del,k,u) I J *
        f (next true (del,k,u) I J).1 (next true (del,k,u) I J).2) =
      if k.val < L then (if k.val ∈ S then v k * coefficient dual del m k * cont k else 0) else 0 := by
    by_cases h : k.val < L ∧ k.val ∈ S
    · have hu : (∑ u : Fin (2 ^ width L), signedGuess (coefficient dual del m k) u.val) =
            coefficient dual del m k := by
          rw [Fin.sum_univ_eq_sum_range, sum_signedGuess (coefficient_le dual del hm h.1)]
      cases del <;> simp_all [localWeight, v, cont, S, next, ← Finset.sum_mul, ← Finset.mul_sum]
    · cases del <;> simp_all [localWeight, S]
  simp_rw [single]
  rw [truncate hL (fun k => if k ∈ S then v k * coefficient dual del m k * cont k else 0)]
  apply Finset.sum_congr rfl
  intro k _
  cases del <;> simp only [S, v, cont, Bool.false_eq_true, ite_false, ite_true, one_mul] <;>
    split_ifs <;> ring

/-- List of actual factors in the order mask, omitting all inactive orders. -/
def word {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ) :
    List ((Fin L → ℤ) × (Fin L → ℤ)) :=
  (ms.filter (· ∈ A)).map fun m =>
    (fun k => coefficient dual false m k, fun k => coefficient dual true m k)

/-- A witness with a fixed packet at each candidate order. -/
def value {L : ℕ} (dual : Bool) (A : Finset ℕ) : (ms : List ℕ) →
    (Fin ms.length → Packet L) → Finset ℕ → Finset ℕ → ℤ
  | [], _, I, J => if J = I then 1 else 0
  | m :: ms, gs, I, J =>
    let active := decide (m ∈ A)
    let ij := next active (gs 0) I J
    localWeight dual active m (ms.filter (· ∈ A)).length (gs 0) I J *
      value dual A ms (Fin.tail gs) ij.1 ij.2

/-- Summing fixed-width signed guesses gives the same coefficient as the sparse normally ordered word. -/
theorem value_sum {L : ℕ} (dual : Bool) (A : Finset ℕ) (ms : List ℕ)
    (hms : ∀ m ∈ ms, m < L) (I J : Finset ℕ) :
    (∑ gs : Fin ms.length → Packet L, value dual A ms gs I J) =
      ∑ p : ModePath L (word (L := L) dual A ms).length, modeWeight (word dual A ms) p I J := by
  induction ms generalizing I J with
  | nil =>
    change (∑ _ : Fin 0 → Packet L, if J = I then (1 : ℤ) else 0) =
      ∑ _ : Unit, if J = I then (1 : ℤ) else 0
    simp
  | cons m ms ih =>
    have htail := ih (fun a ha => hms _ (List.mem_cons_of_mem _ ha))
    change (∑ gs : Fin (ms.length + 1) → Packet L, value dual A (m :: ms) gs I J) = _
    rw [← (Fin.consEquiv (fun _ : Fin (ms.length+1) => Packet L)).sum_comp
      (fun gs => value dual A (m::ms) gs I J), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, value, Fin.cons_zero, Fin.tail_cons, ← Finset.mul_sum]
    by_cases ha : m ∈ A
    · simp only [ha, decide_true]
      rw [sum_packet (hms m List.mem_cons_self) dual _ I J
        (fun U V => ∑ gs : Fin ms.length → Packet L, value dual A ms gs U V)]
      let a : (Fin L → ℤ) × (Fin L → ℤ) := (fun k => coefficient dual false m k, fun k => coefficient dual true m k)
      have he : word (L := L) dual A (m :: ms) = a :: word dual A ms := by
        simp [word, ha, a]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      refine Eq.trans ?_ hr.symm
      change _ = ∑ p : (Bool × Fin L) × ModePath L (word dual A ms).length, _
      conv_rhs => rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      rintro ⟨del,k⟩ _
      cases del <;> simp only [modeWeight, Bool.false_eq_true, ite_true, ite_false]
      all_goals split_ifs <;> simp [← Finset.mul_sum, htail, a, word]
    · have he : word (L := L) dual A (m :: ms) = word dual A ms := by
        simp [word, ha]
      have hr := congrArg (fun s : List ((Fin L → ℤ) × (Fin L → ℤ)) =>
        ∑ p : ModePath L s.length, modeWeight s p I J) he
      rw [← htail I J] at hr
      simpa [ha, localWeight, next] using hr.symm

end Crossing.Signed.Padded

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingInputFit

/-!
# Fitting signed crossing programs into the universal clocked input

The query interpreter accepts a literal program prefix, fixed padding and payload at
every length above its resource estimate. A polynomial bound in the alphabet
cardinality `q=2^m` therefore permits one positive constant `c₁` in `m=⌊c₁ log₂ n⌋`,
uniformly over the choice of side and its coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open Filter

/-- The bit width grows without bound along the selected input lengths. -/
theorem tendsto_width {c : ℝ} (hc : 0 < c) : Tendsto (width c) atTop atTop := by
  exact tendsto_nat_floor_atTop.comp (((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop hc)

/-- The full table of initial wire labels can be stored using only polynomially
many entries in the fresh wire alphabet. Final occupation states use the rank circuit
instead, since their energy is the much larger `D H`. -/
theorem eventually_initial_table_le :
    ∀ᶠ m : ℕ in atTop, stateCountAt (leastEnergy m) ≤ (2^m)^2 ∧ 2 * leastEnergy m ≤ 2^m := by
  have hlim := (stateCountAt_limit.comp leastEnergy_atTop).mul leastEnergy_sqrt_rate
  rw [mul_inv_cancel₀ countExponent_pos.ne'] at hlim
  filter_upwards [hlim.eventually_lt_const (by norm_num : (1 : ℝ) < 2),
    eventually_gt_atTop (0 : ℕ)] with m h hm
  have hs : Real.sqrt (leastEnergy m) ≠ 0 :=
    (Real.sqrt_pos.mpr (by exact_mod_cast (leastEnergy_spec m).1)).ne'
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have he : Real.logb 2 (stateCountAt (leastEnergy m)) / m < 2 := by
    simpa only [Function.comp_apply, div_mul_div_cancel₀ hs] using h
  have hq : (0 : ℝ) < stateCountAt (leastEnergy m) := by exact_mod_cast VPVNP.Crossing.cutoffCount_pos _
  have hl := (Real.logb_le_iff_le_rpow (by norm_num : (1 : ℝ) < 2) hq).mp
    ((div_lt_iff₀ hm').mp he).le
  have hb : stateCountAt (leastEnergy m) ≤ (2^m)^2 := by
    rw [mul_comm (2 : ℝ), ← Nat.cast_ofNat (R := ℝ) (n := 2), ← Nat.cast_mul, Real.rpow_natCast,
      pow_mul] at hl
    exact_mod_cast hl
  refine ⟨hb, ?_⟩
  have hc := (leastEnergy_spec m).2.trans_le hb
  rw [pow_two] at hc
  exact le_of_lt (Nat.lt_of_mul_lt_mul_right hc)

/-- An eventual exponential bound on input bits as a function of the width can be
paid at the single source length `n`, with a constant fixed before `n`. -/
theorem fits_source_length {bits : ℕ → ℕ} {a : ℕ}
    (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ 2^(a*m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  let c : ℝ := 1 / (a+1)
  have hc : 0 < c := by dsimp [c]; positivity
  have hc1 : c ≤ 1 := by dsimp [c]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) a]
  refine ⟨c, hc, hc1, ?_⟩
  filter_upwards [(tendsto_width hc).eventually hbits, eventually_ge_atTop (1 : ℕ)] with n h hn
  apply h.trans
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let x := Real.logb 2 n
  have hx : 0 ≤ x := Real.logb_nonneg (by norm_num) hn'
  have hm : (width c n : ℝ) ≤ c*x := Nat.floor_le (mul_nonneg hc.le hx)
  have ha : (a : ℝ) * c ≤ 1 := by
    dsimp [c]
    rw [mul_one_div, div_le_one (by positivity)]
    linarith
  have hcap : (a : ℝ) * width c n ≤ x := by
    calc
      _ ≤ a * (c*x) := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg a)
      _ ≤ 1*x := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ha hx
      _ = _ := one_mul _
  have hpow := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hcap
  change (2 : ℝ)^((a : ℝ) * width c n) ≤ 2^(Real.logb 2 n) at hpow
  rw [Real.rpow_logb (by norm_num) (by norm_num) (zero_lt_one.trans_le hn'),
    ← Nat.cast_mul, Real.rpow_natCast] at hpow
  exact_mod_cast hpow

/-- A polynomial bound on the prefix and free bits in `q` gives the uniform choice of
`c₁` required on PDF page 12. This applies to any uniform upper bound for the side programs. -/
theorem fits_source_length_of_polynomial {f bits : ℕ → ℕ}
    (hf : VPVNP.PolynomiallyBounded f) (hbits : ∀ᶠ m : ℕ in atTop, bits m ≤ f (2^m)) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ᶠ n : ℕ in atTop, bits (width c n) ≤ n := by
  obtain ⟨A,d,N,h⟩ := hf
  apply fits_source_length (a := d+1)
  filter_upwards [hbits, eventually_ge_atTop (max A N)] with m hm hmax
  have hpower : m ≤ 2^m := (Nat.lt_two_pow_self).le
  have hA : A ≤ 2^m := ((le_max_left ..).trans hmax).trans hpower
  have hN : N ≤ 2^m := ((le_max_right ..).trans hmax).trans hpower
  calc
    _ ≤ A * (2^m)^d := hm.trans (h _ hN)
    _ ≤ 2^m * (2^m)^d := Nat.mul_le_mul_right _ hA
    _ = _ := by rw [← pow_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm d m, pow_add, Nat.mul_comm]

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanClock

/-! # Clock and word capacity of the public incident-row label scan

The native table uses a constant number of instructions per incident record and label-bin trial.
Its costs depend on the number of records, while the integers in its comparisons depend on the
sum of their widths. These bounds keep the two dependencies separate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open TeamScales Filter

/-- A simultaneous bound for the initialization, all trial scores and the commit scans.
The alphabet factor allows the three nested loops over a candidate and an ordered bin. -/
def scanEnvelope (K cells degree Z : ℕ) : ℕ := K*(cells+1)*(degree+1)*(Z+1)^6

/-- Under the sparse Section 7.3 descriptor bounds the full label scan is strictly within the
public budget, uniformly for every positive team size. -/
theorem eventually_scanEnvelope {α : ℝ} (hα : 0 < α) (a : ℕ)
    (small : α*a < 1/10^6) (K B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r cells degree : ℕ, 1 ≤ r →
      (cells : ℝ) ≤ B*r*(n : ℝ)^(9/10 : ℝ) → (degree : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) →
      (scanEnvelope K cells degree (labelCount α a n) : ℝ) < r*(n : ℝ)^(95/100 : ℝ) := by
  let e : ℝ := 9/10+1/100+4*α*a*6
  have gap : e < 95/100 := by dsimp [e]; linarith only [small]
  let C := (K:ℝ)*(B+1)*2*2^6
  filter_upwards [eventually_labelCount_power hα a 6, eventually_rpow_gap gap (C+1),
    eventually_ge_atTop 1] with n hZ hC hn
  intro r cells degree hr hv hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have npos := zero_lt_one.trans_le hn'
  have rpos := zero_lt_one.trans_le hr'
  have oneV : 1 ≤ r*(n:ℝ)^(9/10 : ℝ) := one_le_mul_of_one_le_of_one_le hr' (Real.one_le_rpow hn' (by norm_num))
  have hcells : (cells:ℝ)+1 ≤ (B+1)*r*(n:ℝ)^(9/10:ℝ) := by
    rw [add_mul,one_mul,add_mul]; exact add_le_add hv oneV
  have hdegree : (degree:ℝ)+1 ≤ 2*(n:ℝ)^(1/100:ℝ) := by
    rw [two_mul]; exact add_le_add hm (Real.one_le_rpow hn' (by norm_num))
  have halph : 0 < alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos npos _)
  have hzpos : 1 ≤ labelCount α a n := pow_pos halph a
  have hz : (labelCount α a n:ℝ)+1 ≤ 2*labelCount α a n := by
    have hz' : 1 ≤ (labelCount α a n:ℝ) := by exact_mod_cast hzpos
    linarith only [hz']
  have hz6 := pow_le_pow_left₀ (by positivity : 0 ≤ (labelCount α a n:ℝ)+1) hz 6
  rw [mul_pow] at hz6
  calc
    _ = (K:ℝ)*((cells:ℝ)+1)*((degree:ℝ)+1)*((labelCount α a n:ℝ)+1)^6 := by
      simp [scanEnvelope]
    _ ≤ K*((B+1)*r*(n:ℝ)^(9/10:ℝ))*(2*(n:ℝ)^(1/100:ℝ))*(2^6*(n:ℝ)^(4*α*a*(6:ℕ))) := by
      gcongr
      exact hz6.trans (mul_le_mul_of_nonneg_left hZ (by positivity))
    _ = r*(C*(n:ℝ)^e) := by dsimp [e,C]; rw [Real.rpow_add npos,Real.rpow_add npos]; ring
    _ < r*((C+1)*(n:ℝ)^e) := by gcongr; exact lt_add_one _
    _ ≤ _ := mul_le_mul_of_nonneg_left hC rpos.le

/-- The chosen team word width can hold any fixed polynomial in the address scale,
uniformly over all team sizes. -/
theorem eventually_polynomial_word (d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r w : ℕ, 1 ≤ r →
    logWidth r n ^ 2 ≤ w → (2*n*r)^d < 2^w := by
  filter_upwards [eventually_ge_atTop (2^(d+1))] with n hn
  intro r w hr hw
  have hex : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth; rw [← Real.natCeil_logb_natCast]; norm_cast
  have hm : n ≤ 2*n*r := (by omega : n ≤ 2*n).trans (Nat.le_mul_of_pos_right _ hr)
  have hx : 2*n*r ≤ 2^logWidth r n := by rw [hex]; exact Nat.le_pow_clog (by decide) _
  have hd : d < logWidth r n := by
    have he := (hn.trans hm).trans hx
    exact Nat.lt_of_succ_le ((pow_le_pow_iff_right₀ (by decide : 1 < (2:ℕ))).mp he)
  calc
    _ ≤ (2^logWidth r n)^d := Nat.pow_le_pow_left hx _
    _ = 2^(logWidth r n*d) := (pow_mul ..).symm
    _ < 2^(logWidth r n^2) := by rw [sq]; exact Nat.pow_lt_pow_right (by decide) (Nat.mul_lt_mul_of_pos_left hd (by omega))
    _ ≤ _ := Nat.pow_le_pow_right (by decide) hw

/-- All ordinary natural operands of the label score and any polynomial base address fit a
single permitted team word. The bound includes every directed bin and every data bin. -/
theorem eventually_label_word {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (small : α*a < 1/10^6)
    (hξ : 0 ≤ ξ) (K d : ℕ) : ∀ᶠ n : ℕ in atTop, ∀ r R w base : ℕ, 1 ≤ r → R ≤ n →
    logWidth r n^2 ≤ w → base ≤ (2*n*r)^d →
    let W := exterior ξ r n*R
    let Z := labelCount α a n
    base + K*(W+1)^2*(Z+1)^6 < 2^w := by
  filter_upwards [eventually_labelCount_power hα a 1, eventually_polynomial_word (max d 11 + 1),
    eventually_ge_atTop (max K 1)] with n hZ word hn
  intro r R w base hr hR hw hb W Z
  have hn' : 1 ≤ n := (le_max_right ..).trans hn
  have hone : 1 ≤ (n:ℝ) := by exact_mod_cast hn'
  have hlabel : Z ≤ n := by
    have h := hZ.trans (Real.rpow_le_rpow_of_exponent_le hone (show 4*α*a*(1:ℕ) ≤ 1 by norm_num only [Nat.cast_one,mul_one]; linarith only [small]))
    simpa using h
  have hfloor : width n (1-ξ) ≤ n := by
    apply Nat.floor_le_of_le
    simpa using (Real.rpow_le_rpow_of_exponent_le hone (show 1-ξ ≤ 1 by linarith only [hξ]))
  let x := 2*n*r
  have hrn : 1 ≤ n*r := Nat.mul_pos hn' hr
  have hnr : n ≤ n*r := Nat.le_mul_of_pos_right n hr
  have hx : 2 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hW : W+1 ≤ x^2 := by
    have h : W ≤ (n*r)*n := by dsimp [W,exterior]; calc
      r*width n (1-ξ)*R ≤ r*n*n := by gcongr
      _ = _ := by ring
    have hh := (Nat.mul_le_mul_left (n*r) hnr)
    dsimp [x]; rw [Nat.mul_assoc 2 n r,sq]; nlinarith only [h,hh,hrn,pow_pos (show 0 < n*r from hrn) 2]
  have hZx : Z+1 ≤ x := by dsimp [x]; rw [Nat.mul_assoc]; omega
  have hk : K ≤ x := by have := (le_max_left K 1).trans hn; dsimp [x]; rw [Nat.mul_assoc]; omega
  have hcalc : K*(W+1)^2*(Z+1)^6 ≤ x^11 := calc
    _ ≤ x*(x^2)^2*x^6 := by gcongr
    _ = _ := by ring
  have hxd := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_left d 11)
  have hxv := Nat.pow_le_pow_right (by omega : 0 < x) (le_max_right d 11)
  calc
    _ ≤ x^(max d 11)+x^(max d 11) := Nat.add_le_add (hb.trans hxd) (hcalc.trans hxv)
    _ ≤ x^(max d 11+1) := by rw [pow_succ,← Nat.mul_two]; exact Nat.mul_le_mul_left _ hx
    _ < _ := word r w hr hw

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupPacketFormat

/-! # Fixed packet identities for group assignment over a field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open VPVNP VPVNP.MotifBase

universe u

/-- One admissible cube packet format, chosen before the processor length. -/
structure PacketFormat (F : Type u) [Field F] (n : ℕ) (η : ℝ) where
  /-- Width of a base antipodal word. -/
  b : ℕ
  /-- Number of supply-edge choices. -/
  h : ℕ
  /-- Number of copies of the packet tables. -/
  K : ℕ
  /-- Width of each selected supply edge. -/
  s : ℕ
  /-- The repeated block contains wires. -/
  blockPositive : 0 < h*b
  /-- There is a legal choice of the table copy. -/
  copiesPositive : 1 ≤ K
  /-- The packet implements the ordinary antipodal-wire identity over this field. -/
  identity : BaseIdentity F (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h
  /-- Fixed-width selector words fit the prescribed tolerance. -/
  selector : (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η*(h*b : ℕ)
  /-- Each selected summand meets the cube-edge width estimate. -/
  width : ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
    2*2^n*Real.sqrt (n+1)*(h*b : ℕ)

/-- The fixed shared-to-raw expansion bound used in the group histogram. -/
def PacketFormat.expansion {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :=
  p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h+1

/-- The local expansion constant pays for every selected bit and its complete selector. -/
theorem PacketFormat.expansion_le {F : Type u} [Field F] {n : ℕ} {η : ℝ} (p : PacketFormat F n η) :
    p.h*p.s+MotifWidths.selectorBits p.K (Fintype.card (Edge (n+1))) p.h ≤
      p.expansion*(2^n*(p.h*p.b)) :=
  (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by decide) _) p.blockPositive))

/-- A single power-of-two dimension and positive tolerance suffice for all
fields. Within each field, an admissible packet block can be chosen arbitrarily
large before specifying the native processor length. -/
theorem exists_packet_format :
    ∃ n k : ℕ, ∃ η : ℝ, n+1 = 2^k ∧ 0 < η ∧ 100*(2/Real.sqrt (n+1)+η) < 1/10^6 ∧
      ∀ (F : Type u) [Field F] (B : ℕ), ∃ p : PacketFormat F n η, B ≤ p.h*p.b := by
  obtain ⟨k,η,hη,rate⟩ := TeamScales.exists_cube_dimension
  let n := 2^k-1
  have dim : n+1 = 2^k := by have h := pow_pos (by decide : 0 < 2) k; dsimp only [n]; omega
  have dimR : (n : ℝ)+1 = (2 : ℝ)^k := by exact_mod_cast dim
  refine ⟨n,k,η,dim,hη,?_,?_⟩
  · rw [dimR,Real.sqrt_eq_rpow,div_eq_mul_inv,← Real.rpow_neg (by positivity),
      show -(1/(2:ℝ)) = -1/2 by ring]
    exact rate
  · intro F inst B
    obtain ⟨b,h,K,s,hB,hpos,hK,identity,selector,width⟩ := antipodal_wire_identity F n B η hη
    exact ⟨⟨b,h,K,s,hpos,hK,identity,selector,width⟩,hB⟩

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewRow

/-! # Four arithmetic candidates for a low-team exterior cable record

A candidate inspects the first or last position of a public site block. Its
other selector chooses the first or next block at the partner. All offsets
are computed from the two field starts and block endpoints.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FourSlot

/-- Numerical fields for one position in the fixed four-slot exterior directory. -/
structure Row where
  /-- Only live candidates represent a shared cable. -/
  live : Bool
  /-- Processor owning both field ends. -/
  proc : ℕ
  /-- Rank of the other team in the low team's exterior field list. -/
  rank : ℕ
  /-- High team at the opposite end. -/
  partner : ℕ
  /-- Public site block at the high-team end. -/
  remote : ℕ
  /-- First bit in the shared field. -/
  first : ℕ
  /-- Length of the shared interval. -/
  width : ℕ
  deriving DecidableEq

/-- Field-relative bounds of the intersection of the two site blocks. -/
def bounds (A B g link site remote : ℕ) : ℕ × ℕ :=
  (max (site*g-A) (remote*g-B),min link (min (site*g+g-A) (remote*g+g-B)))

/-- Produce one sparse candidate without visiting any individual field bits
or enumerating the set of live cables. A repeated first/last field is emitted
only by the first probe. -/
def row (R r literal stride link g team site : ℕ) (right next : Bool) : Row :=
  let base := site*g
  let pos := base + if right then g-1 else 0
  let proc := pos/stride
  let col := pos%stride
  let rank := (col-literal)/link
  let A := proc*stride + literal + rank*link
  let B := proc*stride + literal + team*link
  let remote := (B+(base-A))/g + next.toNat
  let cut := bounds A B g link site remote
  let live := proc<r ∧ literal≤col ∧ rank<R ∧ team≤rank ∧
    (right=false ∨ ¬(A≤base ∧ base<A+link)) ∧ cut.1<cut.2
  ⟨decide live,proc,rank,rank+1,remote,cut.1,cut.2-cut.1⟩

/-- Closed expression for an actual cable's clipped endpoints. -/
theorem bounds_piece {F : Type} {start : F → Bool → ℕ} {g link : ℕ} (c : Pieces start g link) :
    bounds (start c.1 false) (start c.1 true) g link c.2.val.1 c.2.val.2 = pieceBounds start g c := rfl

/-- A block containing a field bit meets the field at one of its two probe positions. -/
theorem probe_mem {A g link site i : ℕ} (hg : 0 < g) (small : g ≤ link) (hi : i < link)
    (hit : (A+i)/g = site) :
    let base := site*g
    let right := decide (¬ (A≤base ∧ base<A+link))
    let x := base + if right then g-1 else 0
    A ≤ x ∧ x < A+link := by
  have h := (Nat.div_eq_iff hg).mp hit
  dsimp only
  split <;> rename_i hside
  · simp only [decide_eq_true_eq] at hside
    omega
  · simp only [decide_eq_true_eq,not_not] at hside
    omega

/-- Decoding the processor and exterior partner rank at a probe in its true
field returns the original ordinals. -/
theorem decode_probe {R r literal stride link : ℕ} (p : Fin r) (k : Fin R) (x : ℕ)
    (positive : 0 < link) (fit : literal+R*link ≤ stride)
    (mem : p.val*stride+literal+k.val*link ≤ x ∧ x < p.val*stride+literal+k.val*link+link) :
    x/stride = p.val ∧ literal ≤ x%stride ∧ (x%stride-literal)/link = k.val := by
  have hk := Nat.mul_le_mul_right link (Nat.succ_le_of_lt k.isLt)
  rw [Nat.succ_mul] at hk
  have hs : 0 < stride := by omega
  have hp : x/stride = p.val := (Nat.div_eq_iff hs).mpr (by omega)
  have hx := Nat.div_add_mod' x stride
  rw [hp] at hx
  refine ⟨hp,by omega,(Nat.div_eq_iff positive).mpr ?_⟩
  omega

/-- At a clipped local field the partner block is either the first or the next. -/
theorem remote_eq {A B g site i : ℕ} (hg : 0 < g) (hit : (A+i)/g = site) :
    (B+i)/g = (B+(site*g-A))/g ∨ (B+i)/g = (B+(site*g-A))/g+1 := by
  have ha := (Nat.div_eq_iff hg).mp hit
  let lo := site*g-A
  have low : lo ≤ i := by dsimp [lo]; omega
  have high : i < lo+g := by dsimp [lo]; omega
  have hd : i-lo < g := by omega
  have h := Packing.interval_two_blocks (B+lo) g g le_rfl ⟨i-lo,hd⟩
  dsimp only at h
  rwa [show B+lo+(i-lo) = B+i by omega] at h

/-- A raw slot whose intra-processor position lies at or after the literal
belongs to the link-sized field decoded by division. -/
theorem mem_decoded {literal stride link x : ℕ} (positive : 0 < link) (h : literal ≤ x%stride) :
    let A := (x/stride)*stride + literal + ((x%stride-literal)/link)*link
    A ≤ x ∧ x < A+link := by
  have hp := Nat.div_add_mod' x stride
  have hk := Nat.div_add_mod' (x%stride-literal) link
  have hm := Nat.mod_lt (x%stride-literal) positive
  omega

/-- The live interval test can be performed on an arbitrary candidate before
constructing its proof of occupancy. -/
theorem mem_bounds_iff {A B g link s t i : ℕ} (hg : 0 < g) (hi : i < link) :
    (bounds A B g link s t).1 ≤ i ∧ i < (bounds A B g link s t).2 ↔
      (A+i)/g = s ∧ (B+i)/g = t := by
  simp only [bounds,max_le_iff,lt_min_iff,Nat.div_eq_iff hg]
  omega

end Diagonal.ExternalSew.FourSlot

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellDirectorySigns

/-! # Signs of true private factor observations -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open scoped Classical

/-- Such a factor emits a positive observation on every passing row. -/
def Factor.SignFree : Factor → Prop
  | .sign .. => False
  | _ => True

/-- All tables physically stored in this packet have positive observations. -/
def Directory.SignFree (D : Directory) : Prop := ∀ fs ∈ D.boxes, ∀ f ∈ fs, f.SignFree

theorem Factor.observe_sign {f : Factor} (h : f.SignFree) (bank : ℕ → Bool) (off copy : ℕ)
    {o : Bool × Option ℕ} (ho : f.observe bank off copy = some o) : o.1 = false := by
  cases f with
  | sign => cases h
  | truth ws rs | unary ws rs =>
    simp only [observe] at ho
    split at ho
    · cases ho; rfl
    · cases ho
  | gadget ws rs =>
    simp only [observe] at ho
    cases he : rs[word bank (ws.map (off+·))]? <;> simp only [he,Option.map_none,Option.map_some] at ho
    all_goals cases ho <;> rfl

private theorem occurrence_factor {D : Directory} (h : D.SignFree) {o : Occurrence} (hm : o ∈ D.occurrences) :
    o.factor.SignFree := by
  obtain ⟨r,_,hr⟩ := List.mem_flatMap.mp hm
  cases r with
  | box id base copies stride =>
    change o ∈ (List.range copies).flatMap (fun i => (D.boxes.getD id []).map
      (fun f => (⟨f,base+i*stride,i⟩ : Occurrence))) at hr
    obtain ⟨_,_,hmapped⟩ := List.mem_flatMap.mp hr
    obtain ⟨f,hf,eqo⟩ := List.mem_map.mp hmapped
    subst o
    by_cases hi : id < D.boxes.length
    · rw [List.getD_eq_getElem D.boxes [] hi] at hf
      exact h _ (List.getElem_mem hi) _ hf
    · rw [List.getD_eq_default D.boxes [] (Nat.le_of_not_gt hi)] at hf
      cases hf
  | _ => cases hr

private theorem all_signs (xs : List Occurrence) (h : ∀ a ∈ xs, a.factor.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)}
    (hm : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) = some os) :
    ∀ o ∈ os, o.1 = false := by
  induction xs generalizing os with
  | nil => simp at hm; subst os; simp
  | cons a xs ih =>
    cases ha : a.factor.observe bank a.offset a.copy with
    | none => simp [List.mapM_cons,ha] at hm
    | some b =>
      cases hs : xs.mapM (fun a => a.factor.observe bank a.offset a.copy) with
      | none => simp [List.mapM_cons,ha,hs] at hm
      | some bs =>
        simp [List.mapM_cons,ha,hs] at hm
        subst os
        intro o ho
        rcases List.mem_cons.mp ho with rfl | ht
        · exact Factor.observe_sign (h _ List.mem_cons_self) bank a.offset a.copy ha
        · exact ih (fun x hx => h _ (.tail _ hx)) hs o ht

theorem Directory.SignFree.signs {D : Directory} (h : D.SignFree) (bank : ℕ → Bool)
    {os : List (Bool × Option ℕ)} (hs : D.observations bank = some os) : ∀ o ∈ os, o.1=false :=
  all_signs D.occurrences (fun _ ha => occurrence_factor h ha) bank hs

private theorem xor_false (xs : List (Bool × Option ℕ)) (h : ∀ x ∈ xs, x.1 = false) :
    (xs.map Prod.fst).foldl Bool.xor false = false := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,List.foldl_cons,h a List.mem_cons_self]
    exact ih fun x hx => h x (.tail _ hx)

/-- The local signed sum contributes exactly one on each passing assignment;
this includes every selected zero-valued field coefficient. -/
theorem Directory.SignFree.weight_eq {D : Directory} (h : D.SignFree) (bank : ℕ → Bool) :
    D.weight bank = if ∃ os, D.observations bank = some os ∧ (∀ r ∈ D.records, r.Valid D.boxes bank) ∧
      countsValid bank D.reportedCounts os then 1 else 0 := by
  classical
  unfold Directory.weight
  cases hs : D.observations bank with
  | none => simp
  | some os => simp only [Option.some.injEq,exists_eq_left',xor_false os (h.signs bank hs),Bool.false_eq_true,ite_false]

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.OrderedMatrixComponents

/-!
# Marking the source word length in a substitution

Multiplying each substituted letter by a central formal indeterminate lets one recover
the homogeneous part *before* the substitution, even when the substituted letters have
nonzero constant terms or take values in a matrix algebra.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Ordered

variable {K σ A : Type*} [CommRing K] [Ring A] [Algebra K A]

/-- Coefficient of a central marker recording the number of source letters. -/
noncomputable def markedComponent (d : ℕ) (v : σ → A) (p : WordPoly K σ) : A :=
  (substitute (fun x => Polynomial.C (v x) * Polynomial.X) p).coeff d

private theorem lift_marked (v : σ → A) (w : FreeMonoid σ) :
    FreeMonoid.lift (fun x => Polynomial.C (v x) * Polynomial.X) w =
      Polynomial.monomial w.toList.length (FreeMonoid.lift v w) := by
  induction w using FreeMonoid.recOn with
  | one => simp
  | of_mul x w ih =>
    rw [map_mul, FreeMonoid.lift_eval_of, ih]
    rw [Polynomial.C_mul_X_eq_monomial, Polynomial.monomial_mul_monomial]
    simp [Nat.add_comm]

/-- Word indices enumerate each word of the specified length exactly once. -/
theorem word_injective {d : ℕ} : Function.Injective (word (σ := σ) (d := d)) :=
  FreeMonoid.ofList.injective.comp List.ofFn_injective

/-- On basis words, the marker retains precisely the prescribed source length. -/
theorem markedComponent_single (d : ℕ) (v : σ → A) (w : FreeMonoid σ) (r : K) :
    markedComponent d v (MonoidAlgebra.single w r) =
      if w.toList.length = d then r • FreeMonoid.lift v w else 0 := by
  by_cases h : w.toList.length = d <;> simp [markedComponent, substitute,
    MonoidAlgebra.lift_single, lift_marked, Polynomial.coeff_monomial, h]

/-- After marking, only the length-`d` coefficients of the input polynomial are read. -/
theorem markedComponent_eq_sum [Fintype σ] (d : ℕ) (v : σ → A) (p : WordPoly K σ) :
    markedComponent d v p =
      ∑ a : Fin d → σ, coefficients d p a • FreeMonoid.lift v (word a) := by
  classical
  induction p using MonoidAlgebra.induction_linear with
  | zero => simp [markedComponent, coefficients]
  | add x y hx hy =>
    simp only [markedComponent, map_add, Polynomial.coeff_add] at hx hy ⊢
    rw [hx, hy, ← Finset.sum_add_distrib]
    simp [coefficients, MonoidAlgebra.coeff_add, add_smul]
  | single w r =>
    rw [markedComponent_single]
    by_cases h : w.toList.length = d
    · subst d
      let a := w.toList.get
      have ha : word a = w := by simp [a, word, List.ofFn_get]
      simp only [ite_true]
      symm
      rw [Finset.sum_eq_single a]
      · simp [coefficients, ha]
      · intro b _ hb
        have hne : word b ≠ w := fun e => hb (word_injective (e.trans ha.symm))
        simp [coefficients, hne.symm]
      · simp
    · simp only [h, ite_false]
      symm
      apply Finset.sum_eq_zero
      intro b _
      have hne : w ≠ word b := by
        rintro rfl
        exact h (by simp [word])
      simp [coefficients, hne]

/-- For a polynomial supported in a single source degree, extracting that degree
before substitution has the same value as the unmarked substitution. -/
theorem markedComponent_eq_substitute (d : ℕ) (v : σ → A) (p : WordPoly K σ)
    (hp : ∀ w ∈ p.coeff.support, (FreeMonoid.toList w).length = d) :
    markedComponent d v p = substitute v p := by
  conv_lhs => rw [← p.sum_coeff_single]
  conv_rhs => rw [← p.sum_coeff_single]
  change (substitute (fun x => Polynomial.C (v x) * Polynomial.X) (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))).coeff d =
    substitute v (∑ w ∈ p.coeff.support, MonoidAlgebra.single w (p.coeff w))
  rw [map_sum, Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl
  intro w hw
  change markedComponent d v (MonoidAlgebra.single w (p.coeff w)) = _
  rw [markedComponent_single]
  simp [hp w hw, substitute, MonoidAlgebra.lift_single]

end Ordered

end BorderVNP
end Computability
end OAI

end
