module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.VPVNP.CompressionParameters
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import OAI.Computability.VPVNP.EvaluatorRadixDivision
public import OAI.Computability.VPVNP.RAMTapeUnaryWordValue
public import OAI.Computability.VPVNP.RAMMemory
public import OAI.Computability.VPVNP.RAMSortCorrect
public import OAI.Computability.VPVNP.RAMSortPerm
public import Mathlib.Data.List.Perm.Basic
public import OAI.Computability.VPVNP.SliceArithmeticCallClear
public import OAI.Computability.VPVNP.RAMTapeSuccessorRecord

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.TeamScales

/-!
# Team and processor sizes in the border diagonal

Equations (7.1) and (7.2) of *An explicit VNP family requires superpolynomial
border circuit size over every field* fix the epochs and the external communication
budget. The scale estimates here include the rounding of every processor's time block
in Lemma 7.1. Thresholds for the input length are uniform in the team size.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamScales

open Filter

/-- Epochs in the shortening and packing procedure. -/
noncomputable def epochs (τ : ℝ) (n : ℕ) : ℕ := VPVNP.Compression.blockCount τ n

/-- Integral bit count at a real exponent. -/
noncomputable def width (n : ℕ) (e : ℝ) : ℕ := ⌊(n : ℝ) ^ e⌋₊

/-- Equation (7.1), with pack multiplicity `K` and initial batch `⌊n^α⌋`. -/
noncomputable def teams (α τ : ℝ) (K n : ℕ) : ℕ := width n α * K ^ epochs τ n

/-- Allowed bit-network volume in (7.2). -/
noncomputable def volume (τ : ℝ) (r n : ℕ) : ℝ := r * (n : ℝ) ^ (1 + τ / 20)

/-- External communication budget in (7.2), with `ξ = τ/5`. -/
noncomputable def exterior (ξ : ℝ) (r n : ℕ) : ℕ := r * width n (1 - ξ)

/-- Width of each processor's literal. -/
noncomputable def literal (α : ℝ) (n : ℕ) : ℕ := width n (1 - α / 3)

/-- Direct physical width from each processor to its counterpart on another team. -/
noncomputable def link (ξ : ℝ) (R n : ℕ) : ℕ := width n (1 - ξ) / R

/-- One processor's time block in the proof of Lemma 7.1. -/
noncomputable def block (ξ : ℝ) (n : ℕ) : ℕ := width n (1 - ξ / 3)

/-- Logical tick limit in Lemma 7.1, rounded after multiplying by the team size. -/
noncomputable def ticks (ξ : ℝ) (r n : ℕ) : ℕ := ⌊(r : ℝ) * (n : ℝ) ^ (1 - ξ / 2)⌋₊

/-- The initial cube dimension and selector tolerance can be fixed before choosing
the host geometry or the processor length. -/
theorem exists_cube_dimension :
    ∃ k : ℕ, ∃ η : ℝ, 0 < η ∧
      100 * (2 * ((2 : ℝ) ^ k) ^ (-1 / 2 : ℝ) + η) < 1 / 10 ^ 6 := by
  refine ⟨64, 1 / 10 ^ 10, by norm_num, ?_⟩
  have hpow : ((2 : ℝ) ^ (64 : ℕ)) ^ (-1 / 2 : ℝ) = ((2 : ℝ) ^ (32 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num [Real.rpow_neg]
  rw [hpow]
  norm_num

/-- Rational choices of the two shortening scales in §7.1, with `β = 1/10`.
Here `G` is the combined per-epoch growth constant inside the binary logarithm. -/
theorem exists_epoch_scales (a : ℕ) (ha : 0 < a) {G : ℝ} (hG : 1 ≤ G) :
    ∃ α τ : ℚ, 0 < α ∧ α < (1 / 10) / (10 ^ 5 * a) ∧ 0 < τ ∧ τ < α / 100 ∧
      (τ : ℝ) * Real.logb 2 G < (α : ℝ) / 10 := by
  let α : ℚ := (1 / 10) / (2 * 10 ^ 5 * a)
  have ha' : 0 < (a : ℚ) := by exact_mod_cast ha
  have hα : 0 < α := by dsimp [α]; positivity
  have hαsmall : α < (1 / 10) / (10 ^ 5 * a) := by
    dsimp [α]
    apply div_lt_div_of_pos_left (by norm_num) (by positivity)
    nlinarith
  have hαr : 0 < (α : ℝ) := by exact_mod_cast hα
  have hlog := Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hG
  have hden : 0 < 1 + Real.logb 2 G := by linarith
  obtain ⟨τ, hτ, hbounds⟩ := exists_rat_btwn (lt_min (show 0 < (α : ℝ) / 100 by positivity)
    (div_pos (show 0 < (α : ℝ) / 10 by positivity) hden))
  have ⟨ht, hg⟩ := lt_min_iff.mp hbounds
  refine ⟨α, τ, hα, hαsmall, Rat.cast_pos.mp hτ, ?_, ?_⟩
  · exact_mod_cast ht
  · have := (lt_div_iff₀ hden).mp hg
    linarith

/-- A bound for any multiplicative growth factor after the rounded number of epochs. -/
theorem epoch_growth_le {k τ e : ℝ} {n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (he : τ * Real.logb 2 k ≤ e) : k ^ epochs τ n ≤ (n : ℝ) ^ e := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  rw [epochs, VPVNP.Compression.blockCount, ← Real.rpow_natCast]
  calc
    _ ≤ k ^ (τ * Real.logb 2 n) := Real.rpow_le_rpow_of_exponent_le hk
      (Nat.floor_le (mul_nonneg hτ (Real.logb_nonneg (by norm_num) hn')))
    _ = (n : ℝ) ^ (τ * Real.logb 2 k) := by
      nth_rw 1 [← Real.rpow_logb (by norm_num : 0 < (2 : ℝ)) (by norm_num : (2 : ℝ) ≠ 1)
        (zero_lt_one.trans_le hk)]
      rw [← Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)),
        show Real.logb 2 k * (τ * Real.logb 2 n) = Real.logb 2 n * (τ * Real.logb 2 k) by ring,
        Real.rpow_mul (by norm_num : 0 ≤ (2 : ℝ)), Real.rpow_logb (by norm_num) (by norm_num) hnpos]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' he

/-- The number of teams is at most `n^(2α)` even with the integer roundings. -/
theorem teams_le {α τ : ℝ} {K n : ℕ} (hK : 1 ≤ K) (hn : 1 ≤ n)
    (hτ : 0 ≤ τ) (hα : τ * Real.logb 2 K ≤ α) :
    (teams α τ K n : ℝ) ≤ (n : ℝ) ^ (2 * α) := by
  rw [teams, width, Nat.cast_mul, Nat.cast_pow, two_mul, Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))]
  exact mul_le_mul (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
    (epoch_growth_le (by exact_mod_cast hK) hn hτ hα) (by positivity) (by positivity)

/-- Dividing the exterior budget among all other teams cannot exceed it. -/
theorem exterior_links_le (ξ : ℝ) (R n : ℕ) : (R - 1) * link ξ R n ≤ width n (1 - ξ) :=
  (Nat.mul_le_mul_right _ (Nat.sub_le R 1)).trans (Nat.mul_div_le _ _)

/-- Each exterior link retains the indicated power of the input length. -/
theorem link_lower {ξ e : ℝ} {R n : ℕ} (hn : 1 ≤ n) (hR : 0 < R)
    (hRe : (R : ℝ) ≤ (n : ℝ) ^ e) :
    width n (1 - ξ - e) ≤ link ξ R n := by
  rw [link, Nat.le_div_iff_mul_le hR, width, width]
  apply Nat.le_floor
  rw [Nat.cast_mul]
  calc
    _ ≤ (n : ℝ) ^ (1 - ξ - e) * (n : ℝ) ^ e := mul_le_mul
      (Nat.floor_le (Real.rpow_nonneg (by positivity) _)) hRe (by positivity) (by positivity)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- Literal, optional pin field, and physical exterior fields give at most three blocks
of initialization records per processor. -/
theorem input_fields_le {α ξ : ℝ} {n : ℕ} (hn : 1 ≤ n) (hξ : 0 ≤ ξ) (hα : ξ ≤ α)
    (R : ℕ) : 2 * literal α n + (R - 1) * link ξ R n ≤ 3 * block ξ n := by
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hw : ∀ {a b : ℝ}, a ≤ b → width n a ≤ width n b :=
    fun hab => Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hn' hab)
  have ht : literal α n ≤ block ξ n := hw (by linarith)
  have hl := (exterior_links_le ξ R n).trans (hw (show 1 - ξ ≤ 1 - ξ / 3 by linarith))
  change _ ≤ 3 * width n (1 - ξ / 3)
  change literal α n ≤ width n (1 - ξ / 3) at ht
  omega

/-- Any fixed coefficient is eventually absorbed by increasing the exponent by a positive amount. -/
theorem eventually_rpow_gap {a b : ℝ} (hab : a < b) (c : ℝ) :
    ∀ᶠ n : ℕ in atTop, c * (n : ℝ) ^ a ≤ (n : ℝ) ^ b := by
  have h := (tendsto_rpow_atTop (sub_pos.mpr hab)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop c, eventually_ge_atTop 1] with n hc hn
  calc
    _ ≤ (n : ℝ) ^ (b - a) * (n : ℝ) ^ a :=
      mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg (by positivity) _)
    _ = _ := by rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ)), sub_add_cancel]

/-- The team can schedule the logical tick budget despite unused ticks at each handoff.
The length threshold is independent of `r`, including a one-processor team. -/
theorem eventually_ticks_fit {ξ : ℝ} (hξ : 0 < ξ) (hξ' : ξ < 3 / 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 0 < r →
      ticks ξ r n < r * (block ξ n - width n (1 / 2)) := by
  have hbig : 0 < 1 - ξ / 3 := by linarith
  filter_upwards [eventually_rpow_gap (show 1 - ξ / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap (show 1 / 2 < 1 - ξ / 3 by linarith) 4,
    eventually_rpow_gap hbig 4] with n htime hidle hround
  rw [Real.rpow_zero, mul_one] at hround
  have hround' := Nat.lt_floor_add_one ((n : ℝ) ^ (1 - ξ / 3))
  have hidle' := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 / 2))
  change (width n (1 / 2) : ℝ) ≤ _ at hidle'
  change _ < (block ξ n : ℝ) + 1 at hround'
  have hpos := Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 2)
  have hslack : (n : ℝ) ^ (1 - ξ / 2) + width n (1 / 2) < block ξ n := by linarith
  have hle : width n (1 / 2) ≤ block ξ n := by
    exact_mod_cast (show (width n (1 / 2) : ℝ) ≤ block ξ n by linarith)
  intro r hr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have ht := Nat.floor_le (mul_nonneg hr'.le hpos)
  change (ticks ξ r n : ℝ) ≤ (r : ℝ) * (n : ℝ) ^ (1 - ξ / 2) at ht
  have hfit := ht.trans_lt (mul_lt_mul_of_pos_left (lt_sub_iff_add_lt.mpr hslack) hr')
  rwa [← Nat.cast_sub hle, ← Nat.cast_mul, Nat.cast_lt] at hfit

/-- For any fixed number of literal fields, all their deliveries are eventually
smaller than the exterior budget, uniformly in the team size. -/
theorem eventually_literals_le {α ξ : ℝ} (h : ξ < α / 3) (c : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, c * r * literal α n ≤ exterior ξ r n := by
  filter_upwards [eventually_rpow_gap (show 1 - α / 3 < 1 - ξ by linarith) c] with n hn
  have hc : c * literal α n ≤ width n (1 - ξ) := by
    apply Nat.le_floor
    rw [Nat.cast_mul]
    exact (mul_le_mul_of_nonneg_left
      (Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - α / 3)))
      (by positivity : 0 ≤ (c : ℝ))).trans hn
  intro r
  simpa [exterior, mul_left_comm, mul_assoc] using Nat.mul_le_mul_left r hc

/-- With a positive pack exponent the team graph eventually contains arbitrarily
many vertices. This ensures there are intermediate teams for physical relay routing. -/
theorem eventually_many_teams {α : ℝ} (hα : 0 < α) (τ : ℝ) {K : ℕ} (hK : 0 < K) (m : ℕ) :
    ∀ᶠ n : ℕ in atTop, m ≤ teams α τ K n := by
  have h := (tendsto_rpow_atTop hα).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually_ge_atTop (m : ℝ)] with n hn
  exact (Nat.le_floor hn).trans (Nat.le_mul_of_pos_right _ (pow_pos hK _))

/-- Rounded binary logarithm for address lengths and fixed powers of index overhead. -/
noncomputable def logWidth (r n : ℕ) : ℕ := ⌈Real.logb 2 (2 * (n : ℝ) * r)⌉₊

/-- Choose the exponent of the admissible team size after fixing all logarithmic costs.
The estimate includes the rounding needed to store the words. In §7.1 one uses
`γ = Δ/100` and the largest of the finitely many total degrees of these costs. -/
theorem exists_polylog_budget (D : ℕ) {γ : ℝ} (hγ : 0 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → ((logWidth r n : ℝ) ^ D) ≤ (n : ℝ) ^ γ := by
  let ω : ℝ := γ / (2 * ((D : ℝ) + 1))
  have hω : 0 < ω := by dsimp [ω]; positivity
  have hbudget : 2 * ω * D ≤ γ := by
    have hden : 0 < 2 * ((D : ℝ) + 1) := by positivity
    have heq : ω * (2 * ((D : ℝ) + 1)) = γ := div_mul_cancel₀ γ hden.ne'
    linarith
  have hlog := ((isLittleO_log_rpow_atTop hω).comp_tendsto
    (tendsto_natCast_atTop_atTop (R := ℝ))).def (Real.log_pos (by norm_num : 1 < (2 : ℝ)))
  refine ⟨ω, hω, ?_⟩
  filter_upwards [hlog, eventually_rpow_gap (show ω < 2 * ω by linarith) 4,
    eventually_ge_atTop 1] with n hl hlarge hn
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hnpos := zero_lt_one.trans_le hn'
  have hnω : 1 ≤ (n : ℝ) ^ ω := Real.one_le_rpow hn' hω.le
  have hl' : Real.logb 2 n ≤ (n : ℝ) ^ ω := by
    apply (div_le_iff₀ (Real.log_pos (by norm_num : 1 < (2 : ℝ)))).mpr
    simpa only [Function.comp_apply, Real.norm_of_nonneg (Real.log_nonneg hn'),
      Real.norm_of_nonneg (Real.rpow_nonneg hnpos.le ω), mul_comm] using hl
  intro r hr hrmax
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have hrpos := zero_lt_one.trans_le hr'
  have hrl : Real.logb 2 r ≤ (n : ℝ) ^ ω :=
    (Real.logb_le_iff_le_rpow (by norm_num : 1 < (2 : ℝ)) hrpos).mpr hrmax
  have hnn : 1 ≤ 2 * (n : ℝ) * r := by nlinarith
  have hlr := Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num : 1 < (2 : ℝ)) hnn)
  change (logWidth r n : ℝ) < Real.logb 2 (2 * (n : ℝ) * r) + 1 at hlr
  rw [Real.logb_mul (by positivity) hrpos.ne', Real.logb_mul (by norm_num) hnpos.ne',
    Real.logb_self_eq_one (by norm_num)] at hlr
  have hwidth : (logWidth r n : ℝ) ≤ (n : ℝ) ^ (2 * ω) := by linarith
  calc
    _ ≤ ((n : ℝ) ^ (2 * ω)) ^ D := pow_le_pow_left₀ (by positivity) hwidth D
    _ = (n : ℝ) ^ ((2 * ω) * D) := by
      rw [Real.rpow_mul hnpos.le (2 * ω) (D : ℝ), Real.rpow_natCast]
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn' hbudget

/-- All fixed multiples of the per-processor sorting traffic eventually fit in
`n` physical inputs, for the *same* positive exponent `ω`. This includes both
the word size and the bitonic layer count in the fixed power `D`. -/
theorem eventually_sorting_links (D : ℕ) {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ c : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r →
      (r : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ω) → c * block ξ n * logWidth r n ^ D ≤ n := by
  obtain ⟨ω, hω, hpoly⟩ := exists_polylog_budget D (show 0 < ξ / 6 by positivity)
  refine ⟨ω, hω, fun c => ?_⟩
  filter_upwards [hpoly, eventually_rpow_gap (show 1 - ξ / 3 + ξ / 6 < 1 by linarith) c,
    eventually_ge_atTop 1] with n hp hgap hn
  intro r hr hrmax
  have hblock := Nat.floor_le (Real.rpow_nonneg (by positivity : 0 ≤ (n : ℝ)) (1 - ξ / 3))
  have hlocal := mul_le_mul hblock (hp r hr hrmax) (by positivity) (by positivity)
  change (block ξ n : ℝ) * (logWidth r n : ℝ) ^ D ≤ _ at hlocal
  rw [← Real.rpow_add (by exact_mod_cast hn : 0 < (n : ℝ))] at hlocal
  rw [Real.rpow_one] at hgap
  have htotal := (mul_le_mul_of_nonneg_left hlocal (by positivity : 0 ≤ (c : ℝ))).trans hgap
  rw [← mul_assoc] at htotal
  exact_mod_cast htotal

end TeamScales

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamBurstProbeStepWords

/-! # Fixed-width address and tick increments for a team's burst probe -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamBurstProbeStep

open VPVNP BurstRAM RAMTape

variable {K : Type} [DecidableEq K] {w : ℕ}

/-- The successor of a RAM word, including wraparound at the top address. -/
def next (a : Word w) : Word w := Fin.ofNat (2^w) (a.val+1)

private def scan : Routine Bool (Bool ⊕ (Bool × Bool)) where
  entry := .inl true
  code
    | .inl carry => .pop false fun b => b.map fun d => .inr (d ^^ carry, d && carry)
    | .inr (bit, carry) => .push true bit (some (.inl carry))

private def bank (word tmp : List Bool) : Stacks Bool
  | false => word
  | true => tmp

private theorem scan_runs (carry : Bool) (xs tmp : List Bool) :
    StackRuns scan.standalone (2*xs.length+1) (some (.inl carry)) (bank xs tmp) none
      (bank [] ((UnaryWord.incScan carry xs).1.reverse ++ tmp)) := by
  have update (a b v : List Bool) (i : Bool) : Function.update (bank a b) i v =
      (if i then bank a v else bank v b) := by funext j; cases i <;> cases j <;> rfl
  induction xs generalizing carry tmp with
  | nil =>
    refine .cons (.pop rfl) ?_
    simp only [bank, update, List.head?_nil, List.tail_nil, Option.map_none,
      Bool.false_eq_true, ↓reduceIte, UnaryWord.incScan, List.reverse_nil, List.nil_append]
    exact .nil ..
  | cons b xs ih =>
    rw [List.length_cons, Nat.mul_succ]
    refine .cons (.pop rfl) (.cons (.push rfl) ?_)
    simpa only [bank, update, Bool.false_eq_true, ↓reduceIte, List.tail_cons, List.head?_cons,
      Option.map_some, UnaryWord.incScan, List.reverse_cons, List.append_assoc, List.singleton_append]
      using ih (b && carry) ((b ^^ carry)::tmp)

private def small : FiniteRoutine Bool :=
  (FiniteRoutine.ofRoutine scan).followedBy (EvaluatorRadixDivision.reverseOnto true false)

private theorem small_runs (xs : List Bool) :
    small.Runs (4*xs.length+2) (bank xs []) (bank (UnaryWord.incScan true xs).1 []) := by
  let y := (UnaryWord.incScan true xs).1
  have first : (FiniteRoutine.ofRoutine scan).Runs (2*xs.length+1) (bank xs []) (bank [] y.reverse) := by
    change StackRuns scan.standalone _ (some (.inl true)) _ none _
    simpa only [List.append_nil] using scan_runs true xs []
  have last := EvaluatorRadixDivision.reverseOnto_runs (src := true) (dst := false) (by decide)
    (bank [] y.reverse) (bank y []) rfl (by simp [bank]) (fun k h h' => by cases k <;> contradiction)
  have hl : y.length = xs.length := UnaryWord.incScan_length ..
  simpa only [small, bank, List.length_reverse, hl,
    show 2*xs.length+1+(2*xs.length+1) = 4*xs.length+2 by omega] using first.followedBy last

private def counters (word tmp : K) : Bool → K
  | false => word
  | true => tmp

/-- Scan a word with one carry bit and reverse the result back onto its original stack. -/
def increment (word tmp : K) : FiniteRoutine K := small.onPorts (counters word tmp)

/-- The fixed-width increment uses four stack operations per bit, independent of overflow. -/
theorem increment_runs (word tmp : K) (hne : word ≠ tmp) (s : Stacks K) (a : Word w)
    (hx : s word = wordBits a) (ht : s tmp = []) :
    (increment word tmp).Runs (4*w+2) s (Function.update s word (wordBits (next a))) := by
  let y := (UnaryWord.incScan true (wordBits a)).1
  have hl : y.length = w := (UnaryWord.incScan_length ..).trans (length_wordBits _)
  have hv : TapeWord.value y < 2^w := hl ▸ TapeWord.value_lt y
  have hy : y = wordBits (next a) := by
    apply TapeWord.eq_of_length_value (hl.trans (length_wordBits _).symm)
    rw [← Nat.mod_eq_of_lt hv, TapeWord.value_wordBits, next, Fin.val_ofNat]
    have h := congrArg (· % (2^w)) (UnaryWord.incScan_value true (wordBits a))
    simpa only [length_wordBits, Nat.add_mul_mod_self_left, TapeWord.value_wordBits, Bool.toNat_true] using h
  have hr := small_runs (wordBits a)
  rw [length_wordBits, show (UnaryWord.incScan true (wordBits a)).1 = wordBits (next a) from hy] at hr
  have inj : Function.Injective (counters word tmp) := by
    intro i j he; cases i <;> cases j <;> simp_all [counters]
  apply small.runs_onPorts_framed inj hr
  · intro i; cases i <;> assumption
  · intro i; cases i <;> simp [counters, bank, hne.symm, ht]
  · intro k hk; exact Function.update_of_ne (Ne.symm (hk false)) ..

end TeamBurstProbeStep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamRecords

/-!
# Shared-memory records in the team simulation

In §7.2 of *An explicit VNP family requires superpolynomial border circuit size over every
field*, every probe claims the previous word, including a probe which overwrites it. A read
copies that word to the output field. The actual Batcher sort groups records by address and
then time. Its neighboring-record check recovers precisely the unique chronological record
list of the supplied reads and writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamRecords

open VPVNP

/-- The occupied four-word slot from §7.2. -/
structure Record (Word : Type*) where
  /-- Memory address of the probe. -/
  address : ℕ
  /-- Global tick, zero for initialization. -/
  tick : ℕ
  /-- Guessed previous word. -/
  before : Word
  /-- Word left by the instruction. -/
  after : Word
  deriving DecidableEq

variable {Word : Type*}

/-- Chronological order. Time-zero initialization records are enumerated by address. -/
def Chronological (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.tick < s.tick ∨ r.tick = s.tick ∧ r.address < s.address

/-- Sorted active slots, with strict time order inside each address. -/
def AddressSorted (rs : List (Record Word)) : Prop :=
  rs.Pairwise fun r s => r.address < s.address ∨ r.address = s.address ∧ r.tick < s.tick

private def previousWord [Zero Word] (p : Option (Record Word)) (a : ℕ) : Word :=
  match p with
  | none => 0
  | some r => if r.address = a then r.after else 0

/-- Test the previous field against the preceding resulting word, or zero at a new address. -/
def NeighborCheck [Zero Word] (prev : Option (Record Word)) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = previousWord prev r.address ∧ NeighborCheck (some r) rs

/-- Chronological execution of the occupied slots from memory `m`. -/
def MemoryCheck (m : ℕ → Word) : List (Record Word) → Prop
  | [] => True
  | r :: rs => r.before = m r.address ∧ MemoryCheck (Function.update m r.address r.after) rs

/-- Read half of a physical probe, checking the claimed previous word. -/
def inputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.read, r.address, r.before, r.tick, 2 * r.address⟩

/-- Write half of the same probe. Its ordinal immediately follows the read half. -/
def outputRecord (r : Record Word) : RAMMemory.Record Word :=
  ⟨.write, r.address, r.after, r.tick, 2 * r.address + 1⟩

/-- Two ordinary memory records implementing one four-word before/after probe. -/
def pair (r : Record Word) : List (RAMMemory.Record Word) :=
  [inputRecord r, outputRecord r]

/-- Checking all expanded read/write pairs from a memory is equivalent to checking the probes. -/
theorem memoryCheck_pair (rs : List (Record Word)) (m : ℕ → Word) :
    RAMMemory.ReadsCorrect m (rs.flatMap pair) ↔ MemoryCheck m rs := by
  induction rs generalizing m with
  | nil => rfl
  | cons r rs ih =>
    have hread : RAMMemory.afterRecord m (inputRecord r) = m := rfl
    have hwrite : RAMMemory.afterRecord m (outputRecord r) = Function.update m r.address r.after := rfl
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append, RAMMemory.ReadsCorrect,
      hread, hwrite, ih, MemoryCheck]
    simp [inputRecord, outputRecord]

private theorem neighborCheck_pair [Zero Word] (rs : List (Record Word)) (p : Option (Record Word)) :
    RAMMemory.PredecessorCheck (p.map outputRecord) (rs.flatMap pair) ↔ NeighborCheck p rs := by
  induction rs generalizing p with
  | nil => rfl
  | cons r rs ih =>
    have h : RAMMemory.PredecessorCheck (some (outputRecord r)) (rs.flatMap pair) ↔
        NeighborCheck (some r) rs := ih (some r)
    simp only [List.flatMap_cons, pair, List.cons_append, List.nil_append,
      RAMMemory.PredecessorCheck, h, NeighborCheck]
    cases p <;> simp [inputRecord, outputRecord, RAMMemory.previousValue, previousWord]
    tauto

/-- Read/write expansion preserves strict chronological ordering, including initializations. -/
theorem pair_chronological {rs : List (Record Word)} (h : Chronological rs) :
    RAMMemory.Chronological (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

private theorem pair_addressSorted {rs : List (Record Word)} (h : AddressSorted rs) :
    RAMMemory.AddressSorted (rs.flatMap pair) := by
  induction rs with
  | nil => exact .nil
  | cons r rs ih =>
    obtain ⟨hr, ht⟩ := List.pairwise_cons.mp h
    apply List.pairwise_append.mpr
    refine ⟨?_, ih ht, ?_⟩
    · simp [pair, inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex]
    · intro a ha b hb
      obtain ⟨s, hs, hb⟩ := List.mem_flatMap.mp hb
      have hrs := hr s hs
      simp [pair] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        simp [inputRecord, outputRecord, RAMMemory.Record.timestamp, Prod.Lex.toLex_lt_toLex] <;>
        omega

/-- For the paper's four-word records the address-local tests recover every previous word,
including the word overwritten by a write. -/
theorem neighborCheck_iff_memoryCheck [Zero Word] {chron sorted : List (Record Word)}
    (hp : chron.Perm sorted) (ht : Chronological chron) (ha : AddressSorted sorted) :
    NeighborCheck none sorted ↔ MemoryCheck (fun _ => 0) chron := by
  exact (neighborCheck_pair sorted none).symm.trans
    ((RAMMemory.predecessorCheck_iff_readsCorrect (hp.flatMap fun _ _ => .refl _)
      (pair_chronological ht) (pair_addressSorted ha)).trans (memoryCheck_pair ..))

/-- A fixed path specifies each address and the word to be written, if any. -/
structure Access (Word : Type*) where
  /-- Address read or written. -/
  address : ℕ
  /-- Logical time of this probe. -/
  tick : ℕ
  /-- A present value overwrites the word; an absent value denotes a read. -/
  write : Option Word

/-- Fill a record using a local guess for the previous word. -/
def Access.record (e : Access Word) (v : Word) : Record Word :=
  ⟨e.address, e.tick, v, e.write.getD v⟩

/-- Local instruction checks fix the address, tick and action, leaving the old word to be checked. -/
def Matches (es : List (Access Word)) (rs : List (Record Word)) : Prop :=
  List.Forall₂ (fun (e : Access Word) (r : Record Word) => r = e.record r.before) es rs

/-- The records obtained by executing a fixed path from memory `m`. -/
def transcript (m : ℕ → Word) : List (Access Word) → List (Record Word)
  | [] => []
  | e :: es =>
    let r := e.record (m e.address)
    r :: transcript (Function.update m r.address r.after) es

/-- Every chronological execution supplies all the locally prescribed fields. -/
theorem matches_transcript (m : ℕ → Word) (es : List (Access Word)) :
    Matches es (transcript m es) := by
  induction es generalizing m with
  | nil => exact .nil
  | cons e es ih => exact .cons rfl (ih _)

/-- Given the locally prescribed memory actions, a passing chronological transcript is unique. -/
theorem memoryCheck_iff_transcript {es : List (Access Word)} {rs : List (Record Word)}
    (h : Matches es rs) (m : ℕ → Word) : MemoryCheck m rs ↔ rs = transcript m es := by
  induction h generalizing m with
  | nil => simp [MemoryCheck, transcript]
  | @cons e r es rs he _ ih =>
    change r = e.record r.before at he
    constructor
    · rintro ⟨hbefore, hrest⟩
      have hr : r = e.record (m e.address) := by
        have haddr : r.address = e.address := congrArg Record.address he
        exact he.trans (congrArg e.record (hbefore.trans (congrArg m haddr)))
      rw [transcript, ← hr, ih _ |>.mp hrest]
    · intro eqs
      have hr := (List.cons.inj eqs).1
      refine ⟨?_, (ih _).mpr ?_⟩
      · rw [hr]; rfl
      · simpa only [hr] using (List.cons.inj eqs).2

/-- A padding slot compares above occupied slots, with deterministic payload tie-breaking. -/
structure Slot (Word : Type*) where
  /-- The four-word record, or the unique empty slot. -/
  record : Option (Record Word)

/-- Primary address-time key, then previous and resulting words, with padding last. -/
def Slot.code (s : Slot Word) : WithTop (Lex (Lex (ℕ × ℕ) × Lex (Word × Word))) :=
  match s.record with
  | none => ⊤
  | some r => ↑(toLex (toLex (r.address, r.tick), toLex (r.before, r.after)))

private theorem slot_injective : Function.Injective (@Slot.code Word) := by
  rintro ⟨a⟩ ⟨b⟩ h
  cases a with
  | none => cases b <;> simp_all [Slot.code]
  | some r =>
    cases b with
    | none => simp [Slot.code] at h
    | some s =>
      cases r; cases s; simp_all [Slot.code]

instance [LinearOrder Word] : LinearOrder (Slot Word) := LinearOrder.lift' Slot.code slot_injective

/-- The occupied records on the output wires of the actual ascending Batcher network. -/
def sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    List (Record Word) :=
  (List.ofFn (RAMSort.sort b true xs)).filterMap Slot.record

private theorem perm_sortedRecords [LinearOrder Word] (b : ℕ) (xs : RAMSort.Wires b (Slot Word)) :
    ((List.ofFn xs).filterMap Slot.record).Perm (sortedRecords b xs) :=
  (RAMSort.sort_perm b true xs).symm.filterMap _

private theorem addressSorted_sortedRecords [LinearOrder Word] {chron : List (Record Word)}
    {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (hp : chron.Perm ((List.ofFn xs).filterMap Slot.record)) (ht : Chronological chron) :
    AddressSorted (sortedRecords b xs) := by
  have hs : (List.ofFn (RAMSort.sort b true xs)).Pairwise (· ≤ ·) := by
    exact List.pairwise_ofFn.mpr fun _ _ h => RAMSort.sort_monotone _ _ h.le
  have hweak : (sortedRecords b xs).Pairwise fun r s =>
      r.address < s.address ∨ r.address = s.address ∧ r.tick ≤ s.tick := by
    apply hs.filterMap Slot.record
    rintro ⟨x⟩ ⟨y⟩ h r hxr s hys
    change x = some r at hxr
    change y = some s at hys
    subst x; subst y
    change Slot.code ⟨some r⟩ ≤ Slot.code ⟨some s⟩ at h
    simp only [Slot.code, WithTop.coe_le_coe,
      Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex] at h
    rcases h with ha | ⟨ha, _⟩
    · omega
    · have he := congrArg ofLex ha
      exact Or.inr ⟨congrArg Prod.fst he, (congrArg Prod.snd he).le⟩
  let key (r : Record Word) := (r.address, r.tick)
  have hn : (chron.map key).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact ht.imp fun hr he => by
      have h₁ := congrArg Prod.fst he
      have h₂ := congrArg Prod.snd he
      simp only [key] at h₁ h₂
      omega
  have hn' := ((hp.trans (perm_sortedRecords b xs)).map key).nodup_iff.mp hn
  have hne := List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp hn')
  exact (hweak.and hne).imp fun ⟨hw, hd⟩ => hw.imp_right fun ⟨ha, ht'⟩ =>
    ⟨ha, lt_of_le_of_ne ht' fun he => hd (Prod.ext ha he)⟩

/-- The valid order of probes in a path. Distinct initialization addresses may share tick zero. -/
def Timed (es : List (Access Word)) : Prop :=
  (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·)

/-- The timestamps and addresses on a matching record trace inherit the instruction order. -/
theorem chronological_of_matches {es : List (Access Word)} {rs : List (Record Word)}
    (he : Matches es rs) (ht : Timed es) : Chronological rs := by
  have keys : (rs.map fun r => toLex (r.tick, r.address)) = es.map fun e => toLex (e.tick, e.address) := by
    clear ht
    induction he with
    | nil => rfl
    | cons h _ ih =>
      simp only [List.map_cons, ih, List.cons.injEq, and_true]
      rw [h]
      rfl
  change (es.map fun e => toLex (e.tick, e.address)).Pairwise (· < ·) at ht
  rw [← keys] at ht
  exact (List.pairwise_map.mp ht).imp fun h => Prod.Lex.toLex_lt_toLex.mp h

/-- Running the actual Batcher network and testing its neighbors accepts precisely the unique
transcript of the specified path, even when the physical inputs are arbitrarily interleaved
among processors and padded with empty records. -/
theorem sortedCheck_iff_transcript [LinearOrder Word] [Zero Word] {es : List (Access Word)}
    {rs : List (Record Word)} {b : ℕ} {xs : RAMSort.Wires b (Slot Word)}
    (he : Matches es rs) (ht : Timed es)
    (hp : rs.Perm ((List.ofFn xs).filterMap Slot.record)) :
    NeighborCheck none (sortedRecords b xs) ↔ rs = transcript (fun _ => 0) es :=
  let hchron := chronological_of_matches he ht
  (neighborCheck_iff_memoryCheck (hp.trans (perm_sortedRecords b xs)) hchron
    (addressSorted_sortedRecords hp hchron)).trans (memoryCheck_iff_transcript he _)

private theorem exists_padded_input {rs : List (Record Word)} {b : ℕ} (hfit : rs.length ≤ 2 ^ b) :
    ∃ xs : RAMSort.Wires b (Slot Word), (List.ofFn xs).filterMap Slot.record = rs := by
  let padded := rs.map (fun r => Slot.mk (some r)) ++ List.replicate (2 ^ b - rs.length) ⟨none⟩
  have hlen : padded.length = 2 ^ b := by simp [padded, Nat.add_sub_cancel' hfit]
  let xs : RAMSort.Wires b (Slot Word) := fun i => padded[i.val]'(by rw [hlen]; exact i.isLt)
  have hraw : List.ofFn xs = padded := by
    apply List.ext_getElem
    · simp [hlen]
    · intro i hi hi'
      simp [xs]
  refine ⟨xs, ?_⟩
  rw [hraw]
  simp [padded, List.filterMap_map]

/-- For every timed path that fits in the padded array there is exactly one chronological
list of previous and resulting words with a successful sort and local neighbor checks. -/
theorem existsUnique_sorted_transcript [LinearOrder Word] [Zero Word] (es : List (Access Word))
    {b : ℕ} (ht : Timed es) (hfit : es.length ≤ 2 ^ b) :
    ∃! rs, Matches es rs ∧ ∃ xs : RAMSort.Wires b (Slot Word),
      rs.Perm ((List.ofFn xs).filterMap Slot.record) ∧ NeighborCheck none (sortedRecords b xs) := by
  let rs := transcript (fun _ => 0) es
  have hm : Matches es rs := matches_transcript ..
  obtain ⟨xs, hxs⟩ := exists_padded_input (hm.length_eq ▸ hfit)
  refine ⟨rs, ⟨hm, xs, hxs ▸ .refl _, ?_⟩, ?_⟩
  · exact (sortedCheck_iff_transcript hm ht (hxs ▸ .refl _)).mpr rfl
  · rintro candidate ⟨hlocal, ys, hperm, hcheck⟩
    exact (sortedCheck_iff_transcript hlocal ht hperm).mp hcheck

/-- Each prescribed input word occupies its own address, with timestamp zero. -/
def initialization (S : ℕ) (header : ℕ → Word) : List (Access Word) :=
  (List.range S).map fun a => ⟨a, 0, some (header a)⟩

/-- Time-zero initialization can precede any correctly ordered trace beginning at tick one. -/
theorem timed_initialization {S : ℕ} {header : ℕ → Word} {es : List (Access Word)}
    (ht : Timed es) (hpos : ∀ e ∈ es, 0 < e.tick) : Timed (initialization S header ++ es) := by
  simp only [Timed, List.map_append, List.pairwise_append, initialization, List.map_map]
  refine ⟨?_, ht, ?_⟩
  · apply List.pairwise_map.mpr
    exact List.pairwise_lt_range.imp fun h => by simpa [Prod.Lex.toLex_lt_toLex] using h
  · intro x hx y hy
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hy
    exact Prod.Lex.toLex_lt_toLex.mpr (Or.inl (hpos e he))

/-- Initialization claims zero even on writes and installs precisely the prescribed header.
All subsequent records start from that memory. -/
theorem transcript_initialization [Zero Word] (S : ℕ) (header : ℕ → Word) (es : List (Access Word)) :
    transcript (fun _ => 0) (initialization S header ++ es) =
      (List.range S).map (fun a => ⟨a, 0, 0, header a⟩) ++
        transcript (RAMMemory.initialMemory S header) es := by
  induction S generalizing es with
  | zero =>
    have hm : RAMMemory.initialMemory 0 header = fun _ => 0 := by
      funext a
      simp [RAMMemory.initialMemory]
    simp [initialization, hm]
  | succ S ih =>
    have hinit : initialization (S + 1) header =
        initialization S header ++ [⟨S, 0, some (header S)⟩] := by
      simp [initialization, List.range_succ]
    have hm : Function.update (RAMMemory.initialMemory S header) S (header S) =
        RAMMemory.initialMemory (S + 1) header := by
      funext a
      by_cases ha : a = S
      · subst a; simp [RAMMemory.initialMemory]
      · have hlt : a < S + 1 ↔ a < S := by omega
        simp [Function.update_of_ne ha, RAMMemory.initialMemory, hlt]
    rw [hinit, List.append_assoc, ih, List.range_succ]
    simp [transcript, Access.record, RAMMemory.initialMemory, hm]

/-- A local subroutine reads `q` consecutive words on its first `q` ticks.
The remaining tick of its `q+1` charge emits no memory record. -/
def readBurst (a t : ℕ) : ℕ → List (Access Word)
  | 0 => []
  | q + 1 => ⟨a, t, none⟩ :: readBurst (a + 1) (t + 1) q

/-- Consecutive subroutine reads preserve memory, including the words visible to following
instructions. The returned record at offset `i` contains exactly the word at `a+i`. -/
theorem transcript_readBurst (m : ℕ → Word) (a t q : ℕ) (es : List (Access Word)) :
    transcript m (readBurst a t q ++ es) =
      (List.ofFn fun i : Fin q => ⟨a + i.val, t + i.val, m (a + i.val), m (a + i.val)⟩) ++
        transcript m es := by
  induction q generalizing a t with
  | zero => simp [readBurst]
  | succ q ih =>
    rw [List.ofFn_succ]
    simp [readBurst, transcript, Access.record, Function.update_eq_self, ih,
      Nat.add_assoc, Nat.add_comm 1]

end TeamRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamProbeWordLift

/-! # Appending a high zero bit to a physical RAM operand

Every read/write sort pair uses an extra phase bit in its address ordinal. The
ordinary RAM still has its full address space. Before staging the five sorter
words, a fixed table overwrites each scratch copy of a RAM operand by its exact
zero extension. Both the source and all unrelated stacks are preserved.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamProbeEmit

open VPVNP RAMTape SuccessorFields SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Clear the old copy, push its high zero, then prepend the low bits of the unchanged source. -/
def extendWord (src dst tmp : K) : FiniteRoutine K :=
  ((clear dst).followedBy (FiniteRoutine.ofRoutine (Routine.push dst false))).followedBy
    (prependCopy src dst tmp)

/-- Bit-exact zero extension. The width of the RAM word affects only the execution time. -/
theorem extendWord_runs (src dst tmp : K) (hsd : src ≠ dst) (hst : src ≠ tmp) (hdt : dst ≠ tmp)
    (s : Stacks K) (hs : s tmp = []) :
    (extendWord src dst tmp).Runs ((s dst).length + 5*(s src).length + 4) s
      (Function.update s dst (s src ++ [false])) := by
  let u := Function.update s dst []
  let v := Function.update s dst [false]
  have a := clear_runs dst s
  have b : (FiniteRoutine.ofRoutine (Routine.push dst false)).Runs 1 u v := by
    change (Routine.push dst false).Runs _ _ _
    simpa [u, v, Function.update_idem] using Routine.runs_push dst false u
  have c := prependCopy_runs src dst tmp hsd hst hdt v (by simpa [v, hdt.symm] using hs)
  simpa only [extendWord, u, v, Function.update_of_ne hsd, Function.update_self, Function.update_idem,
    show (s dst).length+1+1+(5*(s src).length+2) = (s dst).length+5*(s src).length+4 by omega] using
      (a.followedBy b).followedBy c

/-- Straight-line table of zero extensions, one per operand. -/
def extendAll {ι : Type} (tmp : K) (src dst : ι → K) : List ι → FiniteRoutine K
  | [] => .ret
  | k :: ks => (extendWord (src k) (dst k) tmp).followedBy (extendAll tmp src dst ks)

end TeamProbeEmit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TeamWordAssignments

/-! # Overwriting words between the RAM registers and physical probe slots

Clearing the destination and prepending a preserved source copies one complete word in
its original little-endian order. Sequencing the copies leaves the common scratch empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamWords

open VPVNP.RAMTape VPVNP.SliceArithmetic.CallClear

variable {K : Type} [DecidableEq K]

/-- Overwrite a separate destination by the complete source word. -/
def assign (src dst tmp : K) : FiniteRoutine K :=
  (clear dst).followedBy (SuccessorFields.prependCopy src dst tmp)

/-- A complete copy is linear in the old destination length and source word width. -/
theorem assign_runs (src dst tmp : K) (hd : src ≠ dst) (ht : src ≠ tmp) (dt : dst ≠ tmp)
    (s : Stacks K) (blank : s tmp = []) :
    (assign src dst tmp).Runs ((s dst).length + 5*(s src).length + 3) s
      (Function.update s dst (s src)) := by
  have a := clear_runs dst s
  have b := SuccessorFields.prependCopy_runs src dst tmp hd ht dt (Function.update s dst [])
    (by simpa [dt.symm] using blank)
  simpa only [assign, Function.update_of_ne hd, Function.update_self, Function.update_idem, List.append_nil,
    show (s dst).length + 1 + (5*(s src).length+2) = (s dst).length+5*(s src).length+3 by omega] using
    a.followedBy b

end TeamWords

end BorderVNP
end Computability
end OAI

end
