module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Topology.Algebra.ConstMulAction
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Order.Fin.Tuple
public import Mathlib.Tactic
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.FinRange
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import OAI.Computability.VPVNP.WireCATZero
public import OAI.Computability.VPVNP.MotifBase
public import OAI.Computability.BorderVNP.PlaneProof.S0000

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochStep

/-!
# Quantitative estimates for one combining step

These are the two estimates in (6.3). Their inputs separate the profile's
geometric saving, the finite-motion mean estimate, and the deviations bounded
in (6.2). In particular the error from integer pooling is divided by the
number of packs. The concentration estimate allows new incidences to be
duplicated among boundedly many neighboring tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {T B J : Type*} [Fintype T] [Fintype B] [Fintype J] [Nonempty J]

/-- The length estimate in (6.3), retaining the precise pooling cost and the
weighted variation constant for the actual bin arrays. -/
theorem normalized_length_saving (A : J → Equiv.Perm (T × B)) (length : T × B → ℝ)
    {h : ℝ} (hlen : ∀ b, 0 ≤ length b ∧ length b ≤ h) (hh : 0 ≤ h)
    (hpres : ∀ j b, length (A j b) = length b)
    (counts : T × B → ℕ) (mean : T × B → ℝ) {K ν W out err : ℝ} (hK : 0 < K) (hν : 0 ≤ ν)
    {m : ℕ} (hm : 0 < m)
    (hmean : W / 2 ≤ matchedLength A length mean)
    (hdev : Real.sqrt (Fintype.card T) *
        Real.sqrt (binEnergy (fun b => counts b / K - mean b)) ≤ err)
    (hsave : out / K ≤ W - ν * ((∑ b, length b * pooledBits m (fun j => counts (A j b))) / K)) :
    out / K ≤ (1 - ν / 2) * W +
        ν * (Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err))) +
        ν * ((∑ b, length b * (Fintype.card J * m : ℕ)) / K) := by
  let s : T × B → ℝ := fun b => counts b / K
  let error := fun b => s b - mean b
  let pooled := ∑ b, length b * pooledBits m (fun j => counts (A j b))
  let loss := ∑ b, length b * (Fintype.card J * m : ℕ)
  have herr : (∑ b, |error b|) ≤ Real.sqrt (Fintype.card B) * err :=
    (tile_l1_le error).trans (mul_le_mul_of_nonneg_left hdev (Real.sqrt_nonneg _))
  have htotal : (∑ b, length b * |error b|) ≤ h * (Real.sqrt (Fintype.card B) * err) := by
    calc
      _ ≤ ∑ b, h * |error b| := sum_le_sum fun b _ =>
        mul_le_mul_of_nonneg_right (hlen b).2 (abs_nonneg _)
      _ = h * ∑ b, |error b| := (mul_sum _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left herr hh
  have hlip := matchedLength_lipschitz A length s mean (fun b => (hlen b).1) hpres
  have hdiff := (abs_le.mp hlip).1
  have hweight := mul_le_mul_of_nonneg_left htotal
    (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
  have hmatch : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) ≤
      matchedLength A length s := by
    change _ ≤ Fintype.card J * ∑ b, length b * |s b - mean b| at hlip
    dsimp [error] at hweight
    linarith
  have hpool := pooledLength_loss_le A length counts hm (fun b => (hlen b).1)
  change matchedLength A length (fun b => counts b) - pooled ≤ loss at hpool
  have hscaled := div_le_div_of_nonneg_right hpool hK.le
  rw [sub_div, ← matchedLength_div A length (fun b => (counts b : ℝ)) hK.le] at hscaled
  have hcombined : W / 2 - Fintype.card J * (h * (Real.sqrt (Fintype.card B) * err)) -
      loss / K ≤ pooled / K := by
    change matchedLength A length s - pooled / K ≤ loss / K at hscaled
    linarith
  have hweighted := mul_le_mul_of_nonneg_left hcombined hν
  change out / K ≤ W - ν * (pooled / K) at hsave
  change out / K ≤ (1 - ν / 2) * W + _ + ν * (loss / K)
  linarith

private theorem sqrt_binEnergy_triangle {α : Type*} [Fintype α] (x y : α → ℝ) :
    Real.sqrt (binEnergy (fun a => x a + y a)) ≤
      Real.sqrt (binEnergy x) + Real.sqrt (binEnergy y) := by
  have hx : 0 ≤ binEnergy x := sum_nonneg fun a _ => sq_nonneg (x a)
  have hy : 0 ≤ binEnergy y := sum_nonneg fun a _ => sq_nonneg (y a)
  have hid : binEnergy (fun a => x a + y a) = binEnergy x + binEnergy y + 2 * ∑ a, x a * y a := by
    simp only [binEnergy, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro a _
    ring
  have hxy := Real.sum_mul_le_sqrt_mul_sqrt univ x y
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  rw [hid]
  change _ ≤ Real.sqrt (binEnergy x) * Real.sqrt (binEnergy y) at hxy
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- The concentration estimate in (6.3) for profile replacements with
bounded neighboring source and output tiles. -/
theorem normalized_concentration [DecidableEq (T × B)]
    (near : T → Finset (T × B)) (s g : T × B → ℝ) (new : T → ℝ)
    (fanIn fanOut : ℕ) {W err : ℝ} (hnew : ∀ t, 0 ≤ new t)
    (hload : ∀ t, new t ≤ ∑ b ∈ near t, s b)
    (hIn : ∀ t, (near t).card ≤ fanIn)
    (hOut : ∀ b, (univ.filter fun t => b ∈ near t).card ≤ fanOut)
    (hmean : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ W)
    (hdev : Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy (fun b => s b - g b)) ≤ err) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy new) ≤
      Real.sqrt ((fanIn : ℝ) * fanOut) * (W + err) := by
  have hloc := sum_sq_locality near s new fanIn fanOut hnew hload hIn hOut
  change binEnergy new ≤ _ * binEnergy s at hloc
  have hs := Real.sqrt_le_sqrt hloc
  rw [Real.sqrt_mul (by positivity)] at hs
  have htri := sqrt_binEnergy_triangle g (fun b => s b - g b)
  simp only [add_sub_cancel] at htri
  calc
    _ ≤ Real.sqrt (Fintype.card T) * (Real.sqrt ((fanIn : ℝ) * fanOut) * Real.sqrt (binEnergy s)) :=
      mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt ((fanIn : ℝ) * fanOut) * (Real.sqrt (Fintype.card T) *
        (Real.sqrt (binEnergy g) + Real.sqrt (binEnergy (fun b => s b - g b)))) := by
      rw [mul_left_comm]
      gcongr
    _ ≤ _ := by rw [mul_add]; exact mul_le_mul_of_nonneg_left (add_le_add hmean hdev) (Real.sqrt_nonneg _)

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenStageBounds

/-!
# Uniformizing the coefficients of the finitely many shortening stages

The contraction factor is fixed by the crossing before the number of
rounds is chosen. Each subsequent preparation may enlarge the other
coefficient in (6.3). Summing these nonnegative coefficients after the
rounds have been prepared gives a uniform constant before the fan-in
and starting cover depth are chosen.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology Finset

/-- Equation (6.3) on each node, with a separate coefficient for each of
the finitely many prepared relative catalogs. -/
def Batch.StageBounds {k b : ℕ} (T : Batch k) (hk : 0 < k) (r V : ℝ)
    (C : Fin b → ℝ) : Prop :=
  ∀ i : Fin b, ∀ p : T.Packs (i.val + 1),
    let W := (∑ j, T.length (T.child p j)) / k
    let X := univ.sup' ⟨⟨0, hk⟩, mem_univ _⟩ fun j => T.concentration (T.child p j)
    T.length p / k ≤ r * W + C i * (Real.sqrt k)⁻¹ * X + C i * V ∧
    T.concentration p / k ≤ C i * (W + (Real.sqrt k)⁻¹ * X)

/-- Stage-by-stage estimates imply the hypothesis of the envelope iteration
uniformly over the children and all realized profile branches. -/
theorem Batch.estimates_of_stages {k b : ℕ} (T : Batch k) {hk : 0 < k} {r V : ℝ}
    (hV : 0 ≤ V) {C : Fin b → ℝ} (hC : ∀ i, 0 ≤ C i)
    (hpos : ∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p)
    (hstep : T.StageBounds hk r V C) : T.Estimates hk b r (∑ i, C i) V := by
  intro j hj p
  let i : Fin b := ⟨j,hj⟩
  obtain ⟨hw,hx⟩ := hstep i p
  have hc : C i ≤ ∑ i, C i := single_le_sum (f := C) (fun i _ => hC i) (mem_univ _)
  have ht : 0 ≤ (Real.sqrt k)⁻¹ := by positivity
  have ha : 0 ≤ (∑ a, T.length (T.child p a)) / k :=
    div_nonneg (sum_nonneg fun a _ => (hpos _ hj _).1) (Nat.cast_nonneg _)
  let zero : Fin k := ⟨0,hk⟩
  have hm : 0 ≤ univ.sup' ⟨zero, mem_univ _⟩ fun a => T.concentration (T.child p a) :=
    ((hpos _ hj (T.child p zero)).2).trans (le_sup' (fun a => T.concentration (T.child p a)) (mem_univ zero))
  exact ⟨hw.trans (add_le_add (add_le_add_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc ht) hm) _)
    (mul_le_mul_of_nonneg_right hc hV)),
    hx.trans (mul_le_mul_of_nonneg_right hc (add_nonneg ha (mul_nonneg ht hm)))⟩

/-- Finite-stage version of Lemma 6.1's arithmetic. The radius and saving
from the fixed crossing determine a single contraction; the round count
is chosen before all coefficients from the relative catalogs and motions. -/
theorem exists_epoch_of_stage_bounds {ν L A : ℝ} (hν : 0 < ν) (hL : 0 ≤ L) (hA : 0 ≤ A) :
    let r := max 0 (1-(ν/2)/2)
    ∃ b : ℕ, 0 < b ∧ ∀ (C : Fin b → ℝ) (Cin Cout : ℝ),
      (∀ i, 0 ≤ C i) → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ k : ℕ in atTop, ∃ hk : 0 < k, ∀ (T : Batch k) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          (∀ j < b, ∀ p : T.Packs j, 0 ≤ T.length p ∧ 0 ≤ T.concentration p) →
          T.StageBounds hk r V C →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (k : ℝ)^b ≤
              M / 2 + E * V := by
  intro r
  have hr : 0 ≤ r := le_max_left ..
  have hr' : r < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨b,hb,bound⟩ := exists_shortening_epoch hr hr' hL hA
  refine ⟨b,hb,?_⟩
  intro C Cin Cout hC hin hout
  obtain ⟨weight,hw,E,hE,event⟩ := bound (∑ i, C i) Cin Cout (sum_nonneg fun i _ => hC i) hin hout
  refine ⟨weight,hw,E,hE,?_⟩
  filter_upwards [event] with k h
  obtain ⟨hk,h⟩ := h
  refine ⟨hk,?_⟩
  intro T M V hM hV hpos step input
  exact h T M V hM hV (T.estimates_of_stages hV hC hpos step) input

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochSignedGroup

/-!
# The finite group permuting direction bins

A signed coordinate permutation chooses an underlying permutation of factor
addresses and a sign in each factor. These transformations form a finite
group of continuous isometries on the product tangent space, containing
the specific operators `A_j` of the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped Classical

variable {I : Type*} [Fintype I]

private def signed (b : Bool) (z : ℂ) : ℂ := if b then -z else z

private theorem signed_xor (b c : Bool) (z : ℂ) :
    signed b (signed c z) = signed (b ^^ c) z := by cases b <;> cases c <;> simp [signed]

private theorem signed_twice (b : Bool) (z : ℂ) : signed b (signed b z) = z := by
  cases b <;> simp [signed]

/-- Apply a signed permutation to all tangent components. -/
def factorPerm (e : Equiv.Perm I) (s : I → Bool) : Equiv.Perm (PiLp 2 fun _ : I => ℂ) where
  toFun v := WithLp.toLp 2 fun i => signed (s i) (v (e i))
  invFun v := WithLp.toLp 2 fun i => signed (s (e.symm i)) (v (e.symm i))
  left_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]
  right_inv v := by ext1 i; change signed _ (signed _ _) = _; simp [signed_twice]

/-- Permuting factors and negating selected components preserves the product distance. -/
theorem factorPerm_isometry (e : Equiv.Perm I) (s : I → Bool) :
    Isometry (factorPerm e s) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2, PiLp.dist_eq_of_L2]
  congr 1
  trans ∑ i, dist (x (e i)) (y (e i)) ^ 2
  · apply Finset.sum_congr rfl
    intro i _
    change dist (signed (s i) _) (signed (s i) _) ^ 2 = _
    cases hs : s i <;> simp [signed]
  · exact Equiv.sum_comp e (fun i => dist (x i) (y i)^2)

/-- The subgroup of all signed factor permutations acting on actual tangent
vectors. Identical permutations of the tangent space are identified. -/
def signedFactorGroup (I : Type*) : Subgroup (Equiv.Perm (PiLp 2 fun _ : I => ℂ)) where
  carrier := {f | ∃ e : Equiv.Perm I, ∃ s : I → Bool, f = factorPerm e s}
  one_mem' := ⟨Equiv.refl I, fun _ => false, by ext v i; rfl⟩
  mul_mem' := by
    rintro _ _ ⟨e,s,rfl⟩ ⟨f,t,rfl⟩
    refine ⟨e.trans f, fun i => s i ^^ t (e i), ?_⟩
    ext v i
    exact congrArg (fun z : ℂ => z) (signed_xor (s i) (t (e i)) (v (f (e i))))
  inv_mem' := by
    rintro _ ⟨e,s,rfl⟩
    exact ⟨e.symm, fun i => s (e.symm i), Equiv.ext (fun _ => rfl)⟩

/-- The factor group is a finite image of the permutations and Boolean sign lists. -/
instance : Finite (signedFactorGroup I) := by
  let make (es : Equiv.Perm I × (I → Bool)) : signedFactorGroup I :=
    ⟨factorPerm es.1 es.2, ⟨es.1, es.2, rfl⟩⟩
  apply Finite.of_surjective make
  intro g
  obtain ⟨e,s,hs⟩ := g.property
  exact ⟨(e,s), Subtype.ext hs.symm⟩

/-- Every element of the finite factor group acts isometrically. -/
theorem signedFactorGroup_isometry (g : signedFactorGroup I) :
    Isometry (fun x : PiLp 2 (fun _ : I => ℂ) => g • x) := by
  obtain ⟨e,s,hs⟩ := g.property
  change Isometry g.val
  rw [hs]
  exact factorPerm_isometry _ _

instance : ContinuousConstSMul (signedFactorGroup I) (PiLp 2 fun _ : I => ℂ) :=
  ⟨fun g => (signedFactorGroup_isometry g).continuous⟩

/-- Each orthogonalizing operator `A_j` is an element of this finite group. -/
theorem exists_signedFactor_smul {D : ℕ} (j : Fin D) :
    ∃ g : signedFactorGroup (Cube D), ∀ x : Direction D ℂ, g • x = signedFlip j x := by
  classical
  let flipj : Equiv.Perm (Cube D) := {
    toFun := flip j
    invFun := flip j
    left_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h]
    right_inv := fun x => by ext k; by_cases h : k = j <;> simp [flip, h] }
  let sign (i : Cube D) := decide (prefixSign j i = -1)
  refine ⟨⟨factorPerm flipj sign, ⟨flipj, sign, rfl⟩⟩, ?_⟩
  intro x
  ext1 i
  change signed (sign i) (x (flip j i)) = prefixSign j i • x (flip j i)
  have hsq : (prefixSign j i)^2 = 1 := by
    simpa only [pow_two] using prefixSign_sq j i
  have hor : prefixSign j i = -1 ∨ prefixSign j i = 1 := by
    have hz : (prefixSign j i - 1) * (prefixSign j i + 1) = 0 := by nlinarith only [hsq]
    rcases mul_eq_zero.mp hz with h | h <;> [right; left] <;> linarith
  rcases hor with h | h <;> norm_num [sign, h, signed]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochMixingError

/-!
# From finite-motion errors on individual segments to matched mean length

The finite motion table approximates the ideal bin law separately for each
original segment. A bin retains that segment's length. Hence the weighted
total variation of the count vector is bounded by the sum of the individual
variation errors times their respective widths and lengths. No independence
among segments within a pack is used.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {W B J : Type*} [Fintype W] [Fintype B] [Fintype J] [Nonempty J]

/-- Expected bin counts for a finite set of weighted segments. -/
noncomputable def binCounts (width : W → ℝ) (law : W → B → ℝ) (b : B) : ℝ :=
  ∑ w, width w * law w b

/-- The weighted variation of the whole-pack means is at most the sum of
the single-segment variations. -/
theorem binCounts_variation (width wireLength : W → ℝ) (binLength : B → ℝ)
    (p q : W → B → ℝ) {δ : ℝ} (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w)
    (hb : ∀ b, 0 ≤ binLength b)
    (hsupp : ∀ w b, p w b ≠ q w b → binLength b = wireLength w)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ δ) :
    ∑ b, binLength b * |binCounts width p b - binCounts width q b| ≤
      δ * ∑ w, width w * wireLength w := by
  have hbin (b : B) : |binCounts width p b - binCounts width q b| ≤
      ∑ w, width w * |p w b - q w b| := by
    simp only [binCounts, ← sum_sub_distrib, ← mul_sub]
    exact (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl (fun w _ => by
      rw [abs_mul, abs_of_nonneg (hw w)]))
  calc
    _ ≤ ∑ b, binLength b * ∑ w, width w * |p w b - q w b| :=
      sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hbin b) (hb b)
    _ = ∑ w, width w * wireLength w * ∑ b, |p w b - q w b| := by
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro w _
      apply sum_congr rfl
      intro b _
      by_cases he : p w b = q w b
      · simp [he]
      · rw [hsupp w b he]; ring
    _ ≤ ∑ w, width w * wireLength w * δ := sum_le_sum fun w _ =>
      mul_le_mul_of_nonneg_left (hclose w) (mul_nonneg (hw w) (hl w))
    _ = _ := by rw [← sum_mul, mul_comm]

/-- Full weighted mean length is preserved when the law for each segment
is supported on bins of its own length. -/
theorem binCounts_length (width wireLength : W → ℝ) (binLength : B → ℝ)
    (q : W → B → ℝ) (hprob : ∀ w, ∑ b, q w b = 1)
    (hsupp : ∀ w b, q w b ≠ 0 → binLength b = wireLength w) :
    ∑ b, binLength b * binCounts width q b = ∑ w, width w * wireLength w := by
  simp_rw [binCounts, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro w _
  calc
    _ = ∑ b, (width w * wireLength w) * q w b := by
      apply sum_congr rfl
      intro b _
      by_cases h : q w b = 0
      · simp [h]
      · rw [hsupp w b h]; ring
    _ = _ := by rw [← mul_sum, hprob, mul_one]

/-- If every finite motion law approximates the invariant ideal law to
variation at most `1/(2D)`, at least half the full mean bit length is matched. -/
theorem half_mean_length_of_wire_mixing (A : J → Equiv.Perm B)
    (width wireLength : W → ℝ) (binLength : B → ℝ) (p q : W → B → ℝ)
    (hw : ∀ w, 0 ≤ width w) (hl : ∀ w, 0 ≤ wireLength w) (hb : ∀ b, 0 ≤ binLength b)
    (hlen : ∀ j b, binLength (A j b) = binLength b) (hprob : ∀ w, ∑ b, q w b = 1)
    (hp : ∀ w b, p w b ≠ 0 → binLength b = wireLength w)
    (hq : ∀ w b, q w b ≠ 0 → binLength b = wireLength w)
    (hinv : ∀ w j b, q w (A j b) = q w b)
    (hclose : ∀ w, ∑ b, |p w b - q w b| ≤ 1 / (2 * Fintype.card J)) :
    (∑ w, width w * wireLength w) / 2 ≤ matchedLength A binLength (binCounts width p) := by
  rw [← binCounts_length width wireLength binLength q hprob hq]
  apply half_length_le_matchedLength A binLength _ (binCounts width q) hb hlen
  · intro j b
    simp [binCounts, hinv]
  · have hsupport (w : W) (b : B) (hne : p w b ≠ q w b) : binLength b = wireLength w := by
      by_cases he : p w b = 0
      · exact hq w b (fun h => hne (he.trans h.symm))
      · exact hp w b he
    have hvar := binCounts_variation width wireLength binLength p q hw hl hb hsupport hclose
    have hmul := mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg (α := ℝ) (Fintype.card J))
    rw [binCounts_length width wireLength binLength q hprob hq]
    apply hmul.trans_eq
    have hD : (Fintype.card J : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    field_simp

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenCubeEnumeration

/-!
# Finite enumeration for product deck samples

The finite-sample theorems for an abstract factor index use classical
decidable equality to enumerate products and permutations. The scope below
selects the same enumeration when specializing those theorems to the actual
Boolean cube. The size of the cube depends on the variable dimension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch.Cube

/-- Use the equality test of the abstract finite-factor motion theorems when
constructing their product and permutation types over the Boolean cube. -/
@[reducible] noncomputable scoped instance (priority := 2000) classicalDecEq (D : ℕ) : DecidableEq (Cube D) :=
  fun a b => Classical.propDecidable (a = b)

end Epoch.Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewIntervals

/-! # Ordered intervals shared by a pair of exterior fields

At offset `j`, the two ends may fall in different blocks of their respective
teams. A public cable is one nonempty intersection with a block at each end.
Its bits retain their original order in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Finset
open scoped Classical

variable {F : Type} {link : ℕ} (start : F → Bool → ℕ) (g : ℕ)

/-- The two site blocks containing offset `j` of a paired field. -/
def blockPair (f : F) (j : Fin link) : ℕ × ℕ :=
  ((start f false + j.val) / g, (start f true + j.val) / g)

/-- Only occupied pairs of site blocks receive a cable. -/
def Pieces (link : ℕ) := Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))

instance [Fintype F] : Fintype (Pieces start g link) :=
  inferInstanceAs (Fintype (Σ f : F, ↥(Finset.univ.image (blockPair (link := link) start g f))))

/-- Offsets in one cable, measured in the original ordered link field. -/
def pieceOffsets (c : Pieces start g link) : Finset (Fin link) :=
  univ.filter fun j => blockPair start g c.1 j = c.2.val

/-- Number of actual bit wires represented by one public cable. -/
def pieceWidth (c : Pieces start g link) : ℕ := (pieceOffsets start g c).card

/-- Every public cable contains at least one bit. -/
theorem pieceWidth_pos (c : Pieces start g link) : 0 < pieceWidth start g c := by
  obtain ⟨j, _, hj⟩ := mem_image.mp c.2.property
  exact card_pos.mpr ⟨j, by simp [pieceOffsets,hj]⟩

/-- Original ordered offset of a particular cable bit. -/
def pieceOffset (c : Pieces start g link) (j : Fin (pieceWidth start g c)) : Fin link :=
  ((pieceOffsets start g c).orderIsoOfFin rfl j).val

/-- Both ends agree on the original order of the bits in a cable. -/
theorem pieceOffset_strictMono (c : Pieces start g link) : StrictMono (pieceOffset start g c) :=
  fun _ _ h => ((pieceOffsets start g c).orderIsoOfFin rfl).strictMono h

/-- Both block addresses are constant throughout an ordered cable. -/
theorem pieceOffset_blocks (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    blockPair start g c.1 (pieceOffset start g c j) = c.2.val :=
  (mem_filter.mp (((pieceOffsets start g c).orderIsoOfFin rfl j).property)).2

/-- Grouping by both endpoint blocks preserves every bit of every field exactly once. -/
noncomputable def pieceBits : (Σ c : Pieces start g link, Fin (pieceWidth start g c)) ≃ F × Fin link where
  toFun x := (x.1.1, pieceOffset start g x.1 x.2)
  invFun x :=
    let c : Pieces start g link := ⟨x.1, ⟨blockPair start g x.1 x.2, mem_image_of_mem _ (mem_univ _)⟩⟩
    ⟨c, ((pieceOffsets start g c).orderIsoOfFin rfl).symm ⟨x.2, by simp [pieceOffsets,c]⟩⟩
  left_inv := by
    rintro ⟨⟨f,⟨p,hp⟩⟩,j⟩
    have he := pieceOffset_blocks start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j
    dsimp only at he ⊢
    generalize hz : pieceOffset start g (⟨f,⟨p,hp⟩⟩ : Pieces start g link) j = z at he ⊢
    subst p
    congr 1
    apply ((pieceOffsets start g _).orderIsoOfFin rfl).injective
    rw [OrderIso.apply_symm_apply]
    exact Subtype.ext hz.symm
  right_inv := by
    rintro ⟨f,j⟩
    simp [pieceOffset]

/-- The cable contains all offsets between any two of its offsets. -/
theorem pieceOffsets_between (c : Pieces start g link) {i j k : Fin link}
    (hi : i ∈ pieceOffsets start g c) (hk : k ∈ pieceOffsets start g c) (hij : i ≤ j) (hjk : j ≤ k) :
    j ∈ pieceOffsets start g c := by
  have h₁ := (mem_filter.mp hi).2
  have h₂ := (mem_filter.mp hk).2
  have ht (s : Bool) : (start c.1 s + i.val)/g = (start c.1 s + j.val)/g := by
    apply Nat.le_antisymm (Nat.div_le_div_right (Nat.add_le_add_left hij _))
    apply (Nat.div_le_div_right (Nat.add_le_add_left hjk _)).trans_eq
    cases s
    · exact congrArg Prod.fst (h₂.trans h₁.symm)
    · exact congrArg Prod.snd (h₂.trans h₁.symm)
  exact mem_filter.mpr ⟨mem_univ _, (Prod.ext (ht false).symm (ht true).symm).trans h₁⟩

/-- All wires meeting one source block fit in its `g` bit slots. -/
theorem pieceWidth_le (hg : 0 < g) (c : Pieces start g link) : pieceWidth start g c ≤ g := by
  let off (j : Fin (pieceWidth start g c)) : Fin g :=
    ⟨(start c.1 false + (pieceOffset start g c j).val) % g, Nat.mod_lt _ hg⟩
  have hinj : Function.Injective off := by
    intro i j h
    have hi := congrArg Prod.fst (pieceOffset_blocks start g c i)
    have hj := congrArg Prod.fst (pieceOffset_blocks start g c j)
    have hdiv := hi.trans hj.symm
    change (start c.1 false + (pieceOffset start g c i).val)/g =
      (start c.1 false + (pieceOffset start g c j).val)/g at hdiv
    have hmod := congrArg Fin.val h
    dsimp [off] at hmod
    have h₁ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c i).val) g
    have h₂ := Nat.div_add_mod' (start c.1 false + (pieceOffset start g c j).val) g
    rw [hdiv,hmod] at h₁
    exact (pieceOffset_strictMono start g c).injective (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective off hinj

/-- Clipped field-relative start and exclusive end for a pair of block records. -/
def pieceBounds (c : Pieces start g link) : ℕ × ℕ :=
  let a := c.2.val.1 * g
  let b := c.2.val.2 * g
  (max (a - start c.1 false) (b - start c.1 true),
    min link (min (a + g - start c.1 false) (b + g - start c.1 true)))

/-- The two endpoint block numbers determine the interval by elementary address
arithmetic, including partial blocks at both ends. -/
theorem mem_pieceBounds (hg : 0 < g) (c : Pieces start g link) (j : Fin link) :
    j ∈ pieceOffsets start g c ↔ (pieceBounds start g c).1 ≤ j.val ∧ j.val < (pieceBounds start g c).2 := by
  simp only [pieceOffsets,mem_filter,mem_univ,true_and,blockPair,Prod.ext_iff,
    Nat.div_eq_iff hg,pieceBounds, max_le_iff,lt_min_iff]
  have := j.isLt
  omega

private def intervalBit (c : Pieces start g link) (j : Fin ((pieceBounds start g c).2 - (pieceBounds start g c).1)) :
    Fin link :=
  ⟨(pieceBounds start g c).1+j.val, by
    have hj := j.isLt
    have h : (pieceBounds start g c).2 ≤ link := Nat.min_le_left _ _
    omega⟩

/-- The public interval width is the difference of its two clipped endpoints. -/
theorem pieceWidth_eq_bounds (hg : 0 < g) (c : Pieces start g link) :
    pieceWidth start g c = (pieceBounds start g c).2 - (pieceBounds start g c).1 := by
  let lo := (pieceBounds start g c).1
  let hi := (pieceBounds start g c).2
  let E : Fin (hi-lo) ≃ ↥(pieceOffsets start g c) := {
    toFun j := ⟨intervalBit start g c j,(mem_pieceBounds _ _ hg _ _).mpr (by
      change lo ≤ lo+j.val ∧ lo+j.val < hi
      have := j.isLt
      omega)⟩
    invFun j := ⟨j.val.val-lo,by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ j.val.val < hi at h
      omega⟩
    left_inv j := Fin.ext (by change lo+j.val-lo = j.val; omega)
    right_inv j := Subtype.ext (Fin.ext (by
      have h := (mem_pieceBounds _ _ hg _ _).mp j.property
      change lo ≤ j.val.val ∧ _ at h
      change lo + (j.val.val-lo) = j.val.val
      omega)) }
  simpa only [pieceWidth,Fintype.card_fin,Fintype.card_coe] using (Fintype.card_congr E).symm

/-- The `j`th shared bit is located by a single addition to the clipped start. -/
theorem pieceOffset_eq_start_add (hg : 0 < g) (c : Pieces start g link) (j : Fin (pieceWidth start g c)) :
    (pieceOffset start g c j).val = (pieceBounds start g c).1 + j.val := by
  let next (i : Fin (pieceWidth start g c)) := intervalBit start g c (Fin.cast (pieceWidth_eq_bounds _ _ hg c) i)
  have belongs (i : Fin (pieceWidth start g c)) : next i ∈ pieceOffsets start g c := by
    apply (mem_pieceBounds _ _ hg _ _).mpr
    change (pieceBounds start g c).1 ≤ (pieceBounds start g c).1+i.val ∧
      (pieceBounds start g c).1+i.val < (pieceBounds start g c).2
    have hi := i.isLt
    have he := pieceWidth_eq_bounds start g hg c
    omega
  have mono : StrictMono next := fun _ _ h => Nat.add_lt_add_left h _
  have he := Finset.orderEmbOfFin_unique (s := pieceOffsets start g c) rfl belongs mono
  exact congrArg Fin.val (congrFun he j).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistogramSum

/-! # Weighted requests in a sorted key table

Source rows sort before every query row of their key. Query rows have weight
zero, so the run total at each query equals the entire fiber sum, even when
several queries read the same key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

/-- Sum of every input record at one dynamic address. -/
def bucket {N : ℕ} (key weight : Fin N → ℕ) (address : ℕ) : ℕ :=
  ∑ u : Fin N, if key u = address then weight u else 0

/-- Reordering records cannot affect their per-address total. -/
theorem bucket_perm {N : ℕ} (key weight : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (a : ℕ) :
    bucket (key ∘ π) (weight ∘ π) a = bucket key weight a :=
  Equiv.sum_comp π (fun u => if key u = a then weight u else 0)

/-- Sort-key order implies address order, since the low tag is a single bit. -/
theorem key_mono {N : ℕ} (key : Fin N → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i => 2*key i + (tag i).toNat) : Monotone key := by
  intro i j hij
  have h := sorted hij
  change 2*key i + (tag i).toNat ≤ 2*key j + (tag j).toNat at h
  cases hi : tag i <;> cases hj : tag j <;> simp [hi, hj] at h <;> omega

/-- Sorted nonnegative prefix sums cannot exceed the full bin. -/
theorem segment_le_bucket {N : ℕ} (key weight : ℕ → ℕ)
    (sorted : Monotone fun i : Fin N => key i.val) (j : Fin N) :
    PackedScan.segmentTotal key weight j.val ≤ bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => sorted
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  exact Finset.sum_le_sum_of_subset (Finset.range_mono j.isLt)

/-- All same-key sources occur by the time the scan reaches a query. Later queries
have zero weight. Thus a single prefix scan supplies all repeated reads. -/
theorem segment_eq_bucket {N : ℕ} (key weight : ℕ → ℕ) (tag : Fin N → Bool)
    (sorted : Monotone fun i : Fin N => 2*key i.val + (tag i).toNat)
    (query_zero : ∀ i, tag i = true → weight i.val = 0)
    (j : Fin N) (hj : tag j = true) :
    PackedScan.segmentTotal key weight j.val = bucket (fun i : Fin N => key i.val)
      (fun i => weight i.val) (key j.val) := by
  have hs := key_mono (fun i : Fin N => key i.val) tag sorted
  rw [PackedScan.total_eq_sum key weight j.val (fun u v huv hv => hs
    (show (⟨u, by omega⟩ : Fin N) ≤ ⟨v, by omega⟩ from huv)),
    bucket, Fin.sum_univ_eq_sum_range (fun u => if key u = key j.val then weight u else 0)]
  apply Finset.sum_subset (Finset.range_mono j.isLt)
  intro i hi hbefore
  by_cases he : key i = key j.val
  · rw [ite_eq_left he]
    let l : Fin N := ⟨i, Finset.mem_range.mp hi⟩
    have hlj : j ≤ l := by
      change j.val ≤ i
      have := Finset.mem_range.not.mp hbefore
      omega
    have h := sorted hlj
    change 2 * key j.val + (tag j).toNat ≤ 2 * key i + (tag l).toNat at h
    rw [he, hj, Bool.toNat_true] at h
    apply query_zero l
    cases hc : tag l
    · simp [hc] at h
    · rfl
  · exact ite_eq_right he

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckChoice

/-! # First minimizing child in a batch of unsigned exact scores -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckChoice

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m w : ℕ}

/-- Earlier candidates must be strictly more expensive. Later candidates may tie. -/
def wins (i : Fin m) : Expr (Fin m × Fin w) := every (fun j : Fin m =>
  if j < i then .not (leExpr (fun k => (j,k)) (fun k => (i,k)))
  else leExpr (fun k => (i,k)) (fun k => (j,k)))

/-- One-hot first-minimum selector with the original list order for ties. -/
noncomputable def firstMin (m w : ℕ) : Frame (Fin m × Fin w) (Fin m) :=
  (Frame.initial id).step wins

theorem firstMin_size (m w : ℕ) : (firstMin m w).size ≤ m * ((15*w+3)*m+1) := by
  apply (Frame.step_size_le _ _ ((15*w+3)*m+1) ?_).trans (by simp)
  intro i
  apply every_size _ (15*w+2)
  intro j
  split <;> simp [StatementCircuit.Expr.size, leExpr_size]

/-- The selector agrees with the manuscript's first-minimum list routine, including ties. -/
theorem firstMin_eval (z : Fin m × Fin w → Bool) (i : Fin m) :
    (firstMin m w).eval z i = true ↔ (List.finRange m).argmin (fun l => value (fun d => z (l,d))) = some i := by
  let f (j : Fin m) := value (fun d => z (j,d))
  have hi : (Frame.initial (id : Fin m × Fin w → _)).eval z = z := funext (Frame.initial_eval id z)
  have check (j : Fin m) :
      ((if j < i then StatementCircuit.Expr.not (leExpr (fun d : Fin w => (j,d)) (fun d => (i,d)))
        else leExpr (fun d => (i,d)) (fun d => (j,d)))).eval z = true ↔
      if j < i then f i < f j else f i ≤ f j := by
    by_cases h : j < i <;> simp [h, StatementCircuit.Expr.eval, leExpr_eval, f, Function.comp_def]
  simp only [firstMin, Frame.step_eval, hi, wins, every_eval, check, List.argmin_eq_some_iff,
    List.mem_finRange, true_and, true_implies, List.idxOf_finRange]
  change (∀ j, if j < i then f i < f j else f i ≤ f j) ↔
    (∀ j, f i ≤ f j) ∧ ∀ j, f j ≤ f i → i.val ≤ j.val
  constructor
  · intro h
    constructor
    · intro j
      by_cases hji : j < i
      · exact (show f i < f j by simpa [hji] using h j).le
      · simpa [hji] using h j
    · intro j hj
      by_contra! hji
      have hlt : j < i := hji
      exact (not_lt_of_ge hj) (by simpa [hlt] using h j)
  · rintro ⟨hm,ht⟩ j
    by_cases hji : j < i
    · rw [ite_eq_left hji]
      exact lt_of_not_ge (fun h => hji.not_ge (ht j h))
    · simpa [hji] using hm j

/-- Applying a function to an ordered child list commutes with choosing its minimum,
when the compared scores are transported exactly. -/
theorem argmin_map {T S : Type*} [LinearOrder S] (g : Fin m → T) (s : T → S) :
    (List.ofFn g).argmin s = ((List.finRange m).argmin (s ∘ g)).map g := by
  have aux (l : List (Fin m)) : (l.map g).argmin s = (l.argmin (s ∘ g)).map g := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      rw [List.map_cons, List.argmin_cons, ih, List.argmin_cons]
      cases l.argmin (s ∘ g) with
      | none => rfl
      | some b =>
        simp only [Option.map_some, Function.comp_apply]
        split <;> rfl
  simpa [List.finRange, List.map_ofFn, Function.comp_def] using aux (List.finRange m)

/-- Identical weak orders, including ties, give the same first list minimum. -/
theorem argmin_congr {T R S : Type*} [LinearOrder R] [LinearOrder S]
    (a : T → R) (b : T → S) (h : ∀ i j, a i ≤ a j ↔ b i ≤ b j) (l : List T) :
    l.argmin a = l.argmin b := by
  induction l with
  | nil => rfl
  | cons v l ih =>
    rw [List.argmin_cons, List.argmin_cons, ih]
    cases l.argmin b with
    | none => rfl
    | some j =>
      change (if a j < a v then some j else some v) = if b j < b v then some j else some v
      have hlt : a j < a v ↔ b j < b v := by simpa only [not_le] using (h v j).not
      simp only [hlt]

end PackedDeckChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabels

/-!
# Balancing all ordered cable counts and incoming data counts

Lemma 8.2 obtains one common labeling by bounding the sum of squared deviations
from the uniform means. This module gives the finite quantitative statement,
including the `u = v` cable counts, with an explicit numerical sufficient condition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L E A : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]
  [Fintype E] [Fintype A]

/-- The two endpoint prescriptions for one oriented cable bit. -/
def cable (src dst : E → C) (u v : L) (e : E) : Pattern C L :=
  ⟨{src e, dst e}, fun c ↦ if c = src e then u else v⟩

/-- The label required at the receiving cell of a single data bit. -/
def datum (recv : A → C) (u : L) (b : A) : Pattern C L := ⟨{recv b}, fun _ ↦ u⟩

/-- The sum of squared deviations over all ordered cable bins and incoming data bins. -/
noncomputable def deviation (src dst : E → C) (recv : A → C) (x : C → L) : ℝ :=
  (∑ p : L × L, (load (cable src dst p.1 p.2) x -
    Fintype.card E/(Fintype.card L : ℝ)^2)^2) +
    ∑ u : L, (load (datum recv u) x - Fintype.card A/(Fintype.card L : ℝ))^2

/-- Any labeling whose total deviation is at most the uniform mean meets all bin bounds. -/
theorem balanced_of_le_mean (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) (x : C → L)
    (hchoice : deviation src dst recv x ≤ 𝔼 y : C → L, deviation src dst recv y) :
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  classical
  let Z : ℝ := Fintype.card L
  have hZ : 1 ≤ Z := by
    change (1 : ℝ) ≤ Fintype.card L
    exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hZpos : 0 < Z := zero_lt_one.trans_le hZ
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans hdata
  let μ := (Fintype.card E : ℝ) / Z^2
  let ν := (Fintype.card A : ℝ) / Z
  let cvar (p : L × L) (x : C → L) := (load (cable src dst p.1 p.2) x - μ)^2
  let dvar (u : L) (x : C → L) := (load (datum recv u) x - ν)^2
  have hcp (u v : L) : (∑ e : E, chance (cable src dst u v e)) = μ := by
    simp [chance, cable, Finset.card_pair (hne _), μ, Z, div_eq_mul_inv, inv_pow]
  have hdp (u : L) : (∑ b : A, chance (datum recv u b)) = ν := by
    simp [chance, datum, ν, Z, div_eq_mul_inv]
  have cableBound (p : L × L) : (𝔼 x, cvar p x) ≤ 4*W*M := by
    have h := variance_le_incidence (cable src dst p.1 p.2) 2 M
      (fun e ↦ (Finset.card_pair (hne e)).le) hE
    rw [hcp] at h
    change (𝔼 x, cvar p x) ≤ _
    apply h.trans
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hcable (Nat.cast_nonneg M)]
  have dataBound (u : L) : (𝔼 x, dvar u x) ≤ W*M := by
    have h := variance_le_incidence (datum recv u) 1 M (by simp [datum])
      (fun c ↦ by simpa only [datum, Finset.mem_singleton] using hA c)
    rw [hdp] at h
    exact h.trans (by simpa using mul_le_mul_of_nonneg_right hdata (Nat.cast_nonneg M))
  let dev (x : C → L) := (∑ p : L × L, cvar p x) + ∑ u : L, dvar u x
  have meanBound : (𝔼 x, dev x) ≤ (W / Z^2)^2 := by
    unfold dev
    rw [Finset.expect_add_distrib, Finset.expect_sum_comm, Finset.expect_sum_comm]
    apply (add_le_add (sum_le_sum fun p _ ↦ cableBound p) (sum_le_sum fun u _ ↦ dataBound u)).trans
    simpa [Z, sq, mul_assoc] using hbudget
  have hx : dev x ≤ (W / Z^2)^2 := hchoice.trans meanBound
  have cnon p : 0 ≤ cvar p x := sq_nonneg _
  have dnon u : 0 ≤ dvar u x := sq_nonneg _
  have csum := Finset.sum_nonneg (s := univ) fun i _ ↦ cnon i
  have dsum := Finset.sum_nonneg (s := univ) fun i _ ↦ dnon i
  have slack : 0 ≤ W/Z^2 := div_nonneg hW (sq_nonneg _)
  have one (z m : ℝ) (h : (z-m)^2 ≤ (W/Z^2)^2) : z ≤ m + W/Z^2 := by
    have ha : |z-m| ≤ W/Z^2 := (sq_le_sq₀ (abs_nonneg _) slack).mp (by simpa using h)
    linarith only [(le_abs_self _).trans ha]
  have hzle : W/Z^2 ≤ W/Z :=
    div_le_div_of_nonneg_left hW hZpos (by nlinarith only [sq_nonneg (Z-1), hZ])
  refine ⟨fun u v ↦ ?_, fun u ↦ ?_⟩
  · have hb := Finset.single_le_sum (fun p _ ↦ cnon p) (Finset.mem_univ (u,v))
    have hs : cvar (u,v) x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_right dsum)).trans hx
    have hm := div_le_div_of_nonneg_right hcable (sq_nonneg Z)
    change _ ≤ 4*W/Z^2
    have hl := one _ μ hs
    dsimp only [μ] at hl
    rw [mul_div_assoc] at hm ⊢
    linarith only [hl, hm, slack]
  · have hb := Finset.single_le_sum (fun j _ ↦ dnon j) (Finset.mem_univ u)
    have hs : dvar u x ≤ (W/Z^2)^2 := (hb.trans (le_add_of_nonneg_left csum)).trans hx
    have hm := div_le_div_of_nonneg_right hdata hZpos.le
    change _ ≤ 4*W/Z
    have hl := one _ ν hs
    dsimp only [ν] at hl
    rw [mul_div_assoc]
    linarith only [hl, hm, hzle, div_nonneg hW hZpos.le]

/-- One common labeling meets all the cable and incoming-data bounds. The final
numeric hypothesis states that the second-moment estimate fits within the squared
slack `(W/Z²)²`, where `Z` is the number of labels. -/
theorem exists_balanced_labels (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card E : ℝ) ≤ 2*W) (hdata : (Fintype.card A : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun e ↦ c ∈ ({src e,dst e} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b ↦ c = recv b)).card ≤ M)
    (hbudget : (Fintype.card L : ℝ)^2 * (4*W*M) + Fintype.card L * (W*M) ≤
      (W / (Fintype.card L : ℝ)^2)^2) :
    ∃ x : C → L,
      (∀ u v, load (cable src dst u v) x ≤ 4*W/(Fintype.card L : ℝ)^2) ∧
      (∀ u, load (datum recv u) x ≤ 4*W/Fintype.card L) := by
  obtain ⟨x, _, hx⟩ := Finset.exists_le_of_expect_le (f := deviation (L := L) src dst recv)
    univ_nonempty le_rfl
  exact ⟨x, balanced_of_le_mean src dst recv W M hne hcable hdata hE hA hbudget x hx⟩

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeIdentity

/-!
# Antipodal equality wires as ordinary sums of edge networks

This is Lemma 8.1 of the border circuit manuscript. Each supply label names a
vertex and a coordinate. Thus both orientations of an edge are available. A
selected supply has nonzero width on only its named edge. The spectral comparison
produces an ordinary sum of local linear maps, over the original coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP VPVNP.MotifBase VPVNP.WireTensor

/-- A directed cube edge. The corresponding equality wire can be used in either orientation. -/
abbrev Edge (a : ℕ) := Vertex a × Fin a

/-- The head of a directed edge at its toggled coordinate. -/
def head {a : ℕ} (e : Edge a) := e.1 + step e.2

/-- The width profile that assigns all its bits to one edge. -/
def onEdge {a : ℕ} (s : ℕ) (e j : Edge a) : ℕ := if j = e then s else 0

private theorem colors_constant {a : ℕ} (c : Vertex a → Fin 2)
    (hedge : ∀ e : Edge a, c e.1 = c (head e)) (i j : Vertex a) : c i = c j := by
  have invariant (w : Vertex a) : ∀ x, c x = c (x+w) := by
    refine Pi.single_induction (fun w : Vertex a ↦ ∀ x, c x = c (x+w)) w ?_ ?_ ?_
    · simp
    · intro w z hw hz x
      exact (hw x).trans (by simpa only [add_assoc] using hz (x+w))
    · intro i v
      rcases (show ∀ v : ZMod 2, v = 0 ∨ v = 1 by decide) v with rfl | rfl
      · simp
      · intro x; exact hedge (x,i)
  simpa only [add_sub_cancel] using invariant (j-i) i

private theorem strict_on_edge (k : Type*) [Field k] (n b s : ℕ)
    (hs : b * ((2 : ℝ)^n * Real.sqrt (n+1)) < s) :
    StrictAtSpectrum k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) := by
  classical
  intro F
  let d (e : Edge (n+1)) := F.wireDistance e.1 (head e)
  obtain ⟨e, _, he⟩ := Finset.exists_max_image (Finset.univ : Finset (Edge (n+1))) d
    Finset.univ_nonempty
  have hm : 0 < d e := by
    obtain ⟨j, hj⟩ := F.exists_pos_connected_wireDistance Prod.fst head colors_constant
    exact hj.trans_le (he j (Finset.mem_univ _))
  obtain ⟨X, _, hc, f, hdist⟩ := F.catZero_embedding
  have hb := antipodal_distance_le n hc f hm.le (fun x i ↦ by
    rw [hdist]; exact he (x,i) (Finset.mem_univ _))
  simp_rw [hdist] at hb
  refine ⟨e, ?_⟩
  rw [← Finset.mul_sum]
  calc
    _ ≤ (b : ℝ) * (2^n * Real.sqrt (n+1) * d e) := mul_le_mul_of_nonneg_left hb (by positivity)
    _ < (s : ℝ) * d e := by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right hs hm
    _ = _ := by simp [onEdge, d]

/-- Arbitrarily large block widths admit the cube identity. The term index consists of
one of `K` copies and `h` edges, whose local maps appear in an ordinary sum.
Selector and edge width are bounded separately as in Lemma 8.1. -/
theorem antipodal_wire_identity (k : Type*) [Field k] (n B : ℕ) (η : ℝ) (hη : 0 < η) :
    ∃ b h K s : ℕ, B ≤ h * b ∧ 0 < h * b ∧ 1 ≤ K ∧
      BaseIdentity k (@start n) (@stop n) Prod.fst head (fun _ ↦ b) (onEdge s) K h ∧
      (MotifWidths.selectorBits K (Fintype.card (Edge (n+1))) h : ℝ) ≤ η * (h*b : ℕ) ∧
      ∀ σ : Fin h → Edge (n+1), (∑ e, (payload (onEdge s) σ e : ℝ)) ≤
        2 * 2^n * Real.sqrt (n+1) * (h*b : ℕ) := by
  classical
  let A := (2 : ℝ)^n * Real.sqrt (n+1)
  have hA : 1 ≤ A := by
    apply one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) _
    exact (Real.one_le_sqrt).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  let s₀ := ⌊A⌋₊ + 1
  have hs₀ : A < (s₀ : ℝ) := by
    simpa only [s₀, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one A
  have hupper : (s₀ : ℝ) ≤ 2 * A := by
    simp only [s₀, Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (zero_le_one.trans hA), hA]
  let width (t : ℕ) := t * (B+1)
  have identities (t : ℕ) : ∃ K : ℕ, 1 ≤ K ∧
      (0 < t → ∀ h, BaseIdentity k (@start n) (@stop n) Prod.fst head
        (fun _ ↦ width t) (onEdge (width t * s₀)) K h) := by
    by_cases ht : 0 < t
    · have hw : 0 < width t := Nat.mul_pos ht (by omega)
      have hs : (width t : ℝ) * A < (width t * s₀ : ℕ) := by
        exact_mod_cast (mul_lt_mul_of_pos_left hs₀ (Nat.cast_pos.mpr hw))
      obtain ⟨K, hK, hid⟩ := uniform_base_identity (@start n) (@stop n) Prod.fst head
        (fun _ : Unit ↦ fun _ ↦ width t) (onEdge (width t * s₀))
        (fun _ ↦ strict_on_edge k n _ _ hs)
      exact ⟨K, hK, fun _ ↦ hid ()⟩
    · exact ⟨1, le_rfl, fun h ↦ (ht h).elim⟩
  choose K hK hid using identities
  obtain ⟨t, h, ht, hh, hsel⟩ := MotifWidths.exists_selector_block (B+1)
    (Fintype.card (Edge (n+1))) (by omega) K hη
  have hw : 0 < width t := Nat.mul_pos ht (by omega)
  have hbw : B ≤ width t :=
    (Nat.le_succ B).trans (Nat.le_mul_of_pos_left _ ht)
  refine ⟨width t, h, K t, width t * s₀, hbw.trans (Nat.le_mul_of_pos_left _ hh),
    Nat.mul_pos hh hw, hK t, hid t ht h, ?_, ?_⟩
  · change (MotifWidths.selectorBits _ _ _ : ℝ) ≤ η * (h * (t * (B+1)) : ℕ)
    push_cast
    simpa only [Nat.cast_add, Nat.cast_one] using ((div_lt_iff₀ (by positivity)).mp hsel).le
  · intro σ
    have total : (∑ e, payload (onEdge (width t * s₀)) σ e) = h * (width t * s₀) := by
      unfold payload
      rw [Finset.sum_comm]
      simp [onEdge]
    rw [← Nat.cast_sum, total]
    push_cast
    change (h : ℝ) * ((width t : ℝ) * s₀) ≤ _
    calc
      _ ≤ (h : ℝ) * ((width t : ℝ) * (2 * A)) := by gcongr
      _ = _ := by dsimp [A]; ring

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScales

/-!
# Numerical room for the cube balancing and packet schedule

The alphabet ceiling, the fixed packet block, and the sparse list operations
in Section 8 use the same `n` as the processor scales in Section 7. The
bounds below are eventual in `n`, uniformly for the multiplicities in the paper.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Filter

/-- The alphabet size in Section 8.1. -/
noncomputable def alphabet (α : ℝ) (n : ℕ) : ℕ := ⌈(n : ℝ) ^ (3*α)⌉₊

/-- The number of full product labels. -/
noncomputable def labelCount (α : ℝ) (a n : ℕ) : ℕ := (alphabet α n)^a

/-- Any fixed power of the product-label count fits the prescribed exponent
with a small allowance for the alphabet rounding. -/
theorem eventually_labelCount_power {α : ℝ} (hα : 0 < α) (a k : ℕ) :
    ∀ᶠ n : ℕ in atTop, (labelCount α a n : ℝ)^k ≤ (n : ℝ)^(4*α*a*k) := by
  filter_upwards [TeamScales.eventually_rpow_gap (show 3*α < 4*α by linarith) 2,
    eventually_ge_atTop 1] with n hg hn
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h1 : 1 ≤ (n:ℝ)^(3*α) := Real.one_le_rpow hn' (by positivity)
  have hceil := Nat.ceil_lt_add_one (show 0 ≤ (n:ℝ)^(3*α) by positivity)
  have h : (alphabet α n : ℝ) ≤ (n:ℝ)^(4*α) := by unfold alphabet; linarith
  calc
    _ ≤ (((n:ℝ)^(4*α))^a)^k := by unfold labelCount; push_cast; gcongr
    _ = _ := by
      rw [← Real.rpow_natCast _ a, ← Real.rpow_mul (by positivity),
        ← Real.rpow_natCast _ k, ← Real.rpow_mul (by positivity)]

/-- The explicit variance estimate fits the squared slack in Lemma 8.2,
uniformly for every larger total volume and every smaller cell incidence cap. -/
theorem eventually_balancing_slack {α ξ : ℝ} (hα : 0 < α) (a : ℕ)
    (hgap : 24*α*a + 1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ (W M : ℝ), (n:ℝ)^(1-ξ)/2 ≤ W →
      0 ≤ M → M ≤ (n:ℝ)^(1/4 : ℝ) →
      let Z : ℝ := labelCount α a n
      Z^2*(4*W*M) + Z*(W*M) ≤ (W/Z^2)^2 := by
  filter_upwards [eventually_labelCount_power hα a 6, TeamScales.eventually_rpow_gap hgap 10,
    eventually_ge_atTop 1] with n hZ hg hn
  intro W M hW hM hMn Z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha : 1 ≤ alphabet α n := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn' _)
  have hone : 1 ≤ Z := by change (1 : ℝ) ≤ ((alphabet α n)^a : ℕ); exact_mod_cast one_le_pow₀ ha
  have hzp : 0 < Z := zero_lt_one.trans_le hone
  have hw0 : 0 ≤ W := (by positivity : 0 ≤ (n:ℝ)^(1-ξ)/2).trans hW
  have hcombined : 5*Z^6*M ≤ W := by
    have h1 : 10*Z^6*M ≤ (n:ℝ)^(1-ξ) := by
      apply le_trans _ hg
      calc
        _ ≤ 10*((n:ℝ)^(4*α*a*(6:ℕ)))*(n:ℝ)^(1/4 : ℝ) := by gcongr
        _ = _ := by rw [mul_assoc, ← Real.rpow_add hn']; congr 2; push_cast; ring
    linarith only [h1,hW]
  have h5 : Z^5 ≤ Z^6 := pow_le_pow_right₀ hone (by decide)
  have hM5 := mul_le_mul_of_nonneg_right h5 hM
  have hc : (4*Z^6*M + Z^5*M)*W ≤ W*W :=
    mul_le_mul_of_nonneg_right (by linarith only [hcombined,hM5]) hw0
  rw [div_pow]
  apply (le_div_iff₀ (by positivity)).mpr
  nlinarith only [hc]

/-- The sparse work expression in Lemma 8.2 includes two descriptor factors,
ten label factors, and a `polylog(nr)` budget bounded by `n^γ`. -/
theorem eventually_balancing_work {α γ : ℝ} (hα : 0 < α) (a : ℕ) (K : ℝ)
    (hK : 0 ≤ K) (hgap : 9/10 + 2/100 + 40*α*a + γ < 95/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (r V H : ℝ), 0 ≤ r → 0 ≤ V → V ≤ K*r*(n:ℝ)^(9/10 : ℝ) →
      0 ≤ H → H ≤ (n:ℝ)^γ →
      V*(n:ℝ)^(2/100 : ℝ)*(labelCount α a n : ℝ)^10*H < r*(n:ℝ)^(95/100 : ℝ) ∨ r = 0 := by
  filter_upwards [eventually_labelCount_power hα a 10,
    TeamScales.eventually_rpow_gap hgap (K+1), eventually_ge_atTop 1] with n hZ hg hn
  intro r V H hr hV hVK hH hHn
  rcases hr.eq_or_lt with hr0 | hr0
  · exact Or.inr hr0.symm
  left
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let e := (9/10 + 2/100 + 40*α*a + γ : ℝ)
  calc
    _ ≤ (K*r*(n:ℝ)^(9/10 : ℝ))*(n:ℝ)^(2/100 : ℝ)*
        (n:ℝ)^(4*α*a*(10:ℕ))*(n:ℝ)^γ := by gcongr
    _ = r*(K*(n:ℝ)^e) := by
      have he : e = 9/10 + 2/100 + 4*α*a*(10:ℕ) + γ := by dsimp [e]; ring
      rw [he, Real.rpow_add hn', Real.rpow_add hn', Real.rpow_add hn']; ring
    _ < r*((K+1)*(n:ℝ)^e) :=
      mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right (lt_add_one K) (Real.rpow_pos_of_pos hn' _)) hr0
    _ ≤ _ := mul_le_mul_of_nonneg_left hg hr

end Cube

end BorderVNP
end Computability
end OAI

end
