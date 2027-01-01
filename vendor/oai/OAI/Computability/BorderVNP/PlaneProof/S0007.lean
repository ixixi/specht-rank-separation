module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import OAI.Computability.VPVNP.GrassmannGeometry
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.CharP.Two
public import Mathlib.Algebra.BigOperators.Pi
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate
public import Mathlib.RingTheory.Unramified.Field
public import Mathlib.RingTheory.Derivation.Basic
public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Algebra.Module.Submodule.Union
public import Mathlib.RingTheory.Ideal.Height
public import OAI.Computability.VPVNP.LinearNormalization
public import OAI.Computability.VPVNP.CircuitSize
public import Mathlib.Algebra.MvPolynomial.Funext
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeBalancing

/-!
# Independent cell labels and cable-count variance

For Lemma 8.2, a bit contributes to a specified count when the labels on its
incident cells take specified values. Cable bits have two distinct incident cells
and incoming data bits have one. Indicators on disjoint sets of cells are independent.
This gives a second-moment bound using only the number of bits incident at a cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L] [Nonempty L]

/-- The required labels at a finite set of cells. Values off that set are ignored. -/
structure Pattern (C L : Type*) where
  /-- Cells whose labels are prescribed. -/
  sites : Finset C
  /-- The prescribed label at each participating cell. -/
  value : C → L

/-- A bit's zero-or-one contribution at a given full labeling. -/
def hit (p : Pattern C L) (x : C → L) : ℝ := if ∀ c ∈ p.sites, x c = p.value c then 1 else 0

/-- Probability of hitting the specified labels under uniform independent sampling. -/
noncomputable def chance (p : Pattern C L) : ℝ := (Fintype.card L : ℝ)⁻¹ ^ p.sites.card

omit [Fintype L] [Nonempty L] in
private theorem hit_bounds (p : Pattern C L) (x : C → L) : 0 ≤ hit p x ∧ hit p x ≤ 1 := by
  unfold hit; split <;> norm_num

/-- A finite product with `k` prescribed labels has density `|L|^(-k)`. -/
theorem expect_hit (p : Pattern C L) : (𝔼 x, hit p x) = chance p := by
  classical
  let fibers (c : C) := if c ∈ p.sites then {p.value c} else (univ : Finset L)
  have mem (x : C → L) : x ∈ Fintype.piFinset fibers ↔ ∀ c ∈ p.sites, x c = p.value c := by
    rw [Fintype.mem_piFinset]
    constructor
    · intro h c hc; simpa [fibers,hc] using h c
    · intro h c; by_cases hc : c ∈ p.sites <;> simp [fibers,hc,h]
  have hcard : (Fintype.piFinset fibers).card = Fintype.card L ^ p.sitesᶜ.card := by
    rw [Fintype.card_piFinset]
    calc
      _ = ∏ c : C, (if c ∈ p.sitesᶜ then Fintype.card L else 1) := by
        apply prod_congr rfl
        intro c _; by_cases h : c ∈ p.sites <;> simp [fibers, h]
      _ = _ := by rw [Fintype.prod_ite_mem]; simp
  have htot : p.sitesᶜ.card + p.sites.card = Fintype.card C := by
    simp
  have hpos : (Fintype.card L : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card]
  simp only [hit, ← mem, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one, hcard,
    Fintype.card_fun, Nat.cast_pow, chance, ← htot, pow_add, inv_pow]
  field_simp
  push_cast
  rfl

/-- Independence of two bit indicators with disjoint endpoint sets. -/
theorem expect_hit_mul (p q : Pattern C L) (hd : Disjoint p.sites q.sites) :
    (𝔼 x, hit p x * hit q x) = chance p * chance q := by
  classical
  let r : Pattern C L := ⟨p.sites ∪ q.sites, fun c ↦ if c ∈ p.sites then p.value c else q.value c⟩
  have eqh (x : C → L) : hit p x * hit q x = hit r x := by
    have hr : (∀ c ∈ r.sites, x c = r.value c) ↔
        (∀ c ∈ p.sites, x c = p.value c) ∧ (∀ c ∈ q.sites, x c = q.value c) := by
      constructor
      · intro h
        exact ⟨fun c hc ↦ by simpa [r,hc] using h c (mem_union_left _ hc),
          fun c hc ↦ by simpa [r,Finset.disjoint_right.mp hd hc] using h c (mem_union_right _ hc)⟩
      · rintro ⟨hp,hq⟩ c hc
        rcases mem_union.mp hc with h | h
        · simpa [r,h] using hp c h
        · simpa [r,Finset.disjoint_right.mp hd h] using hq c h
    simp only [hit, hr]
    split_ifs <;> simp_all
  simp_rw [eqh, expect_hit]
  simp [chance, r, Finset.card_union_of_disjoint hd, pow_add]

private theorem covariance (p q : Pattern C L) :
    (𝔼 x, (hit p x - chance p) * (hit q x - chance q)) =
      (𝔼 x, hit p x * hit q x) - chance p * chance q := by
  simp_rw [sub_mul, mul_sub]
  rw [Finset.expect_sub_distrib, Finset.expect_sub_distrib, Finset.expect_sub_distrib,
    ← Finset.expect_mul, ← Finset.mul_expect, Fintype.expect_const, expect_hit, expect_hit]
  ring

variable {E : Type*} [Fintype E]

/-- Total number of bits whose prescribed cell labels match. -/
def load (p : E → Pattern C L) (x : C → L) : ℝ := ∑ i, hit (p i) x

/-- Cable or data count variance is bounded by the number of ordered pairs of bits
that have an endpoint in common. -/
theorem variance_le_overlaps (p : E → Pattern C L) :
    (𝔼 x, (load p x - ∑ i, chance (p i)) ^ 2) ≤
      ∑ i : E, ∑ j : E, if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
  classical
  have cov (i j : E) :
      (𝔼 x, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j))) ≤
        if Disjoint (p i).sites (p j).sites then (0 : ℝ) else 1 := by
    rw [covariance]
    by_cases hd : Disjoint (p i).sites (p j).sites
    · simp [hd, expect_hit_mul _ _ hd]
    · rw [ite_eq_right_iff.mpr fun h ↦ (hd h).elim]
      have h : (𝔼 x, hit (p i) x * hit (p j) x) ≤ 1 :=
        Finset.expect_le univ_nonempty fun x _ ↦
          (mul_le_of_le_one_left (hit_bounds _ _).1 (hit_bounds _ _).2).trans (hit_bounds _ _).2
      have hp : 0 ≤ chance (p i) * chance (p j) := by unfold chance; positivity
      linarith
  have expand (x : C → L) : (load p x - ∑ i, chance (p i)) ^ 2 =
      ∑ i, ∑ j, (hit (p i) x - chance (p i)) * (hit (p j) x - chance (p j)) := by
    rw [load, ← Finset.sum_sub_distrib, sq, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [expand]
  rw [Finset.expect_sum_comm]
  apply sum_le_sum fun i _ ↦ ?_
  rw [Finset.expect_sum_comm]
  exact sum_le_sum fun j _ ↦ cov i j

/-- A bit with at most `r` incident cells overlaps at most `r*M` bits if at
most `M` bits meet each cell. -/
theorem variance_le_incidence (p : E → Pattern C L) (r M : ℕ)
    (hr : ∀ i, (p i).sites.card ≤ r)
    (hM : ∀ c, (univ.filter (fun i ↦ c ∈ (p i).sites)).card ≤ M) :
    (𝔼 x, (load p x - ∑ i, chance (p i))^2) ≤ Fintype.card E * (r * M : ℕ) := by
  classical
  let inc (c : C) := univ.filter (fun j ↦ c ∈ (p j).sites)
  have bound (i : E) : ∑ j : E, (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) ≤
      (r*M : ℕ) := by
    let s := (p i).sites.biUnion inc
    have eq (j : E) : (if Disjoint (p i).sites (p j).sites then (0:ℝ) else 1) =
        if j ∈ s then 1 else 0 := by
      have h : j ∈ s ↔ ¬ Disjoint (p i).sites (p j).sites := by
        simp [s,inc, Finset.not_disjoint_iff]
      by_cases h' : Disjoint (p i).sites (p j).sites <;> simp [h,h']
    simp_rw [eq, Fintype.sum_ite_mem, sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast (Finset.card_biUnion_le_card_mul (p i).sites inc M
      (fun c _ ↦ hM c)).trans (Nat.mul_le_mul_right M (hr i))
  exact (variance_le_overlaps p).trans ((sum_le_sum fun i _ ↦ bound i).trans_eq (by simp))

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeEnergy

/-!
# Antipodal distance on the binary cube

Lemma 8.1 uses Enflo's inequality for maps of the binary cube into a CAT(0) space.
Averaging the squared quadrilateral inequality over translations bounds the cost of
all antipodal pairs by the largest cost of an edge times the square root of the dimension.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.SpectralGeometry

/-- The binary cube with coordinatewise addition modulo two. -/
abbrev Vertex (a : ℕ) := Fin a → ZMod 2

/-- Toggle just the given coordinate. -/
def step {a : ℕ} (i : Fin a) : Vertex a := Pi.single i 1

/-- The endpoint of an antipodal pair whose first bit is zero. -/
def start {n : ℕ} (x : Vertex n) : Vertex (n + 1) := Fin.cons 0 x

/-- The other endpoint of the same pair. -/
def stop {n : ℕ} (x : Vertex n) : Vertex (n + 1) := start x + 1

private theorem sum_translate {a : ℕ} (f : Vertex a → ℝ) (u : Vertex a) :
    (∑ x, f (x + u)) = ∑ x, f x := Equiv.sum_comp (Equiv.addRight u) f

variable {X : Type*} [PseudoMetricSpace X]

/-- The sum of squared distances at displacement `u`. -/
noncomputable def energy {a : ℕ} (f : Vertex a → X) (u : Vertex a) : ℝ :=
  ∑ x, dist (f x) (f (x + u)) ^ 2

/-- Adding two displacements increases their squared-distance sum by at most
the sum of their individual squared-distance sums. -/
theorem energy_add_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X)
    (u v : Vertex a) : energy f (u + v) ≤ energy f u + energy f v := by
  let D (x y : Vertex a) := dist (f x) (f y) ^ 2
  have hsym x y : D x y = D y x := by simp only [D, dist_comm (f x) (f y)]
  have cancel (x y : Vertex a) : x + y + y = x := by
    ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
  have trans (w u : Vertex a) :
      (∑ x, D (x + w) (x + w + u)) = energy f u :=
    sum_translate (fun x ↦ D x (x + u)) w
  have diag (x : Vertex a) : x + u + (u + v) = x + v := by rw [← add_assoc, cancel]
  have opp (x : Vertex a) : D (x + u + v) (x + v) = D (x + v) (x + v + u) := by
    rw [hsym]; congr 1; abel
  have h := Finset.sum_le_sum (s := Finset.univ) (fun x _ ↦
    quadrilateral_sq hc (f x) (f (x + u)) (f (x + u + v)) (f (x + v)))
  change (∑ x, (D x (x + u + v) + D (x + u) (x + v))) ≤
    ∑ x, (D x (x + u) + D (x + u) (x + u + v) + D (x + u + v) (x + v) + D (x + v) x) at h
  simp only [Finset.sum_add_distrib, opp, trans] at h
  have hdiag : (∑ x, D (x + u) (x + v)) = energy f (u + v) := by
    simpa only [diag] using trans u (u + v)
  have side : (∑ x, D (x + v) x) = energy f v := by
    exact Finset.sum_congr rfl (fun x _ ↦ hsym (x + v) x)
  rw [hdiag, side] at h
  simp only [add_assoc] at h
  change energy f (u + v) + energy f (u + v) ≤
    energy f u + (energy f v + (energy f u + energy f v)) at h
  linarith

/-- Full antipodal energy is bounded by the sum of the coordinate energies. -/
theorem energy_antipode_le {a : ℕ} (hc : HasCATZeroSegments X) (f : Vertex a → X) :
    energy f 1 ≤ ∑ i : Fin a, energy f (step i) := by
  classical
  have bound (s : Finset (Fin a)) :
      energy f (∑ i ∈ s, step i) ≤ ∑ i ∈ s, energy f (step i) := by
    induction s using Finset.induction_on with
    | empty => simp [energy]
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (energy_add_le hc f _ _).trans (add_le_add_right ih _)
  have hs : (∑ i : Fin a, step i) = 1 := by
    change (∑ i : Fin a, Pi.single i ((1 : Vertex a) i)) = (1 : Vertex a)
    exact Finset.univ_sum_single 1
  exact hs ▸ bound Finset.univ

private theorem cons_flip {n : ℕ} (z : ZMod 2) (x : Vertex n) :
    Fin.cons z x + (1 : Vertex (n+1)) = Fin.cons (z+1) (x+1) := by
  ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> rfl

private theorem sum_half {n : ℕ} (f : Vertex (n + 1) → X) :
    energy f 1 = 2 * ∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2 := by
  unfold energy
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) ↦ ZMod 2)).sum_comp,
    Fintype.sum_prod_type]
  change (∑ i : Fin 2, ∑ x : Vertex n, dist (f (Fin.cons (i : ZMod 2) x))
    (f (Fin.cons (i : ZMod 2) x + 1)) ^ 2) = _
  rw [Fin.sum_univ_two]
  have flip (x : Vertex n) : dist (f (Fin.cons (1 : ZMod 2) x))
      (f (Fin.cons (1 : ZMod 2) x + 1)) =
      dist (f (start (x+1))) (f (stop (x+1))) := by
    have hx : x + 1 + 1 = x := by ext i; exact CharTwo.add_cancel_right (R := ZMod 2) _ _
    simp only [start, stop, cons_flip, zero_add, hx, CharTwo.add_self_eq_zero]
    exact dist_comm _ _
  change (∑ x : Vertex n, dist (f (start x)) (f (stop x)) ^ 2) +
    (∑ x : Vertex n, dist (f (Fin.cons 1 x)) (f (Fin.cons 1 x + 1)) ^ 2) = _
  simp_rw [flip]
  rw [sum_translate (fun x ↦ dist (f (start x)) (f (stop x)) ^ 2) 1]
  ring

/-- The cost of the `2^n` undirected antipodal pairs in dimension `n+1` is at most
`2^n * sqrt (n+1)` times an upper bound for the cost of each cube edge. -/
theorem antipodal_distance_le (n : ℕ) (hc : HasCATZeroSegments X)
    (f : Vertex (n + 1) → X) {m : ℝ} (hm : 0 ≤ m)
    (he : ∀ x i, dist (f x) (f (x + step i)) ≤ m) :
    (∑ x : Vertex n, dist (f (start x)) (f (stop x))) ≤
      2 ^ n * Real.sqrt (n+1) * m := by
  have count (k : ℕ) : Fintype.card (Vertex k) = 2 ^ k := by
    simp [Vertex, ZMod.card]
  have bound (i : Fin (n+1)) : energy f (step i) ≤ 2^(n+1) * m^2 := by
    calc
      _ ≤ ∑ _x : Vertex (n+1), m^2 :=
        Finset.sum_le_sum fun x _ ↦ (sq_le_sq₀ dist_nonneg hm).mpr (he x i)
      _ = _ := by simp [count]
  have henergy := (energy_antipode_le hc f).trans (Finset.sum_le_sum (fun i _ ↦ bound i))
  rw [sum_half] at henergy
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.cast_add, Nat.cast_one, pow_succ (2 : ℝ) n] at henergy
  have hcauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : Vertex n ↦ (1 : ℝ)) (fun x ↦ dist (f (start x)) (f (stop x)))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, count, nsmul_eq_mul,
    mul_one, Nat.cast_pow, Nat.cast_ofNat] at hcauchy
  apply (sq_le_sq₀ (Finset.sum_nonneg fun _ _ ↦ dist_nonneg) (by positivity)).mp
  calc
    _ ≤ _ := hcauchy
    _ ≤ 2^n * ((n+1) * 2^n * m^2) := by gcongr; linarith only [henergy]
    _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]; ring

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPaddingZeros

/-! # Zero pins on padded packet slots

The live wire positions form an arbitrary embedded subset of the padded slots.
Restriction and extension by zero identify assignments on the live wires with
exactly the assignments satisfying the pins. For two independently summed ends,
the equality factors and the pins leave one common assignment per live word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open scoped BigOperators Classical

variable {A B R : Type*}

/-- Insert the live bits at their selected slots and put zero in every unused slot. -/
noncomputable def zeroExtend (e : A ↪ B) (w : A → Bool) : B → Bool :=
  Function.extend e w (fun _ => false)

/-- The extended assignment agrees with the original bit in each live slot. -/
@[simp] theorem zeroExtend_image (e : A ↪ B) (w : A → Bool) (a : A) :
    zeroExtend e w (e a) = w a := e.injective.extend_apply w _ a

/-- An unused position receives the pinned bit zero. -/
theorem zeroExtend_unused (e : A ↪ B) (w : A → Bool) {b : B} (h : b ∉ Set.range e) :
    zeroExtend e w b = false := Function.extend_apply' w _ b h

/-- Restricting the zero extension to live positions gives back the entire assignment. -/
@[simp] theorem zeroExtend_restrict (e : A ↪ B) (w : A → Bool) : zeroExtend e w ∘ e = w :=
  funext (zeroExtend_image e w)

/-- A padded assignment that satisfies all unused pins is reconstructed by restriction. -/
theorem zeroExtend_of_pinned (e : A ↪ B) (w : B → Bool)
    (h : ∀ b ∉ Set.range e, w b = false) : zeroExtend e (w ∘ e) = w := by
  funext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    exact zeroExtend_image e _ a
  · exact (zeroExtend_unused e _ hb).trans (h b hb).symm

/-- Boolean words on live wires are in bijection with all pinned padded words. -/
noncomputable def zeroPinnedEquiv (e : A ↪ B) :
    (A → Bool) ≃ {w : B → Bool // ∀ b ∉ Set.range e, w b = false} where
  toFun w := ⟨zeroExtend e w, fun _ h => zeroExtend_unused e w h⟩
  invFun w := w.val ∘ e
  left_inv := zeroExtend_restrict e
  right_inv w := Subtype.ext (zeroExtend_of_pinned e w.val w.property)

/-- Summing over the padded words with all unused bits pinned to zero retains
exactly one copy of each original word's weight. -/
theorem sum_pinned [Fintype A] [Fintype B] [AddCommMonoid R]
    (e : A ↪ B) (weight : (A → Bool) → R) :
    (∑ a : B → Bool, if (∀ s ∉ Set.range e, a s = false) then weight (a ∘ e) else 0) =
      ∑ y : A → Bool, weight y := by
  symm
  apply Fintype.sum_of_injective (zeroExtend e)
  · intro u v h
    simpa only [zeroExtend_restrict] using congrArg (fun w : B → Bool => w ∘ e) h
  · intro w hw
    apply ite_eq_right
    intro hp
    exact hw ⟨w ∘ e, zeroExtend_of_pinned e w hp⟩
  · intro y
    rw [ite_eq_left (fun _ h => zeroExtend_unused e y h), zeroExtend_restrict]

private theorem product_of_tests [Fintype B] [CommSemiring R] (P : B → Prop) [DecidablePred P] :
    (∏ b : B, if P b then (1 : R) else 0) = if ∀ b, P b then 1 else 0 := by
  by_cases h : ∀ b, P b
  · simp [h]
  · rw [ite_eq_right h]
    push Not at h
    obtain ⟨b, hb⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

private theorem pins_iff (e : A ↪ B) (w : B → Bool) :
    (∀ s, s ∈ Set.range e ∨ w s = false) ↔ ∀ s ∉ Set.range e, w s = false := by
  constructor
  · intro h s hs
    exact (h s).resolve_left hs
  · intro h s
    by_cases hs : s ∈ Set.range e
    · exact Or.inl hs
    · exact Or.inr (h s hs)

/-- Independent source and destination words with an equality wire in each
slot and zero pins at both unused ends give the original single-wire sum.
The weight can depend arbitrarily on both full padded assignments. -/
theorem sum_padded_ends [Fintype A] [Fintype B] [CommSemiring R]
    (e : A ↪ B) (weight : (B → Bool) → (B → Bool) → R) :
    (∑ x : B → Bool, ∑ y : B → Bool,
      weight x y * (∏ s : B, if x s = y s then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ x s = false then 1 else 0) *
      (∏ s : B, if s ∈ Set.range e ∨ y s = false then 1 else 0)) =
      ∑ w : A → Bool, weight (zeroExtend e w) (zeroExtend e w) := by
  rw [← sum_pinned e (fun w => weight (zeroExtend e w) (zeroExtend e w))]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single x]
  · rw [product_of_tests (R := R) (fun s => x s = x s), ite_eq_left (fun _ => rfl), mul_one,
      product_of_tests (R := R) (fun s => s ∈ Set.range e ∨ x s = false)]
    by_cases hx : ∀ s ∉ Set.range e, x s = false
    · rw [ite_eq_left ((pins_iff e x).mpr hx), ite_eq_left hx, mul_one, mul_one, zeroExtend_of_pinned e x hx]
    · rw [ite_eq_right (mt (pins_iff e x).mp hx), ite_eq_right hx, mul_zero]
  · intro y _ hy
    have he : ¬∀ s, x s = y s := fun h => hy (funext h).symm
    rw [product_of_tests (R := R) (fun s => x s = y s), ite_eq_right he, mul_zero, zero_mul, zero_mul]
  · simp

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveSeparable

/-!
# Separability at a generically nonsingular square system

Over the field of the deformation parameter, the Jacobian of the square
system annihilates the derivatives of the parameter coordinates. Its
nonvanishing forces every relative derivation on the generated function
field to be zero. Thus the extension is finite and separable, in positive
characteristic as well as in characteristic zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped BigOperators Matrix

private theorem scalar_chain_rule {F L ι : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] (D : Derivation F L L) (x : ι → L) (p : MvPolynomial ι F) :
    D (aeval x p) = ∑ i, aeval x (pderiv i p) * D (x i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p j hp =>
    simp only [map_mul, aeval_X, D.leibniz, pderiv_mul, pderiv_X, map_add, smul_eq_mul,
      add_mul, Finset.sum_add_distrib, hp]
    simp [Pi.single_apply, apply_ite, mul_assoc, mul_left_comm, Finset.mul_sum, add_comm]

/-- At a root of a generically nonsingular square system, the field generated
by the root coordinates is finite separable over the coefficient field.
In (9.1) the coefficient field is the rational function field in `t`. -/
theorem finite_separable_of_nonsingular_system {F L ι : Type*}
    [Field F] [Field L] [Algebra F L] [Fintype ι] [DecidableEq ι]
    (g : ι → MvPolynomial ι F) (x : ι → L)
    (hgen : IntermediateField.adjoin F (Set.range x) = ⊤)
    (hzero : ∀ i, aeval x (g i) = 0)
    (hjac : (Matrix.of fun i j => aeval x (pderiv j (g i))).det ≠ 0) :
    FiniteDimensional F L ∧ Algebra.IsSeparable F L := by
  classical
  have annihilates (D : Derivation F L L) (a : L) : D a = 0 := by
    let J := Matrix.of fun i j => aeval x (pderiv j (g i))
    have hdx : D ∘ x = 0 := by
      apply Matrix.eq_zero_of_mulVec_eq_zero (M := J) hjac
      funext i
      change (∑ j, aeval x (pderiv j (g i)) * D (x j)) = 0
      rw [← scalar_chain_rule, hzero, map_zero]
    have ha : a ∈ IntermediateField.adjoin F (Set.range x) := hgen ▸ trivial
    refine IntermediateField.adjoin_induction F (motive := fun b _ => D b = 0)
      (fun b hb => ?_) (D.map_algebraMap) (fun b c _ _ hb hc => ?_)
      (fun b _ hb => ?_) (fun b c _ _ hb hc => ?_) ha
    · obtain ⟨i, rfl⟩ := hb
      exact congrFun hdx i
    · rw [map_add, hb, hc, add_zero]
    · rw [D.leibniz_inv, hb, smul_zero]
    · rw [D.leibniz, hb, hc, smul_zero, smul_zero, add_zero]
  have : Algebra.FormallyUnramified F L := by
    constructor
    suffices (⊤ : Submodule L (KaehlerDifferential F L)) ≤ ⊥ from
      (subsingleton_iff_forall_eq 0).mpr fun a => this trivial
    rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    apply (Module.forall_dual_apply_eq_zero_iff L _).mp
    intro φ
    exact annihilates (φ.compDer (KaehlerDifferential.D F L)) a
  have : Algebra.EssFiniteType F L := IntermediateField.fg_top_iff.mp
    ⟨Finset.univ.image x, by simpa using hgen⟩
  exact ⟨Algebra.FormallyUnramified.finite_of_free F L, Algebra.FormallyUnramified.isSeparable F L⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchChart

/-!
# Parameter charts in the curve construction

On the intersection of the standard chart `(1 : X)` with the chart whose
denominator is `Xₖ`, the coordinate change interchanges the homogeneous
positions `0` and `k`. The same rule gives its inverse, and its differential
is invertible in every characteristic.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

variable {K ι : Type*} [Field K] [DecidableEq ι]

/-- Chart coordinates obtained by moving the nonzero coordinate `x k` to the front. -/
def chart (k : ι) (x : ι → K) : ι → K :=
  fun i => (if i = k then 1 else x i) / x k

/-- The projective chart change is its own inverse on the overlap. -/
theorem chart_involutive (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    chart k (chart k x) = x := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chart]
  · simp [chart, hik, hx]

/-- The differential of the chart change, acting on a vector of coordinate derivatives. -/
def chartTangent (k : ι) (x w : ι → K) : ι → K :=
  fun i => ((if i = k then 0 else w i) - chart k x i * w k) / x k

/-- Differentiation in any extension field gives the stated chart differential. -/
theorem derivation_chart {R : Type*} [CommRing R] [Algebra R K] (D : Derivation R K K)
    (k : ι) (x : ι → K) :
    (fun i => D (chart k x i)) = chartTangent k x (fun i => D (x i)) := by
  funext i
  by_cases hx : x k = 0
  · simp [chart, chartTangent, hx]
  by_cases hik : i = k
  · subst i
    simp [chart, chartTangent, D.leibniz_inv]
    ring
  · simp only [chart, chartTangent, hik, ite_false, D.leibniz_div, smul_eq_mul]
    field_simp

/-- The two chart differentials are inverse on the overlap, including in characteristic two. -/
theorem chartTangent_inverse (k : ι) (x w : ι → K) (hx : x k ≠ 0) :
    chartTangent k (chart k x) (chartTangent k x w) = w := by
  funext i
  by_cases hik : i = k
  · subst i
    simp [chartTangent, chart]
    field_simp
  · simp [chartTangent, chart, hik]
    field_simp
    ring

/-- The coordinate change in the proof of Proposition 9.2 has a bijective differential. -/
theorem chartTangent_bijective (k : ι) (x : ι → K) (hx : x k ≠ 0) :
    Function.Bijective (chartTangent k x) := by
  apply Function.bijective_iff_has_inverse.mpr
  refine ⟨chartTangent k (chart k x), fun w => chartTangent_inverse k x w hx, ?_⟩
  intro w
  have hchart : chart k x k ≠ 0 := by simp [chart, hx]
  simpa only [chart_involutive k x hx] using chartTangent_inverse k (chart k x) w hchart

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchJacobian

/-!
# The separable deformation in Proposition 9.2

The slice equations are deformed by adding `t (zᵢ - vᵢ)`. Over the function field of the
parameter chart this adds a scalar matrix to the Jacobian, so its determinant is monic
in the independent variable `t`, including in positive characteristic. On the chart
where the denominator is nonzero, clearing it preserves nonsingularity at a common zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

/-- Matrix of the parameter partial derivatives of a square system evaluated at a point. -/
noncomputable def jacobianAt (f : ι → MvPolynomial ι K) (z : ι → K) : Matrix ι ι K :=
  Matrix.of fun i j => eval z (pderiv j (f i))

/-- The deformed polynomial equations in (9.1) at parameter value `t`. -/
noncomputable def deformed (f : ι → MvPolynomial ι K) (v : ι → K) (t : K) :
    ι → MvPolynomial ι K :=
  fun i => f i + C t * (X i - C (v i))

/-- The deformation adds `tI` to the Jacobian of the undeformed slices. -/
theorem jacobianAt_deformed (f : ι → MvPolynomial ι K) (v z : ι → K) (t : K) :
    jacobianAt (deformed f v t) z = Matrix.scalar ι t + jacobianAt f z := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [jacobianAt, deformed, Matrix.scalar, add_comm]
  · simp [jacobianAt, deformed, Matrix.scalar, hij]

/-- The determinant of the Jacobian pencil `tI + A` is a monic polynomial of degree
the number of parameters. This applies directly with `K` the function field and `A`
the matrix of the rational-chart derivatives. -/
theorem determinant_pencil (A : Matrix ι ι K) :
    ∃ p : Polynomial K, p.Monic ∧ p.natDegree = Fintype.card ι ∧
      ∀ t, p.eval t = (Matrix.scalar ι t + A).det := by
  refine ⟨(-A).charpoly, Matrix.charpoly_monic _, Matrix.charpoly_natDegree_eq_dim _, ?_⟩
  intro t
  rw [Matrix.eval_charpoly, sub_neg_eq_add]

/-- In the generic deformation the polynomial determinant itself is nonzero.
No separability hypothesis on the original slices is required. -/
theorem determinant_generic_ne_zero (A : Matrix ι ι K) :
    (Matrix.scalar ι (Polynomial.X : Polynomial K) +
      (Polynomial.C : K →+* Polynomial K).mapMatrix A).det ≠ 0 := by
  convert (-A).charpoly_monic.ne_zero using 1
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.map_neg Polynomial.C (map_neg Polynomial.C) A]

omit [Fintype ι] [DecidableEq ι] in
/-- Multiplication by a common chart denominator scales each Jacobian row by its
value at a common zero. -/
theorem jacobianAt_cleared (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) :
    jacobianAt (fun i => den * f i) z = eval z den • jacobianAt f z := by
  ext i j
  simp [jacobianAt, hz]

/-- At a common zero in the chart, clearing the denominator preserves invertibility
of the Jacobian in both directions. -/
theorem determinant_cleared_ne_zero_iff (f : ι → MvPolynomial ι K) (den : MvPolynomial ι K)
    (z : ι → K) (hz : ∀ i, eval z (f i) = 0) (hd : eval z den ≠ 0) :
    (jacobianAt (fun i => den * f i) z).det ≠ 0 ↔ (jacobianAt f z).det ≠ 0 := by
  rw [jacobianAt_cleared f den z hz, Matrix.det_smul, mul_ne_zero_iff]
  simp [hd]

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DecisionDeformationCuts

/-! # Cutting out an isolated point with one equation per dimension

In the coordinate ring of an affine variety over an extension of an infinite
field, the linear combinations may be chosen over the smaller field. At each
cut we avoid all positive-dimensional components through the given point.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Decision

open scoped BigOperators

variable {K R O : Type*} [Field K] [Infinite K] [CommRing R] [Algebra K R]
  [IsNoetherianRing R] [Fintype O]

/-- Evaluate a ground-field linear combination of the equations in the coordinate ring. -/
def cutCombination (H : O → R) (a : O → K) : R := ∑ j, a j • H j

private theorem combination_avoids (H : O → R) {J m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : O → K, ∀ P ∈ J.minimalPrimes, P < m → cutCombination H a ∉ P := by
  classical
  let bad := {P : Ideal R | P ∈ J.minimalPrimes ∧ P < m}
  have : Finite bad := ((Ideal.finite_minimalPrimes_of_isNoetherianRing R J).subset
    fun _ h => h.1 : bad.Finite).to_subtype
  let forbidden (P : bad) : Submodule K (O → K) :=
    { carrier := {a | cutCombination H a ∈ P.val}
      zero_mem' := by simp [cutCombination]
      add_mem' := by
        intro a b ha hb
        change cutCombination H (a + b) ∈ P.val
        simpa [cutCombination, add_smul, Finset.sum_add_distrib] using P.val.add_mem ha hb
      smul_mem' := by
        intro c a ha
        change cutCombination H (c • a) ∈ P.val
        rw [show cutCombination H (c • a) = c • cutCombination H a by
          simp [cutCombination, Finset.smul_sum, mul_smul]]
        exact P.val.smul_of_tower_mem c ha }
  have proper (P : bad) : forbidden P ≠ ⊤ := by
    intro e
    have le : Ideal.span (Set.range H) ≤ P.val := by
      apply Ideal.span_le.mpr
      rintro _ ⟨j, rfl⟩
      let δ : O → K := Pi.single (M := fun _ : O => K) j (1 : K)
      have hδ : δ ∈ forbidden P := e ▸ Submodule.mem_top
      change cutCombination H δ ∈ P.val at hδ
      simpa [cutCombination, δ, Pi.single_apply, ite_smul] using hδ
    exact P.property.2.not_ge (isolated.2 ⟨P.property.1.isPrime, le⟩ P.property.2.le)
  obtain ⟨a, ha⟩ := Submodule.exists_forall_notMem_of_forall_ne_top forbidden proper
  exact ⟨a, fun P hP hlt => ha ⟨P, hP, hlt⟩⟩

private theorem cut_height_induction (H : O → R) {m : Ideal R}
    (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) (k : ℕ) :
    ∃ a : Fin k → O → K, let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
      J ≤ m ∧ ∀ P ∈ J.minimalPrimes, P < m → (k : ℕ∞) ≤ P.height := by
  classical
  induction k with
  | zero =>
    exact ⟨Fin.elim0, Ideal.span_le.mpr (by rintro _ ⟨i, _⟩; exact Fin.elim0 i),
      fun _ _ _ => zero_le⟩
  | succ k ih =>
    obtain ⟨a, hJ, hheight⟩ := ih
    let J := Ideal.span (Set.range (fun i => cutCombination H (a i)))
    obtain ⟨c, hc⟩ := combination_avoids (K := K) (J := J) H isolated
    let a' : Fin (k+1) → O → K := Fin.cons (α := fun _ => O → K) c a
    let J' := Ideal.span (Set.range (fun i => cutCombination H (a' i)))
    have hJJ : J ≤ J' := by
      apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Ideal.subset_span ⟨i.succ, by simp [a']⟩
    have hcJ : cutCombination H c ∈ J' := Ideal.subset_span ⟨0, by simp [a']⟩
    refine ⟨a', ?_, ?_⟩
    · apply Ideal.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact m.sum_mem fun j _ => m.smul_of_tower_mem _ (isolated.le (Ideal.subset_span ⟨j, rfl⟩))
    · intro P hP hPm
      have : P.IsPrime := hP.isPrime
      obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_minimalPrimes_le (hJJ.trans hP.le)
      have : Q.IsPrime := hQ.isPrime
      have hQm := hQP.trans_lt hPm
      have hlt : Q < P := lt_of_le_of_ne hQP fun e => hc Q hQ hQm (e ▸ hP.le hcJ)
      simpa only [Nat.cast_succ] using (add_le_add_left (hheight Q hQ hQm) 1).trans
        (Ideal.height_add_one_le_of_lt_of_isPrime hlt)

/-- A point isolated by a system remains isolated by precisely `d` linear
combinations of that system when its maximal ideal has height `d`. The
coefficients are in the ground field even if the equations are over an extension. -/
theorem isolate_by_linear_combinations (H : O → R) (m : Ideal R) {d : ℕ}
    (height : m.height = d) (isolated : m ∈ (Ideal.span (Set.range H)).minimalPrimes) :
    ∃ a : Fin d → O → K,
      m ∈ (Ideal.span (Set.range (fun i => cutCombination H (a i)))).minimalPrimes := by
  obtain ⟨a, hle, hheight⟩ := cut_height_induction (K := K) H isolated d
  have : m.IsPrime := isolated.isPrime
  obtain ⟨P, hP, hPm⟩ := Ideal.exists_minimalPrimes_le hle
  have : P.IsPrime := hP.isPrime
  have he : P = m := by
    by_contra hne
    have hlt := lt_of_le_of_ne hPm hne
    have low := hheight P hP hlt
    have high := Ideal.height_add_one_le_of_lt_of_isPrime hlt
    have contra : (d : ℕ∞) + 1 ≤ d := (add_le_add_left low 1).trans (height ▸ high)
    exact (by exact_mod_cast Nat.not_succ_le_self d : ¬ (d : ℕ∞) + 1 ≤ d) contra
  exact ⟨a, he ▸ hP⟩

end Decision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.GeneratorNormalization

/-! # Linear normalization over a prescribed infinite field of constants

The generic fibers in Sections 15.1, 15.2 and 15.4 are defined over extension fields.
Their slicing equations must use coefficients in the original field. The nonvanishing
locus of an extension-field polynomial meets the base-field grid. This allows each shear
in the linear Noether normalization argument to use base-field coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Generator

open MvPolynomial VPVNP.LinearNormalization

/-- The affine grid over an infinite subfield detects polynomials over the extension field. -/
theorem exists_base_nonzero (K : Type*) [Field K] [Infinite K] {E ι : Type*} [Field E]
    [Algebra K E] {p : MvPolynomial ι E} (hp : p ≠ 0) :
    ∃ a : ι → K, eval (algebraMap K E ∘ a) p ≠ 0 := by
  by_contra! he
  apply hp
  apply MvPolynomial.funext_set (fun _ => Set.range (algebraMap K E))
    (fun _ => Set.infinite_range_of_injective (algebraMap K E).injective)
  intro x hx
  choose a ha using fun i => hx i (Set.mem_univ i)
  have h : x = algebraMap K E ∘ a := by
    funext i
    exact (ha i).symm
  simp [h, he]

variable {K E A : Type*} [Field K] [Infinite K] [Field E] [Algebra K E]
  [CommRing A] [Nontrivial A] [Algebra E A] [Algebra K A] [IsScalarTower K E A]

private theorem base_shear {n : ℕ} (g : Fin (n+1) → A)
    (dep : ¬ Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)) :
    ∃ v : Fin n → K, ∀ i : Fin (n+1),
      IsIntegral (Algebra.adjoin E (Set.range (fun j : Fin n => g j.succ - v j • g 0))) (g i) := by
  classical
  rw [injective_iff_map_eq_zero] at dep
  push Not at dep
  obtain ⟨p, hp, hne⟩ := dep
  obtain ⟨w, hw⟩ := exists_base_nonzero K (mul_ne_zero (X_ne_zero (R := E) (0 : Fin (n+1)))
    (topComponent_ne_zero hne))
  rw [map_mul, mul_ne_zero_iff, eval_X] at hw
  let v := algebraMap K E ∘ w
  let slopes (j : Fin n) := w j.succ * (w 0)⁻¹
  let sh (j : Fin n) := g j.succ - slopes j • g 0
  let B := Algebra.adjoin E (Set.range sh)
  let h : Fin (n+1) → B := Fin.cons 0 (fun j => ⟨sh j, Algebra.subset_adjoin ⟨j, rfl⟩⟩)
  let x := (v 0)⁻¹ • g 0
  have coords (i : Fin (n+1)) : algebraMap B A (h i) + v i • x = g i := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change (0 : A) + v 0 • ((v 0)⁻¹ • g 0) = _
      simp [smul_smul, show v 0 ≠ 0 from hw.1]
    · change (g j.succ - slopes j • g 0) + v j.succ • ((v 0)⁻¹ • g 0) = _
      rw [smul_smul, ← algebraMap_smul E (slopes j) (g 0)]
      simp [v, slopes]
  have root : Polynomial.aeval x (line p h v) = 0 := by
    let f : Polynomial B →ₐ[E] A := (Polynomial.aeval x).restrictScalars E
    change f (aeval _ p) = 0
    rw [MvPolynomial.comp_aeval_apply]
    have hsub : (fun i => f (Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
        Polynomial.X)) = g := by
      funext i
      simpa [f, Algebra.smul_def, ← IsScalarTower.algebraMap_apply E B A] using coords i
    change aeval _ p = 0
    rw [show (fun i => f ((Polynomial.C (h i) + Polynomial.C (algebraMap E B (v i)) *
      Polynomial.X))) = g from hsub]
    exact hp
  have hx := isIntegral_of_line_root p h v x hw.2 root
  refine ⟨slopes, fun i => ?_⟩
  change IsIntegral B (g i)
  rw [← coords i]
  exact isIntegral_algebraMap.add (hx.smul (v i))

/-- Normalize an integral tuple over `E` with linear forms from the subfield `K`.
The number of surviving forms is at most the input dimension. -/
theorem normalize_over_base {n : ℕ} (g : Fin n → A)
    (hg : ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range g)) a) :
    ∃ r ≤ n, ∃ Q : Fin r → A,
      (∀ j, Q j ∈ Submodule.span K (Set.range g)) ∧
      Function.Injective (aeval Q : MvPolynomial (Fin r) E →ₐ[E] A) ∧
      ∀ a : A, IsIntegral (Algebra.adjoin E (Set.range Q)) a := by
  induction n with
  | zero =>
    refine ⟨0, le_rfl, g, fun j => j.elim0, ?_, hg⟩
    intro p q eq
    rw [eq_C_of_isEmpty p, eq_C_of_isEmpty q] at eq ⊢
    exact congrArg C ((algebraMap E A).injective (by simpa only [aeval_C] using eq))
  | succ n ih =>
    by_cases hi : Function.Injective (aeval g : MvPolynomial (Fin (n+1)) E →ₐ[E] A)
    · exact ⟨_, le_rfl, g, fun j => Submodule.subset_span ⟨j, rfl⟩, hi, hg⟩
    obtain ⟨v, hv⟩ := base_shear (K := K) g hi
    let g' (j : Fin n) := g j.succ - v j • g 0
    obtain ⟨r, hr, Q, hQ, hinj, hint⟩ := ih g' (fun a =>
      integral_over_new_generators (Algebra.adjoin E (Set.range g')) g hv a (hg a))
    have hs : Submodule.span K (Set.range g') ≤ Submodule.span K (Set.range g) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.sub_mem _ (Submodule.subset_span ⟨i.succ, rfl⟩)
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    exact ⟨r, hr.trans (Nat.le_succ _), Q, fun j => hs (hQ j), hinj, hint⟩

end Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelSubstitute

/-!
# Shared circuit substitution

If one arithmetic program supplies all the input polynomials of a second program, the
two gate lists can be concatenated. A wire used several times always selects the same
gate in the first list. The bound is the sum of the two sizes, regardless of fan-out.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ τ : Type*} {m n : ℕ}

private def spliceRef (a : σ → Ref R τ m) : Ref R σ n → Ref R τ (m + n)
  | .const r => .const r
  | .var i => (a i).reindex (Fin.castAdd n)
  | .gate i => .gate (Fin.natAdd m i)

private def spliceProgram (P : Program R τ m) (a : σ → Ref R τ m) :
    {n : ℕ} → Program R σ n → Program R τ (m + n)
  | _, .nil => P
  | _, .snoc Q op i j => .snoc (spliceProgram P a Q) op (spliceRef a i) (spliceRef a j)

private theorem splice_left {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.castAdd n = P.run s x := by
  funext i
  induction Q with
  | nil => rfl
  | snoc Q op l r ih =>
    simp only [Function.comp_apply, spliceProgram, Program.run, ← Fin.castSucc_castAdd,
      Fin.lastCases_castSucc]
    exact ih

private theorem read_splice {A : Type*} (a : σ → Ref R τ m) (r : Ref R σ n)
    (s : R → A) (x : τ → A) (w : Fin (m + n) → A) :
    (spliceRef a r).read s x w =
      r.read s (fun i => (a i).read s x (w ∘ Fin.castAdd n)) (w ∘ Fin.natAdd m) := by
  cases r with
  | var i => cases h : a i <;> simp [spliceRef, Ref.reindex, h, Ref.read]
  | const | gate => rfl

private theorem splice_right {A : Type*} [Ring A] (P : Program R τ m) (a : σ → Ref R τ m)
    (Q : Program R σ n) (s : R → A) (x : τ → A) :
    (spliceProgram P a Q).run s x ∘ Fin.natAdd m =
      Q.run s (fun i => (a i).read s x (P.run s x)) := by
  induction Q with
  | nil => funext i; exact i.elim0
  | snoc Q op l r ih =>
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_last,
        Fin.lastCases_last, read_splice, splice_left, ih]
      exact Fin.lastCases_last
    · simpa only [Function.comp_apply, spliceProgram, Program.run, Fin.natAdd_castSucc,
        Fin.lastCases_castSucc] using congrFun ih j

/-- Substituting outputs of one common arithmetic program costs its gate count only once. -/
theorem circuitSize_aeval_shared [CommRing R] (P : Program R τ m) (a : σ → Ref R τ m)
    (p : MvPolynomial σ R) :
    circuitSize (aeval (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) p) ≤
      m + circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  let D : Circuit R τ (m + circuitSize p) :=
    ⟨spliceProgram P a c.program, spliceRef a c.output⟩
  have hD : D.polynomial = c.eval C (fun i => (⟨P, a i⟩ : Circuit R τ m).polynomial) := by
    simp only [D, Circuit.polynomial, Circuit.eval, read_splice, splice_left, splice_right]
  have eval_subst (A : σ → MvPolynomial τ R) : aeval A c.polynomial = c.eval C A := by
    change (aeval A).toRingHom (c.eval C X) = _
    rw [Circuit.eval_hom]
    congr 1 <;> funext i <;> simp
  conv_lhs => rw [← hc, eval_subst, ← hD]
  exact circuitSize_le_of_circuit D

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.HittingSetHybrid

/-! # The first vanishing generator substitution

Section 14 specializes the seed positions outside a design row and the later
target variables. It produces a nonzero polynomial in one distinguished
variable with the generator coordinate as a formal root, and retains the
individual degree bound in that variable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace HittingSet

open MvPolynomial

variable {K α β : Type*} [Field K] {s : ℕ}

/-- The point after the first `k` target coordinates have been replaced by generator outputs. -/
def hybridPoint (g : Fin s → MvPolynomial β K) (k : ℕ)
    (t : β → K) (x : Fin s → K) (j : Fin s) : K :=
  if j.val < k then eval t (g j) else x j

/-- The generator substitution followed by evaluation is the composite point evaluation. -/
theorem eval_substitute (g : α → MvPolynomial β K) (t : β → K) (p : MvPolynomial α K) :
    eval t (aeval g p) = eval (fun j => eval t (g j)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp only [map_mul, hp, aeval_X, eval_X]

/-- If full substitution kills the target, a first step kills it at every point. -/
theorem first_vanishing [Infinite K] {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    {g : Fin s → MvPolynomial β K} (hg : aeval g p = 0) :
    ∃ i : Fin s, (∃ t x, eval (hybridPoint g i.val t x) p ≠ 0) ∧
      ∀ t x, eval (hybridPoint g (i.val + 1) t x) p = 0 := by
  classical
  let dead (k : ℕ) := ∀ t x, eval (hybridPoint g k t x) p = 0
  have hs : dead s := by
    intro t x
    have h : hybridPoint g s t x = fun j => eval t (g j) := by funext j; simp [hybridPoint]
    rw [h, ← eval_substitute, hg, map_zero]
  have h0 : ¬ dead 0 := by
    intro h
    apply hp
    apply MvPolynomial.funext
    intro x
    have hx : hybridPoint g 0 0 x = x := by funext j; simp [hybridPoint]
    rw [map_zero, ← hx]
    exact h 0 x
  have hex : ∃ k, dead k := ⟨s, hs⟩
  have hl := Nat.find_min' hex hs
  have hn := Nat.find_spec hex
  generalize he : Nat.find hex = k at hl hn
  cases k with
  | zero => exact (h0 hn).elim
  | succ i =>
    have hi : ¬ dead i := Nat.find_min hex (by omega)
    unfold dead at hi
    push Not at hi
    exact ⟨⟨i, by omega⟩, by simpa [dead] using hi, hn⟩

/-- Retain the variables of a row as indeterminates and fix every other seed coordinate. -/
noncomputable def seedOnRow (row : α ↪ β) (t : β → K) : β → MvPolynomial α K :=
  Function.extend row X (fun j => C (t j))

/-- Each retained position keeps its original variable. -/
theorem seedOnRow_row (row : α ↪ β) (t : β → K) (a : α) :
    seedOnRow row t (row a) = X a := row.injective.extend_apply ..

/-- Specializing the surviving row to its original values recovers the full seed point. -/
theorem eval_seedOnRow (row : α ↪ β) (t : β → K) (j : β) :
    eval (t ∘ row) (seedOnRow row t j) = t j := by
  classical
  by_cases h : ∃ a, row a = j
  · obtain ⟨a, rfl⟩ := h
    simp [seedOnRow_row]
  · rw [seedOnRow, Function.extend_apply' _ _ _ h, eval_C]

/-- One distinguished target variable stays free while earlier generator outputs are
inserted and later variables are set to constants. -/
noncomputable def hybridCoordinate (i j : Fin s) (v : Fin s → MvPolynomial α K)
    (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  if j < i then Polynomial.C (v j) else if j = i then Polynomial.X
  else Polynomial.C (C (x j))

/-- The univariate formal polynomial `B(X,Z)` before the first vanishing step. -/
noncomputable def hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) : Polynomial (MvPolynomial α K) :=
  eval₂ (Polynomial.C.comp C) (fun j => hybridCoordinate i j v x) p

private theorem eval_hybridPolynomial (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) (a : α → K) (z : K) :
    Polynomial.eval₂ (eval a) z (hybridPolynomial p i v x) =
      eval (fun j => if j < i then eval a (v j) else if j = i then z else x j) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [hybridPolynomial]
  | add p q hp hq => simpa [hybridPolynomial] using congrArg₂ (· + ·) hp hq
  | mul_X p j hp =>
    simp only [hybridPolynomial, eval₂_mul, eval₂_X, Polynomial.eval₂_mul, map_mul, eval_X] at *
    rw [hp]
    by_cases hji : j < i <;> by_cases hje : j = i <;> simp [hybridCoordinate, hji, hje]

/-- Specialization preserves the individual degree bound in the distinguished variable. -/
theorem hybridPolynomial_natDegree_le (p : MvPolynomial (Fin s) K) (i : Fin s)
    (v : Fin s → MvPolynomial α K) (x : Fin s → K) :
    (hybridPolynomial p i v x).natDegree ≤ p.degreeOf i := by
  classical
  unfold hybridPolynomial
  conv_lhs => rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial]
  simp_rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  apply (Polynomial.natDegree_C_mul_le ..).trans
  apply (Polynomial.natDegree_prod_le ..).trans
  calc
    _ ≤ ∑ j, m j * (hybridCoordinate i j v x).natDegree :=
      Finset.sum_le_sum fun _ _ => Polynomial.natDegree_pow_le
    _ = m i := by
      rw [Finset.sum_eq_single i]
      · simp [hybridCoordinate]
      · intro j _ hji
        by_cases hj : j < i <;> simp [hybridCoordinate, hj, hji]
      · simp
    _ ≤ p.degreeOf i := monomial_le_degreeOf i hm

/-- For a row-indexed generator, the specialized polynomial has the original hard
polynomial as a root. The polynomial is nonzero and its degree in the distinguished
variable is at most the corresponding individual degree of the target. -/
theorem hybrid_root [Infinite K] (row : Fin s → α ↪ β) (f : MvPolynomial α K)
    {p : MvPolynomial (Fin s) K} (hp : p ≠ 0)
    (hzero : aeval (fun j => rename (row j) f) p = 0) :
    ∃ (i : Fin s) (t : β → K) (x : Fin s → K),
      let g := fun j => aeval (seedOnRow (row i) t) (rename (row j) f)
      let B := hybridPolynomial p i g x
      B ≠ 0 ∧ Polynomial.eval f B = 0 ∧ B.natDegree ≤ p.degreeOf i := by
  classical
  let G := fun j => rename (row j) f
  obtain ⟨i, ⟨t, x, hbefore⟩, hafter⟩ := first_vanishing hp hzero
  refine ⟨i, t, x, ?_⟩
  let e := seedOnRow (row i) t
  let v := fun j => aeval e (G j)
  let B := hybridPolynomial p i v x
  have vself : v i = f := by
    change aeval e (rename (row i) f) = _
    rw [aeval_rename]
    have he : e ∘ row i = X := funext (seedOnRow_row (row i) t)
    rw [he, aeval_X_left_apply]
  have hv (a : α → K) (j : Fin s) : eval a (v j) = eval (fun l => eval a (e l)) (G j) :=
    eval_substitute ..
  refine ⟨?_, ?_, hybridPolynomial_natDegree_le ..⟩
  · intro hz
    change B = 0 at hz
    have h := eval_hybridPolynomial p i v x (t ∘ row i) (x i)
    change Polynomial.eval₂ _ _ B = _ at h
    rw [hz, Polynomial.eval₂_zero] at h
    apply hbefore
    convert h.symm using 3
    funext j
    rw [hv]
    simp only [e, eval_seedOnRow, hybridPoint, G]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega
  · apply MvPolynomial.funext
    intro a
    have h := eval_hybridPolynomial p i v x a (eval a f)
    change Polynomial.eval₂ _ _ B = _ at h
    change (eval a) (Polynomial.eval f B) = (eval a) 0
    rw [map_zero, Polynomial.eval, Polynomial.hom_eval₂, RingHom.comp_id, h]
    have hz := hafter (fun l => eval a (e l)) x
    convert hz using 3
    funext j
    change (if j < i then eval a (v j) else if j = i then eval a f else x j) =
      (if j.val < i.val + 1 then eval (fun l => eval a (e l)) (G j) else x j)
    rw [← hv, ← vself]
    split_ifs with h1 h2 h3 <;> first | rfl | subst_vars; rfl | exfalso; omega

end HittingSet

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveLaurentOrder

/-!
# Laurent orders of the bounded eliminant

At a discrete branch with uniformizing variable `s`, the deformation
parameter has order `e > 0`. A nonzero coefficient polynomial in `t` has
order exactly `e` times its trailing degree. Thus a root of a nonzero
bivariate relation with bounded `t`-degree cannot have an arbitrarily
large pole: otherwise the top power of the root is the unique summand of
least order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open HahnSeries

/-- A summand of strictly least order survives a finite sum of Laurent series. -/
theorem order_sum_of_unique_min {κ I : Type*} [Field κ]
    (s : Finset I) (f : I → LaurentSeries κ) (i : I) (hi : i ∈ s) (hn : f i ≠ 0)
    (hmin : ∀ j ∈ s, j ≠ i → (f i).order < (f j).order) :
    ∑ j ∈ s, f j ≠ 0 ∧ (∑ j ∈ s, f j).order = (f i).order := by
  classical
  have hc : (∑ j ∈ s, f j).coeff (f i).order = (f i).coeff (f i).order := by
    rw [coeff_sum]
    exact Finset.sum_eq_single i (fun j hj hji => coeff_eq_zero_of_lt_order (hmin j hj hji))
      (fun h => (h hi).elim)
  have hne := hc.trans_ne (coeff_order_eq_zero.not.mpr hn)
  have h := ne_zero_of_coeff_ne_zero hne
  refine ⟨h, le_antisymm (order_le_of_coeff_ne_zero hne) ((le_order_iff_forall h).mpr ?_)⟩
  intro k hk
  rw [coeff_sum]
  refine Finset.sum_eq_zero fun j hj => coeff_eq_zero_of_lt_order ?_
  obtain rfl | ne := eq_or_ne j i
  · exact hk
  · exact hk.trans (hmin _ hj ne)

/-- Under any field embedding into Laurent series every nonzero element of a
finite constant field has order zero. -/
theorem order_finite_scalar {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (a : E) (ha : a ≠ 0) : (φ a).order = 0 := by
  classical
  let := Fintype.ofFinite E
  have eq := FiniteField.pow_card_sub_one_eq_one a ha
  have hn : 0 < Fintype.card E - 1 := by
    have h := Fintype.one_lt_card (α := E)
    omega
  have he := congrArg (fun y : E => (φ y).order) eq
  simp only [map_pow, order_pow, nsmul_eq_mul, map_one, order_one] at he
  exact (mul_eq_zero.mp he).resolve_left (Int.natCast_ne_zero.mpr hn.ne')

/-- The exact order of a nonzero polynomial in the positive-order deformation
parameter. -/
theorem order_eval₂_at_positive_parameter {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ : LaurentSeries κ) (hτ : 0 < τ.order)
    (p : Polynomial E) (hp : p ≠ 0) :
    p.eval₂ φ τ ≠ 0 ∧ (p.eval₂ φ τ).order = (p.natTrailingDegree : ℤ) * τ.order := by
  have ht : τ ≠ 0 := fun hz => by simp [hz] at hτ
  let f := fun j => φ (p.coeff j) * τ ^ j
  have ho (j) (hj : j ∈ p.support) : (f j).order = (j : ℤ) * τ.order := by
    have hj' := Polynomial.mem_support_iff.mp hj
    simp [f, order_mul ((map_ne_zero_iff _ φ.injective).mpr hj') (pow_ne_zero _ ht),
      order_finite_scalar φ _ hj', order_pow]
  let m := p.natTrailingDegree
  have hm : m ∈ p.support := Polynomial.natTrailingDegree_mem_support_of_nonzero hp
  have hfm : f m ≠ 0 := mul_ne_zero ((map_ne_zero_iff _ φ.injective).mpr
    (Polynomial.mem_support_iff.mp hm)) (pow_ne_zero _ ht)
  have h := order_sum_of_unique_min p.support f m hm hfm (fun j hj hjm => by
    rw [ho _ hm, ho _ hj]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.natTrailingDegree_le_of_mem_supp _ hj) hjm.symm)) hτ)
  rw [Polynomial.eval₂_eq_sum]
  change (∑ j ∈ p.support, f j) ≠ 0 ∧ (∑ j ∈ p.support, f j).order = _
  exact ⟨h.1, h.2.trans (ho _ hm)⟩

/-- The pole of a root of a nonzero bivariate eliminant is bounded by the
parameter ramification index times the maximum coefficient degree in `t`. -/
theorem order_bound_of_eliminant {E κ : Type*} [Field E] [Finite E] [Field κ]
    (φ : E →+* LaurentSeries κ) (τ w : LaurentSeries κ) (hτ : 0 < τ.order)
    (Q : Polynomial (Polynomial E)) (hQ : Q ≠ 0) (D : ℕ)
    (hD : ∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ D)
    (hroot : Q.eval₂ (Polynomial.eval₂RingHom φ τ) w = 0) :
    -(D : ℤ) * τ.order ≤ w.order := by
  by_contra! hw
  have hneg : w.order < 0 := lt_of_lt_of_le hw
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Int.natCast_nonneg D)) hτ.le)
  have hne : w ≠ 0 := fun hz => by simp [hz] at hneg
  let f := fun j => (Q.coeff j).eval₂ φ τ * w ^ j
  let m := Q.natDegree
  have hm : m ∈ Q.support := Polynomial.natDegree_mem_support_of_nonzero hQ
  have he j (hj : j ∈ Q.support) := order_eval₂_at_positive_parameter φ τ hτ (Q.coeff j)
    (Polynomial.mem_support_iff.mp hj)
  have ho j (hj : j ∈ Q.support) : (f j).order =
      ((Q.coeff j).natTrailingDegree : ℤ) * τ.order + j * w.order := by
    rw [show f j = (Q.coeff j).eval₂ φ τ * w ^ j from rfl,
      order_mul (he j hj).1 (pow_ne_zero j hne), (he j hj).2, order_pow, nsmul_eq_mul]
  have hmin j (hj : j ∈ Q.support) (hjm : j ≠ m) : (f m).order < (f j).order := by
    rw [ho _ hm, ho _ hj]
    have hjm' : (j : ℤ) + 1 ≤ m := by exact_mod_cast
      (lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ hj) hjm)
    have hd : ((Q.coeff m).natTrailingDegree : ℤ) ≤ D := by
      exact_mod_cast ((Q.coeff m).natTrailingDegree_le_natDegree.trans (hD m hm))
    have h1 := mul_le_mul_of_nonneg_right hd hτ.le
    have h2 := mul_le_mul_of_nonpos_right hjm' hneg.le
    have h3 : 0 ≤ ((Q.coeff j).natTrailingDegree : ℤ) * τ.order := by positivity
    linarith
  apply (order_sum_of_unique_min Q.support f m hm
    (mul_ne_zero (he m hm).1 (pow_ne_zero _ hne)) hmin).1
  rw [Polynomial.eval₂_eq_sum] at hroot
  exact hroot

end Branch

end BorderVNP
end Computability
end OAI

end
