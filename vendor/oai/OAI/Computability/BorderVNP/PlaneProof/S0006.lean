module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import Mathlib.Data.List.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Group.Action
public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Log
public import OAI.Computability.VPVNP.VerifierMachineNetwork
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Cast.Field
public import Mathlib.Data.Rat.BigOperators
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CellSparse

/-!
# Sparse records for the private cell contraction (§§7.3, 8.3 and 11)

Addresses count bits in the cell's assignment bank. Internal wires occupy one slot each
and supplied boundary and delivery bits follow them. A one-copy site box lives in a
directory and can be invoked at many strides without duplicating its description.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

/-- A rectangular bit slice. Copies advance by `copyStride`, lanes by `laneStride`. -/
structure Port where
  /-- Starting assignment-bank position. -/
  base : ℕ
  /-- Distance between corresponding bits of consecutive copies. -/
  copyStride : ℕ
  /-- Distance between consecutive lanes in a copy. -/
  laneStride : ℕ
  deriving DecidableEq

/-- Number of a single bit in a repeated port. -/
def Port.atBit (p : Port) (copy lane : ℕ) : ℕ := p.base + copy * p.copyStride + lane * p.laneStride

/-- A one-copy private factor. A row is addressed in little-endian order by the
listed relative wire indices. A Boolean table passes or rejects the assignment.
A signed table toggles its sign on true rows. A gadget table counts its selected
position even if that position will later evaluate to the field scalar zero. -/
inductive Factor where
  | truth (wires : List ℕ) (rows : List Bool)
  | sign (wires : List ℕ) (negativeRows : List Bool)
  | gadget (wires : List ℕ) (position : List ℕ)
  | unary (wire : ℕ) (reportedUse : Port)
  deriving DecidableEq

/-- Route one term's original input lanes to the compact cable indexed by the
number of strictly earlier occurrences of that term in the selector word. -/
structure Route where
  /-- Term code whose copies use this route. -/
  term : ℕ
  /-- Number of lanes in each occurrence. -/
  lanes : ℕ
  /-- Port addressed by original copy index. -/
  original : Port
  /-- Port addressed by occurrence index within the term. -/
  compact : Port
  deriving DecidableEq

/-- Public descriptors for repeated local constraints. Concatenation is equality
on consecutive ranges. For a box, `id` selects private metadata stored once. -/
inductive Record where
  | zero (copies lanes : ℕ) (p : Port)
  | equal (copies lanes : ℕ) (src dst : Port)
  | box (id base copies stride : ℕ)
  | profile (copies : ℕ) (selector : Port) (selectorWidth : ℕ)
      (histogram : List ℕ) (routes : List Route)
  deriving DecidableEq

/-- A cell input provides a private box directory and the sparse public rows.
Multiplicity bits report the number of selected positions with a given gadget ID. -/
structure Directory where
  /-- Per-site private one-copy factor descriptions. -/
  boxes : List (List Factor)
  /-- Public wiring and profile descriptions. -/
  records : List Record
  /-- Little-endian bit addresses of the proposed count for each gadget ID. -/
  reportedCounts : List (List ℕ)
  deriving DecidableEq

/-- Read a little-endian nonnegative integer at an ordered list of bit addresses. -/
def word (bank : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | a :: xs => (if bank a then 1 else 0) + 2 * word bank xs

/-- The bit addresses occupied by one copy of a contiguous or strided port. -/
def Port.lanes (p : Port) (copy width : ℕ) : List ℕ :=
  (List.range width).map (p.atBit copy)

/-- A profile's selected term at a copy. -/
def label (bank : ℕ → Bool) (selector : Port) (width i : ℕ) : ℕ :=
  word bank (selector.lanes i width)

/-- Number of occurrences strictly before the named copy. -/
def earlier (bank : ℕ → Bool) (selector : Port) (width term i : ℕ) : ℕ :=
  ((List.range i).map (label bank selector width)).count term

/-- All selector codes are in range, the advertised histogram is correct, and
the lanes of each selected term are in occurrence order on its compact cable. -/
def profileValid (bank : ℕ → Bool) (copies : ℕ) (selector : Port) (width : ℕ)
    (histogram : List ℕ) (routes : List Route) : Prop :=
  (∀ i < copies, label bank selector width i < histogram.length) ∧
  (∀ a : Fin histogram.length, earlier bank selector width a copies = histogram[a]) ∧
  ∀ r ∈ routes, r.term < histogram.length ∧ ∀ i < copies, label bank selector width i = r.term →
    ∀ lane < r.lanes, bank (r.original.atBit i lane) =
      bank (r.compact.atBit (earlier bank selector width r.term i) lane)

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochMatching

/-!
# Matching direction bins in a shortening epoch

In Lemma 6.1, page 19, the permutations of bin addresses preserve segment length.
At seed `b` we use the smallest width among the bins `A j b`. Integer pooling
divides each count by the number of directions, then groups the resulting pool
into blocks of the given width. The estimates here include both losses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Finset

variable {ι β : Type*} [Fintype ι] [Nonempty ι] [Fintype β]

/-- The smallest count among the directions of one seed bin. -/
noncomputable def leastCount {R : Type*} [LinearOrder R] (f : ι → R) : R :=
  (univ.image f).min' (univ_nonempty.image f)

private theorem leastCount_le {R : Type*} [LinearOrder R] (f : ι → R) (i : ι) :
    leastCount f ≤ f i :=
  min'_le _ _ (mem_image_of_mem _ (mem_univ i))

private theorem leastCount_attained {R : Type*} [LinearOrder R] (f : ι → R) :
    ∃ i, f i = leastCount f := by
  classical
  obtain ⟨i, _, hi⟩ := mem_image.mp (min'_mem _ (univ_nonempty.image f))
  exact ⟨i, hi⟩

private theorem leastCount_comp {R S : Type*} [LinearOrder R] [LinearOrder S]
    (f : ι → R) {g : R → S} (hg : Monotone g) :
    leastCount (g ∘ f) = g (leastCount f) := by
  obtain ⟨i, hi⟩ := leastCount_attained f
  obtain ⟨j, hj⟩ := leastCount_attained (g ∘ f)
  apply le_antisymm
  · simpa [Function.comp_apply, hi] using leastCount_le (g ∘ f) i
  · rw [← hj]
    exact hg (leastCount_le f j)

private theorem leastCount_sub_le (x y : ι → ℝ) :
    leastCount x - leastCount y ≤ ∑ i, |x i - y i| := by
  obtain ⟨j, hj⟩ := leastCount_attained y
  calc
    leastCount x - leastCount y ≤ x j - y j := by rw [← hj]; gcongr; exact leastCount_le _ _
    _ ≤ |x j - y j| := le_abs_self _
    _ ≤ ∑ i, |x i - y i| := single_le_sum (fun i _ => abs_nonneg (x i - y i)) (mem_univ j)

/-- The matched length before rounding. Dividing every bin into pools cancels
the number of matched directions at each seed. -/
noncomputable def matchedLength (A : ι → Equiv.Perm β) (length x : β → ℝ) : ℝ :=
  ∑ b, length b * leastCount (fun j => x (A j b))

/-- Dividing the combined counts by the number of packs divides the matched length
by the same factor. -/
theorem matchedLength_div (A : ι → Equiv.Perm β) (length x : β → ℝ) {K : ℝ} (hK : 0 ≤ K) :
    matchedLength A length (fun b => x b / K) = matchedLength A length x / K := by
  unfold matchedLength
  rw [Finset.sum_div]
  apply sum_congr rfl
  intro b _
  rw [mul_div_assoc]
  congr 1
  exact leastCount_comp (fun j => x (A j b)) (g := fun r => r / K)
    (fun _ _ h => div_le_div_of_nonneg_right h hK)

/-- For invariant ideal counts the whole mean length is matched. -/
theorem matchedLength_invariant (A : ι → Equiv.Perm β) (length x : β → ℝ)
    (hx : ∀ j b, x (A j b) = x b) :
    matchedLength A length x = ∑ b, length b * x b := by
  apply sum_congr rfl
  intro b _
  obtain ⟨j, hj⟩ := leastCount_attained (fun j => x (A j b))
  rw [← hj, hx]

/-- The weighted Lipschitz estimate used to pass from ideal to actual motions. -/
theorem matchedLength_lipschitz (A : ι → Equiv.Perm β) (length x y : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b) :
    |matchedLength A length x - matchedLength A length y| ≤
      Fintype.card ι * ∑ b, length b * |x b - y b| := by
  classical
  have hmin (b : β) :
      |leastCount (fun j => x (A j b)) - leastCount (fun j => y (A j b))| ≤
        ∑ j, |x (A j b) - y (A j b)| := by
    rw [abs_le]
    constructor
    · have h := leastCount_sub_le (fun j => y (A j b)) (fun j => x (A j b))
      simp_rw [abs_sub_comm (y _) (x _)] at h
      linarith
    · exact leastCount_sub_le _ _
  unfold matchedLength
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ b, |length b * leastCount (fun j => x (A j b)) -
        length b * leastCount (fun j => y (A j b))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ b, length b * ∑ j, |x (A j b) - y (A j b)| := by
      apply sum_le_sum
      intro b _
      rw [← mul_sub, abs_mul, abs_of_nonneg (hpos b)]
      exact mul_le_mul_of_nonneg_left (hmin b) (hpos b)
    _ = ∑ j, ∑ b, length (A j b) * |x (A j b) - y (A j b)| := by
      simp_rw [mul_sum, hpres]
      rw [sum_comm]
    _ = _ := by
      simp_rw [Equiv.sum_comp (A _) (fun b => length b * |x b - y b|)]
      simp

/-- A half-length lower bound for an actual mean near the invariant ideal mean. -/
theorem half_length_le_matchedLength (A : ι → Equiv.Perm β) (length actual ideal : β → ℝ)
    (hpos : ∀ b, 0 ≤ length b) (hpres : ∀ j b, length (A j b) = length b)
    (hinv : ∀ j b, ideal (A j b) = ideal b)
    (herr : Fintype.card ι * ∑ b, length b * |actual b - ideal b| ≤
      (∑ b, length b * ideal b) / 2) :
    (∑ b, length b * ideal b) / 2 ≤ matchedLength A length actual := by
  have h := matchedLength_lipschitz A length actual ideal hpos hpres
  rw [matchedLength_invariant A length ideal hinv, abs_le] at h
  linarith [h.1]

/-- Matched bits at a seed after forming the direction pools and rounding the
common pool down to a whole number of width-`m` blocks. -/
noncomputable def pooledBits (m : ℕ) (x : ι → ℕ) : ℕ :=
  Fintype.card ι * (m * (leastCount (fun j => x j / Fintype.card ι) / m))

/-- The exact loss from pooling and block rounding is a single remainder. -/
theorem pooledBits_add_mod (m : ℕ) (x : ι → ℕ) :
    pooledBits m x + leastCount x % (Fintype.card ι * m) = leastCount x := by
  let d := Fintype.card ι
  have hdiv : leastCount (fun j => x j / d) = leastCount x / d :=
    leastCount_comp x (g := fun n => n / d) (fun _ _ h => Nat.div_le_div_right h)
  change d * (m * (leastCount (fun j => x j / d) / m)) + _ = _
  rw [hdiv, Nat.div_div_eq_div_mul, ← Nat.mul_assoc, Nat.mul_comm, Nat.div_add_mod']

/-- The total weighted loss is at most one `D * m` block per seed address. -/
theorem pooledLength_loss_le (A : ι → Equiv.Perm β) (length : β → ℝ)
    (counts : β → ℕ) {m : ℕ} (hm : 0 < m) (hpos : ∀ b, 0 ≤ length b) :
    matchedLength A length (fun b => counts b) -
        ∑ b, length b * pooledBits m (fun j => counts (A j b)) ≤
      ∑ b, length b * (Fintype.card ι * m : ℕ) := by
  unfold matchedLength
  rw [← sum_sub_distrib]
  apply sum_le_sum
  intro b _
  rw [← mul_sub]
  apply mul_le_mul_of_nonneg_left _ (hpos b)
  let x : ι → ℕ := fun j => counts (A j b)
  have hmin : leastCount (fun j => (x j : ℝ)) = ((leastCount x : ℕ) : ℝ) :=
    leastCount_comp x (g := fun n => (n : ℝ)) (fun _ _ h => Nat.cast_le.mpr h)
  change leastCount (fun j => (x j : ℝ)) - (pooledBits m x : ℝ) ≤ _
  rw [hmin, sub_le_iff_le_add]
  have h := pooledBits_add_mod m x
  have hr := Nat.mod_lt (leastCount x) (Nat.mul_pos (Fintype.card_pos (α := ι)) hm)
  exact_mod_cast (show leastCount x ≤ Fintype.card ι * m + pooledBits m x by omega)

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochConcentration

/-!
# Concentration of independent pack motions

In §6 a single motion moves a whole pack, so bins inside a pack may be perfectly
correlated. Independence is needed only across packs. Here the distribution of
each motion is any finite distribution, including the finite frame list followed
by a uniform deck translation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open scoped BigOperators

variable {I M B : Type*} [Fintype I] [Fintype M] [Fintype B]

/-- The mean count in one bin of one pack. -/
noncomputable def motionMean (p : I → M → ℝ) (x : I → M → B → ℝ) (i : I) (b : B) : ℝ :=
  ∑ m, p i m * x i m b

/-- The squared Euclidean norm of a bin array. -/
noncomputable def binEnergy (x : B → ℝ) : ℝ := ∑ b, (x b) ^ 2

private theorem product_moment [DecidableEq I] (p f : I → M → ℝ) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * ∏ i, f i (ω i)) =
      ∏ i, ∑ m, p i m * f i m := by
  simp only [← Finset.prod_mul_distrib, Fintype.prod_sum]

/-- The expectation of a function of one coordinate in the finite product law is its marginal mean. -/
theorem single_moment [DecidableEq I] (p : I → M → ℝ) (hp : ∀ i, ∑ m, p i m = 1)
    (i : I) (f : M → ℝ) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * f (ω i)) = ∑ m, p i m * f m := by
  have h (j : I) : (∑ m, p j m * (if j = i then f m else 1)) =
      if j = i then ∑ m, p j m * f m else 1 := by
    by_cases he : j = i <;> simp [he, hp]
  simpa only [Fintype.prod_ite_eq', h] using
    product_moment p (fun j m => if j = i then f m else 1)

private theorem mixed_moment [DecidableEq I] (p : I → M → ℝ)
    {i j : I} (hij : i ≠ j) (f g : M → ℝ) (hf : ∑ m, p i m * f m = 0) :
    (∑ ω : I → M, (∏ k, p k (ω k)) * (f (ω i) * g (ω j))) = 0 := by
  have h := product_moment p (fun k m =>
    (if k = i then f m else 1) * (if k = j then g m else 1))
  simp only [Finset.prod_mul_distrib, Fintype.prod_ite_eq'] at h
  rw [h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simpa [hij] using hf)

/-- Under the product distribution, the squared deviations of independent
centered pack counts add exactly, even if the bins within each pack are correlated. -/
theorem independent_bin_variance [DecidableEq I] (p : I → M → ℝ)
    (hp : ∀ i, ∑ m, p i m = 1) (z : I → M → B → ℝ)
    (hz : ∀ i b, ∑ m, p i m * z i m b = 0) :
    (∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy (fun b => ∑ i, z i (ω i) b)) =
      ∑ i, ∑ m, p i m * binEnergy (z i m) := by
  have point (b : B) :
      (∑ ω : I → M, (∏ i, p i (ω i)) * (∑ i, z i (ω i) b) ^ 2) =
        ∑ i, ∑ m, p i m * (z i m b) ^ 2 := by
    simp_rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single i]
    · exact single_moment p hp i (fun m => z i m b * z i m b)
    · intro j _ hji
      exact mixed_moment p (Ne.symm hji) _ (fun m => z j m b) (hz i b)
    · simp
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [point]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_energy_center (p : M → ℝ) (hp : ∑ m, p m = 1)
    (x : M → B → ℝ) :
    (∑ m, p m * binEnergy (fun b => x m b - ∑ a, p a * x a b)) =
      (∑ m, p m * binEnergy (x m)) - binEnergy (fun b => ∑ a, p a * x a b) := by
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (f := fun m b => p m * (x m b)^2), ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  let u := ∑ a, p a * x a b
  change (∑ m, p m * (x m b - u)^2) = (∑ m, p m * (x m b)^2) - u^2
  calc
    _ = ∑ m, (p m * (x m b)^2 - (p m * x m b) * (2 * u) + p m * u^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp]; change _ - u * (2 * u) + 1 * u^2 = _; ring

/-- A positive-weight sample attains at most the mean of any observable on the finite law. -/
theorem exists_le_weighted (p f : M → ℝ) (hp : ∀ m, 0 ≤ p m)
    (h1 : ∑ m, p m = 1) :
    ∃ m, 0 < p m ∧ f m ≤ ∑ a, p a * f a := by
  have hpos : 0 < ∑ m, p m := by rw [h1]; norm_num
  obtain ⟨k, hk, hkpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun m _ => hp m)).mp hpos
  by_contra! hn
  let v := ∑ a, p a * f a
  have hlt : (∑ a, p a * v) < ∑ a, p a * f a :=
    Finset.sum_lt_sum (fun a _ => by
      by_cases h : p a = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (hn a (lt_of_le_of_ne (hp a) (Ne.symm h))).le (hp a))
      ⟨k, hk, mul_lt_mul_of_pos_left (hn k hkpos) hkpos⟩
  rw [← Finset.sum_mul, h1, one_mul] at hlt
  exact lt_irrefl v hlt

/-- Conditional-expectation step used to find the motions on p. 21. Given the
sum `prior` of previously selected centered arrays, a supported motion for the
next pack incurs at most its unconditional squared-deviation budget. -/
theorem choose_next_motion (p : M → ℝ) (hp : ∀ m, 0 ≤ p m) (hp1 : ∑ m, p m = 1)
    (prior : B → ℝ) (z : M → B → ℝ) (hz : ∀ b, ∑ m, p m * z m b = 0) :
    ∃ m, 0 < p m ∧ binEnergy (fun b => prior b + z m b) ≤
      binEnergy prior + ∑ a, p a * binEnergy (z a) := by
  have h (b : B) : (∑ m, p m * (prior b + z m b)^2) =
      (prior b)^2 + ∑ m, p m * (z m b)^2 := calc
    _ = ∑ m, (p m * (prior b)^2 + (p m * z m b) * (2 * prior b) + p m * (z m b)^2) :=
      Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
                    ← Finset.sum_mul, hp1, hz]; ring
  obtain ⟨m, hm, hv⟩ := exists_le_weighted p (fun m => binEnergy (fun b => prior b + z m b)) hp hp1
  refine ⟨m, hm, hv.trans_eq ?_⟩
  simp_rw [binEnergy, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [h]
  rw [Finset.sum_add_distrib, Finset.sum_comm (f := fun b m => p m * (z m b)^2)]

/-- Equation (6.2). A single joint placement controls all bin errors together.
Here `tiles` is the number of output tiles and `radius` is the uniform bound
on the tile-normalized norm of one moved pack (the manuscript's `C Xmax`). -/
theorem exists_concentrated_motions [Nonempty I]
    (p : I → M → ℝ) (hp : ∀ i m, 0 ≤ p i m) (hp1 : ∀ i, ∑ m, p i m = 1)
    (x : I → M → B → ℝ) {tiles radius : ℝ} (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i m, tiles * binEnergy (x i m) ≤ radius ^ 2) :
    ∃ ω : I → M, Real.sqrt tiles *
        Real.sqrt (binEnergy (fun b =>
          (∑ i, x i (ω i) b) / Fintype.card I -
          (∑ i, motionMean p x i b) / Fintype.card I)) ≤ radius / Real.sqrt (Fintype.card I) := by
  classical
  let k : ℝ := Fintype.card I
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast (Fintype.card_pos (α := I))
  let z := fun i m b => x i m b - motionMean p x i b
  have hz i b : ∑ m, p i m * z i m b = 0 := by
    simp [z, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp1, motionMean]
  let w := fun ω : I → M => ∏ i, p i (ω i)
  have hw : ∑ ω, w ω = 1 := by simp [w, ← Fintype.prod_sum, hp1]
  obtain ⟨ω, _, hω⟩ := exists_le_weighted w (fun ω => binEnergy (fun b => ∑ i, z i (ω i) b))
    (fun _ => Finset.prod_nonneg fun _ _ => hp _ _) hw
  change binEnergy _ ≤ ∑ ω : I → M, (∏ i, p i (ω i)) * binEnergy _ at hω
  rw [independent_bin_variance p hp1 z hz] at hω
  have hi (i : I) : tiles * (∑ m, p i m * binEnergy (z i m)) ≤ radius^2 := by
    have hc : (∑ m, p i m * binEnergy (z i m)) ≤ ∑ m, p i m * binEnergy (x i m) := by
      rw [show (∑ m, p i m * binEnergy (z i m)) = _ from
        weighted_energy_center (p i) (hp1 i) (x i)]
      exact sub_le_self _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    calc
      _ ≤ tiles * (∑ m, p i m * binEnergy (x i m)) := mul_le_mul_of_nonneg_left hc ht
      _ = ∑ m, p i m * (tiles * binEnergy (x i m)) := by simp only [Finset.mul_sum, mul_left_comm]
      _ ≤ ∑ m, p i m * radius ^ 2 :=
        Finset.sum_le_sum fun m _ => mul_le_mul_of_nonneg_left (hbound i m) (hp i m)
      _ = radius ^ 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  let e := binEnergy (fun b => ∑ i, z i (ω i) b)
  have he : tiles * e ≤ k * radius ^ 2 := calc
    _ ≤ tiles * (∑ i, ∑ m, p i m * binEnergy (z i m)) := mul_le_mul_of_nonneg_left hω ht
    _ = _ := Finset.mul_sum ..
    _ ≤ ∑ _i : I, radius ^ 2 := Finset.sum_le_sum fun i _ => hi i
    _ = _ := by simp [k]
  refine ⟨ω, ?_⟩
  have hn : binEnergy (fun b => (∑ i, x i (ω i) b) / k - (∑ i, motionMean p x i b) / k) =
      e / k ^ 2 := by
    unfold e binEnergy
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b _
    dsimp [z]
    rw [← sub_div, div_pow, Finset.sum_sub_distrib]
  have he0 : 0 ≤ e := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [hn, Real.sqrt_div he0, Real.sqrt_sq hk.le,
    ← mul_div_assoc, ← Real.sqrt_mul ht, div_le_div_iff₀ hk (Real.sqrt_pos.2 hk)]
  have hroot := Real.sqrt_le_sqrt he
  rw [Real.sqrt_mul hk.le, Real.sqrt_sq hr] at hroot
  calc
    _ ≤ (Real.sqrt k * radius) * Real.sqrt k := mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg _)
    _ = radius * k := by rw [mul_comm (Real.sqrt k) radius, mul_assoc, Real.mul_self_sqrt hk.le]

/-- Distributing tile counts to bins with at most `degree` predecessor tiles
in each bin increases the squared norm by at most that factor. An input tile
may distribute its bits across several output bins. -/
theorem binEnergy_of_local_placement {A : Type*} [Fintype A] (source : A → ℝ)
    (neighbors : B → Finset A) (flow : A → B → ℝ) {degree : ℝ}
    (hdeg : ∀ b, ((neighbors b).card : ℝ) ≤ degree) (hd : 0 ≤ degree)
    (hf : ∀ a b, 0 ≤ flow a b) (hm : ∀ a, ∑ b, flow a b ≤ source a) :
    binEnergy (fun b => ∑ a ∈ neighbors b, flow a b) ≤ degree * binEnergy source := by
  classical
  have hb (b : B) : (∑ a ∈ neighbors b, flow a b)^2 ≤ degree * (∑ a, (flow a b)^2) := calc
    _ ≤ ((neighbors b).card : ℝ) * (∑ a ∈ neighbors b, (flow a b)^2) :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ degree * (∑ a, (flow a b)^2) :=
      mul_le_mul (hdeg b) (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)) (Finset.sum_nonneg fun _ _ => sq_nonneg _) hd
  have ha (a : A) : (∑ b, (flow a b)^2) ≤ (source a)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun b _ => hf a b)).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun b _ => hf a b)) (hm a) 2)
  calc
    _ ≤ ∑ b, degree * (∑ a, (flow a b)^2) := Finset.sum_le_sum fun b _ => hb b
    _ = degree * (∑ a, ∑ b, (flow a b)^2) := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ha a) hd

/-- A mean count array with uniformly bounded mass per tile has normalized
Euclidean norm at most its total mass bound. -/
theorem uniform_tile_mean_norm {T : Type*} [Fintype T] [Nonempty T]
    (g : T × B → ℝ) (hg : ∀ t b, 0 ≤ g (t, b)) {mass : ℝ} (hm : 0 ≤ mass)
    (hu : ∀ t, ∑ b, g (t,b) ≤ mass / Fintype.card T) :
    Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy g) ≤ mass := by
  let k : ℝ := Fintype.card T
  have hk : 0 < k := by dsimp [k]; exact_mod_cast (Fintype.card_pos (α := T))
  have hb t : ∑ b, (g (t,b))^2 ≤ (mass / k)^2 :=
    (Finset.sum_sq_le_sq_sum_of_nonneg fun b _ => hg t b).trans
      (pow_le_pow_left₀ (Finset.sum_nonneg fun b _ => hg t b) (hu t) 2)
  have he : binEnergy g ≤ k * (mass / k)^2 := calc
    _ = ∑ t, ∑ b, (g (t,b))^2 := Fintype.sum_prod_type _
    _ ≤ ∑ _ : T, (mass / k)^2 := Finset.sum_le_sum fun t _ => hb t
    _ = _ := by simp [k]
  rw [← Real.sqrt_mul hk.le, Real.sqrt_le_iff]
  refine ⟨hm, (mul_le_mul_of_nonneg_left he hk.le).trans_eq ?_⟩
  field_simp

/-- Cauchy–Schwarz turns the tile-normalized Euclidean estimate into a bound
on the total absolute error, with a constant depending only on the number of
relative addresses per tile. -/
theorem tile_l1_le {T : Type*} [Fintype T] (x : T × B → ℝ) :
    (∑ a, |x a|) ≤ Real.sqrt (Fintype.card B) *
      (Real.sqrt (Fintype.card T) * Real.sqrt (binEnergy x)) := by
  have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun a => |x a|)
  rw [Finset.card_univ, Fintype.card_prod, Nat.cast_mul] at h
  simp only [sq_abs] at h
  have hs := Real.le_sqrt_of_sq_le h
  simpa only [binEnergy, Real.sqrt_mul (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)),
    Real.sqrt_mul (Nat.cast_nonneg _), mul_assoc, mul_left_comm] using hs

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenRecurrence

/-!
# Iteration of the length and concentration estimates

In Lemma 6.1 every pack in round `j` represents `K^j` original packs. Equation (6.3)
averages the lengths of its children but uses the maximum of their concentrations.
The two coordinates therefore have to be bounded separately before combining them
in the final site cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Filter Topology
open scoped BigOperators

/-- The packs and charged quantities in a sequence of combining rounds. -/
structure Batch (K : ℕ) where
  /-- Packs in a round, including any alternative summands that occur there. -/
  Packs : ℕ → Type*
  /-- The `K` input packs combined at a node. -/
  child : ∀ {j}, Packs (j + 1) → Fin K → Packs j
  /-- Total charged length with bit multiplicity. -/
  length : ∀ {j}, Packs j → ℝ
  /-- Tile concentration of positive-length bits. -/
  concentration : ∀ {j}, Packs j → ℝ

/-- Equation (6.3) through round `b`, with `V` a common upper bound on the tile counts. -/
def Batch.Estimates {K : ℕ} (T : Batch K) (hK : 0 < K) (b : ℕ) (r C V : ℝ) : Prop :=
  ∀ j < b, ∀ p : T.Packs (j + 1),
    let average := (∑ i, T.length (T.child p i)) / K
    let maximum := Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
      (fun i => T.concentration (T.child p i))
    T.length p / K ≤ r * average + C * (Real.sqrt K)⁻¹ * maximum + C * V ∧
    T.concentration p / K ≤ C * (average + (Real.sqrt K)⁻¹ * maximum)

/-- Componentwise majorant for per-original-input length and concentration. -/
def envelope (r C t V w x : ℝ) : ℕ → ℝ × ℝ
  | 0 => (w, x)
  | n + 1 =>
    let y := envelope r C t V w x n
    (r * y.1 + C * t * y.2 + C * V, C * (y.1 + t * y.2))

/-- Applying (6.3) to arbitrary children preserves both envelope bounds, with the
unnormalized totals at round `j` multiplied by exactly `K^j`. -/
theorem Batch.le_envelope {K b : ℕ} (T : Batch K) {hK : 0 < K} {r C V w x : ℝ}
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hV : 0 ≤ V) (hstep : T.Estimates hK b r C V)
    (hinput : ∀ p : T.Packs 0, T.length p ≤ w ∧ T.concentration p ≤ x) :
    ∀ j ≤ b, ∀ p : T.Packs j,
      let y := envelope r C (Real.sqrt K)⁻¹ V w x j
      T.length p ≤ (K : ℝ)^j * y.1 ∧ T.concentration p ≤ (K : ℝ)^j * y.2 := by
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  have hk1 : 1 ≤ (K : ℝ) := by exact_mod_cast hK
  have ht : 0 ≤ (Real.sqrt K)⁻¹ := by positivity
  intro j
  induction j with
  | zero => simpa [envelope] using fun (_ : 0 ≤ b) => hinput
  | succ j ih =>
    intro hj p
    let y := envelope r C (Real.sqrt K)⁻¹ V w x j
    let S := (K : ℝ)^j
    have inputs (i : Fin K) := ih (by omega) (T.child p i)
    have havg : (∑ i, T.length (T.child p i)) / K ≤ S * y.1 := by
      apply (div_le_iff₀ hk).2
      calc
        _ ≤ ∑ _ : Fin K, S * y.1 := Finset.sum_le_sum fun i _ => (inputs i).1
        _ = _ := by simp [mul_comm]
    have hmax : Finset.univ.sup' ⟨⟨0, hK⟩, Finset.mem_univ _⟩
        (fun i => T.concentration (T.child p i)) ≤ S * y.2 :=
      Finset.sup'_le _ _ fun i _ => (inputs i).2
    have hround : C * V ≤ S * (C * V) := le_mul_of_one_le_left (mul_nonneg hC hV)
      (one_le_pow₀ hk1)
    obtain ⟨hw, hx⟩ := hstep j (by omega) p
    have hlen := hw.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left havg hr)
      (mul_le_mul_of_nonneg_left hmax (mul_nonneg hC ht))) hround)
    have hconc := hx.trans (mul_le_mul_of_nonneg_left
      (add_le_add havg (mul_le_mul_of_nonneg_left hmax ht)) hC)
    constructor
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hlen
        _ = _ := by change _ = (K : ℝ)^(j+1) * (r * y.1 + C * (Real.sqrt K)⁻¹ * y.2 + C * V)
                    dsimp [S]; ring
    · calc
        _ ≤ _ := (div_le_iff₀ hk).mp hconc
        _ = _ := by change _ = (K : ℝ)^(j+1) * (C * (y.1 + (Real.sqrt K)⁻¹ * y.2))
                    dsimp [S]; ring

private theorem envelope_linear (r C t V M w x : ℝ) (n : ℕ) :
    envelope r C t V (M * w) (M * x) n =
      (M * (envelope r C t 0 w x n).1 + V * (envelope r C t 1 0 0 n).1,
       M * (envelope r C t 0 w x n).2 + V * (envelope r C t 1 0 0 n).2) := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp only [envelope, ih, Prod.mk.injEq]; constructor <;> ring

private theorem continuous_envelope (r C V w x : ℝ) (n : ℕ) :
    Continuous (fun t => envelope r C t V w x n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    have hf := ih.fst
    have hs := ih.snd
    change Continuous (fun t => (_, _))
    exact ((continuous_const.mul hf).add ((continuous_const.mul continuous_id).mul hs)
      |>.add continuous_const).prodMk (continuous_const.mul (hf.add (continuous_id.mul hs)))

private theorem envelope_zero_fst (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x n).1 = r^n * w := by
  induction n with
  | zero => simp [envelope]
  | succ n ih => simp [envelope, ih, pow_succ', mul_assoc]

private theorem envelope_zero_snd (r C w x : ℝ) (n : ℕ) :
    (envelope r C 0 0 w x (n+1)).2 = C * (r^n * w) := by
  simp [envelope, envelope_zero_fst]

/-- The normalized output site cost has coefficient at most `1/2` on the maximum
input cost. The number of steps is chosen before the pattern constants `C`,
`Cin` and `Cout`; the site weight is chosen before the sufficiently large
integer fan-in. Here `A` bounds nonlocal rounded bits by charged length and `L`
bounds initial length by nonlocal bits. -/
theorem exists_shortening_epoch {r L A : ℝ} (hr : 0 ≤ r) (hr' : r < 1)
    (hL : 0 ≤ L) (hA : 0 ≤ A) :
    ∃ b : ℕ, 0 < b ∧ ∀ C Cin Cout : ℝ, 0 ≤ C → 0 ≤ Cin → 0 ≤ Cout →
      ∃ weight : ℝ, 0 < weight ∧ ∃ E : ℝ, 0 < E ∧
        ∀ᶠ K : ℕ in atTop, ∃ hK : 0 < K, ∀ (T : Batch K) (M V : ℝ), 0 ≤ M → 0 ≤ V →
          T.Estimates hK b r C V →
          (∀ p : T.Packs 0, T.length p ≤ M * L ∧ T.concentration p ≤ M * (Cin / weight)) →
          ∀ p : T.Packs b,
            (A * T.length p + weight * Cout * T.concentration p) / (K : ℝ)^b ≤
              M / 2 + E * V := by
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one hr hr').const_mul (A * L)
  have hsmall : ∀ᶠ b : ℕ in atTop, A * L * r^b < 1/8 :=
    (by simpa using hlim : Tendsto (fun b : ℕ => A * L * r^b) atTop (𝓝 0)).eventually
      (gt_mem_nhds (by norm_num))
  obtain ⟨b, hb⟩ := eventually_atTop.mp hsmall
  refine ⟨b+1, by omega, ?_⟩
  intro C Cin Cout hC _ hCout
  let D := Cout * (C * (r^b * L))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let weight := 1 / (8 * (D + 1))
  have hweight : 0 < weight := by dsimp [weight]; positivity
  have hweighted : weight * D < 1/8 := by
    dsimp [weight]; rw [one_div_mul_eq_div, div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  let cost := fun t V w x : ℝ =>
    A * (envelope r C t V w x (b+1)).1 + weight * Cout * (envelope r C t V w x (b+1)).2
  have cont (V w x : ℝ) : Continuous (fun t => cost t V w x) :=
    (continuous_const.mul (continuous_envelope _ _ _ _ _ _).fst).add
      (continuous_const.mul (continuous_envelope _ _ _ _ _ _).snd)
  have hcost : cost 0 0 L (Cin / weight) < 1/2 := by
    dsimp only [cost]
    rw [envelope_zero_fst, envelope_zero_snd]
    dsimp only [D] at hweighted
    linarith only [hb (b+1) (by omega), hweighted]
  let E := max 0 (cost 0 1 0 0) + 1
  have hE : 0 < E := by dsimp [E]; linarith [le_max_left 0 (cost 0 1 0 0)]
  have htiles : cost 0 1 0 0 < E := by dsimp [E]; linarith [le_max_right 0 (cost 0 1 0 0)]
  have ht : Tendsto (fun K : ℕ => (Real.sqrt K)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have eventual (V w x e : ℝ) (he : cost 0 V w x < e) :
      ∀ᶠ K : ℕ in atTop, cost (Real.sqrt K)⁻¹ V w x < e :=
    ((cont V w x).continuousAt.tendsto.comp ht).eventually (gt_mem_nhds he)
  refine ⟨weight, hweight, E, hE, ?_⟩
  filter_upwards [eventual 0 L (Cin / weight) _ hcost, eventual 1 0 0 E htiles,
    eventually_gt_atTop 0] with K hinputCoeff htileCoeff hK
  refine ⟨hK, ?_⟩
  intro T M V hM hV hstep hinput p
  have hk : 0 < (K : ℝ) := by exact_mod_cast hK
  obtain ⟨hw, hx⟩ := T.le_envelope hr hC hV hstep hinput _ le_rfl p
  have hbound := add_le_add (mul_le_mul_of_nonneg_left hw hA)
    (mul_le_mul_of_nonneg_left hx (mul_nonneg hweight.le hCout))
  apply (div_le_iff₀ (pow_pos hk _)).mpr
  apply hbound.trans
  rw [envelope_linear]
  calc
    _ = (M * cost (Real.sqrt K)⁻¹ 0 L (Cin / weight) + V * cost (Real.sqrt K)⁻¹ 1 0 0) *
        (K : ℝ)^(b+1) := by dsimp only [cost]; ring
    _ ≤ (M * (1/2) + V * E) * (K : ℝ)^(b+1) :=
      mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_left hinputCoeff.le hM)
        (mul_le_mul_of_nonneg_left htileCoeff.le hV)) (pow_nonneg hk.le _)
    _ = _ := by ring

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochBins

/-!
# Finite bins for moving and matching

A compact set of positions and directions admits arbitrarily fine finite
bins with null boundaries. Taking all finite-group translates of the
membership tests makes the bins equivariant, including at boundary ties.
The expected counts for any invariant ideal law are consequently constant
along the permuted bin addresses used in Lemma 6.1.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric MeasureTheory Set

variable {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X] [MeasurableSpace X]
  [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]

/-- A finite bin code carrying the action on the addresses of directions. -/
structure DirectionBins (G X : Type*) [Group G] [MulAction G X] where
  /-- Type of addresses, including empty bins. -/
  Address : Type
  finiteAddress : Fintype Address
  /-- Public address of a point, with a single outcome even on seams. -/
  code : X → Address
  /-- Action of a signed factor permutation on bin addresses. -/
  perm : G → Equiv.Perm Address
  equivariant : ∀ g x, code (g • x) = perm g (code x)

attribute [instance] DirectionBins.finiteAddress

private theorem null_frontier_finInter {Y : Type*} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure Y) {κ : Type*} (s : Finset κ) (A : κ → Set Y)
    (h : ∀ i ∈ s, μ (frontier (A i)) = 0) :
    μ (frontier (⋂ i ∈ s, A i)) = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.set_biInter_insert]
    exact null_frontier_inter (h _ (Finset.mem_insert_self _ _))
      (ih (fun j hj => h _ (Finset.mem_insert_of_mem hj)))

/-- Arbitrarily small measurable bins with null boundary, permuted exactly by
the finite group. Compactness is needed only on the set of configurations
that can occur, which permits using a closed lifted tile in the full host. -/
theorem exists_directionBins (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ]
    {S : Set X} (hS : IsCompact S) {δ : ℝ} (hδ : 0 < δ) :
    ∃ bins : DirectionBins G X,
      (∀ a, MeasurableSet (bins.code ⁻¹' {a}) ∧ μ (frontier (bins.code ⁻¹' {a})) = 0) ∧
      ∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < δ := by
  classical
  have radius (x : X) : ∃ r ∈ Ioo (0 : ℝ) (δ / 2), μ (frontier (ball x r)) = 0 := by
    simpa using exists_null_frontier_thickening μ {x} (show 0 < δ/2 by positivity)
  choose r hr hnull using radius
  obtain ⟨s, hcover⟩ := hS.elim_finite_subcover (fun x => ball x (r x))
    (fun _ => isOpen_ball) (fun x _ => mem_iUnion.mpr ⟨x, mem_ball_self (hr x).1⟩)
  let n := s.card
  let centers : Fin n → X := fun i => ((Fintype.equivFin s).symm (Fin.cast (by simp [n]) i)).val
  have hc (x : X) (hx : x ∈ S) : ∃ i, x ∈ ball (centers i) (r (centers i)) := by
    obtain ⟨c, hcs, hxc⟩ := mem_iUnion₂.mp (hcover hx)
    let i := (Fintype.equivFin s) ⟨c, hcs⟩
    exact ⟨Fin.cast (by simp [n]) i, by simpa [centers, i] using hxc⟩
  let code (x : X) : (Fin (Fintype.card G) × Fin n → Bool) := fun ji =>
    decide ((Fintype.equivFin G).symm ji.1 • x ∈ ball (centers ji.2) (r (centers ji.2)))
  let right (g : G) := (Fintype.equivFin G).symm.trans ((Equiv.mulRight g).trans (Fintype.equivFin G))
  let perm (g : G) : Equiv.Perm (Fin (Fintype.card G) × Fin n → Bool) :=
    ((right g).prodCongr (Equiv.refl (Fin n))).symm.arrowCongr (Equiv.refl Bool)
  let bins : DirectionBins G X := {
    Address := Fin (Fintype.card G) × Fin n → Bool
    finiteAddress := inferInstance
    code := code
    perm := perm
    equivariant := by
      intro g x
      funext ji
      simp [code, perm, right, mul_smul] }
  refine ⟨bins, ?_, ?_⟩
  · intro a
    let test (ji : Fin (Fintype.card G) × Fin n) : Set X :=
      (((Fintype.equivFin G).symm ji.1 • ·) : X → X) ⁻¹' ball (centers ji.2) (r (centers ji.2))
    let atom (ji : Fin (Fintype.card G) × Fin n) := if a ji then test ji else (test ji)ᶜ
    have hset : bins.code ⁻¹' {a} = ⋂ ji, atom ji := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_iInter]
      change code x = a ↔ ∀ ji, x ∈ atom ji
      rw [funext_iff]
      apply forall_congr'
      intro ji
      cases hj : a ji <;> simp [atom, test, code, hj]
    rw [hset]
    have htest (ji : Fin (Fintype.card G) × Fin n) : MeasurableSet (test ji) :=
      measurableSet_ball.preimage (continuous_const_smul _).measurable
    have hatom (ji : Fin (Fintype.card G) × Fin n) : μ (frontier (atom ji)) = 0 := by
      have hpre : μ (frontier (test ji)) = 0 :=
        measure_mono_null ((continuous_const_smul _).frontier_preimage_subset _)
          (measure_preimage_smul_null (hnull (centers ji.2)) _)
      cases hj : a ji <;> simp [atom, hj, hpre, frontier_compl]
    constructor
    · exact MeasurableSet.iInter fun ji => by cases hj : a ji <;> simp [atom, hj, htest]
    · simpa using null_frontier_finInter μ Finset.univ atom (fun i _ => hatom i)
  · intro x hx y he
    obtain ⟨i, hi⟩ := hc x hx
    have he' := congrFun he ((Fintype.equivFin G) 1, i)
    change code x _ = code y _ at he'
    simp only [code, Equiv.symm_apply_apply, one_smul, decide_eq_decide] at he'
    have hy := he'.mp hi
    change dist x (centers i) < r (centers i) at hi
    change dist y (centers i) < r (centers i) at hy
    calc
      _ ≤ dist x (centers i) + dist (centers i) y := dist_triangle _ _ _
      _ < δ := by rw [dist_comm (centers i) y]; linarith only [hi, hy, (hr (centers i)).2]

omit [Fintype G] [PseudoMetricSpace X] [BorelSpace X] [ContinuousConstSMul G X] in
/-- Invariant ideal law gives invariant bin counts, even if different bins
have different sizes. -/
theorem DirectionBins.ideal_mass (bins : DirectionBins G X) (μ : Measure X)
    [SMulInvariantMeasure G X μ] (g : G) (b : bins.Address) :
    μ (bins.code ⁻¹' {bins.perm g b}) = μ (bins.code ⁻¹' {b}) := by
  rw [← measure_preimage_smul μ g]
  congr 1
  ext x
  change bins.code (g • x) = bins.perm g b ↔ bins.code x = b
  rw [bins.equivariant, Equiv.apply_eq_iff_eq]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCuts

/-! # Splitting public cable intervals into pools

At a fixed bin in Lemma 6.1, the ordered cable records cover consecutive bit intervals. Two cuts
isolate the portion belonging to the matched prefix of a direction pool. Each cut uses a constant
number of words, independently of the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

/-- Position of a bin cut within one cable's interval. -/
def cutOffset (start width cut : ℕ) : ℕ := min width (cut - start)

/-- Width selected from an interval for one matched direction pool. -/
def overlapWidth (start width lo hi : ℕ) : ℕ := cutOffset start width hi - cutOffset start width lo

/-- The old cable is the concatenation of the retained prefix, matched segment and retained suffix. -/
theorem cut_partition (start width lo hi : ℕ) (ordered : lo ≤ hi) :
    cutOffset start width lo + overlapWidth start width lo hi +
        (width - cutOffset start width hi) = width := by
  simp only [cutOffset, overlapWidth]
  omega

/-- Reindexing a bit of the selected piece gives exactly the old interval positions between the cuts. -/
theorem in_overlap_iff (start width lo hi i : ℕ) (hiw : i < width) :
    (cutOffset start width lo ≤ i ∧ i < cutOffset start width hi) ↔
      lo ≤ start + i ∧ start + i < hi := by
  unfold cutOffset
  omega

/-- The scalar scan over record widths, keeping the cumulative offset in the bin. -/
def matchedWidths (lo hi : ℕ) : ℕ → List ℕ → List ℕ
  | _, [] => []
  | start, w :: ws => overlapWidth start w lo hi :: matchedWidths lo hi (start + w) ws

/-- The scan preserves one output width per input descriptor, including zero overlaps. -/
theorem matchedWidths_length (lo hi start : ℕ) (ws : List ℕ) :
    (matchedWidths lo hi start ws).length = ws.length := by
  induction ws generalizing start with
  | nil => rfl
  | cons w ws ih => simp [matchedWidths, ih]

/-- The entire scan assigns exactly the matched width; a cut never loses a bit at a cable boundary. -/
theorem matchedWidths_sum (lo hi start : ℕ) (ws : List ℕ) (ordered : lo ≤ hi) :
    (matchedWidths lo hi start ws).sum = overlapWidth start ws.sum lo hi := by
  induction ws generalizing start with
  | nil => simp [matchedWidths, overlapWidth, cutOffset]
  | cons w ws ih =>
    simp only [matchedWidths, List.sum_cons, ih, overlapWidth, cutOffset]
    omega

/-- A matched prefix lying within the bin has exactly the selected common width in this direction. -/
theorem matchedWidths_full (ws : List ℕ) (lo width : ℕ) (fits : lo + width ≤ ws.sum) :
    (matchedWidths lo (lo + width) 0 ws).sum = width := by
  rw [matchedWidths_sum lo _ 0 ws (by omega)]
  simp only [overlapWidth, cutOffset]
  omega

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedScanSpec

/-! # Offsets in a table of wire bundles grouped by key

The inclusive total resets exactly at a change of key. In a sorted table it
sums the widths of the preceding and current records with that key.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedScan

/-- Inclusive width of the current contiguous run of equal keys. -/
def segmentTotal (key width : ℕ → ℕ) : ℕ → ℕ
  | 0 => width 0
  | j+1 => width (j+1) + if key (j+1) = key j then segmentTotal key width j else 0

/-- The width of the current row is included in the run total. -/
theorem width_le_total (key width : ℕ → ℕ) (j : ℕ) : width j ≤ segmentTotal key width j := by
  cases j with
  | zero => rfl
  | succ j => exact Nat.le_add_right _ _

/-- A prefix of at most `j+1` records of width at most `M` occupies at most `(j+1)*M` wires. -/
theorem total_le (key width : ℕ → ℕ) (M j : ℕ) (h : ∀ i ≤ j, width i ≤ M) :
    segmentTotal key width j ≤ (j+1)*M := by
  induction j with
  | zero => simpa [segmentTotal] using h 0 le_rfl
  | succ j ih =>
    have hp := ih (fun i hi => h i (Nat.le_succ_of_le hi))
    have hn := h (j+1) le_rfl
    rw [segmentTotal, Nat.succ_mul (j+1)]
    split <;> omega

/-- A sufficient binary working width for all run totals in the table. -/
def sumBits (rows M : ℕ) : ℕ := Nat.log2 (rows*M) + 1

/-- All segment totals fit the stated working width, including the all-zero case. -/
theorem total_fits (key width : ℕ → ℕ) (rows M : ℕ) (h : ∀ i < rows, width i ≤ M)
    (j : Fin rows) : segmentTotal key width j.val < 2 ^ sumBits rows M := by
  have ht := total_le key width M j (fun i hi => h i (lt_of_le_of_lt hi j.isLt))
  have hs : j.val+1 ≤ rows := j.isLt
  exact lt_of_le_of_lt (ht.trans (Nat.mul_le_mul_right M hs)) Nat.lt_log2_self

/-- On sorted keys the run total is the sum over all earlier rows with the current key,
including the current row. Sorting is required only on the prefix being inspected. -/
theorem total_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j = ∑ i ∈ Finset.range (j+1), if key i = key j then width i else 0 := by
  induction j with
  | zero => simp [segmentTotal]
  | succ j ih =>
    rw [segmentTotal, Finset.sum_range_succ, ite_eq_left rfl]
    by_cases he : key (j+1) = key j
    · rw [ite_eq_left he, he, ih (fun i l hil hlj => sorted i l hil (by omega)), Nat.add_comm]
    · rw [ite_eq_right he, Nat.add_zero, Finset.sum_eq_zero, Nat.zero_add]
      intro i hi
      have hi' : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hs := sorted i j hi' (Nat.le_succ _)
      have ht := sorted j (j+1) (Nat.le_succ _) le_rfl
      exact ite_eq_right (by omega)

/-- Exclusive offset of a row inside the sorted bucket with its key. -/
theorem total_sub_eq_sum (key width : ℕ → ℕ) (j : ℕ)
    (sorted : ∀ i l, i ≤ l → l ≤ j → key i ≤ key l) :
    segmentTotal key width j - width j = ∑ i ∈ Finset.range j, if key i = key j then width i else 0 := by
  rw [total_eq_sum key width j sorted, Finset.sum_range_succ, ite_eq_left rfl, Nat.add_sub_cancel]

end PackedScan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedChoiceMux

/-! # Reading dynamically selected words from finite candidate banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedChoiceMux

open VPVNP.VerifierNetwork (Expr)
open BinPackingGames.Foundations.Complexity.CookLevin

/-- A value selected by one common one-hot flag per candidate. -/
def read {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : Expr σ :=
  StatementCircuit.Expr.disjoin ((List.finRange m).map fun j => .and (.input (flag j)) (.input (value j)))

theorem read_size {σ : Type*} {m : ℕ} (flag value : Fin m → σ) : (read flag value).size ≤ 4*m+1 := by
  apply (StatementCircuit.Expr.size_disjoin_le _ 3 ?_).trans_eq (by simp [Nat.mul_comm])
  intro t ht
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
  rfl

theorem read_eval {σ : Type*} {m : ℕ} (flag value : Fin m → σ) (x : σ → Bool)
    (j : Fin m) (h : ∀ i, x (flag i) = true ↔ i = j) : (read flag value).eval x = x (value j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [read,StatementCircuit.Expr.eval_disjoin_true,List.mem_map,List.mem_finRange,true_and,
    exists_exists_eq_and,StatementCircuit.Expr.eval,Bool.and_eq_true,h,exists_eq_left]

end PackedChoiceMux

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckMeanMath

/-! # Integer numerators for the pack means

A fixed finite rational candidate distribution admits integer weights with
one positive denominator. Uniform deck posttranslation makes its mean
independent of the destination tile. Consequently the running mean
numerator needs only one weighted sum of the candidate bin totals per pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

variable {J B G : Type*} [Fintype J]

/-- Common natural numerators for a finite rational probability distribution,
including candidates of probability zero. Their sum is the denominator. -/
theorem common_probability_denominator (prob : J → ℚ) (hn : ∀ c, 0 ≤ prob c)
    (hs : ∑ c, prob c = 1) :
    ∃ (P : ℕ) (pnum : J → ℕ), 0 < P ∧ ∑ c, pnum c = P ∧
      (∀ c, prob c = (pnum c : ℚ)/P) ∧ ∀ c, pnum c ≤ P := by
  let P := ∏ c, (prob c).den
  let pnum (c : J) := (prob c).num.natAbs * (P / (prob c).den)
  have hp : 0 < P := Finset.prod_pos (fun c _ => (prob c).den_pos)
  have hcast (c : J) : (pnum c : ℚ) = P * prob c := by
    have hdiv : (prob c).den ∣ P :=
      Finset.dvd_prod_of_mem (fun j : J => (prob j).den) (Finset.mem_univ c)
    have habs : ((prob c).num.natAbs : ℚ) = ((prob c).num : ℚ) := by
      simpa only [Int.cast_natCast] using congrArg (fun n : ℤ => (n : ℚ))
        (Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hn c)))
    dsimp only [pnum]
    rw [Nat.cast_mul,Nat.cast_div_charZero hdiv,habs]
    calc
      _ = (P : ℚ) * (((prob c).num : ℚ) / (prob c).den) := by ring
      _ = _ := by rw [Rat.num_div_den]
  have hsum : ∑ c, pnum c = P := by
    have he : (∑ c, (pnum c : ℚ)) = P := by simp_rw [hcast]; rw [← Finset.mul_sum,hs,mul_one]
    exact_mod_cast he
  refine ⟨P,pnum,hp,hsum,?_,?_⟩
  · intro c
    apply (eq_div_iff (Nat.cast_ne_zero.mpr hp.ne')).mpr
    rw [hcast,mul_comm]
  · intro c
    exact (Finset.single_le_sum (fun j _ => Nat.zero_le (pnum j)) (Finset.mem_univ c)).trans_eq hsum

variable [Fintype G]

/-- The integer weighted bin total over all candidate motions and deck tiles. -/
def weighted (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) : ℕ :=
  ∑ c, pnum c * ∑ g, counts c b g

/-- The weighted total is bounded by the common bin bound times the mass of
the integer candidate weights. -/
theorem weighted_le (pnum : J → ℕ) (counts : J → B → G → ℕ) (b : B) {R : ℕ}
    (h : ∀ c, ∑ g, counts c b g ≤ R) : weighted pnum counts b ≤ (∑ c, pnum c) * R := by
  simpa only [weighted,Finset.sum_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun c _ => Nat.mul_le_mul_left (pnum c) (h c))

variable [Group G]

/-- Expectation at tile `x` of an independently uniform deck translation of
the candidate chosen with rational probability `prob`. -/
def mean (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) : ℚ :=
  ∑ c, prob c * ((∑ h, (counts c b (h*x) : ℚ)) / Fintype.card G)

/-- Deck averaging removes the dependence on the destination tile. -/
theorem mean_eq (prob : J → ℚ) (counts : J → B → G → ℕ) (b : B) (x : G) :
    mean prob counts b x = ∑ c, prob c * ((∑ g, (counts c b g : ℚ)) / Fintype.card G) := by
  apply Finset.sum_congr rfl
  intro c _
  have he : (∑ h, (counts c b (h*x) : ℚ)) = ∑ g, (counts c b g : ℚ) :=
    Equiv.sum_comp (Equiv.mulRight x) (fun g => (counts c b g : ℚ))
  rw [he]

/-- Multiplication by the candidate denominator times the deck order clears
the exact mean to its weighted natural numerator. -/
theorem scaled_mean {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * mean prob counts b x = (weighted pnum counts b : ℚ) := by
  have hP : (P : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hG : (Fintype.card G : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_pos.ne'
  simp only [mean_eq,weighted,Nat.cast_mul,Nat.cast_sum,Finset.mul_sum,hprob]
  apply Finset.sum_congr rfl
  intro c _
  field_simp
  exact Finset.mul_sum ..

/-- Updating the prior numerator by one weighted table computes exactly the
scaled sum of the previous mean and the new pack mean. -/
theorem scaled_update {P : ℕ} (hp : 0 < P) {prob : J → ℚ} {pnum : J → ℕ}
    (hprob : ∀ c, prob c = (pnum c : ℚ)/P) (counts : J → B → G → ℕ)
    (old : B → ℕ) (base : B → ℚ)
    (hbase : ∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = old b) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (base b + mean prob counts b x) =
      ((old b + weighted pnum counts b : ℕ) : ℚ) := by
  rw [mul_add,hbase,scaled_mean hp hprob,Nat.cast_add]

/-- Summing the weighted numerators of any prefix of packs gives the exact
scaled accumulated mean, even for different candidate weights sharing a denominator. -/
theorem scaled_prefix {A : Type*} (s : Finset A) {P : ℕ} (hp : 0 < P)
    {prob : A → J → ℚ} {pnum : A → J → ℕ}
    (hprob : ∀ a c, prob a c = (pnum a c : ℚ)/P) (counts : A → J → B → G → ℕ) (b : B) (x : G) :
    ((P * Fintype.card G : ℕ) : ℚ) * (∑ a ∈ s, mean (prob a) (counts a) b x) =
      ((∑ a ∈ s, weighted (pnum a) (counts a) b : ℕ) : ℚ) := by
  rw [Finset.mul_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun a _ => scaled_mean hp (hprob a) (counts a) b x

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalPaddingRank

/-! # Consecutive public cable intervals within each ordered label pair

Cables are numbered in their public order. A cable starts after the sum of
all earlier widths in its bin. The occupied positions are exactly the initial
interval of length equal to the bin's total width, including zero-width bins.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

variable {P : Type*} [DecidableEq P] {m : ℕ}

/-- Width contributed by a cable to a specified bin. -/
def binWidth (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m) : ℕ :=
  if pair e = u then width e else 0

/-- Total live bit width in one ordered-label bin. -/
def load (pair : Fin m → P) (width : Fin m → ℕ) (u : P) : ℕ :=
  ∑ e, binWidth pair width u e

/-- Start of a cable's interval, summed in the original cable order. -/
def intervalStart (pair : Fin m → P) (width : Fin m → ℕ) (e : Fin m) : ℕ :=
  ∑ i : Fin e.val, binWidth pair width (pair e) (Fin.castLE e.isLt.le i)

private theorem has_bin (pair : Fin m → P) (width : Fin m → ℕ) (u : P) (e : Fin m)
    (j : Fin (binWidth pair width u e)) : pair e = u := by
  by_contra h
  have hj := j.isLt
  simp [binWidth,h] at hj

private def binEquiv (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × (e : Fin m) × Fin (binWidth pair width u e)) where
  toFun x := ⟨pair x.1, x.1, ⟨x.2.val, by simp [binWidth]⟩⟩
  invFun x := ⟨x.2.1, ⟨x.2.2.val, by
    have he := has_bin pair width x.1 x.2.1 x.2.2
    simpa [binWidth, he] using x.2.2.isLt⟩⟩
  left_inv := fun _ => rfl
  right_inv := by
    rintro ⟨u,e,j⟩
    obtain rfl := has_bin pair width u e j
    rfl

/-- Assign a live bit its bin and within-bin ordinal, bijectively. -/
def liveOrdinal (pair : Fin m → P) (width : Fin m → ℕ) :
    ((e : Fin m) × Fin (width e)) ≃ ((u : P) × Fin (load pair width u)) :=
  (binEquiv pair width).trans (Equiv.sigmaCongrRight fun _ => finSigmaFinEquiv)

/-- Embed the occupied prefix of each bin into its padded physical interval. -/
def slotEmbedding (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) :
    ((e : Fin m) × Fin (width e)) ↪ P × Fin (blocks*bc) where
  toFun x := let y := liveOrdinal pair width x
             (y.1, Fin.castLE (hload y.1) y.2)
  inj' := by
    intro x y eqn
    apply (liveOrdinal pair width).injective
    rcases hx : liveOrdinal pair width x with ⟨a,i⟩
    rcases hy : liveOrdinal pair width y with ⟨b,j⟩
    dsimp only at eqn
    rw [hx,hy] at eqn
    obtain rfl : a = b := congrArg Prod.fst eqn
    have hij : i = j := Fin.ext (congrArg (fun q => q.2.val) eqn)
    subst j
    rfl

/-- The cable interval begins at the public width prefix; its bits are consecutive. -/
theorem slotEmbedding_address (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (e : Fin m) (j : Fin (width e)) :
    let z := slotEmbedding pair width blocks bc hload ⟨e,j⟩
    z.1 = pair e ∧ z.2.val = intervalStart pair width e + j.val := by
  refine ⟨rfl, ?_⟩
  apply finSigmaFinEquiv_apply (n := binWidth pair width (pair e))

/-- Occupancy in every bin is exactly the initial segment of its padded slots. -/
theorem mem_range_slotEmbedding_iff (pair : Fin m → P) (width : Fin m → ℕ) (blocks bc : ℕ)
    (hload : ∀ u, load pair width u ≤ blocks*bc) (u : P) (j : Fin (blocks*bc)) :
    (u,j) ∈ Set.range (slotEmbedding pair width blocks bc hload) ↔ j.val < load pair width u := by
  constructor
  · rintro ⟨x, eqn⟩
    have hf : (liveOrdinal pair width x).1 = u := congrArg Prod.fst eqn
    have hj : (liveOrdinal pair width x).2.val = j.val := congrArg (fun y => y.2.val) eqn
    rw [← hj, ← hf]
    exact (liveOrdinal pair width x).2.isLt
  · intro h
    let y : (v : P) × Fin (load pair width v) := ⟨u, ⟨j.val,h⟩⟩
    refine ⟨(liveOrdinal pair width).symm y, ?_⟩
    apply Prod.ext
    · change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).1 = u
      rw [Equiv.apply_symm_apply]
    · apply Fin.ext
      change (liveOrdinal pair width ((liveOrdinal pair width).symm y)).2.val = j.val
      rw [Equiv.apply_symm_apply]

end Cube.Physical

end BorderVNP
end Computability
end OAI

end
