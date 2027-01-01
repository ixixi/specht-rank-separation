module

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Sum
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Multilinear.Basic

import SpechtRankSeparation.EndpointResults

/-! # Tensor rank along a flag of invariant trilinear forms

On the harmonic layer of t-subsets of an N-element set, expand a nonzero invariant
form in the intersection basis. The last nonzero index J controls three ranks
through the scale J log₂(N/t). The two extreme forms can differ exponentially in
rank despite having equal flattening ranks.

The comparison includes existence of a normalized spectral point with the required
matrix value. A single constant works for all such points. The last-layer bound
uses a separate point constructed in the proof. Neither point is an input.
-/

@[expose] public section
noncomputable section
namespace PalomarA2
open Finset Module Real Filter Topology

/-- The harmonic dimension, with the out-of-range binomial interpreted as zero. -/
def d (N t : ℕ) : ℕ := N.choose t - (if t = 0 then 0 else N.choose (t-1))

/-- Completion sums on the Boolean lattice. -/
def down {α : Type} [Fintype α] [DecidableEq α] (x : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ i ∈ sᶜ, x (insert i s)

/-- Functions on t-subsets with zero completion sums, extended by zero off the layer. -/
def Harmonic (N t : ℕ) : Submodule ℂ (Finset (Fin N) → ℂ) where
  carrier := {x | (∀ s, s.card ≠ t → x s = 0) ∧ down x = 0}
  zero_mem' := by
    refine ⟨fun _ _ => rfl, ?_⟩
    funext s
    exact Finset.sum_const_zero
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    constructor
    · intro s hs
      change x s + y s = 0
      rw [hx s hs, hy s hs, add_zero]
    · funext s
      change ∑ i ∈ sᶜ, (x (insert i s) + y (insert i s)) = 0
      rw [sum_add_distrib]
      change down x s + down y s = 0
      rw [congrFun h s, congrFun k s]
      exact add_zero (0 : ℂ)
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    constructor
    · intro s hs
      change a * x s = 0
      rw [hx s hs, mul_zero]
    · funext s
      change ∑ i ∈ sᶜ, a * x (insert i s) = 0
      rw [← mul_sum]
      change a * down x s = 0
      rw [congrFun h s]
      exact mul_zero a

/-- Z records the common intersection. The other three disjoint sets each occur
in exactly two arguments. -/
def F (N t j : ℕ) (x y z : Harmonic N t) : ℂ :=
  ∑ Z ∈ univ.powersetCard (t-2*j),
    ∑ A ∈ Zᶜ.powersetCard j,
      ∑ B ∈ (Z ∪ A)ᶜ.powersetCard j,
        ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard j,
          x.val (Z ∪ A ∪ B) * y.val (Z ∪ B ∪ C) * z.val (Z ∪ C ∪ A)

/-- The linear combination of the intersection forms through index J. -/
def T (N t J : ℕ) (c : ℕ → ℂ) (x y z : Harmonic N t) : ℂ :=
  ∑ j ∈ range (J+1), c j * F N t j x y z

variable {N t : ℕ}
/-- Each argument, when left free, maps injectively into functions of the other two. -/
def ThreeInjective (u : Harmonic N t → Harmonic N t → Harmonic N t → ℂ) : Prop :=
  Function.Injective u ∧ Function.Injective (fun y x z => u x y z) ∧
    Function.Injective (fun z x y => u x y z)

/-- An expansion with 1 ≤ t, 3t ≤ N, 2J ≤ t and a nonzero final coefficient.
Coefficients may vary with size. Entries above J are unused. -/
structure Entry where
  N : ℕ
  t : ℕ
  J : ℕ
  c : ℕ → ℂ
  ht : 1 ≤ t
  hN : 3*t ≤ N
  hj : 2*J ≤ t
  top : c J ≠ 0

/-- Dimension of the harmonic space for this choice of N and t. -/
def Entry.dim (e : Entry) := d e.N e.t
/-- The last index times the binary logarithm of the inverse density. -/
def scale (e : Entry) : ℝ := e.J * logb 2 ((e.N : ℝ) / e.t)

section Ranks
variable (e : Entry)

/-- The complex vector space used in each argument. -/
abbrev Entry.space (a : Entry) := ↥(Harmonic a.N a.t)

/-- A sum of n products of three linear forms represents T. -/
def Decomposition (n : ℕ) : Prop :=
  ∃ x y z : Fin n → Dual ℂ e.space, ∀ a b c,
    T e.N e.t e.J e.c a b c = ∑ i, x i a * y i b * z i c

/-- A sum of n cubes of linear forms represents T. -/
def Cubes (n : ℕ) : Prop :=
  ∃ x : Fin n → Dual ℂ e.space, ∀ a b c,
    T e.N e.t e.J e.c a b c = ∑ i, x i a * x i b * x i c

/-- A linear form on the grouped leg of the kth tensor power is a multilinear
form on k copies of the harmonic space. It suffices to test pure inputs. -/
def PowerDecomposition (k n : ℕ) : Prop :=
  ∃ x y z : Fin n → MultilinearMap ℂ (fun _ : Fin k => e.space) ℂ, ∀ a b c : Fin k → e.space,
    (∏ j, T e.N e.t e.J e.c (a j) (b j) (c j)) = ∑ i, x i a * y i b * z i c

/-- Ordinary tensor rank, the shortest decomposition length. -/
def rank : ℝ := ↑(sInf {n | Decomposition e n})
/-- Symmetric tensor rank, the shortest length using cubes. -/
def symRank : ℝ := ↑(sInf {n | Cubes e n})

/-- All kth roots of decomposition lengths for positive tensor powers k. -/
def powerCosts : Set ℝ :=
  {r | ∃ k n : ℕ, 0 < k ∧ PowerDecomposition e k n ∧ r = (n:ℝ)^(1/(k:ℝ))}

/-- Asymptotic tensor rank, the infimum of the normalized costs. -/
def arank : ℝ := sInf (powerCosts e)

end Ranks

open scoped Classical in
/-- We use these laws on finite rectangular arrays. The sum law is subadditivity.
The substitution law allows a different linear map in each leg. -/
structure Point where
  val : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K], (I → J → K → ℂ) → ℝ
  nonneg : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℂ),
    0 ≤ val f
  zero : ∀ (I J K : Type) [Fintype I] [Fintype J] [Fintype K],
    val (fun (_ : I) (_ : J) (_ : K) => (0 : ℂ)) = 0
  diagonal : ∀ (I : Type) [Fintype I],
    val (fun x y z : I => if x=y ∧ y=z then (1:ℂ) else 0) = Fintype.card I
  tensor : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
    val (fun (i : I × L) (j : J × M) (k : K × N) =>
      f i.1 j.1 k.1 * g i.2 j.2 k.2) = val f * val g
  add : ∀ {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f g : I → J → K → ℂ),
    val (fun i j k => f i j k + g i j k) ≤ val f + val g
  map : ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ)
    (x : L → I → ℂ) (y : M → J → ℂ) (z : N → K → ℂ),
    val (fun a b c => ∑ i, ∑ j, ∑ k, x a i * y b j * z c k * f i j k) ≤ val f

open scoped Classical in
/-- The trace product on square matrices in the matrix-unit basis. -/
def matrix (W : Type) (x y z : W × W) : ℂ :=
  if x.1 = z.2 ∧ x.2 = y.1 ∧ y.2 = z.1 then 1 else 0

/-- The required lower bound on the value of two-by-two matrix multiplication. -/
def MatrixBound (φ : Point) : Prop :=
  (2 : ℝ) ^ (9 / 4 : ℝ) ≤ φ.val (matrix (Fin 2))

/-- Evaluate on a basis of the harmonic space. -/
def value (φ : Point) (e : Entry) : ℝ :=
  let B := finBasis ℂ (Harmonic e.N e.t)
  φ.val (fun i j k => T e.N e.t e.J e.c (B i) (B j) (B k))

/-- Injectivity and the chain of binary logarithmic bounds with lower bound v. -/
def Bounds (φ : Point) (v : ℝ) (e : Entry) : Prop :=
  ThreeInjective (T e.N e.t e.J e.c) ∧
  v ≤ logb 2 (value φ e / e.dim) ∧
  logb 2 (value φ e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
  logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
  logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
  logb 2 (symRank e / e.dim) ≤ scale e + 1

/-- Boundedness and divergence to infinity each agree for the ratio and the scale. -/
def Growth (R : Entry → ℝ) (x : ℕ → Entry) : Prop :=
  (BddAbove (Set.range fun i => R (x i) / (x i).dim) ↔
    BddAbove (Set.range fun i => scale (x i))) ∧
  (Tendsto (fun i => R (x i) / (x i).dim) atTop atTop ↔
    Tendsto (fun i => scale (x i)) atTop atTop)


/-- The direct sum has two diagonal blocks and vanishes on all mixed triples. -/
def blockSum {I J K L M N : Type} (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    I ⊕ L → J ⊕ M → K ⊕ N → ℂ
  | .inl i, .inl j, .inl k => f i j k
  | .inr l, .inr m, .inr n => g l m n
  | _, _, _ => 0

/-- The witness is additive on direct sums. -/
def DirectSum (φ : Point) : Prop :=
  ∀ {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N] (f : I → J → K → ℂ) (g : L → M → N → ℂ),
    φ.val (blockSum f g) = φ.val f + φ.val g

/-- A function of three vectors on the same layer. -/
abbrev Form (N t : ℕ) := Harmonic N t → Harmonic N t → Harmonic N t → ℂ

/-- The action induced by a permutation of the ground set. -/
def Permutes (g : Harmonic N t ≃ₗ[ℂ] Harmonic N t) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), ∀ x : Harmonic N t, ∀ s : Finset (Fin N),
    (g x).val (s.map σ.toEmbedding) = x.val s

/-- Simultaneous permutation invariance and complex linearity in each variable. -/
def Invariant (f : Form N t) : Prop :=
  (∀ g : Harmonic N t ≃ₗ[ℂ] Harmonic N t, Permutes g →
    ∀ x y z, f (g x) (g y) (g z) = f x y z) ∧
  (∀ (a : ℂ) x x' y z, f (a • x + x') y z = a * f x y z + f x' y z) ∧
  (∀ (a : ℂ) x y y' z, f x (a • y + y') z = a * f x y z + f x y' z) ∧
  (∀ (a : ℂ) x y z z', f x y (a • z + z') = a * f x y z + f x y z')

/-- Dimension of the span of first-leg slices. -/
def sliceRank (f : Form N t) : ℕ :=
  finrank ℂ (Submodule.span ℂ (Set.range f))

/-- The pure first layer at N = 6(n+1), t = 2(n+1). -/
def initial (n : ℕ) : Entry :=
  ⟨6*(n+1),2*(n+1),0,fun j => if j = 0 then 1 else 0,
   Nat.mul_pos (by decide) (Nat.succ_pos n),
   Nat.le_of_eq (Nat.mul_assoc 3 2 (n+1)).symm, Nat.zero_le _,
   fun h => one_ne_zero ((ite_eq_left (rfl : (0 : ℕ) = 0)).symm.trans h)⟩

/-- The pure last layer on the very same space. -/
def terminal (n : ℕ) : Entry :=
  ⟨6*(n+1),2*(n+1),n+1,fun j => if j = n+1 then 1 else 0,
   Nat.mul_pos (by decide) (Nat.succ_pos n),
   Nat.le_of_eq (Nat.mul_assoc 3 2 (n+1)).symm, le_rfl,
   fun h => one_ne_zero ((ite_eq_left (rfl : (n+1 : ℕ) = n+1)).symm.trans h)⟩

private def original (e : Entry) : SpechtRankSeparation.Entry :=
  ⟨e.N, e.t, e.J, e.c, e.ht, e.hN, e.hj, e.top⟩

private def entry (e : SpechtRankSeparation.Entry) : Entry :=
  ⟨e.N, e.t, e.J, e.c, e.ht, e.hN, e.hj, e.top⟩

private def point (φ : Point) : SpechtRankSeparation.Point :=
  ⟨@φ.val, @φ.nonneg, @φ.zero, @φ.diagonal, @φ.tensor, @φ.add, @φ.map⟩

private def witness (φ : SpechtRankSeparation.Point) : Point :=
  ⟨@φ.val, @φ.nonneg, @φ.zero, @φ.diagonal, @φ.tensor, @φ.add, @φ.map⟩

/-- Dimension of the harmonic space, including the scalar layer t = 0. -/
theorem dimension (hn : 2*t ≤ N) : finrank ℂ (Harmonic N t) = d N t := by
  exact SpechtRankSeparation.Paper.dimension hn

/-- Proposition 2.3 and Lemma 2.4 for explicit expansions. -/
theorem flattenings_and_ranks (e : Entry) :
    ThreeInjective (T e.N e.t e.J e.c) ∧
    (e.dim : ℝ) ≤ arank e ∧ arank e ≤ rank e ∧ rank e ≤ symRank e ∧
    symRank e ≤ 2 * (e.dim : ℝ) * ((e.N : ℝ) / e.t)^e.J := by
  exact SpechtRankSeparation.rank_bounds (original e)

/-- Theorems 1.1 and A.1. Existence and the uniform and explicit lower bounds.
The estimates only need the weaker sum law in Point. -/
theorem separation :
    ∃ C : ℝ, (∃ φ : Point, DirectSum φ ∧ MatrixBound φ) ∧
      ∀ ψ : Point, MatrixBound ψ → ∀ e : Entry,
        Bounds ψ (5/72 * scale e - C) e ∧ Bounds ψ (scale e / 17 - 1000) e := by
  obtain ⟨φ,hd,hφ⟩ := SpechtRankSeparation.Paper.matrix_point
  obtain ⟨C,hC⟩ := SpechtRankSeparation.Paper.separation
  refine ⟨C,⟨witness φ,hd,hφ⟩,fun ψ h e => ?_⟩
  exact ⟨hC (point ψ) h (original e),
    SpechtRankSeparation.Paper.effective (φ:=point ψ) h (original e)⟩

/-- Theorem 1.1 on the full invariant space. The expansion and all three
flattening ranks are conclusions. The same point works for every form. -/
theorem invariant_forms :
    ∃ C : ℝ, ∃ φ : Point, DirectSum φ ∧ MatrixBound φ ∧
      ∀ {N t : ℕ}, 1 ≤ t → 3*t ≤ N → ∀ f : Form N t, Invariant f → f ≠ 0 →
        ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f ∧ ThreeInjective f ∧
          sliceRank f = d N t ∧ sliceRank (fun y x z => f x y z) = d N t ∧
          sliceRank (fun z x y => f x y z) = d N t ∧
          Bounds φ (5/72 * scale e - C) e ∧ Bounds φ (scale e / 17 - 1000) e ∧
          ∀ ψ : Point, MatrixBound ψ → Bounds ψ (5/72 * scale e - C) e ∧
            Bounds ψ (scale e / 17 - 1000) e := by
  obtain ⟨C,φ,hd,hφ,hC⟩ := SpechtRankSeparation.Paper.uniform_invariant
  refine ⟨C,witness φ,hd,hφ,?_⟩
  intro N t ht hn f hf hne
  let g : SpechtRankSeparation.Invariants N t := ⟨f,hf⟩
  have hg : g ≠ 0 := fun he => hne (congrArg Subtype.val he)
  obtain ⟨e,hN,ht',he,hi,h₁,h₂,h₃,ha,hb,h⟩ := hC ht hn g hg
  exact ⟨entry e,hN,ht',he,hi,h₁,h₂,h₃,ha,hb,fun ψ hψ => h (point ψ) hψ⟩

/-- Corollary 8.2 for arbitrary sequences of expansions. -/
theorem rank_growth (x : ℕ → Entry) :
    Growth arank x ∧ Growth rank x ∧ Growth symRank x := by
  have g := SpechtRankSeparation.Paper.rank_scales
  exact ⟨g _ (.inl rfl) (original ∘ x),g _ (.inr (.inl rfl)) (original ∘ x),
    g _ (.inr (.inr rfl)) (original ∘ x)⟩

/-- Theorem 9.1, first layer. These logarithms and the entropy use natural units. -/
theorem first_layer (e : Entry) (hn : e.N = 3*e.t) (hj : e.J = 0) :
    e.N * binEntropy (1/3) - log e.t/2 - 2 - log 2 ≤ log (arank e) ∧
    log (arank e) ≤ log (rank e) ∧ log (rank e) ≤ log (symRank e) ∧
    log (symRank e) ≤ e.N * binEntropy (1/3) := by
  exact SpechtRankSeparation.Sharp.first (original e) hn hj

/-- Theorem 9.1, last layer. N = 6J forces t = 2J. Logarithms are binary. -/
theorem last_layer :
    ∃ C : ℝ, ∀ e : Entry, e.N = 6*e.J →
      6*e.J - C*√(e.J*logb 2 (e.J+1)) ≤ logb 2 (arank e) ∧
      logb 2 (arank e) ≤ logb 2 (rank e) ∧ logb 2 (rank e) ≤ logb 2 (symRank e) ∧
      logb 2 (symRank e) ≤ 6*e.J := by
  obtain ⟨C,hC⟩ := SpechtRankSeparation.Paper.endpoint
  exact ⟨C,fun e he => hC (original e) he⟩

set_option maxHeartbeats 1000000 in
/-- The exponential gap for two pure forms. Each side can use any of the three ranks. -/
theorem exponential_gap (R S : Entry → ℝ)
    (hr : R = arank ∨ R = rank ∨ R = symRank)
    (hs : S = arank ∨ S = rank ∨ S = symRank) :
    0 < 1 - binEntropy (1/3) / log 2 ∧
    Tendsto (fun n => logb 2 (R (terminal n) / S (initial n)) / (terminal n).N)
      atTop (𝓝 (1 - binEntropy (1/3) / log 2)) := by
  have hr' : (R ∘ entry) = SpechtRankSeparation.arank ∨
      (R ∘ entry) = SpechtRankSeparation.rank ∨ (R ∘ entry) = SpechtRankSeparation.symRank := by
    rcases hr with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  have hs' : (S ∘ entry) = SpechtRankSeparation.arank ∨
      (S ∘ entry) = SpechtRankSeparation.rank ∨ (S ∘ entry) = SpechtRankSeparation.symRank := by
    rcases hs with rfl|rfl|rfl
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
  exact SpechtRankSeparation.Paper.exponential_gap (R ∘ entry) (S ∘ entry) hr' hs'

end PalomarA2
