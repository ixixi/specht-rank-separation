module

public import SpechtRankSeparation.FlagCentering

/-! The three coordinate moments and a lossless reindexing by the
pair and triple regions of a Venn diagram. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bernoulli
open Split
variable {N t : ℕ}

def tripleOf (q : Quad N) : Triple N :=
  (q.1 ∪ q.2.1 ∪ q.2.2.1, q.1 ∪ q.2.2.1 ∪ q.2.2.2, q.1 ∪ q.2.2.2 ∪ q.2.1)

def regions (p : Triple N) : Quad N :=
  (p.1 ∩ p.2.1 ∩ p.2.2, (p.1 ∩ p.2.2) \ p.2.1, (p.1 ∩ p.2.1) \ p.2.2,
    (p.2.1 ∩ p.2.2) \ p.1)

theorem regions_good (p : Triple N) : good (regions p) := by
  simp only [regions,good,disjoint_left,mem_inter,mem_sdiff,mem_union]
  grind

theorem regions_tripleOf (q : Quad N) (h : good q) : regions (tripleOf q) = q := by
  rcases q with ⟨Z,A,B,C⟩
  simp only [good,disjoint_left,mem_union] at h
  ext i <;> simp only [regions,tripleOf,mem_inter,mem_sdiff,mem_union] <;> grind

theorem no_single (u : ℂ) (p : Triple N) (h : weight u p ≠ 0) :
    tripleOf (regions p) = p := by
  have hc (i : Fin N) : localWeight u p i ≠ 0 :=
    fun he => h (prod_eq_zero (mem_univ _) he)
  have hn (i : Fin N) : (i ∈ p.1 → i ∈ p.2.1 ∨ i ∈ p.2.2) ∧
      (i ∈ p.2.1 → i ∈ p.1 ∨ i ∈ p.2.2) ∧
      (i ∈ p.2.2 → i ∈ p.1 ∨ i ∈ p.2.1) := by
    have hi := hc i
    by_cases ha : i ∈ p.1 <;> by_cases hb : i ∈ p.2.1 <;> by_cases hd : i ∈ p.2.2 <;>
      simp [localWeight,factor,ha,hb,hd] at hi ⊢
  ext i <;> simp only [tripleOf,regions,mem_inter,mem_sdiff,mem_union] <;>
    have := hn i <;> tauto

theorem local_moment (u : ℂ) (Z A B C : Finset (Fin N)) (h : good (Z,A,B,C)) (i : Fin N) :
    localWeight u (tripleOf (Z,A,B,C)) i =
      (1+u) * (if i ∈ Z ∪ A ∪ B ∪ C then u else 1) * (if i ∈ Z then 1-u else 1) := by
  simp only [good,disjoint_union_left] at h
  obtain ⟨ha,⟨hb,hab⟩,⟨⟨hc,hac⟩,hbc⟩⟩ := h
  by_cases hz : i ∈ Z
  · simp [localWeight,tripleOf,factor,hz]
    ring
  by_cases hi : i ∈ A
  · simp [localWeight,tripleOf,factor,hz,hi,disjoint_left.mp hab hi,disjoint_left.mp hac hi]
    ring
  by_cases hj : i ∈ B
  · simp [localWeight,tripleOf,factor,hz,hi,hj,disjoint_left.mp hbc hj]
    ring
  by_cases hk : i ∈ C <;> simp [localWeight,tripleOf,factor,hz,hi,hj,hk] <;> ring

theorem moment (u : ℂ) (Z A B C : Finset (Fin N)) (h : good (Z,A,B,C)) :
    weight u (tripleOf (Z,A,B,C)) =
      (1+u)^N * u^(Z ∪ A ∪ B ∪ C).card * (1-u)^Z.card := by
  simp only [weight,local_moment u Z A B C h,prod_mul_distrib,← prod_filter,prod_const,
    card_univ,Fintype.card_fin]
  simp only [filter_mem_eq_inter,univ_inter]

def factorAt (N t i : ℕ) (u : ℂ) :=
  ((1+u)^(N-3*t) * (1-u)^(t-2*i)) * u^(t+i)

theorem evaluate_padded {b : ℕ} (hN : 3*t ≤ N+b) (x y z : Harmonic N t) (u : ℂ)
    (q : Quad N) (hq : good q) :
    weight u (tripleOf q) * value3 x y z (tripleOf q) * (1+u)^b =
      term x y z q * factorAt (N+b) t (index q) u * (1+u)^(3*t) := by
  classical
  rcases q with ⟨Z,A,B,C⟩
  rw [moment u Z A B C hq]
  change _ * value x y z (Z,A,B,C) * (1+u)^b = _
  simp only [term,hq,↓reduceIte]
  by_cases hv : value x y z (Z,A,B,C) = 0
  · simp [hv]
  have hd := value_degree x y z Z A B C hq hv
  have hc : (Z ∪ A ∪ B ∪ C).card = t+A.card := by
    rw [card_union_of_disjoint hq.2.2,card_union_of_disjoint hq.2.1,
      card_union_of_disjoint hq.1]
    dsimp only
    omega
  have hp : (1+u)^N * (1+u)^b = (1+u)^(N+b-3*t) * (1+u)^(3*t) := by
    rw [← pow_add,← pow_add,Nat.sub_add_cancel hN]
  rw [hc,show Z.card = t-2*A.card by omega]
  simp only [factorAt,index]
  linear_combination (u^(t+A.card)*(1-u)^(t-2*A.card)*value x y z (Z,A,B,C)) * hp

theorem evaluate (hN : 3*t ≤ N) (x y z : Harmonic N t) (u : ℂ)
    (q : Quad N) (hq : good q) :
    weight u (tripleOf q) * value3 x y z (tripleOf q) =
      term x y z q * factorAt N t (index q) u * (1+u)^(3*t) := by
  simpa using evaluate_padded (b := 0) hN x y z u q hq

theorem moment_sum_padded {b : ℕ} (hN : 3*t ≤ N+b) (x y z : Harmonic N t) (u : ℂ) :
    leftSide x y z u * (1+u)^(3*t) * (1+u)^b =
      (∑ q : Quad N, term x y z q * factorAt (N+b) t (index q) u) * (1+u)^(3*t) := by
  classical
  let A := univ.filter (@good N)
  let incl : ↥A → Triple N := fun q => tripleOf q.val
  have hi : Function.Injective incl := by
    intro q p he
    apply Subtype.ext
    rw [← regions_tripleOf q.val (mem_filter.mp q.property).2,
        ← regions_tripleOf p.val (mem_filter.mp p.property).2]
    exact congrArg regions he
  rw [sum_weights,sum_mul,sum_mul]
  symm
  let f := fun q : Quad N => term x y z q * factorAt (N+b) t (index q) u * (1+u)^(3*t)
  have hsum : ∑ q, f q = ∑ q : ↥A, f q.val := by
    rw [sum_coe_sort]
    symm
    apply sum_subset (subset_univ A)
    intro q _ h
    have hq : ¬good q := fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    simp [f,term,hq]
  rw [hsum]
  apply Fintype.sum_of_injective incl hi
  · intro p hp
    have hz : weight u p = 0 := by
      by_contra hx
      exact hp ⟨⟨regions p,mem_filter.mpr ⟨mem_univ _,regions_good p⟩⟩,no_single u p hx⟩
    rw [hz,zero_mul,zero_mul]
  · exact fun q => (evaluate_padded hN x y z u q.val (mem_filter.mp q.property).2).symm

theorem moment_sum (hN : 3*t ≤ N) (x y z : Harmonic N t) (u : ℂ) :
    leftSide x y z u * (1+u)^(3*t) =
      (∑ q : Quad N, term x y z q * factorAt N t (index q) u) * (1+u)^(3*t) := by
  simpa using moment_sum_padded (b := 0) hN x y z u

end SpechtRankSeparation.Bernoulli
