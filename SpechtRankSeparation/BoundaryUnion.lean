module
public import SpechtRankSeparation.BoundaryPartition

/-! Union-size expansion. At -1 after cancellation, only disjoint triples remain. -/
@[expose] public section
noncomputable section
open Polynomial Finset
namespace SpechtRankSeparation.BoundaryWork
open Bernoulli Bidir
variable {n u v w : ℕ}

def gen (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) : ℂ[X] :=
  ∑ S : Finset (Fin n), C (ell n u S x * ell n v S y * ell n w S z) * X^S.card

theorem supersets (A : Finset (Fin n)) :
    (∑ S : Finset (Fin n), if A ⊆ S then (X:ℂ[X])^S.card else 0) =
      X^A.card * (1+X)^(n-A.card) := by
  let f := fun i => if i ∈ A then (0 : ℂ[X]) else 1
  have ht (S : Finset (Fin n)) : (∏ i ∈ univ \ S, f i) = if A ⊆ S then 1 else 0 := by
    split
    · rename_i h
      exact prod_eq_one fun i hi => ite_eq_right fun ha => (mem_sdiff.mp hi).2 (h ha)
    · rename_i h
      obtain ⟨i,hi,ho⟩ := not_subset.mp h
      exact prod_eq_zero (mem_sdiff.mpr ⟨mem_univ _,ho⟩) (ite_eq_left hi)
  have h := prod_add (fun _ => (X:ℂ[X])) f univ
  simp only [powerset_univ,prod_const,ht,mul_ite,mul_one,mul_zero] at h
  rw [← h,← prod_mul_prod_compl A]
  have h₁ : ∏ i ∈ A, (X + f i) = X^A.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,hi]
  have h₂ : ∏ i ∈ Aᶜ, (X + f i) = (1+X)^Aᶜ.card := by
    rw [← prod_const]
    exact prod_congr rfl fun i hi => by simp [f,mem_compl.mp hi,add_comm]
  rw [h₁,h₂,card_compl,Fintype.card_fin]

theorem ell_all (x : Harmonic n u) (S : Finset (Fin n)) :
    ell n u S x = ∑ a : Finset (Fin n), if a ⊆ S then x.val a else 0 := by
  change ∑ a ∈ S.powersetCard u, x.val a = _
  rw [Split.sum_subsets]
  apply sum_congr rfl
  intro a _
  by_cases h : a.card = u <;> simp [h]
  simp [x.property.1 a h]

def unionPoly (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) : ℂ[X] :=
  ∑ a, ∑ b, ∑ c, C (x.val a * y.val b * z.val c) * X^(a ∪ b ∪ c).card *
    (1+X)^(u+v+w-(a ∪ b ∪ c).card)

theorem union_eq (hn : u+v+w ≤ n) (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) :
    gen x y z = (1+X)^(n-(u+v+w)) * unionPoly x y z := by
  simp only [gen,ell_all,map_mul,map_sum,sum_mul,unionPoly]
  simp only [mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro c _
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  by_cases hx : x.val a = 0
  · simp [hx]
  by_cases hy : y.val b = 0
  · simp [hy]
  by_cases hz : z.val c = 0
  · simp [hz]
  have ha := Hom.exact x.property.1 hx
  have hb := Hom.exact y.property.1 hy
  have hc := Hom.exact z.property.1 hz
  have hd : (a ∪ b ∪ c).card ≤ u+v+w := by
    have := card_union_le a b
    have := card_union_le (a ∪ b) c
    omega
  calc
    _ = C (x.val a) * C (y.val b) * C (z.val c) *
        ∑ S : Finset (Fin n), if a ∪ b ∪ c ⊆ S then X^S.card else 0 := by
      rw [mul_sum]
      apply sum_congr rfl
      intro S _
      simp only [union_subset_iff]
      by_cases h₁ : a ⊆ S <;> by_cases h₂ : b ⊆ S <;> by_cases h₃ : c ⊆ S <;> simp [h₁,h₂,h₃]
    _ = _ := by
      rw [supersets,show n-(a ∪ b ∪ c).card = n-(u+v+w)+(u+v+w-(a ∪ b ∪ c).card) by omega,
        pow_add]
      ring

theorem union_eval (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) :
    (unionPoly x y z).eval (-1) = (-1)^(u+v+w) * Q n u v w x y z := by
  classical
  simp only [unionPoly,eval_finsetSum,eval_mul,eval_pow,eval_C,eval_add,eval_X,eval_one,
    add_neg_cancel,Q,part,mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases hx : x.val a = 0
  · simp [hx]
  by_cases hy : y.val b = 0
  · simp [hy]
  by_cases hz : z.val c = 0
  · simp [hz]
  have ha := Hom.exact x.property.1 hx
  have hb := Hom.exact y.property.1 hy
  have hc := Hom.exact z.property.1 hz
  have := card_union_le a b
  have := card_union_le (a ∪ b) c
  rw [sep_size,ha,hb,hc]
  split
  · rename_i h
    rw [h,Nat.sub_self,pow_zero]
    ring
  · rw [zero_pow (by omega)]
    ring

end SpechtRankSeparation.BoundaryWork
