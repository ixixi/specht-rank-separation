module
public import SpechtRankSeparation.BoundaryUnion
public import SpechtRankSeparation.BoundaryPartial
public import SpechtRankSeparation.Spectral

/-! Unequal-degree harmonic inputs. We keep the entire generating polynomial
until the common factor has been cancelled, then specialize at -1. -/
@[expose] public section
noncomputable section
open Polynomial Finset
namespace SpechtRankSeparation.BoundaryWork
open Bernoulli Split
variable {n u v w : ℕ} (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w)

def val3 (p : Triple n) := x.val p.1 * y.val p.2.1 * z.val p.2.2

theorem weights (a : ℂ) :
    (gen x y z).eval a * (1+a)^(u+v+w) = ∑ q, weight a q * val3 x y z q := by
  have h (q : Triple n) : weight a q = ∑ S : Finset (Fin n), a^S.card *
      (center a S q.1 * center a S q.2.1 * center a S q.2.2) := weight_eq a q.1 q.2.1 q.2.2
  simp only [gen,eval_finsetSum,eval_mul,eval_C,eval_X,eval_pow,h,sum_mul]
  rw [sum_comm (s := (univ : Finset (Triple n)))]
  apply sum_congr rfl
  intro S _
  calc
    _ = a^S.card * (((1+a)^u * ell n u S x) * ((1+a)^v * ell n v S y) *
        ((1+a)^w * ell n w S z)) := by rw [pow_add,pow_add]; ring
    _ = _ := by
      rw [← Bernoulli.centered,← Bernoulli.centered,← Bernoulli.centered]
      simp only [Fintype.sum_prod_type,val3,sum_mul]
      simp only [mul_sum]
      simp only [sum_mul,mul_sum]
      apply sum_congr rfl
      intro A _
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro B _
      apply sum_congr rfl
      intro D _
      ring

open scoped Classical in
def mon (q : Quad n) := if good q then val3 x y z (tripleOf q) else 0

def deg (q : Quad n) := (q.1 ∪ q.2.1 ∪ q.2.2.1 ∪ q.2.2.2).card

theorem counts (Z A B D : Finset (Fin n)) (hv : mon x y z (Z,A,B,D) ≠ 0) :
    2*A.card + v + Z.card = u+w ∧ 2*B.card + w + Z.card = u+v ∧
    2*D.card + u + Z.card = v+w ∧ 2 * deg (Z,A,B,D) + Z.card = u+v+w := by
  classical
  unfold mon at hv
  split at hv
  · rename_i h
    simp only [deg,card_union_of_disjoint h.2.2,card_union_of_disjoint h.2.1,
      card_union_of_disjoint h.1]
    simp only [good,disjoint_union_left] at h
    obtain ⟨ha,⟨hb,hab⟩,⟨⟨hc,hac⟩,hbc⟩⟩ := h
    simp only [val3,tripleOf,mul_ne_zero_iff] at hv
    have hx := by_contra fun h => hv.1.1 (x.property.1 _ h)
    have hy := by_contra fun h => hv.1.2 (y.property.1 _ h)
    have hz := by_contra fun h => hv.2 (z.property.1 _ h)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hb,hab⟩),card_union_of_disjoint ha] at hx
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hc,hbc⟩),card_union_of_disjoint hb] at hy
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha,hac.symm⟩),card_union_of_disjoint hc] at hz
    omega
  · contradiction

def E (j : ℕ) := ∑ q : Quad n, if deg q = j then mon x y z q else 0
def poly := ∑ j ∈ range ((u+v+w)/2+1),
  C (E x y z j) * ((1-X)^(u+v+w-2*j) * X^j)

theorem weight_poly (a : ℂ) :
    ∑ p, weight a p * val3 x y z p = (1+a)^n * (poly x y z).eval a := by
  classical
  let A := univ.filter (@good n)
  let incl : ↥A → Triple n := fun p => tripleOf p.val
  have hi : Function.Injective incl := by
    intro p d he
    apply Subtype.ext
    rw [← regions_tripleOf p.val (mem_filter.mp p.property).2,
        ← regions_tripleOf d.val (mem_filter.mp d.property).2]
    exact congrArg regions he
  simp only [poly,eval_finsetSum,eval_mul,eval_C,eval_sub,eval_one,eval_X,eval_pow,E,sum_mul,mul_sum]
  rw [sum_comm (s := range _)]
  let f := fun q : Quad n => ∑ j ∈ range ((u+v+w)/2+1),
    (1+a)^n * ((if deg q = j then mon x y z q else 0) * ((1-a)^(u+v+w-2*j) * a^j))
  have hsum : ∑ p, f p = ∑ p : ↥A, f p.val := by
    rw [sum_coe_sort]
    symm
    apply sum_subset (subset_univ A)
    intro p _ h
    have hp : ¬good p := fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    simp [f,mon,hp]
  change _ = ∑ p, f p
  rw [hsum]
  symm
  apply Fintype.sum_of_injective incl hi
  · intro p hp
    have hz : weight a p = 0 := by
      by_contra hx
      exact hp ⟨⟨regions p,mem_filter.mpr ⟨mem_univ _,regions_good p⟩⟩,no_single a p hx⟩
    rw [hz,zero_mul]
  · rintro ⟨⟨Z,B,C,D⟩,hp⟩
    have hg : good (Z,B,C,D) := (mem_filter.mp hp).2
    change f _ = weight a (tripleOf (Z,B,C,D)) * val3 x y z (tripleOf (Z,B,C,D))
    rw [moment a Z B C D hg,← show mon x y z (Z,B,C,D) = _ from ite_eq_left hg]
    by_cases hv : mon x y z (Z,B,C,D) = 0
    · simp [f,hv]
    have hd := (counts x y z Z B C D hv).2.2.2
    unfold f
    rw [sum_eq_single_of_mem (deg (Z,B,C,D)) (mem_range.mpr (by omega))]
    · rw [ite_eq_left rfl,show u+v+w-2*deg (Z,B,C,D) = Z.card by omega]
      simp only [deg]
      ring
    · intro j _ hj
      simp [Ne.symm hj]

theorem union_poly (hn : u+v+w ≤ n) : unionPoly x y z = poly x y z := by
  have hh : (1 + X : ℂ[X]) ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval (0 : ℂ)) h
    simp at this
  apply mul_left_cancel₀ (pow_ne_zero n hh)
  apply Polynomial.funext
  intro a
  have h := weights x y z a
  rw [weight_poly,union_eq hn x y z,eval_mul,eval_pow,eval_add,eval_one,eval_X,mul_right_comm,
    ← pow_add,Nat.sub_add_cancel hn] at h
  simpa only [eval_mul,eval_pow,eval_add,eval_one,eval_X] using h

end SpechtRankSeparation.BoundaryWork
