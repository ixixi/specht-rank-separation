module
public import SpechtRankSeparation.OutsideRelations
public import SpechtRankSeparation.FlagBernoulli

/-! The moment array with an extra parameter on the pair of receivers. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.BoundaryWork
open Split Bernoulli
variable {n t : ℕ}

abbrev Sets (n : ℕ) := Finset (Fin n)

def atom {R : Type} [CommRing R] (q r : R) (a b c : Sets n) (i : Fin n) : R :=
  if i ∈ a then
    if i ∈ b then (if i ∈ c then q else 1) else (if i ∈ c then 1 else 0)
  else
    if i ∈ b then (if i ∈ c then r else 0) else (if i ∈ c then 0 else 1)

def wt {R : Type} [CommRing R] (q r : R) (a b c : Sets n) : R := ∏ i, atom q r a b c i

def contract (q r : ℂ) (x y z : Cube.V (Fin n)) : ℂ :=
  ∑ a, ∑ b, ∑ c, wt q r a b c * (x a * y b * z c)

lemma atom_support (q r : ℂ) (p : Triple n) (h : wt q r p.1 p.2.1 p.2.2 ≠ 0) :
    tripleOf (regions p) = p := by
  have hn (i : Fin n) : (i ∈ p.1 → i ∈ p.2.1 ∨ i ∈ p.2.2) ∧
      (i ∈ p.2.1 → i ∈ p.1 ∨ i ∈ p.2.2) ∧
      (i ∈ p.2.2 → i ∈ p.1 ∨ i ∈ p.2.1) := by
    have hi : atom q r p.1 p.2.1 p.2.2 i ≠ 0 :=
      fun he => h (prod_eq_zero (mem_univ _) he)
    by_cases ha : i ∈ p.1 <;> by_cases hb : i ∈ p.2.1 <;> by_cases hc : i ∈ p.2.2 <;>
      simp [atom,ha,hb,hc] at hi ⊢
  ext i <;> simp only [tripleOf,regions,mem_inter,mem_sdiff,mem_union] <;>
    have := hn i <;> tauto

lemma wt_good (q r : ℂ) (Z A B D : Sets n) (h : good (Z,A,B,D)) :
    wt q r (Z ∪ A ∪ B) (Z ∪ B ∪ D) (Z ∪ D ∪ A) = q^Z.card * r^D.card := by
  have e (i : Fin n) : atom q r (Z ∪ A ∪ B) (Z ∪ B ∪ D) (Z ∪ D ∪ A) i =
      (if i ∈ Z then q else 1) * (if i ∈ D then r else 1) := by
    simp only [good,disjoint_union_left] at h
    obtain ⟨ha,⟨hb,hab⟩,⟨⟨hc,hac⟩,hbc⟩⟩ := h
    by_cases hz : i ∈ Z
    · simp [atom,hz,disjoint_left.mp hc hz]
    by_cases hi : i ∈ D
    · simp [atom,hz,hi,disjoint_left.mp hac.symm hi,disjoint_left.mp hbc.symm hi]
    by_cases hj : i ∈ A <;> by_cases hk : i ∈ B <;> simp [atom,hz,hi,hj,hk]
    exact (disjoint_left.mp hab hj hk).elim
  simp only [wt,e,prod_mul_distrib,← prod_filter,prod_const,filter_mem_eq_inter,univ_inter]

lemma contract_eq (q r : ℂ) (x y z : Harmonic n t) :
    contract q r x.val y.val z.val =
      ∑ j ∈ range (t/2+1), q^(t-2*j) * r^j * F n t j x y z := by
  classical
  let A := univ.filter (@good n)
  let incl : ↥A → Triple n := fun p => tripleOf p.val
  have hi : Function.Injective incl := by
    intro p d he
    apply Subtype.ext
    rw [← regions_tripleOf p.val (mem_filter.mp p.property).2,
        ← regions_tripleOf d.val (mem_filter.mp d.property).2]
    exact congrArg regions he
  let V := fun p : Triple n => wt q r p.1 p.2.1 p.2.2 * value3 x y z p
  have hh : contract q r x.val y.val z.val = ∑ p, V p := by
    simp only [contract,V,value3,Fintype.sum_prod_type]
  rw [hh]
  simp only [F_as_sum,mul_sum]
  rw [sum_comm (s := range _)]
  let f := fun p : Quad n => ∑ j ∈ range (t/2+1),
    q^(t-2*j) * r^j * (if index p = j then term x y z p else 0)
  have hsum : ∑ p, f p = ∑ p : ↥A, f p.val := by
    rw [sum_coe_sort]
    symm
    apply sum_subset (subset_univ A)
    intro p _ h
    have hp : ¬good p := fun hh => h (mem_filter.mpr ⟨mem_univ _,hh⟩)
    simp [f,term,hp]
  change _ = ∑ p, f p
  rw [hsum]
  symm
  apply Fintype.sum_of_injective incl hi
  · intro p hp
    have hz : wt q r p.1 p.2.1 p.2.2 = 0 := by
      by_contra hx
      exact hp ⟨⟨regions p,mem_filter.mpr ⟨mem_univ _,regions_good p⟩⟩,atom_support q r p hx⟩
    simp [V,hz]
  · rintro ⟨⟨Z,B,C,D⟩,hp⟩
    have hg : good (Z,B,C,D) := (mem_filter.mp hp).2
    change f _ = wt q r (Z ∪ B ∪ C) (Z ∪ C ∪ D) (Z ∪ D ∪ B) * value x y z (Z,B,C,D)
    rw [wt_good q r Z B C D hg]
    by_cases hv : value x y z (Z,B,C,D) = 0
    · simp [f,term,hg,hv]
    have hd := value_degree x y z Z B C D hg hv
    unfold f
    rw [sum_eq_single_of_mem B.card (mem_range.mpr (by omega))]
    · simp [index,term,hg,hd.2.2,show t-2*B.card = Z.card by omega]
    · intro j _ hj
      simp [index,Ne.symm hj]

lemma contract_series (q : ℂ) (x y z : Harmonic n t) :
    contract q 1 x.val y.val z.val = (Outside.series x y z).eval q := by
  simp only [contract_eq, Outside.series, eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,one_pow,
    one_mul,mul_comm]

end SpechtRankSeparation.BoundaryWork
