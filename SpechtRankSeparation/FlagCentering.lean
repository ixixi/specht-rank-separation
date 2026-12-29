module

public import SpechtRankSeparation.FlagExpansion
public import Mathlib.Algebra.Polynomial.Derivative

/-! Translating a harmonic polynomial, followed by the coordinatewise
Bernoulli calculation. The variable u is never divided by 1+u. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.Bernoulli
open Cube
variable {N t : ℕ}

def evalAt (x : Harmonic N t) (a : Fin N → ℂ) :=
  ∑ A, (∏ i ∈ A, a i) * x.val A

theorem translate (x : Harmonic N t) (a : Fin N → ℂ) (v : ℂ) :
    evalAt x (fun i => v + a i) = evalAt x a := by
  let p : ℂ[X] := ∑ A, (∏ i ∈ A, (X + C (a i))) * C (x.val A)
  have h : derivative p = 0 := by
    apply Polynomial.funext
    intro u
    simp only [p,derivative_sum,derivative_mul,derivative_prod_finset,
      map_add,derivative_X,derivative_C,mul_zero,add_zero,mul_one,
      eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,eval_zero]
    let f : V (Fin N) := fun A => ∏ i ∈ A, (u+a i)
    change dot (up f) x.val = 0
    rw [← dual_lower,LinearMap.dualMap_apply,show lower x.val = 0 from x.property.2,map_zero]
  have hc := eq_C_of_derivative_eq_zero h
  have hv : eval v p = eval 0 p := by rw [hc,eval_C,eval_C]
  simpa only [p,eval_finsetSum,eval_mul,eval_C,eval_prod,eval_add,eval_X,
    zero_add,evalAt] using hv

def factor (u : ℂ) (A : Finset (Fin N)) (i : Fin N) : ℂ :=
  if i ∈ A then -u else 1

def center (u : ℂ) (S : Finset (Fin N)) (A : Finset (Fin N)) :=
  ∏ i ∈ Sᶜ, factor u A i

theorem center_eq (u : ℂ) (S A : Finset (Fin N)) :
    center u S A = ∏ i ∈ A, if i ∈ S then (1:ℂ) else -u := by
  have he : Sᶜ.filter (fun i => i ∈ A) = A.filter (fun i => i ∉ S) := by
    ext; simp [and_comm]
  simp only [center,factor,prod_ite,prod_const,one_pow,mul_one,one_mul,he]

theorem centered (x : Harmonic N t) (u : ℂ) (S : Finset (Fin N)) :
    (∑ A, center u S A * x.val A) = (1+u)^t * ell N t S x := by
  let a := fun i => if i ∈ S then 1+u else 0
  have ha : (fun i => -u + a i) = fun i => if i ∈ S then 1 else -u := by
    funext i
    unfold a
    split <;> ring
  have h := translate x a (-u)
  rw [ha] at h
  simp only [center_eq]
  rw [show (∑ A, (∏ i ∈ A, if i ∈ S then (1:ℂ) else -u) * x.val A) = evalAt x a from h]
  change (∑ A, (∏ i ∈ A, a i) * x.val A) = (1+u)^t * ∑ A ∈ S.powersetCard t, x.val A
  rw [Split.sum_subsets, mul_sum]
  apply sum_congr rfl
  intro A _
  by_cases hs : A ⊆ S
  · have hp : ∏ i ∈ A, a i = (1+u)^A.card := by
      rw [← prod_const]
      exact prod_congr rfl (fun i hi => by simp [a,hs hi])
    rw [hp]
    by_cases ht : A.card = t
    · simp [hs,ht]
    · simp [x.property.1 A ht]
  · obtain ⟨i,hi,hout⟩ := not_subset.mp hs
    rw [prod_eq_zero hi (show a i = 0 by simp [a,hout])]
    simp [hs]

abbrev Triple (N : ℕ) := Finset (Fin N) × Finset (Fin N) × Finset (Fin N)

def localWeight (u : ℂ) (q : Triple N) (i : Fin N) : ℂ :=
  u + factor u q.1 i * factor u q.2.1 i * factor u q.2.2 i

def weight (u : ℂ) (q : Triple N) := ∏ i, localWeight u q i

theorem weight_eq (u : ℂ) (A B C : Finset (Fin N)) :
    weight u (A,B,C) = ∑ S : Finset (Fin N), u^S.card *
      (center u S A * center u S B * center u S C) := by
  unfold weight localWeight
  rw [prod_add (fun _ => u), powerset_univ]
  simp only [prod_const,prod_mul_distrib,center,compl_eq_univ_sdiff]

def value3 (x y z : Harmonic N t) (q : Triple N) :=
  x.val q.1 * y.val q.2.1 * z.val q.2.2

def leftSide (x y z : Harmonic N t) (u : ℂ) :=
  ∑ S : Finset (Fin N), ell N t S x * ell N t S y * ell N t S z * u^S.card

theorem sum_weights (x y z : Harmonic N t) (u : ℂ) :
    leftSide x y z u * (1+u)^(3*t) = ∑ q, weight u q * value3 x y z q := by
  have h (q : Triple N) : weight u q = ∑ S : Finset (Fin N), u^S.card *
      (center u S q.1 * center u S q.2.1 * center u S q.2.2) := weight_eq u q.1 q.2.1 q.2.2
  simp only [leftSide,h,sum_mul]
  rw [sum_comm (s := (univ : Finset (Triple N)))]
  apply sum_congr rfl
  intro S _
  calc
    _ = u^S.card * (((1+u)^t * ell N t S x) * ((1+u)^t * ell N t S y) *
        ((1+u)^t * ell N t S z)) := by rw [mul_comm 3 t, pow_mul]; ring
    _ = _ := by
      rw [← centered,← centered,← centered]
      simp only [Fintype.sum_prod_type,value3,sum_mul]
      simp only [mul_sum]
      simp only [sum_mul,mul_sum]
      apply sum_congr rfl
      intro A _
      conv_lhs => rw [sum_comm]
      apply sum_congr rfl
      intro B _
      apply sum_congr rfl
      intro C _
      ring

end SpechtRankSeparation.Bernoulli
