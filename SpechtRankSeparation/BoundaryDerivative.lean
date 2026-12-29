module
public import SpechtRankSeparation.BoundaryRestore
public import SpechtRankSeparation.BoundaryD
public import SpechtRankSeparation.BoundaryM

/-! The derivative letter on the same receiving legs as multiplication. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.BoundaryWork
open Split Pools Bidir Cube
variable {N n m t : ℕ}

theorem wt_split (e : Fin N ≃ Fin m ⊕ Fin n) (q : ℂ) (a b c : Sets N) :
    wt q 1 a b c =
      wt q 1 (split e a).1 (split e b).1 (split e c).1 *
      wt q 1 (split e a).2 (split e b).2 (split e c).2 := by
  unfold wt
  rw [← e.symm.prod_comp,Fintype.prod_sum_type]
  simp only [atom,split_mem₁,split_mem₂]

theorem contract_prod (e : Fin N ≃ Fin m ⊕ Fin n) (q : ℂ) (x y z : Input m) (u v w : Input n) :
    contract q 1 (Pools.prod e x u) (Pools.prod e y v) (Pools.prod e z w) =
      contract q 1 x y z * contract q 1 u v w := by
  apply split_three e
    (fun p => wt q 1 p.1 p.2.1 p.2.2 *
      (Pools.prod e x u p.1 * Pools.prod e y v p.2.1 * Pools.prod e z w p.2.2))
    (fun p => wt q 1 p.1 p.2.1 p.2.2 * (x p.1 * y p.2.1 * z p.2.2))
    (fun p => wt q 1 p.1 p.2.1 p.2.2 * (u p.1 * v p.2.1 * w p.2.2))
  intro a b c
  rw [wt_split e q a b c]
  simp only [Pools.prod,combine]
  ring

theorem contract_small (q : ℂ) {r : ℕ} {x : Input 3} (hx : Hom r x) :
    contract q 1 x receiver.val receiver.val =
      ∑ a ∈ univ.powersetCard r, ∑ b ∈ univ.powersetCard 1, ∑ c ∈ univ.powersetCard 1,
      wt q 1 a b c * (x a * receiver.val b * receiver.val c) := by
  simp only [contract,sum_subsets,subset_univ,true_and,ite_sum_zero]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases ha : a.card = r
  · by_cases hb : b.card = 1
    · by_cases hc : c.card = 1
      · simp [ha,hb,hc]
      · simp [hc,receiver.property.1 _ hc]
    · simp [hb,receiver.property.1 _ hb]
  · simp [ha,hx _ ha]

theorem dSeed_eval (q : ℂ) :
    contract q 1 dSeed receiver.val receiver.val = 2*q := by
  rw [contract_small q dSeed_support]
  simp [powersetCard_one,sum_map,Fin.sum_univ_three,wt,atom,Fin.prod_univ_three,dSeed,receiver,triple]
  ring

theorem vac_eval (q : ℂ) :
    contract q 1 (vac 3).val receiver.val receiver.val = 2 := by
  rw [contract_small q (vac 3).property.1]
  simp [powersetCard_one,sum_map,Fin.sum_univ_three,wt,atom,Fin.prod_univ_three,vac,receiver,triple]
  norm_num

variable (e : Fin N ≃ Fin n ⊕ Fin 3) (hn : n=3*t) (ht : 1 ≤ t)

theorem dLeg_eq (x : Harmonic n t) :
    (dLeg e hn ht x).val = ((t:ℂ)/2) • Pools.prod e x.val dSeed -
      Pools.prod e (up x.val) (vac 3).val := by
  funext s
  change (t:ℂ)/2 * Active.correction 1 (n-2*t) dSeed x.val (split (turn e) s).1
    (split (turn e) s).2 = _
  rw [turn_split,show n-2*t=t by omega]
  simp only [Active.correction,sum_range_succ,sum_range_zero,zero_add,Active.coeff,
    Function.iterate_one,Function.iterate_zero_apply,dSeed_down,Pi.sub_apply,Pi.smul_apply,
    smul_eq_mul,Pools.prod,combine,Nat.cast_zero,sub_zero]
  have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  field_simp
  ring

def Dmap : Harmonic n t →ₗ[ℂ] Harmonic N (t+1) where
  toFun := dLeg e hn ht
  map_add' x y := by
    apply Subtype.ext
    change (dLeg _ _ _ _).val = (dLeg _ _ _ _).val + (dLeg _ _ _ _).val
    rw [dLeg_eq,dLeg_eq,dLeg_eq]
    funext s
    simp [Pools.prod,combine,up,sum_add_distrib]
    ring
  map_smul' a x := by
    apply Subtype.ext
    change (dLeg _ _ _ _).val = a • (dLeg _ _ _ _).val
    rw [dLeg_eq,dLeg_eq]
    funext s
    simp [Pools.prod,combine,up,← mul_sum]
    ring

theorem D_eval (q : ℂ) (x y z : Harmonic n t) :
    contract q 1 (dLeg e hn ht x).val (Pools.prod e y.val receiver.val)
      (Pools.prod e z.val receiver.val) =
        (t:ℂ)/2 * ((Outside.series x y z).eval q * (2*q)) -
          contract q 1 (up x.val) y.val z.val * 2 := by
  have ha (u v b c : Input N) (a : ℂ) :
      contract q 1 (a • u - v) b c = a * contract q 1 u b c - contract q 1 v b c := by
    simp only [contract,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,sub_mul,mul_sub,mul_sum,sum_sub_distrib]
    simp only [mul_assoc,mul_left_comm a]
  rw [dLeg_eq,ha,contract_prod,contract_prod,dSeed_eval,vac_eval,contract_series]

theorem letter_D (x y z : Harmonic n t) :
    Outside.series (Dmap e hn ht x) (Outside.attach e (rfl : t+1=t+1) receiver y)
      (Outside.attach e (rfl : t+1=t+1) receiver z) = Operator.letter true (Outside.series x y z) := by
  apply Polynomial.funext
  intro q
  rw [← contract_series]
  change contract q 1 (dLeg e hn ht x).val (Pools.prod e y.val receiver.val)
    (Pools.prod e z.val receiver.val) = (Operator.A * derivative (Outside.series x y z)).eval q
  rw [D_eval,Operator.A,eval_mul,eval_add,eval_pow,eval_X,eval_C]
  linear_combination - K_eq q x y z

end SpechtRankSeparation.BoundaryWork
