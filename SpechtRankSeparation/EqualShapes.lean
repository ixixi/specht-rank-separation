module

public import SpechtRankSeparation.OrbitFlag
public import SpechtRankSeparation.Outside

/-! The equal-shape multiplicity in all two-row degrees. Complementary
Bernoulli coefficients give the extra relations outside the stable range. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.OrbitFlag
open Bernoulli

variable {N t k : ℕ}

lemma ell_zero_one (x : Harmonic N t) (s : Subsets N) :
    evalAt x (fun i => if i ∈ s then 1 else 0) = ell N t s x := by
  simpa only [evalAt,center_eq,neg_zero,add_zero,one_pow,one_mul] using centered x 0 s

lemma ell_compl (x : Harmonic N t) (s : Subsets N) :
    ell N t sᶜ x = (-1:ℂ)^t * ell N t s x := by
  let a : Fin N → ℂ := fun i => if i ∈ sᶜ then 1 else 0
  have ht := translate x a (-1)
  rw [← ell_zero_one,← ell_zero_one,← show evalAt x (fun i => -1 + a i) =
    evalAt x (fun i => if i ∈ sᶜ then 1 else 0) from ht]
  simp only [evalAt,mul_sum,← mul_assoc]
  apply sum_congr rfl
  intro A _
  by_cases h : A.card = t
  · rw [← show (-1:ℂ)^A.card = (-1:ℂ)^t by rw [h],← prod_const,← prod_mul_distrib]
    congr 1
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : i ∈ s <;> simp [a,hi]
  simp [x.property.1 A h]

lemma G_compl (hk : k ≤ N) : G N t (N-k) = (-1:ℂ)^t • G N t k := by
  funext x y z
  simp only [G,Pi.smul_apply,smul_eq_mul,mul_sum]
  symm
  apply sum_equiv (⟨fun u => uᶜ,fun u => uᶜ,compl_compl,compl_compl⟩ : Subsets N ≃ Subsets N)
  · intro s
    simp only [mem_powersetCard,Equiv.coe_fn_mk,subset_univ,true_and,card_compl,
      Fintype.card_fin]
    have hf := card_le_univ s
    rw [Fintype.card_fin] at hf
    omega
  intro s _
  simp only [Equiv.coe_fn_mk,ell_compl]
  have hs : ((-1:ℂ)^t)^2 = 1 := by rw [← pow_mul,mul_comm,pow_mul]; norm_num
  linear_combination - ((-1:ℂ)^t * ell N t s x * ell N t s y * ell N t s z) * hs

lemma G_low (hk : k < t) : G N t k = 0 := by
  funext x y z
  refine sum_eq_zero fun s hs => ?_
  have he : s.powersetCard t = ∅ :=
    powersetCard_eq_empty.mpr ((mem_powersetCard.mp hs).2.trans_lt hk)
  simp [ell,he]

lemma G_middle (hk : 2*k = N) (ht : t%2 ≠ 0) : G N t k = 0 := by
  have ho : Odd t := ⟨t/2,by omega⟩
  have he := G_compl (t := t) (show k ≤ N by omega)
  rw [show N-k = k by omega,ho.neg_one_pow,neg_one_smul] at he
  funext x y z
  have hp := congrFun (congrFun (congrFun he x) y) z
  simp only [Pi.neg_apply] at hp
  change G N t k x y z = 0
  linear_combination hp / 2

def short (N t : ℕ) : Submodule ℂ (CForm N t) :=
  Submodule.span ℂ (Set.range fun i : Fin (Outside.length N t) => G N t (t+i.val))

lemma G_short (hk : k ≤ t + t/2) (hn : 2*t ≤ N) : G N t k ∈ short N t := by
  have h (s : ℕ) (hs : s ≤ t + t/2) (hu : 2*s ≤ N) : G N t s ∈ short N t := by
    by_cases hl : s < t
    · rw [G_low hl]; exact Submodule.zero_mem _
    by_cases hp : 2*s = N → t%2 = 0
    · have hi : s-t < Outside.length N t := Outside.length_iff.mpr (by omega)
      exact Submodule.subset_span ⟨⟨s-t,hi⟩,congrArg (G N t) (by dsimp; omega)⟩
    push Not at hp
    rw [G_middle hp.1 hp.2]; exact Submodule.zero_mem _
  by_cases hu : 2*k ≤ N
  · exact h k hk hu
  have he := G_compl (t := t) (show k ≤ N by omega)
  exact ((short N t).smul_mem_iff (pow_ne_zero t (neg_ne_zero.mpr one_ne_zero) :
    (-1:ℂ)^t ≠ 0)).mp (he ▸ h (N-k) (by omega) (by omega))

theorem invariant_le_short (hn : 2*t ≤ N) : Invariants N t ≤ short N t := by
  refine (invariant_le_full N t).trans (Submodule.span_le.mpr ?_)
  rintro _ ⟨j,rfl⟩
  have h := F_mem_Gspan (Bernoulli.triangle_all N t) (show 2*(t/2) ≤ t by omega)
    (show j.val ≤ t/2 by omega)
  suffices Gspan N t (t/2) ≤ short N t from this h
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact G_short (by omega) hn

/-- Equal-shape Kronecker coefficient, including the empty flag. -/
theorem equal_shape (hn : 2*t ≤ N) :
    Module.rank ℂ (Invariants N t) = Outside.length N t := by
  apply le_antisymm
  · refine (Submodule.rank_mono (invariant_le_short hn)).trans ?_
    unfold short
    refine (rank_span_le _).trans (Cardinal.mk_range_le.trans ?_)
    simp
  · simpa using (Outside.flag_independent (N := N) (t := t)).cardinal_le_rank

end SpechtRankSeparation.OrbitFlag
