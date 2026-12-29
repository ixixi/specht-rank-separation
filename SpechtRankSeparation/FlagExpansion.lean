module

public import SpechtRankSeparation.FlagActual
public import Mathlib.Analysis.Complex.Polynomial.Basic

/-! From the triangular Bernoulli change of basis to an actual family
of symmetric rank-one forms, including coefficient extraction and scaling. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation

variable {N t J : ℕ}

def ell (N t : ℕ) (S : Finset (Fin N)) : Dual ℂ (Harmonic N t) where
  toFun x := ∑ A ∈ S.powersetCard t, x.val A
  map_add' x y := by simp [sum_add_distrib]
  map_smul' a x := by simp [mul_sum]

def G (N t k : ℕ) (x y z : Harmonic N t) : ℂ :=
  ∑ S ∈ univ.powersetCard k, ell N t S x * ell N t S y * ell N t S z

def FlagTriangle (N t : ℕ) : Prop :=
  ∀ j, 2*j ≤ t → ∃ u : ℕ → ℂ,
    G N t (t+j) = F N t j + ∑ i ∈ range j, u i • F N t i

abbrev CForm (N t : ℕ) := Harmonic N t → Harmonic N t → Harmonic N t → ℂ

def Gspan (N t J : ℕ) : Submodule ℂ (CForm N t) :=
  Submodule.span ℂ (Set.range (fun j : Fin (J+1) => G N t (t+j.val)))

theorem F_mem_Gspan (h : FlagTriangle N t) (hj : 2*J ≤ t) {j : ℕ} (hle : j ≤ J) :
    F N t j ∈ Gspan N t J := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    obtain ⟨u,hu⟩ := h j (by omega)
    have hg : G N t (t+j) ∈ Gspan N t J :=
      Submodule.subset_span ⟨⟨j, by omega⟩, rfl⟩
    rw [hu] at hg
    have hs : ∑ i ∈ range j, u i • F N t i ∈ Gspan N t J := by
      apply Submodule.sum_mem
      intro i hi
      have := mem_range.mp hi
      exact Submodule.smul_mem _ _ (ih i this (by omega))
    simpa only [add_sub_cancel_right] using (Gspan N t J).sub_mem hg hs

theorem T_mem_Gspan (h : FlagTriangle N t) (hj : 2*J ≤ t) (c : ℕ → ℂ) :
    T N t J c ∈ Gspan N t J := by
  have he : T N t J c = ∑ i ∈ range (J+1), c i • F N t i := by
    funext x y z
    simp [T,Finset.sum_apply]
  rw [he]
  apply Submodule.sum_mem
  intro i hi
  exact Submodule.smul_mem _ _ (F_mem_Gspan h hj (Nat.le_of_lt_succ (mem_range.mp hi)))

abbrev Slots (N t J : ℕ) :=
  Σ j : Fin (J+1), ↥((univ : Finset (Fin N)).powersetCard (t+j.val))

theorem card_slots (N t J : ℕ) : Fintype.card (Slots N t J) = flagSum N t J := by
  unfold Slots
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => N.choose (t+i)) _

theorem cube_expansion (h : FlagTriangle N t) (hj : 2*J ≤ t) (c : ℕ → ℂ) :
    ∃ x : Fin (flagSum N t J) → Dual ℂ (Harmonic N t), ∀ a b d,
      T N t J c a b d = ∑ i, x i a * x i b * x i d := by
  have hg := T_mem_Gspan h hj c
  unfold Gspan at hg
  obtain ⟨v,hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hg
  have hw (j : Fin (J+1)) := IsAlgClosed.exists_pow_nat_eq (v j) (by decide : 0 < 3)
  let w := fun j => Classical.choose (hw j)
  let E := Fintype.equivFinOfCardEq (card_slots N t J)
  let f : Slots N t J → Dual ℂ (Harmonic N t) :=
    fun p => w p.1 • ell N t p.2.val
  refine ⟨fun i => f (E.symm i), ?_⟩
  intro a b d
  rw [← hv,← E.sum_comp]
  simp only [E.symm_apply_apply,Fintype.sum_sigma,Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  apply sum_congr rfl
  intro j _
  unfold G
  rw [← sum_coe_sort,mul_sum]
  apply sum_congr rfl
  intro S _
  simp only [f,LinearMap.smul_apply,smul_eq_mul]
  rw [← show w j ^ 3 = v j from Classical.choose_spec (hw j)]
  ring

end SpechtRankSeparation
