module

public import SpechtRankSeparation.FlagBernoulli
public import SpechtRankSeparation.Block

/-! The invariant space is only used to *obtain* an expansion.
All estimates for given coefficients are independent of its dimension. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation

variable {N t J : ℕ}

/-- All invariant trilinear forms. No cyclic or symmetric condition. -/
def Invariants (N t : ℕ) : Submodule ℂ (CForm N t) where
  carrier := {f |
    (∀ g : Harmonic N t ≃ₗ[ℂ] Harmonic N t, Permutes g →
      ∀ x y z, f (g x) (g y) (g z) = f x y z) ∧
    (∀ (a : ℂ) x x' y z, f (a • x + x') y z = a * f x y z + f x' y z) ∧
    (∀ (a : ℂ) x y y' z, f x (a • y + y') z = a * f x y z + f x y' z) ∧
    (∀ (a : ℂ) x y z z', f x y (a • z + z') = a * f x y z + f x y z')}
  zero_mem' := by simp
  add_mem' := by
    rintro f h ⟨hf,hf₁,hf₂,hf₃⟩ ⟨hh,hh₁,hh₂,hh₃⟩
    refine ⟨fun g hg x y z => ?_,fun a x x' y z => ?_,fun a x y y' z => ?_,fun a x y z z' => ?_⟩
    · simp [hf g hg,hh g hg]
    · simp only [Pi.add_apply,hf₁,hh₁]; ring
    · simp only [Pi.add_apply,hf₂,hh₂]; ring
    · simp only [Pi.add_apply,hf₃,hh₃]; ring
  smul_mem' := by
    rintro c f ⟨hf,hf₁,hf₂,hf₃⟩
    refine ⟨fun g hg x y z => ?_,fun a x x' y z => ?_,fun a x y y' z => ?_,fun a x y z z' => ?_⟩
    · simp [hf g hg]
    · simp only [Pi.smul_apply,smul_eq_mul,hf₁]; ring
    · simp only [Pi.smul_apply,smul_eq_mul,hf₂]; ring
    · simp only [Pi.smul_apply,smul_eq_mul,hf₃]; ring

theorem F_first (j : ℕ) (a : ℂ) (x x' y z : Harmonic N t) :
    F N t j (a • x + x') y z = a * F N t j x y z + F N t j x' y z := by
  simp only [F,Submodule.coe_add,Submodule.coe_smul,Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    add_mul,sum_add_distrib,mul_assoc,mul_sum]

def invariantF (N t : ℕ) (j : Fin (t/2+1)) : Invariants N t :=
  ⟨F N t j,by
    refine ⟨fun _ hg => F_permutation j hg,F_first j,fun a x y y' z => ?_,
      fun a x y z z' => ?_⟩
    · rw [F_cyclic,F_first,F_cyclic _ x y z,F_cyclic _ x y' z]
    · rw [← F_cyclic, F_first, ← F_cyclic _ z x y, ← F_cyclic _ z' x y]⟩

theorem truncate {c : Fin (t/2+1) → ℂ} {i : Fin (t/2+1)} (hi : c i ≠ 0) (N : ℕ) :
    ∃ (j : ℕ) (d : ℕ → ℂ), 2*j ≤ t ∧ d j ≠ 0 ∧
      (∑ k, c k • invariantF N t k).val = T N t j d := by
  classical
  let s := univ.filter fun k => c k ≠ 0
  have hs : s.Nonempty := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  let m := s.max' hs
  let d : ℕ → ℂ := fun k => if h : k < t/2+1 then c ⟨k,h⟩ else 0
  have hdm : d m ≠ 0 := by
    have : c m ≠ 0 := (mem_filter.mp (s.max'_mem hs)).2
    simpa only [d,dite_eq_left m.isLt] using this
  refine ⟨m,d,by omega,hdm,?_⟩
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower, invariantF]
  let f : ℕ → CForm N t := fun k => d k • F N t k
  have he : ∑ k, c k • F N t k.val = ∑ k ∈ range (t/2+1), f k := by
    rw [← Fin.sum_univ_eq_sum_range]
    apply sum_congr rfl
    intro k _
    simp only [f,d,dite_eq_left k.isLt]
  have hsub : ∑ k ∈ range (m.val+1), f k = ∑ k ∈ range (t/2+1), f k := by
    apply sum_subset (range_mono (by omega))
    intro k hk hk'
    have hk₀ := mem_range.mp hk
    have hzero : c ⟨k,hk₀⟩ = 0 := by
      by_contra h
      have hle : (⟨k,hk₀⟩ : Fin (t/2+1)) ≤ m :=
        s.le_max' _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact hk' (mem_range.mpr (Nat.lt_succ_of_le hle))
    simp only [f,d,dite_eq_left hk₀,hzero,zero_smul]
  rw [he,← hsub]
  funext x y z
  simp [f,T,Finset.sum_apply]

theorem flag_independent (hn : 3*t ≤ N) : LinearIndependent ℂ (invariantF N t) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc i
  by_contra hi
  obtain ⟨j,d,hj,hd,he⟩ := truncate hi N
  rw [hc] at he
  exact T_nonzero hn hj hd he.symm

theorem flag_complete (hn : 3*t ≤ N) (hd : finrank ℂ (Invariants N t) = t/2+1) :
    Submodule.span ℂ (Set.range (invariantF N t)) = ⊤ :=
  (flag_independent hn).span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin,hd])

theorem entry_of_invariant (ht : 1 ≤ t) (hn : 3*t ≤ N)
    (hd : finrank ℂ (Invariants N t) = t/2+1) (f : Invariants N t) (hf : f ≠ 0) :
    ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val := by
  have hm : f ∈ Submodule.span ℂ (Set.range (invariantF N t)) := by rw [flag_complete hn hd]; simp
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hm
  have hi : ∃ i, c i ≠ 0 := by
    by_contra! h
    exact hf (by rw [← hc]; simp [h])
  obtain ⟨i,hi⟩ := hi
  obtain ⟨j,d,hj,hd,he⟩ := truncate hi N
  exact ⟨⟨N,t,j,d,ht,hn,hj,hd⟩,rfl,rfl,he.symm.trans (congrArg Subtype.val hc)⟩


theorem flag_spans (hn : 3*t ≤ N) (hJ : 2*J ≤ t) :
    Submodule.span ℂ (Set.range (fun i : Fin (J+1) => F N t i.val)) = Gspan N t J := by
  have h := Bernoulli.triangle hn
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact F_mem_Gspan h hJ (by omega)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    obtain ⟨c,hc⟩ := h i.val (by omega)
    dsimp only
    rw [hc]
    apply Submodule.add_mem
    · exact Submodule.subset_span ⟨i,rfl⟩
    apply Submodule.sum_mem
    intro k hk
    have := mem_range.mp hk
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨k,by omega⟩,rfl⟩)

end SpechtRankSeparation
