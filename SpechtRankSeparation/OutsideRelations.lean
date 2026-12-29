module

public import SpechtRankSeparation.Outside

/-! Relations on the extended flag, detected by tests on disjoint quartets. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankSeparation.Outside
open Split
variable {N n t r J b : ℕ}

def series (x y z : Harmonic N t) : ℂ[X] :=
  ∑ j ∈ range (t/2+1), C (F N t j x y z) * X^(t-2*j)

set_option maxRecDepth 8192 in
theorem four_second : F 4 2 1 four four four = -48 := by
  have h : ∑ Z ∈ (univ : Finset (Fin 4)).powersetCard (2-2*1),
      ∑ A ∈ Zᶜ.powersetCard 1,
        ∑ B ∈ (Z ∪ A)ᶜ.powersetCard 1,
          ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard 1,
            fourCoeff (Z ∪ A ∪ B) * fourCoeff (Z ∪ B ∪ C) * fourCoeff (Z ∪ C ∪ A)
      = -48 := by decide +kernel
  simp only [F,four]
  exact_mod_cast h

variable (e : Fin N ≃ Fin 4 ⊕ Fin n) (ht : t = 2+r) (x y z : Harmonic n r)

lemma four_join (j : ℕ) :
    F N t j (join e ht four x) (join e ht four y) (join e ht four z) =
    -12 * F n r j x y z + if j=0 then 0 else -48 * F n r (j-1) x y z := by
  rw [join_F,sum_range_succ',four_eval,Nat.sub_zero]
  cases j with
  | zero => simp
  | succ j =>
    rw [sum_range_succ',four_second]
    have he : ∀ i, F 4 2 (i+1+1) four four four = 0 :=
      fun i => F_above _ _ _ (by omega)
    simp only [he,zero_mul,sum_const_zero,zero_add];simp [add_comm]

lemma series_step :
    series (join e ht four x) (join e ht four y) (join e ht four z) =
    (X^2+C 4)*C (-12)*series x y z := by
  subst t
  unfold series
  simp only [four_join,map_add,add_mul,sum_add_distrib]
  have h : (2+r)/2+1 = r/2+1+1 := by omega
  rw [h]
  have h₁ : (∑ j ∈ range (r/2+1+1), C (-12*F n r j x y z)*X^(2+r-2*j)) =
      X^2*C (-12) * ∑ j ∈ range (r/2+1), C (F n r j x y z)*X^(r-2*j) := by
    rw [sum_range_succ,F_above x y z (j := r/2+1) (by omega),mul_zero,map_zero,zero_mul,
      add_zero,mul_sum]
    apply sum_congr rfl
    intro i hi
    have := mem_range.mp hi
    rw [map_mul,show 2+r-2*i = 2+(r-2*i) by omega,pow_add]
    ring
  rw [h₁,sum_range_succ' (n := r/2+1)]
  simp only [Nat.succ_ne_zero, ↓reduceIte,Nat.add_sub_cancel,map_zero,zero_mul,add_zero]
  congr 1
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [show 2+r-2*(i+1) = r-2*i by omega,show (-48:ℂ) = 4*(-12) by norm_num,map_mul,map_mul]
  ring

def factor (b : ℕ) : ℂ[X] := (X^2+C 4)^b

def multiples (b : ℕ) : Subspace ℂ ℂ[X] where
  carrier := {p | factor b ∣ p}
  zero_mem' := dvd_zero _
  add_mem' := dvd_add
  smul_mem' c _ h := by rw [smul_eq_C_mul]; exact dvd_mul_of_dvd_right h _

def linearTest (N t : ℕ) (L : Dual ℂ ℂ[X]) : Invariants N t :=
  ∑ j, L (X^(t-2*j.val)) • invariantF N t (j : Fin (t/2+1))

lemma linearTest_val (L : Dual ℂ ℂ[X]) (x y z : Harmonic N t) :
    (linearTest N t L).val x y z = L (series x y z) := by
  rw [linearTest,series,map_sum,← Fin.sum_univ_eq_sum_range]
  simp only [Submodule.coe_sum,Submodule.coe_smul,Finset.sum_apply,Pi.smul_apply,invariantF,
    ← smul_eq_C_mul,map_smul,smul_eq_mul]
  apply sum_congr rfl
  intro i _
  exact mul_comm _ _

lemma extend_test (hn : N = n + 4*b) (ht' : t = r + 2*b)
    (x y z : Harmonic n r) :
    ∃ u v w : Harmonic N t, series u v w = (-12:ℂ)^b • (factor b * series x y z) ∧
      ∀ J, F n r J x y z ≠ 0 → (∀ i < J, F n r i x y z = 0) →
      F N t J u v w ≠ 0 ∧ ∀ i < J, F N t i u v w = 0 := by
  induction b generalizing N t with
  | zero =>
    simp only [mul_zero,add_zero] at hn ht'
    subst N t
    exact ⟨x,y,z,by simp [factor],fun _ h h' => ⟨h,h'⟩⟩
  | succ b ih =>
    obtain ⟨u,v,w,h,h'⟩ := ih (N := N-4) (t := t-2) (by omega) (by omega)
    let E := (finCongr (by omega : N = 4+(N-4))).trans finSumFinEquiv.symm
    have ht : t = 2+(t-2) := by omega
    refine ⟨join E ht four u,join E ht four v,join E ht four w,?_,?_⟩
    · rw [series_step,h,smul_eq_C_mul,smul_eq_C_mul,map_pow,map_pow,pow_succ]
      unfold factor
      rw [pow_succ]
      ring
    intro J hj hi
    obtain ⟨hj,hi⟩ := h' J hj hi
    constructor
    · rw [four_join]
      split
      · simp [hj]
      rw [hi (J-1) (by omega)]
      simp [hj]
    intro i hi'
    rw [four_join,hi i hi',hi (i-1) (by omega)]
    simp

lemma stable_test (hj : 2*J ≤ t) (hn : 3*t ≤ N) :
    ∃ x y z : Harmonic N t, F N t J x y z ≠ 0 ∧ ∀ i < J, F N t i x y z = 0 := by
  obtain ⟨x,y,z,h⟩ := Active.padding J
  obtain ⟨u,hu⟩ := diagonal (show 2*(t-2*J) ≤ N-6*J by omega) (by omega)
  let E := (finCongr (by omega : N = 6*J+(N-6*J))).trans finSumFinEquiv.symm
  have ht : t = 2*J+(t-2*J) := by omega
  refine ⟨join E ht x u,join E ht y u,join E ht z u,?_,?_⟩
  · rw [join_F,sum_eq_single_of_mem J (mem_range.mpr (Nat.lt_succ_self _))]
    · simp [h,hu]
    · intro i hi hi'; simp [h,hi']
  intro i hi
  rw [join_F]
  exact sum_eq_zero fun a ha => by simp [h,show a ≠ J by have := mem_range.mp ha;omega]

/-- The annihilator of all evaluations is exactly the annihilator of
the allowed multiples of the factor, with the correct degree and parity. -/
theorem relations (hd : Module.rank ℂ (Invariants N t) = length N t)
    (L : Dual ℂ ℂ[X]) :
    (∀ x y z : Harmonic N t, L (series x y z) = 0) ↔
    ∀ i < length N t, L (factor ((3*t-N+1)/2) * X^(t-2*((3*t-N+1)/2)-2*i)) = 0 := by
  let b := (3*t-N+1)/2
  let r := t-2*b
  let n := N-4*b
  let L' := L.comp (LinearMap.mulLeft ℂ (factor b))
  have hs : 0 < length N t → 3*r ≤ n ∧ N = n+4*b ∧ t = r+2*b ∧ length N t = r/2+1 := by
    unfold length r n b
    omega
  constructor
  · intro h i hi
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hs (by omega)
    have h0 : linearTest n r L' = 0 := by
      apply Subtype.ext
      funext x y z
      rw [linearTest_val]
      obtain ⟨u,v,w,he,_⟩ := extend_test h₂ h₃ x y z
      have hh := h u v w
      rw [he,map_smul,smul_eq_mul] at hh
      exact (mul_eq_zero.mp hh).resolve_left (by norm_num)
    exact (Fintype.linearIndependent_iff.mp (SpechtRankSeparation.flag_independent h₁)
      (fun j => L' (X^(r-2*j.val))) h0 ⟨i,by omega⟩)
  intro h x y z
  rw [← linearTest_val]
  suffices hh : linearTest N t L = 0 by rw [hh];rfl
  by_contra hf
  obtain ⟨j,c,hj,hc,he⟩ := expand hd _ hf
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hs (by omega)
  obtain ⟨a,b',d,hf,hl⟩ := stable_test (show 2*j ≤ r by omega) h₁
  obtain ⟨u,v,w,hw,ht⟩ := extend_test h₂ h₃ a b' d
  obtain ⟨hj',hi⟩ := ht j hf hl
  have hz : L (series u v w) = 0 := by
    have h0 : linearTest n r L' = 0 := by
      apply sum_eq_zero
      intro k _
      have hx : L' (X^(r-2*k.val)) = 0 := h k.val (by omega)
      rw [hx,zero_smul]
    rw [hw,map_smul]
    change _ • L' (series a b' d) = 0
    rw [← linearTest_val,h0]
    simp
  rw [← linearTest_val,← he,T,sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_self _))] at hz
  · exact mul_ne_zero hc hj' hz
  · intro i hi' hi''
    rw [hi i (by have := mem_range.mp hi';omega),mul_zero]

theorem divisible (hd : Module.rank ℂ (Invariants N t) = length N t)
    (x y z : Harmonic N t) :
    factor ((3*t-N+1)/2) ∣ series x y z := by
  let b := (3*t-N+1)/2
  change series x y z ∈ multiples b
  rw [← Subspace.dualAnnihilator_dualCoannihilator_eq (W := multiples b),
    Submodule.mem_dualCoannihilator]
  intro L hL
  exact (relations hd L).mpr (fun _ _ =>
    (Submodule.mem_dualAnnihilator L).mp hL _ (dvd_mul_right _ _)) x y z

end SpechtRankSeparation.Outside
