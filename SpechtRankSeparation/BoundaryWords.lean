module
public import SpechtRankSeparation.OperatorOptimal

@[expose] public section
noncomputable section
namespace SpechtRankSeparation.BoundaryWork
open Module Polynomial Finset

/-- Every even monomial up to degree 2m is an admissible test input. -/
theorem monomial {m i : ℕ} (hi : i ≤ m) :
    ∃ u : Operator.Input m, Operator.input m u = X^(2*i) := by
  let f : Operator.P := (X - C 4)^i
  have hf : f.natDegree = i := by simp [f, natDegree_pow]
  let u : Operator.Input m := fun a => f.coeff a.val
  have he : Operator.enc u = f := by
    have hs := f.as_sum_range_C_mul_X_pow
    have hh : (∑ j ∈ range (i+1), C (f.coeff j) * X^j) =
        ∑ j ∈ range (m+1), C (f.coeff j) * X^j := by
      apply sum_subset (range_mono (Nat.succ_le_succ hi))
      intro j _ hj
      have hj' : f.natDegree < j := by rw [hf]; simp at hj; omega
      rw [coeff_eq_zero_of_natDegree_lt hj',map_zero,zero_mul]
    rw [hf, hh, ← Fin.sum_univ_eq_sum_range] at hs
    simpa [Operator.enc,u,smul_eq_C_mul] using hs.symm
  refine ⟨u, ?_⟩
  rw [← Operator.write_enc, he]
  simp [Operator.write,f,pow_comp,sub_comp,Operator.A,pow_mul]

variable {A E B D : Type} [AddCommGroup A] [Module ℂ A]
    [AddCommGroup E] [Module ℂ E]

/-- One linear combination gives a single first-leg map and a functional
    defined on the full polynomial ring. Only the low degrees are matched. -/
theorem recover (m : ℕ) (Λ : Dual ℂ Operator.P) (hn : Λ 1 ≠ 0)
    (T : E →ₗ[ℂ] (B → D → ℂ)) (P : A → B → D → Operator.P)
    (realize : ∀ w : List Bool, w.length = 2*m → ∃ X₁ : A →ₗ[ℂ] E,
      ∀ x y z, T (X₁ x) y z = Λ (Operator.word w (P x y z))) :
    ∃ (L : Dual ℂ Operator.P) (X₁ : A →ₗ[ℂ] E),
      (∀ i : ℕ, i ≤ m → L (X^(2*i)) = (2*Complex.I)^(2*i)) ∧
      ∀ x y z, T (X₁ x) y z = L (P x y z) := by
  have aux (l : Dual ℂ (Operator.Input m))
      (hl : l ∈ Submodule.span ℂ (Operator.observed Λ m)) :
      ∃ (L : Dual ℂ Operator.P) (X₁ : A →ₗ[ℂ] E),
        (∀ u, L (Operator.input m u) = l u) ∧
        ∀ x y z, T (X₁ x) y z = L (P x y z) := by
    induction hl using Submodule.span_induction with
    | mem f hf =>
      obtain ⟨w, hw, rfl⟩ := hf
      obtain ⟨X₁, hX⟩ := realize w hw
      exact ⟨Λ.comp (Operator.word w), X₁, fun _ => rfl, hX⟩
    | zero =>
      exact ⟨0, 0, fun _ => rfl, fun x y z => by simp⟩
    | add a b _ _ ha hb =>
      obtain ⟨L, U, hL, hU⟩ := ha
      obtain ⟨M, V, hM, hV⟩ := hb
      refine ⟨L+M, U+V, ?_, ?_⟩
      · intro u; simp [hL,hM]
      · intro x y z; simp [hU,hV]
    | smul c a _ ha =>
      obtain ⟨L, U, hL, hU⟩ := ha
      refine ⟨c • L, c • U, ?_, ?_⟩
      · intro u; simp [hL]
      · intro x y z; simp [hU]
  obtain ⟨L, U, hL, hU⟩ := aux (Operator.target m) (Operator.exact_length hn m)
  refine ⟨L, U, ?_, hU⟩
  intro i hi
  obtain ⟨u,hu⟩ := monomial hi
  rw [← hu, hL, ← Operator.target_eq, hu, eval_pow, eval_X]

end SpechtRankSeparation.BoundaryWork
