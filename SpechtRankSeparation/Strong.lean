module
public import SpechtRankSeparation.StrongUniform
public import SpechtRankSeparation.VacantSelect
/-! Discharge the finite selection and specialize the uniform theorem. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

theorem rich : Rich := by
  intro s hs
  obtain ⟨P,Q,hp,hq,hl,hP,hQ⟩ := Vacant.select s hs
  have ha := Nat.choose_pos (show 2*(49*s) ≤ 100*s by omega)
  have hb := Nat.choose_pos (show 49*s ≤ 100*s by omega)
  have hd := Nat.choose_pos (show 49*s ≤ 100*s-49*s by omega)
  have hd' := (Nat.choose_le_two_pow (100*s-49*s) (49*s)).trans
    (Nat.pow_le_pow_right (by norm_num : 0 < 2) (show 100*s-49*s ≤ 100*s by omega))
  refine ⟨P,Q,hp,hq,hl,price_from_roth ha hp hd hd' hP,?_⟩
  rw [mul_assoc (100000*_)] at hQ
  have hh := price_from_roth hb (Nat.mul_pos ha hq) hd hd' hQ
  rw [Nat.cast_mul,log_mul (by positivity) (by positivity)] at hh
  linarith

theorem endpoint :
    ∀ᶠ j : ℕ in atTop, Supply (6*j) j (6*j*(binEntropy (1/3) + 5/432 * log 3)) :=
  endpoint_of_rich rich

theorem uniform_bound :
    ∃ C : ℝ, ∀ R : Entry → ℝ, MatrixPoint R → ∀ e : Entry,
      5/72 * e.scale - C ≤ e.gap (log (R e)) :=
  uniform_bound_of_rich rich

end SpechtRankSeparation.Strong
