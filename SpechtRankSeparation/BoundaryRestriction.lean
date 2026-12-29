module
public import SpechtRankSeparation.OutsideBoundary

/- Restriction at the same point and with the same cost constant. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.BoundaryWork
open Real

theorem stable_restriction (e : Entry) (hj : 1 ≤ e.J) :
    ∃ b : Entry, b.N = 6*e.J ∧ b.t = 2*e.J ∧ b.J = e.J ∧
      ∃ f : b.space →ₗ[ℂ] e.space, ∀ x y z : b.space,
        T e.N e.t e.J e.c (f x) (f y) (f z) = T b.N b.t b.J b.c x y z := by
  have ht := e.hj
  have hn := e.hN
  obtain ⟨u, hu⟩ := diagonal_nonzero (show 3*(e.t-2*e.J) ≤ e.N-6*e.J by omega)
  let σ := (finCongr (by omega : e.N = 6*e.J+(e.N-6*e.J))).trans finSumFinEquiv.symm
  have hs : e.t = 2*e.J + (e.t-2*e.J) := by omega
  let b : Entry := ⟨6*e.J, 2*e.J, e.J, Outside.contract e.J e.c u,
    by omega, by omega, le_rfl,
    by rw [Outside.contract_top]; exact mul_ne_zero e.top hu⟩
  refine ⟨b, rfl, rfl, rfl, Outside.attach σ hs u, ?_⟩
  intro x y z
  exact Outside.restriction σ hs (J := e.J) e.c u x y z

/-- Transfer the bound at the same point, with the same constant. -/
theorem of_even (V : Entry → ℝ) (C : ℝ)
    (mono : ∀ e b : Entry, ∀ f : b.space →ₗ[ℂ] e.space,
      (∀ x y z : b.space,
        T e.N e.t e.J e.c (f x) (f y) (f z) = T b.N b.t b.J b.c x y z) →
        V b ≤ V e)
    (pos : ∀ b, 0 < V b)
    (even : ∀ b : Entry, b.N = 6*b.J → b.t = 2*b.J →
      6*b.J*log 2 - C*√(b.J*log (b.J+1)) ≤ log (V b))
    (e : Entry) (hj : 1 ≤ e.J) :
    6*e.J*log 2 - C*√(e.J*log (e.J+1)) ≤ log (V e) := by
  obtain ⟨b,hn,ht,hj',f,hf⟩ := stable_restriction e hj
  have h := (even b (by rw [hj',hn]) (by rw [hj',ht])).trans
    (log_le_log (pos b) (mono e b f hf))
  rw [hj'] at h
  exact h

end SpechtRankSeparation.BoundaryWork
