module
public import SpechtRankSeparation.BoundaryTransfer
public import SpechtRankSeparation.SpectralBasis

/-! The estimate at a fixed point of the spectrum. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.BoundaryWork
variable {φ : Point}

theorem price_lower (h : Liu φ) :
    ∃ C : ℝ, ∀ e : Entry, 1 ≤ e.J →
      6*e.J*log 2 - C*√(e.J*log (e.J+1)) ≤ log (φ.value e) := by
  obtain ⟨C,hC⟩ := lower h
  refine ⟨C,fun e he => ?_⟩
  have hp : 0 < φ.value e :=
    zero_lt_one.trans_le ((nonzero_entry φ e).le φ.price_upper)
  exact (le_log_iff_exp_le hp).mpr ((hC e he).le φ.price_upper)

def input (h : Liu φ) : BoundaryInput where
  value := φ.price
  C := (price_lower h).choose
  positive e := zero_lt_one.trans_le ((nonzero_entry φ e).le φ.price_upper)
  upper := φ.arank_bound
  lower := (price_lower h).choose_spec

theorem last (h : Liu φ) :
    ∃ C : ℝ, ∀ e : Entry, e.N = 6*e.J →
      6*e.J*log 2 - C*√(e.J*log (e.J+1)) ≤ log (arank e) ∧
      log (arank e) ≤ log (rank e) ∧ log (rank e) ≤ log (symRank e) ∧
      log (symRank e) ≤ 6*e.J*log 2 :=
  ⟨_,Sharp.last (input h)⟩

theorem last_exponent (h : Liu φ) (x : ℕ → Entry) {R : Entry → ℝ}
    (hr : ∀ e, arank e ≤ R e ∧ R e ≤ symRank e)
    (hn : ∀ᶠ i in atTop, (x i).N = 6*(x i).J) (hj : Tendsto (fun i => (x i).J) atTop atTop) :
    Tendsto (fun i => logb 2 (R (x i)) / (x i).N) atTop (𝓝 1) :=
  Sharp.last_exponent (input h) x hr hn hj

end SpechtRankSeparation.BoundaryWork
