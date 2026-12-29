module
public import SpechtRankSeparation.EffectiveSparse
public import SpechtRankSeparation.OrderPrice
/-! Explicit additive constant for the separate coefficient 1/17.
The same point prices every entry, including all the covering copies. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real

variable {R : Entry → ℝ}

theorem credit (φ : Order.Point R) : Credit R := by
  intro e b l r H hn hd hH hp hj
  exact Order.credit φ e hn hd hH hp hj

theorem lower (φ : Order.Point R) (e : Entry) :
    scale₂ e / 17 - 1000 ≤ logb 2 (R e / e.dim) :=
  of_credit φ.toMatrixPoint (credit φ) e

theorem separation (φ : Order.Point R) (h : ∀ e, R e ≤ arank e) (e : Entry) :
    ThreeInjective (T e.N e.t e.J e.c) ∧
    scale₂ e / 17 - 1000 ≤ logb 2 (R e / e.dim) ∧
    logb 2 (R e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
    logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
    logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
    logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨_,ht⟩ := Strong.separation
  have hh := ht R ⟨⟨φ.toMatrixPoint⟩,h⟩ e
  exact ⟨hh.1,lower φ e,hh.2.2⟩

theorem separation_invariant (φ : Order.Point R) (h : ∀ e, R e ≤ arank e)
    {N t : ℕ} (ht : 1 ≤ t) (hn : 3*t ≤ N)
    (hd : Module.finrank ℂ (Invariants N t) = t/2+1) (f : Invariants N t) (hf : f ≠ 0) :
    ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
    scale₂ e / 17 - 1000 ≤ logb 2 (R e / e.dim) ∧
    logb 2 (R e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
    logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
    logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
    logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨e,hN,ht',he⟩ := entry_of_invariant ht hn hd f hf
  refine ⟨e,hN,ht',he,?_,(separation φ h e).2⟩
  subst N t
  rw [← he]
  exact (separation φ h e).1

end SpechtRankSeparation.Effective
