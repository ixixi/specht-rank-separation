module
public import SpechtRankSeparation.Flattenings
public import SpechtRankSeparation.PowerCoordinates
public import SpechtRankSeparation.MatrixCoordinates
public import OAI.LinearAlgebra.MatrixExponent.FieldFormula

@[expose] public section

/-! Nonemptiness of the spectral set in the main theorem and the
consequences for all three ranks over the complex numbers. -/
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Paper

theorem matrix_point : ∃ φ : Point, φ.DirectSum ∧ φ.MatrixTwo :=
  MatrixCoordinates.spectrum (OAI.LinearAlgebra.MatrixExponent.nine_fourths_le_omega ℂ)

theorem matrix_lower :
    (2:ℝ)^(9/4:ℝ) ≤ ArrayDuality.asymptotic (matrix (Fin 2)) := by
  obtain ⟨φ,_,hφ⟩ := matrix_point
  exact le_trans hφ (ArrayDuality.upper _ φ)

/-- One point and one absolute constant for every entry and every finite product. -/
theorem uniform :
    ∃ C : ℝ, ∃ φ : Point, φ.DirectSum ∧ φ.MatrixTwo ∧
      (∀ e : Entry, Bounds φ (5/72 * scale₂ e - C) e ∧
        Bounds φ (scale₂ e / 17 - 1000) e) ∧
      ∀ (q : ℕ) (l : List Entry),
        Strong.mixedFloor C q l ≤ (Strong.Packet.mixedArray q l).asymptotic := by
  obtain ⟨C,hC⟩ := mixed
  obtain ⟨φ,hd,hφ⟩ := matrix_point
  exact ⟨C,φ,hd,hφ,fun e => ⟨(hC φ hφ).1 e,effective hφ e⟩,(hC φ hφ).2⟩

/-- The fixed point works on the full invariant space. The same constant also
works for any other eligible point, independently of the expansion. -/
theorem uniform_invariant :
    ∃ C : ℝ, ∃ φ : Point, φ.DirectSum ∧ φ.MatrixTwo ∧
      ∀ {N t : ℕ}, 1 ≤ t → 3*t ≤ N → ∀ f : Invariants N t, f ≠ 0 →
        ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
        sliceRank f.val = d N t ∧ sliceRank (fun y x z => f.val x y z) = d N t ∧
        sliceRank (fun z x y => f.val x y z) = d N t ∧
        Bounds φ (5/72 * scale₂ e - C) e ∧ Bounds φ (scale₂ e / 17 - 1000) e ∧
        ∀ ψ : Point, ψ.MatrixTwo → Bounds ψ (5/72 * scale₂ e - C) e ∧
          Bounds ψ (scale₂ e / 17 - 1000) e := by
  obtain ⟨C,hC⟩ := mixed
  obtain ⟨φ,hd,hφ⟩ := matrix_point
  refine ⟨C,φ,hd,hφ,?_⟩
  intro N t ht hn f hf
  obtain ⟨e,hN,ht',he⟩ := entry_of_invariant ht hn (equal_multiplicity.stable hn) f hf
  obtain ⟨h₁,h₂,h₃⟩ := flattening_ranks (by omega) f hf
  exact ⟨e,hN,ht',he,flag (by omega) f hf,h₁,h₂,h₃,(hC φ hφ).1 e,effective hφ e,
    fun ψ hψ => ⟨(hC ψ hψ).1 e,effective hψ e⟩⟩

theorem rank_scales
    (R : Entry → ℝ) (hr : R = arank ∨ R = rank ∨ R = symRank) (x : ℕ → Entry) :
    (BddAbove (Set.range fun n => ratio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => ratio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) := by
  obtain ⟨_,_,h⟩ := matrix_point
  exact ranks h R hr x

theorem slow_ranks {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3)
    (B : ℕ → ℝ) (h : Tendsto B atTop atTop) :
    ∃ x : ℕ → Entry,
      (∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = ⌊a*n⌋₊ ∧
        ∀ j, (x n).c j = if j = (x n).J then 1 else 0) ∧
      Tendsto (fun n => (x n).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n).J) atTop atTop ∧
      Tendsto (fun n => ((x n).J:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ R : Entry → ℝ, (R = arank ∨ R = rank ∨ R = symRank) →
        Tendsto (fun n => ratio R (x n)) atTop atTop ∧
          ∀ᶠ n in atTop, ratio R (x n) ≤ B n := by
  obtain ⟨φ,_,hφ⟩ := matrix_point
  obtain ⟨x,hx,ht,hj,hj',hr⟩ := slow hφ ha ha' B h
  refine ⟨x,hx,ht,hj,hj',?_⟩
  intro R hR
  apply hr R
  intro e
  obtain ⟨_,_,ha,hs,_⟩ := rank_bounds e
  have hp := φ.arank_bound e
  rcases hR with rfl|rfl|rfl
  · exact ⟨hp,ha.trans hs⟩
  · exact ⟨hp.trans ha,hs⟩
  · exact ⟨(hp.trans ha).trans hs,le_rfl⟩

end SpechtRankSeparation.Paper
