module
public import SpechtRankSeparation.Paper

/-! The scalar harmonic space, all three rank choices, and the entropy
estimate at the exact fractional parameter in the unequal-degree case. -/
@[expose] public section
noncomputable section
open Real Module Finset Filter
namespace SpechtRankSeparation.Paper

theorem dimension {N t : ℕ} (hn : 2*t ≤ N) : finrank ℂ (Harmonic N t) = d N t := by
  rcases t.eq_zero_or_pos with rfl|ht
  · have he : Harmonic N 0 = Cube.coord ((univ : Finset (Fin N)).powersetCard 0) := by
      ext x
      constructor
      · intro hx s hs
        exact hx.1 s (fun hc => hs (mem_powersetCard.mpr ⟨subset_univ _,hc⟩))
      · intro hx
        refine ⟨BoundaryWork.layer_hom (n:=N) (u:=0) ⟨x,hx⟩,?_⟩
        funext s
        apply sum_eq_zero
        intro i _
        apply hx
        simp
    rw [he,Cube.coord_dim]
    simp [d]
  exact finrank_harmonic ht hn

theorem flag (hd : Rosas) {N t : ℕ} (hn : 3*t ≤ N) (f : Invariants N t) (hf : f ≠ 0) :
    ThreeInjective f.val := by
  obtain ⟨j,c,hj,hc,he⟩ := Outside.expand (hd.length (by omega)) f hf
  rw [← he]
  exact threeInjective (flagInput_of_orbit hn (Outside.length_iff.mp hj).1 hc
    (orbit_spanning N t))

theorem ranks {φ : Point} (h : φ.MatrixTwo)
    (R : Entry → ℝ) (hr : R = arank ∨ R = rank ∨ R = symRank) (x : ℕ → Entry) :
    (BddAbove (Set.range fun n => ratio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => ratio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) := by
  refine ratio_scales h R (fun e => ?_) x
  obtain ⟨_,_,ha,hs,_⟩ := rank_bounds e
  have hp := φ.arank_bound e
  rcases hr with rfl|rfl|rfl
  · exact ⟨hp,ha.trans hs⟩
  · exact ⟨hp.trans ha,hs⟩
  · exact ⟨(hp.trans ha).trans hs,le_rfl⟩

theorem unequal {n s : ℕ} (hn : 0 < n) (hs : s ≤ n) :
    (↑(∑ j ∈ range (s/2+1), n.choose j):ℝ) ≤ exp (n * binEntropy (s/(2*n))) := by
  have h : (s:ℝ) ≤ n := by exact_mod_cast hs
  refine BoundaryWork.partial_entropy (by positivity)
    ((div_le_iff₀ (by positivity : 0 < (2:ℝ)*n)).mpr (by linarith)) ?_
  have h₁ : 2*(↑(s/2:ℕ):ℝ) ≤ s := by exact_mod_cast (show 2*(s/2) ≤ s by omega)
  rw [show (n:ℝ)*(s/(2*n))=s/2 by field_simp]
  linarith

theorem unequal_rank {n u v w : ℕ} (hn : 0 < n) (hs : u+v+w ≤ n) :
    BoundaryWork.Q_rank n u v w ≤ (↑(∑ j ∈ range ((u+v+w)/2+1), n.choose j):ℝ) ∧
    (↑(∑ j ∈ range ((u+v+w)/2+1), n.choose j):ℝ) ≤
      exp (n * binEntropy (↑(u+v+w) / (2*n))) :=
  ⟨BoundaryWork.Q_rank_le hs,unequal hn hs⟩

end SpechtRankSeparation.Paper
