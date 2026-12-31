module
public import SpechtRankSeparation.Paper
public import SpechtRankSeparation.LayerIdentity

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

theorem flag {N t : ℕ} (hn : 2*t ≤ N) (f : Invariants N t) (hf : f ≠ 0) :
    ThreeInjective f.val := by
  obtain ⟨j,c,hj,hc,he⟩ := Outside.expand (OrbitFlag.equal_shape hn) f hf
  rw [← he]
  apply threeInjective
  refine ⟨orbit_spanning _ _, Outside.nonzero hj hc,?_,?_⟩
  · intro g hg x y z
    exact sum_congr rfl (fun i _ => congrArg (c i * ·) (F_permutation i hg x y z))
  · intro x y z
    exact sum_congr rfl (fun i _ => congrArg (c i * ·) (F_cyclic i x y z))

theorem padded {N t J : ℕ} (hj : J < Outside.length N t) (c : ℕ → ℂ) :
    (∑ i, (if i.val ≤ J then c i.val else 0) •
      Outside.basisTerm N t (i : Fin (Outside.length N t))).val = T N t J c := by
  rw [Submodule.coe_sum]
  simp only [Submodule.coe_smul_of_tower,Outside.basisTerm,invariantF]
  funext x y z
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,ite_mul,zero_mul]
  rw [Fin.sum_univ_eq_sum_range (fun i => if i ≤ J then c i * F N t i x y z else 0)]
  rw [← sum_filter]
  have he : (range (Outside.length N t)).filter (fun i => i ≤ J) = range (J+1) := by
    ext i; simp only [mem_filter,mem_range];omega
  rw [he]
  rfl

/-- No choice of expansion changes the final index or any retained coefficient. -/
theorem unique_index {N t J K : ℕ} {c d : ℕ → ℂ}
    (hj : J < Outside.length N t) (hk : K < Outside.length N t)
    (hc : c J ≠ 0) (hd : d K ≠ 0) (he : T N t J c = T N t K d) :
    J = K ∧ ∀ i ≤ J, c i = d i := by
  let a (i : Fin (Outside.length N t)) := if i.val ≤ J then c i.val else 0
  let b (i : Fin (Outside.length N t)) := if i.val ≤ K then d i.val else 0
  have ha : ∑ i, a i • Outside.basisTerm N t i = ∑ i, b i • Outside.basisTerm N t i := by
    apply Subtype.ext
    exact (padded hj c).trans (he.trans (padded hk d).symm)
  have hz : ∑ i, (a i - b i) • Outside.basisTerm N t i = 0 := by
    rw [← sub_eq_zero,← sum_sub_distrib] at ha
    exact (sum_congr rfl fun i _ => sub_smul (a i) (b i) (Outside.basisTerm N t i)).trans ha
  have hab (i) : a i = b i :=
    sub_eq_zero.mp (Fintype.linearIndependent_iff.mp Outside.flag_independent _ hz i)
  have hJK : J = K := by
    rcases lt_trichotomy J K with h|h|h
    · exact False.elim (hd (by simpa [a,b,h.not_ge] using (hab ⟨K,hk⟩).symm))
    · exact h
    exact False.elim (hc (by simpa [a,b,h.not_ge] using hab ⟨J,hj⟩))
  subst K
  exact ⟨rfl,fun i hi => by simpa [a,b,hi] using hab ⟨i,by omega⟩⟩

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
