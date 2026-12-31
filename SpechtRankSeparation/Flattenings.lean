module
public import SpechtRankSeparation.PaperCases

/-! Flattening rank as the dimension of the span of the slices. -/
@[expose] public section
noncomputable section
open Module Finset
namespace SpechtRankSeparation.Paper
variable {N t : ℕ}

def sliceRank (g : CForm N t) : ℕ :=
  finrank ℂ (Submodule.span ℂ (Set.range g))

theorem symmetric (hn : 2*t ≤ N) (f : Invariants N t) (x y z : Harmonic N t) :
    f.val x y z = f.val y x z ∧ f.val x y z = f.val z x y := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨j,c,hj,_,he⟩ := Outside.expand (OrbitFlag.equal_shape hn) f hf
  obtain ⟨l,hl⟩ := cube_expansion (Bernoulli.triangle_all N t)
    (Outside.length_iff.mp hj).1 c
  rw [← he,hl,hl,hl]
  constructor <;> apply sum_congr rfl <;> intros <;> ring

theorem flattening_ranks (hn : 2*t ≤ N) (f : Invariants N t) (hf : f ≠ 0) :
    sliceRank f.val = d N t ∧ sliceRank (fun y x z => f.val x y z) = d N t ∧
    sliceRank (fun z x y => f.val x y z) = d N t := by
  have hb : (fun y x z => f.val x y z) = f.val := by
    funext y x z
    exact (symmetric hn f x y z).1
  have hc : (fun z x y => f.val x y z) = f.val := by
    funext z x y
    exact (symmetric hn f x y z).2
  rw [hb,hc]
  suffices h : sliceRank f.val = d N t from ⟨h,h,h⟩
  have hi := (flag hn f hf).1
  obtain ⟨j,c,_,_,he⟩ := Outside.expand (OrbitFlag.equal_shape hn) f hf
  rw [← he] at hi ⊢
  change finrank ℂ (Submodule.span ℂ (Set.range (firstLeg N t j c))) = _
  rw [← LinearMap.coe_range,Submodule.span_eq]
  exact (LinearMap.finrank_range_of_inj (f:=firstLeg N t j c) hi).trans (dimension hn)

end SpechtRankSeparation.Paper
