module
public import SpechtRankSeparation.Sites.Planar

@[expose] public section

/-! Boundedness on translation lines gives translation invariance by convexity. -/
noncomputable section
open Finset Real Filter
open scoped Classical Topology
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks SiteTensor

variable {I : Type} [Fintype I] (H : SpectralPlacementPrices ℂ Plane)
  (T : Raw.{0} I ℂ)

theorem placement_tendsto {p : I → Plane} {v : ℕ → I → Plane}
    (hv : ∀ i, Tendsto (fun n => v n i) atTop (𝓝 (p i))) :
    Tendsto (fun n => H.price T (v n)) atTop (𝓝 (H.price T p)) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero (fun _ => dist_nonneg) (fun n => H.transport T (v n) p)
  have hh := tendsto_finsetSum (s:=univ) (fun i _ =>
    ((hv i).dist (tendsto_const_nhds (x:=p i))).mul_const (logb 2 (Fintype.card (T.Leg i))))
  simpa only [dist_self,zero_mul,sum_const_zero] using hh

theorem translate_le (p : I → Plane) (t : Plane) :
    H.price T (fun i => p i + t) ≤ H.price T p := by
  let A := H.price T p
  let B := H.price T (fun i => p i + t)
  let U := ∑ i, dist (p i) 0 * logb 2 (Fintype.card (T.Leg i))
  change B ≤ A
  by_contra! hl
  obtain ⟨r,hr⟩ := exists_gt (max (1:ℝ) ((U-A)/(B-A)))
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := one_pos.trans hr1
  let q := fun i => p i + r • t
  have hh := @(H.convexOn_price T).2 p (Set.mem_univ _) q (Set.mem_univ _)
    (1-r⁻¹) r⁻¹ (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1.le)) (inv_nonneg.mpr hr0.le)
    (by ring)
  rw [show (1-r⁻¹) • p + r⁻¹ • q = fun i => p i + t by
        funext i
        change (1-r⁻¹) • p i + r⁻¹ • (p i + r • t) = p i + t
        rw [sub_smul,one_smul,smul_add,smul_smul,inv_mul_cancel₀ hr0.ne',one_smul]
        abel] at hh
  change B ≤ (1-r⁻¹)*A + r⁻¹ * H.price T q at hh
  have hu : H.price T q ≤ U := by
    have h := H.transport T q (fun _ => r • t)
    rw [H.collapsed,Real.dist_eq,sub_zero] at h
    refine (le_abs_self _).trans (h.trans ?_)
    apply le_of_eq
    apply sum_congr rfl
    intro i _
    rw [show dist (q i) (r • t) = dist (p i) 0 by
      simpa only [zero_add] using dist_add_right (p i) (0:Plane) (r • t)]
  have hb : B-A ≤ (U-A)/r := by
    calc B-A ≤ ((1-r⁻¹)*A + r⁻¹*U)-A :=
      sub_le_sub_right (hh.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr0.le)) _)) _
    _ = (U-A)/r := by ring
  linarith only [(le_div_iff₀ hr0).mp hb, (div_lt_iff₀ (sub_pos.mpr hl)).mp hr2]

theorem translate_price (p : I → Plane) (t : Plane) :
    H.price T (fun i => p i + t) = H.price T p :=
  le_antisymm (translate_le H T p t) (by
    simpa using translate_le H T (fun i => p i + t) (-t))

end SpechtRankSeparation.Sites
