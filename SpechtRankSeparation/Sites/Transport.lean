module
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import SpechtRankSeparation.Sites.PointAdapter

@[expose] public section

/-! Normalized prices on equilateral placements. -/
noncomputable section
open Finset Real
open scoped Classical
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def Equilateral {d : ℕ} (x y z : Space d) : Prop :=
  0 < dist x y ∧ dist x y = dist y z ∧ dist x y = dist z x

variable {d : ℕ} {x y z w : Space d}

def place (h : Equilateral x y z) : Fin 3 ↪ Space d := by
  have hxy : x ≠ y := dist_pos.mp h.1
  have hyz : y ≠ z := dist_pos.mp (h.2.1 ▸ h.1)
  have hzx : z ≠ x := dist_pos.mp (h.2.2 ▸ h.1)
  refine ⟨![x,y,z], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hxy,hyz,hzx,Ne.symm hxy,Ne.symm hyz,Ne.symm hzx]

def width (P : SpectralPlacementPrices ℂ (Space d)) (h : Equilateral x y z) :=
  P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) (place h)

def charAt (P : SpectralPlacementPrices ℂ (Space d)) (h : Equilateral x y z) :
    Character3 := (P.normalized (place h)).choose

theorem charAt_price (P : SpectralPlacementPrices ℂ (Space d)) (h : Equilateral x y z)
    (T : Raw.{0} (Fin 3) ℂ) :
    P.price T (place h) = width P h * logb 2 ((charAt P h).val (ofRaw T) : ℝ) := by
  by_cases ht : T.coeff = 0
  · rw [P.zero_tensor T ht, (ofRaw_eq_zero_iff _).mpr ht, (charAt P h).property.1]
    simp
  · exact (P.normalized (place h)).choose_spec T ht

def rotate : Fin 3 ≃ Fin 3 where
  toFun := ![2,0,1]
  invFun := ![1,2,0]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

def ungroup (T : Raw.{0} (Fin 3) ℂ) (i : Fin 3) :
    ((T.group rotate).Leg i) ≃ T.Leg (rotate.symm i) := by
  let t : {j : Fin 3 // rotate j = i} := ⟨rotate.symm i, rotate.apply_symm_apply _⟩
  let : Unique {j : Fin 3 // rotate j = i} :=
    ⟨⟨t⟩,fun j => Subtype.ext (rotate.injective (j.property.trans t.property.symm))⟩
  exact Equiv.piUnique (fun j : {j : Fin 3 // rotate j = i} => T.Leg j.val)

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]

theorem group_rotate (f : I → J → K → ℂ) :
    ofRaw ((raw f).group rotate) = ofRaw (raw (fun j k i => f i j k)) := by
  apply ofRaw_eq_iff.mpr
  exact Raw.reindex_equivalent
    (three (ungroup (raw f) 0) (ungroup (raw f) 1) (ungroup (raw f) 2)) (fun _ => rfl)

theorem charAt_rotate (P : SpectralPlacementPrices ℂ (Space d)) (h : Equilateral y z w)
    (f : I → J → K → ℂ) :
    P.price (raw f) ![w,y,z] =
      width P h * logb 2 ((fromCharacter (charAt P h)).val (fun j k i => f i j k)) := by
  have he : ![w,y,z] = place h ∘ rotate := by funext i; fin_cases i <;> rfl
  rw [he,P.group,charAt_price,group_rotate]
  rfl

theorem charAt_two (P : SpectralPlacementPrices ℂ (Space d)) (h : Equilateral x y z)
    (hw : width P h ≤ P.price (raw (full 1)) (place h)) :
    2 ≤ (fromCharacter (charAt P h)).val (full 1) := by
  rw [charAt_price] at hw
  have hp : 0 < width P h := P.diagonal_pos (place h)
  have hl := (le_mul_iff_one_le_right hp).mp hw
  have hu : full 1 ∅ ∅ univ ≠ 0 := by simp [full,BoundaryWork.separate]
  have hv : 0 < (fromCharacter (charAt P h)).val (full 1) :=
    zero_lt_one.trans_le (((fromCharacter (charAt P h)).nonzero hu).le
      ((fromCharacter (charAt P h)).upper _))
  simpa only [rpow_one] using (le_logb_iff_rpow_le (show (1:ℝ) < 2 by norm_num) hv).mp hl

end SpechtRankSeparation.Sites
