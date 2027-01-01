module
public import SpechtRankSeparation.Sites.TrianglePrices.Uncross
public import OAI.LinearAlgebra.SpectralBooks.ConvexOnPrice

@[expose] public section

/-! In a strip of translated parallelograms, the four-site inequality
charges each interior edge once. The distance along the strip forces the
semiperimeter lower bound for the excitation and hence the diagonal. -/
noncomputable section
open Finset Real
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

variable {S : Type} [NormedAddCommGroup S] [NormedSpace ℝ S]
    (P : SpectralPlacementPrices ℂ S)

theorem charge_translate (x y z t : S) :
    charge P (x+t) (y+t) (z+t) ≤ charge P x y z := by
  let A := charge P x y z
  let B := charge P (x+t) (y+t) (z+t)
  let U := (dist x y + dist y z + dist z x)/2
  change B ≤ A
  by_contra! hl
  obtain ⟨r,hr⟩ := exists_gt (max (1:ℝ) ((U-A)/(B-A)))
  obtain ⟨hr1,hr2⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := one_pos.trans hr1
  have hh := @(P.convexOn_price excite).2
    ![x,y,z] (Set.mem_univ _)
    ![x+r•t,y+r•t,z+r•t] (Set.mem_univ _)
    (1-r⁻¹) r⁻¹
    (sub_nonneg.mpr (inv_le_one_of_one_le₀ hr1.le)) (inv_nonneg.mpr hr0.le)
    (by ring)
  have hs (s : S) : (1-r⁻¹) • s + r⁻¹ • (s + r • t) = s+t := by
    rw [sub_smul,one_smul,smul_add,smul_smul,inv_mul_cancel₀ hr0.ne',one_smul]
    abel
  rw [show (1-r⁻¹) • (![x,y,z] : Fin 3 → S) + r⁻¹ • ![x+r•t,y+r•t,z+r•t] =
      ![x+t,y+t,z+t] by
        funext i
        fin_cases i
        exact hs x
        exact hs y
        exact hs z] at hh
  change B ≤ (1-r⁻¹)*A + r⁻¹ * charge P (x+r•t) (y+r•t) (z+r•t) at hh
  have hu : charge P (x+r•t) (y+r•t) (z+r•t) ≤ U := by
    simpa only [dist_add_right] using charge_upper P (x+r•t) (y+r•t) (z+r•t)
  have hb : B-A ≤ (U-A)/r := by
    calc B-A ≤ ((1-r⁻¹)*A + r⁻¹*U)-A :=
      sub_le_sub_right (hh.trans (add_le_add_right
        (mul_le_mul_of_nonneg_left hu (inv_nonneg.mpr hr0.le)) _)) _
    _ = (U-A)/r := by ring
  linarith only [(le_div_iff₀ hr0).mp hb, (div_lt_iff₀ (sub_pos.mpr hl)).mp hr2]

theorem charge_strip (x y z : S) :
    (dist x y + dist y z + dist z x)/2 ≤ charge P x y z := by
  let v := z-x
  let u : ℕ → S := fun n => x + n • v
  let w : ℕ → S := fun n => y + n • v
  let L := (dist x y + dist y z + dist z x)/2
  let H := charge P x y z
  have huv (n : ℕ) : u (n+1) = z + n • v := by
    dsimp [u,v]
    rw [add_smul,one_smul]
    abel
  have hlen (n : ℕ) : dist (u n) (w n) = dist x y := dist_add_right _ _ _
  have step (n : ℕ) : charge P x (u (n+1)) (w (n+1)) ≤
      charge P x (u n) (w n) + (H+L-dist x y-dist y z) := by
    have h₁ := charge_uncross P x (u n) (w n) (u (n+1))
    have h₂ := charge_uncross P x (w n) (u (n+1)) (w (n+1))
    have hd : dist (w n) (u (n+1)) = dist y z := by
      rw [huv]
      exact dist_add_right _ _ _
    have he : dist (w (n+1)) (w n) = dist z x := by
      simp only [w,add_smul,one_smul,dist_eq_norm,v]
      congr 1
      abel
    have ha : charge P (u n) (w n) (u (n+1)) ≤ H := by
      rw [huv]
      exact charge_translate P x y z (n • v)
    have hb : charge P (w n) (u (n+1)) (w (n+1)) ≤ L := by
      have hc := charge_upper P (w n) (u (n+1)) (w (n+1))
      rw [hd,hlen,he] at hc
      unfold L
      linarith only [hc]
    rw [hlen] at h₁
    rw [hd] at h₂
    linarith only [h₁,h₂,ha,hb]
  have bound (n : ℕ) : charge P x (u n) (w n) ≤
      dist x y + n*(H+L-dist x y-dist y z) := by
    induction n with
    | zero =>
      simp only [u,w,zero_smul,add_zero,Nat.cast_zero,zero_mul]
      have h := charge_upper P x x y
      rw [dist_self,dist_comm y] at h
      linarith only [h]
    | succ n =>
      push_cast
      linarith only [step n, ‹charge P x (u n) (w n) ≤ _›]
  change L ≤ H
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_gt (2 * dist x y / (L-H))
  have hlo : (n:ℝ)*dist z x ≤ dist x y + charge P x (u n) (w n) := by
    have hd : dist (w n) y = (n:ℝ)*dist z x := by
      rw [dist_eq_norm,dist_eq_norm]
      simp only [w,add_sub_cancel_left,v]
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast]
    rw [← hd,dist_comm (w n) y]
    refine (dist_triangle y x _).trans ?_
    rw [dist_comm y]
    exact add_le_add_right (charge_lower P x (u n) (w n)) _
  have hlt := (div_lt_iff₀ (sub_pos.mpr hh)).mp hn
  have hhi := bound n
  unfold L at hlt hhi
  linarith only [hlt,hhi,hlo]

theorem charge_eq (x y z : S) :
    charge P x y z = (dist x y + dist y z + dist z x)/2 :=
  le_antisymm (charge_upper P x y z) (charge_strip P x y z)

theorem diagonal_price (x y z : S) :
    P.price (Raw.diagonal (Fin 3) ℂ (Fin 2)) ![x,y,z] =
      (dist x y + dist y z + dist z x)/2 := by
  refine le_antisymm ?_ ((charge_strip P x y z).trans
    (price_le_closure P ![x,y,z] (T:=excite) (U:=tripleBit) excite_closure))
  have hh : univ.image (![x,y,z] : Fin 3 → S) = {x,y,z} := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp
  rw [P.price_binaryDiagonal_eq,hh]
  exact P.diagonal_triangle_le_half_perimeter x y z

end TrianglePrices
