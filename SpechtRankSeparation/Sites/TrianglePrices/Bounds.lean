module
public import SpechtRankSeparation.Sites.TrianglePrices.Extract
public import OAI.LinearAlgebra.SpectralBooks.TensorGroupCompose
public import OAI.LinearAlgebra.SpectralBooks.Prices
public import OAI.LinearAlgebra.SpectralBooks.CopyLabelOneShot
public import OAI.LinearAlgebra.SpectralBooks.TriangleSemiperimeter

@[expose] public section

/-! Price comparisons and the two elementary bounds for the excitation. -/
noncomputable section
open Finset Real Polynomial
open scoped Classical
namespace TrianglePrices
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

variable {S I : Type} [MetricSpace S] [Fintype I] [Nonempty I]
    (P : SpectralPlacementPrices ℂ S) (p : I → S)

theorem common_price :
    (∀ T : Raw.{0} I ℂ, P.price T p = 0) ∨
    ∃ (φ : normalizedSpectrum ((· ≤ ·) : TensorClass.{0} I ℂ → _ → Prop)) (c : ℝ),
      0 < c ∧ ∀ T : Raw.{0} I ℂ, P.price T p = rawLogPrice φ c T := by
  rcases P.zero_or_common_group_price p with h | ⟨φ,c,hc,h⟩
  · exact Or.inl fun T => h T id
  right
  refine ⟨φ,c,hc,fun T => ?_⟩
  have he := h T id
  simp only [rawLogPrice, ofRaw_eq_iff.mpr T.group_id_equivalent] at he
  exact he

theorem price_le {T U : Raw.{0} I ℂ} (h : T.Restricts U) :
    P.price T p ≤ P.price U p := by
  rcases common_price P p with hz | ⟨φ,c,hc,he⟩
  · rw [hz,hz]
  rw [he,he]
  exact rawLogPrice_mono φ hc.le h

theorem price_le_closure {T U : Raw.{0} I ℂ}
    (h : T.coeff ∈ affineZariskiClosure {Y | Crossing.IsRestriction Y U.coeff}) :
    P.price T p ≤ P.price U p := by
  rcases common_price P p with hz | ⟨φ,c,hc,he⟩
  · rw [hz,hz]
  rw [he,he]
  exact rawLogPrice_le_of_restrictionClosure φ c hc.le h

theorem price_product {T U : Raw.{0} I ℂ} (hT : T.coeff ≠ 0) (hU : U.coeff ≠ 0) :
    P.price (T.mul U) p = P.price T p + P.price U p := by
  rcases common_price P p with hz | ⟨φ,c,hc,he⟩
  · rw [hz,hz,hz,add_zero]
  rw [he,he,he]
  exact rawLogPrice_mul φ c T U hT hU

abbrev pairWire := (Raw.diagonal (Fin 2) ℂ Bit).group (![0,2] : Fin 2 → Fin 3)

theorem wire_restricts : pairWire.Restricts excite := by
  let complement : Bit → Bit := fun t => 1 - t
  let r := three (A:= fun i => pairWire.Leg i → excite.Leg i)
    (fun u => u ⟨0,rfl⟩) (fun _ => (0:Bit)) (fun u => complement (u ⟨1,rfl⟩))
  apply choose_rows pairWire excite r (fun _ _ => 1)
  intro z
  let a : Bit := (z 0) ⟨0,rfl⟩
  let b : Bit := (z 2) ⟨1,rfl⟩
  have hp : pairWire.coeff z = if b = a then 1 else 0 := by
    let f : Fin 2 → Bit := fun i => (z (![0,2] i)) ⟨i,rfl⟩
    change (Raw.diagonal (Fin 2) ℂ Bit).coeff f = _
    rw [Raw.diagonal_coeff_at 0]
    congr! 1
    exact ⟨fun h => h 1,fun h i => by fin_cases i; rfl; exact h⟩
  rw [hp,prod_const_one,mul_one,excite_formula]
  change (if b=a then 1 else 0) =
    (hit a 1 * hit 0 0 + hit a 0 * hit 0 1) * hit (1-b) 0 + hit a 0 * hit 0 0 * hit (1-b) 1
  clear hp
  clear_value a b
  fin_cases a <;> fin_cases b <;> norm_num [hit]

def charge (x y z : S) := P.price excite ![x,y,z]

theorem charge_lower (x y z : S) : dist x z ≤ charge P x y z := by
  have h := price_le P ![x,y,z] wire_restricts
  rw [show pairWire = (Raw.diagonal (Fin 2) ℂ Bit).group (![0,2] : Fin 2 → Fin 3) from rfl,
    ← P.group,P.wire] at h
  exact h

def borderMap (t : ℂ) (i : Fin 3) (x r : Bit) : ℂ :=
  if r = 0 then (if i=0 then t⁻¹ else 1) * (hit x 0 + t * hit x 1)
  else (if i=0 then -t⁻¹ else 1) * hit x 0

def borderPoly (z : Fin 3 → Bit) : ℂ[X] :=
  C (excite.coeff z) +
    X * C (hit (z 0) 1 * hit (z 1) 1 * hit (z 2) 0 +
           hit (z 0) 1 * hit (z 1) 0 * hit (z 2) 1 +
           hit (z 0) 0 * hit (z 1) 1 * hit (z 2) 1) +
    X^2 * C (hit (z 0) 1 * hit (z 1) 1 * hit (z 2) 1)

theorem excite_closure : excite.coeff ∈ affineZariskiClosure
    {X | Crossing.IsRestriction X tripleBit.coeff} := by
  have ht (t : ℂ) (ht : t ≠ 0) : (fun z => (borderPoly z).eval t) ∈
      {X | Crossing.IsRestriction X tripleBit.coeff} := by
    have hd : tripleBit.coeff = (Crossing.basisTensor (F:=ℂ) (fun i : Bit => fun _ : Fin 3 => i)) := by
      funext x
      simp only [tripleBit,Raw.diagonal,Crossing.basisTensor]
      congr! 2
    change Crossing.IsRestriction _ tripleBit.coeff
    rw [hd]
    apply (Crossing.restriction_basisTensor_iff _ _).mpr
    refine ⟨borderMap t, fun z => ?_⟩
    simp only [borderPoly,eval_add,eval_mul,eval_X,eval_pow,eval_C,
      Fin.sum_univ_two,Fin.prod_univ_three]
    have hform := excite_formula z
    change Crossing.basisTensor basis3 z = _ at hform
    rw [hform]
    norm_num [borderMap]
    field_simp
    ring
  have hh := polynomialCurve_zero_mem_affineZariskiClosure borderPoly ht
  simpa only [borderPoly,eval_add,eval_mul,eval_X,eval_pow,eval_C,zero_pow (by decide : 2 ≠ 0),
    zero_mul,add_zero] using hh

theorem charge_upper (x y z : S) :
    charge P x y z ≤ (dist x y + dist y z + dist z x)/2 := by
  apply (price_le_closure P ![x,y,z] (T:=excite) (U:=tripleBit) excite_closure).trans
  have hh : univ.image (![x,y,z] : Fin 3 → S) = {x,y,z} := by
    rw [show (univ : Finset (Fin 3)) = {0,1,2} by decide]
    simp
  rw [show tripleBit = Raw.diagonal (Fin 3) ℂ (Fin 2) from rfl,P.price_binaryDiagonal_eq,hh]
  exact P.diagonal_triangle_le_half_perimeter x y z

end TrianglePrices
