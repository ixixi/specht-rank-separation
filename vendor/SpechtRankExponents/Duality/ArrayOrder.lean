module

public import SpechtRankExponents.Duality.Order
public import SpechtRankExponents.Duality.RectSemiring
public import Mathlib.LinearAlgebra.Matrix.Rank

/-! The tensor restriction order satisfies the hypotheses of the
semiring argument. Its bounds by diagonals are genuine decompositions
of the given entries over the same field. -/
@[expose] public section
noncomputable section
open scoped Classical
open Finset
namespace SpechtRankExponents.Duality

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]

theorem restrict_diag (f : I → J → K → ℂ) (L : Type) [Fintype L] :
    restrict (ofArray f) (ofArray (diag L)) ↔
    ∃ (a : L → I → ℂ) (b : L → J → ℂ) (c : L → K → ℂ),
      ∀ i j k, f i j k = ∑ l, a l i * b l j * c l k := by
  rw [restrict_iff]
  constructor
  · rintro ⟨x,y,z,h⟩
    refine ⟨fun l i => x i l,fun l j => y j l,fun l k => z k l,fun i j k => ?_⟩
    simpa [diag,ite_and,mul_ite] using h i j k
  · rintro ⟨a,b,c,h⟩
    refine ⟨fun i l => a l i,fun j l => b l j,fun k l => c l k,fun i j k => ?_⟩
    simpa [diag,ite_and,mul_ite] using h i j k

theorem restrict_nat (f : I → J → K → ℂ) (m : ℕ) :
    restrict (ofArray f) m ↔
    ∃ (a : Fin m → I → ℂ) (b : Fin m → J → ℂ) (c : Fin m → K → ℂ),
      ∀ i j k, f i j k = ∑ l, a l i * b l j * c l k := by
  rw [← diag_fin m,restrict_diag]

/-- Restrict along the repeated second and third coordinate. The resulting
identity matrix factors through the indexing set of the source diagonal. -/
theorem restrict_faithful {m n : ℕ} (h : restrict m n) : m ≤ n := by
  rw [← diag_fin m,restrict_nat] at h
  obtain ⟨a,b,c,he⟩ := h
  let U : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i l => a l i
  let V : Matrix (Fin n) (Fin m) ℂ := Matrix.of fun l j => b l j * c l j
  have hM : (1 : Matrix (Fin m) (Fin m) ℂ) = U * V := by
    ext i j
    simpa [diag,Matrix.one_apply,U,V,Matrix.mul_apply,mul_assoc] using he i j j
  have hr := (Matrix.rank_mul_le_left U V).trans U.rank_le_card_width
  rwa [← hM,Matrix.rank_one,Fintype.card_fin,Fintype.card_fin] at hr

theorem restrict_upper (a : S) : ∃ n : ℕ, restrict a n := by
  obtain ⟨I,J,K,iI,iJ,iK,f,rfl⟩ := ofArray_surjective a
  refine ⟨Fintype.card (I × J × K),?_⟩
  rw [← ofArray_diag]
  apply (restrict_diag _ (I × J × K)).mpr
  refine ⟨fun t i => if t.1 = i then f i t.2.1 t.2.2 else 0,
    fun t j => if t.2.1 = j then 1 else 0,fun t k => if t.2.2 = k then 1 else 0,?_⟩
  intro i j k
  simp [Fintype.sum_prod_type,mul_ite]

theorem restrict_nonneg (a : S) : restrict 0 a := by
  obtain ⟨I,J,K,iI,iJ,iK,f,rfl⟩ := ofArray_surjective a
  change Rect.sub zeroRect (Rect.array f)
  exact ⟨0,0,0,fun i : Empty => nomatch i⟩

theorem ofArray_zero (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
    ofArray (fun (_ : I) (_ : J) (_ : K) => (0 : ℂ)) = 0 := by
  apply restrict_antisymm _ (restrict_nonneg _)
  change restrict _ ((0:ℕ) : S)
  rw [restrict_nat]
  exact ⟨0,0,0,by simp⟩

theorem restrict_lower {a : S} (ha : a ≠ 0) : restrict 1 a := by
  obtain ⟨I,J,K,iI,iJ,iK,f,rfl⟩ := ofArray_surjective a
  have hex : ∃ i j k, f i j k ≠ 0 := by
    by_contra! h
    exact ha (by rw [show f = fun _ _ _ => 0 from funext fun i => funext fun j => funext (h i j)]
                 exact ofArray_zero I J K)
  obtain ⟨i,j,k,h⟩ := hex
  change restrict (ofArray (fun (_ _ _ : PUnit.{1}) => (1:ℂ))) _
  rw [restrict_iff]
  refine ⟨fun _ l => if l=i then (f i j k)⁻¹ else 0,
    fun _ m => if m=j then 1 else 0,fun _ n => if n=k then 1 else 0,?_⟩
  intro u v w
  simp [ite_mul,mul_ite,h]

theorem restrict_good : Good restrict where
  refl := restrict_refl
  trans := restrict_trans
  add h c := restrict_add h (restrict_refl c)
  mul h c := restrict_mul h (restrict_refl c)
  nonneg := restrict_nonneg
  lower := restrict_lower
  upper := restrict_upper
  faithful := restrict_faithful

end SpechtRankExponents.Duality
