module
public import SpechtRankSeparation.Sites.Balance
public import SpechtRankSeparation.DirectSum
public import OAI.LinearAlgebra.SpectralBooks.SpectralSpace
public import OAI.LinearAlgebra.SpectralBooks.PriceOrdinary
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Diagonal
public import OAI.LinearAlgebra.SpectralBooks.SiteTensor.Nonzero

@[expose] public section

/-! Three-party arrays as placed tensors. -/
noncomputable section
open Finset Real
open scoped Classical
namespace SpechtRankSeparation.Sites
open OAI.LinearAlgebra.SpectralBooks
open SiteTensor

abbrev three {A : Fin 3 → Sort _} (x : A 0) (y : A 1) (z : A 2) :
    (i : Fin 3) → A i
  | 0 => x
  | 1 => y
  | 2 => z

abbrev legs (I J K : Type) : Fin 3 → Type := three (A:=fun _ => Type) I J K

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
  [Fintype L] [Fintype M] [Fintype N]

abbrev raw (f : I → J → K → ℂ) : Raw.{0} (Fin 3) ℂ where
  Leg := legs I J K
  finiteLeg := three (inferInstanceAs (Fintype I)) (inferInstanceAs (Fintype J)) (inferInstanceAs (Fintype K))
  coeff p := f (p 0) (p 1) (p 2)

def asTriple (T : Raw.{0} (Fin 3) ℂ) :
    (∀ i, T.Leg i) ≃ T.Leg 0 × T.Leg 1 × T.Leg 2 where
  toFun p := (p 0, p 1, p 2)
  invFun p := three p.1 p.2.1 p.2.2
  left_inv p := by funext i; fin_cases i <;> rfl
  right_inv p := rfl

theorem raw_zero (I J K : Type) [Fintype I] [Fintype J] [Fintype K] :
    ofRaw (raw (fun (_ : I) (_ : J) (_ : K) => 0)) = 0 :=
  (ofRaw_eq_zero_iff _).mpr rfl

theorem raw_diagonal (I : Type) [Fintype I] :
    ofRaw (raw (fun x y z : I => if x=y ∧ y=z then 1 else 0)) = Fintype.card I := by
  rw [← ofRaw_diagonal_eq_natCast (Fin 3) ℂ I]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent (three (Equiv.refl I) (Equiv.refl I) (Equiv.refl I))
  intro x
  change (if x 0 = x 1 ∧ x 1 = x 2 then (1:ℂ) else 0) = _
  simp only [Raw.diagonal]
  rw [sum_eq_single (x 0)]
  · congr! 1
    constructor
    · rintro ⟨h₁,h₂⟩
      funext i
      fin_cases i
      · rfl
      · exact h₁.symm
      · exact (h₁.trans h₂).symm
    · intro h
      have h₁ : (x 1 : I) = x 0 := congrFun h 1
      have h₂ : (x 2 : I) = x 0 := congrFun h 2
      exact ⟨h₁.symm,h₁.trans h₂.symm⟩
  · intro i _ hi
    apply ite_eq_right
    intro he
    exact hi (congrFun he 0).symm
  · simp

theorem raw_product (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    ofRaw (raw (fun (i : I × L) (j : J × M) (k : K × N) =>
      f i.1 j.1 k.1 * g i.2 j.2 k.2)) = ofRaw (raw f) * ofRaw (raw g) := by
  rw [← ofRaw_mul]
  apply ofRaw_eq_iff.mpr
  exact Raw.reindex_equivalent
    (three (Equiv.refl (I × L)) (Equiv.refl (J × M)) (Equiv.refl (K × N))) (fun _ => rfl)

theorem raw_add (f g : I → J → K → ℂ) :
    ofRaw (raw (fun i j k => f i j k + g i j k)) ≤ ofRaw (raw f) + ofRaw (raw g) := by
  rw [← ofRaw_add]
  let : ∀ i, Fintype ((raw f).Leg i) := (raw f).finiteLeg
  exact ofRaw_le_iff.mpr (ordinary_add_restricts (raw f).coeff (raw g).coeff)

local instance (priority := high) : DecidableEq (Fin 3) := fun a b => Classical.propDecidable (a=b)

theorem sum_three (T : Raw.{0} (Fin 3) ℂ) (g : (∀ i, T.Leg i) → ℂ) :
    (∑ p, g p) = ∑ i : T.Leg 0, ∑ j : T.Leg 1, ∑ k : T.Leg 2, g (three i j k) := by
  rw [← (asTriple T).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

theorem raw_map (f : I → J → K → ℂ) (x : L → I → ℂ) (y : M → J → ℂ) (z : N → K → ℂ) :
    ofRaw (raw (fun a b c => ∑ i, ∑ j, ∑ k, x a i * y b j * z c k * f i j k)) ≤
      ofRaw (raw f) := by
  apply ofRaw_le_iff.mpr
  refine ⟨three x y z, fun p => ?_⟩
  refine Eq.trans ?_ (sum_three (raw f) _).symm
  simp only [Fin.prod_univ_three]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  exact mul_comm _ _

abbrev Character3 := normalizedSpectrum
  (fun a b : TensorClass.{0} (Fin 3) ℂ => a ≤ b)

def fromCharacter (φ : Character3) : Point where
  val f := φ.val (ofRaw (raw f))
  nonneg _ := (φ.val _).property
  zero I J K := by intro _ _ _; rw [raw_zero,φ.property.1]; rfl
  diagonal I := by
    intro _
    rw [raw_diagonal]
    exact_mod_cast map_natCast (normalizedSpectrum.toRingHom φ) (Fintype.card I)
  tensor f g := by rw [raw_product,φ.property.2.2.2.1]; rfl
  add f g := by
    have hh := φ.property.2.2.2.2 _ _ (raw_add f g)
    rw [φ.property.2.2.1] at hh
    exact hh
  map f x y z := φ.property.2.2.2.2 _ _ (raw_map f x y z)

open SpechtRankExponents.Duality

theorem raw_block (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    ofRaw (raw (blockSum f g)) = ofRaw (raw f) + ofRaw (raw g) := by
  rw [← ofRaw_add]
  apply ofRaw_eq_iff.mpr
  apply Raw.reindex_equivalent
    (three (Equiv.refl (I ⊕ L)) (Equiv.refl (J ⊕ M)) (Equiv.refl (K ⊕ N)))
  let : ∀ i, Fintype ((raw f).Leg i) := (raw f).finiteLeg
  let : ∀ i, Fintype ((raw g).Leg i) := (raw g).finiteLeg
  have hh (x : ∀ i, (raw f).Leg i ⊕ (raw g).Leg i) :
      blockSum f g (x 0) (x 1) (x 2) = sumCoeff (raw f).coeff (raw g).coeff x := by
    by_cases hl : ∃ p : ∀ i, (raw f).Leg i, (fun i => Sum.inl (p i)) = x
    · obtain ⟨p,rfl⟩ := hl
      rw [sumCoeff_inl]
      rfl
    by_cases hr : ∃ p : ∀ i, (raw g).Leg i, (fun i => Sum.inr (p i)) = x
    · obtain ⟨p,rfl⟩ := hr
      rw [sumCoeff_inr]
      rfl
    push Not at hl hr
    rw [sumCoeff_mixed _ _ _ hl hr]
    match hx : x 0, hy : x 1, hz : x 2 with
    | .inl i, .inl j, .inl k =>
      exfalso
      apply hl (three i j k)
      funext r
      fin_cases r <;> first | exact hx.symm | exact hy.symm | exact hz.symm
    | .inr l, .inr m, .inr n =>
      exfalso
      apply hr (three l m n)
      funext r
      fin_cases r <;> first | exact hx.symm | exact hy.symm | exact hz.symm
    | .inl _, .inl _, .inr _ => rfl
    | .inl _, .inr _, .inl _ => rfl
    | .inl _, .inr _, .inr _ => rfl
    | .inr _, .inl _, .inl _ => rfl
    | .inr _, .inl _, .inr _ => rfl
    | .inr _, .inr _, .inl _ => rfl
  intro p
  exact hh (fun i => three (A:=fun i => (raw (blockSum f g)).Leg i ≃
    (raw f).Leg i ⊕ (raw g).Leg i)
    (Equiv.refl (I ⊕ L)) (Equiv.refl (J ⊕ M)) (Equiv.refl (K ⊕ N)) i (p i))

theorem fromCharacter_directSum (φ : Character3) : (fromCharacter φ).DirectSum := by
  intro I J K L M N _ _ _ _ _ _ f g
  simp only [fromCharacter, raw_block, φ.property.2.2.1, NNReal.coe_add]

end SpechtRankSeparation.Sites
