module

public import SpechtRankExponents.Duality.ArrayOrder
public import SpechtRankExponents.Duality.Attainment

/-! Turn the character of the quotient semiring back into a point on
finite arrays, and read the power condition in coordinates. -/
@[expose] public section
noncomputable section
open SpechtRankSeparation Finset
open scoped Classical
namespace SpechtRankExponents.Duality

variable {I J K L M N : Type} [Fintype I] [Fintype J] [Fintype K]
    [Fintype L] [Fintype M] [Fintype N]

def foldMap (i : I) : I ⊕ I → ℂ
  | .inl j => if j=i then 1 else 0
  | .inr j => if j=i then 1 else 0

theorem restrict_sum (f g : I → J → K → ℂ) :
    restrict (ofArray (fun i j k => f i j k + g i j k)) (ofArray f + ofArray g) := by
  rw [← ofArray_add,restrict_iff]
  refine ⟨foldMap,foldMap,foldMap,?_⟩
  intro i j k
  simp [Fintype.sum_sum_type,blockSum,foldMap,ite_mul,mul_ite]

/-- Every monotone character gives a normalized spectral point. -/
def asPoint (F : S →+* ℝ) (h : ∀ a b, restrict a b → F a ≤ F b) : Point where
  val f := F (ofArray f)
  nonneg f := by simpa using h 0 _ (restrict_nonneg (ofArray f))
  zero I J K := by intro _ _ _; rw [ofArray_zero,map_zero]
  diagonal I := by intro _; rw [ofArray_diag,map_natCast]
  tensor f g := by rw [ofArray_mul,map_mul]
  add f g := by simpa only [map_add] using h _ _ (restrict_sum f g)
  map f x y z := h _ _ ((restrict_iff _ _).mpr ⟨x,y,z,fun _ _ _ => rfl⟩)

theorem asPoint_add (F : S →+* ℝ) (h : ∀ a b, restrict a b → F a ≤ F b)
    (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    (asPoint F h).val (blockSum f g) = (asPoint F h).val f + (asPoint F h).val g :=
  map_add F (ofArray f) (ofArray g)

def powerArray (X : I → J → K → ℂ) (n : ℕ) :
    (Fin n → I) → (Fin n → J) → (Fin n → K) → ℂ :=
  fun x y z => ∏ k, X (x k) (y k) (z k)

theorem ofArray_power (X : I → J → K → ℂ) (n : ℕ) :
    ofArray (powerArray X n) = (ofArray X)^n := by
  induction n with
  | zero =>
    rw [pow_zero]
    refine toS_reindex (A:=Rect.array (powerArray X 0)) (B:=oneRect)
      (Equiv.ofUnique (Fin 0 → I) PUnit.{1})
      (Equiv.ofUnique (Fin 0 → J) PUnit.{1})
      (Equiv.ofUnique (Fin 0 → K) PUnit.{1}) ?_
    intro i j k
    simp [powerArray,oneRect,Rect.array]
  | succ n ih =>
    rw [pow_succ',← ih]
    symm
    refine toS_reindex (A:=(Rect.array X).prod (Rect.array (powerArray X n)))
      (B:=Rect.array (powerArray X (n+1))) (Fin.consEquiv (fun _ : Fin (n+1) => I))
      (Fin.consEquiv (fun _ : Fin (n+1) => J)) (Fin.consEquiv (fun _ : Fin (n+1) => K)) ?_
    intro i j k
    simp [Rect.prod,Rect.array,powerArray,Fin.prod_univ_succ,Fin.consEquiv_apply]

/-- A common lower bound on all roots of the ordinary power ranks is
attained or exceeded by a single character on all finite arrays. -/
theorem character_of_power_bound (X : I → J → K → ℂ) {R : ℝ} (hr : 1 ≤ R)
    (H : ∀ n r : ℕ, 0 < n → ∀ (a : Fin r → (Fin n → I) → ℂ)
      (b : Fin r → (Fin n → J) → ℂ) (c : Fin r → (Fin n → K) → ℂ),
      (∀ x y z, ∏ k, X (x k) (y k) (z k) = ∑ i, a i x * b i y * c i z) → R^n ≤ (r:ℝ)) :
    ∃ F : S →+* ℝ, (∀ a b, restrict a b → F a ≤ F b) ∧ R ≤ F (ofArray X) := by
  apply restrict_good.attain hr
  intro n r hn hu
  rw [← ofArray_power,restrict_nat] at hu
  obtain ⟨a,b,c,he⟩ := hu
  exact H n r hn a b c he

/-- Coordinate version, directly usable with a matrix multiplication
rank bound. No decomposition outside the chosen field is required. -/
theorem point_of_power_bound (X : I → I → I → ℂ) {R : ℝ} (hr : 1 ≤ R)
    (H : ∀ n r : ℕ, 0 < n → ∀ (a b c : Fin r → (Fin n → I) → ℂ),
      (∀ x y z, ∏ k, X (x k) (y k) (z k) = ∑ i, a i x * b i y * c i z) → R^n ≤ (r:ℝ)) :
    ∃ φ : Point, R ≤ φ.val X := by
  obtain ⟨F,h,hF⟩ := character_of_power_bound X hr H
  exact ⟨asPoint F h,hF⟩

end SpechtRankExponents.Duality
