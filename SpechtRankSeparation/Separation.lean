module
public import SpechtRankSeparation.SpectralWeights
public import SpechtRankSeparation.BlockFourier

/-! Finite separation of a shared leg, in arbitrary rectangular coordinates.
The second and third input labels partition their respective coordinate spaces.
The first leg acquires a copy of that label in the limit. -/
@[expose] public section
noncomputable section
open Finset Polynomial
open scoped Classical
namespace SpechtRankSeparation.Fourier

variable {m : ℕ} {I J K : Type}

def direct (m : ℕ) (Y : I → J → K → ℂ)
    (a : Copy m × I) (b : Copy m × J) (c : Copy m × K) : ℂ :=
  if a.1 = b.1 ∧ b.1 = c.1 then Y a.2 b.2 c.2 else 0

def separated (B : J → Fin m) (D : K → Fin m) (Y : I → J → K → ℂ)
    (a : Fin m × I) (b : Fin m × J) (c : Fin m × K) : ℂ :=
  if a.1 = B b.2 ∧ B b.2 = D c.2 ∧ b.1 = c.1 then Y a.2 b.2 c.2 else 0

theorem separation_coeff (g i j x y : Fin m) (v : ℂ) (hv : i ≠ j → v = 0) :
    Order.lower (wA g + wB i x + wC j y)
      (v * filterCoeff (phaseA g) (phaseB i x) (phaseC j y))
      (if g = i ∧ i = j ∧ x = y then v else 0) := by
  by_cases h : i = j
  · subst j
    have hf : Lead (g = i ∧ x = y) (wA g + wB i x + wC i y)
        (filterCoeff (phaseA g) (phaseB i x) (phaseC i y)) := by
      simpa using local_lead g i i x y (P := True) (c := 1) (by simp) (by simp)
    simpa [mul_ite] using Order.lower_scale (Order.lower_lead hf) v
  · simp [hv h,Order.lower]

/-- The three local scalars act on the copy index and keep the old coordinate. -/
theorem direct_map [Fintype I] [Fintype J] [Fintype K] (Y : I → J → K → ℂ)
    (i : I) (j : J) (k : K) (a b c : Copy m → ℂ) :
    (∑ u, ∑ v, ∑ w, (if i = u.2 then a u.1 else 0) * (if j = v.2 then b v.1 else 0) *
      (if k = w.2 then c w.1 else 0) * direct m Y u v w) =
      Y i j k * filterCoeff a b c := by
  simp only [direct,Fintype.sum_prod_type,ite_and,mul_ite,ite_mul,mul_zero,zero_mul,
    sum_ite_irrel,sum_ite_eq,mem_univ,ite_true,sum_const_zero,filterCoeff,mul_sum]
  apply sum_congr rfl
  intro u _
  ring

/-- A polynomial whose nonzero evaluations are restrictions of 5m copies.
Its constant term has matching block labels on all three legs and an
additional diagonal of length m on the last two legs. -/
theorem finite_separation [Fintype I] [Fintype J] [Fintype K]
    (B : J → Fin m) (D : K → Fin m) (Y : I → J → K → ℂ)
    (hY : ∀ i j k, B j ≠ D k → Y i j k = 0) :
    ∃ p : (Fin m × I) → (Fin m × J) → (Fin m × K) → ℂ[X],
      (∀ a b c, (p a b c).eval 0 = separated B D Y a b c) ∧
      ∀ z : ℂ, z ≠ 0 →
        ∃ (A : (Fin m × I) → Copy m × I → ℂ)
          (U : (Fin m × J) → Copy m × J → ℂ)
          (V : (Fin m × K) → Copy m × K → ℂ),
          ∀ a b c, (p a b c).eval z =
            ∑ u, ∑ v, ∑ w, A a u * U b v * V c w * direct m Y u v w := by
  let coeff (a : Fin m × I) (b : Fin m × J) (c : Fin m × K) :=
    Y a.2 b.2 c.2 * filterCoeff (phaseA a.1) (phaseB (B b.2) b.1) (phaseC (D c.2) c.1)
  let wt (a : Fin m × I) (b : Fin m × J) (c : Fin m × K) :=
    wA a.1 + wB (B b.2) b.1 + wC (D c.2) c.1
  have h (a : Fin m × I) (b : Fin m × J) (c : Fin m × K) :
      Order.lower (wt a b c) (coeff a b c) (separated B D Y a b c) :=
    separation_coeff a.1 (B b.2) (D c.2) b.1 c.1 _ (hY a.2 b.2 c.2)
  refine ⟨fun a b c => Point.symbol (wt a b c) (coeff a b c),
    fun a b c => Point.symbol_zero (h a b c),?_⟩
  intro z hz
  let α (a : Fin m × I) (u : Copy m) := phaseA a.1 u * z ^ wA a.1
  let β (b : Fin m × J) (u : Copy m) := phaseB (B b.2) b.1 u * z ^ wB (B b.2) b.1
  let γ (c : Fin m × K) (u : Copy m) := phaseC (D c.2) c.1 u * z ^ wC (D c.2) c.1
  refine ⟨fun a u => if a.2 = u.2 then α a u.1 else 0,
    fun b v => if b.2 = v.2 then β b v.1 else 0,
    fun c w => if c.2 = w.2 then γ c w.1 else 0,?_⟩
  intro a b c
  rw [Point.symbol_eval (h a b c) z,direct_map Y a.2 b.2 c.2 (α a) (β b) (γ c)]
  simp only [coeff,wt,filterCoeff,zpow_add₀ hz,mul_sum,sum_mul]
  apply sum_congr rfl
  intro u _
  unfold α β γ
  ring

end SpechtRankSeparation.Fourier
