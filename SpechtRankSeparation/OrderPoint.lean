module
public import SpechtRankSeparation.OrderLocal

/-! Two further monotonicity laws for the same spectral point. The outer
copy sum permits a different choice of input vectors in each summand. -/
@[expose] public section
noncomputable section
open Finset Real
namespace SpechtRankSeparation.Order

variable {n r m d k : ℕ} {A E I : Type}

/-- Each monomial with a nonzero coefficient has nonnegative exponent.
The contributions of exponent zero, summed over the copies, give u. -/
def stackLimit [Fintype I] (t : Array3 E) (u : Array3 A)
    (X Y Z : I → A → Map E) : Prop :=
  ∃ f : I → Array3 A, (∀ i x y z,
    lower ((X i x).wt+(Y i y).wt+(Z i z).wt)
      (t (X i x).val (Y i y).val (Z i z).val) (f i x y z)) ∧
    ∀ x y z, ∑ i, f i x y z = u x y z

structure Point (R : Entry → ℝ) extends MatrixPoint R where
  many : ∀ (e : Entry) (A I : Type) [Fintype A] [Fintype I]
    (u : Array3 A) (X Y Z : I → A → Map (Harmonic e.N e.t)),
    stackLimit (T e.N e.t e.J e.c) u X Y Z → val u ≤ Fintype.card I * R e
  array : ∀ {A B I : Type} [Fintype A] [Fintype B] [Fintype I] (t : Array3 A)
    (u : Array3 B) (X Y Z : B → Wire A I),
    Weighted t u X Y Z → val u ≤ Fintype.card I * val t

def Stem (n r : ℕ) (I : Type) [Fintype I] (u : Array3 A) : Prop :=
  ∃ X Y Z : I → A → Map (Harmonic n (2*r)),
    (∀ i, ∀ j < r, ∀ x y z, F n (2*r) j (X i x).val (Y i y).val (Z i z).val = 0) ∧
    stackLimit (F n (2*r) r) u X Y Z

variable [Fintype I] {u : Array3 A}

theorem Stem.pad {J : ℕ} (h : Stem n r I u) (hj : r ≤ J) :
    Stem (n+6*(J-r)) J I u := by
  obtain ⟨X,Y,Z,h₀,f,hf,h⟩ := h
  choose U V W hu hv using fun i => Active.pad_restriction (fun a => (X i a).val)
    (fun a => (Y i a).val) (fun a => (Z i a).val) (h₀ i) rfl hj
  refine ⟨fun i x => ⟨U i x,(X i x).wt⟩,fun i y => ⟨V i y,(Y i y).wt⟩,
    fun i z => ⟨W i z,(Z i z).wt⟩,hu,f,?_,h⟩
  intro i x y z
  dsimp only
  rw [hv]
  exact hf _ _ _ _

variable {R : Entry → ℝ}

theorem Stem.with_residual [Fintype A] (e : Entry) (hf : e.Fits n)
    (h : Stem n e.J I u) (φ : Point R) :
    ∃ k, (e.N-n).choose (e.t-2*e.J) ≤ 25*k ∧
      (k:ℝ)*φ.val u ≤ Fintype.card I * R e := by
  let m := e.N-n
  let r := e.t-2*e.J
  let σ : Fin e.N ≃ Fin n ⊕ Fin m :=
    (finCongr (show e.N = n+m by unfold m; have := hf.1; omega)).trans finSumFinEquiv.symm
  have ht : e.t = 2*e.J+r := (Nat.add_sub_of_le e.hj).symm
  obtain ⟨k,g,U,V,hk,hinj,hdiag,htri⟩ := Pivot.triangular hf.2
  obtain ⟨X,Y,Z,hzero,f,hl,hs⟩ := h
  let X' := fun i (x : Fin k × A) => Map.mk
    ((e.c e.J)⁻¹ • Split.join σ ht (X i x.2).val (U x.1)) ((X i x.2).wt - g x.1)
  let Y' := fun i (x : Fin k × A) => Map.mk
    (Split.join σ ht (Y i x.2).val (V x.1)) ((Y i x.2).wt + 2*g x.1)
  let Z' := fun i (x : Fin k × A) => Map.mk
    (Split.join σ ht (Z i x.2).val (U x.1)) ((Z i x.2).wt - g x.1)
  refine ⟨k,hk,?_⟩
  rw [← Fintype.card_fin k,← φ.copies]
  apply φ.many e _ _ _ X' Y' Z'
  refine ⟨fun i => multi (Fin k) (f i),?_,?_⟩
  · intro i x y z
    have hp := lower_lead (pivot_lead hinj hdiag htri x.1 y.1 z.1)
    have hh := lower_mul (hl i x.2 y.2 z.2) hp
    have he : multi (Fin k) (f i) x y z =
        f i x.2 y.2 z.2 * (if x.1=y.1 ∧ y.1=z.1 then 1 else 0) := by
      simp only [multi]; split <;> simp
    have hscale {x y z : Harmonic e.N e.t} :
        T e.N e.t e.J e.c ((e.c e.J)⁻¹ • x) y z =
        (e.c e.J)⁻¹ * T e.N e.t e.J e.c x y z := by
      have he := map_smul (firstLeg e.N e.t e.J e.c) (e.c e.J)⁻¹ x
      exact congrFun (congrFun he y) z
    dsimp only [X',Y',Z']
    rw [he,hscale,Split.join_T σ ht _ _ _ _ _ _ _ (fun j hj => hzero i j hj x.2 y.2 z.2)]
    convert hh using 1
    · ring
    · have := e.top
      field_simp
      rfl
  intro x y z
  by_cases h : x.1=y.1 ∧ y.1=z.1 <;> simp [multi,h,hs]

end SpechtRankSeparation.Order
