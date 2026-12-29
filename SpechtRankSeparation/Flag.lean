module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Pi
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! The Boolean lattice, harmonic functions and the numerical upper bound. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation

def d (N t : ℕ) : ℕ := N.choose t - (if t = 0 then 0 else N.choose (t-1))

def flagSum (N t J : ℕ) : ℕ := ∑ i ∈ range (J+1), N.choose (t+i)

variable {N t : ℕ}

theorem choose_le_twice_d (ht : 1 ≤ t) (hn : 3*t ≤ N) :
    N.choose t ≤ 2 * d N t := by
  have h := Nat.choose_succ_right_eq N (t-1)
  rw [Nat.sub_add_cancel ht] at h
  have h' : 2 * N.choose (t-1) ≤ N.choose t := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [h, mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold d
  simp only [show t ≠ 0 by omega, ↓reduceIte]
  omega

theorem d_pos (ht : 1 ≤ t) (hn : 3*t ≤ N) : 0 < d N t := by
  have := choose_le_twice_d ht hn
  have : 0 < N.choose t := Nat.choose_pos (by omega)
  omega

theorem flagSum_le (J : ℕ) (ht : 1 ≤ t) (hn : 3*t ≤ N) :
    (flagSum N t J : ℝ) ≤ 2 * (d N t : ℝ) * ((N:ℝ) / t)^J := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  induction J with
  | zero => simpa [flagSum] using (show (N.choose t : ℝ) ≤ 2 * d N t by
      exact_mod_cast choose_le_twice_d ht hn)
  | succ J ih =>
    have hlast : N.choose (t+J) ≤ flagSum N t J := by
      exact single_le_sum (f := fun i => N.choose (t+i)) (by intros; exact Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self J))
    have hnext : N.choose (t+J+1) * t ≤ flagSum N t J * (N-t) := by
      calc
        _ ≤ N.choose (t+J+1) * (t+J+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.choose_succ_right_eq N (t+J)
        _ ≤ _ := Nat.mul_le_mul hlast (by omega)
    have hstep : flagSum N t (J+1) * t ≤ flagSum N t J * N := by
      have heq : flagSum N t (J+1) = flagSum N t J + N.choose (t+J+1) := by
        simp [flagSum, sum_range_succ, Nat.add_assoc]
      rw [heq, add_mul]
      rw [Nat.mul_sub_left_distrib] at hnext
      have hle := Nat.mul_le_mul_left (flagSum N t J) (show t ≤ N by omega)
      omega
    calc
      _ ≤ (flagSum N t J : ℝ) * (N / (t:ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ ht']
        exact_mod_cast hstep
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by positivity)

/-- Completion and deletion are defined in all degrees at once. -/
def down {α : Type} [Fintype α] [DecidableEq α] (x : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ i ∈ sᶜ, x (insert i s)

def up {α : Type} [DecidableEq α] (x : Finset α → ℂ) (s : Finset α) : ℂ :=
  ∑ i ∈ s, x (s.erase i)

def Harmonic (N t : ℕ) : Submodule ℂ (Finset (Fin N) → ℂ) where
  carrier := {x | (∀ s, s.card ≠ t → x s = 0) ∧ down x = 0}
  zero_mem' := by simp [down, funext_iff]
  add_mem' := by
    rintro x y ⟨hx,h⟩ ⟨hy,k⟩
    constructor
    · exact fun s hs => by simp [hx s hs, hy s hs]
    · funext s
      simp only [down, Pi.add_apply, sum_add_distrib]
      change down x s + down y s = _
      rw [h,k]; simp
  smul_mem' := by
    rintro a x ⟨hx,h⟩
    constructor
    · exact fun s hs => by simp [hx s hs]
    · funext s
      simp only [down, Pi.smul_apply, smul_eq_mul, ← mul_sum]
      change a * down x s = _
      rw [h]; simp

/-- The ordered slots are Z, A, B and C. -/
def F (N t j : ℕ) (x y z : Harmonic N t) : ℂ :=
  ∑ Z ∈ univ.powersetCard (t-2*j),
    ∑ A ∈ Zᶜ.powersetCard j,
      ∑ B ∈ (Z ∪ A)ᶜ.powersetCard j,
        ∑ C ∈ (Z ∪ A ∪ B)ᶜ.powersetCard j,
          x.val (Z ∪ A ∪ B) * y.val (Z ∪ B ∪ C) * z.val (Z ∪ C ∪ A)

def T (N t J : ℕ) (c : ℕ → ℂ) (x y z : Harmonic N t) : ℂ :=
  ∑ j ∈ range (J+1), c j * F N t j x y z

def ThreeInjective (u : Harmonic N t → Harmonic N t → Harmonic N t → ℂ) : Prop :=
  Function.Injective u ∧ Function.Injective (fun y x z => u x y z) ∧
    Function.Injective (fun z x y => u x y z)

/-- The first flattening, as a linear map. -/
def firstLeg (N t J : ℕ) (c : ℕ → ℂ) :
    Harmonic N t →ₗ[ℂ] (Harmonic N t → Harmonic N t → ℂ) where
  toFun := T N t J c
  map_add' x y := by
    funext v w
    simp only [T, F, Submodule.coe_add, Pi.add_apply, add_mul, sum_add_distrib, mul_add]
  map_smul' a x := by
    funext v w
    simp only [T, F, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      mul_assoc, ← mul_sum]
    simp only [mul_sum, mul_left_comm a]

/-- Linear equivalences which act on coefficients by permuting the ground set. -/
def Permutes (g : Harmonic N t ≃ₗ[ℂ] Harmonic N t) : Prop :=
  ∃ σ : Equiv.Perm (Fin N), ∀ x : Harmonic N t, ∀ s : Finset (Fin N),
    (g x).val (s.map σ.toEmbedding) = x.val s

/-- Inputs from Young's rule and the invariant flag theorem.
The orbit-span condition is irreducibility in the harmonic model. -/
structure FlagInput (N t J : ℕ) (c : ℕ → ℂ) : Prop where
  irreducible : ∀ x : Harmonic N t, x ≠ 0 →
    Submodule.span ℂ {y | ∃ g : Harmonic N t ≃ₗ[ℂ] Harmonic N t, Permutes g ∧ g x = y} = ⊤
  nonzero : T N t J c ≠ 0
  invariant : ∀ g : Harmonic N t ≃ₗ[ℂ] Harmonic N t, Permutes g →
    ∀ x y z, T N t J c (g x) (g y) (g z) = T N t J c x y z
  cyclic : ∀ x y z, T N t J c x y z = T N t J c y z x

theorem threeInjective {J : ℕ} {c : ℕ → ℂ} (hf : FlagInput N t J c) :
    ThreeInjective (T N t J c) := by
  have inj : Function.Injective (T N t J c) := by
    change Function.Injective (firstLeg N t J c)
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    by_contra h
    have hspan : ⊤ ≤ (firstLeg N t J c).ker := by
      rw [← hf.irreducible x h]
      apply Submodule.span_le.mpr
      rintro _ ⟨g,hg,rfl⟩
      change T N t J c (g x) = 0
      change T N t J c x = 0 at hx
      funext y z
      obtain ⟨u,rfl⟩ := g.surjective y
      obtain ⟨v,rfl⟩ := g.surjective z
      rw [hf.invariant g hg, hx]
      rfl
    exact hf.nonzero (funext fun z => show z ∈ (firstLeg N t J c).ker from
      hspan (Submodule.mem_top : z ∈ (⊤ : Submodule ℂ _)))
  refine ⟨inj, ?_, ?_⟩
  · intro y y' h
    apply inj
    funext z x
    rw [← hf.cyclic x y z, ← hf.cyclic x y' z]
    exact congrFun (congrFun h x) z
  · intro z z' h
    apply inj
    funext x y
    rw [hf.cyclic z x y, hf.cyclic z' x y]
    exact congrFun (congrFun h x) y

end SpechtRankSeparation
