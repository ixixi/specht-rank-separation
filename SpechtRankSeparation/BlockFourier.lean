module

public import SpechtRankSeparation.BlockMinor
public import Mathlib.RingTheory.RootsOfUnity.Complex

/-! A finite Fourier filter for a pair of shared labels. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Fourier

variable {m : ℕ}
abbrev Copy (m : ℕ) := Fin (5*m)
def root (m : ℕ) := Complex.exp (2 * Real.pi * Complex.I / ↑(5*m:ℕ))

def phaseA (g : Fin m) (u : Copy m) := (root m ^ (2*g.val)) ^ u.val / ↑(5*m:ℕ)
def phaseB (i x : Fin m) (u : Copy m) := (root m ^ (x.val + m - i.val)) ^ u.val
def phaseC (j y : Fin m) (u : Copy m) := (root m ^ (4*m - y.val - j.val)) ^ u.val

def wA (g : Fin m) : ℤ := (g.val:ℤ)^2
def wB (i x : Fin m) : ℤ := i.val * (x.val:ℤ) - (i.val:ℤ)^2
def wC (j y : Fin m) : ℤ := -(j.val:ℤ) * y.val

theorem orthogonal (hm : 0 < m) {k : ℕ} (hk : 0 < k) (hk' : k < 2*(5*m)) :
    (∑ u : Copy m, (root m ^ k) ^ u.val / ↑(5*m:ℕ)) =
      if k = 5*m then 1 else 0 := by
  have hp : 0 < 5*m := by omega
  have hz : IsPrimitiveRoot (root m) (5*m) := Complex.isPrimitiveRoot_exp _ hp.ne'
  rw [← sum_div, Fin.sum_univ_eq_sum_range (fun u => (root m ^ k) ^ u)]
  split
  · rename_i h
    rw [h,hz.pow_eq_one]
    simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one]
    exact div_self (by exact_mod_cast hp.ne')
  · rename_i h
    have hn : root m ^ k ≠ 1 := by
      intro he
      have hd := (hz.pow_eq_one_iff_dvd k).mp he
      have h₁ := Nat.le_of_dvd hk hd
      obtain ⟨a,rfl⟩ := hd
      have h₂ : a < 2 := Nat.lt_of_mul_lt_mul_left (show 5*m*a < 5*m*2 by linarith)
      interval_cases a <;> simp_all
    have he := geom_sum_mul (root m ^ k) (5*m)
    rw [← pow_mul, mul_comm k, pow_mul, hz.pow_eq_one, one_pow, sub_self] at he
    rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hn), zero_div]

theorem select (g i x y : Fin m) :
    filterCoeff (phaseA g) (phaseB i x) (phaseC i y) =
      if 2*g.val+x.val = 2*i.val+y.val then 1 else 0 := by
  let k := 2*g.val + ((x.val + m - i.val) + (4*m - y.val - i.val))
  have hk : 0 < k := by unfold k; omega
  have hk' : k < 2*(5*m) := by unfold k; omega
  have he : k = 5*m ↔ 2*g.val+x.val = 2*i.val+y.val := by unfold k; omega
  simp only [← he]
  rw [← orthogonal (by omega) hk hk']
  unfold filterCoeff
  refine sum_congr rfl fun u _ => ?_
  rw [phaseA,phaseB,phaseC, div_mul_eq_mul_div, ← mul_pow, ← mul_pow, ← pow_add, ← pow_add]

theorem local_lead (g i j x y : Fin m) {P : Prop} [Decidable P] {c : ℂ}
    (h₀ : i ≠ j → c = 0) (h₁ : g = i → i = j → c = if P then 1 else 0) :
    Lead (g = i ∧ i = j ∧ x = y ∧ P)
      (wA g + wB i x + wC j y) (filterCoeff (phaseA g) (phaseB i x) (phaseC j y) * c) := by
  constructor
  · rintro ⟨rfl,rfl,rfl,hP⟩
    rw [select,h₁ rfl rfl,ite_eq_left hP]
    simp [wA,wB,wC]
  · intro hn hle
    have hij : i = j := by
      by_contra hi
      simp [h₀ hi] at hn
    subst j
    rw [select] at hn
    split at hn
    · rename_i he
      have he' : 2*(g.val:ℤ) + x.val = 2*(i.val:ℤ) + y.val := by exact_mod_cast he
      have hw : wA g + wB i x + wC i y = ((g.val:ℤ) - i.val)^2 := by
        unfold wA wB wC
        linear_combination (i.val:ℤ) * he'
      rw [hw] at hle
      have hgi : g = i := by
        have hzero := (sq_nonneg ((g.val:ℤ) - i.val)).antisymm hle
        have hz := sq_eq_zero_iff.mp hzero.symm
        apply Fin.ext
        omega
      subst g
      have hxy : x = y := Fin.ext (by omega)
      exact ⟨rfl,rfl,hxy,by by_contra hh; simp [h₁ rfl rfl,hh] at hn⟩
    · simp at hn

abbrev Three (α : Type) := α × α × α

def stack {I : Type} (a b c : I → ℂ) (u : Three I) :=
  a u.1 * (b u.2.1 * c u.2.2)

theorem product_filter {I : Type} [Fintype I] (a b c d e f g h i : I → ℂ) :
    filterCoeff (stack a f h) (stack b d i) (stack c e g) =
      filterCoeff a b c * (filterCoeff d e f * filterCoeff g h i) := by
  simp only [filterCoeff,Fintype.sum_prod_type,stack]
  rw [sum_mul]
  apply sum_congr rfl
  intro u _
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro v _
  rw [mul_sum,mul_sum]
  apply sum_congr rfl
  intro w _
  ring

end SpechtRankSeparation.Fourier
