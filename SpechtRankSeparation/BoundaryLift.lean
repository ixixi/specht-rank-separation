module
public import SpechtRankSeparation.BidirCorrection

/-! Lifting a raised harmonic input across a fresh block of points. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.BoundaryWork
open Finset Cube Split

variable {n u m l N : ℕ}

lemma down_iter_smul (j : ℕ) (a : ℂ) (v : V (Fin n)) :
    down^[j] (a • v) = a • (down^[j] v) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact map_smul (Cube.lower (α := Fin n)) a (down^[j] v)

lemma down_after_raise (x : Harmonic n u) (hu : 2*u ≤ n) (d : ℕ) :
    down^[d+1] (up^[d] x.val) = 0 := by
  induction d with
  | zero => exact x.property.2
  | succ d ih =>
    have hy : x.val ∈ Cube.harmonic (Fin n) u := Cube.mem_harmonic.mpr x.property
    have ht : 2*u ≤ Fintype.card (Fin n) := by simpa using hu
    have step : down (up^[d+1] x.val) =
        (((d:ℂ)+1) * ((↑(Fintype.card (Fin n) - 2*u):ℂ) - d)) • (up^[d] x.val) := by
      funext s
      exact Active.lower_raise hy ht d s
    rw [Function.iterate_succ_apply down (d+1), step, down_iter_smul, ih, smul_zero]

def liftLeg (e : Fin N ≃ Fin n ⊕ Fin (3*l)) (x : Harmonic n u)
  (hu : 2*u ≤ n) (d : ℕ) (hd : u+d=m) (hl : d ≤ l) (y : Harmonic (3*l) l) : Harmonic N (m+l) :=
  Bidir.correct e (x := up^[d] x.val) (d := m) (h := d)
    (fun s hs => Active.raise_support x.property.1 d s (by omega))
    (down_after_raise x hu d) y (by omega)

variable (e : Fin N ≃ Fin n ⊕ Fin (3*l)) (x : Harmonic n u)
  (hu : 2*u ≤ n) (d : ℕ) (hd : u+d=m) (hl : d ≤ l) (y : Harmonic (3*l) l)

theorem lift_base (s : Finset (Fin N)) (hs : (split e s).1.card = m) :
    (liftLeg e x hu d hd hl y).val s =
      Pools.prod e (up^[d] x.val) y.val s := by
  unfold liftLeg
  apply Bidir.correct_base
  exact hs

theorem lift_le (s : Finset (Fin N)) (hs : (liftLeg e x hu d hd hl y).val s ≠ 0) :
    (split e s).1.card ≤ m := by
  unfold liftLeg at hs
  exact Bidir.correct_le e (x := up^[d] x.val) (d := m) (h := d)
    (fun s he => Active.raise_support x.property.1 d s (by omega))
    (down_after_raise x hu d) y (by omega) s hs


def fall (n u d : ℕ) : ℕ → ℂ
  | 0 => 1
  | j+1 => fall n u d j * ((d:ℂ)-j) * ((↑(n-2*u):ℂ)-d+j+1)

include hu in
theorem fall_eq {j : ℕ} (hj : j ≤ d) :
    down^[j] (up^[d] x.val) = fall n u d j • up^[d-j] x.val := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    have h := Active.lower_raise (Cube.mem_harmonic.mpr x.property)
      (show 2*u ≤ Fintype.card (Fin n) by simpa using hu) (d-(j+1))
    rw [Function.iterate_succ_apply',ih (by omega)]
    let f := up^[d-j] x.val
    rw [show down (fall n u d j • f) = fall n u d j • down f from
      map_smul (Cube.lower (α := Fin n)) _ _]
    funext S
    simp only [Pi.smul_apply,smul_eq_mul,f,fall,show d-j=d-(j+1)+1 by omega]
    rw [h,Fintype.card_fin,Nat.cast_sub hj,Nat.cast_add,Nat.cast_one]
    ring

theorem fall_ne {j : ℕ} (hj : j ≤ d) (hn : d ≤ n-2*u) : fall n u d j ≠ 0 := by
  induction j with
  | zero => simp [fall]
  | succ j ih =>
    rw [fall]
    have h₁ : (d:ℂ)-j ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (show d ≠ j by omega))
    have h₂ : (↑(n-2*u):ℂ)-d+j+1 ≠ 0 := by
      rw [← Nat.cast_sub hn,← Nat.cast_add,← Nat.cast_one (R:=ℂ),← Nat.cast_add]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    exact mul_ne_zero (mul_ne_zero (ih (by omega)) h₁) h₂

def liftCoeff (n u d l j : ℕ) := Active.coeff l j * fall n u d j

theorem liftCoeff_zero : liftCoeff n u d l 0 = 1 := by simp [liftCoeff,Active.coeff,fall]

theorem liftCoeff_step {j : ℕ} (hj : j < d) (hn : d ≤ n-2*u) (hl : d ≤ l) :
    liftCoeff n u d l (j+1) / liftCoeff n u d l j =
      -(((d:ℂ)-j)*((↑(n-2*u):ℂ)-d+j+1))/(((j:ℂ)+1)*(l-j)) := by
  have hf := fall_ne (d:=d) hj.le hn
  have hg : Active.coeff l j ≠ 0 := by
    rw [Active.coeff_eq (hj.le.trans hl)]
    have h₁ := Nat.descFactorial_pos.mpr (hj.le.trans hl)
    have h₂ := Nat.factorial_pos j
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (mul_ne_zero (Nat.cast_ne_zero.mpr h₂.ne') (Nat.cast_ne_zero.mpr h₁.ne'))
  unfold liftCoeff
  rw [Active.coeff,fall]
  field_simp

include hu hd hl in
theorem lift_formula (S : Finset (Fin N)) :
    (liftLeg e x hu d hd hl y).val S =
      ∑ j ∈ range (d+1), liftCoeff n u d l j * up^[d-j] x.val (split e S).1 *
        up^[j] y.val (split e S).2 := by
  change Active.correction d (3*l-2*l) (up^[d] x.val) y.val (split e S).1 (split e S).2 = _
  rw [show 3*l-2*l=l by omega]
  apply sum_congr rfl
  intro j hj
  rw [fall_eq x hu d (Nat.le_of_lt_succ (mem_range.mp hj))]
  simp [liftCoeff,mul_assoc]

end SpechtRankSeparation.BoundaryWork
