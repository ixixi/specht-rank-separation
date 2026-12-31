module

public import SpechtRankExponents.Duality.Functional
public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Tactic.FieldSimp

/-! A direct rank test for adjoining lower rational bounds. Given a
failed comparison with catalysts, we pack integer numbers of copies at
each multiplication. The rounding cost is absorbed by the strict gap. -/
@[expose] public section
noncomputable section
namespace SpechtRankExponents.Duality.Good

variable {A : Type*} [CommSemiring A] {R : A → A → Prop}
  {p q : ℕ} {x : A} {r : ℝ}

/-- Integer block counts adequate for every length, with a fixed
additive cost independent of the number of blocks. -/
theorem counts {β : ℝ} (hb : 1 ≤ β) (hq : (q:ℝ) < p*β) (d : ℕ) :
    ∃ (k : ℕ → ℕ) (C : ℝ), 1 ≤ k 0 ∧
      (∀ n, k n * q + d ≤ k (n+1) * p) ∧ ∀ n, (k n:ℝ) ≤ C * β^n := by
  have hg : 0 < p * β - q := sub_pos.mpr hq
  let c := max 1 (((q:ℝ)+d) / (p*β-q))
  have hc : 1 ≤ c := le_max_left _ _
  have hc' : 0 ≤ c := zero_le_one.trans hc
  have hs : (q:ℝ)+d ≤ c * (p*β-q) := (div_le_iff₀ hg).mp (le_max_right _ _)
  let k := fun n : ℕ => ⌈c * β^n⌉₊
  have hup (n : ℕ) : (k n:ℝ) ≤ c * β^n + 1 :=
    (Nat.ceil_lt_add_one (mul_nonneg hc' (pow_nonneg (zero_le_one.trans hb) n))).le
  refine ⟨k,c+1,?_,?_,?_⟩
  · have hu : (1:ℝ) ≤ (k 0:ℝ) := by
      apply le_trans _ (Nat.le_ceil _)
      simpa using hc
    exact_mod_cast hu
  · intro n
    have hh : (q:ℝ)+d ≤ c * (p*β-q) * β^n :=
      hs.trans (le_mul_of_one_le_right (mul_nonneg hc' hg.le) (one_le_pow₀ hb))
    have hu : (k n:ℝ) * q + d ≤ (k (n+1):ℝ) * p := by
      apply le_trans (add_le_add_left (mul_le_mul_of_nonneg_right (hup n)
        (Nat.cast_nonneg q)) (d:ℝ))
      apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil _) (Nat.cast_nonneg p))
      rw [pow_succ]
      linarith only [hh]
    exact_mod_cast hu
  · intro n
    apply (hup n).trans
    rw [add_mul,one_mul]
    exact add_le_add_right (one_le_pow₀ hb) _

variable (h : Good R)
include h

theorem catalytic {c t : A} (hc : R 1 c) (ht : R (p*x*c+t) (q*c+t))
    (hp : 0 < p) {β : ℝ} (hb : 1 ≤ β) (hq : (q:ℝ) < p*β) :
    ∃ C : ℝ, ∀ n : ℕ, ∃ m : ℕ, R (x^n) m ∧ (m:ℝ) ≤ C * β^n := by
  obtain ⟨d,hd⟩ := h.upper t
  obtain ⟨e,he⟩ := h.upper c
  have hd' : R t (d*c) := h.trans hd (by simpa using h.mul₂ (h.refl (d:A)) hc)
  obtain ⟨k,C,hk,hs,hk'⟩ := counts hb hq d
  have main (n : ℕ) : R (x^n) (((k n*p : ℕ) : A)*c) := by
    induction n with
    | zero =>
      rw [pow_zero]
      have hu : 1 ≤ k 0*p := Nat.mul_pos hk hp
      apply h.trans hc
      simpa using h.mul (h.nat hu) c
    | succ n ih =>
      rw [pow_succ]
      apply h.trans (h.mul ih x)
      have hu := h.repeat_add ht (k n)
      have hv := h.trans (h.weaken _ t) (h.trans hu (h.add₂ (h.refl _) hd'))
      apply h.trans _ (h.mul (h.nat (hs n)) c)
      rw [Nat.cast_mul,Nat.cast_add,Nat.cast_mul]
      convert hv using 1 <;> ring
  refine ⟨C * p * e,fun n => ⟨k n*p*e,?_,?_⟩⟩
  · rw [Nat.cast_mul]
    exact h.trans (main n) (h.mul₂ (h.refl _) he)
  · simp only [Nat.cast_mul]
    apply le_trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hk' n) (Nat.cast_nonneg p)) (Nat.cast_nonneg e))
    exact le_of_eq (by ring)

/-- If no power admits a cheap diagonal, then the indicated comparison
can be added to the preorder while preserving the natural numbers. -/
theorem force (hr : 1 < r)
    (H : ∀ n m : ℕ, 0 < n → R (x^n) m → r^n ≤ (m:ℝ))
    (hp : 0 < p) (hq : (q:ℝ) < p*r) : Good (extend R (p*x) q) := by
  apply h.extend_good
  intro c t ht
  by_cases hz : c = 0
  · apply h.no_loss t
    simpa [hz] using ht
  have hh : R (p*x*c+t) (q*c+t) := by
    apply h.trans _ ht
    have hu := h.add₂ (h.nonneg 1) (h.refl (p*x*c))
    simpa only [zero_add] using h.add hu t
  have hp' : 0 < (p:ℝ) := by positivity
  obtain ⟨β,hb,hb'⟩ := exists_between
    (max_lt hr ((div_lt_iff₀ hp').mpr (by rwa [mul_comm])))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hb
  have hq' : (q:ℝ) < p*β := by rw [mul_comm]; exact (div_lt_iff₀ hp').mp h₂
  obtain ⟨C,hC⟩ := h.catalytic (h.lower hz) hh hp h₁.le hq'
  have bp : 0 < β := zero_lt_one.trans h₁
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max C 1) ((one_lt_div bp).mpr hb')
  have hn' : 0 < n := by
    by_contra! hn'
    rw [Nat.eq_zero_of_le_zero hn',pow_zero] at hn
    exact (le_max_right _ _).not_gt hn
  obtain ⟨m,hm,hbnd⟩ := hC n
  rw [div_pow] at hn
  exact (not_lt_of_ge ((H n m hn' hm).trans hbnd)) ((lt_div_iff₀ (by positivity)).mp
    ((le_max_left C 1).trans_lt hn))

end SpechtRankExponents.Duality.Good
