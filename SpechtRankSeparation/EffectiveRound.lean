module
public import SpechtRankSeparation.EffectiveNum
public import SpechtRankSeparation.StrongCount
/-! Integer choices for the finite one-layer bound with eleven auxiliary groups. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real Num

def H (b j : ℕ) := if b = 3 then 5+Nat.log 2 j else 11

lemma H_lb (b : ℕ) {j : ℕ} (hj : 100 ≤ j) : 11 ≤ H b j := by
  have hh := Nat.le_log_of_pow_le (by norm_num : 1 < 2) (show 2^6 ≤ j by omega)
  unfold H
  split <;> omega

lemma H_ub (b : ℕ) {j : ℕ} (hj : 100 ≤ j) : 78 + 2*H b j ≤ j := by
  unfold H
  split
  · have hh := Nat.pow_log_le_self 2 (show j ≠ 0 by omega)
    have hs (k : ℕ) (hk : 7 ≤ k) : 88+2*k ≤ 2^k := by
      induction k,hk using Nat.le_induction with
      | base => norm_num
      | succ k hk ih => rw [pow_succ]; omega
    by_cases he : 7 ≤ Nat.log 2 j
    · have := hs _ he; omega
    omega
  omega

structure Allocation (b : ℕ) (a : ℝ) (j r l : ℕ) : Prop extends Row b a where
  hr : 39 ≤ r
  hj : 2*r+2*H b j ≤ j
  hj' : j ≤ 2*r+2*H b j+5
  prob : 4*(2*l*b+1) ≤ 3^(2*H b j)*(2*l*b-4*r+1)
  hj'' : b ≠ 3 → j ≤ 2*r+23
  hl : 1 ≤ l
  hlr : l < r
  hn : 4*r ≤ 2*l*b
  hr' : (r:ℝ) ≤ 11*l
  h₁ : (l:ℝ) ≤ r/(3*a*b/2)
  h₂ : (r:ℝ)/(3*a*b/2) ≤ l+1

variable {a : ℝ} {b j r l : ℕ}

def paperR (b j : ℕ) : ℕ := if b=3 then 3*((j-2*H b j)/6) else j/2-11

def paperL (b j : ℕ) (a : ℝ) : ℕ := ⌊(paperR b j:ℝ)/(3*a*b/2)⌋₊

theorem choose_exact (h : Row b a) (hj : 100 ≤ j) :
    Allocation b a j (paperR b j) (paperL b j a) := by
  have hub := H_ub b hj
  have hlb := H_lb b hj
  let r := if b=3 then 3*((j-2*H b j)/6) else j/2-11
  let μ := 3*a*b/2
  let l := ⌊r/μ⌋₊
  have hr : 39 ≤ r := by unfold r; split <;> omega
  have h₁ : 1 < μ := h.hm
  have h₂ : μ ≤ 33/4 := h.hm'
  have h₃ : 39 ≤ (r:ℝ) := by exact_mod_cast hr
  have hp : 0 < μ := by linarith
  have hlo : (l:ℝ) ≤ r/μ := Nat.floor_le (by positivity)
  have hhi : (r:ℝ)/μ < l+1 := Nat.lt_floor_add_one _
  have hhi' := (div_lt_iff₀ hp).mp hhi
  have hl : 1 ≤ l := by
    by_contra! hn
    rw [show l=0 by omega,Nat.cast_zero] at hhi'
    linarith
  have hlr : l < r := by
    have ht : (l:ℝ) < r := hlo.trans_lt ((div_lt_iff₀ hp).mpr (by nlinarith))
    exact_mod_cast ht
  have haux : 4*r ≤ 2*l*b ∧ 4*(2*l*b+1) ≤ 3^(2*H b j)*(2*l*b-4*r+1) := by
    by_cases hb : b=3
    · have hh : 2*((j-2*H b j)/6) ≤ l := by
        apply Nat.le_floor
        apply (le_div_iff₀ hp).mpr
        dsimp only [r,μ]
        rw [ite_eq_left hb,hb]
        push_cast
        nlinarith [mul_le_mul_of_nonneg_right h.ha' (Nat.cast_nonneg (α:=ℝ) ((j-2*H 3 j)/6))]
      have hnf : 4*r ≤ 2*l*b := by unfold r; rw [ite_eq_left hb,hb]; rw [hb] at hh; omega
      have hq : 4*(2*l*b+1) ≤ 3^(2*H b j) := by
        have hlog := Nat.lt_pow_succ_log_self (by decide : 1 < 2) j
        simp only [Nat.succ_eq_add_one,pow_succ] at hlog
        have hs : 10+Nat.log 2 j ≤ 2*H b j := by rw [H,ite_eq_left hb]; omega
        apply le_trans _ (Nat.pow_le_pow_right (show 0<3 by decide) hs)
        rw [pow_add]
        have hh' := Nat.pow_le_pow_left (show 2 ≤ 3 by decide) (Nat.log 2 j)
        have hr' : r ≤ j := by unfold r; rw [ite_eq_left hb]; omega
        rw [hb]
        omega
      exact ⟨hnf,hq.trans (Nat.le_mul_of_pos_right _ (by omega))⟩
    have hou : μ ≤ r*(1-31/10*a) := (h.room hb).trans
      (mul_le_mul_of_nonneg_right h₃ (by linarith [h.room hb,h.hm]))
    have ha : 0 < a := by linarith [h.ha]
    have hh : 62*(r:ℝ) ≤ 15*(2*l*b) := by
      have hμ : μ = 3*a*b/2 := rfl
      apply le_of_mul_le_mul_left _ ha
      nlinarith only [hhi',hou,congrArg (fun t => (l:ℝ)*t) hμ]
    have he : 62*r ≤ 15*(2*l*b) := by exact_mod_cast hh
    have hk := Nat.pow_le_pow_right (show 0<3 by decide) (show 22 ≤ 2*H b j by omega)
    refine ⟨by omega,le_trans ?_ (Nat.mul_le_mul_right _ hk)⟩
    omega
  have hh : b ≠ 3 → H b j = 11 := fun h => by rw [H,ite_eq_right h]
  change Allocation b a j r l
  refine ⟨h,hr,by unfold r; split <;> omega,by unfold r; split <;> omega,haux.2,
    by intro; unfold r; split <;> omega,hl,hlr,haux.1,?_,hlo,hhi.le⟩
  nlinarith [mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α:=ℝ) l)]

theorem choose (h : Row b a) (hj : 100 ≤ j) : ∃ r l, Allocation b a j r l := by
  exact ⟨_, _, choose_exact h hj⟩

def size (b l r j : ℕ) := 3*(2*l*b+4*H b j)+6*(j-(2*r+2*H b j))

theorem Allocation.small (h : Allocation b a j r l) :
    (size b l r j:ℝ) ≤ 2*j/a := by
  have ha : 0 < a := by linarith [h.ha]
  have hp : 0 < 3*a*b/2 := by linarith [h.hm]
  have hl := (le_div_iff₀ hp).mp h.h₁
  have hj : 2*(r:ℝ)+2*H b j ≤ j := by exact_mod_cast h.hj
  have hh : (0:ℝ) ≤ H b j := by positivity
  rw [le_div_iff₀ ha]
  unfold size
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub h.hj]
  push_cast
  nlinarith [mul_le_mul_of_nonneg_right h.ha' (show 0 ≤ (j:ℝ)-2*r by linarith)]

theorem Allocation.mid (h : Allocation b a j r l) :
    (2*l*b:ℝ)+1 ≤ 1024*j := by
  have ha : 0 < a := by linarith [h.ha]
  have hp : 0 < 3*a*b/2 := by linarith [h.hm]
  have hl := (le_div_iff₀ hp).mp h.h₁
  have hj : 2*(r:ℝ)+2*H b j ≤ j := by exact_mod_cast h.hj
  have hh : (0:ℝ) ≤ H b j := by positivity
  nlinarith [show (39:ℝ) ≤ r by exact_mod_cast h.hr,mul_le_mul_of_nonneg_right h.ha (show 0 ≤ (l:ℝ)*b by positivity)]

end SpechtRankSeparation.Effective
