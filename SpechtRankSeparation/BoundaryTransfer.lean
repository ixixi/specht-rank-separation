module
public import SpechtRankSeparation.BoundaryCosting

/-! From full unsigned partitions to every stable harmonic mixture. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.BoundaryWork
variable {φ : Point}

theorem nonzero_entry (φ : Point) (e : Entry) :
    φ.AtLeast (T e.N e.t e.J e.c) 1 := by
  by_contra h
  apply T_nonzero e.hN e.hj e.top
  funext x y z
  exact by_contra fun h₀ => h (φ.nonzero h₀)

theorem even_transfer {C : ℝ} (hc : 36 ≤ C)
    (hW : ∀ b : ℕ, φ.AtLeast (W b) (exp (3*b*log 2-C*log (b+1))))
    {j : ℕ} (hj : 1 ≤ j) (hk : 2*halfLength C j < j)
    {c : ℕ → ℂ} (htop : c j ≠ 0) :
    φ.AtLeast (T (3*(2*j)) (2*j) j c)
      (exp (6*j*log 2-(60*C+20)*radius j)) := by
  let m := halfLength C j
  let t := 2*j-2*m
  have hf : 2*j = t+2*m := by unfold t m; omega
  have ht : 0 < t := by unfold m at *; omega
  have he : t=2*(t/2) := by omega
  obtain ⟨L,U,Y,hL,hU⟩ := match_low ht hf (by omega)
    (c:=c) (by rw [show 2*j/2=j by omega]; exact htop)
  rw [show 2*j/2=j by omega] at hU
  let P := fun x y z : H t => (Outside.series x y z).eval (2*Complex.I)
  let S := fun x y z : H t => L (Outside.series x y z)
  have hp : φ.AtLeast P (exp (3*t*log 2-C*log (t+1))) := by
    have h := (hW t).smul (c := (Complex.I^(3*t))⁻¹) (inv_ne_zero (pow_ne_zero _ Complex.I_ne_zero))
    have hp' : P = fun x y z => (Complex.I^(3*t))⁻¹ * W t x y z := by
      funext x y z
      rw [W_series,inv_mul_cancel_left₀ (pow_ne_zero _ Complex.I_ne_zero)]
    rw [hp']
    exact h
  have hs : φ.AtLeast S (exp (3*t*log 2-C*log (t+1)) -
      exp (3*t*log 2-(2*(m:ℝ))^2/(6*t))) :=
    hp.sub (g:=S) (diff_price φ (by omega : 2*m ≤ t) he L hL)
  apply (hs.restrict U Y Y (fun x y z => (hU x y z).symm)).mono
  have h₀ := error_half hc hj ht (by omega : t ≤ 2*j)
  apply le_trans (b := exp (3*t*log 2-C*log (t+1))/2) _ (by unfold m; linarith)
  rw [← le_log_iff_exp_le (by positivity),log_div (by positivity) (by norm_num),log_exp]
  have hm : (m:ℝ) ≤ (8*C+2)*radius j := (half_bounds hc hj).2
  obtain ⟨hr,hj',hh⟩ := radius_prop hj
  have hl : log (t+1:ℝ) ≤ 4*radius j :=
    (log_le_log (by positivity) (show (t:ℝ)+1 ≤ 6*j+1 by
      exact_mod_cast (show t+1≤6*j+1 by omega))).trans (hh.trans (by linarith))
  have hf' : 2*(j:ℝ)=t+2*m := by exact_mod_cast hf
  have h₂ : log 2 ≤ 1 := log_two_le
  linarith only [hr,h₂,hm,mul_le_mul_of_nonneg_left hl (show 0 ≤ C by linarith),
    mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg m),
    mul_le_mul_of_nonneg_right (show 0 ≤ C by linarith) (show 0 ≤ radius j by linarith),
    congrArg (fun q : ℝ => 3*q*log 2) hf']

theorem stable_transfer {C : ℝ} (hc : 36 ≤ C)
    (hW : ∀ b : ℕ, φ.AtLeast (W b) (exp (3*b*log 2-C*log (b+1))))
    (e : Entry) (hj : 1 ≤ e.J) (hk : 2*halfLength C e.J < e.J) :
    φ.AtLeast (T e.N e.t e.J e.c) (exp (6*e.J*log 2-(60*C+20)*radius e.J)) := by
  obtain ⟨b,hn,ht,hi,f,hf⟩ := stable_restriction e hj
  have hb : φ.AtLeast (T b.N b.t b.J b.c) (exp (6*e.J*log 2-(60*C+20)*radius e.J)) := by
    have hc' : b.c e.J ≠ 0 := hi ▸ b.top
    rw [hn,ht,hi,show 6*e.J=3*(2*e.J) by omega]
    exact even_transfer hc hW hj hk hc'
  exact hb.restrict f f f (fun x y z => (hf x y z).symm)

theorem lower (h : Liu φ) :
    ∃ C : ℝ, ∀ e : Entry, 1 ≤ e.J →
      φ.AtLeast (T e.N e.t e.J e.c) (exp (6*e.J*log 2-C*√(e.J*log (e.J+1)))) := by
  obtain ⟨C,hc,hW⟩ := W_price h
  obtain ⟨N,hN⟩ := eventually_atTop.1 (length_small hc)
  refine ⟨60*C+20+12*N,fun e hj => ?_⟩
  change φ.AtLeast _ (exp (6*e.J*log 2-(60*C+20+12*N)*radius e.J))
  have hr := (radius_prop hj).1
  by_cases hn : N ≤ e.J
  · apply (stable_transfer hc hW e hj (hN _ hn)).mono
    rw [exp_le_exp]
    nlinarith [Nat.cast_nonneg (α:=ℝ) N]
  · apply (nonzero_entry φ e).mono
    rw [exp_le_one_iff]
    have hj' : (e.J:ℝ)<N := by exact_mod_cast lt_of_not_ge hn
    have hh := mul_le_mul_of_nonneg_right (show 0 ≤ C by linarith)
      (show 0 ≤ radius e.J by linarith)
    nlinarith [Nat.cast_nonneg (α:=ℝ) N,
      mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg e.J)]

end SpechtRankSeparation.BoundaryWork
