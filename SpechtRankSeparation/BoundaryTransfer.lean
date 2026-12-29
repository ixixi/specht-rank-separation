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

def recovered (t : ℕ) (L : Module.Dual ℂ Operator.P) (x y z : H t) :=
  L (Outside.series x y z)

def evaluated (t : ℕ) (x y z : H t) :=
  (Outside.series x y z).eval (2*Complex.I)

theorem recovered_upper (φ : Point) (t : ℕ) (L : Module.Dual ℂ Operator.P) :
    φ.AtMost (recovered t L) (φ.price (3*t) t (recovered t L)) := by
  have he : recovered t L = T (3*t) t (t/2) (fun i => L (Polynomial.X^(t-2*i))) :=
    funext fun x => funext fun y => funext fun z => series_apply L x y z
  rw [he]
  intro I J K _ _ _ x y z
  exact φ.price_upper x y z

theorem evaluated_price (φ : Point) (t : ℕ) :
    φ.price (3*t) t (evaluated t) = φ.price (3*t) t (W t) := by
  have he : W t = fun x y z => Complex.I^(3*t) * evaluated t x y z :=
    funext fun x => funext fun y => funext fun z => W_series x y z
  let B := Module.finBasis ℂ (Harmonic (3*t) t)
  have hs : φ.AtLeast (W t) (φ.price (3*t) t (evaluated t)) := by
    rw [he]
    exact (φ.realizes (evaluated t)).smul (pow_ne_zero _ Complex.I_ne_zero)
  refine le_antisymm (hs.le (W_upper φ t)) ?_
  rw [he]
  exact φ.scale (fun i j k => evaluated t (B i) (B j) (B k)) (Complex.I^(3*t))

/-- The logarithmic loss of the actual partition tensor, plus one bit. -/
theorem W_half {C : ℝ} (hc : 36 ≤ C)
    (hW : ∀ b : ℕ, φ.AtLeast (W b) (exp (3*b*log 2-C*log (b+1))))
    {j t : ℕ} (hj : 1 ≤ j) (ht : 0 < t) (ht' : t ≤ 2*j) :
    3*t*log 2 - log (φ.price (3*t) t (W t)) + log 2 ≤ (2*(halfLength C j:ℝ))^2/(6*t) ∧
    exp (3*t*log 2-(2*(halfLength C j:ℝ))^2/(6*t)) ≤ φ.price (3*t) t (W t)/2 := by
  have h := (error_half hc hj ht ht').trans (div_le_div_of_nonneg_right
    ((hW t).le (W_upper φ t)) (by norm_num))
  refine ⟨?_,h⟩
  have hp := lt_of_lt_of_le zero_lt_one (W_range φ t).1
  rw [← le_log_iff_exp_le (by positivity),log_div hp.ne' (by norm_num)] at h
  linarith

/-- A single choice of the word combination gives all the comparisons.
The middle term is the ordinary rank, even if the difference is zero. -/
theorem relative_recovery {C : ℝ} (hc : 36 ≤ C)
    (hW : ∀ b : ℕ, φ.AtLeast (W b) (exp (3*b*log 2-C*log (b+1))))
    {j t : ℕ} (hj : 1 ≤ j) (hk : 2*halfLength C j < j)
    (hf : 2*j = t+2*halfLength C j) {c : ℕ → ℂ} (htop : c j ≠ 0) :
    ∃ (L : Module.Dual ℂ Operator.P) (U Y : H t →ₗ[ℂ] H (2*j)),
      (∀ i : ℕ, i ≤ halfLength C j → L (Polynomial.X^(2*i)) = (2*Complex.I)^(2*i)) ∧
      (∀ x y z, T (3*(2*j)) (2*j) j c (U x) (Y y) (Y z) = recovered t L x y z) ∧
      diffRank t L ≤ (flagSum (3*t) t ((t-2*halfLength C j)/2):ℝ) ∧
      (flagSum (3*t) t ((t-2*halfLength C j)/2):ℝ) ≤ φ.price (3*t) t (W t)/2 ∧
      φ.price (3*t) t (W t) - diffRank t L ≤ φ.price (3*t) t (recovered t L) ∧
      φ.price (3*t) t (W t)/2 ≤ φ.price (3*t) t (recovered t L) ∧
      φ.price (3*t) t (recovered t L) ≤ φ.price (3*(2*j)) (2*j) (T (3*(2*j)) (2*j) j c) := by
  have ht : 0 < t := by omega
  have he : t=2*(t/2) := by omega
  have hm : 2*halfLength C j ≤ t := by omega
  obtain ⟨L,U,Y,hL,hU⟩ := match_low ht hf (by omega)
    (c:=c) (by rw [show 2*j/2=j by omega]; exact htop)
  rw [show 2*j/2=j by omega] at hU
  obtain ⟨hu,hr⟩ := tail_rank φ hm he L hL
  obtain ⟨h₁,h₂⟩ := tail_length hm
  have hlen := h₁.trans (h₂.trans (W_half hc hW hj ht (by omega)).2)
  have hp := φ.realizes (evaluated t)
  rw [evaluated_price] at hp
  have hs := (hp.sub (g:=recovered t L) (v:=diffRank t L) hu).le (recovered_upper φ t L)
  refine ⟨L,U,Y,hL,hU,hr,hlen,hs,by linarith only [hs,hr,hlen],?_⟩
  have hT := (φ.realizes (recovered t L)).restrict U Y Y
    (h:=T (3*(2*j)) (2*j) j c) (fun x y z => (hU x y z).symm)
  exact hT.le φ.price_upper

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
  obtain ⟨L,U,Y,hL,hU,hr,hlen,hs,hhalf,hT⟩ := relative_recovery hc hW hj hk hf htop
  apply (φ.realizes (T (3*(2*j)) (2*j) j c)).mono
  apply le_trans _ (hhalf.trans hT)
  apply le_trans _ (div_le_div_of_nonneg_right ((hW t).le (W_upper φ t)) (by norm_num))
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
