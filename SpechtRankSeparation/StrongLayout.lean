module
public import SpechtRankSeparation.StrongBase
public import SpechtRankSeparation.StrongCount
public import SpechtRankSeparation.BidirMinor
public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
/-! Finite prices of the induced assignments and explicit sublinear losses. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong
open Active Fourier

theorem assigned_price {b p l r K P Q : ℕ} (hn : 4*r ≤ p*b) (h : Vacant.Layout p l P Q)
    (hp : 0 < P) (hq : 0 < Q) (hd : 0 < blockCount b l r) :
    Supply (3*(K*(p*b)+8*r)) (2*(r*(K+2)))
      (K*(3*log P + 9/4*(log Q + 2*log (blockCount b l r))) - log 125) := by
  refine ⟨_,_,_,inferInstance,inferInstance,inferInstance,Bidir.minor hn h,?_,?_,?_,?_⟩
  · simp only [Labels, Three, Fintype.card_prod,Fintype.card_fin]
    positivity
  · simp only [Edge,Fintype.card_prod,Fintype.card_fin]
    positivity
  · simp only [Copies,Three,Copy,Fintype.card_prod,Fintype.card_fin]
    positivity
  have hP : log (Fintype.card (Labels (P^K))) = 3*(K*log P) := by
    simp only [Labels,Three,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_pow]
    repeat rw [log_mul (by positivity) (by positivity)]
    rw [log_pow]
    ring
  have h' := counts (Q^K) (blockCount b l r ^ K) (by positivity) (by positivity)
  rw [Fintype.card_prod,Nat.cast_mul,log_mul,hP]
  · rw [Nat.cast_pow,Nat.cast_pow,log_pow,log_pow] at h'
    linarith
  all_goals simp only [Labels,Three,Fintype.card_prod,Fintype.card_fin]; positivity

def err (s : ℕ) := log 100000 + 4*√(100*(s:ℝ))
def loss (s : ℕ) := 3*(log (100*(s:ℝ))/2+2) + 21/4*err s

lemma price_from_roth {s d v u : ℕ} (hv : 0 < v) (hu : 0 < u)
    (hd : 0 < d) (hd' : d ≤ 2^(100*s))
    (h : v * rothNumberNat d ≤ 100000*d*u) :
    log v - err s ≤ log u := by
  have he : log d ≤ 100*(s:ℝ) := by
    have hh := log_nat_mono hd'
    rw [Nat.cast_pow,Nat.cast_ofNat,log_pow,Nat.cast_mul,Nat.cast_ofNat] at hh
    exact hh.trans (mul_le_of_le_one_right (by positivity) log_two_le)
  have h' := le_trans (mul_le_mul_of_nonneg_left (Behrend.roth_lower_bound (N:=d))
    (Nat.cast_nonneg (α:=ℝ) v)) (show (v:ℝ)*rothNumberNat d ≤ 100000*d*u by exact_mod_cast h)
  have hh := log_le_log (by positivity) h'
  repeat rw [log_mul (by positivity) (by positivity)] at hh
  rw [log_exp] at hh
  unfold err
  linarith [Real.sqrt_le_sqrt he]

def Rich : Prop := ∀ s : ℕ, 1 ≤ s →
  ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Vacant.Layout (100*s) (49*s) P Q ∧
  log ((100*s).choose (2*(49*s))) - err s ≤ log P ∧
  log ((100*s).choose (49*s)) - log ((100*s).choose (2*(49*s))) - err s ≤ log Q

theorem rich_full (h : Rich) (b s : ℕ) (hs : 1 ≤ s) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Vacant.Layout (100*s) (c b*s) P Q ∧
    log ((100*s).choose (2*(c b*s))) - err s ≤ log P ∧
    log ((100*s).choose (c b*s)) - log ((100*s).choose (2*(c b*s))) - err s ≤ log Q := by
  by_cases hb : b=3
  · simpa only [c,hb,↓reduceIte] using h s hs
  have ht : 100*s = 2*(c b*s) := by simp only [c,ite_eq_right hb]; omega
  have he : 0 ≤ err s := add_nonneg (log_nonneg (by norm_num)) (by positivity)
  refine ⟨1,_,by omega,Nat.choose_pos (show c b*s ≤ 100*s by omega),?_,?_⟩
  · rw [ht]
    exact Vacant.full _
  rw [ht,Nat.choose_self,Nat.cast_one,log_one]
  constructor <;> linarith

theorem label_price (h : Rich) (b s : ℕ) (hs : 1 ≤ s) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Vacant.Layout (100*s) (c b*s) P Q ∧
    225*s*offset b - loss s ≤ 3*log P + 9/4*log Q := by
  obtain ⟨P,Q,hp,hq,ht,hP,hQ⟩ := rich_full h b s hs
  refine ⟨P,Q,hp,hq,ht,?_⟩
  have hc : 49 ≤ c b ∧ c b ≤ 50 := by unfold c; split <;> omega
  have h₁ := Nat.mul_le_mul_right s hc.1
  have h₂ := Nat.mul_le_mul_right s hc.2
  have hh : ∀ k : ℕ, 2*k ≤ 100*s →
      (100*s:ℝ)*binEntropy ((k:ℝ)/(100*s)) - (log (100*s:ℝ)/2+2) ≤ log ((100*s).choose k) := by
    intro k hk
    have hl := (log_choose_bounds hk).1
    have hm := log_nat_mono (show k ≤ 100*s by omega)
    push_cast at hl hm
    linarith
  have ha := hh (100*s-2*(c b*s)) (by omega)
  have hb := hh (c b*s) (by omega)
  rw [Nat.choose_symm (by omega),Nat.cast_sub (by omega)] at ha
  have hs' : 0 < (s:ℝ) := by positivity
  push_cast at ha hb
  rw [show (100*s-2*(c b*s:ℝ))/(100*s) = 1-(κ b:ℝ) by unfold κ; push_cast; field_simp; ring] at ha
  rw [show (c b*s:ℝ)/(100*s) = (κ b:ℝ)/2 by unfold κ; push_cast; field_simp; ring] at hb
  unfold offset loss
  linarith

theorem loss_limit : Tendsto (fun s : ℕ => loss s / s) atTop (𝓝 0) := by
  have hs := ((natCast_grows.const_div_atTop 100).sqrt)
  have hh := (((((natCast_grows.const_div_atTop (log 100)).add log_nat_small).div_const 2).add
    (natCast_grows.const_div_atTop 2)).const_mul 3).add
      (((natCast_grows.const_div_atTop (log 100000)).add (hs.const_mul 4)).const_mul (21/4))
  simp only [zero_add,zero_div,sqrt_zero,mul_zero] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop 1] with s hs'
  have hp : 0 < (s:ℝ) := by positivity
  have he : √(100/(s:ℝ)) = √(100*(s:ℝ))/s := by
    rw [show 100/(s:ℝ) = 100*s/(s:ℝ)^2 by field_simp,sqrt_div (by positivity),sqrt_sq hp.le]
  unfold loss err
  rw [log_mul (by norm_num) hp.ne',he]
  ring

end SpechtRankSeparation.Strong
