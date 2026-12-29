module
public import SpechtRankSeparation.EffectiveRound
/-! Evaluate the rounded saddle in both the integer and fractional costs.
This comparison needs no derivative with respect to the number of blocks. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Effective
open Real Num Active
open Strong (cost count_bounds cost_min)

variable {a : ℝ} {b j r l : ℕ}

def charge (a : ℝ) := 2/a * binEntropy a + log (1/a)/17

def bid (b l r : ℕ) :=
  9/4*(log ((2*l).choose l) + 2*log (blockCount b l r)) - 3*log ((4*(2*l*b+1)^2:ℕ):ℝ)

theorem log_poly {x : ℝ} (hb : 0 < b) (hx : 0 < x) (hx' : x ≤ 1) :
    log ((1+x)^b-1) ≤ 2*mean b x := by
  have hp := poly_pos hb hx
  have hh : (b:ℝ)*x/(1+x) ≤ mean b x := by
    unfold mean
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [show 0 ≤ (b:ℝ)*x*(1+x) by positivity]
  calc
    _ ≤ log ((1+x)^b) := log_le_log hp (by linarith)
    _ = b * log (1+x) := log_pow _ _
    _ ≤ b * x := mul_le_mul_of_nonneg_left (by linarith [log_le_sub_one_of_pos (by positivity : 0<1+x)]) (by positivity)
    _ ≤ 2 * ((b:ℝ)*x/(1+x)) := by
      rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hx' (show 0 ≤ (b:ℝ)*x by positivity)]
    _ ≤ _ := by gcongr

lemma Allocation.rounded (h : Allocation b a j r l) :
    2*r*charge a + 4*r/(den b:ℝ) - 104 ≤
      9/2*(l*log 2 + log (blockCount b l r) + log (l*b+1:ℝ)) := by
  let μ := 3*a*b/2
  let y := (r:ℝ)/l
  have hb : 1 ≤ b := by have := h.hb; omega
  have hp : 0 < μ := by have : 1 < μ := h.hm; linarith
  have ha : 0 < a := by linarith [h.ha]
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.hl
  have hr : 0 < (r:ℝ) := by exact_mod_cast h.hl.trans h.hlr.le
  have hy : 1 < y := by
    rw [show y = (r:ℝ)/l from rfl,lt_div_iff₀ hl,one_mul]
    exact_mod_cast h.hlr
  have hy' : y ≤ (b:ℝ)/2 := by
    rw [show y = (r:ℝ)/l from rfl,div_le_div_iff₀ hl (by norm_num)]
    linarith [show 4*(r:ℝ) ≤ 2*l*b by exact_mod_cast h.hn]
  let x := saddle b y
  obtain ⟨hx,hx'⟩ := saddle_eq h.hb hy (hy'.trans_lt (end_mean h.hb))
  have hx₀ : 0 < x := hx.1
  have hx₁ : x ≤ 1 := hx.2.le
  have hx₂ : mean b x = y := hx'
  have hp' := log_poly hb hx₀ hx₁
  rw [hx₂] at hp'
  have hy₁ : y ≤ 11 := (div_le_iff₀ hl).mpr h.hr'
  have hl₁ : log 2 + log ((1+x)^b-1) ≤ 23 := by linarith [log_two_le]
  have hh : 0 ≤ (r:ℝ)/μ-l := sub_nonneg.mpr h.h₁
  have hh' : (r:ℝ)/μ-l ≤ 1 := by have hh' : (r:ℝ)/μ ≤ l+1 := h.h₂; linarith
  have hl₂ : ((r:ℝ)/μ-l)*(log 2 + log ((1+x)^b-1)) ≤ 23 :=
    (mul_le_mul_of_nonneg_left hl₁ hh).trans (by linarith)
  have ht := tilt_root h.hb h.hm h.ha'
  have hc := cost_min hb ht.1 (tilt_mean hb ht) hx₀
  have hcost : (r:ℝ)/μ*(cost b μ (root b a)) ≤ (r:ℝ)/μ*cost b μ x :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have hbid := (count_bounds hb h.hlr (show r ≤ l*b by have := h.hn; rw [mul_assoc] at this; omega) hx₀ hx₂).1
  have he₁ : l*cost b y x = l * log ((1+x)^b-1) - r*log x := by
    unfold y cost
    field_simp
  have he₂ : (r:ℝ)/μ * cost b μ x = (r:ℝ)/μ * log ((1+x)^b-1) - r*log x := by
    unfold cost
    field_simp
  have he₃ : 4*r/a * curve b a = 9/2*((r:ℝ)/μ)*(log 2+cost b μ (root b a)) := by
    rw [curve,rate,ite_eq_right (show b ≠ 0 by omega)]
    unfold cost μ
    field_simp
    ring
  have he₄ : 4*r/a * (target a + a/(den b:ℝ)) = 2*r*charge a + 4*r/(den b:ℝ) := by
    unfold target charge
    field_simp
    ring
  have hm := mul_le_mul_of_nonneg_left h.margin.le (show 0 ≤ 4*(r:ℝ)/a by positivity)
  rw [he₃,he₄] at hm
  rw [he₂] at hcost
  change l*cost b y x - _ ≤ _ at hbid
  rw [he₁] at hbid
  linarith only [hbid,hl₂,hcost,hm]

lemma Allocation.finite (h : Allocation b a j r l) :
    2*r*charge a + 4*r/(den b:ℝ) - 113 - 12*log (2*l*b+1:ℝ) ≤ bid b l r := by
  have hl : 0 < (l:ℝ) := by exact_mod_cast h.hl
  have hb : 0 < b := by have := h.hb; omega
  have hc := (log_choose_bounds (n:=2*l) (r:=l) le_rfl).1
  rw [Nat.cast_mul, Nat.cast_ofNat, show (l:ℝ)/(2*l) = 2⁻¹ by field_simp,binEntropy_two_inv] at hc
  have hd := log_nat_mono (show l*b+1 ≤ 2*l*b+1 by rw [mul_assoc];omega)
  have he := log_nat_mono (show l ≤ 2*l*b+1 by have := Nat.le_mul_of_pos_right l hb; rw [mul_assoc];omega)
  push_cast at hd he
  have hk := log_nonneg (show 1 ≤ (2*l*b+1:ℝ) by simp;positivity)
  unfold bid
  rw [Nat.cast_mul,Nat.cast_ofNat, Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow,
    show (4:ℝ) = 2^2 by norm_num,log_pow]
  push_cast
  linarith only [hc,hd,he,hk,h.rounded,Real.log_two_lt_d9]

end SpechtRankSeparation.Effective
