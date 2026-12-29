module
public import SpechtRankSeparation.Effective

@[expose] public section
noncomputable section
open Real

namespace SpechtRankSeparation.Effective

/-- The explicit numerical bound in Lemma A.4, before the residual loss. -/
theorem Allocation.paper_margin {b l r j : ℕ} {a : ℝ}
    (h : Allocation b a j r l) (hj : 100 ≤ j) :
    j * charge a - 676 ≤ bid b l r := by
  have hh := log_le_log (by positivity) h.mid
  rw [log_mul (by norm_num) (by positivity),
    show (1024:ℝ) = 2^10 by norm_num, log_pow] at hh
  norm_num at hh
  linarith only [h.finite, h.pay hj, hh, log2_high]

/-- The loss inequality preceding Lemma A.2, with the stated constant. -/
theorem paper_loss {e : Entry} {V w : ℝ} {m : ℕ}
    (hc : e.Credit V m w) (hm : (m:ℝ) ≤ 2*e.J/e.a) :
    w - (2*e.J/e.a) * binEntropy e.a - 13 ≤ e.gap V := by
  have hp := e.apply_credit hc (e.fits_under hm)
  rw [max_eq_right hm] at hp
  linarith only [hp, fixed_loss]

/-- Lemma A.2 uses credit_core, which does not assume H ≥ 11. -/
theorem paper_order {R : Entry → ℝ} (φ : Order.Point R) (e : Entry)
    {b l r H : ℕ} (_hr : 1 ≤ r) (_hl : 1 ≤ l) (_hH : 1 ≤ H)
    (hn : 4*r ≤ 2*l*b) (hd : 0 < Active.blockCount b l r)
    (hp : 4*(2*l*b+1) ≤ 3^(2*H)*(2*l*b-4*r+1)) (hj : 2*r+2*H ≤ e.J)
    (hm : ((3*(2*l*b+4*H)+6*(e.J-(2*r+2*H)) : ℕ) : ℝ) ≤ 2*e.J/e.a) :
    bid b l r + log ((e.N-(3*(2*l*b+4*H)+6*(e.J-(2*r+2*H)))).choose
      (e.t-2*e.J)) - log 25 - log 125 ≤ log (R e) :=
  (Order.credit_core φ e hn hd hp hj) (e.fits_under hm)

/-- The closed positive-block rows of the table, including both possibilities
at an interior endpoint. -/
inductive TableRow (a : ℝ) : ℕ → Prop
  | row785 : 1/1000 ≤ a → a ≤ 7/1000 → TableRow a 785
  | row118 : 7/1000 ≤ a → a ≤ 13/500 → TableRow a 118
  | row34 : 13/500 ≤ a → a ≤ 63/1000 → TableRow a 34
  | row15 : 63/1000 ≤ a → a ≤ 59/500 → TableRow a 15
  | row8 : 59/500 ≤ a → a ≤ 17/100 → TableRow a 8
  | row6 : 17/100 ≤ a → a ≤ 109/500 → TableRow a 6
  | row5 : 109/500 ≤ a → a ≤ 247/1000 → TableRow a 5
  | row4 : 247/1000 ≤ a → a ≤ 3/10 → TableRow a 4
  | row3 : 3/10 ≤ a → a ≤ 1/3 → TableRow a 3

set_option maxHeartbeats 800000 in
theorem TableRow.valid {b : ℕ} {a : ℝ} (ha : TableRow a b) : Row b a := by
  cases ha with
  | row785 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left785 right785 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row118 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left118 right118 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row34 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left34 right34 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row15 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left15 right15 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row8 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left8 right8 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row6 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left6 right6 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row5 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left5 right5 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row4 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left4 right4 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)
  | row3 hl hr =>
    have h := on_interval (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) left3 right3 (a:=a) ⟨hl,hr⟩
    constructor <;> first | exact h | (norm_num; all_goals linarith)

theorem TableRow.allocation {b j : ℕ} {a : ℝ} (ha : TableRow a b) (hj : 100 ≤ j) :
    Allocation b a j (paperR b j) (paperL b j a) := choose_exact ha.valid hj

theorem Allocation.count_pos {b l r j : ℕ} {a : ℝ} (h : Allocation b a j r l) :
    0 < Active.blockCount b l r := by
  exact_mod_cast Strong.count_pos (by have := h.hb; omega : 1 ≤ b)
    h.hlr.le (by have := h.hn; rw [mul_assoc] at this; omega)

/-- Combine (27), (28) and the explicit rounding, for any eligible row. -/
theorem table_bound {R : Entry → ℝ} (φ : Order.Point R) (e : Entry)
    {b : ℕ} (ha : TableRow e.a b) (hj : 100 ≤ e.J) :
    e.scale/17 - 689 ≤ e.gap (log (R e)) := by
  have h := ha.allocation hj
  have hc := Order.credit_core φ e h.hn h.count_pos h.prob h.hj
  change e.Credit _ (size b (paperL b e.J e.a) (paperR b e.J) e.J)
    (bid b (paperL b e.J e.a) (paperR b e.J)) at hc
  have hp := paper_loss hc h.small
  have hm := h.paper_margin hj
  unfold Entry.scale
  unfold charge at hm
  simp only [div_eq_mul_inv] at hp hm ⊢
  linarith

end SpechtRankSeparation.Effective
