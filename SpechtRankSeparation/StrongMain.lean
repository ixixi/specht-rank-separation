module
public import SpechtRankSeparation.Main
public import SpechtRankSeparation.Strong
/-! A single matrix point and a constant simultaneous for all such points. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong

theorem positive {R : Entry → ℝ} (φ : MatrixPoint R) (e : Entry) : 0 < R e := by
  obtain ⟨L,W,I,hL,hW,hI,h,hl,hw,_,_⟩ := six e.J
  have hf := e.fits_under (six_under e)
  obtain ⟨k,hk,ht⟩ := extend_minor e hf h
  have hp := Nat.choose_pos (show e.t-2*e.J ≤ e.N-6*e.J by have := hf.2; omega)
  have hk' : 0 < k := by omega
  have hm := minor_price φ e ht
  rw [Fintype.card_prod,Fintype.card_fin] at hm
  exact pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hm) (by positivity)

def Fixed (R : Entry → ℝ) : Prop := Nonempty (MatrixPoint R) ∧ ∀ e, R e ≤ arank e

theorem arank_fixed (h : MatrixPoint arank) : Fixed arank :=
  ⟨⟨h⟩,fun _ => le_rfl⟩

theorem all_bounds :
    ∃ C : ℝ, ∀ R : Entry → ℝ, Fixed R → ∀ e : Entry, ∀ S : ℝ, R e ≤ S → S ≤ symRank e →
      0 < S / e.dim ∧ 5/72 * e.scale - C ≤ log (S / e.dim) ∧
        log (S / e.dim) ≤ e.scale + log 2 := by
  obtain ⟨C,hC⟩ := uniform_bound
  refine ⟨C,?_⟩
  rintro R ⟨⟨φ⟩,h⟩ e S hs hs'
  obtain ⟨_,_,_,_,hu⟩ := rank_bounds e
  have hp := positive φ e
  have hsp := hp.trans_le hs
  have htp : (0:ℝ) < e.t := by exact_mod_cast e.ht
  have hr := div_pos e.posN htp
  refine ⟨div_pos hsp e.dim_pos,?_,?_⟩
  · rw [log_div hsp.ne' e.dim_pos.ne']
    exact (hC R φ e).trans (sub_le_sub (log_le_log hp hs) le_rfl)
  · rw [log_div hsp.ne' e.dim_pos.ne',Entry.scale,Entry.a, one_div,inv_div]
    have h := log_le_log hsp (hs'.trans hu)
    rw [log_mul (mul_pos (by norm_num) e.dim_pos).ne' (pow_pos hr _).ne',
      log_mul (by norm_num) e.dim_pos.ne', log_pow] at h
    linarith

theorem separation :
    ∃ C : ℝ, ∀ R : Entry → ℝ, Fixed R → ∀ e : Entry,
      ThreeInjective (T e.N e.t e.J e.c) ∧
      5/72 * scale₂ e - C ≤ logb 2 (R e / e.dim) ∧
      logb 2 (R e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨C,hC⟩ := all_bounds
  refine ⟨C / log 2,?_⟩
  intro R hR e
  obtain ⟨hinj,hd,ha,hs,_⟩ := rank_bounds e
  have hr := positive hR.1.some e
  have hra := hR.2 e
  have hp := e.dim_pos.trans_le hd
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  have hlo := (hC R hR e (R e) le_rfl (hra.trans (ha.trans hs))).2.1
  have hhi := (hC R hR e (symRank e) (hra.trans (ha.trans hs)) le_rfl).2.2
  rw [scale_base, ← log_div_log, ← log_div_log, ← log_div_log, ← log_div_log]
  refine ⟨hinj,?_,?_,?_,?_,?_⟩
  · field_simp
    linarith
  · exact div_le_div_of_nonneg_right
      (log_le_log (div_pos hr e.dim_pos) (div_le_div_of_nonneg_right hra e.dim_pos.le)) h₂.le
  · exact div_le_div_of_nonneg_right
      (log_le_log (div_pos hp e.dim_pos) (div_le_div_of_nonneg_right ha e.dim_pos.le)) h₂.le
  · exact div_le_div_of_nonneg_right
      (log_le_log (div_pos (hp.trans_le ha) e.dim_pos)
        (div_le_div_of_nonneg_right hs e.dim_pos.le)) h₂.le
  · field_simp
    linarith

theorem separation_invariant :
    ∃ C : ℝ, ∀ R : Entry → ℝ, Fixed R → ∀ {N t : ℕ}, 1 ≤ t → 3*t ≤ N →
      Module.finrank ℂ (Invariants N t) = t/2+1 →
      ∀ f : Invariants N t, f ≠ 0 →
      ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      5/72 * scale₂ e - C ≤ logb 2 (R e / e.dim) ∧
      logb 2 (R e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨C,hC⟩ := separation
  refine ⟨C,?_⟩
  intro R hR N t ht hn hd f hf
  obtain ⟨e,hN,ht',he⟩ := entry_of_invariant ht hn hd f hf
  refine ⟨e,hN,ht',he,?_,(hC R hR e).2⟩
  subst N t
  rw [← he]
  exact (hC R hR e).1

theorem normalized {R : Entry → ℝ} (hR : Fixed R)
    (S : Entry → ℝ) (h : ∀ e, R e ≤ S e ∧ S e ≤ symRank e) :
    (∀ e, 0 < ratio S e) ∧ RatioBounds (ratio S) := by
  obtain ⟨C,hC⟩ := all_bounds
  refine ⟨fun e => (hC R hR e _ (h e).1 (h e).2).1,C,?_⟩
  intro e
  obtain ⟨_,hl,hu⟩ := hC R hR e _ (h e).1 (h e).2
  refine ⟨?_,hu⟩
  have hs : 0 ≤ e.scale :=
    mul_nonneg (Nat.cast_nonneg _) (log_nonneg ((one_le_div e.posa).mpr (by linarith [e.a_le])))
  unfold ratio
  linarith

/-- Boundedness and divergence, in the same base as the main inequality. -/
theorem ratio_scales {V : Entry → ℝ} (hV : Fixed V)
    (R : Entry → ℝ) (h : ∀ e, V e ≤ R e ∧ R e ≤ symRank e) (x : ℕ → Entry) :
    (BddAbove (Set.range fun n => ratio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => ratio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) := by
  obtain ⟨hp,hr⟩ := normalized hV R h
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  rw [ratio_bounded_iff hp hr x,ratio_tends_iff hp hr x]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rintro ⟨M,hM⟩
    refine ⟨M/log 2,?_⟩
    rintro _ ⟨n,rfl⟩
    simp only [scale_base]
    exact div_le_div_of_nonneg_right (hM (Set.mem_range_self n)) h₂.le
  · rintro ⟨M,hM⟩
    refine ⟨M*log 2,?_⟩
    rintro _ ⟨n,rfl⟩
    apply (div_le_iff₀ h₂).mp
    rw [← scale_base]
    exact hM (Set.mem_range_self n)
  · intro h
    simpa only [scale_base,div_eq_mul_inv] using h.atTop_mul_const (inv_pos.mpr h₂)
  · intro h
    apply (h.atTop_mul_const h₂).congr'
    filter_upwards with n
    rw [scale_base,div_mul_cancel₀ _ h₂.ne']

/-- A single family of pure terms serves all three ranks. -/
theorem slow_all {V : Entry → ℝ} (hV : Fixed V)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (B : ℕ → ℝ) (h : Tendsto B atTop atTop) :
    ∃ x : ℕ → Entry,
      (∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = ⌊a*n⌋₊ ∧
        ∀ j, (x n).c j = if j = (x n).J then 1 else 0) ∧
      Tendsto (fun n => (x n).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n).J) atTop atTop ∧
      Tendsto (fun n => ((x n).J:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ R : Entry → ℝ, (∀ e, V e ≤ R e ∧ R e ≤ symRank e) →
        Tendsto (fun n => ratio R (x n)) atTop atTop ∧
          ∀ᶠ n in atTop, ratio R (x n) ≤ B n := by
  obtain ⟨x,h₁,h₂,h₃,h₄,h₅⟩ := slow_separation ha ha' B h
  refine ⟨x,h₁,h₂,h₃,h₄,?_⟩
  intro R hR
  obtain ⟨hp,hr⟩ := normalized hV R hR
  exact h₅ _ hp hr

end SpechtRankSeparation.Strong
