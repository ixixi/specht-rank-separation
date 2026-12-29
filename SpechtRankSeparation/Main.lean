module

public import SpechtRankSeparation.Rank
public import SpechtRankSeparation.BlockBasis
public import SpechtRankSeparation.BlockPrice
public import SpechtRankSeparation.Corollaries

/-! Main estimates with the external inputs kept explicit. -/
@[expose] public section
noncomputable section
open Real Filter Topology

namespace SpechtRankSeparation

/-- Input B1 from the balanced-partition argument. The same function and
constant are used for all sizes and coefficient vectors. The function need
not be the matrix point used for the interior. -/
structure BoundaryInput where
  value : ∀ (n t : ℕ), Array3 (Harmonic n t) → ℝ
  C : ℝ
  positive : ∀ e : Entry, 0 < value e.N e.t (T e.N e.t e.J e.c)
  upper : ∀ e : Entry, value e.N e.t (T e.N e.t e.J e.c) ≤ arank e
  lower : ∀ e : Entry, 1 ≤ e.J → 6*e.J*log 2 - C*√(e.J*log (e.J+1)) ≤ log (value e.N e.t (T e.N e.t e.J e.c))

theorem boundary_estimate (h : BoundaryInput) : Boundary (fun e => log (arank e)) := by
  refine ⟨fun j => h.C*√(j*log (j+1)),?_,fun e hj =>
    (h.lower e hj).trans (log_le_log (h.positive e) (h.upper e))⟩
  have h₁ := log_nat_small.comp (tendsto_add_atTop_nat 1)
  have h₂ := (natCast_grows.const_div_atTop 1).const_add 1
  have h₃ := (h₁.mul h₂).sqrt.const_mul h.C
  simp only [zero_mul,sqrt_zero,mul_zero] at h₃
  apply h₃.congr'
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hp : (0:ℝ) < j := by positivity
  simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
  have he : log ((j:ℝ)+1)/(j+1)*(1+1/j) = j*log (j+1)/(j:ℝ)^2 := by field_simp
  rw [he, sqrt_div (mul_nonneg hp.le (log_nonneg (by linarith))), sqrt_sq hp.le, mul_div_assoc]

theorem Entry.dim_pos (e : Entry) : (0:ℝ) < e.dim := by
  exact_mod_cast d_pos e.ht e.hN

def ratio (R : Entry → ℝ) (e : Entry) := R e / e.dim

def scale₂ (e : Entry) := e.J * logb 2 ((e.N:ℝ)/e.t)

theorem scale_base (e : Entry) : scale₂ e = e.scale/log 2 := by
  rw [scale₂, ← log_div_log, Entry.scale, Entry.a, one_div, inv_div, mul_div_assoc]

theorem all_bounds (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Entry, ∀ S : ℝ, arank e ≤ S → S ≤ symRank e →
      0 < S / e.dim ∧ e.scale/17 - C ≤ log (S / e.dim) ∧
        log (S / e.dim) ≤ e.scale + log 2 := by
  have hflat : ∀ e : Entry, 0 ≤ e.gap (log (arank e)) :=
    fun e => sub_nonneg.mpr (log_le_log e.dim_pos (rank_bounds e).2.1)
  obtain ⟨C,hC⟩ := uniform_bound hL hflat (pair_credit hM) (Fourier.block_credit hM)
    (boundary_estimate hB)
  refine ⟨C,?_⟩
  intro e S hs hs'
  obtain ⟨_,hd,_,_,hu⟩ := rank_bounds e
  have hp := e.dim_pos.trans_le hd
  have hsp := hp.trans_le hs
  have htp : (0:ℝ) < e.t := by exact_mod_cast e.ht
  have hr := div_pos e.posN htp
  refine ⟨div_pos hsp e.dim_pos,?_,?_⟩
  · rw [log_div hsp.ne' e.dim_pos.ne']
    exact (hC e).trans (sub_le_sub_right (log_le_log hp hs) _)
  · rw [log_div hsp.ne' e.dim_pos.ne',Entry.scale,Entry.a, one_div,inv_div]
    have h := log_le_log hsp (hs'.trans hu)
    rw [log_mul (mul_pos (by norm_num) e.dim_pos).ne' (pow_pos hr _).ne',
      log_mul (by norm_num) e.dim_pos.ne', log_pow] at h
    linarith

/-- The constant is chosen before the entire tuple (N,t,J,c). -/
theorem separation (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Entry,
      ThreeInjective (T e.N e.t e.J e.c) ∧
      scale₂ e / 17 - C ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨C,hC⟩ := all_bounds hM hL hB
  refine ⟨C / log 2,?_⟩
  intro e
  obtain ⟨hinj,hd,ha,hs,_⟩ := rank_bounds e
  have hp := e.dim_pos.trans_le hd
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  have hlo := (hC e (arank e) le_rfl (ha.trans hs)).2.1
  have hhi := (hC e (symRank e) (ha.trans hs) le_rfl).2.2
  rw [scale_base, ← log_div_log, ← log_div_log, ← log_div_log]
  refine ⟨hinj,?_,?_,?_,?_⟩
  · field_simp
    linarith
  · exact div_le_div_of_nonneg_right
      (log_le_log (div_pos hp e.dim_pos) (div_le_div_of_nonneg_right ha e.dim_pos.le)) h₂.le
  · exact div_le_div_of_nonneg_right
      (log_le_log (div_pos (hp.trans_le ha) e.dim_pos)
        (div_le_div_of_nonneg_right hs e.dim_pos.le)) h₂.le
  · field_simp
    linarith

/-- The separate invariant-space input is only needed to find an expansion
when none is given. The same constant is chosen before all dimensions. -/
theorem separation_invariant (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ {N t : ℕ}, 1 ≤ t → 3*t ≤ N →
      Module.finrank ℂ (Invariants N t) = t/2+1 →
      ∀ f : Invariants N t, f ≠ 0 →
      ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      scale₂ e / 17 - C ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨C,hC⟩ := separation hM hL hB
  refine ⟨C,?_⟩
  intro N t ht hn hd f hf
  obtain ⟨e,hN,ht',he⟩ := entry_of_invariant ht hn hd f hf
  refine ⟨e,hN,ht',he,?_,(hC e).2⟩
  subst N t
  rw [← he]
  exact (hC e).1

theorem normalized (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput)
    (R : Entry → ℝ) (h : R = arank ∨ R = rank ∨ R = symRank) :
    (∀ e, 0 < ratio R e) ∧ RatioBounds (ratio R) := by
  obtain ⟨C,hC⟩ := all_bounds hM hL hB
  have he (e : Entry) : arank e ≤ R e ∧ R e ≤ symRank e := by
    obtain ⟨_,_,ha,hs,_⟩ := rank_bounds e
    rcases h with rfl|rfl|rfl
    · exact ⟨le_rfl,ha.trans hs⟩
    · exact ⟨ha,hs⟩
    · exact ⟨ha.trans hs,le_rfl⟩
  exact ⟨fun e => (hC e _ (he e).1 (he e).2).1,C,fun e => (hC e _ (he e).1 (he e).2).2⟩


/-- Boundedness and divergence, in the same base as the main inequality. -/
theorem ratio_scales (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput)
    (R : Entry → ℝ) (h : R = arank ∨ R = rank ∨ R = symRank) (x : ℕ → Entry) :
    (BddAbove (Set.range fun n => ratio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => ratio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) := by
  obtain ⟨hp,hr⟩ := normalized hM hL hB R h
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
theorem slow_all (hM : MatrixPoint arank)
    (hL : Active.LatticeLocalLimit) (hB : BoundaryInput)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (B : ℕ → ℝ) (h : Tendsto B atTop atTop) :
    ∃ x : ℕ → Entry,
      (∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = ⌊a*n⌋₊ ∧
        ∀ j, (x n).c j = if j = (x n).J then 1 else 0) ∧
      Tendsto (fun n => (x n).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n).J) atTop atTop ∧
      Tendsto (fun n => ((x n).J:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ R : Entry → ℝ, R = arank ∨ R = rank ∨ R = symRank →
        Tendsto (fun n => ratio R (x n)) atTop atTop ∧
          ∀ᶠ n in atTop, ratio R (x n) ≤ B n := by
  obtain ⟨x,h₁,h₂,h₃,h₄,h₅⟩ := slow_separation ha ha' B h
  refine ⟨x,h₁,h₂,h₃,h₄,?_⟩
  intro R hR
  obtain ⟨hp,hr⟩ := normalized hM hL hB R hR
  exact h₅ _ hp hr

end SpechtRankSeparation
