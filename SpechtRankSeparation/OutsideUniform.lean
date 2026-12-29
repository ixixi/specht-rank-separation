module

public import SpechtRankSeparation.OutsideBounds

/-! Rank separation up to density 17/50. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Outside

theorem uniform (φ : Matrix) (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Data, e.scale / 17 - C ≤ log (arank e) - log e.dim := by
  obtain ⟨C,hC⟩ := Strong.uniform_bound
  obtain ⟨D,hD⟩ := outer φ hB
  refine ⟨max C D,?_⟩
  intro e
  rcases le_total e.N (3*e.t) with h|h
  · exact le_trans (sub_le_sub_left (le_max_right _ _) _) (hD e h)
  let b : Entry := ⟨e.N,e.t,e.J,e.c,e.ht,h,e.hj,e.top⟩
  have hb := hC _ φ.toMatrixPoint b
  rw [Entry.gap,Entry.scale,Entry.a,one_div,inv_div] at hb
  change 5/72 * e.scale - C ≤ log (arank e) - log e.dim at hb
  linarith [e.nonneg,le_max_left C D]

def RatioBounds (ρ : Data → ℝ) : Prop :=
  ∃ C : ℝ, ∀ e : Data, e.scale/17 - C ≤ Real.log (ρ e) ∧
    Real.log (ρ e) ≤ e.scale + Real.log (33/16)

theorem ratio_bounded_iff {ρ : Data → ℝ} (hpos : ∀ e, 0 < ρ e) (hmain : RatioBounds ρ)
    (x : ℕ → Data) :
    BddAbove (Set.range fun n => ρ (x n)) ↔ BddAbove (Set.range fun n => (x n).scale) := by
  obtain ⟨C,hC⟩ := hmain
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨17 * (log M + C),?_⟩
    rintro _ ⟨n,rfl⟩
    have hm := Real.log_le_log (hpos (x n)) (hM (Set.mem_range_self n))
    linarith [(hC (x n)).1]
  · rintro ⟨M,hM⟩
    refine ⟨exp (M + log (33/16)),?_⟩
    rintro _ ⟨n,rfl⟩
    apply (Real.log_le_iff_le_exp (hpos (x n))).mp
    exact (hC (x n)).2.trans (add_le_add_left (hM (Set.mem_range_self n)) _)

theorem ratio_tends_iff {ρ : Data → ℝ} (hpos : ∀ e, 0 < ρ e) (hmain : RatioBounds ρ)
    (x : ℕ → Data) :
    Tendsto (fun n => ρ (x n)) atTop atTop ↔
      Tendsto (fun n => (x n).scale) atTop atTop := by
  obtain ⟨C,hC⟩ := hmain
  constructor
  · intro ht
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (M + log (33/16)))]
      with n hn
    simp only [Function.comp_apply] at hn
    linarith [(hC (x n)).2]
  · intro ht
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [ht.eventually (eventually_ge_atTop (17 * (log (max 1 M) + C)))] with n hn
    refine (le_max_right 1 M).trans ?_
    exact (Real.log_le_log_iff (by positivity : 0 < max 1 M) (hpos (x n))).mp
      (by linarith [(hC (x n)).1])

def normRatio (R : Data → ℝ) (e : Data) := R e / e.dim

def scale₂ (e : Data) := e.J * logb 2 ((e.N:ℝ)/e.t)

theorem scale_base (e : Data) : scale₂ e = e.scale/log 2 := by
  rw [scale₂, ← log_div_log, Data.scale, mul_div_assoc]

theorem all_bounds (hM : Matrix)
    (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Data, ∀ S : ℝ, arank e ≤ S → S ≤ symRank e →
      0 < S / e.dim ∧ e.scale/17 - C ≤ log (S / e.dim) ∧
        log (S / e.dim) ≤ e.scale + log (33/16) := by
  obtain ⟨C,hC⟩ := uniform hM hB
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
  · rw [log_div hsp.ne' e.dim_pos.ne',Data.scale]
    have h := log_le_log hsp (hs'.trans hu)
    rw [log_mul (mul_pos (by norm_num) e.dim_pos).ne' (pow_pos hr _).ne',
      log_mul (by norm_num) e.dim_pos.ne', log_pow] at h
    linarith

/-- The constant is chosen before the entire tuple (N,t,J,c). -/
theorem separation (hM : Matrix)
    (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Data,
      ThreeInjective (T e.N e.t e.J e.c) ∧
      scale₂ e / 17 - C ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + logb 2 (33/16) := by
  obtain ⟨C,hC⟩ := all_bounds hM hB
  refine ⟨C / log 2,?_⟩
  intro e
  obtain ⟨hinj,hd,ha,hs,_⟩ := rank_bounds e
  have hp := e.dim_pos.trans_le hd
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  have hlo := (hC e (arank e) le_rfl (ha.trans hs)).2.1
  have hhi := (hC e (symRank e) (ha.trans hs) le_rfl).2.2
  rw [scale_base, ← log_div_log, ← log_div_log, ← log_div_log, ← log_div_log]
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
theorem separation_invariant (hM : Matrix)
    (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ {N t : ℕ}, 1 ≤ t → 50*t ≤ 17*N →
      Module.rank ℂ (Invariants N t) = length N t →
      ∀ f : Invariants N t, f ≠ 0 →
      ∃ e : Data, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      scale₂ e / 17 - C ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + logb 2 (33/16) := by
  obtain ⟨C,hC⟩ := separation hM hB
  refine ⟨C,?_⟩
  intro N t ht hn hd f hf
  obtain ⟨j,c,hj,hc,he⟩ := expand hd f hf
  let e : Data := ⟨N,t,j,c,ht,hn,hj,hc⟩
  exact ⟨e,rfl,rfl,he,by rw [← he];exact (hC e).1,(hC e).2⟩

theorem normalized (hM : Matrix)
    (hB : BoundaryInput)
    (R : Data → ℝ) (h : R = arank ∨ R = rank ∨ R = symRank) :
    (∀ e, 0 < normRatio R e) ∧ RatioBounds (normRatio R) := by
  obtain ⟨C,hC⟩ := all_bounds hM hB
  have he (e : Data) : arank e ≤ R e ∧ R e ≤ symRank e := by
    obtain ⟨_,_,ha,hs,_⟩ := rank_bounds e
    rcases h with rfl|rfl|rfl
    · exact ⟨le_rfl,ha.trans hs⟩
    · exact ⟨ha,hs⟩
    · exact ⟨ha.trans hs,le_rfl⟩
  exact ⟨fun e => (hC e _ (he e).1 (he e).2).1,C,fun e => (hC e _ (he e).1 (he e).2).2⟩


/-- Boundedness and divergence, in the same base as the main inequality. -/
theorem ratio_scales (hM : Matrix)
    (hB : BoundaryInput)
    (R : Data → ℝ) (h : R = arank ∨ R = rank ∨ R = symRank) (x : ℕ → Data) :
    (BddAbove (Set.range fun n => normRatio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => normRatio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) := by
  obtain ⟨hp,hr⟩ := normalized hM hB R h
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

end SpechtRankSeparation.Outside
