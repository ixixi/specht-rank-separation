module

public import SpechtRankSeparation.Main

/-! The exponents of the first and last layers at density one third.
Only the lower bound at the last layer uses the boundary input. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology
namespace SpechtRankSeparation.Sharp

theorem flag_total (N t J : ℕ) (ht : t+J ≤ N) : flagSum N t J ≤ 2^N := by
  rw [flagSum, ← Nat.sum_range_choose]
  have h : Set.InjOn (t+·) (range (J+1) : Set ℕ) := fun _ _ _ _ he => Nat.add_left_cancel he
  rw [← sum_image h]
  apply sum_le_sum_of_subset
  intro a ha
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  rw [mem_range]
  have := mem_range.mp hi
  omega

theorem upper (e : Entry) : symRank e ≤ flagSum e.N e.t e.J :=
  Nat.cast_le.mpr (Nat.sInf_le (s := {n | Cubes e n})
    (cube_expansion (Bernoulli.triangle e.hN) e.hj e.c))

theorem last (B : BoundaryInput) (e : Entry) (hn : e.N = 6*e.J) :
    6*e.J*log 2 - B.C*√(e.J*log (e.J+1)) ≤ log (arank e) ∧
    log (arank e) ≤ log (rank e) ∧ log (rank e) ≤ log (symRank e) ∧
    log (symRank e) ≤ 6*e.J*log 2 := by
  have ht := e.ht
  have hN := e.hN
  obtain ⟨_,hd,ha,hs,_⟩ := rank_bounds e
  have hp := e.dim_pos.trans_le hd
  refine ⟨(B.lower e (by omega)).trans (log_le_log (B.positive e) (B.upper e)),
    log_le_log hp ha,log_le_log (hp.trans_le ha) hs,?_⟩
  have hh := log_le_log ((hp.trans_le ha).trans_le hs) ((upper e).trans
    (Nat.cast_le.mpr (flag_total e.N e.t e.J (by omega))))
  simpa [hn,log_pow] using hh

theorem first (e : Entry) (hn : e.N = 3*e.t) (hj : e.J = 0) :
    e.N * binEntropy (1/3) - log e.t/2 - 2 - log 2 ≤ log (arank e) ∧
    log (arank e) ≤ log (rank e) ∧ log (rank e) ≤ log (symRank e) ∧
    log (symRank e) ≤ e.N * binEntropy (1/3) := by
  have ht := e.ht
  have hN := e.hN
  obtain ⟨_,hd,ha,hs,_⟩ := rank_bounds e
  have hp := e.dim_pos.trans_le hd
  have ha' : (e.t:ℝ)/e.N = 1/3 := (div_eq_iff e.posN.ne').mpr (by
    rw [hn]; push_cast; ring)
  refine ⟨?_,log_le_log hp ha,log_le_log (hp.trans_le ha) hs,?_⟩
  · have hc := (log_choose_bounds (show 2*e.t ≤ e.N by omega)).1
    rw [ha'] at hc
    have he := log_nat_mono (choose_le_twice_d ht hN)
    rw [Nat.cast_mul,Nat.cast_ofNat,log_mul (by norm_num) (show (d e.N e.t:ℝ) ≠ 0 from e.dim_pos.ne')] at he
    change log (e.N.choose e.t) ≤ log 2 + log e.dim at he
    linarith [log_le_log e.dim_pos hd]
  have h := log_le_log ((hp.trans_le ha).trans_le hs) (upper e)
  simp only [flagSum,hj,zero_add,sum_range_one,add_zero] at h
  have h' := log_choose_entropy (N := e.N) ht (by omega)
  rw [← ha']; exact h.trans h'

theorem last_exponent (B : BoundaryInput) (x : ℕ → Entry) {R : Entry → ℝ}
    (hr : ∀ e, arank e ≤ R e ∧ R e ≤ symRank e)
    (hn : ∀ᶠ i in atTop, (x i).N = 6*(x i).J) (hj : Tendsto (fun i => (x i).J) atTop atTop) :
    Tendsto (fun i => logb 2 (R (x i)) / (x i).N) atTop (𝓝 1) := by
  obtain ⟨f,hf,hl⟩ := boundary_estimate B
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).sub ((hf.comp hj).div_const (6*log 2))
  simp only [zero_div,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [hn,hj.eventually (eventually_ge_atTop 1)] with i hi h
    have h₁ := (hl (x i) h).trans (log_le_log
      ((x i).dim_pos.trans_le (rank_bounds (x i)).2.1) (hr (x i)).1)
    have h₂ : 0 < ((x i).J:ℝ) := by positivity
    simp only [Function.comp_apply,← log_div_log,hi,Nat.cast_mul,Nat.cast_ofNat]
    field_simp
    linarith
  · filter_upwards [hn] with i hi
    have h₁ := (log_le_log (((x i).dim_pos.trans_le (rank_bounds (x i)).2.1).trans_le
      (hr (x i)).1) (hr (x i)).2).trans (last B (x i) hi).2.2.2
    rw [← log_div_log,div_le_iff₀ (x i).posN,hi,Nat.cast_mul,Nat.cast_ofNat,div_le_iff₀ hp]
    linarith

theorem first_exponent (x : ℕ → Entry) {R : Entry → ℝ}
    (hr : ∀ e, arank e ≤ R e ∧ R e ≤ symRank e)
    (hn : ∀ᶠ i in atTop, (x i).N = 3*(x i).t ∧ (x i).J = 0)
    (ht : Tendsto (fun i => (x i).t) atTop atTop) :
    Tendsto (fun i => logb 2 (R (x i)) / (x i).N) atTop (𝓝 (binEntropy (1/3) / log 2)) := by
  have hp : 0 < log 2 := log_pos (by norm_num)
  have hs := (log_nat_small.comp ht).div_const 2
  have hc := (natCast_grows.const_div_atTop (2+log 2)).comp ht
  have hh := (tendsto_const_nhds (x := binEntropy (1/3) / log 2)).sub
    ((hs.add hc).div_const (3*log 2))
  simp only [zero_div,add_zero,sub_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hh tendsto_const_nhds ?_ ?_
  · filter_upwards [hn] with i hi
    have h₁ := (first (x i) hi.1 hi.2).1.trans (log_le_log
      ((x i).dim_pos.trans_le (rank_bounds (x i)).2.1) (hr (x i)).1)
    have h₂ : 0 < ((x i).t:ℝ) := by exact_mod_cast (x i).ht
    simp only [Function.comp_apply,← log_div_log,hi.1,Nat.cast_mul,Nat.cast_ofNat] at h₁ ⊢
    field_simp
    linarith
  · filter_upwards [hn] with i hi
    have h₁ := (log_le_log (((x i).dim_pos.trans_le (rank_bounds (x i)).2.1).trans_le
      (hr (x i)).1) (hr (x i)).2).trans (first (x i) hi.1 hi.2).2.2.2
    rw [← log_div_log]
    have := (x i).posN
    field_simp
    linarith

end SpechtRankSeparation.Sharp
