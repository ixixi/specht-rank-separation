module

public import SpechtRankSeparation.OutsideEntropy
public import SpechtRankSeparation.Strong

/-! Quantitative estimates on both sides of the cutoff \(6J/N=47/50\). -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Outside

def Data.scale (e : Data) := e.J * log ((e.N:ℝ)/e.t)

lemma Data.dim_pos (e : Data) : (0 : ℝ) < e.dim := by exact_mod_cast e.pos
lemma Data.posN (e : Data) : (0 : ℝ) < e.N := by
  exact_mod_cast show 0 < e.N by have := e.ht; have := e.hN; omega

lemma Data.scale_le (e : Data) (ha : e.N ≤ 3*e.t) : e.scale ≤ e.J * log 3 := by
  have ht : 0 < (e.t:ℝ) := by exact_mod_cast e.ht
  exact mul_le_mul_of_nonneg_left (log_le_log (div_pos e.posN ht)
    ((div_le_iff₀ ht).mpr (by exact_mod_cast ha))) (by positivity)

lemma Data.nonneg (e : Data) : 0 ≤ e.scale := by
  have ht : 0 < (e.t:ℝ) := by exact_mod_cast e.ht
  exact mul_nonneg (by positivity) (log_nonneg ((one_le_div ht).mpr
    (by exact_mod_cast show e.t ≤ e.N by have := e.hN; omega)))

lemma Data.ld (e : Data) : log e.dim ≤ log (e.N.choose e.t) :=
  log_nat_mono (Nat.sub_le _ _)

theorem Data.dimension_ratio (e : Data) :
    ((e.N.choose e.t:ℝ)/e.dim = ((e.N:ℝ)-e.t+1)/(e.N-2*e.t+1:ℝ)) ∧
    ((e.N:ℝ)-e.t+1)/(e.N-2*e.t+1:ℝ) ≤ (1-(e.t:ℝ)/e.N)/(1-2*((e.t:ℝ)/e.N)) ∧
    (1-(e.t:ℝ)/e.N)/(1-2*((e.t:ℝ)/e.N)) ≤ 33/16 := by
  have ht := e.ht
  have hn := e.hN
  have hN := e.posN
  have hr : 50*(e.t:ℝ) ≤ 17*e.N := by exact_mod_cast hn
  have h₁ : 0 < (e.N:ℝ)-2*e.t := by linarith
  have h₂ : 0 < (e.N:ℝ)-2*e.t+1 := by linarith
  have he : (1-(e.t:ℝ)/e.N)/(1-2*((e.t:ℝ)/e.N)) = ((e.N:ℝ)-e.t)/(e.N-2*e.t:ℝ) := by
    have ha : 0 < 1-2*((e.t:ℝ)/e.N) := by
      rw [← mul_div_assoc,sub_pos,div_lt_iff₀ hN]
      linarith
    rw [div_eq_div_iff ha.ne' h₁.ne']
    field_simp
  rw [he]
  refine ⟨?_,(div_le_div_iff₀ h₂ h₁).mpr (by nlinarith [Nat.cast_nonneg (α:=ℝ) e.t]),
    (div_le_iff₀ h₁).mpr (by linarith)⟩
  have h := Nat.choose_succ_right_eq e.N (e.t-1)
  rw [Nat.sub_add_cancel ht,show e.N-(e.t-1) = e.N-e.t+1 by omega] at h
  have hc : ↑(e.N.choose e.t)*(e.t:ℝ) =
      ↑(e.N.choose (e.t-1))*↑(e.N-e.t+1:ℕ) := by exact_mod_cast h
  rw [Nat.cast_add,Nat.cast_sub (by omega),Nat.cast_one] at hc
  have hd := e.pos
  unfold Data.dim d at hd
  simp only [show e.t ≠ 0 by omega,↓reduceIte] at hd
  apply (div_eq_div_iff e.dim_pos.ne' h₂.ne').mpr
  unfold Data.dim d
  simp only [show e.t ≠ 0 by omega,↓reduceIte]
  rw [Nat.cast_sub (by omega)]
  linarith

theorem Data.remainder (e : Data) :
    6*e.J ≤ e.N ∧ 2*(e.t-2*e.J) ≤ e.N-6*e.J ∧
    (2*(e.t-2*e.J) = e.N-6*e.J → (e.t-2*e.J)%2 = 0) := by
  obtain ⟨hj,hn,hp⟩ := length_iff.mp e.size
  omega

theorem Data.middle_fits (e : Data) (hu : 50*(6*e.J) ≤ 47*e.N) : e.fits (6*e.J) := by
  have := e.hN
  have := e.hj
  exact ⟨e.remainder.1, by omega⟩

/-- Before the convexity estimate, with the same price as in the
weighted comparison. The two half-logarithms cancel in the favorable direction. -/
theorem Priced.middle {R : Entry → ℝ} {φ : MatrixPoint R} {V : Data → ℝ}
    (hV : Priced φ V) (e : Data) (ha : e.N ≤ 3*e.t) (hu : 50*(6*e.J) ≤ 47*e.N)
    (h : Strong.Supply (6*e.J) e.J (6*e.J*(binEntropy (1/3) + 5/432 * log 3))) :
    0 < V e ∧
    6*e.J*(binEntropy (1/3) + 5/432*log 3) +
      (e.N-6*e.J:ℝ)*binEntropy (((e.t:ℝ)-2*e.J)/(e.N-6*e.J)) -
      e.N*binEntropy ((e.t:ℝ)/e.N) - (4 + 1800*log 2) ≤ log (V e) - log e.dim := by
  have hn := e.hN
  have hj := e.hj
  have hf := e.middle_fits hu
  obtain ⟨hpos,hprice⟩ := hV.lower e h hf
  have h₁ := (log_choose_bounds (show 2*e.t ≤ e.N by omega)).2
  have h₂ := (log_choose_bounds (show 2*(e.t-2*e.J) ≤ e.N-6*e.J by omega)).1
  have h₃ := log_nat_mono (Nat.sub_le e.t (2*e.J))
  rw [Nat.cast_sub hf.1,Nat.cast_sub hj] at h₂
  rw [Nat.cast_sub hj] at h₃
  push_cast at h₂ h₃
  exact ⟨hpos,by linarith only [e.ld,h₁,h₂,h₃,hprice]⟩

theorem middle (φ : Matrix) (e : Data) (ha : e.N ≤ 3*e.t) (hu : 50*(6*e.J) ≤ 47*e.N)
    (h : Strong.Supply (6*e.J) e.J (6*e.J*(binEntropy (1/3) + 5/432 * log 3))) :
    e.scale / 17 - (4 + 1800*log 2) ≤ log (arank e) - log e.dim := by
  obtain ⟨hpos,hprice⟩ := φ.priced.middle e ha hu h
  have hg := entropy_loss (t := e.t) (J := e.J) e.posN (by exact_mod_cast ha)
    (by exact_mod_cast e.hN) (by positivity) (by exact_mod_cast hu)
  linarith only [e.scale_le ha,hg,hprice,log_le_log hpos (φ.bound e)]

theorem large_index (e : Data) (ha : e.N ≤ 3*e.t) (hu : 47*e.N ≤ 50*(6*e.J))
    {f : ℕ → ℝ} (hh : ∀ b : Entry, 1 ≤ b.J → 6*b.J*log 2 - f b.J ≤ log (SpechtRankSeparation.arank b))
    (hj : 1 ≤ e.J) (hsmall : f e.J/e.J ≤ 6/10000) :
    e.scale / 17 ≤ log (arank e) - log e.dim := by
  obtain ⟨b,_,_,he,hb⟩ := boundary_minor e hj
  have hr := log_le_log (b.dim_pos.trans_le (SpechtRankSeparation.rank_bounds b).2.1) hb
  have hprice := (hh b (he.symm ▸ hj)).trans hr
  rw [he] at hprice
  have hn := e.hN
  have ht := e.ht
  have h₁ := (e.ld.trans (log_choose_entropy ht (show e.t < e.N by omega)))
  have h₂ : (e.t:ℝ)/e.N ≤ 17/50 := (div_le_iff₀ e.posN).mpr (by
    linarith [show 50*(e.t:ℝ) ≤ 17*e.N by exact_mod_cast hn])
  have h₃ := binEntropy_strictMonoOn.monotoneOn
    (show (e.t:ℝ)/e.N ∈ Set.Icc (0:ℝ) (2⁻¹) from ⟨by positivity,by linarith⟩)
    (show (17:ℝ)/50 ∈ Set.Icc (0:ℝ) (2⁻¹) by constructor <;> norm_num) h₂
  have h₄ := h₁.trans (mul_le_mul_of_nonneg_left (h₃.trans strict_margin.le) e.posN.le)
  have h₅ : 0 ≤ log 2 - log 3/102 - 1/10000 := by
    linarith [strict_margin, binEntropy_nonneg (p := 17/50) (by norm_num) (by norm_num)]
  have h₆ := mul_le_mul_of_nonneg_right (show 47*(e.N:ℝ) ≤ 50*(6*e.J) by exact_mod_cast hu) h₅
  have h₇ := (div_le_iff₀ (show 0 < (e.J:ℝ) by positivity)).mp hsmall
  linarith only [e.scale_le ha,hprice,h₄,h₆,h₇]

theorem outer (φ : Matrix) (hB : BoundaryInput) :
    ∃ C : ℝ, ∀ e : Data, e.N ≤ 3*e.t →
      e.scale / 17 - C ≤ log (arank e) - log e.dim := by
  obtain ⟨f,hf,hh⟩ := boundary_estimate hB
  have he := (Strong.endpoint).and
    ((hf.eventually (gt_mem_nhds (show (0:ℝ) < 6/10000 by norm_num))).and (eventually_ge_atTop 1))
  obtain ⟨j,hj⟩ := eventually_atTop.1 he
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have h₃ : 0 < log 3 := log_pos (by norm_num)
  refine ⟨(j:ℝ)*log 3/17 + (4 + 1800*log 2),?_⟩
  intro e ha
  rcases le_total j e.J with h|h
  · obtain ⟨h₁,h₂',h₃'⟩ := hj _ h
    rcases le_total (50*(6*e.J)) (47*e.N) with hu|hu
    · linarith [middle φ e ha hu h₁,show 0 ≤ (j:ℝ)*log 3 by positivity]
    · linarith [large_index e ha hu hh h₃' h₂'.le,show 0 ≤ (j:ℝ)*log 3 by positivity]
  · have hg := log_le_log e.dim_pos (rank_bounds e).2.1
    have hp := mul_le_mul_of_nonneg_right (show (e.J:ℝ) ≤ j by exact_mod_cast h) h₃.le
    linarith [e.scale_le ha]

end SpechtRankSeparation.Outside
