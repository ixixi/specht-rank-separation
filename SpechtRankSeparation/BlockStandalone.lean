module

public import SpechtRankSeparation.BlockPrice

/-! The active restriction valued before adjoining the complementary points.
The final estimates instead evaluate a single degeneration of the whole input. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation

variable {R : Entry → ℝ} {L W I : Type} [Fintype L] [Fintype W] [Fintype I]

/-- Monotonicity of the same valuation on arbitrary finite arrays. -/
def ArrayMonotone (φ : MatrixPoint R) : Prop :=
  ∀ (E A I : Type) [Fintype E] [Fintype A] [Fintype I]
    (t : Array3 E) (u : Array3 A) (X Y Z : A → Wire E I),
    Weighted t u X Y Z → φ.val u ≤ Fintype.card I * φ.val t

/-- Common input maps, not depending on which of the forms is evaluated. -/
def Isolated (φ : MatrixPoint R) (m j : ℕ) (w : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (X Y Z : A → Harmonic m (2*j)),
    (∀ i < j, ∀ a b c, F m (2*j) i (X a) (Y b) (Z c) = 0) ∧
    0 < φ.val (fun a b c => F m (2*j) j (X a) (Y b) (Z c)) ∧
    w - log 125 ≤ log (φ.val (fun a b c => F m (2*j) j (X a) (Y b) (Z c)))

theorem active_value (φ : MatrixPoint R) (hm : ArrayMonotone φ)
    {m j : ℕ} {w : ℝ} (h : ActiveMinor m j L W I)
    (hL : 0 < Fintype.card L) (hW : 0 < Fintype.card W) (hI : 0 < Fintype.card I)
    (hw : w - log 125 ≤ log (Fintype.card L) + 9/4*log (Fintype.card W) - log (Fintype.card I)) :
    Isolated φ m j w := by
  classical
  obtain ⟨X,Y,Z,hl,h⟩ := h
  let t : Array3 (Site L W) := fun x y z => F m (2*j) j (X x).val (Y y).val (Z z).val
  have hval : Fintype.card L * (Fintype.card W:ℝ)^(9/4:ℝ) ≤ Fintype.card I * φ.val t := by
    apply le_trans (mul_le_mul_of_nonneg_left (φ.exponent W) (Nat.cast_nonneg _))
    rw [← φ.copies]
    refine hm _ _ I t _ (fun x => ⟨x,(X x).weight,(X x).phase⟩)
      (fun y => ⟨y,(Y y).weight,(Y y).phase⟩) (fun z => ⟨z,(Z z).weight,(Z z).phase⟩) ?_
    intro x y z
    dsimp only
    rw [← Finset.sum_mul]
    have hh := h x y z
    refine ⟨hh.nonneg,?_⟩
    have he : multi L (matrix W) x y z = if Matches x y z then 1 else 0 := by
      simp only [multi,matrix,Matches,← ite_and,and_assoc]
      congr 1
    rw [he]
    change (if _ then filterCoeff _ _ _ * _ else _) = _
    split
    · rename_i hw
      split
      · exact (hh.1 ‹_›).2
      · exact Classical.byContradiction (fun hn => ‹¬Matches x y z› (hh.2 hn hw.le))
    · rename_i hw
      exact (ite_eq_right (fun hp => hw (hh.1 hp).1)).symm
  have hp : 0 < φ.val t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hval) (by positivity)
  have hlog := log_le_log (by positivity) hval
  rw [log_mul (by positivity) (by positivity), log_rpow (by positivity),
    log_mul (by positivity) hp.ne'] at hlog
  exact ⟨Site L W,inferInstance,fun x => (X x).val,fun y => (Y y).val,fun z => (Z z).val,
    hl,hp,hw.trans (sub_le_iff_le_add'.mpr hlog)⟩

theorem isolated_pairs (φ : MatrixPoint R) (hm : ArrayMonotone φ)
    {γ : ℝ} (hg : 0 < γ) (hg' : γ < 1/9) :
    Family (Isolated φ) γ (3/4 * binEntropy (3*γ/2)) := by
  refine pair_family ?_ hg hg'
  intro u j hj hu
  refine active_value φ hm (pair_active hj (show 2*j ≤ u by omega)) (by simp)
    (by simpa using d_pos hj hu) (by simp) ?_
  simp only [Fintype.card_unit,Fintype.card_fin,Nat.cast_one,log_one]
  linarith [pair_dim hj hu,log_nonneg (show (1:ℝ) ≤ 125 by norm_num)]

theorem isolated_blocks (φ : MatrixPoint R) (hmono : ArrayMonotone φ)
    (hlaw : Active.LatticeLocalLimit)
    {γ x : ℝ} {b : ℕ} (hb : 3 ≤ b) (hg : 0 < γ) (hg' : γ < 1/3)
    (hm : 1 < 3*γ*b/2) (hx : Num.tilt b γ x) :
    Family (Isolated φ) γ (Num.rate b γ x) := by
  refine Active.block_family hlaw ?_ hb hg hg' hm hx
  intro b l r j _ hl hlr hbr hd hj
  have h := active_pad (Fourier.block_minor (hl.trans hlr) hbr) rfl hj
  have hc : 0 < (2*l).choose l := Nat.choose_pos (by omega)
  refine active_value φ hmono h
    (by simp only [Fourier.Labels,Fourier.Three,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by simp only [Fourier.Edge,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by simp only [Fourier.Copies,Fourier.Three,Fourier.Copy,Fintype.card_prod,Fintype.card_fin]; positivity) ?_
  rw [Fourier.counts _ _ (by positivity) (by positivity), Nat.cast_pow, Nat.cast_pow, log_pow, log_pow,
    Nat.cast_mul, Nat.cast_ofNat]
  unfold Active.price
  exact le_of_eq (by ring)

/-- The difference of the half-logarithmic corrections even tends to zero
when the removed degree is a vanishing fraction of the original one. -/
theorem small_correction {x : ℕ → Entry}
    (h : Tendsto (fun i => 2*((x i).J:ℝ)/(x i).t) atTop (𝓝 0)) :
    Tendsto (fun i => (log ((x i).t - 2*(x i).J : ℕ) - log (x i).t)/2)
      atTop (𝓝 0) := by
  have hh := ((h.const_sub 1).log (by norm_num)).div_const 2
  simp only [sub_zero,log_one,zero_div] at hh
  refine hh.congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with i hi
  have ht : 0 < ((x i).t:ℝ) := by exact_mod_cast (x i).ht
  have hp : 0 < ((x i).t:ℝ) - 2*(x i).J := sub_pos.mpr ((div_lt_one ht).mp hi)
  rw [Nat.cast_sub (x i).hj,Nat.cast_mul,Nat.cast_ofNat, ← log_div hp.ne' ht.ne',
    sub_div,div_self ht.ne']

end SpechtRankSeparation
