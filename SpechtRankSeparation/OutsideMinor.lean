module
public import SpechtRankSeparation.OutsidePivot
public import SpechtRankSeparation.OutsideRank
public import SpechtRankSeparation.StrongBase
public import SpechtRankSeparation.Main

/-! Price a restriction beyond the stable range. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation.Outside

structure Matrix extends MatrixPoint SpechtRankSeparation.arank where
  extended : ∀ (e : Data) (A I : Type) [Fintype A] [Fintype I]
    (u : Array3 A) (X Y Z : A → Wire (Harmonic e.N e.t) I),
    Weighted (T e.N e.t e.J e.c) u X Y Z → val u ≤ Fintype.card I * arank e

variable {L W I : Type} [Fintype L] [Fintype W] [Fintype I]


def Data.fits (e : Data) (m : ℕ) := m ≤ e.N ∧ 9*(e.t - 2*e.J) ≤ 4*(e.N-m)

set_option exponentiation.threshold 1850
omit [Fintype L] [Fintype W] in
theorem extend_minor (e : Data) {m : ℕ} (hf : e.fits m) (h : ActiveMinor m e.J L W I) :
    ∃ k, (e.N-m).choose (e.t-2*e.J) ≤ 2^1800*k ∧
      Minor (T e.N e.t e.J e.c) (L × Fin k) W I := by
  let n := e.N-m
  let r := e.t-2*e.J
  let σ : Fin e.N ≃ Fin m ⊕ Fin n :=
    (finCongr (show e.N = m+n by unfold n; have := hf.1; omega)).trans finSumFinEquiv.symm
  have ht : e.t = 2*e.J+r := (Nat.add_sub_of_le e.hj).symm
  obtain ⟨k,f,U,V,hk,hinj,hdiag,htri⟩ := Outside.triangular hf.2
  obtain ⟨X,Y,Z,hzero,hlead⟩ := h
  let proj : Site (L × Fin k) W → Site L W := fun p => (p.1.1,p.2)
  refine ⟨k,hk,
    fun p => ⟨Split.join σ ht (X (proj p)).val (U p.1.2),
      (X (proj p)).weight - f p.1.2, fun i => (e.c e.J)⁻¹ * (X (proj p)).phase i⟩,
    fun p => ⟨Split.join σ ht (Y (proj p)).val (V p.1.2),
      (Y (proj p)).weight + 2*f p.1.2, (Y (proj p)).phase⟩,
    fun p => ⟨Split.join σ ht (Z (proj p)).val (U p.1.2),
      (Z (proj p)).weight - f p.1.2, (Z (proj p)).phase⟩,?_⟩
  intro a b c
  have he : Matches a b c ↔ Matches (proj a) (proj b) (proj c) ∧ a.1.2=b.1.2 ∧ b.1.2=c.1.2 := by
    simp only [Matches,proj,Prod.ext_iff]
    tauto
  have hm := (hlead (proj a) (proj b) (proj c)).mul
    (pivot_lead hinj hdiag htri a.1.2 b.1.2 c.1.2) he
  have hlo := fun i hi => hzero i hi (proj a) (proj b) (proj c)
  dsimp only
  rw [Split.join_T σ ht _ _ _ _ _ _ e.c hlo]
  have hscale : ∀ u v w : I → ℂ,
      filterCoeff (fun i => (e.c e.J)⁻¹ * u i) v w = (e.c e.J)⁻¹ * filterCoeff u v w := by
    intro u v w
    simp only [filterCoeff, mul_sum, mul_assoc]
  rw [hscale]
  convert hm using 1
  · ring
  · have := e.top
    field_simp
    rfl

theorem minor_price (φ : Matrix) (e : Data) (h : Minor (T e.N e.t e.J e.c) L W I) :
    Fintype.card L * (Fintype.card W:ℝ) ^ (9/4:ℝ) ≤ Fintype.card I * arank e := by
  classical
  obtain ⟨X,Y,Z,h⟩ := h
  apply le_trans (mul_le_mul_of_nonneg_left (φ.exponent W) (Nat.cast_nonneg _))
  rw [← φ.copies]
  apply φ.extended e _ _ _ X Y Z
  intro x y z
  dsimp only
  rw [← sum_mul]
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

theorem minor_log {m : ℕ} (φ : Matrix) (e : Data) (h : ActiveMinor m e.J L W I) (hf : e.fits m)
    (hL : 0 < Fintype.card L) (hW : 0 < Fintype.card W) (hI : 0 < Fintype.card I) :
    log (Fintype.card L) + 9/4*log (Fintype.card W) +
      log ((e.N-m).choose (e.t-2*e.J)) - 1800 * log 2 - log (Fintype.card I) ≤ log (arank e) := by
  obtain ⟨k,hk,h⟩ := extend_minor e hf h
  have hp : 0 < (e.N-m).choose (e.t-2*e.J) := Nat.choose_pos (by have := hf.2; omega)
  have hkp : 0 < k := by omega
  have h₁ := minor_price φ e h
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h₁
  have h₂ := log_le_log (by positivity) h₁
  have hrs : 0 < arank e := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (by positivity)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_mul (by positivity) hrs.ne'] at h₂
  have h₃ := log_nat_mono hk
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, log_mul (by positivity) (by positivity), log_pow] at h₃
  norm_num at h₃
  linarith

theorem lower {m : ℕ} {w : ℝ} (φ : Matrix)
    (e : Data) (h : Strong.Supply m e.J w) (hf : e.fits m) :
    w + log ((e.N-m).choose (e.t-2*e.J)) - 1800 * log 2 ≤ log (arank e) := by
  obtain ⟨L,W,I,hL,hW,hI,h,hl,hw,hi,hprice⟩ := h
  linarith [minor_log φ e h hf hl hw hi]

end SpechtRankSeparation.Outside
