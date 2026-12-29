module

public import SpechtRankSeparation.BlockGlobal
public import SpechtRankSeparation.Uniform

/-! Explicit spectral hypotheses and the evaluation of the constructed minors.
A fixed matrix point is used independently of the boundary input. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation

abbrev Array3 (A : Type) := A → A → A → ℂ

open scoped Classical in
def multi (L : Type) {A : Type} (t : Array3 A) : Array3 (L × A) :=
  fun x y z => if x.1=y.1 ∧ y.1=z.1 then t x.2 y.2 z.2 else 0

open scoped Classical in
def matrix (W : Type) : Array3 (W × W) :=
  fun x y z => if x.1=z.2 ∧ x.2=y.1 ∧ y.2=z.1 then 1 else 0

/-- The copies of t are indexed by I. After scaling a coordinate of the
output by a Laurent monomial, a nonzero coefficient must have nonnegative
weight. Only coefficients of weight zero contribute to the specialization. -/
def Weighted {E A I : Type} [Fintype I] (t : Array3 E) (u : Array3 A)
    (X Y Z : A → Wire E I) : Prop :=
  ∀ a b c, let w := (X a).weight + (Y b).weight + (Z c).weight
           let k := ∑ i, (X a).phase i * ((Y b).phase i * (Z c).phase i) *
              t (X a).val (Y b).val (Z c).val
           (k ≠ 0 → 0 ≤ w) ∧ (if w=0 then k else 0) = u a b c

/-- One fixed spectral point supplies the matrix estimates below.
For each input e, R e bounds the point value from above. One may use
the point value itself or asymptotic rank. The weighted inequality
here only uses equal copies and the indicated degenerations. -/
structure MatrixPoint (R : Entry → ℝ) where
  val : ∀ {A : Type} [Fintype A], Array3 A → ℝ
  copies : ∀ (L : Type) [Fintype L] {A : Type} [Fintype A] (t : Array3 A),
    val (multi L t) = Fintype.card L * val t
  exponent : ∀ (W : Type) [Fintype W],
    (Fintype.card W:ℝ) ^ (9/4:ℝ) ≤ val (matrix W)
  weighted : ∀ (e : Entry) (A I : Type) [Fintype A] [Fintype I]
    (u : Array3 A) (X Y Z : A → Wire (Harmonic e.N e.t) I),
    Weighted (T e.N e.t e.J e.c) u X Y Z → val u ≤ Fintype.card I * R e

variable {R : Entry → ℝ} {L W I : Type} [Fintype L] [Fintype W] [Fintype I]

theorem minor_price (φ : MatrixPoint R) (e : Entry) (h : Minor (T e.N e.t e.J e.c) L W I) :
    Fintype.card L * (Fintype.card W:ℝ) ^ (9/4:ℝ) ≤ Fintype.card I * R e := by
  classical
  obtain ⟨X,Y,Z,h⟩ := h
  apply le_trans (mul_le_mul_of_nonneg_left (φ.exponent W) (Nat.cast_nonneg _))
  rw [← φ.copies]
  apply φ.weighted e _ _ _ X Y Z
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

theorem minor_log {m : ℕ} (φ : MatrixPoint R) (e : Entry) (h : ActiveMinor m e.J L W I) (hf : e.Fits m)
    (hL : 0 < Fintype.card L) (hW : 0 < Fintype.card W) (hI : 0 < Fintype.card I) :
    log (Fintype.card L) + 9/4*log (Fintype.card W) +
      log ((e.N-m).choose (e.t-2*e.J)) - log 25 - log (Fintype.card I) ≤ log (R e) := by
  obtain ⟨k,hk,h⟩ := extend_minor e hf h
  have hp : 0 < (e.N-m).choose (e.t-2*e.J) := Nat.choose_pos (by have := hf.2; omega)
  have hkp : 0 < k := by omega
  have h₁ := minor_price φ e h
  rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul] at h₁
  have h₂ := log_le_log (by positivity) h₁
  have hrs : 0 < R e := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) h₁) (by positivity)
  rw [log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_rpow (by positivity), log_mul (by positivity) hrs.ne'] at h₂
  have h₃ := log_nat_mono hk
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity)] at h₃
  linarith

theorem pair_credit (φ : MatrixPoint R) (e : Entry) : PairCredit e (log (R e)) := by
  intro u hj hu hf
  have hd := d_pos hj hu
  have h := minor_log φ e (pair_active hj (show 2*e.J ≤ u by omega)) hf
    (by simp) (by simpa) (by simp)
  simp only [Fintype.card_unit,Fintype.card_fin,Nat.cast_one, log_one] at h
  linarith [log_nonneg (show (1:ℝ) ≤ 125 by norm_num)]

namespace Fourier

theorem counts (m d : ℕ) (hm : 0 < m) (hd : 0 < d) :
    log (Fintype.card (Labels m)) + 9/4*log (Fintype.card (Edge m d)) -
      log (Fintype.card (Copies m)) =
    9/4*(log m + 2*log d) - log 125 := by
  simp only [Labels,Edge,Copies,Three,Copy,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,
    Nat.cast_ofNat]
  repeat rw [log_mul (by positivity) (by positivity)]
  rw [show (125:ℝ) = 5^3 by norm_num, log_pow]
  norm_num
  ring

theorem block_credit (φ : MatrixPoint R) (e : Entry) : Active.BlockCredit e (log (R e)) := by
  intro b l r _ hl hlr hbr hd hj hf
  have h := active_pad (block_minor (hl.trans hlr) hbr) rfl hj
  have hm : 0 < (2*l).choose l := Nat.choose_pos (by omega)
  have h₁ := minor_log φ e h hf
    (by simp only [Labels,Three,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by simp only [Edge,Fintype.card_prod,Fintype.card_fin]; positivity)
    (by simp only [Copies,Three,Copy,Fintype.card_prod,Fintype.card_fin]; positivity)
  have h₂ := counts (((2*l).choose l)^(2*l)) ((Active.D b l r)^(2*l)) (by positivity) (by positivity)
  rw [Nat.cast_pow, Nat.cast_pow, log_pow, log_pow, Nat.cast_mul, Nat.cast_ofNat] at h₂
  unfold Active.price
  linarith

end Fourier

end SpechtRankSeparation
