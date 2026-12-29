module
public import SpechtRankSeparation.SpectralPartition
public import SpechtRankSeparation.StrongStandalone

/-! Simultaneous maps, the strict common-pivot fractions and the full
credit of an arbitrary nonzero isolated tensor at the same point. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation

theorem Pivot.fractions {n r : ℝ} (hr : 1 ≤ r) (hn : 20*r ≤ 7*n) :
    let p := r/(n+1)
    13/20+p+p^2-2*p/(1-p) ≤ 1-2*p/(1-p)+r*(r-1)/(n*(n-1)) ∧
      1/25 < 13/20+p+p^2-2*p/(1-p) := by
  have hn' : 1 < n := by linarith
  let p := r/(n+1)
  have hp : 0 ≤ p := div_nonneg (by linarith) (by linarith)
  have hp' : p ≤ 7/20 := by unfold p; rw [div_le_iff₀ (by linarith : 0 < n+1)]; linarith
  have he : p*(n+1) = r := div_mul_cancel₀ _ (by linarith)
  have hm : p/(n+1) ≤ 7/20-p := by
    rw [div_le_iff₀ (by linarith : 0 < n+1),sub_mul,he]; linarith
  have hz : p^2-p/(n+1) ≤ r*(r-1)/(n*(n-1)) := by
    rw [show p^2-p/(n+1) = r*(r-1)/(n+1)^2 by unfold p; field_simp]
    exact div_le_div_of_nonneg_left (by nlinarith) (by nlinarith) (by nlinarith)
  have h' : 2*p/(1-p) ≤ 40*p/13 := by
    rw [div_le_iff₀ (by linarith : 0 < 1-p)]
    nlinarith
  exact ⟨by linarith,by linarith [sq_nonneg (p-7/20)]⟩

namespace Point
variable {m j : ℕ} {A : Type} [Fintype A]

def image (X Y Z : A → Harmonic m (2*j)) : Array3 A :=
  fun a b c => F m (2*j) j (X a) (Y b) (Z c)

def Simultaneous (m j : ℕ) (w : ℝ) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (X Y Z : A → Harmonic m (2*j)),
    (∀ i < j, ∀ a b c, F m (2*j) i (X a) (Y b) (Z c) = 0) ∧
    ∀ φ : Point, φ.MatrixTwo →
      0 < φ.val (image X Y Z) ∧ w ≤ log (φ.val (image X Y Z))

theorem simultaneous {w : ℝ} (hs : Strong.Supply m j w) : Simultaneous m j w := by
  obtain ⟨L,W,I,hL,hW,hI,⟨X,Y,Z,hl,h⟩,h₁,h₂,h₃,hw⟩ := hs
  let t := image (fun a => (X a).val) (fun b => (Y b).val) (fun c => (Z c).val)
  have hminor : Minor t L W I := by
    exact ⟨fun x => ⟨x,(X x).weight,(X x).phase⟩,
      fun y => ⟨y,(Y y).weight,(Y y).phase⟩,fun z => ⟨z,(Z z).weight,(Z z).phase⟩,h⟩
  refine ⟨Site L W,inferInstance,fun a => (X a).val,fun b => (Y b).val,fun c => (Z c).val,hl,?_⟩
  intro φ hφ
  have hval := le_trans (mul_le_mul_of_nonneg_left (φ.exponent hφ W)
    (Nat.cast_nonneg (α := ℝ) (Fintype.card L))) (φ.minor_bound hminor)
  have hp : 0 < φ.val t := pos_of_mul_pos_right (lt_of_lt_of_le (by positivity) hval) (by positivity)
  have hlog := log_le_log (by positivity) hval
  rw [log_mul (by positivity) (by positivity),log_rpow (by positivity),
    log_mul (by positivity) hp.ne'] at hlog
  exact ⟨hp,hw.trans (sub_le_iff_le_add'.mpr hlog)⟩

theorem active {γ : ℝ} {b : ℕ} (hg : 0 < γ) (hg' : γ ≤ 1/3) (hb : Strong.Valid b γ) :
    Family (fun n j w => Simultaneous n j w ∧ (γ = 1/3 → n = 6*j)) γ (Strong.curve b γ) := by
  obtain ⟨n,w,hn,hw,he⟩ := Strong.valid_scheme hg hg' hb
  refine ⟨n,w,hn,hw,?_⟩
  filter_upwards [he] with j hj using ⟨simultaneous hj.1,hj.2⟩

theorem copies_bound (φ : Point) (e : Entry) (hf : e.Fits m)
    (X Y Z : A → Harmonic m (2*e.J))
    (hzero : ∀ i < e.J, ∀ a b c, F m (2*e.J) i (X a) (Y b) (Z c) = 0) :
    ∃ k : ℕ, (e.N-m).choose (e.t-2*e.J) ≤ 25*k ∧
      k * φ.val (image X Y Z) ≤ φ.value e := by
  let n := e.N-m
  let r := e.t-2*e.J
  let σ : Fin e.N ≃ Fin m ⊕ Fin n :=
    (finCongr (show e.N = m+n by unfold n; have := hf.1; omega)).trans finSumFinEquiv.symm
  have ht : e.t = 2*e.J+r := (Nat.add_sub_of_le e.hj).symm
  obtain ⟨k,f,U,V,hk,hinj,hdiag,htri⟩ := Pivot.triangular hf.2
  let x : Fin k × A → Wire (Harmonic e.N e.t) Unit :=
    fun a => ⟨Split.join σ ht (X a.2) (U a.1),-f a.1,fun _ => (e.c e.J)⁻¹⟩
  let y : Fin k × A → Wire (Harmonic e.N e.t) Unit :=
    fun a => ⟨Split.join σ ht (Y a.2) (V a.1),2*f a.1,fun _ => 1⟩
  let z : Fin k × A → Wire (Harmonic e.N e.t) Unit :=
    fun a => ⟨Split.join σ ht (Z a.2) (U a.1),-f a.1,fun _ => 1⟩
  have hw : Weighted (T e.N e.t e.J e.c) (multi (Fin k) (image X Y Z)) x y z := by
    intro a b c
    have hlo := fun i hi => hzero i hi a.2 b.2 c.2
    have hh := Order.lower_scale (Order.lower_lead (pivot_lead hinj hdiag htri a.1 b.1 c.1))
      (image X Y Z a.2 b.2 c.2)
    simp only [x,y,z,Fintype.sum_unique,mul_one,Split.join_T σ ht _ _ _ _ _ _ e.c hlo,
      inv_mul_cancel_left₀ e.top,multi]
    rw [mul_ite,mul_one,mul_zero] at hh
    by_cases h : a.1 = b.1 ∧ b.1 = c.1 <;>
      simpa only [Order.lower,image,n,r,h,true_and,↓reduceIte] using hh
  have hv := φ.weighted φ.price_upper x y z hw
  rw [φ.copies,Fintype.card_fin,Fintype.card_unit,Nat.cast_one,one_mul] at hv
  exact ⟨k,hk,hv⟩

theorem credit (φ : Point) (e : Entry) (hf : e.Fits m)
    (X Y Z : A → Harmonic m (2*e.J))
    (hzero : ∀ i < e.J, ∀ a b c, F m (2*e.J) i (X a) (Y b) (Z c) = 0)
    (hp : 0 < φ.val (image X Y Z)) :
    log (φ.val (image X Y Z)) + log ((e.N-m).choose (e.t-2*e.J)) - log 25 ≤
      log (φ.value e) := by
  obtain ⟨k,hk,h⟩ := φ.copies_bound e hf X Y Z hzero
  have hd : 0 < (e.N-m).choose (e.t-2*e.J) := Nat.choose_pos (by have := hf.2; omega)
  have hkp : 0 < k := by omega
  have hu := log_le_log (by positivity) h
  rw [log_mul (by positivity) hp.ne'] at hu
  have hl := log_nat_mono hk
  rw [Nat.cast_mul, Nat.cast_ofNat, log_mul (by positivity) (by positivity)] at hl
  linarith

end Point
end SpechtRankSeparation
