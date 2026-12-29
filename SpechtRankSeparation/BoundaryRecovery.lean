module
public import SpechtRankSeparation.BoundaryDerivative
public import SpechtRankSeparation.BoundaryWords

/-! One pair of maps works for an entire fixed length. -/
@[expose] public section
noncomputable section
open Finset Polynomial Module
namespace SpechtRankSeparation.BoundaryWork

abbrev H (t : ℕ) := ↥(Harmonic (3*t) t)
variable {b t k m : ℕ}

theorem words (ht : 1 ≤ t) (hb : b=t+k) :
    ∃ Y : H t →ₗ[ℂ] H b, ∀ w : List Bool, w.length=k →
      ∃ U : H t →ₗ[ℂ] H b, ∀ x y z,
        Outside.series (U x) (Y y) (Y z) = Operator.word w (Outside.series x y z) := by
  induction k generalizing t with
  | zero =>
    subst b
    exact ⟨LinearMap.id,fun w hw => by
      obtain rfl := List.length_eq_zero_iff.mp hw
      exact ⟨LinearMap.id,fun _ _ _ => rfl⟩⟩
  | succ k ih =>
    obtain ⟨Y,hY⟩ := ih (t:=t+1) (by omega) (by omega)
    let e := (finCongr (by omega : 3*(t+1)=3*t+3)).trans finSumFinEquiv.symm
    refine ⟨Y.comp (Outside.attach e rfl receiver),?_⟩
    intro w hw
    cases w with
    | nil => simp at hw
    | cons a w =>
      obtain ⟨U,hU⟩ := hY w (by simpa using hw)
      cases a
      · refine ⟨U.comp (Outside.attach e rfl firstM),fun x y z => ?_⟩
        simp only [Operator.word,LinearMap.comp_apply,hU,letter_M]
      · refine ⟨U.comp (Dmap e rfl ht),fun x y z => ?_⟩
        simp only [Operator.word,LinearMap.comp_apply,hU,letter_D]

def readout (b : ℕ) (c : ℕ → ℂ) : Dual ℂ Operator.P where
  toFun p := ∑ j ∈ range (b/2+1), c j * p.coeff (b-2*j)
  map_add' p q := by simp [mul_add,sum_add_distrib]
  map_smul' a p := by simp [mul_sum,mul_left_comm a]

theorem readout_monomial (c : ℕ → ℂ) {j : ℕ} (hj : j ≤ b/2) :
    readout b c (X^(b-2*j)) = c j := by
  simp only [readout,LinearMap.coe_mk,AddHom.coe_mk,coeff_X_pow]
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · simp
  · intro i hi h
    have := mem_range.mp hi
    simp [show b-2*i ≠ b-2*j by omega]

theorem series_apply (L : Dual ℂ Operator.P) (x y z : H b) :
    L (Outside.series x y z) = T (3*b) b (b/2) (fun i => L (X^(b-2*i))) x y z := by
  simp only [Outside.series,map_sum,← smul_eq_C_mul,map_smul,smul_eq_mul,T]
  exact sum_congr rfl fun i _ => mul_comm _ _

theorem readout_T (c : ℕ → ℂ) (x y z : H b) :
    readout b c (Outside.series x y z) = T (3*b) b (b/2) c x y z := by
  rw [series_apply]
  unfold T
  apply sum_congr rfl
  intro j hj
  simp only [readout_monomial c (Nat.le_of_lt_succ (mem_range.mp hj))]

def firstWith (c : ℕ → ℂ) (Y : H t →ₗ[ℂ] H b) : H b →ₗ[ℂ] (H t → H t → ℂ) where
  toFun x y z := T (3*b) b (b/2) c x (Y y) (Y z)
  map_add' x x' := by
    funext y z
    exact congrFun (congrFun (map_add (firstLeg (3*b) b (b/2) c) x x') (Y y)) (Y z)
  map_smul' a x := by
    funext y z
    exact congrFun (congrFun (map_smul (firstLeg (3*b) b (b/2) c) a x) (Y y)) (Y z)

theorem match_low (ht : 1 ≤ t) (hb : b=t+2*m) (he : b=2*(b/2))
    {c : ℕ → ℂ} (hc : c (b/2) ≠ 0) :
    ∃ (L : Dual ℂ Operator.P) (U Y : H t →ₗ[ℂ] H b),
      (∀ i : ℕ, i ≤ m → L (X^(2*i)) = (2*Complex.I)^(2*i)) ∧
      ∀ x y z, T (3*b) b (b/2) c (U x) (Y y) (Y z) = L (Outside.series x y z) := by
  have h₁ : readout b c 1 ≠ 0 := by
    have h := readout_monomial (b:=b) c le_rfl
    rw [show b-2*(b/2)=0 by omega,pow_zero] at h
    exact h.symm ▸ hc
  obtain ⟨Y,hY⟩ := words ht hb
  have hw (w : List Bool) (h : w.length=2*m) :
      ∃ U : H t →ₗ[ℂ] H b, ∀ x y z, firstWith c Y (U x) y z =
        readout b c (Operator.word w (Outside.series x y z)) := by
    obtain ⟨U,hU⟩ := hY w h
    refine ⟨U,fun x y z => ?_⟩
    rw [← hU,readout_T]
    rfl
  obtain ⟨L,U,hL,hU⟩ := recover m (readout b c) h₁ (firstWith c Y) Outside.series hw
  exact ⟨L,U,Y,hL,hU⟩

def diff (t : ℕ) (L : Dual ℂ Operator.P) (x y z : H t) :=
  (Outside.series x y z).eval (2*Complex.I) - L (Outside.series x y z)

theorem tail_index {j : ℕ} (h : 2*m < t-2*j) : 2*(t+j) < 3*t-2*m := by omega

theorem tail_decomposition (h : 2*m ≤ t) (he : t=2*(t/2))
    (L : Dual ℂ Operator.P) (hL : ∀ i : ℕ, i ≤ m → L (X^(2*i)) = (2*Complex.I)^(2*i)) :
    ∃ X : Fin (flagSum (3*t) t ((t-2*m)/2)) → Dual ℂ (H t),
      ∀ x y z, diff t L x y z = ∑ i, X i x * X i y * X i z := by
  let f := fun i => (2*Complex.I)^(t-2*i) - L (X^(t-2*i))
  obtain ⟨U,hU⟩ := cube_expansion (N:=3*t) (t:=t) (J:=(t-2*m)/2)
    (Bernoulli.triangle le_rfl) (by omega) f
  refine ⟨U,fun x y z => ?_⟩
  rw [← hU,diff,series_apply]
  simp only [Outside.series,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,T,← sum_sub_distrib]
  rw [← sum_subset (range_mono (show (t-2*m)/2+1 ≤ t/2+1 by omega))]
  · apply sum_congr rfl
    intro i _
    unfold f
    ring
  · intro i hi ho
    simp only [mem_range] at hi ho
    have ha := hL ((t-2*i)/2) (by omega)
    rw [show 2*((t-2*i)/2)=t-2*i by omega] at ha
    rw [ha,mul_comm]
    ring

/-- Ordinary rank of the error. Its top flag coefficient can vanish. -/
def diffLengths (t : ℕ) (L : Dual ℂ Operator.P) : Set ℕ :=
  {n | ∃ A B D : Fin n → Dual ℂ (H t), ∀ x y z,
    diff t L x y z = ∑ i, A i x * B i y * D i z}

def diffRank (t : ℕ) (L : Dual ℂ Operator.P) : ℝ := ↑(sInf (diffLengths t L))

theorem tail_rank (φ : Point) (h : 2*m ≤ t) (he : t=2*(t/2))
    (L : Dual ℂ Operator.P) (hL : ∀ i : ℕ, i ≤ m → L (X^(2*i)) = (2*Complex.I)^(2*i)) :
    φ.AtMost (diff t L) (diffRank t L) ∧
    diffRank t L ≤ (flagSum (3*t) t ((t-2*m)/2):ℝ) := by
  obtain ⟨U,hU⟩ := tail_decomposition h he L hL
  have hs : flagSum (3*t) t ((t-2*m)/2) ∈ diffLengths t L := ⟨U,U,U,hU⟩
  refine ⟨?_,Nat.cast_le.mpr (Nat.sInf_le hs)⟩
  obtain ⟨A,B,D,hD⟩ := Nat.sInf_mem (s:=diffLengths t L) ⟨_,hs⟩
  have hu : φ.AtMost (diff t L) (Fintype.card (Fin (sInf (diffLengths t L)))) :=
    φ.decomposes (fun i => A i) (fun i => B i) (fun i => D i) hD
  rw [Fintype.card_fin] at hu
  intro I J K _ _ _ x y z
  exact hu x y z

theorem tail_length (h : 2*m ≤ t) :
    (flagSum (3*t) t ((t-2*m)/2):ℝ) ≤ Real.exp (3*t * Real.binEntropy (1/2 - (2*m:ℝ)/(6*t))) ∧
    Real.exp (3*t * Real.binEntropy (1/2 - (2*m:ℝ)/(6*t))) ≤
      Real.exp ((3*t:ℝ)*Real.log 2 - (2*m:ℝ)^2/(6*t)) := by
  have hsum : flagSum (3*t) t ((t-2*m)/2) ≤
      ∑ i ∈ range (t+(t-2*m)/2+1), (3*t).choose i := by
    rw [add_assoc,sum_range_add]
    exact Nat.le_add_left _ _
  have hd := partial_tail_bounds (show 2*(t+(t-2*m)/2)+2*m ≤ 3*t by omega)
  push_cast at hd
  rw [show 2*(3*(t:ℝ))=6*t by ring] at hd
  refine ⟨(show (↑(flagSum (3*t) t ((t-2*m)/2)):ℝ) ≤ _ from Nat.cast_le.mpr hsum).trans ?_,hd.2⟩
  simpa only [Nat.cast_sum] using hd.1

theorem diff_price (φ : Point) (h : 2*m ≤ t) (he : t=2*(t/2))
    (L : Dual ℂ Operator.P) (hL : ∀ i : ℕ, i ≤ m → L (X^(2*i)) = (2*Complex.I)^(2*i)) :
    φ.AtMost (diff t L) (Real.exp ((3*t:ℝ)*Real.log 2 - (2*m:ℝ)^2/(6*t))) := by
  obtain ⟨hu,hr⟩ := tail_rank φ h he L hL
  exact Point.AtMost.mono hu (hr.trans ((tail_length h).1.trans (tail_length h).2))

end SpechtRankSeparation.BoundaryWork
