module
public import SpechtRankSeparation.SpectralBasis
public import Mathlib.Data.Nat.Log

/-! From the two-by-two matrix point to all matrix sizes by squeezing
between powers of two, without changing the point. -/
@[expose] public section
noncomputable section
open Real Finset
namespace SpechtRankSeparation.Point
variable {A B : Type} [Fintype A] [Fintype B] (φ : Point)

def mm (q : ℕ) := φ.val (matrix (Fin q))

theorem matrix_mono' (e : A ↪ B) : φ.val (matrix A) ≤ φ.val (matrix B) := by
  let f := Prod.map e e
  have he : (fun x y z => matrix B (f x) (f y) (f z)) = matrix A := by
    funext x y z
    simp only [matrix,f,Prod.map_fst,Prod.map_snd]
    congr 1
    simp only [e.injective.eq_iff]
  exact he ▸ φ.restrict (matrix B) f f f

theorem matrix_card (A : Type) [Fintype A] : φ.val (matrix A) = φ.mm (Fintype.card A) :=
  le_antisymm (φ.matrix_mono' (Fintype.equivFin A).toEmbedding)
    (φ.matrix_mono' (Fintype.equivFin A).symm.toEmbedding)

theorem mm_mono : Monotone φ.mm := by
  intro m n h
  exact φ.matrix_mono' (Fin.castLEEmb h)

theorem matrix_mul (A B : Type) [Fintype A] [Fintype B] :
    φ.val (matrix (A × B)) = φ.val (matrix A) * φ.val (matrix B) := by
  rw [← φ.reindex _ (Equiv.prodProdProdComm A A B B),← φ.tensor]
  apply congrArg φ.val
  funext x y z
  simp only [matrix,Equiv.prodProdProdComm,Equiv.coe_fn_mk,Prod.ext_iff,
    ite_mul,one_mul,zero_mul,← ite_and]
  congr 1
  simp only [Prod.ext_iff]
  apply propext
  tauto

theorem mm_mul (m n : ℕ) : φ.mm (m*n) = φ.mm m * φ.mm n := by
  have h := φ.matrix_mul (Fin m) (Fin n)
  rw [φ.matrix_card,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin] at h
  exact h

theorem mm_one : φ.mm 1 = 1 := by
  let e : (Fin 1 × Fin 1) ≃ Unit :=
    ⟨fun _ => (), fun _ => (0,0), fun _ => Subsingleton.elim _ _, fun _ => rfl⟩
  have he : matrix (Fin 1) = fun _ _ _ => 1 := by
    funext x y z
    exact ite_eq_left ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,Subsingleton.elim _ _⟩
  rw [mm,he]
  exact (φ.reindex (fun _ _ _ : Unit => 1) e).trans φ.unit

theorem mm_pow (q k : ℕ) : φ.mm (q^k) = (φ.mm q)^k := by
  induction k with
  | zero => simp [mm_one]
  | succ k ih => rw [pow_succ,φ.mm_mul,ih,pow_succ]

theorem mm_pos {q : ℕ} (hq : 0 < q) : 0 < φ.mm q :=
  zero_lt_one.trans_le ((φ.mm_one.symm.le).trans (φ.mm_mono hq))

theorem mm_squeeze {q : ℕ} (hq : 0 < q) (k : ℕ) :
    ∃ a : ℕ, a*log 2 ≤ k*log q ∧ k*log q ≤ (a+1:ℝ)*log 2 ∧
      a*log (φ.mm 2) ≤ k*log (φ.mm q) ∧ k*log (φ.mm q) ≤ (a+1:ℝ)*log (φ.mm 2) := by
  let a := Nat.log 2 (q^k)
  have hl : 2^a ≤ q^k := Nat.pow_log_le_self _ (by positivity)
  have hu : q^k ≤ 2^(a+1) := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  have h₁ := log_le_log (by positivity) (show (2:ℝ)^a ≤ (q:ℝ)^k by exact_mod_cast hl)
  have h₂ := log_le_log (by positivity) (show (q:ℝ)^k ≤ (2:ℝ)^(a+1) by exact_mod_cast hu)
  have h₃ := log_le_log (φ.mm_pos (by positivity)) (φ.mm_mono hl)
  have h₄ := log_le_log (φ.mm_pos (by positivity)) (φ.mm_mono hu)
  simp only [mm_pow,log_pow,Nat.cast_add,Nat.cast_one] at h₁ h₂ h₃ h₄
  exact ⟨a,h₁,h₂,h₃,h₄⟩

theorem mm_formula {q : ℕ} (hq : 0 < q) :
    φ.mm q = (q:ℝ)^logb 2 (φ.mm 2) := by
  have h₂ : 0 < log 2 := log_pos (by norm_num)
  have hp : 0 ≤ log (φ.mm 2) :=
    log_nonneg (φ.mm_one.symm.le.trans (φ.mm_mono (by decide : 1 ≤ 2)))
  let δ := log (φ.mm q)*log 2 - log q*log (φ.mm 2)
  have h (k : ℕ) : |δ| * k ≤ log 2*log (φ.mm 2) := by
    obtain ⟨a,h₁,h₂',h₃,h₄⟩ := φ.mm_squeeze hq k
    rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) k),← abs_mul]
    unfold δ
    apply abs_le.mpr
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h₂' hp,mul_le_mul_of_nonneg_right h₃ h₂.le]
    · linarith only [mul_le_mul_of_nonneg_right h₁ hp,mul_le_mul_of_nonneg_right h₄ h₂.le]
  have hd : δ = 0 := by
    by_contra hx
    obtain ⟨k,hk⟩ := exists_nat_gt (log 2*log (φ.mm 2)/|δ|)
    rw [div_lt_iff₀ (abs_pos.mpr hx),mul_comm (k:ℝ)] at hk
    exact (h k).not_gt hk
  apply log_injOn_pos (φ.mm_pos hq) (Real.rpow_pos_of_pos (by positivity : (0:ℝ)<q) _)
  rw [log_rpow (by positivity),← log_div_log]
  unfold δ at hd
  field_simp
  linarith

def MatrixTwo (φ : Point) : Prop := (2:ℝ)^(9/4:ℝ) ≤ φ.mm 2

theorem exponent (h : φ.MatrixTwo) (W : Type) [Fintype W] :
    (Fintype.card W:ℝ)^(9/4:ℝ) ≤ φ.val (matrix W) := by
  rcases (Fintype.card W).eq_zero_or_pos with hz|hp
  · rw [hz,Nat.cast_zero,Real.zero_rpow (by norm_num)]
    exact φ.nonneg _
  have he : 9/4 ≤ logb 2 (φ.mm 2) := by
    have hl := log_le_log (by positivity) (show (2:ℝ)^(9/4:ℝ) ≤ φ.mm 2 from h)
    rw [log_rpow (by norm_num)] at hl
    rwa [← log_div_log,le_div_iff₀ (log_pos (by norm_num : (1:ℝ)<2))]
  rw [φ.matrix_card,φ.mm_formula hp]
  exact rpow_le_rpow_of_exponent_le (by exact_mod_cast hp) he

end SpechtRankSeparation.Point
