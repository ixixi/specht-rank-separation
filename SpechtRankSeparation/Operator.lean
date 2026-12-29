module

public import SpechtRankSeparation.Main

/-! The two letters on polynomials in q. Represent a polynomial of fixed
parity as q^b f(A). Endpoints of the support in A can be eliminated singly. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankSeparation.Operator

abbrev P := Polynomial ℂ
def A : P := X^2 + C 4

def write (odd : Bool) (f : P) : P := (if odd then X else 1) * f.comp A

def letter (D : Bool) : P →ₗ[ℂ] P :=
  if D then (LinearMap.mulLeft ℂ A).comp derivative else LinearMap.mulLeft ℂ X

def word : List Bool → P →ₗ[ℂ] P
  | [] => LinearMap.id
  | b :: w => (word w).comp (letter b)

def Kills (Λ : Dual ℂ P) (k : ℕ) (odd : Bool) (f : P) :=
  ∀ w : List Bool, w.length = k → Λ (word w (write odd f)) = 0

def diag (c : ℂ) (f : P) := C 2 * (X * derivative f) - C c * f

def advance (c : ℂ) (f : P) := X * diag (c-1) f - C 4 * diag c f

lemma even_step (c : ℂ) (f : P) :
    write true (diag c f) = letter true (write false f) - c • letter false (write false f) := by
  simp [write,letter,diag,smul_eq_C_mul,derivative_comp,sub_comp,mul_comp]
  simp [A,show (C (2:ℂ) : P) = 2 by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
  ring

lemma odd_step (c : ℂ) (f : P) :
    write false (advance c f) = letter true (write true f) - c • letter false (write true f) := by
  simp [write,letter,advance,diag,smul_eq_C_mul,derivative_mul,derivative_comp,sub_comp,mul_comp]
  simp [A,show (C (2:ℂ) : P) = 2 by rw [← one_add_one_eq_two,map_add,map_one,one_add_one_eq_two]]
  ring

variable {Λ : Dual ℂ P} {k : ℕ} {odd : Bool} {f : P}

lemma Kills.elim (h : Kills Λ (k+1) odd f) (c : ℂ) :
    Kills Λ k (!odd) (if odd then advance c f else diag c f) := by
  intro w hw
  have h₁ := h (true::w) (by simp [hw])
  have h₂ := h (false::w) (by simp [hw])
  simp only [word,LinearMap.comp_apply] at h₁ h₂
  cases odd <;> simp [even_step,odd_step,h₁,h₂]

lemma diag_coeff (c : ℂ) (f : P) (i : ℕ) :
    (diag c f).coeff i = (2*i-c)*f.coeff i := by
  cases i <;> simp [diag,coeff_derivative]; ring

lemma advance_zero (c : ℂ) (f : P) :
    (advance c f).coeff 0 = -4*((0:ℂ)-c)*f.coeff 0 := by
  simp [advance,diag_coeff]
  ring

lemma advance_succ (c : ℂ) (f : P) (i : ℕ) :
    (advance c f).coeff (i+1) =
      (2*i+1-c)*f.coeff i - 4*(2*(i+1)-c)*f.coeff (i+1) := by
  simp [advance,diag_coeff]
  ring

def Inside (f : P) (v z : ℕ) := ∀ i, f.coeff i ≠ 0 → v ≤ i ∧ i ≤ z

variable {v z : ℕ}

lemma Inside.left (h : Inside f v z) {i : ℕ} (hi : i < v) : f.coeff i = 0 :=
  by_contra fun hh => hi.not_ge (h i hh).1

lemma Inside.right (h : Inside f v z) {i : ℕ} (hi : z < i) : f.coeff i = 0 :=
  by_contra fun hh => hi.not_ge (h i hh).2

lemma downshift (h : Inside f v z) (hv : f.coeff v ≠ 0) :
    Inside (advance (2*z+1) f) v z ∧ (advance (2*z+1) f).coeff v ≠ 0 := by
  have hz := (h v hv).2
  have hne : (2*(v:ℂ)-(2*z+1)) ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast
    (show 2*v ≠ 2*z+1 by omega))
  constructor
  · rintro (_|i) hi
    · by_contra! hh
      exact hi (by rw [advance_zero,h.left (by omega),mul_zero])
    · by_contra! hh
      rw [advance_succ] at hi
      rcases lt_or_ge (i+1) v with hl|hl
      · exact hi (by simp [h.left hl,h.left (show i < v by omega)])
      rcases lt_trichotomy i z with he|rfl|he
      · omega
      · exact hi (by simp [h.right (show i < i+1 by omega)])
      · exact hi (by simp [h.right he,h.right (show z < i+1 by omega)])
  · cases v with
    | zero => simp only [Nat.cast_zero,mul_zero] at hne; rw [advance_zero];exact mul_ne_zero (mul_ne_zero (by norm_num) hne) hv
    | succ i =>
      rw [advance_succ,h.left (show i < i+1 by omega),mul_zero,zero_sub]
      push_cast at hne
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (by norm_num) hne) hv)

lemma upshift (h : Inside f v z) (hz : f.coeff z ≠ 0) :
    Inside (advance (2*v) f) (v+1) (z+1) ∧ (advance (2*v) f).coeff (z+1) ≠ 0 := by
  have hv := (h z hz).1
  constructor
  · rintro (_|i) hi
    · cases v with
      | zero => simp [advance_zero] at hi
      | succ v => exact False.elim (hi (by simp [advance_zero,h.left (show 0 < v+1 by omega)]))
    · by_contra! hh
      rw [advance_succ] at hi
      rcases lt_trichotomy (i+1) v with he|rfl|he
      · exact hi (by simp [h.left he,h.left (show i < v by omega)])
      · exact hi (by simp [h.left (show i < i+1 by omega)])
      · exact hi (by simp [h.right (show z < i by omega),h.right (show z < i+1 by omega)])
  · rw [advance_succ,h.right (show z < z+1 by omega),mul_zero,sub_zero]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show 2*z+1 ≠ 2*v by omega))) hz

lemma multiplication (h : Kills Λ (k+1) false f) : Kills Λ k true f := by
  intro w hw
  simpa [word,letter,write] using h (false::w) (by simp [hw])

lemma diag_left (h : Inside f v z) (h₁ : v < z) (hv : f.coeff v ≠ 0) :
    Inside (diag (2*z) f) v (z-1) ∧ (diag (2*z) f).coeff v ≠ 0 := by
  constructor
  · intro i hi
    rw [diag_coeff] at hi
    have := h i (right_ne_zero_of_mul hi)
    have hne : i ≠ z := by rintro rfl; simp at hi
    omega
  · rw [diag_coeff]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show 2*v ≠ 2*z by omega))) hv

lemma diag_right (h : Inside f v z) (h₁ : v < z) (hz : f.coeff z ≠ 0) :
    Inside (diag (2*v) f) (v+1) z ∧ (diag (2*v) f).coeff z ≠ 0 := by
  constructor
  · intro i hi
    rw [diag_coeff] at hi
    have := h i (right_ne_zero_of_mul hi)
    have hne : i ≠ v := by rintro rfl; simp at hi
    omega
  · rw [diag_coeff]
    exact mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast (show 2*z ≠ 2*v by omega))) hz

lemma extrema (h : Inside f v z) {i : ℕ} (hi : f.coeff i ≠ 0) :
    ∃ a b : ℕ, v ≤ a ∧ b ≤ z ∧ Inside f a b ∧ f.coeff a ≠ 0 ∧ f.coeff b ≠ 0 := by
  have hn : f.support.Nonempty := ⟨i,mem_support_iff.mpr hi⟩
  have ha := mem_support_iff.mp (min'_mem _ hn)
  have hb := mem_support_iff.mp (max'_mem _ hn)
  exact ⟨_,_,(h _ ha).1,(h _ hb).2,fun i hi =>
    ⟨min'_le _ _ (mem_support_iff.mpr hi),le_max' _ _ (mem_support_iff.mpr hi)⟩,ha,hb⟩

theorem detect (h : Kills Λ k odd f) (hp : odd = decide (k%2 = 1))
    (hf : Inside f v z) (hw : z ≤ v + k/2)
    {i j : ℕ} (hi : f.coeff i ≠ 0) (hl : i ≤ j) (hr : j ≤ i + (k+1)/2) :
    Λ (A^j) = 0 := by
  induction k generalizing odd f v z i with
  | zero =>
    have := hf i hi
    have he : f = f.coeff i • (X^j : P) := by
      ext a
      rw [coeff_smul,coeff_X_pow]
      split
      · subst a; rw [show j = i by omega,smul_eq_mul,mul_one]
      · rw [smul_zero];exact by_contra fun ha => by have := hf a ha;omega
    have hh := h [] rfl
    rw [hp,he] at hh
    simp [word,write,hi] at hh
    exact hh
  | succ k ih =>
    obtain ⟨a,b,hv,hz,hf,ha,hb⟩ := extrema hf hi
    have := hf i hi
    cases odd with
    | false =>
      have hk : k % 2 = 1 := by simp at hp;omega
      by_cases he : a=b
      · exact ih (multiplication h) (by simp [hk]) hf (by omega) hi hl (by omega)
      have hab : a < b := by omega
      by_cases hj : j ≤ a + (k+1)/2
      · obtain ⟨h₁,h₂⟩ := diag_left hf hab ha
        exact ih (show Kills Λ k true _ from h.elim (2*b)) (by simp [hk]) h₁ (by omega) h₂
          (by omega) hj
      · obtain ⟨h₁,h₂⟩ := diag_right hf hab hb
        exact ih (show Kills Λ k true _ from h.elim (2*a)) (by simp [hk]) h₁ (by omega) h₂
          (by omega) (by omega)
    | true =>
      have hk : k % 2 = 0 := by simp at hp;omega
      by_cases hj : j ≤ a + (k+1)/2
      · obtain ⟨h₁,h₂⟩ := downshift hf ha
        exact ih (show Kills Λ k false _ from h.elim (2*b+1)) (by simp [hk]) h₁ (by omega) h₂
          (by omega) hj
      · obtain ⟨h₁,h₂⟩ := upshift hf hb
        exact ih (show Kills Λ k false _ from h.elim (2*a)) (by simp [hk]) h₁ (by omega) h₂
          (by omega) (by omega)

end SpechtRankSeparation.Operator
