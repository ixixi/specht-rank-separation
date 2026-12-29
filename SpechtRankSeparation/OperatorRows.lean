module

public import SpechtRankSeparation.Operator

/-! Exact row span on even inputs for an arbitrary output functional. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankSeparation.Operator

lemma derivative_power (i : ℕ) : A * derivative (A^i) = (2*i:ℂ) • (X*A^i) := by
  cases i with
  | zero => simp
  | succ i =>
    have hd : derivative A = C 2 * X := by
      rw [A,map_add,derivative_C,add_zero,derivative_X_sq]
    rw [derivative_pow,hd,smul_eq_C_mul,map_mul]
    simp only [Nat.add_sub_cancel, pow_succ]
    ring

lemma letters (b : Bool) (i : ℕ) :
    letter b (A^i) = (if b then 2*(i:ℂ) else (1:ℂ)) • (X*A^i) ∧
    letter b (X*A^i) =
      (if b then 2*(i:ℂ)+1 else (1:ℂ)) • A^(i+1) -
        (if b then 8*(i:ℂ) else (4:ℂ)) • A^i := by
  have he : X^2 = A - C 4 := by rw [A,add_sub_cancel_right]
  cases b with
  | false =>
    simp [letter,smul_eq_C_mul]
    rw [← mul_assoc,← sq,he,pow_succ]
    ring
  | true =>
    refine ⟨derivative_power i,?_⟩
    simp only [letter,↓reduceIte,LinearMap.comp_apply,LinearMap.mulLeft_apply,derivative_mul,
      derivative_X,one_mul]
    rw [mul_add, mul_left_comm A X,derivative_power,smul_eq_C_mul,smul_eq_C_mul,smul_eq_C_mul,
      show X*(C (2*i:ℂ)*(X*A^i)) = X^2*C (2*i:ℂ)*A^i by ring,he,pow_succ]
    rw [show (8*i:ℂ) = 4*(2*i) by ring,map_add,map_one]
    simp only [map_mul]
    ring

theorem undetectable {Λ : Dual ℂ P} {k i : ℕ} {odd : Bool} (hp : odd = decide (k%2=1))
    (h : ∀ j, i ≤ j → j ≤ i+(k+1)/2 → Λ (A^j) = 0) :
    Kills Λ k odd (X^i) := by
  induction k generalizing i odd with
  | zero =>
    intro w hw
    simp [List.length_eq_zero_iff.mp hw,hp,word,write,h i le_rfl (by omega)]
  | succ k ih =>
    rintro (_|⟨b,w⟩) hw
    · simp at hw
    have hw' : w.length = k := by simpa using hw
    cases odd with
    | false =>
      have hk : k%2=1 := by simp at hp;omega
      have he := ih (odd := true) (i := i) (by simp [hk]) (fun j hj hj' => h j hj (by omega)) w hw'
      simp [write] at he
      simp [word,write,-ite_smul,(letters b i).1,he]
    | true =>
      have hk : k%2=0 := by simp at hp;omega
      have h₁ := ih (odd := false) (i := i) (by simp [hk]) (fun j hj hj' => h j hj (by omega)) w hw'
      have h₂ := ih (odd := false) (i := i+1) (by simp [hk])
        (fun j hj hj' => h j (by omega) (by omega)) w hw'
      simp [write] at h₁ h₂
      simp [word,write,-ite_smul,(letters b i).2,h₁,h₂]

abbrev Input (m : ℕ) := Fin (m+1) → ℂ

def input (m : ℕ) : Input m →ₗ[ℂ] P where
  toFun x := ∑ i, x i • A^(i:ℕ)
  map_add' x y := by simp [add_smul,sum_add_distrib]
  map_smul' c x := by simp [smul_sum,mul_smul]

def enc {m : ℕ} (x : Input m) : P := ∑ i, x i • X^(i:ℕ)

lemma write_enc {m : ℕ} (x : Input m) : write false (enc x) = input m x := by
  simp [write,enc,input,Polynomial.sum_comp]

lemma enc_coeff {m : ℕ} (x : Input m) (i : Fin (m+1)) : (enc x).coeff i = x i := by
  simp [enc,coeff_X_pow,Fin.val_inj]

lemma enc_support {m : ℕ} (x : Input m) : Inside (enc x) 0 m := by
  intro i h
  refine ⟨Nat.zero_le i,?_⟩
  by_contra! hh
  have he (a : Fin (m+1)) : i ≠ a.val := by omega
  exact h (by simp [enc,coeff_X_pow,he])

def observed (Λ : Dual ℂ P) (m : ℕ) : Set (Dual ℂ (Input m)) :=
  {l | ∃ w : List Bool, w.length = 2*m ∧ l = Λ.comp ((word w).comp (input m))}

def readable (Λ : Dual ℂ P) (m : ℕ) : Set (Dual ℂ (Input m)) :=
  {l | ∃ (i : Fin (m+1)) (j : ℕ), i.val ≤ j ∧ j ≤ i.val + m ∧
    Λ (A^j) ≠ 0 ∧ l = LinearMap.proj i}

lemma annihilator {V : Type} [AddCommGroup V] [Module ℂ V] (s : Set (Dual ℂ V)) (x : V) :
    x ∈ (Submodule.span ℂ s).dualCoannihilator ↔ ∀ l ∈ s, l x = 0 := by
  rw [Submodule.mem_dualCoannihilator]
  refine ⟨fun h l hl => h l (Submodule.subset_span hl),?_⟩
  intro hs l hl
  induction hl using Submodule.span_induction with
  | mem f hf => exact hs f hf
  | zero => rfl
  | add a b _ _ h₁ h₂ => simp [h₁,h₂]
  | smul c a _ h => simp [h]

/-- A coordinate i is readable exactly if one of Λ(A^i), ..., Λ(A^(i+m))
is nonzero. Only words of length exactly 2m occur. -/
theorem classification (Λ : Dual ℂ P) (m : ℕ) :
    Submodule.span ℂ (observed Λ m) = Submodule.span ℂ (readable Λ m) := by
  suffices he : (Submodule.span ℂ (observed Λ m)).dualCoannihilator =
      (Submodule.span ℂ (readable Λ m)).dualCoannihilator by
    simpa only [Subspace.dualCoannihilator_dualAnnihilator_eq] using
      congrArg Submodule.dualAnnihilator he
  ext x
  rw [annihilator,annihilator]
  constructor
  · rintro h l ⟨i,j,hi,hj,hne,rfl⟩
    change x i = 0
    have hk : Kills Λ (2*m) false (enc x) := by
      intro w hw
      rw [write_enc]
      exact h _ ⟨w,hw,rfl⟩
    by_contra hx
    exact hne (detect hk (by simp) (enc_support x) (by omega)
      (i := i.val) (by rw [enc_coeff];exact hx) hi (by omega))
  · rintro h l ⟨w,hw,rfl⟩
    simp only [LinearMap.comp_apply,input,LinearMap.coe_mk,AddHom.coe_mk,map_sum,map_smul]
    apply sum_eq_zero
    intro i _
    by_cases hi : x i = 0
    · simp [hi]
    have hh : ∀ j, i.val ≤ j → j ≤ i.val+(2*m+1)/2 → Λ (A^j) = 0 :=
      fun j hj hj' => by_contra fun he => hi (h _ ⟨i,j,hj,by omega,he,rfl⟩)
    have hu := undetectable (odd := false) (by simp) hh w hw
    simpa [write] using congrArg (fun t : ℂ => x i • t) hu

end SpechtRankSeparation.Operator
