module

public import SpechtRankExponents.Duality.Comparison

/-! Force every strict lower rational bound at once by taking a directed
union. This gives an attaining character without any topology on the
space of characters. -/
@[expose] public section
noncomputable section
namespace SpechtRankExponents.Duality.Good

variable {A : Type*} [CommSemiring A] {R : A → A → Prop}
  {p q : ℕ} {x : A} {r : ℝ}

/-- Allow clearing a common positive denominator. -/
def scaled (R : A → A → Prop) (a b : A) : Prop :=
  ∃ n : ℕ, 0 < n ∧ R (n*a) (n*b)

theorem sub_scaled : R ≤ scaled R :=
  fun _ _ hab => ⟨1,by decide,by simpa using hab⟩

variable (h : Good R)
include h

theorem scaled_good : Good (scaled R) where
  refl a := sub_scaled a a (h.refl a)
  trans := by
    rintro a b c ⟨m,hm,hab⟩ ⟨n,hn,hbc⟩
    refine ⟨m*n,Nat.mul_pos hm hn,?_⟩
    rw [Nat.cast_mul]
    apply h.trans (b:=(m:A)*n*b)
    · convert h.mul hab n using 1 <;> ring
    · convert h.mul hbc m using 1 <;> ring
  add := by
    rintro a b ⟨n,hn,hab⟩ c
    exact ⟨n,hn,by rw [mul_add,mul_add]; exact h.add hab _⟩
  mul := by
    rintro a b ⟨n,hn,hab⟩ c
    exact ⟨n,hn,by rw [← mul_assoc,← mul_assoc]; exact h.mul hab c⟩
  nonneg a := sub_scaled _ _ (h.nonneg a)
  lower ha := sub_scaled _ _ (h.lower ha)
  upper a := by
    obtain ⟨n,hn⟩ := h.upper a
    exact ⟨n,sub_scaled _ _ hn⟩
  faithful := by
    rintro a b ⟨n,hn,hab⟩
    rw [← Nat.cast_mul,← Nat.cast_mul] at hab
    exact Nat.le_of_mul_le_mul_left (h.faithful hab) hn

theorem extend_mono {p' q' : ℕ} (x : A) (hp : 0 < p') (hle : q*p' ≤ q'*p) :
    scaled (extend R (p*x) q) ≤ scaled (extend R (p'*x) q') := by
  rintro a b ⟨n,hn,c,hc⟩
  refine ⟨n*p',Nat.mul_pos hn hp,p*c,?_⟩
  have hu := h.add₂ (h.refl ((n:A)*b*p')) (h.mul (h.nat hle) c)
  rw [Nat.cast_mul,Nat.cast_mul] at hu
  rw [Nat.cast_mul]
  apply h.trans (b:=((n:A)*b+q*c)*p')
  · convert h.mul hc p' using 1
    ring
  · convert hu using 1 <;> ring

omit h in
def above (R : A → A → Prop) (x : A) (r : ℝ) (a b : A) : Prop :=
  ∃ p q : ℕ, 0 < p ∧ (q:ℝ) < p*r ∧ scaled (extend R (p*x) q) a b

theorem sub_above (x : A) (hr : 0 < r) : R ≤ above R x r :=
  fun a b hab => ⟨1,0,by decide,by simpa using hr,
    sub_scaled a b (h.sub_extend _ _ a b hab)⟩

theorem above_good (hr : 1 < r)
    (H : ∀ n m : ℕ, 0 < n → R (x^n) m → r^n ≤ (m:ℝ)) : Good (above R x r) where
  refl a := h.sub_above x (zero_lt_one.trans hr) _ _ (h.refl a)
  trans := by
    rintro a b c ⟨p,q,hp,hq,hab⟩ ⟨u,v,hu,hv,hbc⟩
    rcases le_total (q*u) (v*p) with he|he
    · exact ⟨u,v,hu,hv,(h.force hr H hu hv).scaled_good.trans
        (h.extend_mono x hu he a b hab) hbc⟩
    · exact ⟨p,q,hp,hq,(h.force hr H hp hq).scaled_good.trans hab
        (h.extend_mono x hp he b c hbc)⟩
  add := by
    rintro a b ⟨p,q,hp,hq,hab⟩ c
    exact ⟨p,q,hp,hq,(h.force hr H hp hq).scaled_good.add hab c⟩
  mul := by
    rintro a b ⟨p,q,hp,hq,hab⟩ c
    exact ⟨p,q,hp,hq,(h.force hr H hp hq).scaled_good.mul hab c⟩
  nonneg a := h.sub_above x (zero_lt_one.trans hr) _ _ (h.nonneg a)
  lower ha := h.sub_above x (zero_lt_one.trans hr) _ _ (h.lower ha)
  upper a := by
    obtain ⟨n,hn⟩ := h.upper a
    exact ⟨n,h.sub_above x (zero_lt_one.trans hr) _ _ hn⟩
  faithful := by
    rintro a b ⟨p,q,hp,hq,hab⟩
    exact (h.force hr H hp hq).scaled_good.faithful hab

/-- The direction of Strassen duality needed for asymptotic rank:
a common lower bound on the roots of all power ranks is attained or
exceeded by a normalized monotone character. -/
theorem attain (hr : 1 ≤ r)
    (H : ∀ n m : ℕ, 0 < n → R (x^n) m → r^n ≤ (m:ℝ)) :
    ∃ f : A →+* ℝ, (∀ a b, R a b → f a ≤ f b) ∧ r ≤ f x := by
  rcases hr.eq_or_lt with h₁|h₁
  · have hx : x ≠ 0 := by
      intro he
      have hu := H 1 0 (by decide) (by simpa [he] using h.refl 0)
      simp [← h₁] at hu
      exact zero_lt_one.not_ge hu
    obtain ⟨f,hf⟩ := h.character
    exact ⟨f,hf,by simpa [← h₁] using hf _ _ (h.lower hx)⟩
  obtain ⟨f,hf⟩ := (h.above_good h₁ H).character
  have hm : ∀ a b, R a b → f a ≤ f b :=
    fun a b hab => hf _ _ (h.sub_above x (zero_lt_one.trans h₁) a b hab)
  refine ⟨f,hm,?_⟩
  have hx : 0 ≤ f x := by simpa using hm _ _ (h.nonneg x)
  by_contra! hlt
  obtain ⟨p,hp⟩ := exists_nat_gt (1 / (r - f x))
  have hp' : 0 < p := by
    have : 0 < (p:ℝ) := (one_div_pos.mpr (sub_pos.mpr hlt)).trans hp
    exact_mod_cast this
  rw [div_lt_iff₀ (sub_pos.mpr hlt)] at hp
  let q := ⌊(p:ℝ) * f x⌋₊ + 1
  have hq : (q:ℝ) < p*r := by
    unfold q
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [hp,Nat.floor_le (mul_nonneg (Nat.cast_nonneg p) hx)]
  have hu := hf (q:A) (p*x) ⟨p,q,hp',hq,sub_scaled _ _ (h.extend_comparison _ _)⟩
  rw [map_natCast,map_mul,map_natCast] at hu
  unfold q at hu
  rw [Nat.cast_add,Nat.cast_one] at hu
  exact (Nat.lt_floor_add_one _).not_ge hu

end SpechtRankExponents.Duality.Good
