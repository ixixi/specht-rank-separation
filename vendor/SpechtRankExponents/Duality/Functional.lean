module

public import SpechtRankExponents.Duality.Order
public import Mathlib.Analysis.SpecificLimits.Basic

/-! A normalized real character of a total restriction order, obtained
by squeezing between lower and upper rational cuts. -/
@[expose] public section
noncomputable section
open Filter Topology
namespace SpechtRankExponents.Duality.Good
variable {A : Type*} [CommSemiring A] {R : A → A → Prop}
variable (h : Good R) (total : ∀ a b, R a b ∨ R b a)

/-- Lower rational approximations. -/
def cut (R : A → A → Prop) (a : A) : Set ℝ :=
  {z | ∃ p q : ℕ, 0 < p ∧ R q (p*a) ∧ z = (q:ℝ)/p}

def price (R : A → A → Prop) (a : A) : ℝ := sSup (cut R a)

include h

theorem zero_mem (a : A) : 0 ∈ cut R a :=
  ⟨1,0,by decide,by simpa using h.nonneg a,by simp⟩

theorem upper_cut {a : A} {p q : ℕ} (hp : 0 < p) (hq : R (p*a) q) :
    ∀ z ∈ cut R a, z ≤ (q:ℝ)/p := by
  rintro z ⟨r,s,hr,hs,rfl⟩
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : R ((s*p : ℕ) : A) ((q*r : ℕ) : A) := by
    rw [Nat.cast_mul,Nat.cast_mul]
    apply h.trans (h.mul hs p)
    convert h.mul hq r using 1
    ring
  exact_mod_cast h.faithful hu

theorem price_upper {a : A} {p q : ℕ} (hp : 0 < p) (hq : R (p*a) q) :
    price R a ≤ (q:ℝ)/p :=
  csSup_le ⟨0,h.zero_mem a⟩ (h.upper_cut hp hq)

theorem bdd (a : A) : BddAbove (cut R a) := by
  obtain ⟨k,hk⟩ := h.upper a
  exact ⟨_,h.upper_cut (a:=a) (q:=k) (p:=1) (by decide) (by simpa using hk)⟩

theorem price_lower {a : A} {p q : ℕ} (hp : 0 < p) (hq : R q (p*a)) :
    (q:ℝ)/p ≤ price R a :=
  le_csSup (h.bdd a) ⟨p,q,hp,hq,rfl⟩

theorem price_nat (n : ℕ) : price R (n:A) = n := by
  have h₁ : R ((1:ℕ) * (n:A)) n := by simpa using h.refl (n:A)
  have h₂ : R n ((1:ℕ) * (n:A)) := by simpa using h.refl (n:A)
  apply le_antisymm
  · simpa using h.price_upper (by decide) h₁
  · simpa using h.price_lower (by decide) h₂

theorem price_mono {a b : A} (hab : R a b) : price R a ≤ price R b := by
  apply csSup_le_csSup (h.bdd b) ⟨0,h.zero_mem a⟩
  rintro z ⟨p,q,hp,hq,rfl⟩
  refine ⟨p,q,hp,h.trans hq ?_,rfl⟩
  exact h.mul₂ (h.refl p) hab

include total

theorem interval (a : A) : ∃ k : ℕ, R k a ∧ R a ((k+1 : ℕ) : A) := by
  classical
  have hex : ∃ k : ℕ, R a ((k+1 : ℕ) : A) := by
    obtain ⟨k,hk⟩ := h.upper a
    exact ⟨k,h.trans hk (h.nat (Nat.le_succ k))⟩
  refine ⟨Nat.find hex,?_,Nat.find_spec hex⟩
  rcases eq_zero_or_pos (Nat.find hex) with he|he
  · rw [he,Nat.cast_zero]
    exact h.nonneg _
  refine (total _ _).resolve_right (fun hu => ?_)
  apply Nat.find_min hex (Nat.sub_lt he (by decide : 0 < 1))
  rwa [Nat.sub_add_cancel he]

/-- Simultaneous lower and upper approximations with equal denominators. -/
theorem approx (a : A) : ∃ k : ℕ → ℕ,
    (∀ n : ℕ, R (k n) (n*a) ∧ R (n*a) ((k n+1 : ℕ) : A)) ∧
    Tendsto (fun n : ℕ => (k n : ℝ)/n) atTop (𝓝 (price R a)) ∧
    Tendsto (fun n : ℕ => ((k n+1 : ℕ) : ℝ)/n) atTop (𝓝 (price R a)) := by
  choose k hk using fun n : ℕ => h.interval total (n*a)
  refine ⟨k,hk,?_⟩
  have h₁ := (tendsto_const_nhds (x:=price R a) (f:=(atTop : Filter ℕ)))
  have h₂ : Tendsto (fun n : ℕ => (1:ℝ)/n) atTop (𝓝 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hl : ∀ᶠ n in atTop, (k n:ℝ)/n ≤ price R a := by
    filter_upwards [eventually_gt_atTop 0] with n hn using h.price_lower hn (hk n).1
  have hu : ∀ᶠ n in atTop, price R a ≤ ((k n+1 : ℕ):ℝ)/n := by
    filter_upwards [eventually_gt_atTop 0] with n hn using h.price_upper hn (hk n).2
  constructor
  · have ht := h₁.sub h₂
    rw [sub_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' ht h₁ ?_ hl
    filter_upwards [hu] with n hn
    rw [Nat.cast_add,Nat.cast_one,add_div] at hn
    exact sub_le_iff_le_add.mpr hn
  · have ht := h₁.add h₂
    rw [add_zero] at ht
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ ht hu ?_
    filter_upwards [hl] with n hn
    rw [Nat.cast_add,Nat.cast_one,add_div]
    exact add_le_add_left hn _

theorem price_add (a b : A) : price R (a+b) = price R a + price R b := by
  obtain ⟨j,hj,jl,ju⟩ := h.approx total a
  obtain ⟨k,hk,kl,ku⟩ := h.approx total b
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (ju.add ku)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div,← Nat.cast_add]
    apply h.price_upper hn
    rw [Nat.cast_add,mul_add]
    exact h.add₂ (hj n).2 (hk n).2
  · apply le_of_tendsto_of_tendsto (jl.add kl) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [← add_div,← Nat.cast_add]
    apply h.price_lower hn
    rw [Nat.cast_add,mul_add]
    exact h.add₂ (hj n).1 (hk n).1

theorem price_mul (a b : A) : price R (a*b) = price R a * price R b := by
  obtain ⟨j,hj,jl,ju⟩ := h.approx total a
  obtain ⟨k,hk,kl,ku⟩ := h.approx total b
  apply le_antisymm
  · apply le_of_tendsto_of_tendsto tendsto_const_nhds (ju.mul ku)
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    apply h.price_upper (by positivity)
    rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm (n:A) (n:A)]
    exact h.mul₂ (hj n).2 (hk n).2
  · apply le_of_tendsto_of_tendsto (jl.mul kl) tendsto_const_nhds
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [div_mul_div_comm,← Nat.cast_mul,← Nat.cast_mul]
    apply h.price_lower (by positivity)
    rw [Nat.cast_mul,Nat.cast_mul,mul_mul_mul_comm (n:A) (n:A)]
    exact h.mul₂ (hj n).1 (hk n).1

omit total in
theorem character : ∃ f : A →+* ℝ, ∀ a b, R a b → f a ≤ f b := by
  obtain ⟨T,ht,hg,htot⟩ := h.total_extension
  refine ⟨{ toFun := price T
            map_zero' := by simpa using hg.price_nat 0
            map_one' := by simpa using hg.price_nat 1
            map_add' := hg.price_add htot
            map_mul' := hg.price_mul htot },
    fun a b hab => hg.price_mono (ht a b hab)⟩

end SpechtRankExponents.Duality.Good
