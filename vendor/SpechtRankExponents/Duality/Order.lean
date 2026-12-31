module

public import Mathlib.Order.Zorn
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith

/-! Total extensions of Strassen preorders. We use the one-comparison
extension of Schrijver's proof of Strassen's semiring theorem. In the
maximality argument two failed comparisons can be combined directly,
without constructing the asymptotic closure. -/
@[expose] public section
noncomputable section
namespace SpechtRankExponents.Duality
variable {A : Type*} [CommSemiring A]

/-- The restriction order has a unit below every nonzero element. -/
structure Good (R : A → A → Prop) : Prop where
  refl (a) : R a a
  trans {a b c} : R a b → R b c → R a c
  add {a b} : R a b → ∀ c, R (a+c) (b+c)
  mul {a b} : R a b → ∀ c, R (a*c) (b*c)
  nonneg (a) : R 0 a
  lower {a} : a ≠ 0 → R 1 a
  upper (a) : ∃ n : ℕ, R a n
  faithful {m n : ℕ} : R m n → m ≤ n

namespace Good
variable {R : A → A → Prop} (h : Good R) {a b c d : A}
include h

theorem add₂ (hab : R a b) (hcd : R c d) : R (a+c) (b+d) := by
  apply h.trans (h.add hab c)
  simpa only [add_comm b] using h.add hcd b

theorem mul₂ (hab : R a b) (hcd : R c d) : R (a*c) (b*d) := by
  apply h.trans (h.mul hab c)
  simpa only [mul_comm b] using h.mul hcd b

theorem weaken (a b : A) : R a (a+b) := by
  simpa only [add_zero] using h.add₂ (h.refl a) (h.nonneg b)

theorem nat {m n : ℕ} (hs : m ≤ n) : R m n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hs
  rw [Nat.cast_add]
  exact h.weaken _ _

theorem repeat_add (hab : R (a+c) (b+c)) (n : ℕ) :
    R (n*a+c) (n*b+c) := by
  induction n with
  | zero => simpa using h.refl c
  | succ n ih =>
    rw [Nat.cast_succ,add_mul,add_mul,one_mul,one_mul]
    have h₁ := h.add hab (n*a)
    have h₂ := h.add ih b
    convert h.trans h₁ (by convert h₂ using 1 <;> ring : R (b+c+n*a) (n*b+b+c)) using 1
    ring

theorem no_loss (c : A) (hc : R (1+c) c) : False := by
  obtain ⟨k,hk⟩ := h.upper c
  have hu := h.repeat_add (a:=1) (b:=0) (c:=c) (by simpa using hc) (k+1)
  simp only [mul_zero, zero_add, mul_one] at hu
  exact (Nat.not_succ_le_self k) (h.faithful (h.trans (h.weaken _ c) (h.trans hu hk)))

omit h in
/-- Add the comparison b ≤ a by adjoining all multiples at once. -/
def extend (R : A → A → Prop) (a b x y : A) : Prop :=
  ∃ c, R (x+a*c) (y+b*c)

theorem sub_extend (a b : A) : R ≤ extend R a b := by
  intro x y hxy
  exact ⟨0,by simpa using h.add hxy 0⟩

theorem extend_comparison (a b : A) : extend R a b b a := by
  refine ⟨1,?_⟩
  simpa only [mul_one,add_comm b] using h.refl (a+b)

/-- An extension fails only if a multiple of the reverse comparison
creates a strict drop, with an additive catalyst. -/
theorem extend_good (H : ∀ c t, R (1+a*c+t) (b*c+t) → False) :
    Good (extend R a b) where
  refl x := h.sub_extend _ _ x x (h.refl x)
  trans := by
    rintro x y z ⟨c,hc⟩ ⟨d,hd⟩
    refine ⟨c+d,?_⟩
    convert h.trans (h.add hc (a*d))
      (by convert h.add hd (b*c) using 1 <;> ring : R (y+b*c+a*d) (z+b*(c+d))) using 1
    ring
  add := by
    rintro x y ⟨c,hc⟩ d
    refine ⟨c,?_⟩
    convert h.add hc d using 1 <;> ring
  mul := by
    rintro x y ⟨c,hc⟩ d
    refine ⟨c*d,?_⟩
    convert h.mul hc d using 1 <;> ring
  nonneg x := h.sub_extend _ _ 0 x (h.nonneg x)
  lower hx := h.sub_extend _ _ 1 _ (h.lower hx)
  upper x := by
    obtain ⟨n,hn⟩ := h.upper x
    exact ⟨n,h.sub_extend _ _ _ _ hn⟩
  faithful := by
    rintro m n ⟨c,hc⟩
    by_contra! hx
    apply H c n
    have hu := h.trans (h.add (h.nat (Nat.succ_le_of_lt hx)) (a*c)) hc
    rw [Nat.cast_succ] at hu
    convert hu using 1 <;> ring

theorem opposing {x y : A} (hx : R (1+a*c+x) (b*c+x))
    (hy : R (1+b*d+y) (a*d+y)) : False := by
  by_cases hc : c = 0
  · apply h.no_loss x
    simpa [hc] using hx
  have ht := h.add₂ (h.mul hx d) (h.mul hy c)
  let z := (b*c+x)*d + (a*d+y)*c
  apply h.no_loss z
  apply h.trans (h.add (h.trans (h.lower hc) (h.weaken c d)) z)
  convert ht using 1
  unfold z
  ring

theorem total_of_maximal (hm : ∀ T, Good T → R ≤ T → T ≤ R) (a b : A) :
    R a b ∨ R b a := by
  by_cases H : ∀ c t, R (1+a*c+t) (b*c+t) → False
  · exact .inr (hm _ (h.extend_good H) (h.sub_extend a b) _ _ (h.extend_comparison a b))
  push Not at H
  obtain ⟨c,x,hx,_⟩ := H
  exact .inl (hm _ (h.extend_good (fun _ _ hy => h.opposing hx hy))
    (h.sub_extend b a) _ _ (h.extend_comparison b a))

theorem total_extension : ∃ T, R ≤ T ∧ Good T ∧ ∀ a b, T a b ∨ T b a := by
  have chain : ∀ C ⊆ {T : A → A → Prop | Good T}, IsChain (· ≤ ·) C →
      ∀ R₀ ∈ C, ∃ T ∈ {T | Good T}, ∀ U ∈ C, U ≤ T := by
    intro C hc hchain R₀ h₀
    have g : Good R₀ := hc h₀
    let T := fun a b => ∃ U ∈ C, U a b
    refine ⟨T,?_,fun U hU _ _ hu => ⟨U,hU,hu⟩⟩
    change Good T
    constructor
    · exact fun a => ⟨_,h₀,g.refl a⟩
    · rintro a b c ⟨U,hU,hu⟩ ⟨V,hV,hv⟩
      rcases hchain.total hU hV with hl|hl
      · exact ⟨V,hV,(show Good V from hc hV).trans (hl a b hu) hv⟩
      · exact ⟨U,hU,(show Good U from hc hU).trans hu (hl b c hv)⟩
    · rintro a b ⟨U,hU,hu⟩ c
      exact ⟨U,hU,(show Good U from hc hU).add hu c⟩
    · rintro a b ⟨U,hU,hu⟩ c
      exact ⟨U,hU,(show Good U from hc hU).mul hu c⟩
    · exact fun a => ⟨_,h₀,g.nonneg a⟩
    · exact fun ha => ⟨_,h₀,g.lower ha⟩
    · intro a
      obtain ⟨n,hn⟩ := g.upper a
      exact ⟨n,_,h₀,hn⟩
    · rintro m n ⟨U,hU,hu⟩
      exact (show Good U from hc hU).faithful hu
  obtain ⟨T,ht,hg,hm⟩ := zorn_le_nonempty₀ _ chain R h
  exact ⟨T,ht,hg,(show Good T from hg).total_of_maximal (fun _ g h' => hm g h')⟩

end Good
end SpechtRankExponents.Duality
