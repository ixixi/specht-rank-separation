module

public import SpechtRankSeparation.VacantGraph
public import Mathlib.Combinatorics.Additive.AP.Three.Defs
public import Mathlib.Data.ZMod.Basic

/-! The construction works over a cyclic group of composite order.
Only differences of individual coordinates are used in collision bounds. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant
variable {q p l : ℕ} [NeZero q]

abbrev Weight (p q : ℕ) := Fin p → ZMod q
abbrev Sample (p q : ℕ) := Weight p q × ZMod q × ZMod q

def ProgressionFree (S : Finset (ZMod q)) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c + c → a = c ∧ b = c

omit [NeZero q] in
theorem free_set {d : ℕ} (hq : 2*d ≤ q) :
    ∃ S : Finset (ZMod q), S.card = rothNumberNat d ∧ ProgressionFree S := by
  obtain ⟨U,hU,hc,hf⟩ := rothNumberNat_spec d
  have hu {x : ℕ} (hx : x ∈ U) := mem_range.mp (hU hx)
  refine ⟨U.image (Nat.cast : ℕ → ZMod q),?_,?_⟩
  · rw [card_image_of_injOn,hc]
    intro a ha b hb h
    have := hu ha
    have := hu hb
    exact (ZMod.val_natCast_of_lt (n := q) (show a < q by omega)).symm.trans
      ((congrArg ZMod.val h).trans (ZMod.val_natCast_of_lt (by omega)))
  intro a ha b hb c hc h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hc
  rw [← Nat.cast_add,← Nat.cast_add] at h
  have he := congrArg ZMod.val h
  have := hu hi
  have := hu hj
  have := hu hk
  rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at he
  have := threeAPFree_iff_eq_right.mp hf hi hk hj he
  rw [show i = k by omega,show j = k by omega]
  exact ⟨rfl,rfl⟩

def score (w : Weight p q) (A : Blk p) := ∑ i ∈ A, w i

def seed (e : Link p) (x : Weight p q × ZMod q) : Sample p q :=
  (x.1,x.2 - score x.1 (center e), x.2 + score x.1 e.1)

def event (S : Finset (ZMod q)) (e : Link p) : Finset (Sample p q) :=
  (univ ×ˢ S).image (seed e)

def live (S : Finset (ZMod q)) (l : ℕ) (ω : Sample p q) :=
  (pairs p l).filter fun e => ω ∈ event S e

def ha (ω : Sample p q) (A : Blk p) := ω.2.1 + score ω.1 A
def hb (ω : Sample p q) (A : Blk p) := ω.2.2 - score ω.1 A
def hc (ω : Sample p q) (A : Blk p) := ω.2.1 + ω.2.2 + score ω.1 A

omit [NeZero q] in
theorem hash_add (ω : Sample p q) {e : Link p} (he : e ∈ pairs p l) :
    ha ω (center e) + hb ω e.1 = hc ω e.2 := by
  unfold ha hb hc score center
  rw [sum_union (mem_pairs.mp he).2.2]
  abel

theorem event_iff {S : Finset (ZMod q)} {ω : Sample p q} {e : Link p} :
    ω ∈ event S e ↔ ha ω (center e) ∈ S ∧ ha ω (center e) = hb ω e.1 := by
  constructor
  · intro h
    obtain ⟨⟨w,s⟩,hh,rfl⟩ := mem_image.mp h
    simpa [ha,hb,seed] using (mem_product.mp hh).2
  · rintro ⟨h,h'⟩
    refine mem_image.mpr ⟨(ω.1,ha ω (center e)),mem_product.mpr ⟨mem_univ _,h⟩,?_⟩
    unfold seed; dsimp only
    rw [show ha ω (center e) - score ω.1 (center e) = ω.2.1 by simp [ha],h',
      show hb ω e.1 + score ω.1 e.1 = ω.2.2 by simp [hb]]

theorem event_card (S : Finset (ZMod q)) (e : Link p) :
    (event S e).card = Fintype.card (Weight p q) * S.card := by
  rw [event,card_image_of_injOn,card_product,card_univ]
  rintro ⟨w,a⟩ _ ⟨v,b⟩ _ h
  simp only [seed,Prod.mk.injEq] at h
  obtain ⟨rfl,_,h⟩ := h
  rw [add_right_cancel h]

theorem induced {S : Finset (ZMod q)} (hf : ProgressionFree S) {ω : Sample p q}
    {e f g : Link p} (he : e ∈ live S l ω) (hf' : f ∈ live S l ω) (hg : g ∈ live S l ω)
    (h : center e = f.1 ∪ g.2) : (f.1,g.2) ∈ live S l ω := by
  obtain ⟨he,he'⟩ := mem_filter.mp he
  obtain ⟨hf',hF⟩ := mem_filter.mp hf'
  obtain ⟨hg,hG⟩ := mem_filter.mp hg
  have h₁ := (mem_pairs.mp hf').1
  have h₂ := (mem_pairs.mp hg).2.1
  have hh : (f.1,g.2) ∈ pairs p l := mem_pairs.mpr ⟨h₁,h₂,card_union_eq_card_add_card.mp
    (by rw [← h,h₁,h₂,center_card he,two_mul])⟩
  obtain ⟨hea,_⟩ := event_iff.mp he'
  obtain ⟨hfa,hfb⟩ := event_iff.mp hF
  obtain ⟨hga,hgb⟩ := event_iff.mp hG
  have H := hash_add ω hh
  rw [show center (f.1,g.2) = center e from h.symm,← hash_add ω hg,← hgb] at H
  have H' := hf _ hea _ (hfb ▸ hfa : hb ω f.1 ∈ S) _ hga H
  exact mem_filter.mpr ⟨hh,event_iff.mpr (by
    rw [show center (f.1,g.2) = center e from h.symm]
    exact ⟨hea,H'.1.trans H'.2.symm⟩)⟩

end SpechtRankSeparation.Vacant
