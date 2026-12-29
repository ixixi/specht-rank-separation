module

public import SpechtRankSeparation.BidirCorrection

/-! Local elimination of the two opposite correction terms at a cut. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Split Pools Cube Active
variable {m n N a d s t r : ℕ}

def turn (e : Fin a ≃ Fin m ⊕ Fin n) : Fin a ≃ Fin n ⊕ Fin m :=
  e.trans (Equiv.sumComm _ _)

def stretch (e : Fin a ≃ Fin m ⊕ Fin n) (f : Fin N ≃ Fin a ⊕ Fin d) :
    Fin N ≃ Fin m ⊕ Fin (n+d) :=
  f.trans ((Equiv.sumCongr e (Equiv.refl _)).trans ((Equiv.sumAssoc _ _ _).trans
    (Equiv.sumCongr (Equiv.refl _) finSumFinEquiv)))

theorem split_mem₁ (e : Fin a ≃ Fin m ⊕ Fin n) (S : Finset (Fin a)) (i : Fin m) :
    i ∈ (split e S).1 ↔ e.symm (Sum.inl i) ∈ S := by
  change i ∈ (S.map e.toEmbedding).toLeft ↔ _
  simp [mem_map_equiv]

theorem split_mem₂ (e : Fin a ≃ Fin m ⊕ Fin n) (S : Finset (Fin a)) (i : Fin n) :
    i ∈ (split e S).2 ↔ e.symm (Sum.inr i) ∈ S := by
  change i ∈ (S.map e.toEmbedding).toRight ↔ _
  simp [mem_map_equiv]

theorem turn_split (e : Fin a ≃ Fin m ⊕ Fin n) (S : Finset (Fin a)) :
    split (turn e) S = ((split e S).2,(split e S).1) := by
  ext <;> simp [split_mem₁,split_mem₂,turn]

theorem stretch_split (e : Fin a ≃ Fin m ⊕ Fin n) (f : Fin N ≃ Fin a ⊕ Fin d) (S : Finset (Fin N)) :
    (split (stretch e f) S).1 = (split e (split f S).1).1 ∧
      split (finSumFinEquiv (m := n) (n := d)).symm (split (stretch e f) S).2 =
      ((split e (split f S).1).2,(split f S).2) := by
  constructor <;> ext <;> simp only [split_mem₁,split_mem₂] <;> simp [stretch]

theorem prod_assoc (e : Fin a ≃ Fin m ⊕ Fin n) (f : Fin N ≃ Fin a ⊕ Fin d)
    (x : Input m) (y : Input n) (z : Input d) :
    prod f (prod e x y) z = prod (stretch e f) x (prod finSumFinEquiv.symm y z) := by
  funext S
  simp only [prod,combine,(stretch_split e f S).1,(stretch_split e f S).2,mul_assoc]

def Hom (k : ℕ) (x : Input m) := ∀ S, S.card ≠ k → x S = 0

theorem Hom.exact {k : ℕ} {x : Input m} (hx : Hom k x) {S} (hS : x S ≠ 0) :
    S.card = k := by_contra (fun h => hS (hx _ h))

theorem prod_ne {x : Input m} {y : Input n} {S : Finset (Fin a)}
    {e : Fin a ≃ Fin m ⊕ Fin n} (h : prod e x y S ≠ 0) :
    x (split e S).1 ≠ 0 ∧ y (split e S).2 ≠ 0 := mul_ne_zero_iff.mp h

def Limit (e : Fin a ≃ Fin m ⊕ Fin n) (r : ℕ) (y : Input a) :=
  ∀ S, y S ≠ 0 → (split e S).2.card ≤ r

theorem cut_total (e : Fin a ≃ Fin m ⊕ Fin n) (f : Fin N ≃ Fin a ⊕ Fin d)
    {x : Input N} (hx : Hom (2*(t+r+s)) x)
    (bound : ∀ S, x S ≠ 0 → 2*(r+s) ≤ (split (stretch e f) S).2.card)
    {y z y' z' : Input a}
    (hy : Hom (t+r) y) (hz : Hom (t+r) z) (hy' : Hom (t+r) y') (hz' : Hom (t+r) z')
    (by₁ : Limit e r y) (bz₁ : Limit e r z) (by₂ : Limit e r y') (bz₂ : Limit e r z')
    (eqy : ∀ S, (split e S).2.card = r → y S = y' S)
    (eqz : ∀ S, (split e S).2.card = r → z S = z' S)
    {u v : Input d} (hu : Hom s u) (hv : Hom s v) :
    total x (prod f y u) (prod f z v) = total x (prod f y' u) (prod f z' v) := by
  classical
  apply sum_congr rfl
  rintro ⟨O,A,B,C⟩ _
  let c := fun S => (split e (split f S).1).2.card
  have key {Y Z : Input a} (hY : Hom (t+r) Y) (hZ : Hom (t+r) Z)
      (bY : Limit e r Y) (bZ : Limit e r Z)
      (h : raw x (prod f Y u) (prod f Z v) (O,A,B,C) ≠ 0) :
      O = ∅ ∧ C = ∅ ∧ c B = r ∧ c A = r := by
    obtain ⟨hO,hC,hab,hs,hb,ha⟩ := sender_only hx (prod_layer f hY hu) (prod_layer f hZ hv) h
    have h₁ := bound _ hs
    rw [split_union,card_union_of_disjoint ((split_disjoint (stretch e f) _ _).mp hab).2] at h₁
    have h₂ := split_card finSumFinEquiv.symm (split (stretch e f) A).2
    have h₃ := split_card finSumFinEquiv.symm (split (stretch e f) B).2
    rw [(stretch_split e f A).2] at h₂
    rw [(stretch_split e f B).2] at h₃
    dsimp only at h₂ h₃
    have := bY _ (prod_ne hb).1
    have := bZ _ (prod_ne ha).1
    have := hu.exact (prod_ne hb).2
    have := hv.exact (prod_ne ha).2
    exact ⟨hO,hC,by unfold c; omega,by unfold c; omega⟩
  by_cases h : O = ∅ ∧ C = ∅ ∧ c B = r ∧ c A = r
  · obtain ⟨rfl,rfl,hB,hA⟩ := h
    simp only [raw,empty_union,union_empty,prod,combine,eqy _ hB,eqz _ hA]
  · exact (by_contra fun hh => h (key hy hz by₁ bz₁ hh)).trans
      (by_contra fun hh => h (key hy' hz' by₂ bz₂ hh)).symm

end SpechtRankSeparation.Bidir
