module

public import SpechtRankSeparation.VacantHash

/-! Exact collision bounds from an injection on the weight space. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant
variable {q p l : ℕ} [NeZero q]

def shift (i : Fin p) (w : Weight p q) (r : ZMod q) : Weight p q :=
  Function.update w i (w i + r)

omit [NeZero q] in
theorem score_shift {i : Fin p} (w : Weight p q) (r : ZMod q) {A : Blk p} (hi : i ∈ A) :
    score (shift i w r) A = score w A + r := by
  have hs := sum_update_of_mem hi w (w i)
  rw [Function.update_eq_self] at hs
  rw [score,shift,sum_update_of_mem hi,score,hs]
  abel

def ties (q : ℕ) [NeZero q] (A B : Blk p) :=
  univ.filter fun w : Weight p q => score w A = score w B

theorem ties_card {A B : Blk p} (h : A.card = B.card) (hne : A ≠ B) :
    q * (ties q A B).card ≤ Fintype.card (Weight p q) := by
  obtain ⟨i,hi,hi'⟩ := not_subset.mp (show ¬ A ⊆ B from
    fun h' => hne (eq_of_subset_of_card_le h' h.ge))
  let F : ZMod q × Weight p q → Weight p q := fun x => shift i x.2 x.1
  have hf : Set.InjOn F ↑((univ : Finset (ZMod q)) ×ˢ ties q A B) := by
    rintro ⟨r,w⟩ hw ⟨s,u⟩ hu he
    have hh (v : Weight p q) (t : ZMod q) (hv : v ∈ ties q A B) :
        score (shift i v t) A - score (shift i v t) B = t := by
      rw [score_shift _ _ hi,(mem_filter.mp hv).2]
      have hB : score (shift i v t) B = score v B := sum_update_of_notMem hi' v _
      rw [hB,add_sub_cancel_left]
    change shift i w r = shift i u s at he
    have hr := hh w r (mem_product.mp hw).2
    rw [he,hh u s (mem_product.mp hu).2] at hr
    subst s
    suffices w = u from Prod.ext rfl this
    funext j
    have := congrFun he j
    by_cases hj : j = i
    · simpa [shift,hj] using this
    · simpa [shift,hj] using this
  have := card_le_card_of_injOn F (fun _ _ => mem_univ _) hf
  simpa only [card_product,card_univ,ZMod.card] using this

theorem shared {S : Finset (ZMod q)} (hS : ProgressionFree S) {ω : Sample p q}
    {e f : Link p} (he : e ∈ pairs p l) (hf : f ∈ pairs p l)
    (h : center e = center f ∨ e.1 = f.1 ∨ e.2 = f.2)
    (hω : ω ∈ event S e ∩ event S f) :
    score ω.1 (center e) = score ω.1 (center f) ∧ score ω.1 e.1 = score ω.1 f.1 := by
  obtain ⟨ha₁,hb₁⟩ := event_iff.mp (mem_inter.mp hω).1
  obtain ⟨ha₂,hb₂⟩ := event_iff.mp (mem_inter.mp hω).2
  have heq : ha ω (center e) = ha ω (center f) := by
    rcases h with h|h|h
    · rw [h]
    · rw [hb₁,hb₂,h]
    · have h₁ := hash_add ω he
      have h₂ := hash_add ω hf
      rw [← hb₁,h] at h₁
      rw [← hb₂] at h₂
      exact (hS _ ha₁ _ ha₁ _ ha₂ (h₁.trans h₂.symm)).1
  have hbe := hb₁.symm.trans (heq.trans hb₂)
  rw [hb,hb,sub_eq_sub_iff_add_eq_add] at hbe
  exact ⟨add_left_cancel heq,(add_left_cancel hbe).symm⟩

theorem collide {S : Finset (ZMod q)} (hS : ProgressionFree S)
    {e f : Link p} (he : e ∈ pairs p l) (hf : f ∈ pairs p l) (hne : f ≠ e)
    (h : center e = center f ∨ e.1 = f.1 ∨ e.2 = f.2) :
    q * (event S e ∩ event S f).card ≤ Fintype.card (Weight p q) * S.card := by
  have aux {A B : Blk p} (heq : A.card = B.card) (hab : A ≠ B)
      (hx : ∀ ω ∈ event S e ∩ event S f, score ω.1 A = score ω.1 B) :
      q * (event S e ∩ event S f).card ≤ Fintype.card (Weight p q) * S.card := by
    have sub : event S e ∩ event S f ⊆ ((ties q A B) ×ˢ S).image (seed e) := by
      intro ω hw
      have eq := hx ω hw
      obtain ⟨⟨w,a⟩,h₁,rfl⟩ := mem_image.mp (mem_inter.mp hw).1
      exact mem_image.mpr ⟨(w,a),mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,
        (mem_product.mp h₁).2⟩,rfl⟩
    have hc := (card_le_card sub).trans card_image_le
    rw [card_product] at hc
    exact (Nat.mul_le_mul_left _ hc).trans (by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (ties_card heq hab))
  by_cases hc : center e = center f
  · exact aux ((mem_pairs.mp he).1.trans (mem_pairs.mp hf).1.symm)
      (fun hh => hne (determined he hf hc hh).symm) (fun _ hw => (shared hS he hf h hw).2)
  · exact aux ((center_card he).trans (center_card hf).symm) hc
      (fun _ hw => (shared hS he hf h hw).1)

end SpechtRankSeparation.Vacant
