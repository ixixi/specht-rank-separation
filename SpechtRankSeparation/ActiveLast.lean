module

public import SpechtRankSeparation.ActiveCorrection

/-! For the direct construction each centre has no empty block.  A last
receiving layer cannot have more points than its two recipients together. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Active

variable {α ι : Type} [DecidableEq α]

theorem full_cover {X Y Z : Finset α} {r : ℕ}
    (h : X ⊆ Y ∪ Z) (hx : 2*r ≤ X.card) (hy : Y.card ≤ r) (hz : Z.card ≤ r) :
    X = Y ∪ Z ∧ Disjoint Y Z := by
  have hcard := card_le_card h
  have hsum := card_union_le Y Z
  exact ⟨eq_of_subset_of_card_le h (by omega), card_union_eq_card_add_card.mp (by omega)⟩

/-- Complementary recipient labels are forced, without fixing any of the
sender's internal assignments simultaneously across components. -/
theorem complementary {δ : Type} [DecidableEq δ] [Fintype δ] {l : ℕ}
    (hcard : Fintype.card δ = 2*l) {X Y Z : Finset α} {V W : Finset δ}
    (block : α → δ) (h : X ⊆ Y ∪ Z) (hits : ∀ i, ∃ x ∈ X, block x = i)
    (hY : ∀ y ∈ Y, block y ∈ V) (hZ : ∀ z ∈ Z, block z ∈ W)
    (hv : V.card ≤ l) (hw : W.card ≤ l) :
    univ = V ∪ W ∧ Disjoint V W := by
  apply full_cover _ (by rw [card_univ,hcard]) hv hw
  intro i _
  obtain ⟨x,hx,rfl⟩ := hits i
  exact mem_union.mpr ((mem_union.mp (h hx)).imp (hY x) (hZ x))

/-- Every monomial in F has the no-singleton condition on each subregion. -/
theorem slot_cover (A B C Z pool : Finset α) :
    (Z ∪ A ∪ B) ∩ pool ⊆ ((Z ∪ B ∪ C) ∩ pool) ∪ ((Z ∪ C ∪ A) ∩ pool) := by
  intro i hi
  obtain ⟨h,hm⟩ := mem_inter.mp hi
  rcases mem_union.mp h with ha | hb
  · rcases mem_union.mp ha with hz | ha
    · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ (mem_union_left _ hz),hm⟩)
    · exact mem_union_right _ (mem_inter.mpr ⟨mem_union_right _ ha,hm⟩)
  · exact mem_union_left _ (mem_inter.mpr ⟨mem_union_left _ (mem_union_right _ hb),hm⟩)

theorem empty_terminal {X Y Z : Finset α} (h : X ⊆ Y ∪ Z)
    (hy : Y = ∅) (hz : Z = ∅) : X = ∅ := by
  simpa [hy,hz] using h

/-- The index set may include all three centres at each level. -/
theorem last_layer [Fintype ι] (level incoming outgoing : ι → ℕ)
    (X Y Z : ι → Finset α) (r : ℕ)
    (balance : ∀ i, (X i).card + outgoing i = 2*r + incoming i)
    (hY : ∀ i, (Y i).card ≤ r) (hZ : ∀ i, (Z i).card ≤ r)
    (next : ∀ i, 0 < outgoing i → ∃ j, level i < level j ∧ 0 < incoming j)
    (cover : ∀ i, X i ⊆ Y i ∪ Z i) :
    ∀ i, incoming i = 0 ∧ outgoing i = 0 ∧ X i = Y i ∪ Z i ∧ Disjoint (Y i) (Z i) := by
  have h₁ (i) : incoming i = 0 := by
    by_contra hi
    let B := univ.filter (fun j => 0 < incoming j)
    obtain ⟨j,hj,hmax⟩ := exists_max_image B level ⟨i, mem_filter.mpr
      ⟨mem_univ _,Nat.pos_of_ne_zero hi⟩⟩
    have hp := (mem_filter.mp hj).2
    have hj' : 0 < outgoing j := by
      have := (card_le_card (cover j)).trans (card_union_le _ _)
      have := balance j
      have := hY j
      have := hZ j
      omega
    obtain ⟨k,hk,hk'⟩ := next j hj'
    exact hk.not_ge (hmax k (mem_filter.mpr ⟨mem_univ _,hk'⟩))
  intro i
  have hout : outgoing i = 0 := by
    by_contra hi
    obtain ⟨j,_,hj⟩ := next i (Nat.pos_of_ne_zero hi)
    exact hj.ne' (h₁ j)
  have he := balance i
  refine ⟨h₁ i, hout, full_cover (cover i) ?_ (hY i) (hZ i)⟩
  omega

/-- Only the uncorrected term occurs when the current layer keeps its degree. -/
theorem correction_initial [Fintype α] {β : Type} [DecidableEq β] {r : ℕ}
    {x : Cube.V α} (hx : ∀ s, s.card ≠ r → x s = 0) (y : Cube.V β)
    (p : ℕ) (s : Finset α) (u : Finset β) (hs : s.card = r) :
    correction r p x y s u = x s * y u := by
  rw [correction, sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · simp [coeff]
  · intro j _ hj
    rw [lower_support hx j s (by omega), mul_zero, zero_mul]

end SpechtRankSeparation.Active
