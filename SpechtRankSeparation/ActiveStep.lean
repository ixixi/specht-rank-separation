module

public import SpechtRankSeparation.ActiveLast
public import SpechtRankSeparation.ActivePad

/-! One sender, with both outgoing pools corrected at once. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation.Active
open Split Pools Cube

variable {N m n r t : ℕ}

theorem active_basis {b l : ℕ} (hr : 1 ≤ r) (hk : 2*r ≤ l*b - b) :
    ∃ f : Fin (D b l r) → coord (layers b l r),
    ∃ g : Fin (D b l r) → harmonic (Fin l × Fin b) r, ∀ i j,
      dot (f i).val (g j).val = if i = j then 1 else 0 := by
  have hd : finrank ℂ (pairing (layers b l r) r).range = D b l r := by
    cases r with
    | zero => omega
    | succ k => exact active_rank hk
  let P := pairing (layers b l r) r
  let B := finBasisOfFinrankEq ℂ P.range hd
  have he (i) : ∃ x, P x = (B i).val := (B i).property
  let E := evalEquiv ℂ (harmonic (Fin l × Fin b) r)
  have hd' (j) := (B.coord j).exists_extend
  refine ⟨fun i => Classical.choose (he i), fun j => E.symm (Classical.choose (hd' j)),?_⟩
  intro i j
  change E (E.symm (Classical.choose (hd' j))) (P (Classical.choose (he i))) = _
  rw [LinearEquiv.apply_symm_apply,Classical.choose_spec (he i)]
  change ((Classical.choose (hd' j)).comp P.range.subtype) (B i) = _
  rw [Classical.choose_spec (hd' j),Basis.coord_apply,Basis.repr_self,Finsupp.single_apply]

theorem noTriple_of_degree {x y z : Input N}
    (hx : ∀ s, s.card ≠ 2*r → x s = 0)
    (hy : ∀ s, s.card ≠ r → y s = 0) (hz : ∀ s, s.card ≠ r → z s = 0) :
    NoTriple x y z := by
  classical
  rintro ⟨Z,A,B,C⟩ hv
  unfold raw at hv
  split at hv
  · rename_i hg
    simp only [good,disjoint_union_left] at hg
    obtain ⟨ha,⟨hb,hab⟩,⟨⟨hc,hac⟩,hbc⟩⟩ := hg
    simp only [mul_ne_zero_iff] at hv
    have hs := by_contra fun h => hv.1.1 (hx _ h)
    have hu := by_contra fun h => hv.1.2 (hy _ h)
    have hw := by_contra fun h => hv.2 (hz _ h)
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hb,hab⟩),card_union_of_disjoint ha] at hs
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hc,hbc⟩),card_union_of_disjoint hb] at hu
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha,hac.symm⟩),
      card_union_of_disjoint hc] at hw
    change Z = ∅
    exact card_eq_zero.mp (by omega)
  · exact False.elim (hv rfl)

theorem sender_only {x y z : Input N} (hx : ∀ s, s.card ≠ 2*r → x s = 0)
    (hy : ∀ s, s.card ≠ r → y s = 0) (hz : ∀ s, s.card ≠ r → z s = 0)
    {Z A B C : Finset (Fin N)} (hv : raw x y z (Z,A,B,C) ≠ 0) :
    Z = ∅ ∧ C = ∅ ∧ Disjoint A B ∧ x (A ∪ B) ≠ 0 ∧ y B ≠ 0 ∧ z A ≠ 0 := by
  classical
  have he : Z = ∅ := noTriple_of_degree hx hy hz _ hv
  subst Z
  unfold raw at hv
  split at hv
  · rename_i hg
    simp only [good, empty_union,disjoint_union_left] at hg
    obtain ⟨_,hab,hac,hbc⟩ := hg
    simp only [empty_union,mul_ne_zero_iff] at hv
    have hs := by_contra fun h => hv.1.1 (hx _ h)
    have hu := by_contra fun h => hv.1.2 (hy _ h)
    have hw := by_contra fun h => hv.2 (hz _ h)
    rw [card_union_of_disjoint hab] at hs
    rw [card_union_of_disjoint hbc] at hu
    rw [card_union_of_disjoint hac.symm] at hw
    have he : C = ∅ := card_eq_zero.mp (by omega)
    subst C
    simp only [union_empty,empty_union] at hv
    exact ⟨rfl,rfl,hab,hv.1.1,hv.1.2,hv.2⟩
  · exact False.elim (hv rfl)

theorem prod_layer {a b : ℕ} (e : Fin N ≃ Fin m ⊕ Fin n)
    {x : Input m} {y : Input n} (hx : ∀ s, s.card ≠ a → x s = 0)
    (hy : ∀ s, s.card ≠ b → y s = 0) :
    ∀ s, s.card ≠ a+b → prod e x y s = 0 := by
  intro s hs
  simp only [prod,combine]
  have := split_card e s
  by_cases h : (split e s).1.card = a
  · rw [hy (split e s).2 (by omega),mul_zero]
  · rw [hx _ h,zero_mul]

/-- A whole level is corrected at once. Its degree is twice that of each receiver. -/
def attach (e : Fin N ≃ Fin m ⊕ Fin n) {x : Input m}
    (hx : ∀ s, s.card ≠ 2*r → x s = 0) (X : Harmonic n (2*t))
    (hn : 2*(2*t)+2*r ≤ n) : Harmonic N (2*(r+t)) :=
  ⟨combine e (correction (2*r) (n-2*(2*t)) x X.val),by
    constructor
    · intro s hs
      have := split_card e s
      exact correction_support hx X.property.1 _ _ _ (by omega)
    · funext s
      rw [down_combine]
      have hh : X.val ∈ harmonic (Fin n) (2*t) := mem_harmonic.mpr X.property
      have hc := correction_down hx hh (by rw [Fintype.card_fin]; omega)
        (by rw [Fintype.card_fin]; omega) (split e s).1 (split e s).2
      rw [Fintype.card_fin] at hc
      exact hc⟩

theorem prod_receiver (e : Fin N ≃ Fin m ⊕ Fin n)
    (y : Harmonic m r) (Y : Harmonic n t) (s : Finset (Fin N))
    (h : prod e y.val Y.val s ≠ 0) : (split e s).1.card = r := by
  by_contra hs
  exact h (by simp [prod,combine,y.property.1 _ hs])

theorem attach_total (e : Fin N ≃ Fin m ⊕ Fin n)
    {x : Input m} (hx : ∀ s, s.card ≠ 2*r → x s = 0) (y z : Harmonic m r)
    (X : Harmonic n (2*t)) (Y Z : Harmonic n t) (hn : 2*(2*t)+2*r ≤ n) :
    total (attach e hx X hn).val (join e rfl y Y).val (join e rfl z Z).val =
      total x y.val z.val * total X.val Y.val Z.val := by
  classical
  rw [← prod_total e]
  apply sum_congr rfl
  rintro ⟨E,A,B,C⟩ _
  let u := prod e y.val Y.val
  let v := prod e z.val Z.val
  let q : Quad N := (E,A,B,C)
  have hu := (join e rfl y Y).property.1
  have hv := (join e rfl z Z).property.1
  have key (w : Input N) (hw : ∀ s, s.card ≠ 2*(r+t) → w s = 0)
      (h : raw w u v q ≠ 0) : (split e (E ∪ A ∪ B)).1.card = 2*r := by
    obtain ⟨hE,_,hab,_,hb,ha⟩ := sender_only hw hu hv h
    rw [hE,empty_union,split_union]
    rw [card_union_of_disjoint ((split_disjoint e A B).mp hab).1,
      prod_receiver e y Y B hb,prod_receiver e z Z A ha]
    omega
  by_cases h : (split e (E ∪ A ∪ B)).1.card = 2*r
  · have he : (attach e hx X hn).val (E ∪ A ∪ B) = prod e x X.val (E ∪ A ∪ B) :=
      correction_initial hx X.val _ _ _ h
    change raw (attach e hx X hn).val u v (E,A,B,C) = raw (prod e x X.val) u v (E,A,B,C)
    simp only [raw,he]
  · have he : ∀ s, s.card ≠ 2*(r+t) → prod e x X.val s = 0 := by
      rw [mul_add]
      exact prod_layer e hx X.property.1
    exact (by_contra fun hc => h (key _ (attach e hx X hn).property.1 hc)).trans
      (by_contra fun hc => h (key _ he hc)).symm

end SpechtRankSeparation.Active
