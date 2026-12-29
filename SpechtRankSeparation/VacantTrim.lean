module

public import SpechtRankSeparation.VacantAverage

/-! Trim all surviving stars to a common degree without dyadic losses. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant

variable {p l q d D Q : ℕ}

def star (T : Finset (Link p)) (a : Blk p) := T.filter (fun e => center e = a)
def hubs (l Q : ℕ) (T : Finset (Link p)) :=
  ((univ : Blk p).powersetCard (2*l)).filter (fun a => Q ≤ (star T a).card)

theorem unique [NeZero q] {S : Finset (ZMod q)} (hS : ProgressionFree S) (hD : 0 < D)
    {ω : Sample p q} {e f g : Link p} (he : e ∈ kept d D (live S l ω))
    (hf : f ∈ kept d D (live S l ω)) (hg : g ∈ kept d D (live S l ω))
    (h : center e = f.1 ∪ g.2) : f = g := by
  let T := live S l ω
  have hu : (f.1,g.2) ∈ T :=
    induced hS (mem_filter.mp he).1 (mem_filter.mp hf).1 (mem_filter.mp hg).1 h
  have h₁ : (f.1,g.2) = f := by
    by_contra hne
    have hpos : 1 ≤ (adj T Prod.fst f).card := card_pos.mpr ⟨_,
      mem_filter.mpr ⟨hu,hne,rfl⟩⟩
    have hb : 2*cost d D T f ≤ D := (mem_filter.mp hf).2
    unfold cost at hb
    have := Nat.mul_le_mul_left D (hpos.trans (Nat.le_add_right _ (adj T Prod.snd f).card))
    omega
  have h₂ : (f.1,g.2) = g := by
    by_contra hne
    have hpos : 1 ≤ (adj T Prod.snd g).card := card_pos.mpr ⟨_,
      mem_filter.mpr ⟨hu,hne,rfl⟩⟩
    have hb : 2*cost d D T g ≤ D := (mem_filter.mp hg).2
    unfold cost at hb
    have := Nat.mul_le_mul_left D (hpos.trans (Nat.le_add_left _ (adj T Prod.fst g).card))
    omega
  exact h₁.symm.trans h₂

theorem bounded (hd : d ≤ D) (T : Finset (Link p)) (a : Blk p) :
    d * (star (kept d D T) a).card ≤ 2*D := by
  let U := star (kept d D T) a
  by_cases hh : U.Nonempty
  · obtain ⟨e,he⟩ := hh
    obtain ⟨he',he''⟩ := mem_filter.mp he
    have hb := (mem_filter.mp he').2
    unfold cost at hb
    have hsub : U.erase e ⊆ adj T center e := by
      intro f hf
      obtain ⟨hne,hf⟩ := mem_erase.mp hf
      obtain ⟨hf',hf''⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨(mem_filter.mp hf').1,hne,hf''.trans he''.symm⟩
    have h := Nat.mul_le_mul_left d (card_le_card hsub)
    have heq := card_erase_add_one he
    change d * U.card ≤ _
    rw [← heq,mul_add,mul_one]
    omega
  · change d * U.card ≤ _
    rw [not_nonempty_iff_eq_empty.mp hh,card_empty,mul_zero]
    omega

theorem trim (T : Finset (Link p)) (ht : T ⊆ pairs p l)
    (hb : ∀ a, d * (star T a).card ≤ 2*D)
    (Q : ℕ) (hq : (Q-1)*(2*p.choose (2*l)) ≤ T.card) :
    d*T.card ≤ 4*D*(hubs l Q T).card := by
  let U := (univ : Blk p).powersetCard (2*l)
  have hm : Set.MapsTo center (T : Set (Link p)) (U : Set (Blk p)) :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,center_card (ht he)⟩
  have hcard : T.card = ∑ a ∈ U, (star T a).card := card_eq_sum_card_fiberwise hm
  have h₀ : ∀ a ∈ U, d*(star T a).card ≤
      (if Q ≤ (star T a).card then 2*D else 0) + d*(Q-1) := by
    intro a _
    split
    · exact (hb a).trans (Nat.le_add_right _ _)
    · rw [zero_add]; exact Nat.mul_le_mul_left _ (by omega)
  have hs := sum_le_sum h₀
  rw [← mul_sum,← hcard,sum_add_distrib,sum_const,smul_eq_mul,
    show (∑ a ∈ U, if Q ≤ (star T a).card then 2*D else 0) =
      (hubs l Q T).card*(2*D) by rw [← sum_filter,sum_const,smul_eq_mul]; rfl,
    show U.card = p.choose (2*l) by simp [U]] at hs
  linarith [Nat.mul_le_mul_left d hq]

theorem layout_of_hubs (T : Finset (Link p)) (ht : T ⊆ pairs p l)
    (hu : ∀ e ∈ T, ∀ f ∈ T, ∀ g ∈ T, center e = f.1 ∪ g.2 → f = g) (Q : ℕ) :
    Layout p l (hubs l Q T).card Q := by
  let E := hubs l Q T
  let F : Fin E.card ≃ ↥E := (Fintype.equivFinOfCardEq (Fintype.card_coe E)).symm
  have hs (a : Fin E.card) : ∃ C ⊆ star T (F a).val, C.card = Q :=
    le_card_iff_exists_subset_card.mp (mem_filter.mp (F a).property).2
  choose C hC hc using hs
  let H (a : Fin E.card) : Fin Q ≃ ↥(C a) :=
    (Fintype.equivFinOfCardEq ((Fintype.card_coe _).trans (hc a))).symm
  let G := fun a i => (H a i).val
  have hg (a i) : G a i ∈ T ∧ center (G a i) = (F a).val :=
    mem_filter.mp (hC a (H a i).property)
  refine ⟨fun a i => (G a i).1, fun a i => (G a i).2,
    fun a i => mem_pairs.mp (ht (hg a i).1),fun a i j => (hg a i).2.trans (hg a j).2.symm,?_⟩
  intro a i b j c k he
  have heq := hu _ (hg a i).1 _ (hg b j).1 _ (hg c k).1 he
  have eq : b = c := F.injective (Subtype.ext
    ((hg b j).2.symm.trans ((congrArg center heq).trans (hg c k).2)))
  subst c
  have ej : j = k := (H b).injective (Subtype.ext heq)
  subst k
  exact ⟨F.injective (Subtype.ext ((hg a i).2.symm.trans
    (Eq.trans (show center (G a i) = center (G b j) from he) (hg b j).2))),rfl,rfl⟩

end SpechtRankSeparation.Vacant
