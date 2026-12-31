module
public import SpechtRankSeparation.Flag
public import Mathlib.LinearAlgebra.Matrix.Trace

/-! The two contractions on the two-subset layer, with ordered matrix indices. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Pairs

variable {N : ℕ}

def entries (x : Harmonic N 2) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun i j => x.val {i,j}

lemma symm (x : Harmonic N 2) (i j : Fin N) : entries x i j = entries x j i := by
  simp only [entries,Matrix.of_apply,pair_comm i j]

lemma diag (x : Harmonic N 2) (i : Fin N) : entries x i i = 0 :=
  x.property.1 _ (by simp)

lemma rows (x : Harmonic N 2) (i : Fin N) : ∑ j, entries x i j = 0 := by
  have hd : ∑ j ∈ ({i} : Finset (Fin N))ᶜ, x.val {j,i} = 0 := congrFun x.property.2 {i}
  rw [← hd]
  symm
  refine (sum_congr rfl fun j _ => show x.val {j,i} = entries x i j from symm x j i).trans ?_
  apply sum_subset (subset_univ _)
  intro j _ hj
  simp at hj
  exact hj ▸ diag x _

theorem entries_injective : Function.Injective (entries (N:=N)) := by
  intro x y h
  apply Subtype.ext
  funext s
  by_cases hs : s.card = 2
  · obtain ⟨i,j,_,rfl⟩ := card_eq_two.mp hs
    exact congrArg (fun X => X i j) h
  rw [x.property.1 _ hs,y.property.1 _ hs]

theorem model (X : Matrix (Fin N) (Fin N) ℂ) :
    (∃! x : Harmonic N 2, entries x = X) ↔
      (∀ i j, X i j = X j i) ∧ (∀ i, X i i = 0) ∧ (∀ i, ∑ j, X i j = 0) := by
  constructor
  · rintro ⟨x,rfl,_⟩
    exact ⟨symm x,diag x,rows x⟩
  rintro ⟨hs,hd,hr⟩
  let f := fun s : Finset (Fin N) =>
    if s.card = 2 then (∑ i ∈ s, ∑ j ∈ s, X i j) / 2 else 0
  have hf (i j) : f {i,j} = X i j := by
    by_cases h : i = j
    · subst j
      simp [f,hd]
    simp [f,h,hd,hs j i]
  have hm : f ∈ Harmonic N 2 := by
    refine ⟨fun s h => by simp [f,h],?_⟩
    funext s
    change ∑ j ∈ sᶜ, f (insert j s) = 0
    by_cases h : s.card = 1
    · obtain ⟨i,rfl⟩ := card_eq_one.mp h
      rw [← hr i]
      refine (sum_congr rfl fun j _ => (hf j i).trans (hs j i)).trans ?_
      apply sum_subset (subset_univ _)
      intro j _ hj
      simp at hj
      rw [hj,hd]
    apply sum_eq_zero
    intro j hj
    have hc := card_insert_of_notMem (mem_compl.mp hj)
    exact ite_eq_right (by omega)
  have he : entries ⟨f,hm⟩ = X := by ext i j; exact hf i j
  exact ⟨⟨f,hm⟩,he,fun y hy => entries_injective (hy.trans he.symm)⟩

theorem trace (x y z : Harmonic N 2) :
    Matrix.trace (entries x * entries y * entries z) = F N 2 1 x y z := by
  simp only [F,show 2-2*1=0 by rfl,powersetCard_zero,sum_singleton,compl_empty,empty_union,
    powersetCard_one,sum_map,Function.Embedding.coeFn_mk,singleton_union,
    Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  symm
  refine (sum_congr rfl fun j hj => ?_).trans (sum_subset (subset_univ _) ?_)
  · apply sum_subset (subset_univ _)
    intro k _ hk
    simp at hk
    change entries x i j * entries y j k * entries z k i = 0
    by_cases hi : k = i
    · subst k
      simp [diag]
    · rw [hk hi]
      simp [diag]
  · intro j _ hj
    simp at hj
    subst j
    simp [diag]

lemma row_pairs (f : Finset (Fin N) → ℂ) (i : Fin N) :
    ∑ j ∈ ({i} : Finset (Fin N))ᶜ, f {i,j} =
      ∑ s ∈ (univ.powersetCard 2).filter (i ∈ ·), f s := by
  apply sum_bij (fun j _ => {i,j})
  · intro j hj
    simp at hj
    simp [Ne.symm hj]
  · intro j hj k hk h
    have : j ∈ ({i,k} : Finset (Fin N)) := h ▸ by simp
    simp at hj this
    exact this.resolve_left hj
  · intro s hs
    obtain ⟨hs,hi⟩ := mem_filter.mp hs
    obtain ⟨j,hj⟩ := card_eq_one.mp (show (s.erase i).card = 1 by
      rw [card_erase_of_mem hi,(mem_powersetCard.mp hs).2])
    refine ⟨j,?_,?_⟩
    · have : i ∉ s.erase i := notMem_erase _ _
      simpa [hj,ne_comm] using this
    · rw [← hj,insert_erase hi]
  · intros
    rfl

theorem ordered (x y z : Harmonic N 2) :
    (∑ i, ∑ j, entries x i j * entries y i j * entries z i j) = 2 * F N 2 0 x y z := by
  let f := fun s => x.val s * y.val s * z.val s
  have h (i : Fin N) : (∑ j, entries x i j * entries y i j * entries z i j) =
      ∑ s ∈ univ.powersetCard 2, if i ∈ s then f s else 0 := by
    rw [← sum_filter,← row_pairs]
    symm
    change (∑ j ∈ ({i} : Finset (Fin N))ᶜ, entries x i j * entries y i j * entries z i j) = _
    apply sum_subset (subset_univ _)
    intro j _ hj
    simp at hj
    subst j
    simp [diag]
  simp only [h,F,Nat.mul_zero,Nat.sub_zero,powersetCard_zero,sum_singleton,union_empty,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro s hs
  rw [← sum_filter,show univ.filter (· ∈ s) = s by ext; simp,
    sum_const,(mem_powersetCard.mp hs).2]
  simp [f,two_mul]

end SpechtRankSeparation.Pairs
