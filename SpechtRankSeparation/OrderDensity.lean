module
public import SpechtRankSeparation.OrderPivot
public import SpechtRankSeparation.VacantGraph

/-! Uniform permutations sample the pivot families. The two receiver
losses come from a codimension estimate, without conditional counting. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Order
open Vacant Pivot Pools
variable {n r H : ℕ}
abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

def accepts (T : Finset (Blk n)) (A : Blk n) : Finset (Perm n) :=
  univ.filter fun σ => A.map σ.toEmbedding ∈ T

theorem uniform (T : Finset (Blk n)) (ht : T ⊆ univ.powersetCard r)
    (A : Blk n) (ha : A.card = r) :
    n.choose r * (accepts T A).card = T.card * Fintype.card (Perm n) := by
  let F : Perm n → Blk n := fun σ => A.map σ.toEmbedding
  let U := (univ : Blk n).powersetCard r
  let D := (univ.filter (fun σ => F σ = A)).card
  have hF (B : Blk n) (hb : B ∈ U) :
      (univ.filter (fun σ => F σ = B)).card = D := by
    obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq A B (ha.trans (mem_powersetCard.mp hb).2.symm)
    symm
    unfold D
    apply card_equiv (Equiv.mulLeft τ)
    intro σ
    have he : F (τ*σ) = (F σ).map τ.toEmbedding := by unfold F; rw [map_map]; rfl
    simp only [mem_filter,mem_univ,true_and,show (Equiv.mulLeft τ) σ = τ * σ from rfl,he,← hτ]
    exact (map_injective τ.toEmbedding).eq_iff.symm
  have htot : Fintype.card (Perm n) = n.choose r * D := by
    have h : Set.MapsTo F (Set.univ : Set (Perm n)) (U : Set (Blk n)) :=
      fun σ _ => mem_powersetCard.mpr ⟨subset_univ _,by simp [F,ha]⟩
    have hsum := card_eq_sum_card_fiberwise (s := univ) (t := U) (f := F) (by intro i _; exact h trivial)
    rw [card_univ,sum_congr rfl hF,sum_const,smul_eq_mul] at hsum
    simpa [U] using hsum
  have ht' : (accepts T A).card = T.card * D := by
    change (univ.filter (fun σ => F σ ∈ T)).card = _
    rw [← sum_card_fiberwise_eq_card_filter,
      sum_congr rfl (fun i hi => hF i (ht hi)),sum_const,smul_eq_mul]
  rw [ht',htot]; ring

theorem up_count (hn : 4*r ≤ n) (A : Blk n) (ha : A.card = 2*r) :
    (n-4*r+1)*Fintype.card (Perm n) ≤ (n+1)*(accepts (pivots (2*r) (@weight n)) A).card := by
    classical
  have hr : 0 < n.choose (2*r) := Nat.choose_pos (by omega)
  have hh : (n-4*r+1)*n.choose (2*r) ≤ (n+1)*(pivots (2*r) (@weight n)).card := by
    rcases r.eq_zero_or_pos with rfl|hr
    · have hp : ∅ ∈ pivots (2*0) (@weight n) :=
        mem_pivots.mpr ⟨vac n,by simp [vac],by intro t ht; simp [vac] at ht; rw [ht]⟩
      have := card_pos.mpr ⟨_,hp⟩
      simp
      exact ⟨_,hp⟩
    exact sender_bound hn hr
  have h := uniform (pivots (2*r) (@weight n)) (filter_subset _ _) A ha
  apply Nat.le_of_mul_le_mul_left _ hr
  linarith [Nat.mul_le_mul_right (Fintype.card (Perm n)) hh, Nat.mul_le_mul_left (n+1) h.ge]

theorem down_count (hn : 4*r ≤ n) (A : Blk n) (ha : A.card = r) (h : ℕ) :
    3^h * (accepts (reversePts n r h) A)ᶜ.card ≤ Fintype.card (Perm n) := by
    classical
  have hr : 0 < n.choose r := Nat.choose_pos (by omega)
  have hx := uniform (reversePts n r h) (filter_subset _ _) A ha
  have he := card_add_card_compl (accepts (reversePts n r h) A)
  apply Nat.le_of_mul_le_mul_left _ hr
  linarith [congrArg (fun a => a*(3^h*n.choose r)) he,
    Nat.mul_le_mul_right (Fintype.card (Perm n)) (reverse_bound hn h),
    congrArg (fun a => a*3^h) hx]

def good (r H : ℕ) (e : Link n) :=
  accepts (pivots (2*r) (@weight n)) (center e) ∩
    (accepts (reversePts n r (2*H)) e.1 ∩ accepts (reversePts n r (2*H)) e.2)

theorem fraction (hn : 4*r ≤ n) (hp : 4*(n+1) ≤ 3^(2*H)*(n-4*r+1))
    (e : Link n) (he : e ∈ pairs n r) :
    Fintype.card (Perm n) ≤ 2*(n+1)*(good r H e).card := by
  let A := accepts (pivots (2*r) (@weight n)) (center e)
  let B := accepts (reversePts n r (2*H)) e.1
  let C := accepts (reversePts n r (2*H)) e.2
  have h₁ := up_count hn (center e) (center_card he)
  have h₂ := down_count hn e.1 (mem_pairs.mp he).1 (2*H)
  have h₃ := down_count hn e.2 (mem_pairs.mp he).2.1 (2*H)
  have hc : A.card ≤ (good r H e).card + (Bᶜ.card + Cᶜ.card) := by
    have hsub : A ⊆ good r H e ∪ (Bᶜ ∪ Cᶜ) := by
      change A ⊆ A ∩ (B ∩ C) ∪ (Bᶜ ∪ Cᶜ)
      intro σ hσ
      simp only [mem_union,mem_inter,mem_compl]
      tauto
    exact (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_union_le _ _) _))
  let m := 3^(2*H)
  have hm : 0 < m := by unfold m; positivity
  apply Nat.le_of_mul_le_mul_left _ hm
  have hx : 4*(n+1)*Fintype.card (Perm n) ≤ m*(n-4*r+1)*Fintype.card (Perm n) :=
    Nat.mul_le_mul_right _ hp
  have hb : m*Fintype.card (Perm n) ≤ m*(n-4*r+1)*Fintype.card (Perm n) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  unfold A B C at hc
  unfold m at *
  linarith [Nat.mul_le_mul_left (3^(2*H)) h₁,Nat.mul_le_mul_left (n+1) h₂,
    Nat.mul_le_mul_left (n+1) h₃,Nat.mul_le_mul_left (3^(2*H)*(n+1)) hc]

end SpechtRankSeparation.Order
