module

public import SpechtRankSeparation.Vacant

/-! The regular incidence graph of disjoint block assignments. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant

abbrev Link (p : ℕ) := Blk p × Blk p
variable {p l : ℕ}

def center (e : Link p) : Blk p := e.1 ∪ e.2

def pairs (p l : ℕ) : Finset (Link p) :=
  ((univ.powersetCard l) ×ˢ (univ.powersetCard l)).filter fun e => Disjoint e.1 e.2

theorem mem_pairs {e : Link p} :
    e ∈ pairs p l ↔ e.1.card = l ∧ e.2.card = l ∧ Disjoint e.1 e.2 := by
  simp [pairs,mem_powersetCard,and_assoc]

theorem center_card {e : Link p} (he : e ∈ pairs p l) : (center e).card = 2*l := by
  obtain ⟨ha,hb,hc⟩ := mem_pairs.mp he
  rw [center,card_union_of_disjoint hc,ha,hb,two_mul]

theorem determined {e f : Link p} (he : e ∈ pairs p l) (hf : f ∈ pairs p l)
    (h : center e = center f) (h₁ : e.1 = f.1) : e = f := by
  have hd := disjoint_left.mp (mem_pairs.mp he).2.2
  have hd' := disjoint_left.mp (mem_pairs.mp hf).2.2
  refine Prod.ext h₁ ?_
  ext i
  have hh := congrArg (fun S => i ∈ S) h
  simp only [center,mem_union] at hh
  grind

def adj (T : Finset (Link p)) (f : Link p → Blk p) (e : Link p) :=
  T.filter fun u => u ≠ e ∧ f u = f e

theorem adj_center {e : Link p} (he : e ∈ pairs p l) :
    (adj (pairs p l) center e).card ≤ (2*l).choose l := by
  rw [← center_card he,← card_powersetCard]
  apply card_le_card_of_injOn Prod.fst
  · intro u hu
    obtain ⟨h,_,hc⟩ := mem_filter.mp hu
    exact mem_powersetCard.mpr ⟨by rw [← hc]; exact subset_union_left,(mem_pairs.mp h).1⟩
  · intro u hu v hv huv
    obtain ⟨h,_,hc⟩ := mem_filter.mp hu
    obtain ⟨h',_,hc'⟩ := mem_filter.mp hv
    exact determined h h' (hc.trans hc'.symm) huv

theorem fiber_fst (U : Blk p) (hu : U.card = l) :
    ((pairs p l).filter fun e => e.1 = U).card = (p-l).choose l := by
  have he : ((pairs p l).filter fun e => e.1 = U) =
      {U} ×ˢ Uᶜ.powersetCard l := by
    ext e
    simp only [mem_filter,mem_pairs,mem_product,mem_singleton,mem_powersetCard,
      subset_compl_iff_disjoint_right]
    grind
  rw [he,card_product,card_singleton,one_mul,card_powersetCard,card_compl,
    Fintype.card_fin,hu]

theorem pairs_card (p l : ℕ) : (pairs p l).card = p.choose l * (p-l).choose l := by
  have h : Set.MapsTo (Prod.fst : Link p → Blk p) (pairs p l : Set (Link p)) ((univ : Blk p).powersetCard l : Set (Blk p)) :=
    fun _ he => mem_powersetCard.mpr ⟨subset_univ _,(mem_pairs.mp he).1⟩
  rw [card_eq_sum_card_fiberwise h,
    sum_congr rfl (fun U hu => fiber_fst U (mem_powersetCard.mp hu).2),sum_const,
    smul_eq_mul,card_powersetCard,card_univ,Fintype.card_fin]

theorem adj_fst {e : Link p} (he : e ∈ pairs p l) :
    (adj (pairs p l) Prod.fst e).card ≤ (p-l).choose l := by
  rw [← fiber_fst _ (mem_pairs.mp he).1]
  exact card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩

theorem adj_snd {e : Link p} (he : e ∈ pairs p l) :
    (adj (pairs p l) Prod.snd e).card ≤ (p-l).choose l := by
  rw [← fiber_fst _ (mem_pairs.mp he).2.1]
  apply card_le_card_of_injOn Prod.swap
  · intro u hu
    obtain ⟨h,_,hc⟩ := mem_filter.mp hu
    obtain ⟨h₁,h₂,hd⟩ := mem_pairs.mp h
    exact mem_filter.mpr ⟨mem_pairs.mpr ⟨h₂,h₁,hd.symm⟩,hc⟩
  · exact Prod.swap_injective.injOn

end SpechtRankSeparation.Vacant
