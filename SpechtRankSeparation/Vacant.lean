module

public import SpechtRankSeparation.ActiveLayer

/-! Assignments of blocks with a shared center and private edge indices. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant
open Active
variable {l p b r : ℕ}

/-- Each sender retains its occupied blocks. Each pair of receivers can use
one of Q complementary assignments within those blocks. -/
def Layout (p l P Q : ℕ) : Prop :=
  ∃ U V : Fin P → Fin Q → Finset (Fin p),
  (∀ a i, (U a i).card = l ∧ (V a i).card = l ∧ Disjoint (U a i) (V a i)) ∧
  (∀ a i j, U a i ∪ V a i = U a j ∪ V a j) ∧
  (∀ a i b j c k, U a i ∪ V a i = U b j ∪ V c k → a = b ∧ b = c ∧ j = k)

theorem full (l : ℕ) : Layout (2*l) l 1 ((2*l).choose l) := by
  let E : Fin ((2*l).choose l) ≃ Label l := (Fintype.equivFinOfCardEq label_card).symm
  refine ⟨fun _ j => (E j).val,fun _ j => (E j).valᶜ,?_,?_,?_⟩
  · intro a i
    simp [card_compl,label_size,disjoint_left]; omega
  · intro _ i j
    simp
  intro a i b j c k h
  rw [union_compl] at h
  refine ⟨Subsingleton.elim _ _,Subsingleton.elim _ _,E.injective (Subtype.ext ?_)⟩
  symm
  apply eq_of_subset_of_card_le _ (by rw [label_size,label_size])
  intro u hu
  exact (mem_union.mp (show u ∈ (E j).val ∪ (E k).valᶜ by rw [← h]; simp)).resolve_right
    (by simpa)

abbrev Blk (p : ℕ) := Finset (Fin p)

def blk (z : Fin (p*b)) : Fin p := (finProdFinEquiv.symm z).1

def place (b : ℕ) {U : Blk p} (h : U.card = l) :
    Fin l × Fin b ↪ Fin (p*b) :=
  (Function.Embedding.prodMap (U.orderEmbOfFin h).toEmbedding
    (Function.Embedding.refl _)).trans finProdFinEquiv.toEmbedding

def basis (b l r : ℕ) : Fin (blockCount b l r) ≃ ↥(layers b l r) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe]; rfl)).symm

def occupy {U : Blk p} (h : U.card = l) (i : Fin (blockCount b l r)) : Blk (p*b) :=
  (basis b l r i).val.map (place b h)

theorem occupy_card {U : Blk p} (h : U.card = l) (i : Fin (blockCount b l r)) :
    (occupy h i).card = r := (card_map _).trans (mem_layers.mp (basis b l r i).property).1

theorem occupy_inj {U : Blk p} (h : U.card = l) :
    Function.Injective (occupy (b := b) (r := r) h) :=
  fun _ _ he => (basis b l r).injective (Subtype.ext ((map_injective (place b h)) he))

theorem occupy_image {U : Blk p} (h : U.card = l) (i : Fin (blockCount b l r)) :
    (occupy h i).image (blk (p := p) (b := b)) = U := by
  have hp (k : Fin l) (j : Fin b) :
      blk (p := p) (b := b) (place b h (k,j)) = U.orderEmbOfFin h k := by
    simp [blk,place]
  ext u
  constructor
  · intro hu
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hu
    obtain ⟨⟨k,j⟩,_,rfl⟩ := mem_map.mp hv
    rw [hp]
    exact orderEmbOfFin_mem _ _ _
  · intro hu
    obtain ⟨k,hk⟩ : ∃ k, U.orderEmbOfFin h k = u := by
      exact (show u ∈ Set.range (U.orderEmbOfFin h) by rw [range_orderEmbOfFin]; exact hu)
    obtain ⟨j,hj⟩ := (mem_layers.mp (basis b l r i).property).2 k
    exact mem_image.mpr ⟨_,mem_map.mpr ⟨_,hj,rfl⟩,(hp k j).trans hk⟩

theorem occupy_disjoint {U V : Blk p} (h : U.card = l) (h' : V.card = l) (d : Disjoint U V)
    (i j : Fin (blockCount b l r)) : Disjoint (occupy h i) (occupy h' j) := by
  rw [← occupy_image h i,← occupy_image h' j] at d
  exact disjoint_left.mpr fun _ hu hv => disjoint_left.mp d (mem_image_of_mem _ hu)
    (mem_image_of_mem _ hv)

theorem occupy_unique {U V : Blk p} (h : U.card = l) (h' : V.card = l) (d : Disjoint U V)
    (i j k w : Fin (blockCount b l r)) (he : occupy h i ∪ occupy h' j = occupy h k ∪ occupy h' w) :
    i = k ∧ j = w := by
  have h₁ := disjoint_left.mp (occupy_disjoint h h' d i w)
  have h₂ := disjoint_left.mp (occupy_disjoint h h' d k j)
  constructor
  · apply occupy_inj h
    ext u
    have hh := congrArg (fun X => u ∈ X) he
    simp only [mem_union] at hh
    grind
  · apply occupy_inj h'
    ext u
    have hh := congrArg (fun X => u ∈ X) he
    simp only [mem_union] at hh
    grind

end SpechtRankSeparation.Vacant
