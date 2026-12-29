module

public import SpechtRankSeparation.ActiveStep

/-! The sender and the two recipients in one layer. The second recipient's
label encodes the complement of its selected blocks. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Active
open Split Pools Cube

variable {b l r m : ℕ}

def flat (x : V (Fin l × Fin b)) : Input (l*b) :=
  fun s => x (s.map finProdFinEquiv.symm.toEmbedding)

theorem flat_layer {x : V (Fin l × Fin b)} (hx : x ∈ coord (layers b l r)) :
    ∀ s, s.card ≠ r → flat x s = 0 := by
  intro s hs
  apply hx
  intro h
  have := (mem_layers.mp h).1
  simp [hs] at this

theorem flat_hits {x : V (Fin l × Fin b)} (hx : x ∈ coord (layers b l r))
    {s : Finset (Fin (l*b))} (hs : flat x s ≠ 0) (i : Fin l) :
    ∃ j : Fin b, finProdFinEquiv (i,j) ∈ s := by
  have h : s.map finProdFinEquiv.symm.toEmbedding ∈ layers b l r :=
    by_contra fun he => hs (hx _ he)
  obtain ⟨j,hj⟩ := (mem_layers.mp h).2 i
  exact ⟨j,mem_map_equiv.mp hj⟩

def flatH (g : harmonic (Fin l × Fin b) r) : Harmonic (l*b) r :=
  ⟨flat g.val, by
    obtain ⟨hs,hd⟩ := mem_harmonic.mp g.property
    constructor
    · intro s h
      exact hs _ (by simpa)
    · funext s
      let E : Fin l × Fin b ≃ Fin (l*b) := finProdFinEquiv
      change ∑ i ∈ sᶜ, g.val ((insert i s).map E.symm.toEmbedding) = 0
      simp only [map_insert]
      have hc : sᶜ.map E.symm.toEmbedding = (s.map E.symm.toEmbedding)ᶜ := by
        ext; simp [mem_map_equiv]
      rw [← sum_map (f := fun i => g.val (insert i (s.map E.symm.toEmbedding))),hc]
      exact congrFun hd _⟩

theorem flat_dot (x y : V (Fin l × Fin b)) : dot (flat x) (flat y) = dot x y :=
  (finProdFinEquiv.symm.finsetCongr).sum_comp (fun s => x s * y s)

abbrev Label (l : ℕ) := ↥((univ : Finset (Fin (2*l))).powersetCard l)

theorem label_card : Fintype.card (Label l) = (2*l).choose l := by
  simp [Label]

theorem label_size (a : Label l) : a.val.card = l := (mem_powersetCard.mp a.property).2

def sides (a : Label l) : Fin (2*l) ≃ Fin l ⊕ Fin l :=
  let p := fun i => i ∈ a.val
  have h : Fintype.card {i // p i} = l := (Fintype.card_coe a.val).trans (label_size a)
  have h' : Fintype.card {i // ¬p i} = l := by
    rw [Fintype.card_subtype_compl,h,Fintype.card_fin]; omega
  (Equiv.sumCompl p).symm.trans
    (Equiv.sumCongr (Fintype.equivFinOfCardEq h) (Fintype.equivFinOfCardEq h'))

theorem left_side (a : Label l) (i : Fin (2*l)) (h : i ∈ a.val) :
    ∃ u : Fin l, sides a i = Sum.inl u := by
  simp [sides,Equiv.sumCompl_symm_apply_of_pos h]

theorem right_side (a : Label l) (i : Fin (2*l)) (h : i ∉ a.val) :
    ∃ u : Fin l, sides a i = Sum.inr u := by
  simp [sides,Equiv.sumCompl_symm_apply_of_neg h]

def assign (b : ℕ) (a : Label l) : Fin (2*l*b) ≃ Fin (l*b) ⊕ Fin (l*b) :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (sides a) (Equiv.refl (Fin b))).trans
    ((Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr finProdFinEquiv finProdFinEquiv)))

theorem point_left (a : Label l) {i : Fin (2*l)} {u : Fin l}
    (h : sides a i = Sum.inl u) (j : Fin b) :
    assign b a (finProdFinEquiv (i,j)) = Sum.inl (finProdFinEquiv (u,j)) := by
  simp [assign,h]

theorem point_right (a : Label l) {i : Fin (2*l)} {u : Fin l}
    (h : sides a i = Sum.inr u) (j : Fin b) :
    assign b a (finProdFinEquiv (i,j)) = Sum.inr (finProdFinEquiv (u,j)) := by
  simp [assign,h]

theorem left_mem {s : Finset (Fin (2*l*b))} {a : Label l} {i : Fin (2*l)} {u : Fin l}
    (h : sides a i = Sum.inl u) (j : Fin b) :
    finProdFinEquiv (u,j) ∈ (split (assign b a) s).1 ↔ finProdFinEquiv (i,j) ∈ s := by
  change _ ∈ (s.map (assign b a).toEmbedding).toLeft ↔ _
  rw [mem_toLeft,mem_map_equiv,← point_left a h j,Equiv.symm_apply_apply]

theorem right_mem {s : Finset (Fin (2*l*b))} {a : Label l} {i : Fin (2*l)} {u : Fin l}
    (h : sides a i = Sum.inr u) (j : Fin b) :
    finProdFinEquiv (u,j) ∈ (split (assign b a) s).2 ↔ finProdFinEquiv (i,j) ∈ s := by
  change _ ∈ (s.map (assign b a).toEmbedding).toRight ↔ _
  rw [mem_toRight,mem_map_equiv,← point_right a h j,Equiv.symm_apply_apply]

def send (a : Label l) (x y : coord (layers b l r)) : Input (2*l*b) :=
  prod (assign b a) (flat x.val) (flat y.val)

def recvL (a : Label l) (g : harmonic (Fin l × Fin b) r) : Harmonic (2*l*b) r :=
  join (assign b a) (by omega : r = r+0) (flatH g) (vac _)

def recvR (a : Label l) (g : harmonic (Fin l × Fin b) r) : Harmonic (2*l*b) r :=
  join (assign b a) (by omega : r = 0+r) (vac _) (flatH g)

theorem send_layer (a : Label l) (x y : coord (layers b l r)) :
    ∀ s, s.card ≠ 2*r → send a x y s = 0 := by
  rw [two_mul r]
  exact prod_layer _ (flat_layer x.property) (flat_layer y.property)

theorem send_hits (a : Label l) (x y : coord (layers b l r)) {s : Finset (Fin (2*l*b))}
    (hs : send a x y s ≠ 0) (i : Fin (2*l)) :
    ∃ j : Fin b, finProdFinEquiv (i,j) ∈ s := by
  simp only [send,prod,combine,mul_ne_zero_iff] at hs
  cases h : sides a i with
  | inl u =>
    obtain ⟨j,hj⟩ := flat_hits x.property hs.1 u
    exact ⟨j,(left_mem h j).mp hj⟩
  | inr u =>
    obtain ⟨j,hj⟩ := flat_hits y.property hs.2 u
    exact ⟨j,(right_mem h j).mp hj⟩

theorem recvL_support (a : Label l) (g : harmonic (Fin l × Fin b) r)
    {s : Finset (Fin (2*l*b))} (hs : (recvL a g).val s ≠ 0)
    {i : Fin (2*l)} {j : Fin b} (h : finProdFinEquiv (i,j) ∈ s) : i ∈ a.val := by
  by_contra hn
  obtain ⟨u,hu⟩ := right_side a i hn
  have he := (right_mem hu j).mpr h
  have hne : (split (assign b a) s).2 ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,he⟩
  exact hs (by simp [recvL,join,combine,vac,hne])

theorem recvR_support (a : Label l) (g : harmonic (Fin l × Fin b) r)
    {s : Finset (Fin (2*l*b))} (hs : (recvR a g).val s ≠ 0)
    {i : Fin (2*l)} {j : Fin b} (h : finProdFinEquiv (i,j) ∈ s) : i ∉ a.val := by
  intro hn
  obtain ⟨u,hu⟩ := left_side a i hn
  have he := (left_mem hu j).mpr h
  have hne : (split (assign b a) s).1 ≠ ∅ := nonempty_iff_ne_empty.mp ⟨_,he⟩
  exact hs (by simp [recvR,join,combine,vac,hne])

theorem different_labels (a d c : Label l) (x y : coord (layers b l r))
    (g h : harmonic (Fin l × Fin b) r) (hne : d ≠ c) :
    total (send a x y) (recvL d g).val (recvR c h).val = 0 := by
  apply sum_eq_zero
  rintro ⟨Z,A,B,C⟩ _
  by_contra hv
  obtain ⟨_,_,_,hh,hy,hz⟩ := sender_only (send_layer a x y)
    (recvL d g).property.1 (recvR c h).property.1 hv
  have hsub : c.val ⊆ d.val := by
    intro i hi
    obtain ⟨j,hj⟩ := send_hits a x y hh i
    rcases mem_union.mp hj with hA | hB
    · exact False.elim (recvR_support c h hz hA hi)
    · exact recvL_support d g hy hB
  exact hne (Subtype.ext (eq_of_subset_of_card_le hsub (by rw [label_size,label_size])).symm)

theorem equal_labels (a : Label l) (x y : coord (layers b l r))
    (g h : harmonic (Fin l × Fin b) r) :
    total (send a x y) (recvL a g).val (recvR a h).val = dot x.val g.val * dot y.val h.val := by
  change total (prod (assign b a) (flat x.val) (flat y.val))
    (prod (assign b a) (flat g.val) (vac _).val)
    (prod (assign b a) (vac _).val (flat h.val)) = _
  rw [prod_total,(vac_12 _ _).2,(vac_31 _ _).2,flat_dot,flat_dot]
  simp [dot,mul_comm]

end SpechtRankSeparation.Active
