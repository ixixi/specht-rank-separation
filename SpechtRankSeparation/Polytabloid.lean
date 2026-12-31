module
public import SpechtRankSeparation.RankOrbit

/-! The two-row polytabloid model. The bottom row identifies a tabloid
with a set. The two entries in each long column have opposite signs. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.TwoRow

variable {N t : ℕ}

/-- Long columns, with the bottom entry indexed by false.
The remaining entries all lie in the first row. -/
abbrev Columns (N t : ℕ) := (Fin t × Bool) ↪ Fin N

def signAt (p : Columns N t) (s : Finset (Fin N)) (i : Fin t) : ℂ :=
  (if p (i,false) ∈ s then 1 else 0) - (if p (i,true) ∈ s then 1 else 0)

/-- The coefficient of a tabloid in the column alternation. -/
def polytabloid (p : Columns N t) (s : Finset (Fin N)) : ℂ :=
  if s.card = t then ∏ i, signAt p s i else 0

def specht (N t : ℕ) : Submodule ℂ (Finset (Fin N) → ℂ) :=
  Submodule.span ℂ (Set.range (polytabloid (N := N) (t := t)))

def row (p : Columns N t) (b : Fin t → Bool) : Finset (Fin N) :=
  univ.image fun i => p (i,b i)

lemma row_card (p : Columns N t) (b : Fin t → Bool) : (row p b).card = t := by
  have hi : Function.Injective fun i => p (i,b i) := by
    intro i j h
    exact congrArg Prod.fst (p.injective h)
  rw [row,card_image_of_injective _ hi,card_univ,Fintype.card_fin]

lemma mem_row (p : Columns N t) (b : Fin t → Bool) (i : Fin t) (a : Bool) :
    p (i,a) ∈ row p b ↔ b i = a := by
  simp [row,p.injective.eq_iff]

lemma signAt_row (p : Columns N t) (b : Fin t → Bool) (i : Fin t) :
    signAt p (row p b) i = if b i then -1 else 1 := by
  simp only [signAt,mem_row]
  cases b i <;> simp

lemma row_of_ne_zero {p : Columns N t} {s : Finset (Fin N)} (h : polytabloid p s ≠ 0) :
    ∃ b, row p b = s := by
  by_cases hs : s.card = t
  · let b := fun i => decide (p (i,true) ∈ s)
    refine ⟨b,eq_of_subset_of_card_le ?_ (by rw [row_card,hs])⟩
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    have hn : signAt p s i ≠ 0 := fun e => h (by
      rw [polytabloid,ite_eq_left hs,prod_eq_zero (mem_univ i) e])
    by_cases he : p (i,true) ∈ s
    · simp [b,he]
    have hf : p (i,false) ∈ s := by
      by_contra hf
      exact hn (by simp [signAt,hf,he])
    simp [b,he,hf]
  exact False.elim (h (ite_eq_right hs))

/-- Expanding the column antisymmetrizer as a sum over independent swaps. -/
theorem column_sum (p : Columns N t) (s : Finset (Fin N)) :
    polytabloid p s =
      ∑ b : Fin t → Bool, if row p b = s then (∏ i, if b i then (-1:ℂ) else 1) else 0 := by
  by_cases h : ∃ b, row p b = s
  · obtain ⟨b,rfl⟩ := h
    rw [sum_eq_single_of_mem b (mem_univ _),ite_eq_left rfl,polytabloid,ite_eq_left (row_card p b)]
    · simp only [signAt_row]
    intro c _ hc
    apply ite_eq_right
    intro he
    apply hc
    funext i
    exact (mem_row p c i (b i)).mp (by rw [he]; exact (mem_row p b i _).mpr rfl)
  have hz : polytabloid p s = 0 := by_contra fun hn => h (row_of_ne_zero hn)
  rw [hz]
  exact (sum_eq_zero fun b _ => ite_eq_right (fun he => h ⟨b,he⟩)).symm

lemma empty_column (p : Columns N t) (s : Finset (Fin N)) (hs : s.card < t) :
    ∃ i : Fin t, p (i,false) ∉ s ∧ p (i,true) ∉ s := by
  by_contra! h
  let b := fun i => decide (p (i,true) ∈ s)
  have he : row p b ⊆ s := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    by_cases hi : p (i,true) ∈ s
    · simp [b,hi]
    have : p (i,false) ∈ s := by_contra fun hn => hi (h i hn)
    simp [b,hi,this]
  exact hs.not_ge ((row_card p b).symm.le.trans (card_le_card he))

lemma insert_other (p : Columns N t) (s : Finset (Fin N)) {i j : Fin t} (hij : j ≠ i)
    (b : Bool) :
    signAt p (insert (p (i,b)) s) j = signAt p s j := by
  simp [signAt,p.injective.eq_iff,hij]

lemma cancel (p : Columns N t) (s : Finset (Fin N)) {i : Fin t}
    (h₀ : p (i,false) ∉ s) (h₁ : p (i,true) ∉ s) :
    polytabloid p (insert (p (i,false)) s) + polytabloid p (insert (p (i,true)) s) = 0 := by
  unfold polytabloid
  rw [card_insert_of_notMem h₀,card_insert_of_notMem h₁]
  by_cases hs : s.card+1 = t
  · have he (b : Bool) : (∏ j ∈ univ.erase i, signAt p (insert (p (i,b)) s) j) =
        ∏ j ∈ univ.erase i, signAt p s j :=
      prod_congr rfl fun j hj => insert_other p s (mem_erase.mp hj).1 b
    rw [ite_eq_left hs,ite_eq_left hs,← prod_erase_mul _ _ (mem_univ i),
      ← prod_erase_mul univ (signAt p (insert (p (i,true)) s)) (mem_univ i),he,he]
    simp [signAt,p.injective.eq_iff,h₀,h₁]
  simp [hs]

theorem harmonic (p : Columns N t) : polytabloid p ∈ Harmonic N t := by
  refine ⟨fun s hs => ite_eq_right hs,?_⟩
  funext s
  change ∑ a ∈ sᶜ, polytabloid p (insert a s) = 0
  by_cases hs : s.card + 1 = t
  · obtain ⟨i,h₀,h₁⟩ := empty_column p s (by omega)
    have hn : p (i,false) ≠ p (i,true) := by simp [p.injective.eq_iff]
    have hm : p (i,false) ∈ sᶜ.erase (p (i,true)) :=
      mem_erase.mpr ⟨hn,mem_compl.mpr h₀⟩
    rw [← sum_erase_add _ _ (mem_compl.mpr h₁),← sum_erase_add _ _ hm]
    have hz : ∑ a ∈ (sᶜ.erase (p (i,true))).erase (p (i,false)),
        polytabloid p (insert a s) = 0 := by
      refine sum_eq_zero fun a ha => ?_
      obtain ⟨h₀',ha⟩ := mem_erase.mp ha
      obtain ⟨h₁',ha⟩ := mem_erase.mp ha
      rw [polytabloid,ite_eq_left (by rw [card_insert_of_notMem (mem_compl.mp ha),hs])]
      exact prod_eq_zero (mem_univ i) (by simp [signAt,h₀,h₁,h₀'.symm,h₁'.symm])
    rw [hz,zero_add,cancel p s h₀ h₁]
  exact sum_eq_zero fun a ha => ite_eq_right (by rw [card_insert_of_notMem (mem_compl.mp ha)]; exact hs)

lemma permute (p : Columns N t) (σ : Equiv.Perm (Fin N)) (s : Finset (Fin N)) :
    polytabloid (p.trans σ.toEmbedding) (s.map σ.toEmbedding) = polytabloid p s := by
  simp only [polytabloid,card_map,signAt,Function.Embedding.trans_apply,mem_map']

lemma coefficient (p : Columns N t) : polytabloid p (row p (fun _ => false)) = 1 := by
  simp [polytabloid,row_card,signAt_row]

/-- The Specht submodule of shape (N−t,t) equals the harmonic kernel
inside the same permutation module, including t = 0. -/
theorem specht_eq (hn : 2*t ≤ N) : specht N t = Harmonic N t := by
  refine le_antisymm (Submodule.span_le.mpr ?_) ?_
  · rintro _ ⟨p,rfl⟩
    exact harmonic p
  obtain ⟨p⟩ : Nonempty (Columns N t) :=
    Function.Embedding.nonempty_of_card_le (by simp; omega)
  let x : Harmonic N t := ⟨polytabloid p,harmonic p⟩
  have hx : x ≠ 0 := by
    intro h
    have he : polytabloid p (row p (fun _ => false)) = 0 :=
      congrFun (congrArg Subtype.val h) _
    exact one_ne_zero ((coefficient p).symm.trans he)
  have htop : ⊤ ≤ (specht N t).comap (Harmonic N t).subtype := by
    rw [← orbit_spanning N t x hx]
    apply Submodule.span_le.mpr
    rintro _ ⟨g,⟨σ,hσ⟩,rfl⟩
    change (g x).val ∈ specht N t
    apply Submodule.subset_span
    refine ⟨p.trans σ.toEmbedding,?_⟩
    funext s
    obtain ⟨a,ha⟩ := σ.finsetCongr.surjective s
    rw [← ha,Equiv.finsetCongr_apply,permute,hσ]
  exact fun y hy => htop (Submodule.mem_top (x := (⟨y,hy⟩ : Harmonic N t)))

end SpechtRankSeparation.TwoRow
