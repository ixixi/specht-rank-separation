module

public import SpechtRankSeparation.ActiveExtract
public import SpechtRankSeparation.ActiveCorrection

/-! Splitting the two-row flag over disjoint pools, with the coefficient
of a mixed tensor evaluated after restriction. -/
@[expose] public section
noncomputable section
open Finset

namespace SpechtRankSeparation.Split

variable {N m n t r s : ℕ} (e : Fin N ≃ Fin m ⊕ Fin n)

def split : Finset (Fin N) ≃ (Finset (Fin m) × Finset (Fin n)) :=
  e.finsetCongr.trans Finset.sumEquiv.toEquiv

theorem split_card (S : Finset (Fin N)) :
    (split e S).1.card + (split e S).2.card = S.card := by
  change (S.map e.toEmbedding).toLeft.card + (S.map e.toEmbedding).toRight.card = _
  rw [card_toLeft_add_card_toRight,card_map]

theorem split_union (A B : Finset (Fin N)) :
    split e (A ∪ B) = ((split e A).1 ∪ (split e B).1, (split e A).2 ∪ (split e B).2) := by
  change (((A ∪ B).map e.toEmbedding).toLeft, ((A ∪ B).map e.toEmbedding).toRight) = _
  rw [map_union,toLeft_union,toRight_union]
  rfl

theorem split_disjoint (A B : Finset (Fin N)) :
    Disjoint A B ↔ Disjoint (split e A).1 (split e B).1 ∧
      Disjoint (split e A).2 (split e B).2 := by
  rw [← disjoint_map e.toEmbedding]
  change Disjoint (A.map e.toEmbedding) (B.map e.toEmbedding) ↔
    Disjoint (A.map e.toEmbedding).toLeft (B.map e.toEmbedding).toLeft ∧
    Disjoint (A.map e.toEmbedding).toRight (B.map e.toEmbedding).toRight
  generalize A.map e.toEmbedding = U
  generalize B.map e.toEmbedding = V
  simp only [disjoint_left, mem_toLeft,mem_toRight]
  exact ⟨fun h => ⟨fun _ h₁ => h h₁, fun _ h₁ => h h₁⟩,
    fun h a ha => by cases a with | inl => exact h.1 ha | inr => exact h.2 ha⟩

def combine (f : Finset (Fin m) → Finset (Fin n) → ℂ) (S : Finset (Fin N)) : ℂ :=
  f (split e S).1 (split e S).2

theorem down_combine (f : Finset (Fin m) → Finset (Fin n) → ℂ) (S : Finset (Fin N)) :
    down (combine e f) S = Active.jointDown f (split e S).1 (split e S).2 := by
  let U := S.map e.toEmbedding
  have h : Sᶜ = (U.toLeftᶜ.disjSum U.toRightᶜ).map e.symm.toEmbedding := by
    apply (map_injective e.toEmbedding)
    rw [map_map]
    have he : e.symm.toEmbedding.trans e.toEmbedding = Function.Embedding.refl _ := by
      ext; simp
    rw [he,map_refl]
    ext x
    rw [mem_map_equiv,mem_compl]
    cases x <;> simp [U,mem_map_equiv]
  rw [down,h,sum_map,sum_disjSum]
  have ha (x) : split e (insert (e.symm (Sum.inl x)) S) =
      (insert x U.toLeft,U.toRight) := by
    change ((map e.toEmbedding _).toLeft,(map e.toEmbedding _).toRight) = _
    simp [map_insert,U]
  have hb (x) : split e (insert (e.symm (Sum.inr x)) S) =
      (U.toLeft,insert x U.toRight) := by
    change ((map e.toEmbedding _).toLeft,(map e.toEmbedding _).toRight) = _
    simp [map_insert,U]
  simp only [combine,Equiv.toEmbedding_apply,ha,hb]
  rfl

def join (ht : t = r+s) (x : Harmonic m r) (u : Harmonic n s) : Harmonic N t :=
  ⟨combine e (fun a b => x.val a * u.val b), by
    constructor
    · intro S h
      have hcard := split_card e S
      simp only [combine]
      by_cases hx : (split e S).1.card = r
      · rw [u.property.1 (split e S).2 (by omega), mul_zero]
      · rw [x.property.1 _ hx, zero_mul]
    · funext S
      rw [down_combine, Active.jointDown]
      simp only [down, ← sum_mul, ← mul_sum]
      change down x.val _ * u.val _ + x.val _ * down u.val _ = 0
      rw [x.property.2,u.property.2]
      simp⟩

abbrev Quad (N : ℕ) := Finset (Fin N) × Finset (Fin N) × Finset (Fin N) × Finset (Fin N)

def good (q : Quad N) : Prop :=
  Disjoint q.1 q.2.1 ∧ Disjoint (q.1 ∪ q.2.1) q.2.2.1 ∧
    Disjoint (q.1 ∪ q.2.1 ∪ q.2.2.1) q.2.2.2

def value (x y z : Harmonic N t) (q : Quad N) : ℂ :=
  x.val (q.1 ∪ q.2.1 ∪ q.2.2.1) * y.val (q.1 ∪ q.2.2.1 ∪ q.2.2.2) *
    z.val (q.1 ∪ q.2.2.2 ∪ q.2.1)

open scoped Classical in
def term (x y z : Harmonic N t) (q : Quad N) : ℂ :=
  if good q then value x y z q else 0

def index (q : Quad N) := q.2.1.card

theorem value_degree (x y z : Harmonic N t) (Z A B C : Finset (Fin N)) (h : good (Z,A,B,C))
    (hv : value x y z (Z,A,B,C) ≠ 0) :
    Z.card + 2 * A.card = t ∧ B.card = A.card ∧ C.card = A.card := by
  simp only [good,disjoint_union_left] at h
  obtain ⟨ha,⟨hb,hab⟩,⟨⟨hc,hac⟩,hbc⟩⟩ := h
  simp only [value,mul_ne_zero_iff] at hv
  have hx := by_contra fun h => hv.1.1 (x.property.1 _ h)
  have hy := by_contra fun h => hv.1.2 (y.property.1 _ h)
  have hz := by_contra fun h => hv.2 (z.property.1 _ h)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hb,hab⟩),
    card_union_of_disjoint ha] at hx
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hc,hbc⟩),
    card_union_of_disjoint hb] at hy
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨ha,hac.symm⟩),
    card_union_of_disjoint hc] at hz
  omega

theorem sum_subsets (A : Finset (Fin N)) (k : ℕ) (f : Finset (Fin N) → ℂ) :
    ∑ a ∈ A.powersetCard k, f a =
      ∑ a, if a ⊆ A ∧ a.card = k then f a else 0 := by
  rw [← sum_filter]
  congr 1
  ext
  simp [mem_powersetCard]

theorem F_as_sum (x y z : Harmonic N t) (j : ℕ) :
    F N t j x y z = ∑ q : Quad N, if index q = j then term x y z q else 0 := by
  classical
  unfold F
  simp only [sum_subsets, Fintype.sum_prod_type, subset_univ, true_and,
    subset_compl_iff_disjoint_left, ite_sum_zero]
  apply sum_congr rfl
  intro Z _
  apply sum_congr rfl
  intro A _
  apply sum_congr rfl
  intro B _
  apply sum_congr rfl
  intro C _
  change _ = if A.card = j then term x y z (Z,A,B,C) else 0
  by_cases h : good (Z,A,B,C)
  · simp only [term,h,↓reduceIte]
    rcases h with ⟨ha,hb,hc⟩
    simp only [ha,hb,hc,true_and]
    by_cases hzero : value x y z (Z,A,B,C) = 0
    · simp only [value] at hzero
      simp only [value,hzero,ite_self]
    have hdeg := value_degree x y z Z A B C ⟨ha,hb,hc⟩ hzero
    by_cases hA : A.card = j
    · simp [hA, show B.card = j by omega, show C.card = j by omega,
        show Z.card = t-2*j by omega, value]
    · simp [hA]
  · simp only [term,h,↓reduceIte,ite_self]
    simp only [good] at h
    split_ifs <;> first | rfl | tauto

theorem F_above (x y z : Harmonic N t) {j : ℕ} (h : t < 2*j) :
    F N t j x y z = 0 := by
  classical
  rw [F_as_sum]
  apply sum_eq_zero
  rintro ⟨Z,A,B,C⟩ _
  by_cases ha : A.card = j
  · simp only [index,ha,term,↓reduceIte]
    split
    · rename_i hg
      by_contra hv
      have hdeg := value_degree x y z Z A B C hg hv
      omega
    · rfl
  · simp [index,ha]

def splitQuad : Quad N ≃ Quad m × Quad n where
  toFun q :=
    (((split e q.1).1,(split e q.2.1).1,(split e q.2.2.1).1,(split e q.2.2.2).1),
     ((split e q.1).2,(split e q.2.1).2,(split e q.2.2.1).2,(split e q.2.2.2).2))
  invFun p :=
    ((split e).symm (p.1.1,p.2.1), (split e).symm (p.1.2.1,p.2.2.1),
      (split e).symm (p.1.2.2.1,p.2.2.2.1), (split e).symm (p.1.2.2.2,p.2.2.2.2))
  left_inv q := by simp
  right_inv p := by simp

theorem split_good (q : Quad N) :
    good q ↔ good (splitQuad e q).1 ∧ good (splitQuad e q).2 := by
  simp only [good, splitQuad, Equiv.coe_fn_mk, split_disjoint e, split_union e]
  tauto

theorem join_term (ht : t = r+s) (x y z : Harmonic m r) (u v w : Harmonic n s)
    (q : Quad N) :
    term (join e ht x u) (join e ht y v) (join e ht z w) q =
      term x y z (splitQuad e q).1 * term u v w (splitQuad e q).2 := by
  classical
  by_cases h : good q
  · obtain ⟨hl,hr⟩ := (split_good e q).mp h
    simp only [term,h,hl,hr,↓reduceIte]
    simp only [value,join,combine,split_union,splitQuad,Equiv.coe_fn_mk]
    ring
  · rw [split_good e q] at h
    unfold term
    rw [split_good e q]
    rcases not_and_or.mp h with hl | hr <;> simp [*]

theorem convolution {a b : Type} [Fintype a] [Fintype b]
    (f : a → ℂ) (g : b → ℂ) (p : a → ℕ) (q : b → ℕ) (j : ℕ) :
    (∑ t : a × b, if p t.1 + q t.2 = j then f t.1 * g t.2 else 0) =
      ∑ i ∈ range (j+1), (∑ x, if p x = i then f x else 0) *
        (∑ y, if q y = j-i then g y else 0) := by
  simp only [Fintype.sum_prod_type, sum_mul]
  simp only [mul_sum]
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro x _
  rw [sum_comm (s := range _)]
  apply sum_congr rfl
  intro y _
  by_cases h : p x ≤ j
  · rw [sum_eq_single_of_mem (p x) (mem_range.mpr (Nat.lt_succ_of_le h))]
    · by_cases he : p x + q y = j
      · simp [Nat.add_sub_of_le h, show q y = j-p x by omega]
      · simp [he, show q y ≠ j-p x by omega]
    · intro i _ hi
      simp [Ne.symm hi]
  · have hz : p x + q y ≠ j := by omega
    rw [sum_eq_zero]
    · simp [hz]
    intro i hi
    have := mem_range.mp hi
    simp [show p x ≠ i by omega]

theorem join_F (ht : t = r+s) (x y z : Harmonic m r) (u v w : Harmonic n s) (j : ℕ) :
    F N t j (join e ht x u) (join e ht y v) (join e ht z w) =
      ∑ i ∈ range (j+1), F m r i x y z * F n s (j-i) u v w := by
  simp only [F_as_sum]
  rw [← convolution]
  apply Fintype.sum_equiv (splitQuad e)
  intro q
  rw [join_term,show index (splitQuad e q).1 + index (splitQuad e q).2 = index q
    from split_card e q.2.1]

theorem join_T (ht : t = r+s) (x y z : Harmonic m r) (u v w : Harmonic n s)
    (coeff : ℕ → ℂ) {J : ℕ} (hlower : ∀ i < J, F m r i x y z = 0) :
    T N t J coeff (join e ht x u) (join e ht y v) (join e ht z w) =
      coeff J * (F m r J x y z * F n s 0 u v w) := by
  unfold T
  rw [sum_eq_single_of_mem J (mem_range.mpr (Nat.lt_succ_self J))]
  · rw [join_F, sum_eq_single_of_mem J (mem_range.mpr (Nat.lt_succ_self J)), Nat.sub_self]
    intro i hi hi'
    rw [hlower i (by have := mem_range.mp hi; omega), zero_mul]
  · intro j hj hj'
    rw [join_F, sum_eq_zero, mul_zero]
    intro i hi
    have := mem_range.mp hj
    have := mem_range.mp hi
    rw [hlower i (by omega), zero_mul]

end SpechtRankSeparation.Split
