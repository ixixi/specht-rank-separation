module

public import SpechtRankSeparation.BlockBasis
public import SpechtRankSeparation.RankOrbit

/-! Orbit sums on three copies of the permutation module.
A completion equation removes a point lying in just one set. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.OrbitFlag
open Orbit Split Bernoulli

variable {N t : ℕ}

abbrev Subsets (N : ℕ) := Finset (Fin N)

def slots (Z A B C : Subsets N) : (↥Z ⊕ ↥A ⊕ ↥B ⊕ ↥C) → Fin N :=
  Sum.elim Subtype.val (Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val))

lemma slots_injective {Z A B C : Subsets N} (h : good (Z,A,B,C)) :
    Function.Injective (slots Z A B C) := by
  simp only [good,disjoint_union_left] at h
  simp only [disjoint_left] at h
  refine Function.Injective.sumElim Subtype.val_injective
    (Function.Injective.sumElim Subtype.val_injective
      (Function.Injective.sumElim Subtype.val_injective Subtype.val_injective ?_) ?_) ?_
  · rintro ⟨x,hx⟩ ⟨y,hy⟩
    intro e; change x = y at e; subst y; exact h.2.2.2 hx hy
  · rintro ⟨x,hx⟩ (⟨y,hy⟩|⟨y,hy⟩) <;> simp only [Sum.elim_inl,Sum.elim_inr] <;> grind
  · rintro ⟨x,hx⟩ (⟨y,hy⟩|⟨y,hy⟩|⟨y,hy⟩) <;>
      simp only [Sum.elim_inl,Sum.elim_inr] <;> grind

lemma map_of_equiv {s u : Subsets N} (σ : Orbit.Group N) (e : ↥s ≃ ↥u)
    (h : ∀ i : s, σ i = e i) : s.map σ.toEmbedding = u := by
  apply eq_of_subset_of_card_le _ (by simpa using (Fintype.card_congr e).ge)
  intro x hx
  obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
  rw [Equiv.toEmbedding_apply,h ⟨i,hi⟩]
  exact (e ⟨i,hi⟩).property

lemma transitive {Z A B C U D E F : Subsets N}
    (h : good (Z,A,B,C)) (k : good (U,D,E,F))
    (hz : Z.card = U.card) (ha : A.card = D.card) (hb : B.card = E.card)
    (hc : C.card = F.card) :
    ∃ σ : Orbit.Group N, Z.map σ.toEmbedding = U ∧ A.map σ.toEmbedding = D ∧
      B.map σ.toEmbedding = E ∧ C.map σ.toEmbedding = F := by
  let eZ := Z.equivOfCardEq hz
  let eA := A.equivOfCardEq ha
  let eB := B.equivOfCardEq hb
  let eC := C.equivOfCardEq hc
  let e := Equiv.sumCongr eZ (Equiv.sumCongr eA (Equiv.sumCongr eB eC))
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair (slots Z A B C) (slots U D E F ∘ e)
    (slots_injective h) ((slots_injective k).comp e.injective)
  exact ⟨σ,map_of_equiv σ eZ (fun i => hσ (.inl i)),
    map_of_equiv σ eA (fun i => hσ (.inr (.inl i))),
    map_of_equiv σ eB (fun i => hσ (.inr (.inr (.inl i)))),
    map_of_equiv σ eC (fun i => hσ (.inr (.inr (.inr i))))⟩

def orbitSum (t : ℕ) (a b c : Subsets N) : CForm N t := fun x y z =>
  ∑ σ : Orbit.Group N, (move σ x).val a * (move σ y).val b * (move σ z).val c

lemma orbit_map (a b c : Subsets N) (σ : Orbit.Group N) :
    orbitSum t (a.map σ.toEmbedding) (b.map σ.toEmbedding) (c.map σ.toEmbedding) =
      orbitSum t a b c := by
  funext x y z
  apply Fintype.sum_equiv (Equiv.mulRight σ)
  intro τ
  simp only [move,map_map]
  rfl

lemma orbit_constant {Z A B C U D E F : Subsets N}
    (h : good (Z,A,B,C)) (k : good (U,D,E,F))
    (hz : Z.card = U.card) (ha : A.card = D.card) (hb : B.card = E.card)
    (hc : C.card = F.card) :
    orbitSum t (U ∪ D ∪ E) (U ∪ E ∪ F) (U ∪ F ∪ D) =
      orbitSum t (Z ∪ A ∪ B) (Z ∪ B ∪ C) (Z ∪ C ∪ A) := by
  obtain ⟨σ,hZ,hA,hB,hC⟩ := transitive h k hz ha hb hc
  simpa only [map_union,hZ,hA,hB,hC] using
    orbit_map (t := t) (Z ∪ A ∪ B) (Z ∪ B ∪ C) (Z ∪ C ∪ A) σ


def full (N t : ℕ) : Submodule ℂ (CForm N t) :=
  Submodule.span ℂ (Set.range fun i : Fin (t/2+1) => F N t i.val)

lemma orbit_four {Z A B C : Subsets N} (h : good (Z,A,B,C))
    (hz : Z.card + 2*A.card = t) (hb : B.card = A.card) (hc : C.card = A.card) :
    orbitSum t (Z ∪ A ∪ B) (Z ∪ B ∪ C) (Z ∪ C ∪ A) ∈ full N t := by
  let j := A.card
  let v : ℕ := ∑ U ∈ (univ : Subsets N).powersetCard (t-2*j),
    ∑ D ∈ Uᶜ.powersetCard j, ∑ E ∈ (U ∪ D)ᶜ.powersetCard j,
      ∑ _ ∈ (U ∪ D ∪ E)ᶜ.powersetCard j, 1
  have hv : 0 < v := by
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨Z,mem_powersetCard.mpr
      ⟨subset_univ _,by unfold j; omega⟩,?_⟩
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨A,mem_powersetCard.mpr
      ⟨subset_compl_iff_disjoint_left.mpr h.1, rfl⟩,?_⟩
    refine sum_pos' (fun _ _ => Nat.zero_le _) ⟨B,mem_powersetCard.mpr
      ⟨subset_compl_iff_disjoint_left.mpr h.2.1, hb⟩,?_⟩
    exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨C,mem_powersetCard.mpr
      ⟨subset_compl_iff_disjoint_left.mpr h.2.2, hc⟩,by decide⟩
  have he : (v:ℂ) • orbitSum t (Z ∪ A ∪ B) (Z ∪ B ∪ C) (Z ∪ C ∪ A) =
      (Fintype.card (Orbit.Group N) : ℂ) • F N t j := by
    funext x y z
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← nsmul_eq_mul (Fintype.card _),← card_univ,← sum_const]
    have hp (σ : Orbit.Group N) : F N t j x y z =
        F N t j (move σ x) (move σ y) (move σ z) :=
      (F_permutation j (permutes σ) x y z).symm
    conv_rhs => arg 2; ext σ; rw [hp σ]
    unfold F
    conv_rhs =>
      rw [sum_comm]
      arg 2; ext U; rw [sum_comm]
      arg 2; ext D; rw [sum_comm]
      arg 2; ext E; rw [sum_comm]
    simp only [v,Nat.cast_sum,Nat.cast_one,sum_mul,one_mul]
    refine sum_congr rfl fun U hU => sum_congr rfl fun D hD =>
      sum_congr rfl fun E hE => sum_congr rfl fun L hL => ?_
    obtain ⟨d,hD⟩ := mem_powersetCard.mp hD
    obtain ⟨e,hE⟩ := mem_powersetCard.mp hE
    obtain ⟨l,hL⟩ := mem_powersetCard.mp hL
    have he := orbit_constant (t := t) h (U := U) (D := D) (E := E) (F := L)
      ⟨subset_compl_iff_disjoint_left.mp d,subset_compl_iff_disjoint_left.mp e,
        subset_compl_iff_disjoint_left.mp l⟩
      (by have := (mem_powersetCard.mp hU).2; unfold j at this; omega)
      hD.symm (hb.trans hE.symm) (hc.trans hL.symm)
    exact congrFun (congrFun (congrFun he.symm x) y) z
  apply ((full N t).smul_mem_iff (Nat.cast_ne_zero.mpr hv.ne' : (v:ℂ) ≠ 0)).mp
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨j,by unfold j; omega⟩,rfl⟩)


lemma remove_singleton (S : Submodule ℂ (CForm N t)) (v : Subsets N → CForm N t)
    (a u : Subsets N) (ha : ¬a ⊆ u)
    (hd : ∀ w : Subsets N, ∑ i ∈ wᶜ, v (insert i w) = 0)
    (hs : ∀ i j : Fin N, i ∉ u → j ∉ u → ∀ w, v (w.map (Equiv.swap i j).toEmbedding) = v w)
    (ih : ∀ w, (w ∪ u).card < (a ∪ u).card → v w ∈ S) : v a ∈ S := by
  obtain ⟨i,hi,hiu⟩ := not_subset.mp ha
  let w := a.erase i
  have hw : i ∉ w := notMem_erase i _
  have hw' : (w ∪ u).card < (a ∪ u).card := by
    apply card_lt_card
    refine ⟨union_subset_union (erase_subset _ _) (Subset.refl _),?_⟩
    intro h
    exact (mem_union.mp (h (mem_union.mpr (.inl hi)))).elim hw hiu
  have hi' : 0 < (wᶜ.filter fun j => j ∉ u).card :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_compl.mpr hw,hiu⟩⟩
  have he : (∑ j ∈ wᶜ, v (insert j w)) =
      ∑ j ∈ wᶜ, ((if j ∉ u then v a else 0) + (if j ∈ u then v (insert j w) else 0)) := by
    refine sum_congr rfl fun j hj => ?_
    by_cases h : j ∈ u
    · simp [h]
    have hx := hs i j hiu h (insert i w)
    rw [map_insert,map_swap hw (mem_compl.mp hj),Equiv.toEmbedding_apply,
      Equiv.swap_apply_left,show insert i w = a from insert_erase hi] at hx
    simp [h,hx]
  rw [hd,sum_add_distrib,← sum_filter,← sum_filter,sum_const,← Nat.cast_smul_eq_nsmul ℂ] at he
  apply (S.smul_mem_iff (Nat.cast_ne_zero.mpr hi'.ne' :
    ((wᶜ.filter fun j => j ∉ u).card:ℂ) ≠ 0)).mp
  rw [eq_neg_of_add_eq_zero_left he.symm]
  apply S.neg_mem
  refine S.sum_mem fun j hj => ih _ ?_
  rw [insert_union,insert_eq_of_mem (mem_union.mpr (.inr (mem_filter.mp hj).2))]
  exact hw'

lemma reduced (a b c : Subsets N) (ha : a ⊆ b ∪ c) (hb : b ⊆ c ∪ a) (hc : c ⊆ a ∪ b) :
    orbitSum t a b c ∈ full N t := by
  have he : (a,b,c) = tripleOf (regions (a,b,c)) := by
    simp only [subset_iff,mem_union] at ha hb hc
    ext i <;> simp only [tripleOf,regions,mem_inter,mem_sdiff,mem_union] <;> grind
  have hg := regions_good (a,b,c)
  generalize regions (a,b,c) = q at he hg
  obtain ⟨Z,A,B,C⟩ := q
  simp only [tripleOf,Prod.mk.injEq] at he
  obtain ⟨rfl,rfl,rfl⟩ := he
  by_cases h : Z.card + 2 * A.card = t ∧ B.card = A.card ∧ C.card = A.card
  · exact orbit_four hg h.1 h.2.1 h.2.2
  suffices hzero : orbitSum t (Z ∪ A ∪ B) (Z ∪ B ∪ C) (Z ∪ C ∪ A) = 0 by
    rw [hzero]; exact Submodule.zero_mem _
  funext x y z
  apply sum_eq_zero
  intro σ _
  by_contra hn
  exact h (value_degree (move σ x) (move σ y) (move σ z) Z A B C hg hn)

lemma orbit_mem (a b c : Subsets N) : orbitSum t a b c ∈ full N t := by
  suffices h : ∀ k : ℕ, ∀ a b c : Subsets N, (a ∪ b ∪ c).card = k →
      orbitSum t a b c ∈ full N t from h _ _ _ _ rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro a b c hk
    by_cases ha : a ⊆ b ∪ c
    · by_cases hb : b ⊆ c ∪ a
      · by_cases hc : c ⊆ a ∪ b
        · exact reduced a b c ha hb hc
        apply remove_singleton _ (fun w => orbitSum t a b w) c (a ∪ b) hc
        · intro w
          funext x y z
          simp only [Finset.sum_apply,orbitSum,Pi.zero_apply]
          rw [sum_comm]
          refine sum_eq_zero fun σ _ => ?_
          rw [← mul_sum]
          change _ * down (move σ z).val w = 0
          rw [(move σ z).property.2]; simp
        · intro i j hi hj w
          simp only [mem_union,not_or] at hi hj
          simpa only [map_swap hi.1 hj.1,map_swap hi.2 hj.2] using
            orbit_map (t := t) a b w (Equiv.swap i j)
        · intro w hw
          apply ih _ _ a b w rfl
          simpa only [← hk,union_assoc,union_comm,union_left_comm] using hw
      apply remove_singleton _ (fun w => orbitSum t a w c) b (c ∪ a) hb
      · intro w
        funext x y z
        simp only [Finset.sum_apply,orbitSum,Pi.zero_apply]
        rw [sum_comm]
        refine sum_eq_zero fun σ _ => ?_
        rw [← sum_mul,← mul_sum]
        change _ * down (move σ y).val w * _ = 0
        rw [(move σ y).property.2]; simp
      · intro i j hi hj w
        simp only [mem_union,not_or] at hi hj
        simpa only [map_swap hi.2 hj.2,map_swap hi.1 hj.1] using
          orbit_map (t := t) a w c (Equiv.swap i j)
      · intro w hw
        apply ih _ _ a w c rfl
        simpa only [← hk,union_assoc,union_comm,union_left_comm] using hw
    apply remove_singleton _ (fun w => orbitSum t w b c) a (b ∪ c) ha
    · intro w
      funext x y z
      simp only [Finset.sum_apply,orbitSum,Pi.zero_apply]
      rw [sum_comm]
      refine sum_eq_zero fun σ _ => ?_
      rw [← sum_mul,← sum_mul]
      change down (move σ x).val w * _ * _ = 0
      rw [(move σ x).property.2]; simp
    · intro i j hi hj w
      simp only [mem_union,not_or] at hi hj
      simpa only [map_swap hi.1 hj.1,map_swap hi.2 hj.2] using
        orbit_map (t := t) w b c (Equiv.swap i j)
    · intro w hw
      apply ih _ _ w b c rfl
      simpa only [← hk,union_assoc] using hw


lemma section_exists (N t : ℕ) :
    ∃ r : Subsets N → Harmonic N t, ∀ x : Harmonic N t, ∑ a, x.val a • r a = x := by
  obtain ⟨p,hp⟩ := (LinearMap.id : Harmonic N t →ₗ[ℂ] Harmonic N t).exists_extend
  refine ⟨fun a => p (Pi.single a 1),fun x => ?_⟩
  simp only [← map_smul,← Pi.single_smul,smul_eq_mul,mul_one,← map_sum,univ_sum_single]
  exact DFunLike.congr_fun hp x

lemma expand_linear {r : Subsets N → Harmonic N t}
    (hr : ∀ x : Harmonic N t, ∑ a, x.val a • r a = x)
    (f : Harmonic N t → ℂ) (h : ∀ (k : ℂ) x y, f (k • x + y) = k * f x + f y)
    (x : Harmonic N t) : f x = ∑ a, x.val a * f (r a) := by
  have hz : f 0 = 0 := by simpa using (h 1 0 0).symm
  let g : Harmonic N t →ₗ[ℂ] ℂ :=
    {toFun := f
     map_add' := fun x y => by simpa using h 1 x y
     map_smul' := fun k x => by simpa [hz] using h k x 0}
  change g x = ∑ a, x.val a * g (r a)
  conv_lhs => rw [← hr x]
  simp only [map_sum,map_smul,smul_eq_mul]

lemma expand_invariant (f : Invariants N t) {r : Subsets N → Harmonic N t}
    (hr : ∀ x : Harmonic N t, ∑ a, x.val a • r a = x)
    (x y z : Harmonic N t) :
    f.val x y z = ∑ a, ∑ b, ∑ c,
      f.val (r a) (r b) (r c) * (x.val a * y.val b * z.val c) := by
  obtain ⟨_,h₁,h₂,h₃⟩ := f.property
  rw [expand_linear hr (fun x => f.val x y z) (fun k x u => h₁ k x u y z) x]
  refine sum_congr rfl fun a _ => ?_
  rw [expand_linear hr (fun y => f.val (r a) y z) (fun k y u => h₂ k _ y u z) y,mul_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [expand_linear hr (fun z => f.val (r a) (r b) z) (fun k z u => h₃ k _ _ z u) z,
    mul_sum,mul_sum]
  refine sum_congr rfl fun c _ => ?_
  ring

/-- All invariant forms are spanned by the no-singleton forms, with no size condition. -/
theorem invariant_le_full (N t : ℕ) : Invariants N t ≤ full N t := by
  intro f hf
  obtain ⟨r,hr⟩ := section_exists N t
  have he : (Fintype.card (Orbit.Group N) : ℂ) • f =
      ∑ a, ∑ b, ∑ c, f (r a) (r b) (r c) • orbitSum t a b c := by
    funext x y z
    simp only [Pi.smul_apply,Finset.sum_apply,smul_eq_mul,orbitSum,mul_sum]
    rw [← nsmul_eq_mul,← card_univ,← sum_const]
    conv_lhs =>
      arg 2; ext σ
      rw [← hf.1 _ (permutes σ)]
    have hx (σ : Orbit.Group N) := expand_invariant ⟨f,hf⟩ hr (move σ x) (move σ y) (move σ z)
    change (∑ σ : Orbit.Group N, f (move σ x) (move σ y) (move σ z)) = _
    dsimp only at hx
    simp only [hx]
    conv_lhs =>
      rw [sum_comm]
      arg 2; ext a; rw [sum_comm]
      arg 2; ext b; rw [sum_comm]
  apply ((full N t).smul_mem_iff (Nat.cast_ne_zero.mpr (Fintype.card_pos.ne') :
    (Fintype.card (Orbit.Group N) : ℂ) ≠ 0)).mp
  rw [he]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ =>
    Submodule.sum_mem _ fun c _ => Submodule.smul_mem _ _ (orbit_mem a b c)

end SpechtRankSeparation.OrbitFlag
