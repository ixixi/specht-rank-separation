module

public import SpechtRankSeparation.ActivePair
public import SpechtRankSeparation.ActiveDim
public import SpechtRankSeparation.Block

/-! Common pivots of the two opposite orders on a Boolean layer. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation.Pivot
variable {n r : ℕ}

def height (s : Finset (Fin n)) := ∑ i ∈ s, i.val
def radix (n : ℕ) := Fintype.card (Finset (Fin n))
def tag (s : Finset (Fin n)) := (Fintype.equivFin _ s).val
def key (s : Finset (Fin n)) : ℤ := ((height s * radix n + tag s : ℕ) : ℤ)

theorem key_strict {s t : Finset (Fin n)} (h : height s < height t) : key s < key t := by
  have h₁ : tag s < radix n := (Fintype.equivFin _ s).isLt
  have h₂ := Nat.mul_le_mul_right (radix n) h
  rw [Nat.succ_mul] at h₂
  unfold key
  omega

theorem key_inj : Function.Injective (@key n) := by
  intro s t he
  have hh : height s = height t := le_antisymm
    (not_lt.mp (fun h => (key_strict h).ne he.symm)) (not_lt.mp (fun h => (key_strict h).ne he))
  unfold key at he
  rw [hh] at he
  exact (Fintype.equivFin _).injective (Fin.ext (show tag s = tag t by omega))

def Leading (k : Finset (Fin n) → ℤ) (x : Harmonic n r) (s : Finset (Fin n)) :=
  x.val s ≠ 0 ∧ ∀ t, x.val t ≠ 0 → k s ≤ k t

open scoped Classical in
def pivots (r : ℕ) (k : Finset (Fin n) → ℤ) :=
  (univ.powersetCard r).filter (fun s => ∃ x : Harmonic n r, Leading k x s)

theorem mem_pivots {k : Finset (Fin n) → ℤ} {s : Finset (Fin n)} :
    s ∈ pivots r k ↔ ∃ x : Harmonic n r, Leading k x s := by
  classical
  unfold pivots
  rw [mem_filter]
  apply and_iff_right_of_imp
  rintro ⟨x,h⟩
  exact mem_powersetCard.mpr ⟨subset_univ _, Classical.byContradiction fun he => h.1 (x.property.1 s he)⟩

theorem pivots_dim (r : ℕ) (k : Finset (Fin n) → ℤ) :
    finrank ℂ (Harmonic n r) ≤ (pivots r k).card := by
  classical
  let eval : Harmonic n r →ₗ[ℂ] (pivots r k → ℂ) := {
    toFun x s := x.val s.val
    map_add' _ _ := rfl
    map_smul' _ _ := rfl }
  have hinj : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change eval x = 0 at hx
    apply Subtype.ext
    funext s
    change x.val s = 0
    by_contra hs
    obtain ⟨t,ht,hmin⟩ := (univ.filter fun t => x.val t ≠ 0).exists_min_image k
      ⟨s, mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    have hne := (mem_filter.mp ht).2
    have h : t ∈ pivots r k := mem_pivots.mpr ⟨x,hne,fun i hi =>
      hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
    exact hne (congrFun hx ⟨t,h⟩)
  simpa [finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

theorem omitted {k : Finset (Fin n) → ℤ} {s : Finset (Fin n)}
    {i : Fin n} (hi : i ∈ s)
    (h : ∀ j, j ∉ s.erase i → j ≠ i → k (insert j (s.erase i)) < k s) :
    s ∉ pivots r k := by
  intro hs
  obtain ⟨x,hx,hmin⟩ := mem_pivots.mp hs
  have hd : down x.val (s.erase i) = 0 := congrFun x.property.2 _
  unfold down at hd
  rw [sum_eq_single_of_mem i (by simp), insert_erase hi] at hd
  · exact hx hd
  · intro j hj hji
    exact of_not_not fun hn => (h j (mem_compl.mp hj) hji).not_ge (hmin _ hn)

def common (n r : ℕ) := pivots r (@key n) ∩ pivots r (-@key n)

theorem ends_omitted {i j : Fin n} (hi : ∀ k : Fin n, i ≤ k) (hj : ∀ k : Fin n, k ≤ j)
    (hne : i ≠ j) (hr : 2 ≤ r) :
    (n-2).choose (r-2) ≤ ((univ.powersetCard r : Finset (Finset (Fin n))) \
      (pivots r (@key n) ∪ pivots r (-@key n))).card := by
  let c : Finset (Fin n) := {i,j}
  have hc : c.card = 2 := by simp [c,hne]
  have hc' : cᶜ.card = n-2 := by rw [card_compl,Fintype.card_fin,hc]
  rw [← hc', ← card_powersetCard]
  refine card_le_card_of_injOn (fun s => c ∪ s) ?_ ?_
  · intro s hs
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp hs
    have hdis : Disjoint c s := disjoint_left.mpr fun a ha hb => (mem_compl.mp (hsub hb)) ha
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,?_⟩,
      fun he => (mem_union.mp he).elim ?_ ?_⟩
    · rw [card_union_of_disjoint hdis,hc,hcard]; omega
    · apply omitted (i := j) (by simp [c])
      intro k hk hn
      apply key_strict
      unfold height
      rw [sum_insert hk]
      have hh := sum_erase_add (c ∪ s) (fun i : Fin n => i.val) (show j ∈ c ∪ s by simp [c])
      have hlt : k.val < j.val := lt_of_le_of_ne (hj k) (mt Fin.ext hn)
      dsimp; omega
    · apply omitted (i := i) (by simp [c])
      intro k hk hn
      rw [Pi.neg_apply,Pi.neg_apply,neg_lt_neg_iff]
      apply key_strict
      unfold height
      rw [sum_insert hk]
      have hh := sum_erase_add (c ∪ s) (fun i : Fin n => i.val) (show i ∈ c ∪ s by simp [c])
      have hlt : i.val < k.val := lt_of_le_of_ne (hi k) (mt Fin.ext (Ne.symm hn))
      dsimp; omega
  · intro s hs t ht hst
    have hds : Disjoint c s := disjoint_left.mpr fun a ha hb =>
      (mem_compl.mp ((mem_powersetCard.mp hs).1 hb)) ha
    have hdt : Disjoint c t := disjoint_left.mpr fun a ha hb =>
      (mem_compl.mp ((mem_powersetCard.mp ht).1 hb)) ha
    exact (union_sdiff_cancel_left hds).symm.trans
      ((congrArg (fun x => x \ c) hst).trans (union_sdiff_cancel_left hdt))

theorem prelim (hr : 1 ≤ r) (hn : 20*r ≤ 7*n) :
    n.choose r + (if 2 ≤ r then (n-2).choose (r-2) else 0) ≤
      (common n r).card + 2*n.choose (r-1) := by
  classical
  have h₁ := pivots_dim r (@key n)
  have h₂ := pivots_dim r (-@key n)
  rw [finrank_harmonic hr (by omega), d, ite_eq_right (show r ≠ 0 by omega)] at h₁ h₂
  have hu := card_union_add_card_inter (pivots r (@key n)) (pivots r (-@key n))
  have hsub : pivots r (@key n) ∪ pivots r (-@key n) ⊆ univ.powersetCard r :=
    union_subset (filter_subset _ _) (filter_subset _ _)
  have hle := card_le_card hsub
  rw [card_powersetCard,card_univ,Fintype.card_fin] at hle
  unfold common
  split
  · rename_i hr'
    have hs := ends_omitted (n := n) (i := ⟨0, by omega⟩) (j := ⟨n-1, by exact Nat.sub_lt (by omega) Nat.one_pos⟩)
      (fun k => Nat.zero_le _) (fun k => by change k.val ≤ n-1; omega)
      (by simp; omega) hr'
    rw [card_sdiff_of_subset hsub, card_powersetCard, card_univ, Fintype.card_fin] at hs
    omega
  · omega
def overlap (n r : ℕ) := if 2 ≤ r then (n-2).choose (r-2) else 0

theorem overlap_bound (hr : 1 ≤ r) (hn : 20*r ≤ 7*n) :
    n.choose r * r * (r-1) ≤ overlap n r * (n+1)^2 := by
  unfold overlap
  split
  · have h₁ := Nat.add_one_mul_choose_eq (n-1) (r-1)
    have h₂ := Nat.add_one_mul_choose_eq (n-2) (r-2)
    rw [Nat.sub_add_cancel hr, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h₁
    rw [show r-2+1 = r-1 by omega,show n-2+1 = n-1 by omega] at h₂
    rw [← h₁,mul_assoc,← h₂]
    calc
      _ = (n-2).choose (r-2) * (n*(n-1)) := by ring
      _ ≤ _ := by rw [sq]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (by omega) (by omega))
  · have : r = 1 := by omega
    simp [this]

theorem fraction_bound {x y z w : ℝ} (_hx : 1 ≤ x) (hy : 20*y ≤ 7*(x-1))
    (hy' : 1 ≤ y) (hz : y*(y-1) ≤ z*x^2) (hw : 1+z ≤ w + 2*y/(x-y)) :
    1/25 ≤ w := by
  have hxp : 0 < x := by linarith
  have hxy : 0 < x-y := by linarith
  let p := y/x
  have hp : 0 ≤ p := div_nonneg (by linarith) hxp.le
  have hp' : p ≤ 7/20 := by unfold p; rw [div_le_iff₀ hxp]; linarith
  have he : p*x = y := div_mul_cancel₀ _ hxp.ne'
  have hm : p/x ≤ 7/20-p := by rw [div_le_iff₀ hxp, sub_mul, he]; linarith
  have hz' : p^2-p/x ≤ z := by
    unfold p
    field_simp
    linarith
  have h' : 2*y/(x-y) ≤ 40*p/13 := by
    rw [div_le_iff₀ hxy]
    nlinarith [mul_le_mul_of_nonneg_left hp' (show 0 ≤ y by linarith)]
  linarith [sq_nonneg (p-7/20)]

theorem many (hr : 1 ≤ r) (hn : 20*r ≤ 7*n) :
    n.choose r ≤ 25*(common n r).card := by
  have hp : 0 < (n.choose r:ℝ) := by exact_mod_cast Nat.choose_pos (show r ≤ n by omega)
  have hn' : 20*(r:ℝ) ≤ 7*n := by exact_mod_cast hn
  have hr' : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have he : (n.choose r:ℝ) * r = (n.choose (r-1):ℝ) * (n+1-r) := by
    have h := Nat.choose_succ_right_eq n (r-1)
    rw [Nat.sub_add_cancel hr, show n-(r-1) = n+1-r by omega] at h
    rw [← Nat.cast_add_one, ← Nat.cast_sub (show r ≤ n+1 by omega)]
    exact_mod_cast h
  have hz : (n.choose r:ℝ)*r*(r-1:ℝ) ≤ overlap n r * ((n:ℝ)+1)^2 := by
    rw [← Nat.cast_one (R := ℝ), ← Nat.cast_sub hr]
    exact_mod_cast overlap_bound hr hn
  have hpre : (n.choose r:ℝ) + overlap n r ≤ (common n r).card + 2*(n.choose (r-1):ℝ) := by
    exact_mod_cast prelim hr hn
  have hh : 1/25 ≤ ((common n r).card:ℝ) / n.choose r := by
    apply fraction_bound (x := (n:ℝ)+1) (y := (r:ℝ)) (z := (overlap n r:ℝ)/n.choose r)
      (by simp) (by linarith) hr'
    · field_simp
      linarith
    · have hv : 2*(r:ℝ)/((n:ℝ)+1-r) = 2*n.choose (r-1)/(n.choose r:ℝ) := by
        have hh : 0 < (n:ℝ)+1-r := by linarith
        field_simp
        linarith
      rw [hv]
      field_simp
      linarith
  rw [le_div_iff₀ hp] at hh
  exact_mod_cast show (n.choose r:ℝ) ≤ 25*(common n r).card by linarith

theorem normalized {k : Finset (Fin n) → ℤ} {s : Finset (Fin n)} (h : s ∈ pivots r k) :
    ∃ x : Harmonic n r, x.val s = 1 ∧ ∀ t, x.val t ≠ 0 → k s ≤ k t := by
  obtain ⟨x,hx,hk⟩ := mem_pivots.mp h
  refine ⟨(x.val s)⁻¹ • x, ?_, ?_⟩
  · simp [hx]
  · intro t ht
    apply hk
    intro he
    exact ht (by simp [he])

theorem diagonal_form (x y z : Harmonic n r) :
    F n r 0 x y z = ∑ s ∈ univ.powersetCard r, x.val s * y.val s * z.val s := by
  simp [F]

theorem triangular (hn : 20*r ≤ 7*n) :
    ∃ (k : ℕ) (f : Fin k → ℤ) (X Y : Fin k → Harmonic n r),
      n.choose r ≤ 25*k ∧ Function.Injective f ∧
      (∀ i, F n r 0 (X i) (Y i) (X i) = 1) ∧
      ∀ i j l, F n r 0 (X i) (Y j) (X l) ≠ 0 → f i ≤ f j ∧ f l ≤ f j := by
  classical
  rcases r.eq_zero_or_pos with rfl | hr
  · refine ⟨1,fun _ => 0,fun _ => Pools.vac n,fun _ => Pools.vac n,by simp,
      Function.injective_of_subsingleton _, ?_,by simp⟩
    intro i
    simp [diagonal_form,Pools.vac]
  let k := (common n r).card
  let e := (common n r).equivFin.symm
  let s : Fin k → Finset (Fin n) := fun i => (e i).val
  have hs (i : Fin k) : s i ∈ common n r := (e i).property
  choose X hX hX' using fun i => normalized (mem_inter.mp (hs i)).1
  choose Y hY hY' using fun i => normalized (mem_inter.mp (hs i)).2
  refine ⟨k,fun i => key (s i), X,Y, many hr hn, ?_, ?_, ?_⟩
  · exact fun _ _ h => e.injective (Subtype.ext (key_inj h))
  · intro i
    have hm : s i ∈ univ.powersetCard r := (mem_filter.mp (mem_inter.mp (hs i)).1).1
    rw [diagonal_form, sum_eq_single_of_mem (s i) hm]
    · simp [hX,hY]
    · intro t _ hne
      by_cases hx : (X i).val t = 0
      · simp [hx]
      by_cases hy : (Y i).val t = 0
      · simp [hy]
      have h := hY' i t hy
      simp only [Pi.neg_apply, neg_le_neg_iff] at h
      exact False.elim (hne (key_inj (le_antisymm h (hX' i t hx))))
  · intro i j l hh
    rw [diagonal_form] at hh
    obtain ⟨t,_,h⟩ := exists_ne_zero_of_sum_ne_zero hh
    have h₁ := hX' i t (by intro ht; simp [ht] at h)
    have h₂ := hY' j t (by intro ht; simp [ht] at h)
    have h₃ := hX' l t (by intro ht; simp [ht] at h)
    simp only [Pi.neg_apply, neg_le_neg_iff] at h₂
    exact ⟨h₁.trans h₂,h₃.trans h₂⟩

end SpechtRankSeparation.Pivot
