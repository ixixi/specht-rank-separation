module

public import SpechtRankSeparation.Outside
public import SpechtRankSeparation.BidirCorrection

/-! A common set of pivots at density up to 4/9. Use separate reserves
of ten points, so the correction terms do not meet on the diagonal. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation.Outside
open Cube Pools Split Pivot
variable {n r m N : ℕ}

def central (n r : ℕ) : Submodule ℂ (Input n) :=
  coord (univ.powersetCard r) ⊓ LinearMap.ker (lower ^ 11)

theorem supports (x : central n r) : ∀ s, s.card ≠ r → x.val s = 0 :=
  fun s hs => x.property.1 s (by simp [hs])

theorem short (x : central n r) : down^[11] x.val = 0 := by
  have h : (lower^11) x.val = 0 := x.property.2
  rw [Module.End.pow_apply] at h
  exact h

open scoped Classical in
def pts (r : ℕ) (k : Finset (Fin n) → ℤ) :=
  (univ.powersetCard r).filter (fun s => ∃ x : central n r,
    x.val s ≠ 0 ∧ ∀ u, x.val u ≠ 0 → k s ≤ k u)

theorem count (k : Finset (Fin n) → ℤ) :
    n.choose r ≤ (pts r k).card + n.choose (r-11) := by
  classical
  let A := (univ : Finset (Fin n)).powersetCard r
  let B := (univ : Finset (Fin n)).powersetCard (r-11)
  let L : Input n →ₗ[ℂ] Input n := lower ^ 11
  let eval : coord A →ₗ[ℂ] (pts r k → ℂ) × (B → ℂ) := {
    toFun x := (fun i => x.val i.val, fun s => L x.val s.val)
    map_add' x y := by simp [L]; exact ⟨rfl,rfl⟩
    map_smul' a x := by simp [L]; exact ⟨rfl,rfl⟩ }
  have hinj : Function.Injective eval := by
    apply LinearMap.ker_eq_bot.mp
    rw [Submodule.eq_bot_iff]
    intro x hx
    change eval x = 0 at hx
    have hl : L x.val = 0 := by
      funext s
      by_cases h : s.card + 11 = r
      · have hb : s ∈ B := mem_powersetCard.mpr ⟨subset_univ _,by omega⟩
        exact congrFun (congrArg Prod.snd hx) ⟨s,hb⟩
      have hl : L x.val = down^[11] x.val := Module.End.pow_apply _ _ _
      rw [hl]
      exact Active.lower_support (r := r) (fun u hu => x.property u (by simp [A,hu])) _ s h
    let y : central n r := ⟨x.val,x.property,hl⟩
    apply Subtype.ext
    funext s
    change x.val s = 0
    by_contra hs
    obtain ⟨t,ht,hmin⟩ := (univ.filter fun t => x.val t ≠ 0).exists_min_image k
      ⟨s, mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    have hne := (mem_filter.mp ht).2
    have h : t ∈ pts r k := mem_filter.mpr ⟨by_contra fun he => hne (x.property t he),
      y,hne,fun i hi => hmin i (mem_filter.mpr ⟨mem_univ _, hi⟩)⟩
    exact hne (congrFun (congrArg Prod.fst hx) ⟨t,h⟩)
  simpa [coord_dim,A,B,Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj

def both (n r : ℕ) := pts r (@key n) ∩ pts r (-@key n)

theorem ratio (hr : 1 ≤ r) (hn : 20*r ≤ 9*n) :
    11 * n.choose (r-1) ≤ 9 * n.choose r := by
  have h := Nat.choose_succ_right_eq n (r-1)
  rw [Nat.sub_add_cancel hr] at h
  apply Nat.le_of_mul_le_mul_right _ hr
  rw [mul_assoc 9,h,mul_comm 9,mul_comm 11,mul_assoc,mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

theorem shift (hr : 11 ≤ r) (hn : 20*r ≤ 9*n) :
    4 * n.choose (r-11) ≤ n.choose r := by
  have hh (i : ℕ) (hi : i ≤ 11) : 11^i * n.choose (r-i) ≤ 9^i * n.choose r := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ,pow_succ, mul_assoc,mul_assoc,← Nat.sub_sub]
      calc
        _ ≤ 11^i * (9 * n.choose (r-i)) :=
          Nat.mul_le_mul_left _ (ratio (by omega) (by omega))
        _ = 9 * (11^i * n.choose (r-i)) := by ring
        _ ≤ 9 * (9^i * n.choose r) := Nat.mul_le_mul_left _ (ih (by omega))
        _ = _ := by ring
  have := hh 11 le_rfl
  norm_num at this
  omega

theorem large (hr : 11 ≤ r) (hn : 20*r ≤ 9*n) :
    n.choose r ≤ 2*(both n r).card := by
  classical
  have h := card_union_add_card_inter (pts r (@key n)) (pts r (-@key n))
  have hu : (pts r (@key n) ∪ pts r (-@key n)).card ≤ n.choose r := by
    simpa using card_le_card (union_subset
      (filter_subset _ ((univ : Finset (Fin n)).powersetCard r)) (filter_subset _ _)
        : pts r (@key n) ∪ pts r (-@key n) ⊆ _)
  have := count (r := r) (@key n)
  have := count (r := r) (-@key n)
  have := shift hr hn
  unfold both
  omega


variable (e : Fin N ≃ Fin n ⊕ Fin m)

def emptyExt (x : Input n) := prod e x (vac m).val

theorem empty_support {x : Input n} (hx : ∀ s, s.card ≠ r → x s = 0) :
    ∀ s, s.card ≠ r → emptyExt e x s = 0 := by
  intro s hs
  have := split_card e s
  simp only [emptyExt,prod,combine,vac]
  split
  · rename_i h
    rw [h,card_empty] at this
    rw [hx _ (by omega), zero_mul]
  · rw [mul_zero]

theorem empty_down (x : Input n) (j : ℕ) :
    down^[j] (emptyExt e x) = emptyExt e (down^[j] x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply' down j x,ih]
    funext S
    rw [emptyExt,prod,down_combine, Active.jointDown]
    simp only [down, ← sum_mul, ← mul_sum]
    change down _ _ * _ + _ * down (vac m).val _ = _
    rw [(vac m).property.2,Pi.zero_apply,mul_zero,add_zero]
    rfl

def diag (r : ℕ) (x y z : Input n) :=
  ∑ s ∈ univ.powersetCard r, x s * y s * z s

theorem transfer (x y z : Input n) (a b c : Input N)
    (ha : ∀ s, (split e s).1.card = r → a s = emptyExt e x s)
    (hb : ∀ s, (split e s).1.card = r → b s = emptyExt e y s)
    (hc : ∀ s, (split e s).1.card = r → c s = emptyExt e z s)
    (hv : a = emptyExt e x ∨ b = emptyExt e y)
    (hx : ∀ s, s.card ≠ r → x s = 0) (hy : ∀ s, s.card ≠ r → y s = 0) :
    diag r a b c = diag r x y z := by
  unfold diag
  symm
  let f : Finset (Fin n) → Finset (Fin N) := fun s => (split e).symm (s,∅)
  have hi : Function.Injective f := fun _ _ h => congrArg Prod.fst ((split e).symm.injective h)
  have hsub : (univ.powersetCard r).image f ⊆ univ.powersetCard r := by
    apply image_subset_iff.mpr
    intro s hs
    have := split_card e (f s)
    simp [f] at this
    exact mem_powersetCard.mpr ⟨subset_univ _,this.symm.trans (mem_powersetCard.mp hs).2⟩
  symm
  trans ∑ s ∈ (univ.powersetCard r).image f, a s * b s * c s
  · symm
    apply sum_subset hsub
    intro s hs hh
    by_cases he : (split e s).1.card = r
    · have h := split_card e s
      have h₀ := (mem_powersetCard.mp hs).2
      have hz := card_eq_zero.mp (by omega : (split e s).2.card = 0)
      have hm : (split e s).1 ∈ univ.powersetCard r :=
        mem_powersetCard.mpr ⟨subset_univ _,he⟩
      exact False.elim (hh (mem_image.mpr ⟨_,hm,by simp [f,← hz]⟩))
    rcases hv with rfl|rfl
    · simp [emptyExt,prod,combine,hx _ he]
    · simp [emptyExt,prod,combine,hy _ he]
  · rw [sum_image hi.injOn]
    apply sum_congr rfl
    intro s hs
    have hm : (split e (f s)).1.card = r := by simpa [f] using (mem_powersetCard.mp hs).2
    rw [ha _ hm,hb _ hm,hc _ hm]
    simp [emptyExt,prod,combine,vac,f]

variable {e}
def liftL (e : Fin N ≃ Fin (n+10) ⊕ Fin 10) (x : central n r) : Harmonic N r :=
  join e rfl (Bidir.correct finSumFinEquiv.symm (supports x) (short x) (vac 10) (by decide)) (vac 10)

theorem down_empty (x : central n r) :
    down^[11] (emptyExt (N := n+10) (m := 10) finSumFinEquiv.symm x.val) = 0 := by
  rw [empty_down,short]
  funext s
  simp [emptyExt,prod,combine]

def liftR (e : Fin N ≃ Fin (n+10) ⊕ Fin 10) (x : central n r) : Harmonic N r :=
  Bidir.correct e (empty_support _ (supports x)) (down_empty x) (vac 10) (by decide)

theorem diagonal_eq (e : Fin N ≃ Fin (n+10) ⊕ Fin 10) (x y z : central n r) :
    F N r 0 (liftL e x) (liftR e y) (liftL e z) = diag r x.val y.val z.val := by
  let E : Fin (n+10) ≃ Fin n ⊕ Fin 10 := finSumFinEquiv.symm
  let f (a : central n r) := Bidir.correct E (supports a) (short a) (vac 10) (by decide)
  rw [diagonal_form]
  apply Eq.trans (transfer (r := r) e (f x).val (emptyExt E y.val) (f z).val _ _ _
    (fun _ _ => rfl) (Bidir.correct_base e _ (down_empty y) (vac 10) (by decide))
    (fun _ _ => rfl) (Or.inl rfl) (f x).property.1 (empty_support E (supports y)))
  apply transfer E x.val y.val z.val _ _ _ _ (fun _ _ => rfl) _ (Or.inr rfl)
    (supports x) (supports y)
  · exact Bidir.correct_base E (supports x) (short x) (vac 10) (by decide)
  · exact Bidir.correct_base E (supports z) (short z) (vac 10) (by decide)
theorem unitPivot {k : Finset (Fin n) → ℤ} {s : Finset (Fin n)} (h : s ∈ pts r k) :
    ∃ x : central n r, x.val s = 1 ∧ ∀ t, x.val t ≠ 0 → k s ≤ k t := by
  classical
  obtain ⟨x,hx,hk⟩ := (mem_filter.mp h).2
  refine ⟨(x.val s)⁻¹ • x, ?_, ?_⟩
  · simp [hx]
  · intro t ht
    apply hk
    intro he
    exact ht (by simp [he])


theorem central_diagonal (hr : 11 ≤ r) (hn : 20*r ≤ 9*n) (hN : N = n+20) :
    ∃ (k : ℕ) (f : Fin k → ℤ) (X Y : Fin k → Harmonic N r),
      n.choose r ≤ 2*k ∧ Function.Injective f ∧
      (∀ i, F N r 0 (X i) (Y i) (X i) = 1) ∧
      ∀ i j l, F N r 0 (X i) (Y j) (X l) ≠ 0 → f i ≤ f j ∧ f l ≤ f j := by
  classical
  let e₀ : Fin N ≃ Fin (n+10) ⊕ Fin 10 :=
    (finCongr (by omega : N = n+10+10)).trans finSumFinEquiv.symm
  let k := (both n r).card
  let e := (both n r).equivFin.symm
  let s : Fin k → Finset (Fin n) := fun i => (e i).val
  have hs (i : Fin k) : s i ∈ both n r := (e i).property
  choose X hX hX' using fun i => unitPivot (mem_inter.mp (hs i)).1
  choose Y hY hY' using fun i => unitPivot (mem_inter.mp (hs i)).2
  refine ⟨k,fun i => key (s i), liftL e₀ ∘ X,liftR e₀ ∘ Y, large hr hn, ?_, ?_, ?_⟩
  · exact fun _ _ h => e.injective (Subtype.ext (key_inj h))
  · intro i
    have hm : s i ∈ univ.powersetCard r := (mem_filter.mp (mem_inter.mp (hs i)).1).1
    simp only [Function.comp_apply,diagonal_eq,diag]
    rw [ sum_eq_single_of_mem (s i) hm]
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
    simp only [Function.comp_apply,diagonal_eq,diag] at hh
    obtain ⟨t,_,h⟩ := exists_ne_zero_of_sum_ne_zero hh
    have h₁ := hX' i t (by intro ht; simp [ht] at h)
    have h₂ := hY' j t (by intro ht; simp [ht] at h)
    have h₃ := hX' l t (by intro ht; simp [ht] at h)
    simp only [Pi.neg_apply, neg_le_neg_iff] at h₂
    exact ⟨h₁.trans h₂,h₃.trans h₂⟩


theorem strip (hn : 2*r ≤ n) (k : ℕ) :
    (n+k).choose r ≤ 2^k * n.choose r := by
  induction k with
  | zero => simp
  | succ k ih =>
    rcases r with _|r
    · simpa using show 1 ≤ 2^(k+1) from Nat.one_le_pow _ _ (by decide)
    rw [← Nat.add_assoc,Nat.choose_succ_succ,pow_succ,mul_comm _ 2,mul_assoc]
    have := Nat.choose_le_succ_of_lt_half_left (n := n+k) (r := r) (by omega)
    rw [Nat.succ_eq_add_one]
    omega

set_option exponentiation.threshold 1850 in
theorem triangular (hn : 9*r ≤ 4*n) :
    ∃ (k : ℕ) (f : Fin k → ℤ) (X Y : Fin k → Harmonic n r),
      n.choose r ≤ 2^1800*k ∧ Function.Injective f ∧
      (∀ i, F n r 0 (X i) (Y i) (X i) = 1) ∧
      ∀ i j l, F n r 0 (X i) (Y j) (X l) ≠ 0 → f i ≤ f j ∧ f l ≤ f j := by
  by_cases h : 20*r ≤ 7*n
  · obtain ⟨k,f,X,Y,hk,hh⟩ := Pivot.triangular h
    exact ⟨k,f,X,Y,hk.trans (Nat.mul_le_mul_right _ ((show 25 ≤ 2^5 by decide).trans (Nat.pow_le_pow_right (by decide) (by decide)))),hh⟩
  by_cases h' : n < 1800
  · obtain ⟨x,hx⟩ := diagonal (show 2*r ≤ n by omega) (by omega)
    let y := (F n r 0 x x x)⁻¹ • x
    refine ⟨1,fun _ => 0,fun _ => x,fun _ => y,?_, Function.injective_of_subsingleton _,?_,by simp⟩
    · rw [mul_one]
      exact (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by decide) h'.le)
    intro i
    rw [F_cyclic]
    have he := F_first 0 (F n r 0 x x x)⁻¹ x 0 x x
    simp only [add_zero] at he
    simpa [y,F_first,hx,show F n r 0 0 x x = 0 by simp [F]] using he
  obtain ⟨k,f,X,Y,hk,hh⟩ := central_diagonal (N := n) (n := n-20)
    (show 11 ≤ r by omega) (by omega) (by omega)
  refine ⟨k,f,X,Y,?_,hh⟩
  have hs := strip (show 2*r ≤ n-20 by omega) 20
  rw [Nat.sub_add_cancel (by omega)] at hs
  apply hs.trans
  apply (Nat.mul_le_mul_left _ hk).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ ((show 2^20*2 ≤ 2^21 by decide).trans
    (Nat.pow_le_pow_right (by decide) (show 21 ≤ 1800 by decide)))

end SpechtRankSeparation.Outside
