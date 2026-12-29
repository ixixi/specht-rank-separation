module
public import SpechtRankSeparation.BidirMinor

/-! Additive binary weights and reverse pivots of a truncated lowering kernel. -/
@[expose] public section
noncomputable section
open Finset Module
namespace SpechtRankSeparation.Order
open Cube Pools Bidir
variable {n r h : ℕ}

def weight (S : Finset (Fin n)) : ℤ := ∑ i ∈ S, 2^i.val

theorem weight_inj : Function.Injective (@weight n) := by
  suffices ∀ k : ℕ, ∀ S T : Finset (Fin n), (∀ i ∈ S, i.val < k) → (∀ i ∈ T, i.val < k) →
      weight S = weight T → S = T from fun S T => this n S T (fun i _ => i.isLt) (fun i _ => i.isLt)
  have bound (k : ℕ) (S : Finset (Fin n)) (h : ∀ i ∈ S, i.val < k) : weight S < 2^k := by
    have hsub : S.image Fin.val ⊆ range k := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (h j hj)
    have he : (∑ i ∈ range k, (2:ℤ)^i) + 1 = 2^k := by
      clear h hsub
      induction k with
      | zero => simp
      | succ k ih => rw [sum_range_succ,pow_succ]; linarith
    have hle := sum_le_sum_of_subset_of_nonneg (f := fun i => (2:ℤ)^i) hsub (by intros; positivity)
    rw [sum_image (Fin.val_injective.injOn)] at hle
    unfold weight
    omega
  intro k
  induction k with
  | zero =>
    intro S T h g _
    ext i
    have := h i
    have := g i
    grind
  | succ k ih =>
    intro S T h g he
    have both (U V : Finset (Fin n)) (he : weight U = weight V) (hv : ∀ i ∈ V, i.val < k+1)
        (i : Fin n) (hi : i.val = k) (hu : i ∈ U) : i ∈ V := by
      by_contra hh
      have hb := bound k V (by
        intro j hj
        have := hv j hj
        have hne : j ≠ i := by rintro rfl; contradiction
        have : j.val ≠ i.val := fun h => hne (Fin.ext h)
        omega)
      have hl : (2:ℤ)^i.val ≤ weight U := single_le_sum (f := fun j : Fin n => (2:ℤ)^j.val)
        (by intros; positivity) hu
      rw [hi,he] at hl
      omega
    by_cases he' : ∃ i : Fin n, i.val = k ∧ i ∈ S
    · obtain ⟨i,hi,hs⟩ := he'
      have ht := both S T he g i hi hs
      rw [← insert_erase hs,← insert_erase ht]
      congr 1
      apply ih
      · intro j hj
        have := h j (mem_erase.mp hj).2
        have : j.val ≠ i.val := fun he => (mem_erase.mp hj).1 (Fin.ext he)
        omega
      · intro j hj
        have := g j (mem_erase.mp hj).2
        have : j.val ≠ i.val := fun he => (mem_erase.mp hj).1 (Fin.ext he)
        omega
      · unfold weight at he ⊢
        exact add_left_cancel ((add_sum_erase _ _ hs).trans (he.trans (add_sum_erase _ _ ht).symm))
    apply ih _ _ _ _ he
    · intro i hi
      have := h i hi
      exact lt_of_le_of_ne (by omega) (fun hh => he' ⟨i,hh,hi⟩)
    · intro i hi
      have := g i hi
      exact lt_of_le_of_ne (by omega) (fun hh => he' ⟨i,hh,both T S he.symm h i hh hi⟩)

def shortSpace (n r h : ℕ) : Submodule ℂ (Input n) :=
  coord (univ.powersetCard r) ⊓ LinearMap.ker (lower ^ (h+1))

open scoped Classical in
def reversePts (n r h : ℕ) :=
  ((univ : Finset (Fin n)).powersetCard r).filter (fun S => ∃ x : shortSpace n r h,
    x.val S ≠ 0 ∧ ∀ U, x.val U ≠ 0 → weight U ≤ weight S)

theorem reverse_dim (n r h : ℕ) :
    n.choose r ≤ (reversePts n r h).card + (if h < r then n.choose (r-(h+1)) else 0) := by
  classical
  let A := (univ : Finset (Fin n)).powersetCard r
  let B := if h < r then (univ : Finset (Fin n)).powersetCard (r-(h+1)) else ∅
  let L : Input n →ₗ[ℂ] Input n := lower ^ (h+1)
  let eval : coord A →ₗ[ℂ] (reversePts n r h → ℂ) × (B → ℂ) := {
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
      by_cases hs : s.card + (h+1) = r
      · have hb : s ∈ B := by simp [B,show h < r by omega,show r-(h+1) = s.card by omega]
        exact congrFun (congrArg Prod.snd hx) ⟨s,hb⟩
      rw [show L x.val = down^[h+1] x.val from Module.End.pow_apply _ _ _]
      exact Active.lower_support (r := r) (fun u hu => x.property u (by simp [A,hu])) _ s hs
    let y : shortSpace n r h := ⟨x.val,x.property,hl⟩
    apply Subtype.ext
    funext s
    change x.val s = 0
    by_contra hs
    obtain ⟨t,ht,hmax⟩ := (univ.filter fun t => x.val t ≠ 0).exists_max_image weight
      ⟨s,mem_filter.mpr ⟨mem_univ _,hs⟩⟩
    have hne := (mem_filter.mp ht).2
    have hh : t ∈ reversePts n r h := mem_filter.mpr ⟨by_contra fun he => hne (x.property t he),
      y,hne,fun i hi => hmax i (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩
    exact hne (congrFun (congrArg Prod.fst hx) ⟨t,hh⟩)
  have hc : B.card = if h < r then n.choose (r-(h+1)) else 0 := by
    unfold B
    split <;> simp
  simpa [coord_dim,A,hc,Module.finrank_prod] using LinearMap.finrank_le_finrank_of_injective hinj

theorem reverse_bound (hn : 4*r ≤ n) (h : ℕ) :
    3^h*n.choose r ≤ 3^h*(reversePts n r h).card + n.choose r := by
  have ratio (i : ℕ) (hi : i ≤ r) : 3^i*n.choose (r-i) ≤ n.choose r := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hh := Nat.choose_succ_right_eq n (r-i-1)
      rw [Nat.sub_add_cancel (by omega)] at hh
      have hstep : 3 * n.choose (r-i-1) ≤ n.choose (r-i) := by
        apply Nat.le_of_mul_le_mul_right _ (show 0 < r-i by omega)
        rw [hh]
        nlinarith [Nat.mul_le_mul_left (n.choose (r-i-1)) (show 3*(r-i) ≤ n-(r-i-1) by omega)]
      rw [pow_succ,mul_assoc,← Nat.sub_sub]
      exact (Nat.mul_le_mul_left _ hstep).trans (ih (by omega))
  have hh := reverse_dim n r h
  split at hh
  · rename_i hr
    have h₀ := ratio (h+1) hr
    rw [pow_succ,mul_assoc,mul_left_comm] at h₀
    linarith [Nat.mul_le_mul_left (3^h) hh]
  · simp only [add_zero] at hh
    exact (Nat.mul_le_mul_left _ hh).trans (Nat.le_add_right _ _)

theorem sender_bound (hn : 4*r ≤ n) (hr : 1 ≤ r) :
    (n-4*r+1)*n.choose (2*r) ≤ (n+1)*(Pivot.pivots (2*r) (@weight n)).card := by
  have hp := Pivot.pivots_dim (2*r) (@weight n)
  rw [finrank_harmonic (by omega) (by omega), SpechtRankSeparation.d, ite_eq_right (by omega)] at hp
  have he := Nat.choose_succ_right_eq n (2*r-1)
  rw [Nat.sub_add_cancel (by omega),show n-(2*r-1) = n-2*r+1 by omega] at he
  have hh : n.choose (2*r) ≤ (Pivot.pivots (2*r) (@weight n)).card + n.choose (2*r-1) := by omega
  have heq : n-2*r+1 = (n-4*r+1)+2*r := by omega
  linarith [Nat.mul_le_mul_left (n-2*r+1) hh,congrArg (fun a => a*n.choose (2*r)) heq,
    Nat.mul_le_mul_right (Pivot.pivots (2*r) (@weight n)).card (show n-2*r+1 ≤ n+1 by omega)]

end SpechtRankSeparation.Order
