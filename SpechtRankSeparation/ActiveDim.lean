module

public import SpechtRankSeparation.Active
public import SpechtRankSeparation.FlagOps
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Annihilators of harmonic layers and the active-coordinate rank. -/
@[expose] public section
noncomputable section
open Finset Module

namespace SpechtRankSeparation
namespace Cube

variable {α : Type} [Fintype α] [DecidableEq α]

abbrev V (α : Type) := Finset α → ℂ

def lower : V α →ₗ[ℂ] V α where
  toFun := down
  map_add' x y := by funext s; simp [down, sum_add_distrib]
  map_smul' a x := by funext s; simp [down, mul_sum]

def raise : V α →ₗ[ℂ] V α where
  toFun := up
  map_add' x y := by funext s; simp [up, sum_add_distrib]
  map_smul' a x := by funext s; simp [up, mul_sum]

def dot (x : V α) : Dual ℂ (V α) where
  toFun y := ∑ s, x s * y s
  map_add' y z := by simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' a y := by simp [mul_sum, mul_left_comm a]

theorem dot_single (x : V α) (s : Finset α) (a : ℂ) :
    dot x (Pi.single s a) = x s * a := by
  change ∑ u, x u * (Pi.single s a : V α) u = _
  simp [Pi.single_apply]

theorem lower_single (s : Finset α) (a : ℂ) :
    lower (Pi.single s a) = ∑ i ∈ s, (Pi.single (s.erase i) a : V α) := by
  funext u
  change ∑ i ∈ uᶜ, (Pi.single s a : V α) (insert i u) = _
  rw [sum_apply]
  simp only [Pi.single_apply]
  have h₁ : uᶜ = univ.filter (fun i => i ∉ u) := by ext; simp
  have h₂ : s = univ.filter (fun i => i ∈ s) := by ext; simp
  rw [h₁, sum_filter]
  conv_rhs => lhs; rw [h₂]
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  have h : i ∉ u ∧ insert i u = s ↔ i ∈ s ∧ u = s.erase i := by
    constructor
    · rintro ⟨h,rfl⟩
      simp [erase_insert h]
    · rintro ⟨h,rfl⟩
      simp [insert_erase h]
  simp only [← ite_and, h]

theorem dual_lower (x : V α) : lower.dualMap (dot x) = dot (up x) := by
  apply LinearMap.pi_ext
  intro s a
  rw [LinearMap.dualMap_apply, lower_single, map_sum, dot_single, up, sum_mul]
  exact sum_congr rfl (fun i _ => dot_single x _ _)

def coord (A : Finset (Finset α)) : Submodule ℂ (V α) where
  carrier := {x | ∀ s, s ∉ A → x s = 0}
  zero_mem' := by simp
  add_mem' := by
    intro x y hx hy s hs
    simp [hx s hs, hy s hs]
  smul_mem' := by
    intro a x hx s hs
    simp [hx s hs]

def coordEquiv (A : Finset (Finset α)) : coord A ≃ₗ[ℂ] (A → ℂ) where
  toFun x i := x.val i.val
  invFun y := ⟨fun s => if h : s ∈ A then y ⟨s,h⟩ else 0, by
    intro s hs
    simp [hs]⟩
  left_inv x := by
    apply Subtype.ext
    funext s
    by_cases h : s ∈ A
    · simp [h]
    · simp [h, x.property s h]
  right_inv y := by funext i; simp [i.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Fintype α] in
theorem coord_dim (A : Finset (Finset α)) : finrank ℂ (coord A) = A.card := by
  rw [(coordEquiv A).finrank_eq, finrank_pi, Fintype.card_coe]

def clip (k : ℕ) : V α →ₗ[ℂ] V α where
  toFun x s := if s.card = k then x s else 0
  map_add' _ _ := by funext s; by_cases h : s.card = k <;> simp [h]
  map_smul' _ _ := by funext s; by_cases h : s.card = k <;> simp [h]

def harmonic (α : Type) [Fintype α] [DecidableEq α] (k : ℕ) : Submodule ℂ (V α) :=
  coord (univ.powersetCard k) ⊓ lower.ker

theorem mem_harmonic {k : ℕ} {x : V α} :
    x ∈ harmonic α k ↔ (∀ s, s.card ≠ k → x s = 0) ∧ down x = 0 := by
  change (∀ s, s ∉ univ.powersetCard k → x s = 0) ∧ down x = 0 ↔ _
  simp [mem_powersetCard]

theorem orthogonal {k : ℕ} (x : V α) (hx : ∀ s, s.card ≠ k+1 → x s = 0)
    (h : ∀ y ∈ harmonic α (k+1), dot x y = 0) :
    ∃ z : V α, (∀ s, s.card ≠ k → z s = 0) ∧ up z = x := by
  have hv : dot x ∈ (lower.comp (clip (k+1))).dualMap.range := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    intro y hy
    have hz : clip (k+1) y ∈ harmonic α (k+1) := by
      rw [mem_harmonic]
      exact ⟨fun s hs => by simp [clip, hs], hy⟩
    rw [← h _ hz]
    change ∑ s, x s * y s = ∑ s, x s * clip (k+1) y s
    apply sum_congr rfl
    intro s _
    by_cases hs : s.card = k+1
    · simp [clip,hs]
    · simp [hx s hs]
  obtain ⟨f,hf⟩ := hv
  let z : V α := clip k (fun s => f (Pi.single s 1))
  have hz : ∀ s, s.card ≠ k → z s = 0 := fun s hs => by simp [z,clip,hs]
  refine ⟨z,hz,?_⟩
  funext s
  by_cases hs : s.card = k+1
  · have hp : clip (k+1) (Pi.single s 1 : V α) = Pi.single s 1 := by
      funext u
      by_cases hu : u = s
      · simp [clip,hu,hs]
      · simp [clip,hu]
    have hval := LinearMap.congr_fun hf (Pi.single s 1)
    rw [LinearMap.dualMap_apply, LinearMap.comp_apply, hp, lower_single, map_sum, dot_single,
      mul_one] at hval
    rw [← hval]
    apply sum_congr rfl
    intro i hi
    simp [z,clip,card_erase_of_mem hi,hs]
  · rw [hx s hs]
    apply sum_eq_zero
    intro i hi
    exact hz _ (by have := card_pos.mpr ⟨i,hi⟩; rw [card_erase_of_mem hi]; omega)

/-- Pair active coordinate vectors against all harmonic vectors. -/
def pairing (A : Finset (Finset α)) (r : ℕ) :
    coord A →ₗ[ℂ] Dual ℂ (harmonic α r) where
  toFun x := (dot x.val).domRestrict (harmonic α r)
  map_add' _ _ := by apply LinearMap.ext; intro; simp [LinearMap.domRestrict_apply]; simp [dot, add_mul, sum_add_distrib]
  map_smul' _ _ := by apply LinearMap.ext; intro; simp [LinearMap.domRestrict_apply]; simp [dot, mul_assoc, mul_sum]

theorem pairing_rank {A B : Finset (Finset α)} {k : ℕ}
    (hk : 2*k < Fintype.card α)
    (hA : ∀ s ∈ A, s.card = k+1)
    (hB : ∀ s ∈ B, s.card = k)
    (hup : ∀ x ∈ coord B, up x ∈ coord A)
    (hback : ∀ z : V α, (∀ s, s.card ≠ k → z s = 0) → up z ∈ coord A → z ∈ coord B) :
    finrank ℂ (pairing A (k+1)).range = A.card - B.card := by
  let g : coord B →ₗ[ℂ] coord A :=
    (raise.comp (coord B).subtype).codRestrict (coord A) (fun z => hup _ z.property)
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro z hz
    have hzero : up z.val = 0 := congrArg Subtype.val (show g z = 0 from hz)
    apply Subtype.ext
    funext s
    change z.val s = 0
    by_cases hs : s ∈ B
    · have hu : 2*k < (univ : Finset α).card := by simpa
      exact up_injectiveOn z.val hu (by simp [hzero]) s (subset_univ _) (hB s hs)
    · exact z.property s hs
  have heq : (pairing A (k+1)).ker = g.range := by
    ext x
    constructor
    · intro hx
      have hx' : ∀ y ∈ harmonic α (k+1), dot x.val y = 0 :=
        fun y hy => LinearMap.congr_fun (show pairing A (k+1) x = 0 from hx) ⟨y,hy⟩
      obtain ⟨z,hz,h⟩ := orthogonal x.val (fun s hs => x.property s
        (fun h => hs (hA s h))) hx'
      exact ⟨⟨z,hback z hz (h.symm ▸ x.property)⟩, Subtype.ext h⟩
    · rintro ⟨z,rfl⟩
      change pairing A (k+1) (g z) = 0
      apply LinearMap.ext
      intro y
      change dot (up z.val) y.val = 0
      rw [← dual_lower, LinearMap.dualMap_apply,
        show lower y.val = 0 from (mem_harmonic.mp y.property).2, map_zero]
  have hdim := (pairing A (k+1)).finrank_range_add_finrank_ker
  rw [heq, LinearMap.finrank_range_of_inj hg, coord_dim, coord_dim] at hdim
  omega

omit [Fintype α] in
theorem up_layer {k : ℕ} (x : V α) (hx : ∀ s, s.card ≠ k → x s = 0) :
    ∀ s, s.card ≠ k+1 → up x s = 0 := by
  intro s hs
  apply sum_eq_zero
  intro i hi
  exact hx _ (by have := card_pos.mpr ⟨i,hi⟩; rw [card_erase_of_mem hi]; omega)

theorem pairing_rank_full {k : ℕ} (hk : 2*k < Fintype.card α) :
    finrank ℂ (pairing (univ.powersetCard (k+1) : Finset (Finset α)) (k+1)).range =
      d (Fintype.card α) (k+1) := by
  have hcoord (r : ℕ) (x : V α) :
      x ∈ coord (univ.powersetCard r) ↔ ∀ s, s.card ≠ r → x s = 0 := by
    change (∀ s, s ∉ univ.powersetCard r → x s = 0) ↔ _
    simp [mem_powersetCard]
  rw [pairing_rank (B := univ.powersetCard k) hk]
  · simp [card_powersetCard,d]
  · exact fun s hs => (mem_powersetCard.mp hs).2
  · exact fun s hs => (mem_powersetCard.mp hs).2
  · intro x hx
    exact (hcoord _ _).mpr (up_layer x ((hcoord _ _).mp hx))
  · exact fun z hz _ => (hcoord _ _).mpr hz

theorem pairing_onto (r : ℕ) :
    Function.Surjective (pairing (univ.powersetCard r : Finset (Finset α)) r) := by
  intro f
  obtain ⟨g,hg⟩ := f.exists_extend
  let x : V α := fun s => g (Pi.single s 1)
  have he : dot x = g := by
    apply LinearMap.pi_ext
    intro s a
    rw [dot_single]
    have ha : (Pi.single s a : V α) = a • (Pi.single s 1 : V α) := by
      rw [← Pi.single_smul]
      simp
    rw [ha, map_smul, smul_eq_mul, mul_comm]
  have hx : clip r x ∈ coord (univ.powersetCard r) := by
    intro s hs
    simp [mem_powersetCard] at hs
    simp [clip,hs]
  refine ⟨⟨_,hx⟩,?_⟩
  rw [← hg, ← he]
  apply LinearMap.ext
  intro y
  change ∑ s, clip r x s * y.val s = ∑ s, x s * y.val s
  apply sum_congr rfl
  intro s _
  by_cases h : s.card = r
  · simp [clip,h]
  · simp [(mem_harmonic.mp y.property).1 s h]

theorem harmonic_dim {k : ℕ} (hk : 2*k < Fintype.card α) :
    finrank ℂ (harmonic α (k+1)) = d (Fintype.card α) (k+1) := by
  have h := pairing_rank_full hk
  rw [LinearMap.range_eq_top.mpr (pairing_onto _), finrank_top, Subspace.dual_finrank_eq] at h
  exact h

end Cube

theorem finrank_harmonic {N t : ℕ} (ht : 1 ≤ t) (hN : 2*t ≤ N) :
    finrank ℂ (Harmonic N t) = d N t := by
  have he : Harmonic N t = Cube.harmonic (Fin N) t := by
    ext x
    rw [Cube.mem_harmonic]
    rfl
  cases t with
  | zero => omega
  | succ k =>
    rw [he, Cube.harmonic_dim (by rw [Fintype.card_fin]; omega), Fintype.card_fin]

namespace Active
open Cube

variable {b l : ℕ}

open scoped Classical in
def layers (b l r : ℕ) : Finset (Finset (Fin l × Fin b)) :=
  (univ.powersetCard r).filter Hits

theorem mem_layers {s : Finset (Fin l × Fin b)} {r : ℕ} :
    s ∈ layers b l r ↔ s.card = r ∧ Hits s := by
  classical
  simp [layers,mem_powersetCard]

theorem hit_mono {s u : Finset (Fin l × Fin b)} (hs : Hits s) (h : s ⊆ u) :
    Hits u := by
  intro i
  obtain ⟨j,hj⟩ := hs i
  exact ⟨j,h hj⟩

theorem misses_iff {s : Finset (Fin l × Fin b)} {i : Fin l} :
    (¬ ∃ j, (i,j) ∈ s) ↔ s ⊆ ({i} ×ˢ (univ : Finset (Fin b)))ᶜ := by
  constructor
  · intro h ⟨u,v⟩ huv
    simp only [mem_compl, mem_product, mem_singleton, mem_univ, and_true]
    intro hu
    exact h ⟨v, hu ▸ huv⟩
  · rintro hs ⟨j,hj⟩
    exact (mem_compl.mp (hs hj)) (by simp)

theorem active_back {k : ℕ} (hk : 2*(k+1) ≤ l*b - b)
    (z : V (Fin l × Fin b)) (hz : ∀ s, s.card ≠ k → z s = 0)
    (hu : up z ∈ coord (layers b l (k+1))) : z ∈ coord (layers b l k) := by
  intro s hs
  by_cases h : s.card = k
  · have hm : ¬ Hits s := fun hh => hs (mem_layers.mpr ⟨h,hh⟩)
    obtain ⟨i,hi⟩ := not_forall.mp hm
    let Ω : Finset (Fin l × Fin b) := ({i} ×ˢ (univ : Finset (Fin b)))ᶜ
    have hΩ : Ω.card = l*b - b := by simp [Ω,card_compl]
    apply up_injectiveOn (Ω := Ω) z (k := k) (by omega) _ s (misses_iff.mp hi) h
    intro u hu' _
    exact hu _ (fun hh => misses_iff.mpr hu' ((mem_layers.mp hh).2 i))
  · exact hz _ h

theorem active_rank {k : ℕ} (hk : 2*(k+1) ≤ l*b - b) :
    finrank ℂ (pairing (layers b l (k+1)) (k+1)).range = D b l (k+1) := by
  have hp : 2*k < Fintype.card (Fin l × Fin b) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    omega
  rw [pairing_rank (B := layers b l k) hp]
  · rfl
  · exact fun _ hs => (mem_layers.mp hs).1
  · exact fun _ hs => (mem_layers.mp hs).1
  · intro x hx s hs
    apply sum_eq_zero
    intro i hi
    apply hx
    intro he
    obtain ⟨hc,hit⟩ := mem_layers.mp he
    rw [card_erase_of_mem hi] at hc
    have := card_pos.mpr ⟨i,hi⟩
    exact hs (mem_layers.mpr ⟨by omega, hit_mono hit (erase_subset _ _)⟩)
  · exact active_back hk

end Active
end SpechtRankSeparation
