module

public import SpechtRankSeparation.FlagActual

/-! Orbit spanning directly from the harmonic completion equations.
The sum over the stabilizer of a coordinate belongs to a subspace
of dimension at most one, distinguished by that coordinate. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation
namespace Orbit

open Finset Pools
variable {N t : ℕ}
abbrev Group (N : ℕ) := Equiv.Perm (Fin N)

theorem map_cancel (σ : Group N) (s : Finset (Fin N)) :
    (s.map σ.toEmbedding).map σ.symm.toEmbedding = s := by
  ext i
  simp [mem_map_equiv]

def move (σ : Group N) (x : Harmonic N t) : Harmonic N t :=
  ⟨fun s => x.val (s.map σ.toEmbedding), by
    constructor
    · intro s hs
      exact x.property.1 _ (by simpa)
    · funext s
      have h := congrFun x.property.2 (s.map σ.toEmbedding)
      change down x.val (s.map σ.toEmbedding) = 0 at h
      unfold down at h ⊢
      refine Eq.trans ?_ h
      apply sum_equiv σ
      · intro i
        simp
      intro i _
      simp only [map_insert,Equiv.toEmbedding_apply]⟩

def action (σ : Group N) : Harmonic N t ≃ₗ[ℂ] Harmonic N t where
  toFun := move σ
  invFun := move σ.symm
  left_inv x := by
    apply Subtype.ext
    funext s
    exact congrArg x.val (map_cancel σ.symm s)
  right_inv x := by
    apply Subtype.ext
    funext s
    simp only [move,map_cancel σ]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem permutes (σ : Group N) : Permutes (action (t := t) σ) := by
  refine ⟨σ.symm,?_⟩
  intro x s
  exact congrArg x.val (map_cancel σ.symm s)

def stab (a : Finset (Fin N)) : Finset (Group N) :=
  univ.filter fun σ => a.map σ.toEmbedding = a

def avg (a : Finset (Fin N)) (x : Harmonic N t) : Harmonic N t :=
  ∑ σ ∈ stab a, move σ x

def Fixed (a : Finset (Fin N)) (x : Harmonic N t) : Prop :=
  ∀ σ : Group N, a.map σ.toEmbedding = a →
    ∀ s, x.val (s.map σ.toEmbedding) = x.val s

theorem avg_ne {a : Finset (Fin N)} {x : Harmonic N t} (h : x.val a ≠ 0) :
    (avg a x).val a ≠ 0 := by
  have h₀ : 0 < (stab a).card := card_pos.mpr ⟨Equiv.refl _, by simp [stab]⟩
  simp only [avg, Submodule.coe_sum, sum_apply]
  have he : ∑ σ ∈ stab a, (move σ x).val a = ∑ _σ ∈ stab a, x.val a := by
    apply sum_congr rfl
    intro σ hσ
    exact congrArg x.val (mem_filter.mp hσ).2
  rw [he, sum_const, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr h₀.ne') h

theorem avg_fixed (a : Finset (Fin N)) (x : Harmonic N t) : Fixed a (avg a x) := by
  intro σ hσ s
  simp only [avg, Submodule.coe_sum, sum_apply]
  apply sum_equiv (Equiv.mulRight σ)
  · intro τ
    simp only [stab,mem_filter,mem_univ,true_and]
    change _ ↔ a.map (τ*σ).toEmbedding = a
    rw [show a.map (τ*σ).toEmbedding = (a.map σ.toEmbedding).map τ.toEmbedding by
      rw [map_map]; rfl,hσ]
  intro τ _
  simp only [move,map_map]
  rfl

theorem map_swap {a : Finset (Fin N)} {i j : Fin N} (hi : i ∉ a) (hj : j ∉ a) :
    a.map (Equiv.swap i j).toEmbedding = a := by
  apply eq_of_subset_of_card_le _ (by simp)
  intro b hb
  obtain ⟨u,hu,rfl⟩ := mem_map.mp hb
  have hui : u ≠ i := fun h => hi (h ▸ hu)
  have huj : u ≠ j := fun h => hj (h ▸ hu)
  simpa [Equiv.swap_apply_of_ne_of_ne hui huj]

theorem unique_fixed {a : Finset (Fin N)} (ha : a.card = t) (x : Harmonic N t)
    (h : Fixed a x) (hx : x.val a = 0) : x = 0 := by
  apply Subtype.ext
  funext s
  change x.val s = 0
  suffices aux : ∀ k : ℕ, ∀ u : Finset (Fin N), (u \ a).card = k → x.val u = 0 by
    exact aux _ s rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro u hu
    by_cases hu' : u.card = t
    · by_cases hua : u ⊆ a
      · exact (eq_of_subset_of_card_le hua (ha.trans hu'.symm).le).symm ▸ hx
      obtain ⟨i,hi,hia⟩ := not_subset.mp hua
      let v := u.erase i
      have hiv : i ∉ v := notMem_erase i u
      have hv : (v \ a).card < k := by
        rw [← hu]
        apply card_lt_card
        refine ⟨fun j hj => mem_sdiff.mpr ⟨erase_subset _ _ (mem_sdiff.mp hj).1,
          (mem_sdiff.mp hj).2⟩,?_⟩
        intro hyp
        exact hiv (mem_sdiff.mp (hyp (mem_sdiff.mpr ⟨hi,hia⟩))).1
      have hdown := congrFun x.property.2 v
      change ∑ j ∈ vᶜ, x.val (insert j v) = 0 at hdown
      have hsum : (∑ j ∈ vᶜ, x.val (insert j v)) =
          ∑ j ∈ vᶜ, if j ∉ a then x.val u else (0:ℂ) := by
        apply sum_congr rfl
        intro j hj
        split
        · rename_i hja
          have hs := h _ (map_swap hia hja) (insert i v)
          rw [map_insert, map_swap hiv (mem_compl.mp hj), Equiv.toEmbedding_apply,
            Equiv.swap_apply_left, show insert i v = u from insert_erase hi] at hs
          exact hs
        · rename_i hja
          rw [not_not] at hja
          exact ih _ (by rw [insert_sdiff_of_mem _ hja]; exact hv) _ rfl
      rw [hsum, ← sum_filter, sum_const, nsmul_eq_mul] at hdown
      have hn : 0 < (vᶜ.filter fun j => j ∉ a).card :=
        card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_compl.mpr hiv, hia⟩⟩
      exact (mul_eq_zero.mp hdown).resolve_left (Nat.cast_ne_zero.mpr hn.ne')
    · exact x.property.1 _ hu'

theorem proportional {a : Finset (Fin N)} (ha : a.card = t) {x y : Harmonic N t}
    (hx : Fixed a x) (hy : Fixed a y) (hne : x.val a ≠ 0) :
    ∃ c : ℂ, y = c • x := by
  let c := y.val a / x.val a
  refine ⟨c, sub_eq_zero.mp (unique_fixed ha (y - c • x) ?_ ?_)⟩
  · intro σ hσ s
    simp only [Submodule.coe_sub,Submodule.coe_smul,Pi.sub_apply,Pi.smul_apply,
      hx σ hσ, hy σ hσ]
  change y.val a - c * x.val a = 0
  exact sub_eq_zero.mpr (div_mul_cancel₀ _ hne).symm

theorem dot_move (x y : Harmonic N t) (σ τ : Group N) :
    pairingH N t (move σ y) (move τ x) = pairingH N t y (move (τ * σ.symm) x) := by
  change ∑ s : Finset (Fin N), y.val (s.map σ.toEmbedding) * x.val (s.map τ.toEmbedding) =
    ∑ s : Finset (Fin N), y.val s * x.val (s.map (τ * σ.symm).toEmbedding)
  apply Fintype.sum_equiv σ.finsetCongr
  intro s
  rw [Equiv.finsetCongr_apply]
  rw [show (s.map σ.toEmbedding).map (τ * σ.symm).toEmbedding =
    ((s.map σ.toEmbedding).map σ.symm.toEmbedding).map τ.toEmbedding by rw [map_map _ τ.toEmbedding]; rfl]
  rw [map_cancel]

theorem move_move (y : Harmonic N t) (σ τ : Group N) :
    move σ (move τ y) = move (τ * σ) y := by
  apply Subtype.ext
  funext s
  simp only [move,map_map]
  rfl

theorem positive {y : Harmonic N t} (h : pairingH N t y (bar y) = 0) : y = 0 := by
  change ∑ s, y.val s * starRingEnd ℂ (y.val s) = 0 at h
  have hz : ∑ s, Complex.normSq (y.val s) = 0 := by
    apply Complex.ofReal_eq_zero.mp
    simp only [Complex.mul_conj] at h
    change Complex.ofRealHom _ = 0
    rw [map_sum]
    exact h
  apply Subtype.ext
  funext s
  exact Complex.normSq_eq_zero.mp ((sum_eq_zero_iff_of_nonneg
    (fun s _ => Complex.normSq_nonneg (y.val s))).mp hz s (mem_univ _))

theorem coordinate {x : Harmonic N t} (h : x ≠ 0) :
    ∃ a, a.card = t ∧ x.val a ≠ 0 := by
  by_contra! hc
  apply h
  apply Subtype.ext
  funext a
  by_cases ha : a.card = t
  · exact hc a ha
  · exact x.property.1 a ha

end Orbit

open Orbit Pools Finset

theorem orbit_spanning (N t : ℕ) : OrbitSpanning N t := by
  intro x hx
  obtain ⟨a,ha,hxa⟩ := coordinate hx
  rw [← Submodule.dualAnnihilator_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf
  obtain ⟨y,rfl⟩ := pairingH_onto N t f
  have hp (σ : Orbit.Group N) : pairingH N t y (move σ x) = 0 :=
    (Submodule.mem_dualAnnihilator _).mp hf _
      (Submodule.subset_span ⟨action σ,permutes σ,rfl⟩)
  by_contra h
  have hy : y ≠ 0 := by
    intro hy
    rw [hy,map_zero] at h
    exact h rfl
  obtain ⟨b,hb,hyb⟩ := coordinate hy
  obtain ⟨τ,hτ⟩ := Equiv.Perm.exists_map_finset_eq a b (ha.trans hb.symm)
  let X := avg a x
  let Y := avg a (move τ y)
  have hY : Y.val a ≠ 0 := avg_ne (show y.val (a.map τ.toEmbedding) ≠ 0 by rwa [hτ])
  have hbar : Fixed a (bar Y) := by
    intro σ hσ s
    exact congrArg (starRingEnd ℂ) (avg_fixed a (move τ y) σ hσ s)
  obtain ⟨c,hc⟩ := proportional ha (avg_fixed a x) hbar (avg_ne hxa)
  have hzero : pairingH N t Y X = 0 := by
    unfold X Y avg
    rw [map_sum]
    refine sum_eq_zero fun σ _ => ?_
    rw [map_sum,LinearMap.sum_apply]
    refine sum_eq_zero fun ρ _ => ?_
    rw [move_move,dot_move]
    exact hp _
  have hyzero : Y = 0 := by
    apply Orbit.positive
    rw [hc,map_smul]
    exact (congrArg (c • ·) hzero).trans (smul_zero _)
  exact hY (by rw [hyzero]; rfl)

end SpechtRankSeparation
