module

public import SpechtRankSeparation.Block
public import SpechtRankSeparation.ActiveDim
public import SpechtRankSeparation.FlagBernoulli
public import SpechtRankSeparation.RankOrbit

/-! Tensor rank, its symmetric version and asymptotic rank.
A linear form on a tensor power is represented by its multilinear form
on pure inputs. Equality of tensors is tested on those inputs. -/
@[expose] public section
noncomputable section
open Module

namespace SpechtRankSeparation

variable (e : Entry)

abbrev Entry.space (a : Entry) := ↥(Harmonic a.N a.t)

def Decomposition (n : ℕ) : Prop :=
  ∃ x y z : Fin n → Dual ℂ e.space, ∀ a b c,
    T e.N e.t e.J e.c a b c = ∑ i, x i a * y i b * z i c

def Cubes (n : ℕ) : Prop :=
  ∃ x : Fin n → Dual ℂ e.space, ∀ a b c,
    T e.N e.t e.J e.c a b c = ∑ i, x i a * x i b * x i c

def PowerDecomposition (k n : ℕ) : Prop :=
  ∃ x y z : Fin n → MultilinearMap ℂ (fun _ : Fin k => e.space) ℂ, ∀ a b c : Fin k → e.space,
    (∏ j, T e.N e.t e.J e.c (a j) (b j) (c j)) = ∑ i, x i a * y i b * z i c

def rank : ℝ := ↑(sInf {n | Decomposition e n})
def symRank : ℝ := ↑(sInf {n | Cubes e n})

def powerCosts : Set ℝ :=
  {r | ∃ k n : ℕ, 0 < k ∧ PowerDecomposition e k n ∧ r = (n:ℝ)^(1/(k:ℝ))}

def arank : ℝ := sInf (powerCosts e)

theorem tensor_rows {ι β : Type} [Fintype ι] (f : ι → β → β → ℂ)
    (hf : LinearIndependent ℂ f) (k : ℕ) :
    LinearIndependent ℂ (fun i : Fin k → ι => fun b c : Fin k → β =>
      ∏ j, f (i j) (b j) (c j)) := by
  classical
  induction k with
  | zero =>
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have h := congrFun (congrFun hw Fin.elim0) Fin.elim0
    rw [Subsingleton.elim i default]
    simpa [Fintype.sum_unique] using h
  | succ k ih =>
    apply Fintype.linearIndependent_iff.mpr
    intro w hw i
    have h₁ (b c : Fin k → β) (a : ι) :
        ∑ t : Fin k → ι, w (Fin.cons a t) * ∏ j, f (t j) (b j) (c j) = 0 := by
      apply Fintype.linearIndependent_iff.mp hf (fun a =>
        ∑ t : Fin k → ι, w (Fin.cons a t) * ∏ j, f (t j) (b j) (c j)) _ a
      funext u v
      have h := congrFun (congrFun hw (Fin.cons u b)) (Fin.cons v c)
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at h ⊢
      rw [← (Fin.consEquiv (fun _ : Fin (k+1) => ι)).sum_comp,
        Fintype.sum_prod_type] at h
      refine Eq.trans ?_ h
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro t _
      simp only [Fin.consEquiv_apply]
      simp only [Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
      rw [mul_assoc, mul_comm _ (f x u v)]
      rfl
    have h₂ (a : ι) : ∀ t, w (Fin.cons a t) = 0 := by
      apply Fintype.linearIndependent_iff.mp ih (fun t => w (Fin.cons a t))
      funext b c
      simpa only [Finset.sum_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using h₁ b c a
    obtain ⟨⟨a,t⟩,rfl⟩ := (Fin.consEquiv (fun _ : Fin (k+1) => ι)).surjective i
    exact h₂ a t

theorem power_flattening (h : Function.Injective (T e.N e.t e.J e.c))
    {k n : ℕ} (hp : PowerDecomposition e k n) : e.dim ^ k ≤ n := by
  obtain ⟨x,y,z,hxyz⟩ := hp
  let B := finBasisOfFinrankEq ℂ e.space (n := e.dim)
    (finrank_harmonic e.ht (by have := e.hN; omega))
  let rows := firstLeg e.N e.t e.J e.c ∘ B
  have hrows : LinearIndependent ℂ rows :=
    B.linearIndependent.map' _ (LinearMap.ker_eq_bot.mpr h)
  let g : (Fin n → ℂ) →ₗ[ℂ] ((Fin k → e.space) → (Fin k → e.space) → ℂ) :=
    { toFun := fun a b c => ∑ i, a i * y i b * z i c
      map_add' := by
        intro u v
        funext b c
        simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
      map_smul' := by
        intro a u
        funext b c
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc, Finset.mul_sum] }
  let X := fun i : Fin k → Fin e.dim => fun a : Fin n => x a (B ∘ i)
  have hX : LinearIndependent ℂ X := by
    apply LinearIndependent.of_comp g
    have heq : g ∘ X =
        fun i : Fin k → Fin e.dim => fun b c : Fin k → e.space =>
          ∏ j, rows (i j) (b j) (c j) := by
      funext i b c
      exact (hxyz (B ∘ i) b c).symm
    rw [heq]
    exact tensor_rows rows hrows k
  simpa [Fintype.card_fun] using hX.fintype_card_le_finrank

theorem first_power {n : ℕ} (hd : Decomposition e n) : (n:ℝ) ∈ powerCosts e := by
  obtain ⟨x,y,z,h⟩ := hd
  let s := MultilinearMap.ofSubsingleton ℂ e.space ℂ (0 : Fin 1)
  refine ⟨1,n,by norm_num,⟨s ∘ x, s ∘ y, s ∘ z, ?_⟩,by simp⟩
  intro a b c
  rw [Fin.prod_univ_one]
  exact h (a 0) (b 0) (c 0)

theorem rank_bounds (a : Entry) :
    ThreeInjective (T a.N a.t a.J a.c) ∧
    (a.dim:ℝ) ≤ arank a ∧ arank a ≤ rank a ∧ rank a ≤ symRank a ∧
    symRank a ≤ 2 * (a.dim:ℝ) * ((a.N:ℝ)/a.t)^a.J := by
  have hi := threeInjective (flagInput_of_orbit a.hN a.hj a.top (orbit_spanning a.N a.t))
  have hcube : Cubes a (flagSum a.N a.t a.J) := cube_expansion (Bernoulli.triangle a.hN) a.hj a.c
  have hC : {n | Cubes a n}.Nonempty := ⟨_, hcube⟩
  have hD : sInf {n | Cubes a n} ∈ {n | Decomposition a n} := by
    obtain ⟨x,hx⟩ := Nat.sInf_mem hC
    exact ⟨x,x,x,hx⟩
  have hc : rank a ∈ powerCosts a := first_power a (Nat.sInf_mem ⟨_,hD⟩)
  refine ⟨hi,le_csInf ⟨_,hc⟩ ?_,csInf_le ?_ hc,?_,?_⟩
  · rintro _ ⟨k,n,hk,hp,rfl⟩
    have hkn : (a.dim:ℝ)^k ≤ n := by exact_mod_cast power_flattening a hi.1 hp
    have hk' : (k : ℝ) ≠ 0 := by positivity
    have hl := Real.rpow_le_rpow (by positivity) hkn (show 0 ≤ 1/(k:ℝ) by positivity)
    rw [← Real.rpow_natCast_mul (by positivity), mul_one_div_cancel hk', Real.rpow_one] at hl
    exact hl
  · refine ⟨0, ?_⟩
    rintro _ ⟨k,n,_,_,rfl⟩
    positivity
  · exact Nat.cast_le.mpr (Nat.sInf_le hD)
  · exact le_trans (Nat.cast_le.mpr (Nat.sInf_le (s := {n | Cubes a n}) (hcube)))
      (flagSum_le a.J a.ht a.hN)

end SpechtRankSeparation
