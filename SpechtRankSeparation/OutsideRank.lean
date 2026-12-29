module

public import SpechtRankSeparation.Outside

/-! Ranks on the independent coordinates up to density 17/50. -/
@[expose] public section
noncomputable section
open Module Finset

namespace SpechtRankSeparation.Outside

structure Data where
  N : ℕ
  t : ℕ
  J : ℕ
  c : ℕ → ℂ
  ht : 1 ≤ t
  hN : 50*t ≤ 17*N
  size : J < length N t
  top : c J ≠ 0

def Data.dim (a : Data) := d a.N a.t
theorem Data.hj (a : Data) : 2*a.J ≤ a.t := (length_iff.mp a.size).1

theorem Data.injective (a : Data) : ThreeInjective (T a.N a.t a.J a.c) := by
  apply threeInjective
  refine ⟨orbit_spanning _ _, nonzero a.size a.top,?_,?_⟩
  · intro g hg x y z
    unfold T
    exact sum_congr rfl (fun j _ => congrArg (a.c j * ·) (F_permutation j hg x y z))
  · intro x y z
    unfold T
    exact sum_congr rfl (fun j _ => congrArg (a.c j * ·) (F_cyclic j x y z))

variable {N t : ℕ}

theorem ratio_bound (ht : 1 ≤ t) (hn : 50*t ≤ 17*N) :
    16 * N.choose t ≤ 33 * d N t := by
  have h := Nat.choose_succ_right_eq N (t-1)
  rw [Nat.sub_add_cancel ht] at h
  have h' : 33 * N.choose (t-1) ≤ 17 * N.choose t := by
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [mul_assoc 17, h, mul_comm 17, mul_comm 33, mul_assoc _ _ 17, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  unfold d
  simp only [show t ≠ 0 by omega, ↓reduceIte]
  omega

theorem Data.pos (a : Data) : 0 < a.dim := by
  have := ratio_bound a.ht a.hN
  have := Nat.choose_pos (show a.t ≤ a.N by have := a.hN; omega)
  unfold dim
  omega

theorem flagSum_le (J : ℕ) (ht : 1 ≤ t) (hn : 50*t ≤ 17*N) :
    (flagSum N t J : ℝ) ≤ (33/16) * (d N t : ℝ) * ((N:ℝ) / t)^J := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  induction J with
  | zero => simpa [flagSum] using (show (N.choose t : ℝ) ≤ 33/16 * d N t by
      have : (16:ℝ) * N.choose t ≤ 33 * d N t := by exact_mod_cast ratio_bound ht hn
      linarith)
  | succ J ih =>
    have hlast : N.choose (t+J) ≤ flagSum N t J := by
      exact single_le_sum (f := fun i => N.choose (t+i)) (by intros; exact Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self J))
    have hnext : N.choose (t+J+1) * t ≤ flagSum N t J * (N-t) := by
      calc
        _ ≤ N.choose (t+J+1) * (t+J+1) := Nat.mul_le_mul_left _ (by omega)
        _ = _ := Nat.choose_succ_right_eq N (t+J)
        _ ≤ _ := Nat.mul_le_mul hlast (by omega)
    have hstep : flagSum N t (J+1) * t ≤ flagSum N t J * N := by
      have heq : flagSum N t (J+1) = flagSum N t J + N.choose (t+J+1) := by
        simp [flagSum, sum_range_succ, Nat.add_assoc]
      rw [heq, add_mul]
      rw [Nat.mul_sub_left_distrib] at hnext
      have hle := Nat.mul_le_mul_left (flagSum N t J) (show t ≤ N by omega)
      omega
    calc
      _ ≤ (flagSum N t J : ℝ) * (N / (t:ℝ)) := by
        rw [← mul_div_assoc, le_div_iff₀ ht']
        exact_mod_cast hstep
      _ ≤ _ := by
        rw [pow_succ, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right ih (by positivity)

variable (e : Data)

abbrev Data.space (a : Data) := ↥(Harmonic a.N a.t)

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

theorem rank_bounds (a : Data) :
    ThreeInjective (T a.N a.t a.J a.c) ∧
    (a.dim:ℝ) ≤ arank a ∧ arank a ≤ rank a ∧ rank a ≤ symRank a ∧
    symRank a ≤ 33/16 * (a.dim:ℝ) * ((a.N:ℝ)/a.t)^a.J := by
  have hi := a.injective
  have hcube : Cubes a (flagSum a.N a.t a.J) := cube_expansion (Bernoulli.triangle_all a.N a.t) a.hj a.c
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

end SpechtRankSeparation.Outside
