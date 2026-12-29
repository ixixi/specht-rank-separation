module
public import SpechtRankSeparation.BidirCut
public import SpechtRankSeparation.Operator

@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.BoundaryWork
open Split

def dSeed (s : Finset (Fin 3)) : ℂ :=
  if s.card = 1 ∧ 2 ∉ s then 1 else 0

lemma dSeed_support (s : Finset (Fin 3)) (he : s.card ≠ 1) : dSeed s = 0 := by
  simp [dSeed,he]

lemma dSeed_down : down dSeed = (2:ℂ) • (Pools.vac 3).val := by
  funext s
  by_cases hs : s = ∅
  · subst s
    simp [down,dSeed,Pools.vac,Fin.sum_univ_three]; norm_num
  rw [Pi.smul_apply, show (Pools.vac 3).val s = 0 by simp [Pools.vac,hs], smul_zero]
  apply sum_eq_zero
  intro i hi
  have h : (insert i s).card ≠ 1 := by
    rw [card_insert_of_notMem (mem_compl.mp hi)]
    have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
    omega
  exact dSeed_support _ h

variable {N n t : ℕ}

/-- First leg after the t/2 scaling. The equivalence has the old pool first. -/
def dLeg (σ : Fin N ≃ Fin n ⊕ Fin 3) (hn : n = 3*t) (ht : 1 ≤ t)
    (x : Harmonic n t) : Harmonic N (t+1) :=
  let y := Bidir.correct (Bidir.turn σ) dSeed_support
    (Bidir.full_down dSeed_support) x (by omega)
  ((t:ℂ)/2) • (⟨y.val, by rw [Nat.add_comm t 1]; exact y.property⟩ : Harmonic N (t+1))

/-- The algebraic last step of equation (23), with both sides in ℂ[X]. -/
lemma d_after_moments {t : ℕ} (ht : 1 ≤ t) (P K : Operator.P)
    (hk : 2*K = C (t:ℂ)*X*P - Operator.A * derivative P) :
    C ((t:ℂ)/2) * (2*X*P - C (4/(t:ℂ))*K) = Operator.letter true P := by
  change _ = Operator.A * derivative P
  have h : (t:ℂ) ≠ 0 := by exact_mod_cast (show t ≠ 0 by omega)
  have hc : C ((t:ℂ)/2) * C (4/(t:ℂ)) = (2 : Operator.P) := by
    rw [← map_mul, show (t:ℂ)/2*(4/(t:ℂ)) = 2 by field_simp; ring]
    exact map_ofNat _ _
  have hc' : C ((t:ℂ)/2) * 2 = (C (t:ℂ) : Operator.P) := by
    calc
      _ = C ((t:ℂ)/2) * C 2 := by rw [map_ofNat]
      _ = _ := by rw [← map_mul, div_mul_cancel₀ _ (by norm_num : (2:ℂ) ≠ 0)]
  calc
    _ = C ((t:ℂ)/2) * 2 * X * P - (C ((t:ℂ)/2) * C (4/(t:ℂ)))*K := by ring
    _ = _ := by rw [hc', hc, hk]; ring

end SpechtRankSeparation.BoundaryWork
