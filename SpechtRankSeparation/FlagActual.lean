module

public import SpechtRankSeparation.ActiveCenter
public import SpechtRankSeparation.ActiveTriple

/-! Nonzero coefficients, cyclic symmetry and permutation invariance.
Only orbit generation is needed from the irreducibility theorem. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation
open Pools Split

variable {N t J : ℕ}

def threeVector : Harmonic 3 1 :=
  ⟨fun s => if s.card = 1 then (if 2 ∈ s then -2 else 1) else 0,by
    constructor
    · intro s hs
      simp [hs]
    · funext s
      by_cases hs : s = ∅
      · subst s
        simp [down, Fin.sum_univ_three]
        norm_num
      apply sum_eq_zero
      intro i hi
      have h : (insert i s).card ≠ 1 := by
        rw [card_insert_of_notMem (mem_compl.mp hi)]
        have := card_pos.mpr (nonempty_iff_ne_empty.mpr hs)
        omega
      simp [h]⟩

theorem three_eval : F 3 1 0 threeVector threeVector threeVector = -6 := by
  simp [F,powersetCard_one, sum_map, Fin.sum_univ_three, threeVector]
  norm_num

theorem diagonal_nonzero (h : 3*t ≤ N) :
    ∃ x : Harmonic N t, F N t 0 x x x ≠ 0 := by
  induction t generalizing N with
  | zero =>
    refine ⟨vac N,?_⟩
    simp [F,vac]
  | succ k ih =>
    obtain ⟨x,hx⟩ := ih (N := N-3) (by omega)
    let e := (finCongr (by omega : N = 3+(N-3))).trans finSumFinEquiv.symm
    refine ⟨join e (by omega : k+1 = 1+k) threeVector x,?_⟩
    rw [join_F]
    simp [three_eval,hx]

theorem T_nonzero {c : ℕ → ℂ} (hn : 3*t ≤ N) (hj : 2*J ≤ t) (hc : c J ≠ 0) :
    T N t J c ≠ 0 := by
  obtain ⟨x,y,z,h⟩ := Active.padding J
  obtain ⟨u,hu⟩ := diagonal_nonzero (show 3*(t-2*J) ≤ N-6*J by omega)
  let e := (finCongr (by omega : N = 6*J+(N-6*J))).trans finSumFinEquiv.symm
  have hT := join_T e (by omega : t = 2*J+(t-2*J)) x y z u u u c (J := J)
    (fun i hi => by simp [h,hi.ne])
  intro he
  simp [he,h,hc,hu] at hT

theorem F_cyclic (j : ℕ) (x y z : Harmonic N t) :
    F N t j x y z = F N t j y z x := by
  classical
  rw [F_as_sum,F_as_sum]
  apply Fintype.sum_equiv (rotate N)
  rintro ⟨Z,A,B,C⟩
  change (if A.card = j then raw x.val y.val z.val (Z,A,B,C) else 0) =
    if B.card = j then raw y.val z.val x.val (rotate N (Z,A,B,C)) else 0
  rw [raw_rotate]
  by_cases hv : raw x.val y.val z.val (Z,A,B,C) = 0
  · simp [hv]
  have hv' : term x y z (Z,A,B,C) ≠ 0 := hv
  unfold term at hv'
  split at hv'
  · rename_i hg
    rw [(value_degree x y z Z A B C hg hv').2.1]
  · exact False.elim (hv' rfl)

theorem F_permutation (j : ℕ) {g : Harmonic N t ≃ₗ[ℂ] Harmonic N t}
    (hg : Permutes g) (x y z : Harmonic N t) :
    F N t j (g x) (g y) (g z) = F N t j x y z := by
  classical
  obtain ⟨σ,hσ⟩ := hg
  let e := σ.finsetCongr
  let eqv := Equiv.prodCongr e (Equiv.prodCongr e (Equiv.prodCongr e e))
  rw [F_as_sum,F_as_sum]
  symm
  apply Fintype.sum_equiv eqv
  rintro ⟨Z,A,B,C⟩
  simp only [eqv,e,Equiv.prodCongr_apply,Prod.map, Equiv.finsetCongr_apply,index,card_map,
    term,good,value,← map_union,disjoint_map,hσ]
  congr! 4
  exact congrArg (fun d => @ite ℂ (Disjoint Z A ∧ Disjoint (Z ∪ A) B ∧ Disjoint (Z ∪ A ∪ B) C) d) (Subsingleton.elim _ _)

def OrbitSpanning (N t : ℕ) : Prop :=
  ∀ x : Harmonic N t, x ≠ 0 →
    Submodule.span ℂ {y | ∃ g : Harmonic N t ≃ₗ[ℂ] Harmonic N t, Permutes g ∧ g x = y} = ⊤

theorem flagInput_of_orbit {c : ℕ → ℂ} (hn : 3*t ≤ N) (hj : 2*J ≤ t)
    (hc : c J ≠ 0) (ho : OrbitSpanning N t) : FlagInput N t J c where
  irreducible := ho
  nonzero := T_nonzero hn hj hc
  invariant g hg x y z := by
    unfold T
    exact sum_congr rfl (fun j _ => congrArg (c j * ·) (F_permutation j hg x y z))
  cyclic x y z := by
    unfold T
    exact sum_congr rfl (fun j _ => congrArg (c j * ·) (F_cyclic j x y z))

end SpechtRankSeparation
