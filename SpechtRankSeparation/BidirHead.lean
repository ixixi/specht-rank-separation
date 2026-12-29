module

public import SpechtRankSeparation.BidirChain
public import SpechtRankSeparation.FlagActual

/-! Exact head and terminal gadgets. A head triple costs one unit
of suffix slack and contributes one unit of prefix slack. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Bidir
open Split Pools Cube Active

variable {n r m t : ℕ} {A B C : Type}

theorem total_sum {x y z : Input n} (hx : Hom (2*r) x) (hy : Hom r y) (hz : Hom r z) :
    total x y z =
      ∑ a ∈ univ.powersetCard r, ∑ b ∈ univ.powersetCard r,
        if Disjoint a b then x (a ∪ b) * y b * z a else 0 := by
  classical
  simp only [total,Fintype.sum_prod_type,sum_subsets,subset_univ,true_and]
  rw [sum_eq_single_of_mem ∅ (mem_univ _)]
  · apply sum_congr rfl
    intro a _
    rw [ite_sum_zero]
    apply sum_congr rfl
    intro b _
    rw [sum_eq_single_of_mem ∅ (mem_univ _)]
    · by_cases ha : a.card = r
      · by_cases hb : b.card = r
        · simp [raw,good,ha,hb]
        · simp [raw,hb,hy _ hb]
      · simp [raw,ha,hz _ ha]
    · intro c _ hc
      exact by_contra (fun h => hc (sender_only hx hy hz h).2.1)
  · intro o _ ho
    refine sum_eq_zero fun a _ => sum_eq_zero fun b _ => sum_eq_zero fun c _ => ?_
    exact by_contra (fun h => ho (sender_only hx hy hz h).1)

def headVec : Input 3 := fun s => up threeVector.val s / 12

theorem head_support : Hom (2*1) headVec := by
  intro s hs
  have hh : up threeVector.val s = 0 := raise_support threeVector.property.1 1 s hs
  simp [headVec,hh]

theorem head_down : down^[1+1] headVec = 0 := by
  have h : down headVec = fun s => threeVector.val s / 12 := by
    funext s
    have h := lower_raise (mem_harmonic.mpr threeVector.property)
      (by rw [Fintype.card_fin]; omega) 0 s
    norm_num at h
    simp only [headVec, down, ← sum_div]
    rw [show (∑ i ∈ sᶜ, up threeVector.val (insert i s)) = threeVector.val s from h]
  rw [Function.iterate_succ_apply, h]
  funext s
  simp only [Function.iterate_one,down,← sum_div]
  change down threeVector.val s / 12 = 0
  rw [threeVector.property.2]
  simp

theorem head_eval : total headVec threeVector.val threeVector.val = 1 := by
  rw [total_sum head_support threeVector.property.1 threeVector.property.1]
  simp [powersetCard_one,sum_map,Fin.sum_univ_three,headVec,up,threeVector,
    Finset.union_singleton]
  norm_num
  have he (s : Finset (Fin 3)) (hs : s.card = 2) : (s.filter (fun i => (s.erase i).card = 1)).card = 2 := by
    rw [filter_true_of_mem (fun i hi => by rw [card_erase_of_mem hi,hs]),hs]
  rw [he _ (by decide), he _ (by decide)]
  norm_num

theorem head (A B C : Type) (H : ℕ) :
    Chain (3*H) H H (fun (_ : A) (_ : B) (_ : C) => 1) := by
  induction H with
  | zero => exact start _ _ _
  | succ H ih =>
    let e := (finCongr (by omega : 3*(H+1) = 3*H+3)).trans finSumFinEquiv.symm
    have hz : down^[0+1] threeVector.val = 0 := threeVector.property.2
    simpa only [head_eval,one_mul] using ih.extend e (fun _ => headVec) (fun _ => threeVector.val)
      (fun _ => threeVector.val) (fun _ => head_support) (fun _ => threeVector.property.1)
      (fun _ => threeVector.property.1) (fun _ => head_down) (fun _ => hz) (fun _ => hz)
      (by omega) (show 1 ≤ H+1 by omega) (by omega)

theorem Chain.close {T : A → B → C → ℂ} (g : Chain m t r T) :
    ∃ X : A → Harmonic (m+r) (2*t), ∃ Y : B → Harmonic (m+r) t, ∃ Z : C → Harmonic (m+r) t,
      ∀ a b c, total (X a).val (Y b).val (Z c).val = T a b c := by
  obtain ⟨Y,Z,h⟩ := g
  let e : Fin (m+r) ≃ Fin m ⊕ Fin r := finSumFinEquiv.symm
  choose X _ hx using h e (s := 0) (vac r) (by omega)
  refine ⟨X,fun b => join e rfl (Y b) (vac r),fun c => join e rfl (Z c) (vac r),?_⟩
  intro a b c
  exact (hx a b c (vac r).property.1 (vac r).property.1).trans (by rw [empty_total,mul_one])

end SpechtRankSeparation.Bidir
