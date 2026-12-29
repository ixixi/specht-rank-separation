module

public import SpechtRankSeparation.VacantTrim

/-! A finite induced family, with no limiting argument in the selection. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Vacant

theorem roth_pos {d : ℕ} (hd : 0 < d) : 1 ≤ rothNumberNat d := by
  have h : ThreeAPFree (({0} : Finset ℕ) : Set ℕ) := by
    rw [threeAPFree_iff_eq_right]
    simp
  exact ThreeAPFree.le_rothNumberNat _ h (by simpa) (by simp)

theorem select_aux (p l : ℕ) (hp : 2*l ≤ p) (hl : p ≤ 3*l) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Layout p l P Q ∧
      p.choose (2*l) * rothNumberNat ((p-l).choose l) ≤ 1152*(p-l).choose l*P ∧
      p.choose l * rothNumberNat ((p-l).choose l) ≤ 576*(p-l).choose l*p.choose (2*l)*Q := by
  let d := (p-l).choose l
  let D := (2*l).choose l
  let q := 12*d
  let A := p.choose (2*l)
  let B := p.choose l
  have hd : 0 < d := Nat.choose_pos (by omega)
  have hD : 0 < D := Nat.choose_pos (by omega)
  have hA : 0 < A := Nat.choose_pos hp
  have hq : 0 < q := by unfold q; positivity
  let : NeZero q := ⟨hq.ne'⟩
  have hdD : d ≤ D := Nat.choose_le_choose _ (by omega)
  have heq : A*D = B*d := by
    unfold A D B d
    rw [Nat.choose_mul (show l ≤ 2*l by omega),show 2*l-l = l by omega]
  obtain ⟨S,hS,hfree⟩ := free_set (q := q) (d := d) (by unfold q; omega)
  obtain ⟨ω,hw⟩ := many (p := p) (l := l) (d := d) hfree rfl rfl rfl hD
  rw [hS] at hw
  let T := kept d D (live S l ω)
  change B*rothNumberNat d ≤ 288*d*T.card at hw
  let Q := T.card / (2*A) + 1
  let P := (hubs l Q T).card
  have ht : T ⊆ pairs p l := fun e h => (mem_filter.mp (mem_filter.mp h).1).1
  have h₁ : (Q-1)*(2*A) ≤ T.card := Nat.div_mul_le_self _ _
  have h₂ : T.card < Q*(2*A) := by rw [mul_comm Q]; exact Nat.lt_mul_div_succ _ (by positivity)
  have hP : d*T.card ≤ 4*D*P := trim T ht (bounded hdD _) Q h₁
  have hs : A*rothNumberNat d ≤ 1152*d*P := by
    apply Nat.le_of_mul_le_mul_left _ hD
    calc
      _ = d*(B*rothNumberNat d) := by rw [← mul_assoc,mul_comm D,heq]; ring
      _ ≤ d*(288*d*T.card) := Nat.mul_le_mul_left _ hw
      _ = 288*d*(d*T.card) := by ring
      _ ≤ 288*d*(4*D*P) := Nat.mul_le_mul_left _ hP
      _ = _ := by ring
  have hpos : 0 < P := by
    by_contra! h
    have ha := Nat.mul_pos hA (roth_pos hd)
    rw [show P = 0 by omega,mul_zero] at hs
    omega
  refine ⟨P,Q,hpos,Nat.succ_pos _,layout_of_hubs T ht (fun _ he _ hf _ hg =>
    unique hfree hD he hf hg) Q,hs,?_⟩
  exact hw.trans ((Nat.mul_le_mul_left (288*d) h₂.le).trans_eq (by unfold A d; ring))

theorem select (s : ℕ) (_hs : 1 ≤ s) :
    ∃ P Q : ℕ, 0 < P ∧ 0 < Q ∧ Layout (100*s) (49*s) P Q ∧
      (100*s).choose (2*(49*s))*rothNumberNat ((100*s-49*s).choose (49*s)) ≤
        100000*(100*s-49*s).choose (49*s)*P ∧
      (100*s).choose (49*s)*rothNumberNat ((100*s-49*s).choose (49*s)) ≤
        100000*(100*s-49*s).choose (49*s)*(100*s).choose (2*(49*s))*Q := by
  obtain ⟨P,Q,h₁,h₂,hL,h₃,h₄⟩ := select_aux (100*s) (49*s) (by omega) (by omega)
  refine ⟨P,Q,h₁,h₂,hL,h₃.trans ?_,h₄.trans ?_⟩
  · gcongr; norm_num
  · gcongr; norm_num

end SpechtRankSeparation.Vacant
