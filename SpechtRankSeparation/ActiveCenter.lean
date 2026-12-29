module

public import SpechtRankSeparation.ActiveLayer

/-! A single centre with arbitrary many layers. Sender indices for an
assignment are selected only after the two receiver labels match. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Active
open Split Pools Cube

variable {b l r : ℕ}

def headTail (d K : ℕ) : Fin (d^(K+1)) ≃ Fin d × Fin (d^K) :=
  (finCongr (pow_succ' d K)).trans finProdFinEquiv.symm

def labelSplit (l K : ℕ) :
    Fin (((2*l).choose l)^(K+1)) ≃ Label l × Fin (((2*l).choose l)^K) :=
  (headTail _ _).trans (Equiv.prodCongr (Fintype.equivFinOfCardEq label_card).symm
    (Equiv.refl _))

def peel (b l r K : ℕ) :
    Fin (2*b*l*(K+1)+2*r) ≃ Fin (2*l*b) ⊕ Fin (2*b*l*K+2*r) :=
  (finCongr (by ring : 2*b*l*(K+1)+2*r = 2*l*b+(2*b*l*K+2*r))).trans finSumFinEquiv.symm

theorem center_aux (hr : 1 ≤ r) (hk : 2*r ≤ l*b - b) (K : ℕ) :
    ∃ X : Fin (((2*l).choose l)^K) → Fin ((D b l r)^K) → Fin ((D b l r)^K) →
        Harmonic (2*b*l*K+2*r) (2*(K*r)),
    ∃ Y Z : Fin (((2*l).choose l)^K) → Fin ((D b l r)^K) → Harmonic (2*b*l*K+2*r) (K*r),
    (∀ a d c i j i' j', d ≠ c →
       total (X a i j).val (Y d i').val (Z c j').val = 0) ∧
    (∀ a i j i' j', total (X a i j).val (Y a i').val (Z a j').val =
       if i=i' ∧ j=j' then 1 else 0) := by
  induction K with
  | zero =>
    rw [Nat.zero_mul r]
    have : Subsingleton (Fin (((2*l).choose l)^0)) := by rw [pow_zero]; infer_instance
    have : Subsingleton (Fin ((D b l r)^0)) := by rw [pow_zero]; infer_instance
    refine ⟨fun _ _ _ => vac _,fun _ _ => vac _,fun _ _ => vac _,?_,?_⟩
    · intro a d c i j i' j' h
      exact False.elim (h (Subsingleton.elim _ _))
    · intro a i j i' j'
      rw [(vac_12 _ _).2]
      rw [Subsingleton.elim i i', Subsingleton.elim j j']
      split
      · simp [dot,vac]
      · exact False.elim (by rename_i h; exact h ⟨rfl,rfl⟩)
  | succ K ih =>
    obtain ⟨f,g,hfg⟩ := active_basis hr hk
    obtain ⟨X,Y,Z,hdiff,heq⟩ := ih
    let L := labelSplit l K
    let I := headTail (D b l r) K
    let e := peel b l r K
    have hn : 2*(2*(K*r))+2*r ≤ 2*b*l*K+2*r := by
      have h := Nat.mul_le_mul_right K (show 2*r ≤ l*b by omega)
      nlinarith
    have hdegree : (K+1)*r = r+K*r := by ring
    rw [hdegree]
    refine ⟨fun a i j => attach e (send_layer (L a).1 (f (I i).1) (f (I j).1))
        (X (L a).2 (I i).2 (I j).2) hn,
      fun a i => join e rfl (recvL (L a).1 (g (I i).1)) (Y (L a).2 (I i).2),
      fun a j => join e rfl (recvR (L a).1 (g (I j).1)) (Z (L a).2 (I j).2), ?_,?_⟩
    · intro a d c i j i' j' hne
      rw [attach_total]
      by_cases h : (L d).1 = (L c).1
      · have ht : (L d).2 ≠ (L c).2 := fun h' => hne (L.injective (Prod.ext h h'))
        rw [hdiff _ _ _ _ _ _ _ ht,mul_zero]
      · rw [different_labels _ _ _ _ _ _ _ h,zero_mul]
    · intro a i j i' j'
      rw [attach_total,equal_labels,hfg,hfg,heq]
      have he (u v) : u = v ↔ (I u).1 = (I v).1 ∧ (I u).2 = (I v).2 :=
        ⟨fun h => h ▸ ⟨rfl,rfl⟩,fun h => I.injective (Prod.ext h.1 h.2)⟩
      have hi := he i i'
      have hj := he j j'
      split_ifs <;> grind

theorem center (hr : 1 ≤ r) (hk : 2*r ≤ l*b - b) (K : ℕ) :
    ∃ X : Fin (((2*l).choose l)^K) → Fin ((D b l r)^K) → Fin ((D b l r)^K) →
        Harmonic (2*b*l*K+2*r) (2*(K*r)),
    ∃ Y Z : Fin (((2*l).choose l)^K) → Fin ((D b l r)^K) → Harmonic (2*b*l*K+2*r) (K*r),
    (∀ a d c i j i' j', NoTriple (X a i j).val (Y d i').val (Z c j').val) ∧
    (∀ a d c i j i' j', d ≠ c →
       total (X a i j).val (Y d i').val (Z c j').val = 0) ∧
    (∀ a i j i' j', total (X a i j).val (Y a i').val (Z a j').val =
       if i=i' ∧ j=j' then 1 else 0) := by
  obtain ⟨X,Y,Z,h⟩ := center_aux hr hk K
  exact ⟨X,Y,Z,fun a d c i j i' j' => noTriple_of_degree (X a i j).property.1
    (Y d i').property.1 (Z c j').property.1,h⟩

end SpechtRankSeparation.Active
