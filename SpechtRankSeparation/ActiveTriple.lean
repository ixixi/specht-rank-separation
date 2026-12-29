module

public import SpechtRankSeparation.ActivePair

/-! Cyclic placement of the three sender pools. Their local degrees are
(2p,p,p) up to rotation. Together they isolate exactly the index 2p. -/

@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Pools
open Finset Split
variable {n p : ℕ}

def rotate (n : ℕ) : Quad n ≃ Quad n where
  toFun q := (q.1,q.2.2.1,q.2.2.2,q.2.1)
  invFun q := (q.1,q.2.2.2,q.2.1,q.2.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem raw_rotate (x y z : Input n) (q : Quad n) :
    raw y z x (rotate n q) = raw x y z q := by
  classical
  obtain ⟨Z,A,B,C⟩ := q
  have h : good (Z,B,C,A) ↔ good (Z,A,B,C) := by
    simp only [good,disjoint_union_left]
    exact ⟨fun ⟨b,⟨c,bc⟩,⟨⟨a,ba⟩,ca⟩⟩ => ⟨a,⟨b,ba.symm⟩,⟨⟨c,ca.symm⟩,bc⟩⟩,
      fun ⟨a,⟨b,ab⟩,⟨⟨c,ac⟩,bc⟩⟩ => ⟨b,⟨c,bc⟩,⟨⟨a,ab.symm⟩,ac.symm⟩⟩⟩
  change raw y z x (Z,B,C,A) = _
  simp only [raw,h]
  split <;> ring

theorem total_rotate (x y z : Input n) : total y z x = total x y z := by
  unfold total
  rw [← (rotate n).sum_comp (raw y z x)]
  exact sum_congr rfl (fun q _ => raw_rotate x y z q)

theorem NoTriple.rotate_args {x y z : Input n} (h : NoTriple x y z) : NoTriple y z x := by
  intro q
  obtain ⟨q,rfl⟩ := (rotate n).surjective q
  rw [raw_rotate]
  exact h q

theorem triple_formula (X₁ X₂ X₃ : Harmonic n (2*p)) (Y₁ Y₂ Y₃ Z₁ Z₂ Z₃ : Harmonic n p)
    (h₁ : NoTriple X₁.val Y₁.val Z₁.val)
    (h₂ : NoTriple X₂.val Y₂.val Z₂.val)
    (h₃ : NoTriple X₃.val Y₃.val Z₃.val) (j : ℕ) :
    F (3*n) (2*(2*p)) j
      (triple (by omega : 2*(2*p) = 2*p+(p+p)) X₁ Z₂ Y₃)
      (triple (by omega : 2*(2*p) = p+(2*p+p)) Y₁ X₂ Z₃)
      (triple (by omega : 2*(2*p) = p+(p+2*p)) Z₁ Y₂ X₃) =
    if j = 2*p then total X₁.val Y₁.val Z₁.val *
      (total X₂.val Y₂.val Z₂.val * total X₃.val Y₃.val Z₃.val) else 0 := by
  have H := prod_noTriple (splitThree n) h₁ (prod_noTriple finSumFinEquiv.symm
    h₂.rotate_args.rotate_args h₃.rotate_args)
  rw [only_top _ _ _ H]
  change (if j = 2*p then total
    (prod (splitThree n) X₁.val (prod finSumFinEquiv.symm Z₂.val Y₃.val))
    (prod (splitThree n) Y₁.val (prod finSumFinEquiv.symm X₂.val Z₃.val))
    (prod (splitThree n) Z₁.val (prod finSumFinEquiv.symm Y₂.val X₃.val)) else 0) = _
  rw [prod_total,prod_total,total_rotate Y₂.val Z₂.val X₂.val,
    total_rotate X₂.val Y₂.val Z₂.val,total_rotate X₃.val Y₃.val Z₃.val]

end SpechtRankSeparation.Pools
