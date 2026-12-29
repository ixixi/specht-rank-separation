module

public import SpechtRankSeparation.BidirAssign

/-! Fourier assignment extraction carried out in parallel on all retained
center triples. The padded output plugs into extend_minor. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Bidir
open Pools Fourier Vacant Active
variable {b p l P Q d n t K r : ℕ}

namespace Family

abbrev Large (P Q d : ℕ) := Site (Labels P × Labels Q) (Edge Q d)

def small (x : Large P Q d) : Row Q d := (x.1.2,x.2)

variable (G : Family n t P Q d)

def U (x : Large P Q d) : Wire (Harmonic (3*n) (2*(2*t))) (Copies Q) :=
  let a := small x
  ⟨triple (by omega) ((G.localMap x.1.1.1).sender a) ((G.localMap x.1.1.2.1).right (rot a))
     ((G.localMap x.1.1.2.2).left (rot (rot a))),
   Center.A a + Center.C (rot a) + Center.B (rot (rot a)),
   stack (Center.a a) (Center.c (rot a)) (Center.b (rot (rot a)))⟩

def V (x : Large P Q d) : Wire (Harmonic (3*n) (2*(2*t))) (Copies Q) :=
  let a := small x
  ⟨triple (by omega) ((G.localMap x.1.1.1).left a) ((G.localMap x.1.1.2.1).sender (rot a))
     ((G.localMap x.1.1.2.2).right (rot (rot a))),
   Center.B a + Center.A (rot a) + Center.C (rot (rot a)),
   stack (Center.b a) (Center.a (rot a)) (Center.c (rot (rot a)))⟩

def W (x : Large P Q d) : Wire (Harmonic (3*n) (2*(2*t))) (Copies Q) :=
  let a := small x
  ⟨triple (by omega) ((G.localMap x.1.1.1).right a) ((G.localMap x.1.1.2.1).left (rot a))
     ((G.localMap x.1.1.2.2).sender (rot (rot a))),
   Center.C a + Center.B (rot a) + Center.A (rot (rot a)),
   stack (Center.c a) (Center.b (rot a)) (Center.a (rot (rot a)))⟩

def value (a b c : Fin P) (x y z : Row Q d) :=
  total ((G.localMap a).sender x).val ((G.localMap b).left y).val ((G.localMap c).right z).val

theorem value_eq {a b c : Fin P} {x y z : Row Q d} (h : G.value a b c x y z ≠ 0) :
    a = b ∧ b = c := by_contra fun hn => h (G.cross _ _ _ _ _ _ _ _ _ _ hn)

theorem eval (x y z : Large P Q d) (j : ℕ) :
    F (3*n) (2*(2*t)) j (G.U x).val (G.V y).val (G.W z).val =
    if j=2*t then
      G.value x.1.1.1 y.1.1.1 z.1.1.1 (small x) (small y) (small z) *
      (G.value y.1.1.2.1 z.1.1.2.1 x.1.1.2.1 (rot (small y)) (rot (small z)) (rot (small x)) *
       G.value z.1.1.2.2 x.1.1.2.2 y.1.1.2.2 (rot (rot (small z))) (rot (rot (small x)))
         (rot (rot (small y)))) else 0 := by
  have aux (x : Harmonic n (2*t)) (y z : Harmonic n t) : NoTriple x.val y.val z.val :=
    noTriple_of_degree x.property.1 y.property.1 z.property.1
  exact triple_formula _ _ _ _ _ _ _ _ _ (aux _ _ _) (aux _ _ _) (aux _ _ _) j

theorem assembled_on (G : Family n t P Q d) :
    ∀ x y z, Lead (Matches x y z) ((G.U x).weight + (G.V y).weight + (G.W z).weight)
      (filterCoeff (G.U x).phase (G.V y).phase (G.W z).phase *
        F (3*n) (2*(2*t)) (2*t) (G.U x).val (G.V y).val (G.W z).val) := by
  intro x y z
  rw [G.eval,ite_eq_left rfl]
  have he : Matches x y z ↔ x.1.1 = y.1.1 ∧ y.1.1 = z.1.1 ∧ Matches (small x) (small y) (small z) := by
    simp only [Matches,small,Prod.ext_iff]
    tauto
  by_cases h : x.1.1 = y.1.1 ∧ y.1.1 = z.1.1
  · have hk := ((G.localMap z.1.1.1).one (small x) (small y) (small z)).mul
      (((G.localMap z.1.1.2.1).one (rot (small y)) (rot (small z)) (rot (small x))).mul
        ((G.localMap z.1.1.2.2).one (rot (rot (small z))) (rot (rot (small x)))
          (rot (rot (small y)))) Iff.rfl) ((he.trans (by simp only [h.1,h.2,true_and])).trans
          (matches_cycle (small x) (small y) (small z)))
    simp only [U,V,W,product_filter,value,h.1,h.2]
    convert hk using 1
    · ring
    · ring
  · constructor
    · intro hx
      exact False.elim (h ⟨(he.mp hx).1,(he.mp hx).2.1⟩)
    intro hn
    simp only [mul_ne_zero_iff] at hn
    have := G.value_eq hn.2.1
    have := G.value_eq hn.2.2.1
    have := G.value_eq hn.2.2.2
    simp only [Prod.ext_iff] at h
    grind

theorem assembled (G : Family n t P Q d) :
    ActiveMinor (3*n) (2*t) (Labels P × Labels Q) (Edge Q d) (Copies Q) := by
  refine ⟨G.U,G.V,G.W,?_,G.assembled_on⟩
  intro i hi x y z
  rw [G.eval,ite_eq_right hi.ne]

end Family

theorem minor {b p l r K P Q : ℕ} (hn : 4*r ≤ p*b) (h : Layout p l P Q) :
    ActiveMinor (3*(K*(p*b)+8*r)) (2*(r*(K+2))) (Labels (P^K) × Labels (Q^K))
      (Edge (Q^K) ((blockCount b l r)^K)) (Copies (Q^K)) :=
  (assigned hn h K).some.assembled

end SpechtRankSeparation.Bidir
