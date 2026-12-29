module

public import SpechtRankSeparation.BlockFourier
public import SpechtRankSeparation.ActiveCenter
public import SpechtRankSeparation.ActiveTriple

/-! Three independent center regions produce one square multiplication
tensor on every joint label. No separate choice of a projection on a shared leg
is made after combining the three centers. -/
@[expose] public section
noncomputable section
namespace SpechtRankSeparation.Fourier
open Pools
variable {m d n p : ℕ}

abbrev Labels (m : ℕ) := Three (Fin m)
abbrev Edge (m d : ℕ) := Fin m × Fin d × Fin d
abbrev Row (m d : ℕ) := Site (Labels m) (Edge m d)
abbrev Copies (m : ℕ) := Three (Copy m)

def rot (x : Row m d) : Row m d := ((x.1.2.1, x.1.2.2, x.1.1), x.2)
def ok (x y z : Row m d) : Prop :=
  x.1.1 = y.1.1 ∧ y.1.1 = z.1.1 ∧ y.2.2.1 = z.2.1.1 ∧
  x.2.2.2.1 = y.2.1.2.1 ∧ x.2.1.2.2 = z.2.2.2.2

theorem matches_cycle (x y z : Row m d) :
    Matches x y z ↔ ok x y z ∧ ok (rot y) (rot z) (rot x) ∧
      ok (rot (rot z)) (rot (rot x)) (rot (rot y)) := by
  simp only [Matches, ok, rot, Prod.ext_iff]
  grind

structure Center (n p m d : ℕ) where
  X : Fin m → Fin d → Fin d → Harmonic n (2*p)
  Y : Fin m → Fin d → Harmonic n p
  Z : Fin m → Fin d → Harmonic n p
  supp : ∀ a b c i j u v, NoTriple (X a i j).val (Y b u).val (Z c v).val
  off : ∀ a b c i j u v, b ≠ c → total (X a i j).val (Y b u).val (Z c v).val = 0
  on : ∀ a i j u v, total (X a i j).val (Y a u).val (Z a v).val =
      if i=u ∧ j=v then 1 else 0

namespace Center
variable (P : Center n p m d)

def sender (x : Row m d) := P.X x.1.1 x.2.2.2.1 x.2.1.2.2
def left (y : Row m d) := P.Y y.1.1 y.2.1.2.1
def right (z : Row m d) := P.Z z.1.1 z.2.2.2.2
def a (x : Row m d) := phaseA x.1.1
def b (y : Row m d) := phaseB y.1.1 y.2.2.1
def c (z : Row m d) := phaseC z.1.1 z.2.1.1
def A (x : Row m d) := wA x.1.1
def B (y : Row m d) := wB y.1.1 y.2.2.1
def C (z : Row m d) := wC z.1.1 z.2.1.1

theorem one (x y z : Row m d) :
    Lead (ok x y z) (A x + B y + C z)
      (filterCoeff (a x) (b y) (c z) *
        total (P.sender x).val (P.left y).val (P.right z).val) := by
  apply local_lead
  · exact P.off _ _ _ _ _ _ _
  · intro h₁ h₂
    rw [sender,left,right, ← h₂, ← h₁]
    exact P.on _ _ _ _ _

def U (x : Row m d) : Wire (Harmonic (3*n) (2*(2*p))) (Copies m) :=
  ⟨triple (by omega) (P.sender x) (P.right (rot x)) (P.left (rot (rot x))),
    A x + C (rot x) + B (rot (rot x)), stack (a x) (c (rot x)) (b (rot (rot x)))⟩

def V (y : Row m d) : Wire (Harmonic (3*n) (2*(2*p))) (Copies m) :=
  ⟨triple (by omega) (P.left y) (P.sender (rot y)) (P.right (rot (rot y))),
    B y + A (rot y) + C (rot (rot y)), stack (b y) (a (rot y)) (c (rot (rot y)))⟩

def W (z : Row m d) : Wire (Harmonic (3*n) (2*(2*p))) (Copies m) :=
  ⟨triple (by omega) (P.right z) (P.left (rot z)) (P.sender (rot (rot z))),
    C z + B (rot z) + A (rot (rot z)), stack (c z) (b (rot z)) (a (rot (rot z)))⟩

def value (x y z : Row m d) := total (P.sender x).val (P.left y).val (P.right z).val

theorem evaluate (x y z : Row m d) (j : ℕ) :
    F (3*n) (2*(2*p)) j (P.U x).val (P.V y).val (P.W z).val =
    if j=2*p then P.value x y z * (P.value (rot y) (rot z) (rot x) *
      P.value (rot (rot z)) (rot (rot x)) (rot (rot y))) else 0 :=
  triple_formula (P.sender x) (P.sender (rot y)) (P.sender (rot (rot z)))
    (P.left y) (P.left (rot z)) (P.left (rot (rot x)))
    (P.right z) (P.right (rot x)) (P.right (rot (rot y)))
    (P.supp _ _ _ _ _ _ _) (P.supp _ _ _ _ _ _ _) (P.supp _ _ _ _ _ _ _) j

theorem assembled (P : Center n p m d) :
    ActiveMinor (3*n) (2*p) (Labels m) (Edge m d) (Copies m) := by
  refine ⟨P.U,P.V,P.W,?_,?_⟩
  · intro i hi x y z
    rw [P.evaluate, ite_eq_right hi.ne]
  intro x y z
  rw [P.evaluate, ite_eq_left rfl]
  have h := (P.one x y z).mul ((P.one (rot y) (rot z) (rot x)).mul
    (P.one (rot (rot z)) (rot (rot x)) (rot (rot y))) Iff.rfl) (matches_cycle x y z)
  simp only [U,V,W,product_filter,value]
  convert h using 1
  · ring
  · ring

end Center

theorem block_minor {b l r : ℕ} (hr : 1 ≤ r) (hk : 2*r ≤ l*b - b) :
    ActiveMinor (12*b*l^2 + 6*r) (4*l*r) (Labels (((2*l).choose l)^(2*l)))
      (Edge (((2*l).choose l)^(2*l)) ((Active.D b l r)^(2*l)))
      (Copies (((2*l).choose l)^(2*l))) := by
  obtain ⟨X,Y,Z,hs,ho,he⟩ := Active.center hr hk (2*l)
  rw [show 12*b*l^2 + 6*r = 3*(2*b*l*(2*l)+2*r) by ring, show 4*l*r = 2*(2*l*r) by ring]
  exact Center.assembled ⟨X,Y,Z,hs,ho,he⟩

end SpechtRankSeparation.Fourier
