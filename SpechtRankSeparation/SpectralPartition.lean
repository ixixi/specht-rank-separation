module
public import SpechtRankSeparation.BidirMinor
public import SpechtRankSeparation.SpectralMatrix
public import SpechtRankSeparation.SpectralWeights

/-! Evaluate the uncompressed partition array before passing to the
harmonic image. The same layer assignments witness both restrictions. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation

theorem Point.minor_bound {E L W I : Type} [Fintype E] [Fintype L] [Fintype W] [Fintype I]
    (φ : Point) {t : Array3 E} (h : Minor t L W I) :
    Fintype.card L * φ.val (matrix W) ≤ Fintype.card I * φ.val t := by
  classical
  obtain ⟨X,Y,Z,h⟩ := h
  rw [← φ.copies]
  apply φ.weighted (φ.upper t) X Y Z
  intro x y z
  dsimp only
  rw [← sum_mul]
  have hh := h x y z
  refine ⟨hh.nonneg,?_⟩
  have he : multi L (matrix W) x y z = if Matches x y z then 1 else 0 := by
    simp only [multi,matrix,Matches,← ite_and,and_assoc]
    congr 1
  rw [he]
  change (if _ then filterCoeff _ _ _ * _ else _) = _
  split
  · rename_i hw
    split
    · exact (hh.1 ‹_›).2
    · exact Classical.byContradiction (fun hn => ‹¬Matches x y z› (hh.2 hn hw.le))
  · rename_i hw
    exact (ite_eq_right (fun hp => hw (hh.1 hp).1)).symm

namespace Bidir
open Active Fourier Vacant Family
variable {b p l P Q d n K r : ℕ}

def full (n r K : ℕ) : Array3 (FullRow n r K) :=
  fun a b c => partition a b c * (partition b c a * partition c a b)

theorem full_minor (hn : 4*r ≤ p*b) (h : Layout p l P Q) (K : ℕ) :
    Minor (full (p*b) r K) (Labels (P^K) × Labels (Q^K))
      (Edge (Q^K) ((blockCount b l r)^K)) (Copies (Q^K)) := by
  obtain ⟨G,S,L,R,H⟩ := assigned_full hn h K
  let d := (blockCount b l r)^K
  let sender (i : Fin (P^K)) (a : Row (Q^K) d) := S (i,a.1.1,a.2.2.2.1,a.2.1.2.2)
  let left (i : Fin (P^K)) (a : Row (Q^K) d) := L (i,a.1.1,a.2.1.2.1)
  let right (i : Fin (P^K)) (a : Row (Q^K) d) := R (i,a.1.1,a.2.2.2.2)
  let X (x : Large (P^K) (Q^K) d) : FullRow (p*b) r K :=
    (sender x.1.1.1 (small x), left x.1.1.2.2 (rot (rot (small x))), right x.1.1.2.1 (rot (small x)))
  let Y (x : Large (P^K) (Q^K) d) : FullRow (p*b) r K :=
    (sender x.1.1.2.1 (rot (small x)), left x.1.1.1 (small x), right x.1.1.2.2 (rot (rot (small x))))
  let Z (x : Large (P^K) (Q^K) d) : FullRow (p*b) r K :=
    (sender x.1.1.2.2 (rot (rot (small x))), left x.1.1.2.1 (rot (small x)), right x.1.1.1 (small x))
  refine ⟨fun x => ⟨X x,(G.U x).weight,(G.U x).phase⟩,
    fun x => ⟨Y x,(G.V x).weight,(G.V x).phase⟩,
    fun x => ⟨Z x,(G.W x).weight,(G.W x).phase⟩,?_⟩
  intro x y z
  have hh := G.assembled_on x y z
  rw [G.eval,ite_eq_left rfl] at hh
  simp only [Family.value, Center.sender, Center.left, Center.right,H] at hh
  exact hh

theorem blockbound (φ : Point) (hφ : φ.MatrixTwo) (hn : 4*r ≤ p*b) (h : Layout p l P Q)
    (hq : 0 < Q) (K : ℕ) :
    let D := blockCount b l r
    let M := Q^K
    let mid := ((P^K*M:ℕ):ℝ)^3 / (5*M:ℝ)^3 * φ.mm (M*D^(2*K))
    mid ≤ φ.val (full (p*b) r K) ∧
      ((P:ℝ)^(3*K) * ((M*D^(2*K):ℕ):ℝ)^(9/4:ℝ))/125 ≤ mid := by
  dsimp only
  have h₁ := φ.minor_bound (full_minor hn h K)
  rw [φ.matrix_card] at h₁
  simp only [Labels,Three,Edge,Copies,Copy,Fintype.card_prod,Fintype.card_fin,
    two_mul, pow_add, Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at h₁ ⊢
  constructor
  · rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm _ ((5 * (Q:ℝ)^K)^3)]
    convert h₁ using 1 <;> ring
  · have ht := φ.exponent hφ (Fin (Q^K * (blockCount b l r ^ K * blockCount b l r ^ K)))
    rw [φ.matrix_card,Fintype.card_fin] at ht
    push_cast at ht
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ht (by positivity))
    rw [mul_pow,div_mul_eq_mul_div]
    field_simp
    rw [mul_comm 3 K,pow_mul]
    exact le_of_eq (by ring)

end Bidir
end SpechtRankSeparation
