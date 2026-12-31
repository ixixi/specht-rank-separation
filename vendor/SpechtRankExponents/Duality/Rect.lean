module

public import SpechtRankSeparation.Spectral

/-! Rectangular arrays and restriction by three independent matrices. -/
@[expose] public section
noncomputable section
open Finset
open scoped Classical
namespace SpechtRankExponents.Duality

variable {I J K L M N : Type}

/-- Rectangular direct sum, with zeros on the six mixed blocks. -/
def blockSum (f : I → J → K → ℂ) (g : L → M → N → ℂ) :
    I ⊕ L → J ⊕ M → K ⊕ N → ℂ
  | .inl i, .inl j, .inl k => f i j k
  | .inr l, .inr m, .inr n => g l m n
  | _, _, _ => 0

/-- Block diagonal sum of two matrices. -/
def blockMap (x : I → J → ℂ) (y : L → M → ℂ) : I ⊕ L → J ⊕ M → ℂ
  | .inl i, .inl j => x i j
  | .inr l, .inr m => y l m
  | _, _ => 0

structure Rect where
  I : Type
  J : Type
  K : Type
  [iI : Fintype I]
  [iJ : Fintype J]
  [iK : Fintype K]
  entries : I → J → K → ℂ

attribute [instance] Rect.iI Rect.iJ Rect.iK

namespace Rect

abbrev array [Fintype I] [Fintype J] [Fintype K] (f : I → J → K → ℂ) : Rect :=
  ⟨I, J, K, f⟩

abbrev sum (A B : Rect) := array (blockSum A.entries B.entries)

abbrev prod (A B : Rect) := array
  (fun (i : A.I × B.I) (j : A.J × B.J) (k : A.K × B.K) =>
    A.entries i.1 j.1 k.1 * B.entries i.2 j.2 k.2)

def sub (A B : Rect) : Prop :=
  ∃ (x : A.I → B.I → ℂ) (y : A.J → B.J → ℂ) (z : A.K → B.K → ℂ),
    ∀ i j k, A.entries i j k =
      ∑ l, ∑ m, ∑ n, x i l * y j m * z k n * B.entries l m n

variable {A B C D : Rect}

theorem sub_select (x : A.I → B.I) (y : A.J → B.J) (z : A.K → B.K)
    (h : ∀ i j k, A.entries i j k = B.entries (x i) (y j) (z k)) : sub A B := by
  refine ⟨fun i l => if l = x i then 1 else 0, fun j m => if m = y j then 1 else 0,
    fun k n => if n = z k then 1 else 0, ?_⟩
  intro i j k
  simpa only [ite_mul, zero_mul, one_mul, mul_ite, mul_zero, mul_one, sum_ite_eq',
    mem_univ, ite_true, sum_const_zero] using h i j k

theorem sub_refl (A : Rect) : sub A A :=
  sub_select id id id fun _ _ _ => rfl

/-- Exchange of the middle and source indices in composition. -/
theorem triple_swap [Fintype I] [Fintype J] [Fintype K] [Fintype L] [Fintype M] [Fintype N]
    (f : I → J → K → L → M → N → ℂ) :
    (∑ i, ∑ j, ∑ k, ∑ l, ∑ m, ∑ n, f i j k l m n) =
      ∑ l, ∑ m, ∑ n, ∑ i, ∑ j, ∑ k, f i j k l m n := by
  simpa only [Fintype.sum_prod_type] using
    (Finset.sum_comm (s := univ) (t := univ) (f := fun (a : I × J × K) (b : L × M × N) =>
      f a.1 a.2.1 a.2.2 b.1 b.2.1 b.2.2))

theorem sub_trans (h : sub A B) (h' : sub B C) : sub A C := by
  obtain ⟨x,y,z,h⟩ := h
  obtain ⟨u,v,w,h'⟩ := h'
  refine ⟨fun i a => ∑ l, x i l * u l a, fun j b => ∑ m, y j m * v m b,
    fun k c => ∑ n, z k n * w n c, ?_⟩
  intro i j k
  simp only [h, h', sum_mul, mul_sum]
  rw [triple_swap]
  simp_rw [sum_comm (s := (univ : Finset B.J)) (t := (univ : Finset B.I)),
    sum_comm (s := (univ : Finset B.K)) (t := (univ : Finset B.I)),
    sum_comm (s := (univ : Finset B.K)) (t := (univ : Finset B.J))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring

theorem sub_sum (h : sub A B) (h' : sub C D) : sub (A.sum C) (B.sum D) := by
  obtain ⟨x,y,z,h⟩ := h
  obtain ⟨u,v,w,h'⟩ := h'
  dsimp only [sub, sum, array]
  refine ⟨blockMap x u, blockMap y v, blockMap z w, ?_⟩
  intro i j k
  cases i <;> cases j <;> cases k <;>
    simp [Fintype.sum_sum_type, blockMap, blockSum, h, h']

theorem sub_prod (h : sub A B) (h' : sub C D) : sub (A.prod C) (B.prod D) := by
  obtain ⟨x,y,z,h⟩ := h
  obtain ⟨u,v,w,h'⟩ := h'
  dsimp only [sub, prod, array]
  refine ⟨fun i a => x i.1 a.1 * u i.2 a.2, fun j b => y j.1 b.1 * v j.2 b.2,
    fun k c => z k.1 c.1 * w k.2 c.2, ?_⟩
  intro i j k
  simp only [Fintype.sum_prod_type, h, h', sum_mul]
  simp only [mul_sum]
  simp_rw [sum_comm (s := (univ : Finset D.J)) (t := (univ : Finset B.K)),
    sum_comm (s := (univ : Finset D.I)) (t := (univ : Finset B.J)),
    sum_comm (s := (univ : Finset D.I)) (t := (univ : Finset B.K))]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ =>
    sum_congr rfl fun l _ => sum_congr rfl fun m _ => sum_congr rfl fun n _ => ?_
  ring

end Rect
end SpechtRankExponents.Duality
