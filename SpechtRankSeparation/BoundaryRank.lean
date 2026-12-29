module
public import SpechtRankSeparation.BoundaryUnequal

/-! Triangular extraction and one common decomposition for all surviving layers. -/
@[expose] public section
noncomputable section
open Polynomial Finset Module
namespace SpechtRankSeparation.BoundaryWork
variable {n u v w : ℕ}

def layerSum (n u v w j : ℕ) (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) :=
  ∑ S ∈ univ.powersetCard j, ell n u S x * ell n v S y * ell n w S z

def orbitSum (n u v w j : ℕ) (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w) :=
  E x y z j

def kernelQ (n s j : ℕ) : ℂ[X] := (1+X)^(n-s) * (1-X)^(s-2*j)

theorem layers (hn : u+v+w ≤ n) (j : ℕ) (hj : j ≤ (u+v+w)/2) :
    layerSum n u v w j = orbitSum n u v w j +
      ∑ i ∈ range j, ((kernelQ n (u+v+w) i).coeff (j-i)) • orbitSum n u v w i := by
  funext x y z
  have he : (gen x y z).coeff j = layerSum n u v w j x y z := by
    simp only [gen,finsetSum_coeff,coeff_C_mul,coeff_X_pow,layerSum,Split.sum_subsets,
      subset_univ,true_and]
    apply sum_congr rfl
    intro S _
    by_cases h : S.card = j
    · simp [h]
    · simp [h,Ne.symm h]
  rw [← he,union_eq hn,union_poly x y z hn]
  simp only [poly,mul_sum,finsetSum_coeff]
  rw [← sum_subset (range_mono (Nat.succ_le_succ hj))]
  · rw [sum_range_succ,add_comm]
    have aux (i : ℕ) (hi : i ≤ j) :
        ((1+X)^(n-(u+v+w)) * (C (E x y z i) * ((1-X)^(u+v+w-2*i) * X^i))).coeff j =
        (kernelQ n (u+v+w) i).coeff (j-i) * E x y z i := by
      rw [mul_left_comm,← mul_assoc _ ((1-X)^(u+v+w-2*i)),coeff_C_mul,coeff_mul_X_pow',
        ite_eq_left hi,mul_comm]
      rfl
    rw [aux j le_rfl]
    simp only [Pi.add_apply,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,orbitSum]
    congr 1
    · simp [kernelQ,coeff_zero_eq_eval_zero]
    exact sum_congr rfl fun i hi => aux i (mem_range.mp hi).le
  · intro i _ hi
    have hh : ¬i ≤ j := by simp at hi; omega
    rw [mul_left_comm,← mul_assoc _ ((1-X)^(u+v+w-2*i)),coeff_C_mul,coeff_mul_X_pow',
      ite_eq_right hh,mul_zero]

theorem Q_identity (hn : u+v+w ≤ n) :
    Q n u v w = ∑ j ∈ range ((u+v+w)/2+1),
      ((-1:ℂ)^(u+v+w) * (2^(u+v+w-2*j) * (-1)^j)) • orbitSum n u v w j := by
  funext x y z
  have h := union_eval x y z
  rw [union_poly x y z hn] at h
  have hh : (-1:ℂ)^(u+v+w) * (poly x y z).eval (-1) = Q n u v w x y z := by
    rw [h,← mul_assoc,← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow,one_mul]
  rw [← hh]
  simp only [poly,eval_finsetSum,eval_mul,eval_sub,eval_one,eval_X,eval_pow,eval_C,mul_sum,
    Finset.sum_apply,Pi.smul_apply,smul_eq_mul,orbitSum,show (1:ℂ)- -1=2 by norm_num]
  apply sum_congr rfl
  intros
  ring

abbrev Low (n r : ℕ) := Σ j : Fin (r+1), ↥((univ : Finset (Fin n)).powersetCard j.val)

theorem low_card (n r : ℕ) : Fintype.card (Low n r) = ∑ j ∈ range (r+1), n.choose j := by
  unfold Low
  rw [Fintype.card_sigma]
  simp only [Fintype.card_coe,card_powersetCard,card_univ,Fintype.card_fin]
  exact Fin.sum_univ_eq_sum_range (fun i => n.choose i) _

theorem Q_decompose (hn : u+v+w ≤ n) :
    ∃ (X : Low n ((u+v+w)/2) → Dual ℂ (Harmonic n u))
      (Y : Low n ((u+v+w)/2) → Dual ℂ (Harmonic n v))
      (Z : Low n ((u+v+w)/2) → Dual ℂ (Harmonic n w)),
    ∀ x y z, Q n u v w x y z = ∑ i, X i x * Y i y * Z i z := by
  let r := (u+v+w)/2
  let S := Submodule.span ℂ (Set.range (fun i : Fin (r+1) => layerSum n u v w i.val))
  have hE (j : ℕ) (hj : j ≤ r) : orbitSum n u v w j ∈ S := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      have hg : layerSum n u v w j ∈ S := Submodule.subset_span ⟨⟨j,by omega⟩,rfl⟩
      rw [layers hn j hj] at hg
      exact (S.add_mem_iff_left (S.sum_mem fun i hi =>
        S.smul_mem _ (ih i (mem_range.mp hi) (by have := mem_range.mp hi; omega)))).mp hg
  have hQ : Q n u v w ∈ S := by
    rw [Q_identity hn]
    exact S.sum_mem fun i hi => S.smul_mem _ (hE i (Nat.le_of_lt_succ (mem_range.mp hi)))
  obtain ⟨f,hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hQ
  refine ⟨fun i => f i.1 • ell n u i.2.val,fun i => ell n v i.2.val,
    fun i => ell n w i.2.val,?_⟩
  intro x y z
  rw [← hf]
  simp only [Fintype.sum_sigma,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,layerSum]
  apply sum_congr rfl
  intro i _
  rw [← sum_coe_sort,mul_sum]
  simp only [LinearMap.smul_apply,smul_eq_mul,mul_assoc]

/-- Ordinary rank on the three possibly different harmonic spaces. -/
def Q_lengths (n u v w : ℕ) : Set ℕ :=
  {r | ∃ (X : Fin r → Dual ℂ (Harmonic n u))
        (Y : Fin r → Dual ℂ (Harmonic n v))
        (Z : Fin r → Dual ℂ (Harmonic n w)),
    ∀ x y z, Q n u v w x y z = ∑ i, X i x * Y i y * Z i z}

def Q_rank (n u v w : ℕ) : ℝ := ↑(sInf (Q_lengths n u v w))

theorem Q_length_mem (hn : u+v+w ≤ n) :
    Fintype.card (Low n ((u+v+w)/2)) ∈ Q_lengths n u v w := by
  obtain ⟨X,Y,Z,h⟩ := Q_decompose hn
  let e := (Fintype.equivFin (Low n ((u+v+w)/2))).symm
  refine ⟨X ∘ e,Y ∘ e,Z ∘ e,fun x y z => ?_⟩
  rw [h]
  exact (e.sum_comp fun i => X i x * Y i y * Z i z).symm

theorem Q_rank_le (hn : u+v+w ≤ n) :
    Q_rank n u v w ≤ (↑(∑ j ∈ range ((u+v+w)/2+1), n.choose j):ℝ) := by
  rw [← low_card]
  exact Nat.cast_le.mpr (Nat.sInf_le (Q_length_mem hn))

theorem Q_rank_bounds (φ : Point) (hn : u+v+w ≤ n) :
    φ.AtMost (Q n u v w) (Q_rank n u v w) ∧
    Q_rank n u v w ≤ (↑(∑ j ∈ range ((u+v+w)/2+1), n.choose j):ℝ) := by
  have hs := Q_length_mem hn
  refine ⟨?_,Q_rank_le hn⟩
  obtain ⟨A,B,C,hc⟩ := Nat.sInf_mem (s:=Q_lengths n u v w) ⟨_,hs⟩
  have hu : φ.AtMost (Q n u v w) (Fintype.card (Fin (sInf (Q_lengths n u v w)))) :=
    φ.decomposes (fun i => A i) (fun i => B i) (fun i => C i) hc
  rw [Fintype.card_fin] at hu
  exact @hu

theorem Q_price (φ : Point) (hn : u+v+w ≤ n) :
    φ.AtMost (Q n u v w) (↑(∑ j ∈ range ((u+v+w)/2+1), n.choose j):ℝ) := by
  obtain ⟨hu,hr⟩ := Q_rank_bounds φ hn
  exact Point.AtMost.mono hu hr

theorem Q_deficit (φ : Point) {d : ℕ} (hd : u+v+w+d ≤ n) :
    φ.AtMost (Q n u v w) (Real.exp ((n:ℝ)*Real.log 2 - (d:ℝ)^2/(2*n))) :=
  Point.AtMost.mono (Q_price φ (by omega)) (partial_tail (by omega))

end SpechtRankSeparation.BoundaryWork
