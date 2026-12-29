module
public import SpechtRankSeparation.StrongMain
/-! Mixed products on actual coordinate arrays. The sole extra spectral
properties are basis compatibility, multiplicativity, and monotonicity for
restrictions of a diagonal tensor. -/
@[expose] public section
noncomputable section
open Real Module
namespace SpechtRankSeparation.Strong

structure Packet where
  index : Type
  finite : Fintype index
  array : Array3 index

namespace Packet

def term (e : Entry) : Packet :=
  let B := finBasisOfFinrankEq ℂ e.space (n := e.dim)
    (finrank_harmonic e.ht (by have := e.hN; omega))
  ⟨Fin e.dim,inferInstance,fun x y z => T e.N e.t e.J e.c (B x) (B y) (B z)⟩

def mm (q : ℕ) : Packet := ⟨Fin q × Fin q,inferInstance,matrix (Fin q)⟩

def tensor (p q : Packet) : Packet :=
  letI := p.finite
  letI := q.finite
  ⟨p.index × q.index,inferInstance,
    fun x y z => p.array x.1 y.1 z.1 * q.array x.2 y.2 z.2⟩

def mixedArray (q : ℕ) : List Entry → Packet
  | [] => mm q
  | e::l => tensor (term e) (mixedArray q l)

def power (p : Packet) : ℕ → Packet
  | 0 => mm 1
  | k+1 => tensor p (power p k)

def decomposes (p : Packet) (n : ℕ) :=
  ∃ x y z : Fin n → p.index → ℂ, ∀ a b c,
    p.array a b c = ∑ i, x i a * y i b * z i c

theorem finite_rank (p : Packet) : ∃ n, p.decomposes n := by
  classical
  let := p.finite
  let E := (Fintype.equivFin (p.index × p.index × p.index)).symm
  refine ⟨_,fun i a => if (E i).1 = a then p.array (E i).1 (E i).2.1 (E i).2.2 else 0,
    fun i b => if (E i).2.1 = b then 1 else 0, fun i c => if (E i).2.2 = c then 1 else 0,?_⟩
  intro a b c
  rw [Finset.sum_eq_single (E.symm (a,b,c))]
  · simp
  · intro i _ h
    have hn : E i ≠ (a,b,c) := by simpa [← E.eq_symm_apply] using h
    dsimp only
    split_ifs with ha hb hc
    · exact False.elim (hn (Prod.ext ha (Prod.ext hb hc)))
    all_goals simp
  · simp

def asymptotic (p : Packet) : ℝ :=
  sInf {r | ∃ k n : ℕ, 0 < k ∧ (p.power k).decomposes n ∧ r = (n:ℝ)^(1/(k:ℝ))}

def price {R : Entry → ℝ} (p : Packet) (φ : MatrixPoint R) : ℝ :=
  @φ.val p.index p.finite p.array

end Packet
open Packet

structure Multiplicative {R : Entry → ℝ} (φ : MatrixPoint R) : Prop where
  basis : ∀ e, (term e).price φ = R e
  tensor : ∀ p q : Packet, (p.tensor q).price φ = p.price φ * q.price φ
  diagonal : ∀ (p : Packet) (n : ℕ), p.decomposes n → p.price φ ≤ n

variable {R : Entry → ℝ} {φ : MatrixPoint R}

theorem matrix_factor (φ : MatrixPoint R) (q : ℕ) :
    (q:ℝ)^(9/4:ℝ) ≤ (mm q).price φ := by
  have hh := φ.exponent (Fin q)
  rw [Fintype.card_fin] at hh
  exact hh

theorem Multiplicative.le_asymptotic (h : Multiplicative φ) (p : Packet) (hp : 0 ≤ p.price φ) :
    p.price φ ≤ p.asymptotic := by
  have hh : ∀ k : ℕ, (p.price φ)^k ≤ (p.power k).price φ := by
    intro k
    induction k with
    | zero => simpa [power] using matrix_factor φ 1
    | succ k ih =>
      rw [power,h.tensor,pow_succ']
      exact mul_le_mul_of_nonneg_left ih hp
  obtain ⟨n,hn⟩ := (p.power 1).finite_rank
  unfold Packet.asymptotic
  refine le_csInf ?_ ?_
  · exact ⟨_,1,n,by decide,hn,rfl⟩
  rintro _ ⟨k,n,hk,ht,rfl⟩
  have he := Real.rpow_le_rpow (pow_nonneg hp _) ((hh k).trans (h.diagonal _ n ht))
    (show 0 ≤ 1/(k:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul hp, mul_one_div_cancel (by positivity), Real.rpow_one] at he
  exact he

def mixedFloor (C : ℝ) (q : ℕ) (l : List Entry) :=
  (q:ℝ)^(9/4:ℝ) * (l.map fun e => (e.dim:ℝ)).prod *
    (2:ℝ)^(5/72 * (l.map scale₂).sum - C*l.length)

theorem mixedFloor_nonneg (C : ℝ) (q : ℕ) (l : List Entry) : 0 ≤ mixedFloor C q l := by
  have hh : 0 ≤ (l.map fun e => (e.dim:ℝ)).prod := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_nonneg e.dim_pos.le ih
  unfold mixedFloor
  positivity

theorem mixed :
    ∃ C : ℝ, ∀ (R : Entry → ℝ) (φ : MatrixPoint R), Multiplicative φ →
      ∀ (q : ℕ) (l : List Entry), mixedFloor C q l ≤ (mixedArray q l).asymptotic := by
  obtain ⟨C,hC⟩ := uniform_bound
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨C/log 2,?_⟩
  intro R φ h q l
  have h₁ (e : Entry) : e.dim * (2:ℝ)^(5/72 * scale₂ e - C/log 2) ≤ R e := by
    have hp := positive φ e
    have hl : 5/72 * scale₂ e - C/log 2 ≤ logb 2 (R e/e.dim) := by
      rw [scale_base,← log_div_log,log_div hp.ne' e.dim_pos.ne']
      field_simp
      have hc := hC R φ e
      unfold Entry.gap at hc
      linarith
    have hh := Real.rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ 2 by norm_num) hl
    rw [Real.rpow_logb (by norm_num) (by norm_num) (div_pos hp e.dim_pos)] at hh
    rwa [mul_comm,← le_div_iff₀ e.dim_pos]
  have hh : mixedFloor (C/log 2) q l ≤ (mixedArray q l).price φ := by
    induction l with
    | nil => simpa [mixedFloor,mixedArray] using matrix_factor φ q
    | cons e l ih =>
      rw [mixedArray,h.tensor,h.basis]
      refine le_trans (le_of_eq ?_) (mul_le_mul (h₁ e) ih (mixedFloor_nonneg _ _ _) (positive φ e).le)
      simp only [mixedFloor,List.map_cons,List.prod_cons,List.sum_cons,List.length_cons,
        Nat.cast_add,Nat.cast_one]
      rw [show 5/72 * (scale₂ e + (l.map scale₂).sum) - C/log 2 * ((l.length:ℝ)+1) =
        (5/72 * scale₂ e - C/log 2) + (5/72 * (l.map scale₂).sum - C/log 2 * l.length) by ring,
        Real.rpow_add (by norm_num : (0:ℝ)<2)]
      ring
  exact hh.trans (h.le_asymptotic _ ((mixedFloor_nonneg _ _ _).trans hh))

end SpechtRankSeparation.Strong
