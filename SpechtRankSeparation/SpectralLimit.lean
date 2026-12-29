module
public import SpechtRankSeparation.SpectralBasis
public import Mathlib.LinearAlgebra.Lagrange

/-! Polynomial degeneration at a general point. The weights need only
be nonnegative after cancellation of zero coefficients. -/
@[expose] public section
noncomputable section
open Finset Module Real Polynomial Filter Topology
namespace SpechtRankSeparation.Point
variable {I : Type} [Fintype I]

theorem interpolation (D : ℕ) :
    ∃ (v w : Fin (D+1) → ℂ), (∀ i, v i ≠ 0) ∧
      ∀ p : ℂ[X], p.natDegree ≤ D → p.eval 0 = ∑ i, w i * p.eval (v i) := by
  let v := fun i : Fin (D+1) => ((i.val+1:ℕ):ℂ)
  have hi : Function.Injective v := by
    intro i j h
    exact Fin.ext (Nat.succ.inj (Nat.cast_injective h))
  refine ⟨v,fun i => (Lagrange.basis univ v i).eval 0,fun i =>
    Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _),?_⟩
  intro p hp
  have hd : p.degree < ↑(univ : Finset (Fin (D+1))).card := by
    rw [card_univ,Fintype.card_fin]
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le hp))
  have h := congrArg (Polynomial.eval (0:ℂ)) (Lagrange.eq_interpolate (s:=univ) (v:=v) hi.injOn hd)
  simpa only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,mul_comm] using h

def evaluate (p : I → I → I → ℂ[X]) (a : ℂ) : Array3 I :=
  fun x y z => (p x y z).eval a

theorem interpolation_price (φ : Point) (p : I → I → I → ℂ[X]) (D : ℕ)
    (hD : ∀ x y z, (p x y z).natDegree ≤ D)
    (r : ℝ) (_hr : 0 ≤ r) (h : ∀ a : ℂ, a ≠ 0 → φ.val (evaluate p a) ≤ r) (k : ℕ) :
    φ.val (evaluate p 0)^k ≤ (k*(D:ℝ)+1)*r^k := by
  obtain ⟨v,w,hv,hw⟩ := interpolation (k*D)
  let f := fun (l : Fin (k*D+1)) (x y z : Fin k → I) =>
    w l * powArray (evaluate p (v l)) k x y z
  have he : powArray (evaluate p 0) k = fun x y z => ∑ l, f l x y z := by
    funext x y z
    have hd : (∏ i, p (x i) (y i) (z i)).natDegree ≤ k*D := by
      apply (natDegree_prod_le _ _).trans
      simpa using sum_le_sum (s:=univ) fun i _ => hD (x i) (y i) (z i)
    simpa only [f,powArray,evaluate,eval_prod] using hw _ hd
  rw [← φ.pow_val,he]
  apply (φ.sum_le f).trans
  have hb (l : Fin (k*D+1)) : φ.val (f l) ≤ r^k := by
    refine (φ.scale (powArray (evaluate p (v l)) k) (w l)).trans ?_
    rw [φ.pow_val]
    exact pow_le_pow_left₀ (φ.nonneg _) (h _ (hv l)) _
  simpa using sum_le_sum (s:=univ) fun l _ => hb l

theorem limit_price {x r : ℝ} (hr : 0 ≤ r) (D : ℕ)
    (h : ∀ k : ℕ, x^k ≤ (k*(D:ℝ)+1)*r^k) : x ≤ r := by
  rcases hr.eq_or_lt with h₀|hr
  · simpa [← h₀] using h 1
  by_contra! hlt
  have hx := hr.trans hlt
  have hl : Tendsto (fun k : ℕ => log k / k + log ((D:ℝ)+1) / k) atTop (𝓝 0) := by
    simpa using log_nat_small.add (natCast_grows.const_div_atTop (log ((D:ℝ)+1)))
  have ha := log_lt_log hr hlt
  obtain ⟨k,hk,hk'⟩ := ((eventually_ge_atTop 1).and
    (hl.eventually (gt_mem_nhds (sub_pos.mpr ha)))).exists
  have hk₁ : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hu := (h k).trans (mul_le_mul_of_nonneg_right
    (show k*(D:ℝ)+1 ≤ k*(D+1:ℝ) by linarith) (pow_nonneg hr.le _))
  have hu' := log_le_log (by positivity) hu
  rw [log_pow,log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow] at hu'
  rw [← add_div,div_lt_iff₀ (by positivity : 0 < (k:ℝ))] at hk'
  linarith

theorem degeneration (φ : Point) (p : I → I → I → ℂ[X])
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ a : ℂ, a ≠ 0 → φ.val (evaluate p a) ≤ r) :
    φ.val (evaluate p 0) ≤ r := by
  let d := fun a : I × I × I => (p a.1 a.2.1 a.2.2).natDegree
  let D := univ.sup d
  have hd (x y z : I) : (p x y z).natDegree ≤ D := le_sup (f:=d) (mem_univ (x,y,z))
  exact limit_price hr D (φ.interpolation_price p D hd r hr h)

end SpechtRankSeparation.Point
