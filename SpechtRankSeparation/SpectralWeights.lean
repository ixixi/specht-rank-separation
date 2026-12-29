module
public import SpechtRankSeparation.SpectralLimit
public import SpechtRankSeparation.OrderPoint

/-! The two degenerations used by the active and finite constructions. -/
@[expose] public section
noncomputable section
open Finset Polynomial
namespace SpechtRankSeparation.Point

def symbol (w : ℤ) (c : ℂ) := C c * X ^ w.toNat

theorem symbol_zero {w : ℤ} {c t : ℂ} (h : Order.lower w c t) :
    (symbol w c).eval 0 = t := by
  rw [← h.2]
  by_cases hc : c = 0
  · simp [symbol,hc]
  by_cases hw : w = 0
  · simp [symbol,hw]
  have hp : w.toNat ≠ 0 := by have := h.1 hc; omega
  simp [symbol,hw,zero_pow hp]

theorem symbol_eval {w : ℤ} {c t : ℂ} (h : Order.lower w c t) (a : ℂ) :
    (symbol w c).eval a = c * a ^ w := by
  by_cases hc : c = 0
  · simp [symbol,hc]
  rw [symbol,eval_mul,eval_C,eval_pow,eval_X,← zpow_natCast,Int.toNat_of_nonneg (h.1 hc)]

variable {A E I : Type} [Fintype A] [Fintype I] (φ : Point)
  {r : ℝ} {t : Array3 E} {u : Array3 A}

theorem weighted (h : φ.AtMost t r) (X Y Z : A → Wire E I)
    (H : Weighted t u X Y Z) : φ.val u ≤ Fintype.card I * r := by
  let f := fun x y z => t (X x).val (Y y).val (Z z).val
  let phase := fun i x y z => (X x).phase i * ((Y y).phase i * (Z z).phase i) * f x y z
  let p := fun x y z => symbol ((X x).weight + (Y y).weight + (Z z).weight)
    (∑ i, phase i x y z)
  have he : evaluate p 0 = u := by
    funext x y z
    exact symbol_zero (H x y z)
  have hr := (φ.nonneg f).trans (h (fun x => (X x).val) (fun y => (Y y).val) (fun z => (Z z).val))
  rw [← he]
  apply φ.degeneration p (by positivity)
  intro a ha
  let F := fun i x y z => ((X x).phase i * a^(X x).weight) *
    ((Y y).phase i * a^(Y y).weight) * ((Z z).phase i * a^(Z z).weight) * f x y z
  have hF : evaluate p a = fun x y z => ∑ i, F i x y z := by
    funext x y z
    change (p x y z).eval a = _
    rw [show (p x y z).eval a = (∑ i, phase i x y z)*a^((X x).weight+(Y y).weight+(Z z).weight)
      from symbol_eval (H x y z) a,zpow_add₀ ha,zpow_add₀ ha,sum_mul]
    exact sum_congr rfl fun i _ => by unfold F phase; ring
  rw [hF]
  apply (φ.sum_le F).trans
  have hl (i : I) : φ.val (F i) ≤ r :=
    (φ.select f id id id (fun x => (X x).phase i * a^(X x).weight)
      (fun y => (Y y).phase i * a^(Y y).weight)
      (fun z => (Z z).phase i * a^(Z z).weight)).trans
      (h (fun x => (X x).val) (fun y => (Y y).val) (fun z => (Z z).val))
  simpa using sum_le_sum (s:=univ) fun i _ => hl i

theorem stacked (h : φ.AtMost t r) (X Y Z : I → A → Order.Map E)
    (H : Order.stackLimit t u X Y Z) : φ.val u ≤ Fintype.card I * r := by
  obtain ⟨f,hF,hu⟩ := H
  rw [← show (fun x y z => ∑ i, f i x y z) = u from funext fun x =>
    funext fun y => funext fun z => hu x y z]
  apply (φ.sum_le f).trans
  suffices ∀ i : I, φ.val (f i) ≤ r by
    simpa using sum_le_sum (s:=univ) fun i _ => this i
  intro i
  let g := fun x y z => t (X i x).val (Y i y).val (Z i z).val
  let p := fun x y z => symbol ((X i x).wt+(Y i y).wt+(Z i z).wt) (g x y z)
  have hg : φ.val g ≤ r := h (fun x => (X i x).val) (fun y => (Y i y).val) (fun z => (Z i z).val)
  have he : evaluate p 0 = f i := by
    funext x y z
    exact symbol_zero (hF i x y z)
  rw [← he]
  apply φ.degeneration p ((φ.nonneg g).trans hg)
  intro a ha
  refine le_trans (le_of_eq ?_) ((φ.select g id id id (fun x => a^(X i x).wt)
    (fun y => a^(Y i y).wt) (fun z => a^(Z i z).wt)).trans hg)
  apply congrArg φ.val
  funext x y z
  change (p x y z).eval a = _
  rw [show (p x y z).eval a = g x y z * a^((X i x).wt+(Y i y).wt+(Z i z).wt)
    from symbol_eval (hF i x y z) a,zpow_add₀ ha,zpow_add₀ ha,id_eq,id_eq,id_eq,mul_comm]

theorem copies (L : Type) [Fintype L] (f : Array3 A) :
    φ.val (multi L f) = Fintype.card L * φ.val f := by
  classical
  rw [← φ.diagonal,← φ.tensor]
  unfold multi
  simp only [ite_mul,one_mul,zero_mul]

end SpechtRankSeparation.Point
