module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.VPVNP.PerronBounds
public import Mathlib.Algebra.Module.ZMod

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierMarkerSort

/-!
# Sparse histogram verification by sorted end markers

Use rows are tagged zero; each label has one end-marker row tagged one, with
a proposed position in the low bits. Padding is tagged by a separate high bit.
A single Batcher sort and local comparisons with hardwired output positions
certify all the proposed ranks simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

open VPVNP.VerifierNetwork ParseBatchVerifier ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

variable {U P : Type*} {a b : ℕ}

/-- Binary use labels followed by one guessed rank word per possible label. -/
abbrev MarkerPins (U : Type*) (a b : ℕ) := (U × Fin a) ⊕ (Fin (2^a) × Fin b)

/-- The numerical label obtained by reading the bits of one occurrence. -/
noncomputable def readLabel (z : MarkerPins U a b → Bool) (u : U) : Fin (2^a) :=
  numberWords a (fun j => z (.inl (u,j)))

private def zeroCode (w : ℕ) : Fin (2^w) := ⟨0, Nat.two_pow_pos _⟩

private noncomputable def prepare (row : Rows U (2^a) P) :
    Fin ((b+1+a)+1) → Expr (MarkerPins U a b) :=
  match row with
  | .inl u => word (.const false) (fun j => .input (.inl (u,j))) (.const false)
      (fun _ => .const false)
  | .inr (.inl i) => word (.const false) (fun j => .const ((numberWords a).symm i j)) (.const true)
      (fun j => .input (.inr (i,j)))
  | .inr (.inr _) => word (.const true) (fun j => .const ((numberWords a).symm (zeroCode a) j))
      (.const false) (fun _ => .const false)

private noncomputable def rowWord (z : MarkerPins U a b → Bool) :
    Rows U (2^a) P → Fin ((b+1+a)+1) → Bool
  | .inl u => word false (fun j => z (.inl (u,j))) false (fun _ => false)
  | .inr (.inl i) => word false ((numberWords a).symm i) true (fun j => z (.inr (i,j)))
  | .inr (.inr _) => word true ((numberWords a).symm (zeroCode a)) false (fun _ => false)

private theorem prepare_eval (row : Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (fun j => (prepare row j).eval z) = rowWord z row := by
  rcases row with u | i | p <;> exact word_map (StatementCircuit.Expr.eval z) ..

private theorem word_size {σ : Type*} {a b : ℕ} (p m : Expr σ) (l : Fin a → Expr σ)
    (v : Fin b → Expr σ) (hp : p.size = 1) (hm : m.size = 1) (hl : ∀ i, (l i).size = 1)
    (hv : ∀ i, (v i).size = 1) (j : Fin ((b+1+a)+1)) : (word p l m v j).size = 1 := by
  have he := word_map StatementCircuit.Expr.size p l m v
  have hc : word (1 : ℕ) (fun _ : Fin a => 1) 1 (fun _ : Fin b => 1) = fun _ => 1 := by
    have hz := word_map (fun _ : Unit => (1 : ℕ)) () (fun _ : Fin a => ()) () (fun _ : Fin b => ())
    exact hz.symm
  change (StatementCircuit.Expr.size ∘ word p l m v) j = _
  rw [he, hp, hm, show StatementCircuit.Expr.size ∘ l = fun _ => 1 from funext hl,
    show StatementCircuit.Expr.size ∘ v = fun _ => 1 from funext hv, hc]

private theorem prepare_size (row : Rows U (2^a) P) (j : Fin ((b+1+a)+1)) :
    (prepare row j).size = 1 := by
  rcases row with u | i | p <;> exact word_size _ _ _ _ rfl rfl (fun _ => rfl) (fun _ => rfl) j

private theorem row_key (z : MarkerPins U a b → Bool) (row : Rows U (2^a) P) :
    value (rowWord z row) / 2^b = key (readLabel z) row := by
  rcases row with u | i | p
  · simp [rowWord, word_key, key, readLabel, numberWords]
  · simp [rowWord, word_key, key]
  · simp [rowWord, word_key, key, zeroCode]

private noncomputable def positionCheck (i : Fin (2^b)) : Expr (Pins b ((b+1+a)+1)) :=
  .or (.not (.input (i, tagPin a b))) <| every (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i, positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit)

private theorem positionCheck_eval (i : Fin (2^b)) (z : Pins b ((b+1+a)+1) → Bool) :
    (positionCheck i).eval z = true ↔
      z (i,tagPin a b) = true → value (fun j => z (i,positionPin a b j)) = i.val := by
  have bitCheck (j : Fin b) :
      (if (numberWords b).symm i j then (.input (i,positionPin a b j) : Expr _)
        else .not (.input (i,positionPin a b j))).eval z = true ↔
        z (i,positionPin a b j) = (numberWords b).symm i j := by
    cases (numberWords b).symm i j <;> simp [StatementCircuit.Expr.eval]
  have whole : (∀ j, z (i,positionPin a b j) = (numberWords b).symm i j) ↔
      value (fun j => z (i,positionPin a b j)) = i.val := by
    rw [← value_encode i, (value_injective b).eq_iff, funext_iff]
  cases h : z (i,tagPin a b) <;> simp [positionCheck, StatementCircuit.Expr.eval, every_eval, h, bitCheck, whole]

private theorem positionCheck_size (i : Fin (2^b)) : (positionCheck (a := a) i).size ≤ 3*b+4 := by
  apply Nat.le_trans ?_ (Nat.le_refl _)
  have hs := every_size (fun j : Fin b =>
    let bit : Expr (Pins b ((b+1+a)+1)) := .input (i,positionPin a b j)
    if (numberWords b).symm i j then bit else .not bit) 2 (fun j => by split <;> simp [StatementCircuit.Expr.size])
  dsimp [positionCheck, StatementCircuit.Expr.size] at *
  omega

variable [Fintype U] [Fintype P]

/-- The physical histogram sorting circuit checks all ranks with one sorting network. -/
noncomputable def markerFrame (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    Frame (MarkerPins U a b) Unit :=
  let raw := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  ((phases b le_rfl raw).step positionCheck).step (fun _ => every fun i => .input i)

omit [Fintype P] in
private theorem rowFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool)
    (i : Fin (2^b)) (j : Fin ((b+1+a)+1)) :
    ((Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)).eval z (i,j) =
      rowWord z (layout i) j := by
  have hi : (Frame.initial (id : MarkerPins U a b → MarkerPins U a b)).eval z = z :=
    funext fun v => Frame.initial_eval id z v
  simpa only [Frame.step_eval, hi] using congrFun (prepare_eval (layout i) z) j

/-- The guessed words passing the sorted-row checks are exactly the true marker ranks.
The permutation argument includes every copy of a repeated use row. -/
theorem markerFrame_eval (layout : Fin (2^b) ≃ Rows U (2^a) P) (z : MarkerPins U a b → Bool) :
    (markerFrame layout).eval z () = true ↔
      ∀ i : Fin (2^a), value (fun j => z (.inr (i,j))) = markerRank (readLabel z) i := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  let s := phases b le_rfl f
  obtain ⟨π, hπ⟩ := phases_order f z
  let e := π.trans layout
  have wire (i j) : s.eval z (i,j) = rowWord z (e i) j :=
    (hπ i j).trans (rowFrame_eval layout z (π i) j)
  have hs : Monotone (fun i => key (readLabel z) (e i)) := by
    intro i j hij
    change key (readLabel z) (e i) ≤ key (readLabel z) (e j)
    rw [← row_key z (e i), ← row_key z (e j)]
    apply Nat.div_le_div_right
    have ei : rowWord z (e i) = fun v => s.eval z (i,v) := (funext (wire i)).symm
    have ej : rowWord z (e j) = fun v => s.eval z (j,v) := (funext (wire j)).symm
    rw [ei, ej]
    exact phases_monotone f z hij
  change ((s.step positionCheck).step (fun _ : Unit => every fun i => .input i)).eval z () = true ↔ _
  simp only [Frame.step_eval, every_eval, StatementCircuit.Expr.eval, positionCheck_eval]
  constructor
  · intro h i
    let u := e.symm (.inr (.inl i))
    have hu : e u = .inr (.inl i) := e.apply_symm_apply _
    have step := h u
    simp only [wire, hu, rowWord, word_tag, true_implies, word_position] at step
    exact step.trans (marker_rank_eq (readLabel z) e hs i)
  · intro h i
    rcases hi : e i with u | l | p
    · simp [wire, hi, rowWord]
    · simp only [wire, hi, rowWord, word_tag, true_implies, word_position]
      exact (h l).trans ((marker_rank_eq (readLabel z) e hs l).symm.trans
        (congrArg Fin.val (e.symm_apply_eq.mpr hi.symm)))
    · simp [wire, hi, rowWord]

omit [Fintype P] in
/-- The sole sort and all surrounding scans charge a polynomial in word width
per row. No loop over all parameters is performed for any occurrence. -/
theorem markerFrame_size (layout : Fin (2^b) ≃ Rows U (2^a) P) :
    (markerFrame layout).size ≤ 2^b * ((b+1+a+1) + b^2*(24*(b+1+a+1)+1) + (3*b+4)+2) + 1 := by
  let f := (Frame.initial id).step (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2)
  have h₁ := Frame.step_size_le (Frame.initial id) (fun ij : Pins b ((b+1+a)+1) => prepare (layout ij.1) ij.2) 1
    (fun ij => (prepare_size _ _).le)
  change f.size ≤ _ at h₁
  simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, mul_one] at h₁
  have h₂ := phases_size b le_rfl f
  have h₃ := Frame.step_size_le (phases b le_rfl f) positionCheck (3*b+4) (fun i => positionCheck_size i)
  have h₄ := Frame.step_size_le ((phases b le_rfl f).step positionCheck) (fun _ : Unit => every fun i => .input i)
    (2 * 2^b + 1) (fun _ => every_size _ 1 (fun _ => le_rfl))
  simp only [Fintype.card_fin, Fintype.card_unit, one_mul] at h₃ h₄
  change _ ≤ _ at h₄
  exact h₄.trans (by nlinarith only [h₁,h₂,h₃])

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierCountEquations

/-! # Recovering occurrence counts from all sorted marker ranks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchCounts

/-- When the ranks are the true positions of the sorted end markers, their arithmetic
equations determine the histogram uniquely, including keys with no occurrences. -/
theorem rankEquations_markerRank_iff {U : Type*} [Fintype U] {k : ℕ}
    (label : U → Fin k) (count : Fin k → ℕ) :
    RankEquations (markerRank label) count ↔ count = useCount label := by
  cases k with
  | zero =>
    exact ⟨fun _ => Subsingleton.elim _ _, fun _ i => i.elim0⟩
  | succ k =>
    rw [rankEquations_succ_iff]
    simp only [markerRank_zero, markerRank_succ, Nat.add_left_cancel_iff]
    constructor
    · rintro ⟨h₀, hs⟩
      funext i
      exact Fin.cases h₀.symm (fun j => (hs j).symm) i
    · rintro rfl
      exact ⟨rfl, fun _ => rfl⟩

end ParseBatchCounts

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchMixtureSelection

/-!
# Choosing all weighted slices at once

For each possible highest nonzero coefficient of the weighted equations and each
graph coordinate, an incidence relation gives a nonzero equation in that coordinate
and the slice scalars. One nonzero coefficient of each such equation suffices: away
from its zeros every coordinate has only finitely many choices. This produces a finite
intersection with precisely as many slices as there are parameters.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {E K I S : Type*} [Field E] [Fintype E] [Field K] [Fintype I] [Fintype S] {h : ℕ}

/-- Choose a grid point at which all the relations retain a nonzero univariate
coefficient. The resulting coordinate-root conditions allow only finitely many
graph points in each stratum. -/
theorem finite_coordinate_strata (embed : E →+* K) (W : S → I → MvPolynomial (Fin (h+1)) K)
    (D : ℕ) (hne : ∀ r i, W r i ≠ 0) (hdeg : ∀ r i, (W r i).totalDegree ≤ D)
    (hsize : Fintype.card S * Fintype.card I * D < Fintype.card E) :
    ∃ a : Fin h → E, (⋃ r : S, {v : I → K |
      ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}).Finite := by
  classical
  let U (j : S × I) := finSuccEquiv K h (W j.1 j.2)
  have hU (j) : U j ≠ 0 := (map_ne_zero_iff _ (finSuccEquiv K h).injective).mpr (hne j.1 j.2)
  let c (j : S × I) := (U j).leadingCoeff
  have hc (j) : c j ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (hU j)
  have hd (j) : (c j).totalDegree ≤ D := by
    have hj := totalDegree_coeff_finSuccEquiv_add_le (W j.1 j.2) (U j).natDegree (hc j)
    exact (Nat.le_add_right _ _).trans (hj.trans (hdeg ..))
  let en := (Fintype.equivFin (S × I)).symm
  have hs : (∑ j, (c (en j)).totalDegree) < Fintype.card E := by
    apply lt_of_le_of_lt (Finset.sum_le_sum (fun j _ => hd (en j)))
    simpa [Fintype.card_prod] using hsize
  obtain ⟨a, ha⟩ := exists_constants_avoiding embed (fun j => c (en j)) (fun j => hc _) hs
  refine ⟨a, Set.finite_iUnion fun r => ?_⟩
  let Q (i : I) := Polynomial.map (eval (embed ∘ a)) (U (r,i))
  have hQ (i) : Q i ≠ 0 := by
    intro hz
    have he := congrArg (fun P : Polynomial K => P.coeff (U (r,i)).natDegree) hz
    apply ha (en.symm (r,i))
    rw [en.apply_symm_apply]
    change eval (embed ∘ a) ((U (r,i)).coeff (U (r,i)).natDegree) = 0
    simpa only [Q, Polynomial.coeff_map, Polynomial.coeff_zero] using he
  let roots (i : I) := {x : K | (Q i).IsRoot x}
  have (i : I) : Finite (roots i) := Set.finite_coe_iff.mpr <| Polynomial.finite_setOfPred_isRoot (hQ i)
  let V := {v : I → K | ∀ i, eval (Fin.cons (v i) (embed ∘ a)) (W r i) = 0}
  let f (v : V) (i : I) : roots i :=
    ⟨v.val i, by change (Q i).eval (v.val i) = 0; simpa only [eval_eq_eval_mv_eval'] using v.prop i⟩
  apply Set.finite_coe_iff.mp
  exact Finite.of_injective f (fun v w e => Subtype.ext (funext fun i => congrArg Subtype.val (congrFun e i)))

omit [Fintype I] in
/-- At a point outside the base fiber, the weighted polynomial has a unique
positive top degree whenever the selected scalar tuple consists of roots.
Truncating there gives exactly the equations used by the incidence algebra. -/
theorem top_stratum_of_roots {B : ℕ} (F : Polynomial (MvPolynomial I K)) (v : I → K)
    (a : Fin h → K) (hh : 0 < h) (hF : F.natDegree ≤ B)
    (hv : F.map (eval v) ≠ 0) (hroot : ∀ j, (F.map (eval v)).eval (a j) = 0) :
    ∃ r : Fin B, eval v (F.coeff (r.val+1)) ≠ 0 ∧
      ∀ j, eval v (F.coeff (r.val+1)) * (a j)^(r.val+1) +
        ∑ i : Fin (r.val+1), eval v (F.coeff i.val) * (a j)^i.val = 0 := by
  let P := F.map (eval v)
  have hpos : P.natDegree ≠ 0 := by
    intro hz
    have h := hroot ⟨0, hh⟩
    change P.eval _ = 0 at h
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.eval_C] at h
    exact hv ((Polynomial.eq_C_of_natDegree_eq_zero hz).trans (by simp [h]))
  have hle : P.natDegree ≤ B := (Polynomial.natDegree_map_le ..).trans hF
  let r : Fin B := ⟨P.natDegree-1, by omega⟩
  have he : r.val+1 = P.natDegree := by dsimp [r]; omega
  refine ⟨r, ?_, fun j => ?_⟩
  · rw [he, ← Polynomial.coeff_map]
    exact Polynomial.leadingCoeff_ne_zero.mpr hv
  · have hz := hroot j
    change P.eval (a j) = 0 at hz
    rw [Polynomial.eval_eq_sum_range, ← he, Finset.sum_range_succ] at hz
    rw [← Fin.sum_univ_eq_sum_range] at hz
    simpa only [P, Polynomial.coeff_map, add_comm] using hz

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchIncidenceRelation

/-!
# Bounded relations on the incidence strata of the weighted slices

On the stratum where the slice polynomial has leading coefficient `G ≠ 0`,
the `h` slice scalars are roots of a fixed polynomial in one variable.
Reducing powers of each root independently and applying a monomial count to
the rational parametrization of the graph gives a bounded equation relating
the roots to any one graph coordinate. The equation remains valid at graph
points where the original chart denominator vanishes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open MvPolynomial

variable {I K L : Type*} [Field K] [Field L] [Algebra K L] {h r d : ℕ}

private noncomputable def boxDegree {m k : ℕ} (u : Fin m → Fin (k+1)) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (u i).val

private theorem boxDegree_injective {m k : ℕ} : Function.Injective (boxDegree (m := m) (k := k)) := by
  intro u v e
  exact funext fun i => Fin.ext (DFunLike.congr_fun e i)

/-- A graph coordinate on a root incidence stratum satisfies a nonzero
equation with the selected roots. The cutoff depends on the number of
parameters, the root degree and the chart degree. -/
theorem exists_root_relation (z : Fin h → L) (g : I → L)
    (den : MvPolynomial (Fin h) K) (num : I → MvPolynomial (Fin h) K)
    (hden : aeval z den ≠ 0) (hd : den.totalDegree ≤ d) (hn : ∀ i, (num i).totalDegree ≤ d)
    (hg : ∀ i, g i * aeval z den = aeval z (num i))
    (w G : MvPolynomial I K) (f : Fin (r+1) → MvPolynomial I K)
    (hw : w.totalDegree ≤ 1) (hG : G.totalDegree ≤ 1) (hf : ∀ i, (f i).totalDegree ≤ 1) :
    ∃ W : MvPolynomial (Fin (h+1)) K, W ≠ 0 ∧ W.totalDegree ≤ (h+1)*radius h (r+1) d ∧
      ∀ (v : I → K) (a : Fin h → K),
        (∀ p : MvPolynomial I K, aeval g p = 0 → eval v p = 0) → eval v G ≠ 0 →
        (∀ j, eval v G * (a j)^(r+1) + ∑ i, eval v (f i) * (a j)^i.val = 0) →
        eval (Fin.cons (eval v w) a) W = 0 := by
  classical
  let k := radius h (r+1) d
  let b := (h+1)*k
  let slot (u : Fin (h+1) → Fin (k+1)) (l : Fin h → Fin (r+1)) := monomialSlot w G f u l
  have hslot (u l) : (slot u l).totalDegree ≤ b := degree_monomialSlot w G f hw hG hf u l
  let table u l := clearedSubstitution den num b (slot u l)
  have htable u l : (table u l).totalDegree ≤ b*d := clearedSubstitution_degree den num hd hn _ (hslot u l)
  obtain ⟨c, ⟨u₀, hu₀⟩, hc⟩ := exists_slot_relation h (r+1) d table htable
  let W : MvPolynomial (Fin (h+1)) K := ∑ u, monomial (boxDegree u) (c u)
  have hW : W ≠ 0 := by
    intro hz
    have hc₀ := congrArg (fun p : MvPolynomial (Fin (h+1)) K => p.coeff (boxDegree u₀)) hz
    exact hu₀ (by simpa [W, coeff_sum, coeff_monomial, boxDegree_injective.eq_iff] using hc₀)
  have hWd : W.totalDegree ≤ b := by
    apply totalDegree_finsetSum_le
    intro u _
    apply (totalDegree_monomial_le ..).trans
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
    have hle := Finset.sum_le_sum (s := Finset.univ) (fun i _ => Nat.le_of_lt_succ (u i).isLt)
    simpa [boxDegree, b] using hle
  have hgraph (l : Fin h → Fin (r+1)) : aeval g (∑ u, c u • slot u l) = 0 := by
    have h := congrArg (aeval z) (hc l)
    have hmap (u) : aeval z (table u l) = aeval g (slot u l) * (aeval z den)^b :=
      eval_clearedSubstitution z g den num hg _ (hslot u l)
    have he : aeval z (∑ u, c u • table u l) =
        aeval g (∑ u, c u • slot u l) * (aeval z den)^b := by
      simp only [map_sum, map_smul, hmap, Finset.sum_mul, smul_mul_assoc]
    rw [he, map_zero] at h
    exact (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ hden)
  refine ⟨W, hW, hWd, ?_⟩
  intro v a hv hunit hroots
  have hzero (l : Fin h → Fin (r+1)) : ∑ u, c u * eval v (slot u l) = 0 := by
    simpa [map_sum, smul_eq_C_mul] using hv _ (hgraph l)
  let point : Fin (h+1) → K := Fin.cons (eval v w) a
  have hWval : eval point W = ∑ u, c u * ∏ j, point j ^ (u j).val := by
    simp only [W, map_sum, eval_monomial]
    apply Finset.sum_congr rfl
    intro u _
    rw [Finsupp.prod_fintype _ _ (fun j => pow_zero (point j))]
    rfl
  have hrow (u : Fin (h+1) → Fin (k+1)) :
      eval v G^(h*k) * (∏ j, point j^(u j).val) =
        ∑ l : Fin h → Fin (r+1), eval v (slot u l) * ∏ i, (a i)^(l i).val := by
    simp only [slot, map_monomialSlot]
    exact (sum_monomialSlot (eval v w) (eval v G) (eval v ∘ f) u a hroots).symm
  apply (mul_eq_zero.mp (show (eval v G)^(h*k) * eval point W = 0 from ?_)).resolve_left (pow_ne_zero _ hunit)
  rw [hWval, Finset.mul_sum]
  calc
    _ = ∑ u, c u * (eval v G^(h*k) * ∏ j, point j^(u j).val) := by
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l : Fin h → Fin (r+1), (∑ u, c u * eval v (slot u l)) * ∏ i, (a i)^(l i).val := by
      simp only [hrow, Finset.mul_sum, Finset.sum_mul, ← mul_assoc]
      exact Finset.sum_comm
    _ = 0 := by simp only [hzero, zero_mul, Finset.sum_const_zero]

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchGraphBadLocus

/-! # Exceptional hypersurfaces for the projective graph chart

Use the manuscript's chart of the graph itself as the source. The defining polynomial
identity remains valid on all points of its closed graph, including the parameter
boundary. The input to the final avoidance step is an explicit bound for the exceptional
function and the chosen map on that graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {I K : Type*} [Field K] {m d e : ℕ}

/-- Coordinate values in the generic field of a standard projective chart. -/
noncomputable def graphValues (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m)) :
    Option (Fin m) ⊕ I → ParameterField (Fin m) K :=
  Sum.elim (fun j => homogeneousParameters (Fin m) K j / homogeneousParameters (Fin m) K k)
    (fun i => genericTable Y (X i))

/-- Generic affine input coordinates of the polynomial table. -/
noncomputable def affineParameter (m : ℕ) (K : Type*) [Field K] (j : Fin m) :
    ParameterField (Fin m) K := algebraMap _ _ (X j : MvPolynomial (Fin m) K)

/-- Evaluation at the generic parameters is the fraction-field inclusion. -/
theorem eval_affineParameter (p : MvPolynomial (Fin m) K) :
    aeval (affineParameter m K) p = algebraMap _ (ParameterField (Fin m) K) p := by
  let inc := IsScalarTower.toAlgHom K (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have h : aeval (affineParameter m K) = inc := by ext j; simp [inc, affineParameter]
  exact AlgHom.congr_fun h p

/-- In a graph chart all ratios and outputs have one denominator of degree at most one
and numerators of degree at most one more than the table degree. -/
theorem graphValues_rational (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) :
    ∃ (den : MvPolynomial (Fin m) K) (num : Option (Fin m) ⊕ I → MvPolynomial (Fin m) K),
      aeval (affineParameter m K) den ≠ 0 ∧ den.totalDegree ≤ 1 ∧
      (∀ j, (num j).totalDegree ≤ d+1) ∧ ∀ j,
      graphValues Y k j * aeval (affineParameter m K) den = aeval (affineParameter m K) (num j) := by
  let u : Option (Fin m) → MvPolynomial (Fin m) K := fun j => j.elim 1 X
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hu (j) : inc (u j) = homogeneousParameters (Fin m) K j := by
    cases j <;> simp [inc, u, homogeneousParameters]
  have hn (j) : inc (u j) ≠ 0 := by
    apply (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr
    cases j <;> simp [u]
  have hd (j) : (u j).totalDegree ≤ 1 := by cases j <;> simp [u]
  refine ⟨u k, Sum.elim u (fun i => Y i * u k), by rw [eval_affineParameter]; exact hn k, hd k, ?_, ?_⟩
  · rintro (j | i)
    · exact (hd j).trans (by omega)
    · exact (totalDegree_mul ..).trans (Nat.add_le_add (hY i) (hd k))
  · rintro (j | i)
    · simp only [eval_affineParameter, Sum.elim_inl, graphValues]
      change _ / _ * inc (u k) = inc (u j)
      rw [← hu, ← hu, div_mul_cancel₀ _ (hn k)]
    · simp only [eval_affineParameter, Sum.elim_inr, graphValues, genericTable, RingHom.comp_apply,
        eval₂Hom_X', map_mul]

/-- An explicit bounded target equation avoids the image of the zero locus of `δ`
on the entire graph chart. It suffices to check `δ` at the generic chart parameters. -/
theorem graphChart_bad_locus [Infinite K] (Y : I → MvPolynomial (Fin m) K) (k : Option (Fin m))
    (hY : ∀ i, (Y i).totalDegree ≤ d) (δ : MvPolynomial (Option (Fin m) ⊕ I) K)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) K) (hδ : graphChartMap Y k δ ≠ 0)
    (hδd : δ.totalDegree ≤ e) (hψd : ∀ j, (ψ j).totalDegree ≤ e) :
    ∃ f : MvPolynomial (Fin m) K, f ≠ 0 ∧ f.totalDegree ≤ perronSimplexBound (m+1) (e*(d+1)+1) ∧
      ∃ q : MvPolynomial (Option (Fin m) ⊕ I) K, graphChartMap Y k (aeval ψ f - δ*q) = 0 := by
  have eq (p : MvPolynomial (Option (Fin m) ⊕ I) K) :
      aeval (graphValues Y k) p = graphChartMap Y k p := by rw [← graphChartAlgHom_toRingHom]; rfl
  obtain ⟨den, num, hd, hdd, hn, hg⟩ := graphValues_rational Y k hY
  obtain ⟨f, hf, hfd, q, he⟩ := rational_chart_bad_locus (affineParameter m K) (graphValues Y k)
    den num hd (hdd.trans (by omega)) hn hg δ ψ (eq δ ▸ hδ) hδd hψd
  exact ⟨f, hf, hfd, q, (eq _) ▸ he⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchRationalDegree

/-!
# Separating equations for rational charts

Polynomial cone normalization reduces effective separation for rational parametrizations
with a common denominator to effective separation for a polynomial map. The degree
bound depends on the parameter dimension and degrees, independently of the number of
output coordinates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K ι : Type*} [Field K] [Infinite K] [Fintype ι] {h : ℕ}

omit [Infinite K] in
private theorem eval_generic (b : MvPolynomial (Fin h) K) :
    eval₂ (algebraMap K (ParameterField (Fin h) K))
      (fun j => algebraMap _ _ (X j : MvPolynomial (Fin h) K)) b = algebraMap _ _ b := by
  let inc := algebraMap (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)
  change eval₂Hom _ (fun j => inc (X j)) b = inc b
  exact RingHom.congr_fun (MvPolynomial.ringHom_ext
    (fun r => by simp [inc, IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) (ParameterField (Fin h) K)])
    (fun j => by simp)) b

omit [Fintype ι] in
private theorem cone_zero_of_relation (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (hb : b ≠ 0) (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) :
    aeval (coneTable b a) (coneEquation p) = 0 := by
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hi : Function.Injective inc := IsFractionRing.injective _ _
  have hscalar : inc.comp C = algebraMap K L := by
    ext k; exact (IsScalarTower.algebraMap_apply K (MvPolynomial (Fin h) K) L k).symm
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc hi).mpr hb
  have hbase : aeval (fun j : Option ι => j.elim b a) (coneEquation p) = 0 := by
    apply hi
    rw [map_zero, MvPolynomial.map_aeval]
    change eval₂Hom (inc.comp C) (fun i => inc (i.elim b a)) (coneEquation p) = 0
    have hc (j : Option ι) : inc (j.elim b a) = j.elim (inc b) (inc ∘ a) := by cases j <;> rfl
    simp_rw [hc]
    rw [hscalar, coe_eval₂Hom, eval_coneEquation _ _ _ _ hden]
    change inc b ^ p.totalDegree * aeval (fun i => inc (a i) / inc b) p = 0
    rw [hp, mul_zero]
  apply MvPolynomial.funext
  intro y
  let s := y 0
  let x := fun j : Fin h => y j.succ
  have hy : y = Fin.cons s x := (Fin.cons_self_tail y).symm
  change eval₂ (RingHom.id K) y _ = _
  rw [hy, eval_coneTable]
  have hsc := eval_coneEquation_scale (RingHom.id K) p s
    (fun j : Option ι => eval₂ (RingHom.id K) x (j.elim b a))
  rw [hsc]
  have hx := congrArg (eval x) hbase
  rw [map_zero, MvPolynomial.map_aeval] at hx
  have hid : (eval x).comp (algebraMap K (MvPolynomial (Fin h) K)) = RingHom.id K := by
    ext k; simp
  rw [hid] at hx
  change eval₂ (RingHom.id K) (fun i => eval₂ (RingHom.id K) x (i.elim b a)) (coneEquation p) = 0 at hx
  rw [hx, mul_zero, map_zero]

/-- Effective separation of a rational image from a point, over an arbitrary infinite
field. The input relation may have arbitrary degree. -/
theorem bounded_rational_separator (b : MvPolynomial (Fin h) K)
    (a : ι → MvPolynomial (Fin h) K) (c : ι → K) {d : ℕ} (hb : b ≠ 0)
    (hbd : b.totalDegree ≤ d) (had : ∀ i, (a i).totalDegree ≤ d)
    (p : MvPolynomial ι K)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) /
      algebraMap _ _ b) p = 0) (hc : eval c p ≠ 0) :
    ∃ Q : MvPolynomial ι K, Q.totalDegree ≤ 2 * perronSimplexBound (h+2) (d+2) ∧
      aeval (fun i => algebraMap _ (ParameterField (Fin h) K) (a i) / algebraMap _ _ b) Q = 0 ∧
      eval c Q = 1 := by
  classical
  let L := ParameterField (Fin h) K
  let inc := algebraMap (MvPolynomial (Fin h) K) L
  have hden : inc b ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hb
  have he : eval (fun j : Option ι => j.elim 1 c) (coneEquation p) ≠ 0 := by
    change eval₂ (RingHom.id K) _ _ ≠ 0
    rw [eval_coneEquation _ _ _ _ one_ne_zero]
    simpa using hc
  obtain ⟨U, hU, hu, hpoint⟩ := bounded_separating_relation (coneTable b a)
    (fun j : Option ι => j.elim 1 c) (coneTable_degree b a hbd had) (coneEquation p)
    (cone_zero_of_relation b a hb p hp) he
  let u : Option ι → MvPolynomial ι K := fun j => j.elim 1 X
  refine ⟨aeval u U, (totalDegree_affine_substitution U u (fun j => by cases j <;> simp [u])).trans hU, ?_, ?_⟩
  · let rr (i : ι) := inc (a i) / inc b
    let x := fun j : Fin h => inc (X j)
    have hz := congrArg (eval₂Hom (algebraMap K L) (Fin.cons (inc b)⁻¹ x)) hu
    change eval₂ (algebraMap K L) _ (aeval (coneTable b a) U) = _ at hz
    rw [eval_coneTable, map_zero] at hz
    simp_rw [show ∀ f : MvPolynomial (Fin h) K, eval₂ (algebraMap K L) x f = inc f from eval_generic] at hz
    change aeval rr (aeval u U) = 0
    rw [← AlgHom.comp_apply, comp_aeval]
    change eval₂ (algebraMap K L) _ U = 0
    convert hz using 2
    funext j
    cases j with
    | none => simpa only [Option.elim, u, map_one] using (inv_mul_cancel₀ hden).symm
    | some i => simp [u, rr, div_eq_mul_inv, mul_comm]
  · rw [MvPolynomial.map_aeval]
    have e : (eval c).comp (algebraMap K (MvPolynomial ι K)) = RingHom.id K := by ext k; simp
    rw [e]
    have hs : (fun i => eval c (u i)) = fun j : Option ι => j.elim 1 c := by
      funext j; cases j <;> simp [u]
    rw [hs]
    exact hpoint

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchIncidenceBits

/-! # Field size for simultaneous incidence exclusions

For all strata and graph coordinates together, the number of excluded
hypersurfaces is at most the product of the slice polynomial degree and
the ambient graph dimension. Multiplying by the bound for each relation
preserves a singly exponential grid bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch.Incidence

open VPVNP

/-- A larger stratum degree only increases the allowed incidence box. -/
theorem radius_mono_stratum (h d : ℕ) {r B : ℕ} (hr : r ≤ B) :
    radius h r d ≤ radius h B d :=
  Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (max_le_max_right 1 hr)) h

/-- The bit length of the grid size bound is polynomial when the graph
dimension and stratum cutoff have polynomial bit length and the number
of independent parameters is polynomially bounded. -/
theorem polynomiallyBounded_clog_gridBound {h B coords d : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hB : PolynomiallyBounded fun n => Nat.clog 2 (B n))
    (hc : PolynomiallyBounded fun n => Nat.clog 2 (coords n))
    (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n)) :
    PolynomiallyBounded fun n => Nat.clog 2
      (B n * coords n * ((h n+1)*radius (h n) (B n) (d n))) := by
  have hs := (hh.add (.const 1)).clog
  have hone := (PolynomiallyBounded.const 1).clog
  have hm : PolynomiallyBounded fun n => Nat.clog 2 (max (B n) 1) :=
    (PolynomiallyBounded.clog_add hB hone).of_le fun n =>
      Nat.clog_mono_right 2 (by omega)
  have hr := PolynomiallyBounded.clog_pow (PolynomiallyBounded.clog_mul hm
    (PolynomiallyBounded.clog_add (PolynomiallyBounded.clog_mul hs hd) hone)) hh
  exact PolynomiallyBounded.clog_mul (PolynomiallyBounded.clog_mul hB hc)
    (PolynomiallyBounded.clog_mul hs hr)

end Branch.Incidence

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationClosure

/-!
# Characteristic-zero specialization of polynomial image closure

The separating-equation bound depends on the parameter dimension and coordinate
degree, independently of the target dimension. Thus Lemma 9.1 uses one prime for
the actual image-closure inclusion, with an explicit bit bound that can also
accommodate fixed arithmetic exclusions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial VPVNP.RadicalCertificate

/-- Sufficient cutoff for testing the ideal of the polynomial image, obtained by
the quantitative monic relation and graph argument. -/
def separatingDegree (h d : ℕ) : ℕ := 2 * perronSimplexBound (h + 1) (d + 1)

/-- A bounded list of degrees suffices to detect membership in the whole image closure.
The target coordinate dimension can exceed the number of parameters by any amount. -/
theorem mem_imageClosure_of_bounded_equations {ι σ K : Type*} [Finite ι] [Fintype σ]
    [Field K] [Infinite K] (Y : ι → MvPolynomial σ K) (c : ι → K) {d : ℕ}
    (hd : ∀ i, (Y i).totalDegree ≤ d)
    (hb : ∀ q : MvPolynomial ι K, q.totalDegree ≤ separatingDegree (Fintype.card σ) d →
      (∀ y ∈ polynomialImage Y, eval y q = 0) → eval c q = 0) :
    c ∈ imageClosure (polynomialImage Y) := by
  classical
  let := Fintype.ofFinite ι
  let e := Fintype.equivFin σ
  let Y' (i : ι) := rename e (Y i)
  have he : polynomialImage Y' = polynomialImage Y := polynomialImage_rename e Y
  have hd' (i : ι) : (Y' i).totalDegree ≤ d := (totalDegree_rename_le e _).trans (hd i)
  intro q hq
  by_contra hc
  have hq' : aeval Y' q = 0 := (vanishes_on_polynomialImage_iff _ _).1 (he.symm ▸ hq)
  obtain ⟨f, hdeg, hf, hfc⟩ := Branch.bounded_separating_relation Y' c hd' q hq' hc
  have hvan := (vanishes_on_polynomialImage_iff _ _).2 hf
  rw [he] at hvan
  exact one_ne_zero (hfc.symm.trans (hb f hdeg hvan))

/-- Lemma 9.1's image-closure transfer. From an integral point in the image closure
over any characteristic-zero field one obtains a single prime avoiding the prescribed
integer. The image-closure inclusion holds over every infinite field of that prime
characteristic, in particular over the algebraic closure of the residue field. -/
theorem exists_prime_preserving_imageClosure {ι σ E : Type*}
    [Finite ι] [Fintype σ] [Field E] [CharZero E] (Y : ι → MvPolynomial σ ℤ) (c : ι → ℤ)
    (d b e : ℕ) (z : ℤ) (hz : z ≠ 0) (hzbound : z.natAbs ≤ 2 ^ e)
    (hd : ∀ i, (Y i).totalDegree ≤ d) (hb : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (hc : Int.castRingHom E ∘ c ∈ imageClosure (polynomialImage
      (fun i => map (Int.castRingHom E) (Y i)))) :
    ∃ p : ℕ, p.Prime ∧ p ≤ 2 ^ primeExponent (Fintype.card σ) d
      (separatingDegree (Fintype.card σ) d) b e ∧ ¬ (p : ℤ) ∣ z ∧
      ∀ (K : Type*) [Field K] [CharP K p] [Infinite K],
        Int.castRingHom K ∘ c ∈ imageClosure (polynomialImage
          (fun i => map (Int.castRingHom K) (Y i))) := by
  obtain ⟨p, hp, hsize, hnot, hvan⟩ :=
    exists_prime_preserving_bounded_equations Y c d (separatingDegree (Fintype.card σ) d)
      b e z hz hzbound hd hb hc
  refine ⟨p, hp, hsize, hnot, ?_⟩
  intro K _ _ _
  apply mem_imageClosure_of_bounded_equations (d := d) _ _ _ (hvan K)
  exact fun i => (Finset.sup_mono (support_map_subset _ _)).trans (hd i)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationBits

/-!
# Polynomial bit length of the specialization prime

The determinant may have exponentially many binary digits. Its avoiding
prime has polynomially many, even for the effective separating-degree bound
obtained from a Perron relation. The size parameter here is the manuscript's
`M` in §9.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open VPVNP PolynomiallyBounded

/-- Polynomial parameter dimension and polynomial logarithms of the degree
and height allowances suffice for the row-specialization prime. -/
theorem polynomiallyBounded_primeExponent {h d D b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hD : PolynomiallyBounded fun n => Nat.clog 2 (D n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n) (D n) (b n) (e n) := by
  have ha := (clog_add (clog_mul hd hD) (.clog (.const 1))).mul hh
  exact ((PolynomiallyBounded.const 2).mul (ha.add
      (clog_add (clog_add (clog_add ha.clog (clog_mul hb hD)) he) (.clog (.const 2))))).add (.const 1)

/-- With the effective separating degree in `h+1` parameters, the resulting
prime exponent is still polynomially bounded. -/
theorem polynomiallyBounded_perron_primeExponent {h d b e : ℕ → ℕ}
    (hh : PolynomiallyBounded h) (hd : PolynomiallyBounded fun n => Nat.clog 2 (d n))
    (hb : PolynomiallyBounded fun n => Nat.clog 2 (b n))
    (he : PolynomiallyBounded fun n => Nat.clog 2 (e n)) :
    PolynomiallyBounded fun n => primeExponent (h n) (d n)
      (2 * RadicalCertificate.perronSimplexBound (h n + 1) (d n + 1)) (b n) (e n) := by
  apply polynomiallyBounded_primeExponent hh hd _ hb he
  exact PolynomiallyBounded.clog_mul (.clog (.const 2))
    (RadicalCertificate.polynomiallyBounded_clog_perronSimplexBound (hh.add (.const 1))
      (PolynomiallyBounded.clog_add hd (.clog (.const 1))))

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePins

/-!
# The matrix eigenvector identity at a Laurent branch

The functional in Lemma 10.1 takes absolute trace of the residue after multiplying
by the test differential. The local input to the matrix construction is exactly
the curve-coordinate Cartier identity (10.2) and the bound on the poles of the tests.
The regularity requirement is on the complete polynomial sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype ι] [Fintype β]
variable (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]
variable (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
variable (η₀ : LaurentSeries κ)

/-- Absolute trace of residue as an additive map on the branch. -/
noncomputable def traceResidueHom : LaurentSeries κ →+ ZMod p :=
  (Algebra.trace (ZMod p) κ).toAddMonoidHom.comp (HahnSeries.coeff.addMonoidHom (-1))

/-- The prime-field functional on the Laurent arrays used as finite tests. -/
noncomputable def testFunctional : Laurent σ E →ₗ[ZMod p] ZMod p :=
  ((traceResidueHom p).comp ((AddMonoidHom.mulRight η₀).comp (evaluate φ x t))).toZModLinearMap p

/-- Definition of the pin functional in the branch coordinate. -/
theorem testFunctional_apply (f : Laurent σ E) :
    testFunctional p φ x t η₀ f = tracedRes p (evaluate φ x t f * η₀) := rfl

variable [CharP κ p] [PerfectRing κ p]

/-- Compatibility (10.2) at one Frobenius power for the actual mixed coordinate algebra. -/
def CartierCompatibility (u : ℕ) (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) : Prop :=
  ∀ f : Mixed σ E,
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (mixedToLaurent f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (mixedEval φ x t f * η₀)

omit [Algebra (ZMod p) E] [Algebra (ZMod p) κ] in
private theorem compatibility_of_supported (u : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (root : E →+* E) (h : CartierCompatibility p φ x t η₀ u g root)
    (f : Laurent σ E) (hf : chartSupported f) :
    evaluate φ x t (extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) root
      (f * equationProduct (p ^ u) g)) * η₀ =
      cartier p u (evaluate φ x t f * η₀) := by
  have h' := h (restrictChart f)
  rwa [embed_restrictChart f hf] at h'

/-- The rows of (10.3) act on the traced residue pin as multiplication by the residue of
the complete regular polynomial, proving the eigenvector calculation of (10.1). -/
theorem eigenvector (B : Basis β (ZMod p) E) (L u : ℕ) (hq : 2 ≤ p ^ u)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E)
    (hCartier : CartierCompatibility p φ x t η₀ u g root)
    (A : Laurent σ E) (z : ZMod p)
    (hμ : ∀ μ ∈ A.coeff.support, μ none = 0 ∧ ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (hregular : 0 ≤ (evaluate φ x t A).order)
    (hvalue : (evaluate φ x t A).coeff 0 = algebraMap (ZMod p) κ z)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -((p ^ u : ℕ) : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    (∑ μ ∈ A.coeff.support, weights B H (p ^ u) (by omega) g root μ (A.coeff μ)) *ᵥ Ω =
      z • Ω := by
  let H := radius L (∑ j, (g j).totalDegree)
  let ℓ := testFunctional p φ x t η₀
  funext i
  let η := evaluate φ x t (test B i) * η₀
  have hi : chartSupported (test B i) :=
    chartSupported_single i.2.val (B i.1) fun j => (i.2.property.2 j).1
  have row (μ : Exponent σ) (hmem : μ ∈ A.coeff.support) :
      (weights B H (p ^ u) (by omega) g root μ (A.coeff μ) *ᵥ pin B H ℓ) i =
        traceResidueHom p (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) := by
    obtain ⟨ht, hpos⟩ := hμ μ hmem
    rw [weights_mul_pin B L (p ^ u) hq g root (A.coeff μ) μ ht hpos ℓ]
    change tracedRes p (evaluate φ x t (AddMonoidAlgebra.single μ (A.coeff μ) *
      extract (p ^ u) (by omega) root (test B i * equationProduct (p ^ u) g)) * η₀) = _
    have hTest : chartSupported (extract (p ^ u) (by omega) root
        (test B i * equationProduct (p ^ u) g)) :=
      chartSupported_extracted_test L _ hq g root (B i.1) i.2.val i.2.property
    rw [evaluate_mul φ x t _ _ (chartSupported_single μ (A.coeff μ) (fun j => (hpos j).1))
      hTest, mul_assoc,
      compatibility_of_supported p φ x t η₀ u g root hCartier (test B i) hi]
    rfl
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  calc
    _ = ∑ μ ∈ A.coeff.support, traceResidueHom p
        (evaluate φ x t (.single μ (A.coeff μ)) * cartier p u η) :=
      Finset.sum_congr rfl row
    _ = tracedRes p (evaluate φ x t A * cartier p u η) := by
      rw [← map_sum, ← Finset.sum_mul, ← map_sum]
      exact congrArg (fun f => traceResidueHom p (evaluate φ x t f * cartier p u η))
        (AddMonoidAlgebra.sum_coeff_single A)
    _ = _ := tracedRes_mul_cartier_of_regular p u _ η z hvalue hregular (hpole i)

/-- A trace-one polynomial test, of any initial degree, implies that a coordinate of
the fixed finite pin vector is nonzero. Only this proof chooses a larger Frobenius power. -/
theorem nonzero_of_trace_one (B : Basis β (ZMod p) E) (L : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (root : ℕ → (E →+* E))
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g (root u))
    (f : Mixed σ E) (hf : tracedRes p (mixedEval φ x t f * η₀) = 1) :
    ∃ i, pin B (radius L (∑ j, (g j).totalDegree)) (testFunctional p φ x t η₀) i ≠ 0 := by
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  obtain ⟨u, hu, hbox⟩ := exists_large_extraction hp L g (mixedToLaurent f) (chartSupported_embed f)
  let f' := extract (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) (root u)
    (mixedToLaurent f * equationProduct (p ^ u) g)
  apply exists_nonzero_pin B _ _ f' (hbox (root u))
  rw [testFunctional_apply, show evaluate φ x t f' * η₀ = cartier p u (mixedEval φ x t f * η₀)
    from hCartier u hu f, tracedRes_cartier, hf]
  exact one_ne_zero

end ResiduePins

end BorderVNP
end Computability
end OAI

end
