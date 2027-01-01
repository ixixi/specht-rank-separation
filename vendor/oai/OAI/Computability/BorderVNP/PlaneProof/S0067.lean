module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import OAI.Computability.BorderVNP.PlaneProof.S0048
public import Mathlib.Data.Fin.Rev
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0026
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import OAI.Computability.BorderVNP.PlaneProof.S0040

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierTreesAssembly

/-!
# Composing the structure and leaf verifiers

The root, interval and child-read checks have only raw records as inputs.
The leaf check also reads the external query. The conjunction rejects malformed
records before using any implication about the leaf labels on decoded records.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseRecords
open BorderVNP.ParseBatchLeaves (Inputs)
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n r : ℕ}

/-- Free bits of the structure verifier for one block. -/
abbrev RowPins (m g n : ℕ) (d : Fin n) := Fin (2*d.val+1) × BitSlot (recordWidth m g n)

/-- A single query and its raw preorder guesses. -/
abbrev TreePins (m g n : ℕ) (d : Fin n) := Inputs m g n (2*d.val+1)

/-- Apply the record-only verifier and the leaf multiset circuit to the same raw
bits, and conjoin their Boolean results. -/
noncomputable def checkTree (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    Frame (TreePins m g n d) Unit :=
  (Crossing.parallelFrame (shape.subst (Frame.initial Sum.inr))
    (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1)))).step
      fun _ => .and (.input (.inl ())) (.input (.inr ()))

/-- A raw assignment is structure-valid when its fields decode to a valid preorder block. -/
def Structure (d : Fin n) (h : Fin g) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Prop := ∃ rs, readBlock m g n (List.ofFn bs) = some rs ∧ Valid d h rs

/-- The entire one-tree test on arbitrary raw guesses. -/
theorem checkTree_eval (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (x : Fin m → Bool) (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (checkTree d shape).eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs := by
  let z : TreePins m g n d → Bool := Sum.elim x (fun ij => bs ij.1 ij.2)
  have hz : (Frame.initial (Sum.inr : RowPins m g n d → TreePins m g n d)).eval z =
      fun ij => bs ij.1 ij.2 := by funext ij; simp [z]
  change (checkTree d shape).eval z () = true ↔ _
  simp only [checkTree, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, hz, hs]
  constructor
  · rintro ⟨⟨rs, hd, hv⟩, hleaf⟩
    exact ⟨rs, hd, hv, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mp hleaf⟩
  · rintro ⟨rs, hd, hv, hl⟩
    exact ⟨⟨rs, hd, hv⟩, (ParseBatchLeaves.frame_eval_of_readBlock d x bs hd hm
      (Nat.le_pow_clog (by decide) _)).mpr hl⟩

/-- The shared gates of the structure and leaf circuits are each charged once. -/
theorem checkTree_size (d : Fin n) (shape : Frame (RowPins m g n d) Unit) :
    (checkTree d shape).size ≤ shape.size +
      (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size + 3 := by
  unfold checkTree
  apply (Frame.step_size_le _ _ 3 (by intro i; exact le_rfl)).trans
  simp

/-- External query ports and private raw record ports of the whole batch. -/
abbrev BatchPins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ (Fin r × RowPins m g n d)

/-- Boolean assignment to all external and private ports. -/
def batchInput (d : Fin n) (x : Fin r → Fin m → Bool) (bs : ParseBatch.Guess m g n r d) :
    BatchPins m g n r d → Bool :=
  Sum.elim (fun ij => x ij.1 ij.2) (fun ij => bs ij.1 ij.2.1 ij.2.2)

private def treeWire (d : Fin n) (i : Fin r) : TreePins m g n d → BatchPins m g n r d :=
  Sum.elim (fun j => .inl (i,j)) (fun j => .inr (i,j))

/-- Assemble one copy of the verifier per tree and conjoin all result bits. No new
private guesses are introduced. -/
theorem exists_batch_of_tree (d : Fin n) (h : Fin g)
    (tree : Frame (TreePins m g n d) Unit)
    (he : ∀ x bs, tree.eval (Sum.elim x (fun ij => bs ij.1 ij.2)) () = true ↔ CheckedBits d h x bs) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ 2 + r*(tree.size+2) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let one (i : Fin r) := tree.subst (Frame.initial (treeWire d i))
  obtain ⟨p, hp, hv⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin r => Unit) one
  let all (_ : Unit) := ParseBatchVerifier.every fun i : Fin r =>
    (.input ⟨i,()⟩ : Expr (Σ _ : Fin r, Unit))
  refine ⟨p.step all, ?_, ?_⟩
  · have ha : ∀ i, (all i).size ≤ 2*r+1 := fun _ =>
      ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl)
    have ht := Frame.step_size_le p all (2*r+1) ha
    simp only [one, Frame.subst_size, Frame.initial_size, zero_add, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hp
    simp only [Fintype.card_unit, one_mul] at ht
    rw [Nat.mul_add, Nat.mul_comm r 2]
    omega
  · intro x bs
    simp only [Frame.step_eval, all, ParseBatchVerifier.every_eval]
    change (∀ i, p.eval (batchInput d x bs) ⟨i,()⟩ = true) ↔ _
    simp_rw [hv]
    have hraw (i : Fin r) : (Frame.initial (treeWire (m := m) (g := g) d i)).eval (batchInput d x bs) =
        Sum.elim (x i) (fun ij => bs i ij.1 ij.2) := by
      funext j; cases j <;> simp [treeWire, batchInput]
    simp only [one, Frame.subst_eval, hraw, he, ParseBatch.Accepted]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierKeys

/-!
# Wiring the sparse counter to literal grammar records

The complete bit string is a parameter key. Only canonical grammar-label keys
are weighted, even though the counter accepts every binary word as a possible
key. Sorting lanes consist of the actual records, the end markers and enough
dummy rows to reach a power of two. Count bits are emitted at the fixed
parameter addresses in least-significant-bit order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP ParseRecords ParseBatchCounts ParseBatchSort ParseBatch

/-- Number of bits in a raw fixed-width parse record. -/
abbrev labelWidth (m g n : ℕ) := 2 + 6 * recordWidth m g n

/-- The fixed ordering of the fields used as sort-key bits. -/
noncomputable def labelPins (m g n : ℕ) : Fin (labelWidth m g n) ≃ BitSlot (recordWidth m g n) :=
  (Fintype.equivFinOfCardEq (card_bitSlot _)).symm

/-- The unsigned numerical key of an entire binary record. -/
noncomputable def recordKey {m g n : ℕ} (v : BitSlot (recordWidth m g n) → Bool) :
    Fin (2 ^ labelWidth m g n) :=
  numberWords _ (v ∘ labelPins m g n)

/-- Distinct binary records have distinct complete keys. -/
theorem recordKey_injective (m g n : ℕ) : Function.Injective (@recordKey m g n) := by
  intro v w e
  have h := (numberWords _).injective e
  funext i
  simpa [Function.comp_apply] using congrFun h ((labelPins m g n).symm i)

/-- Flat occurrences retain the tree index and the position within its preorder block. -/
abbrev Use {n : ℕ} (r : ℕ) (d : Fin n) := Fin r × Fin (2*d.val+1)

/-- Width of a marker-position or count word in the padded histogram sort. -/
abbrev histogramWidth {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Nat.clog 2 (r * (2*d.val+1) + 2 ^ labelWidth m g n)

/-- The padded sorting array contains every use row and exactly one marker per
possible binary key; every remaining row is an explicitly prescribed dummy. -/
noncomputable def histogramLayout {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Fin (2 ^ histogramWidth m g r d) ≃
      Rows (Use r d) (2 ^ labelWidth m g n)
        (Fin (2 ^ histogramWidth m g r d - (r*(2*d.val+1) + 2^labelWidth m g n))) := by
  apply (Fintype.equivFinOfCardEq _).symm
  have h := Nat.le_pow_clog (by decide : 1 < 2) (r*(2*d.val+1) + 2 ^ labelWidth m g n)
  simp only [Rows, Use, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, histogramWidth]
  omega

/-- All occurrence bits in their sorting positions. -/
noncomputable def occurrenceBits {m g n r : ℕ} {d : Fin n} (bs : Guess m g n r d) :
    Use r d × Fin (labelWidth m g n) → Bool :=
  fun p => bs p.1.1 p.1.2 (labelPins m g n p.2)

private theorem count_ofFn {α : Type*} [DecidableEq α] {k : ℕ} (v : Fin k → α) (a : α) :
    (List.ofFn v).count a = ∑ i, if v i = a then 1 else 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp only [List.ofFn_succ, List.count_cons, Fin.sum_univ_succ, ih, beq_iff_eq]
    omega

/-- The marker keyed by a grammar label reads exactly its total number of uses,
including all repetitions in the same tree or in different batch queries. -/
theorem label_uses {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    useCount (useLabel (occurrenceBits bs)) (recordKey (packBits t)) = uses d bs t := by
  classical
  simp only [useCount, Finset.card_filter, Use, Fintype.sum_prod_type, uses, count_ofFn]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  change (if recordKey (bs i j) = recordKey (packBits t) then 1 else 0) = _
  simp only [(recordKey_injective m g n).eq_iff]

/-- Position `j` in little-endian order reads position `rev j` of a big-endian word. -/
theorem value_testBit {b : ℕ} (v : Fin b → Bool) (j : Fin b) :
    (value v).testBit j.val = v j.rev := by
  induction b with
  | zero => exact j.elim0
  | succ b ih =>
    have hv := value_lt (fun i : Fin b => v i.succ)
    simp only [value, Nat.mul_comm (v 0).toNat, Nat.testBit_two_pow_mul_add _ hv]
    refine Fin.lastCases ?_ (fun i => ?_) j
    · cases hx : v 0 <;> simp [hx]
    · simp only [Fin.val_castSucc, Fin.is_lt, ite_true, Fin.rev_castSucc]
      exact ih _ i

/-- Every bit of an occurrence multiplicity fits into the histogram word. -/
theorem countWidth_le {n : ℕ} (m g r : ℕ) (d : Fin n) :
    Nat.clog 2 (r*(2*d.val+1)+1) ≤ histogramWidth m g r d :=
  Nat.clog_mono_right 2 (Nat.add_le_add_left Nat.one_le_two_pow _)

/-- The guessed count wire carrying the factor `X_t ^ (2^j)`. -/
noncomputable def weightPin {m g n r : ℕ} (d : Fin n)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d) :=
  (recordKey (packBits t), true, (j.castLE (countWidth_le m g r d)).rev)

/-- A canonical histogram guess fixes the bit of every unary parameter weight. -/
theorem canonical_weightPin {m g n r : ℕ} (d : Fin n) (bs : Guess m g n r d)
    (t : GrammarLabel (Fin m × Bool) (Fin g) n) (j : Fin (Nat.clog 2 (r*(2*d.val+1)+1))) :
    canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) (weightPin d t j) =
      (uses d bs t).testBit j.val := by
  let g' := canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)
  let k := recordKey (packBits t)
  have h : pinValue g' k true = uses d bs t := by
    rw [canonicalGuess_value, ite_eq_left rfl, label_uses]
  exact (value_testBit (fun i => g' (k,true,i)) (j.castLE (countWidth_le m g r d))).symm.trans
    (congrArg (fun q : ℕ => q.testBit j.val) h)

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchWeightedGraph

/-!
# Weighted graph equations and their base locus

On the graph chart the slice polynomial has one coefficient for each output residual
and each short coordinate pin. Its zero polynomial therefore cuts out exactly the
retained finite fiber. This remains true in positive characteristic, because the
digit exponents are distinct.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {I J K : Type*} [Field K] [Fintype J]

/-- A polynomial in the slice scalar with graph equations as its coefficients. -/
noncomputable def weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) :
    Polynomial (MvPolynomial I K) := ∑ j, Polynomial.monomial (e j) (f j)

/-- Evaluating the graph point gives the weighted sum of all equations at that point. -/
theorem eval_weightedGraph (e : J → ℕ) (f : J → MvPolynomial I K) (v : I → K) (a : K) :
    ((weightedGraph e f).map (eval v)).eval a = ∑ j, eval v (f j) * a^(e j) := by
  simp [weightedGraph, Polynomial.map_sum, Polynomial.eval_finsetSum]

/-- Each original equation is recovered from its designated coefficient. -/
theorem weightedGraph_coeff (e : J → ℕ) (he : Function.Injective e) (f : J → MvPolynomial I K)
    (j : J) : (weightedGraph e f).coeff (e j) = f j := by
  classical
  simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, he.eq_iff]

/-- The weighted polynomial is zero precisely on the common zero locus of the residuals. -/
theorem map_weightedGraph_eq_zero_iff (e : J → ℕ) (he : Function.Injective e)
    (f : J → MvPolynomial I K) (v : I → K) :
    (weightedGraph e f).map (eval v) = 0 ↔ ∀ j, eval v (f j) = 0 := by
  constructor
  · intro hz j
    have h := congrArg (Polynomial.coeff · (e j)) hz
    simpa only [Polynomial.coeff_map, weightedGraph_coeff e he, Polynomial.coeff_zero] using h
  · intro h
    simp [weightedGraph, Polynomial.map_sum, h]

/-- Uniform degree bounds for the univariate weighting and each of its graph coefficients. -/
theorem weightedGraph_bounds (e : J → ℕ) (he : Function.Injective e) (B : ℕ) (hB : ∀ j, e j ≤ B)
    (f : J → MvPolynomial I K) (hf : ∀ j, (f j).totalDegree ≤ 1) :
    (weightedGraph e f).natDegree ≤ B ∧ ∀ i, ((weightedGraph e f).coeff i).totalDegree ≤ 1 := by
  classical
  refine ⟨Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ =>
    (Polynomial.natDegree_monomial_le _).trans (hB j)), fun i => ?_⟩
  by_cases h : i ∈ Set.range e
  · obtain ⟨j,rfl⟩ := h
    rw [weightedGraph_coeff e he]
    exact hf _
  · have hn (j) : e j ≠ i := fun h' => h ⟨j,h'⟩
    simp [weightedGraph, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, hn]

variable {ι : Type*} {h : ℕ} [Fintype ι]

/-- The graph equations enforce both the output coefficients and the selected coordinate pins. -/
noncomputable def fiberResiduals (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K) :
    ι ⊕ s → MvPolynomial (Option (Fin h) ⊕ ι) K :=
  Sum.elim (fun j => X (.inr j) - C (c j))
    (fun i => X (.inl ((_root_.finSuccEquiv h) i.val)) - C (a i.val))

omit [Fintype ι] in
/-- The full graph base locus of these residuals is a finite set whenever the pinned
fiber in the parameter chart is finite. -/
theorem finite_residual_base {E : Type*} [Field E] [Algebra E K]
    (Y : ι → MvPolynomial (Fin h) K) (c : ι → K) (k : Option (Fin h))
    (s : Finset (Fin (h+1))) (a : Fin (h+1) → E)
    (hpin : (VPVNP.SliceGeometry.pinnedPoints (graphFiber Y c k) s a).Finite) :
    {w ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, eval w (fiberResiduals c s (algebraMap E K ∘ a) j) = 0}.Finite := by
  let expand (z : Fin (h+1) → K) := Sum.elim (z ∘ (_root_.finSuccEquiv h).symm) c
  apply (hpin.image expand).subset
  intro w hw
  let z := fun i : Fin (h+1) => w (.inl ((_root_.finSuccEquiv h) i))
  have he : expand z = w := by
    funext j
    cases j with
    | inl i => simp [expand, z]
    | inr i =>
      change c i = w (.inr i)
      exact (sub_eq_zero.mp (by simpa [fiberResiduals] using hw.2 (.inl i))).symm
  refine ⟨z, ⟨?_, ?_⟩, he⟩
  · change expand z ∈ zeroLocus K (RingHom.ker (graphChartMap Y k))
    rw [he]; exact hw.1
  · intro i hi
    exact sub_eq_zero.mp (by simpa [z, fiberResiduals] using hw.2 (.inr ⟨i,hi⟩))

omit [Fintype ι] in
/-- All fiber residuals are affine-linear, so no output degree is incurred in the
incidence algebra before composing with the parametrization. -/
theorem fiberResiduals_degree (c : ι → K) (s : Finset (Fin (h+1))) (a : Fin (h+1) → K)
    (j : ι ⊕ s) : (fiberResiduals c s a j).totalDegree ≤ 1 := by
  cases j with
  | inl j => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le
  | inr i => exact (totalDegree_sub_C_le ..).trans (totalDegree_X _).le

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueDiagonalRow

/-!
# The row equation of the boundary diagonal

Each substituted signed contraction is a polynomial in the *regular outputs*
of the chart. Applying the branch pin to its monomials produces the row
equation with the actual signed live value. The residue is taken only after
the complete contraction has been formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResiduePins Module Matrix MvPolynomial
open scoped BigOperators Matrix

variable {σ ι β E κ : Type*} [Field E] [Field κ] [Fintype σ] [Fintype β] [Fintype ι]
  (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) κ]

/-- A matrix equality from the residue construction gives the scalar equation
on any substituted row, in terms of the entry evaluator on that row. -/
theorem pinRow_of_action (B : Basis β (ZMod p) E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (Ω : Index β σ H → ZMod p)
    (A : MvPolynomial σ E) (z : ZMod p) (i : Index β σ H)
    (ha : (∑ μ ∈ A.support, weights B H q hq g (.id E)
      (Residue.mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h A * Ω h = z * Ω i := by
  have he := congrFun ha i
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Pi.smul_apply,
    smul_eq_mul] at he
  have hμ : parameterShift = (fun μ : σ →₀ ℕ => Residue.mixedIndex (polynomialIndex μ)) := by
    funext μ i
    cases i <;> rfl
  simpa only [pinEntry_eq_support_sum, entryWeight, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    hμ] using he

/-- Parameters of the full parse table for the paired signed family. -/
abbrev PairedParameters (k s : ℕ) :=
  VPVNP.GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) s) (k+1)

/-- Applying Lemma 10.1 to the actual polynomial of (11.1) gives the row tested
against the signed live contraction. The same chart and pin may be used for every
choice of layout and literal/pin bits. -/
theorem signed_pinRow {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] (k s : ℕ)
    (φ : E →+* LaurentSeries κ) (v : PairedParameters k s → LaurentSeries κ)
    (B : Basis β (ZMod p) E) (H L q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option (PairedParameters k s)) E)
    (Ω : Index β (PairedParameters k s) H → ZMod p)
    (hpin : ∀ A : MvPolynomial (PairedParameters k s) E, A.totalDegree ≤ L →
      ∀ z : ZMod p, 0 ≤ (eval₂ φ v A).order →
      (eval₂ φ v A).coeff 0 = algebraMap (ZMod p) κ z →
      (∑ μ ∈ A.support, weights B H q hq g (.id E) (Residue.mixedIndex (polynomialIndex μ))
        (A.coeff μ)) *ᵥ Ω = z • Ω)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (hL : (substituted E k s layout pins).totalDegree ≤ L)
    (hy : ∀ e, 0 ≤ (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).order)
    (hc : ∀ e, (eval₂ (Int.castRingHom (LaurentSeries κ)) v (ParseTable.table _ k s e)).coeff 0 =
      algebraMap (ZMod p) κ (coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1))) e))
    (i : Index β (PairedParameters k s) H) :
    ∑ h, pinEntry (entryWeight p B H q hq g) i h (substituted E k s layout pins) * Ω h =
      (signedContraction layout pins : ZMod p) * Ω i := by
  let Y (e : DegreeMonomial (Fin (k+1) × Bool) (k+1)) :=
    map (Int.castRingHom E) (ParseTable.table _ k s e)
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (Pstar (k+1)))
  let Q := queryPolynomial (ZMod p) (pairedQuery layout pins)
  have hY (e) : eval₂Hom φ v (Y e) = eval₂ (Int.castRingHom (LaurentSeries κ)) v
      (ParseTable.table _ k s e) := by
    change eval₂ φ v (map _ _) = _
    rw [eval₂_map, Subsingleton.elim (φ.comp (Int.castRingHom E)) (Int.castRingHom (LaurentSeries κ))]
  have hA := substituted_output_specializes p (algebraMap (ZMod p) κ) φ (algebraMap (ZMod p) E)
    v Y c (fun e => (hY e).symm ▸ hy e) (fun e => (hY e).symm ▸ hc e) Q
  have hs : eval₂Hom (C.comp (algebraMap (ZMod p) E)) Y Q = substituted E k s layout pins :=
    substitute_queryPolynomial _ _ _
  dsimp only at hA
  rw [hs, show eval c Q = (signedContraction layout pins : ZMod p) from (live_eq_eval ..).symm] at hA
  exact pinRow_of_action p B H q hq g Ω _ _ i (hpin _ hL _ hA.1 hA.2)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAdaptiveInputs

/-!
# Restricting the physical batch to its actual input leaves

An upper bound on the cost of the chosen K^b leaves bounds every
history above those leaves. Other admissible starting packs at the
same cover level may have arbitrarily larger cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Packing

universe u

/-- A predicate on every original input in a finite leaf tuple. -/
def allLeaves {k : ℕ} {A : Type u} (test : A → Prop) : (n : ℕ) → Leaves k A n → Prop
  | 0, a => test a
  | n+1, a => ∀ i, allLeaves test n (a i)

namespace System

variable {k b : ℕ} {A : ℕ → Type u} (S : System k b A)

/-- A history passes the input bound precisely when each of its original
leaf states passes. -/
def fromInputs (test : A 0 → Prop) : (n : ℕ) → (S.layer n).Name → Prop
  | 0, a => test a
  | n+1, z => ∀ i, fromInputs test n (z.1 i)

/-- Every attained histogram history over a given leaf tuple has exactly
that tuple's admissible leaves. -/
theorem fromInputs_histories (test : A 0 → Prop) (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n)
    (ha : allLeaves test n a) (q : (S.histories n hn a).Index) :
    S.fromInputs test n ((S.histories n hn a).term q) := by
  induction n with
  | zero => exact ha
  | succ n ih => exact fun i => ih (by omega) (a i) (ha i) (q.1 i)

/-- The actual K-ary batch restricted to nodes satisfying the chosen initial predicate. -/
def batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop) : Batch k where
  Packs := fun n => {a : (S.layer n).Name // S.fromInputs test n a}
  child := fun z i => ⟨z.val.1 i,z.property i⟩
  length := fun {n} p => W n ((S.layer n).state p.val)
  concentration := fun {n} p => X n ((S.layer n).state p.val)

/-- Passing to the chosen input leaves preserves both stage bounds. -/
theorem stageBounds_batchFrom (W X : ∀ n, A n → ℝ) (test : A 0 → Prop)
    {hk : 0 < k} {r V : ℝ} {C : Fin b → ℝ}
    (rows : (S.batch W X).StageBounds hk r V C) :
    (S.batchFrom W X test).StageBounds hk r V C := fun i z => rows i z.val

end System
end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenAdaptiveFlatten

/-!
# Flat port and leaf numbers of a complete shortening tree

The first branch digit is the most significant. A child number `i` and
local copy ordinal `j` have flat index `k^b * i + j`. Every flattened port
keeps its original width and every child pack keeps its own tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.Adaptive

open Crossing Packing
open scoped BigOperators

/-- Row-major numbering of the children and their depth-`b` leaves. -/
def copyIndex (k b : ℕ) : Fin k × Fin (k^b) ≃ Fin (k^(b+1)) :=
  finProdFinEquiv.trans (finCongr (by rw [pow_succ, Nat.mul_comm]))

/-- The first branch digit strides by the full number of copies beneath that branch. -/
theorem copyIndex_val (k b : ℕ) (i : Fin k) (j : Fin (k^b)) :
    (copyIndex k b (i,j)).val = k^b * i.val + j.val := Nat.add_comm _ _

private def singletonPort (P : Type) : P ≃ Fin 1 × P where
  toFun p := (0,p)
  invFun p := p.2
  left_inv _ := rfl
  right_inv _ := Prod.ext (Subsingleton.elim _ _) rfl

/-- Relabel the free ports by their flat leaf number and their original port. -/
def portEquiv (k : ℕ) (P : Type) : (b : ℕ) → Port k P b ≃ Fin (k^b) × P
  | 0 => singletonPort P
  | b+1 => ((Equiv.refl (Fin k)).prodCongr (portEquiv k P b)).trans
      ((Equiv.prodAssoc (Fin k) (Fin (k^b)) P).symm.trans ((copyIndex k b).prodCongr (Equiv.refl P)))

/-- The child and local ordinal give the row-major flat port exactly. -/
theorem portEquiv_succ (k : ℕ) (P : Type) (b : ℕ) (i : Fin k) (p : Port k P b) :
    portEquiv k P (b+1) (i,p) = (copyIndex k b (i,(portEquiv k P b p).1),(portEquiv k P b p).2) := rfl

/-- The relabelling keeps the original bit width of every external slot. -/
theorem width_portEquiv {P : Type} (bits : P → ℕ) (k : ℕ) (b : ℕ) (p : Port k P b) :
    width bits k b p = bits (portEquiv k P b p).2 := by
  induction b with
  | zero => rfl
  | succ b ih => exact ih p.2

/-- A complete tree of arbitrary leaf values is bijective to an arbitrary flat array. -/
def leavesEquiv (k : ℕ) (A : Type*) : (b : ℕ) → (Fin (k^b) → A) ≃ Leaves k A b
  | 0 => Equiv.funUnique (Fin 1) A
  | b+1 => ((copyIndex k b).symm.arrowCongr (Equiv.refl A)).trans
      ((Equiv.curry (Fin k) (Fin (k^b)) A).trans (Equiv.piCongrRight fun _ => leavesEquiv k A b))

/-- A child receives exactly its contiguous row-major block of the input array. -/
theorem leavesEquiv_succ (k : ℕ) (A : Type*) (b : ℕ) (flat : Fin (k^(b+1)) → A) (i : Fin k) :
    leavesEquiv k A (b+1) flat i = leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))) := rfl

/-- Pull a flat external assignment onto the nested free ports. -/
def nestedPorts {P : Type} (bits : P → ℕ) (k b : ℕ)
    (x : Ports (fun p : Fin (k^b) × P => bits p.2)) : Ports (width bits k b) :=
  fun p t => x (portEquiv k P b p) (Fin.cast (width_portEquiv bits k b p) t)

variable {D k : ℕ} {P : Type} {bits : P → ℕ} {R : Type*}

/-- A physical output pack presented with one flat leaf number on each free port.
Its internal sites, cables and local tensors are retained. -/
def flattenPack (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R) :
    Pack D (Fin (k^b) × P) (fun q => bits q.2) R where
  layout := { p.layout with attach := fun q => p.layout.attach ((portEquiv k P b).symm q) }
  table v a x := p.table v a (fun q t =>
    x ⟨portEquiv k P b q.val, by
      change p.layout.attach ((portEquiv k P b).symm (portEquiv k P b q.val)) = v
      rw [Equiv.symm_apply_apply]; exact q.property⟩ (Fin.cast (width_portEquiv bits k b q.val) t))

/-- Relabelling free ports commutes with the contraction of the actual output network. -/
theorem tensor_flattenPack [CommSemiring R] (b : ℕ) (p : Pack D (Port k P b) (width bits k b) R)
    (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b p).tensor x = p.tensor (nestedPorts bits k b x) := rfl

private theorem flat_product [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (parallelLeaves leaf b (leavesEquiv k A b flat)).tensor (nestedPorts bits k b x) =
      ∏ i, (leaf (flat i)).tensor (fun p => x (i,p)) := by
  induction b with
  | zero =>
    exact (Fintype.prod_unique (fun i : Fin 1 => (leaf (flat i)).tensor (fun p => x (i,p)))).symm
  | succ b ih =>
    let N := fun i : Fin k => parallelLeaves leaf b (leavesEquiv k A b (fun j => flat (copyIndex k b (i,j))))
    have hprod := Network.parallel_value (fun i => (N i).layout) (fun i => (N i).table) (nestedPorts bits k (b+1) x)
    refine hprod.trans ?_
    let f (z : Fin (k^(b+1))) := (leaf (flat z)).tensor (fun p => x (z,p))
    have he := (copyIndex k b).prod_comp f
    rw [Fintype.prod_prod_type] at he
    apply Eq.trans _ he
    exact Finset.prod_congr rfl fun i _ => ih (fun j => flat (copyIndex k b (i,j)))
      (fun q => x (copyIndex k b (i,q.1),q.2))

/-- For every flat array of arbitrary input packs, nested parallel grouping has the same
tensor as their ordinary flat parallel union, with the exact free-port relabelling. -/
theorem tensor_parallelLeaves [CommSemiring R] {A : Type*} (leaf : A → Pack D P bits R) (b : ℕ)
    (flat : Fin (k^b) → A) (x : Ports (fun q : Fin (k^b) × P => bits q.2)) :
    (flattenPack b (parallelLeaves leaf b (leavesEquiv k A b flat))).tensor x =
      (parallelPacks (fun i => leaf (flat i))).tensor x :=
  (flat_product leaf b flat x).trans (Network.parallel_value (fun i => (leaf (flat i)).layout)
    (fun i => (leaf (flat i)).table) x).symm

/-- The full dependent histogram sum for one inner epoch, exposed on the flat external ports
required by the next placement or sewing operation. -/
theorem System.tensor_flatHistories [CommSemiring R] {b : ℕ} {A : ℕ → Type*} (S : System k b A)
    (pack : ∀ n, A n → Pack D (Port k P n) (width bits k n) R) (exact : S.Exact pack)
    (n : ℕ) (hn : n ≤ b) (flat : Fin (k^n) → A 0) (x : Ports (fun q : Fin (k^n) × P => bits q.2)) :
    (parallelPacks (fun i => pack 0 (flat i))).tensor x =
      ∑ q, (flattenPack n (pack n ((S.layer n).state ((S.histories n hn (leavesEquiv k (A 0) n flat)).term q)))).tensor x :=
  (tensor_parallelLeaves (pack 0) n flat x).symm.trans
    (S.tensor_histories pack exact n hn (leavesEquiv k (A 0) n flat) (nestedPorts bits k n x))

end Shortening.Adaptive

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeCoverDegree

/-!
# Degree of the maps between congruence levels

A fixed denominator motion loses twice its denominator exponent in depth.
Conjugation in the opposite direction also has this loss, so the image
contains a still deeper principal congruence subgroup. Its index is bounded
independently of the starting depth.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open BorderVNP.Hecke

private theorem gamma_add_le (d k : ℕ) : gamma (d+k) ≤ gamma d := by
  induction k with
  | zero => exact le_rfl
  | succ k ih => exact (gamma_next _).trans ih

private theorem gamma_index (d k : ℕ) :
    (gamma (d+2+k)).relIndex (gamma (d+2)) = (7^3)^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show d+2+(k+1) = d+2+k+1 by omega]
    rw [← Subgroup.relIndex_mul_relIndex _ (gamma (d+2+k)) _ (gamma_next _) (gamma_add_le _ _)]
    have h := layer_relIndex (d+k)
    have h₁ : d+k+3 = d+2+k+1 := by omega
    have h₂ : d+k+2 = d+2+k := by omega
    rw [h₁,h₂] at h
    rw [h,ih,pow_succ' (7^3) k]

/-- Exact relative index of the represented congruence subgroups in the stable range. -/
theorem lattice_index (d k : ℕ) :
    (lattice (d+2+k)).relIndex (lattice (d+2)) = (7^3)^k := by
  let e := MonoidHom.ofInjective (gammaSL_injective (d+2))
  let S := (gamma (d+2+k)).subgroupOf (gamma (d+2))
  have hm : S.map e.toMonoidHom = (lattice (d+2+k)).subgroupOf (lattice (d+2)) := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y.val,hy⟩,rfl⟩
    · rintro ⟨y, hy⟩
      let t : gamma (d+2) := ⟨y.val, gamma_add_le _ _ y.property⟩
      exact ⟨t,y.property,Subtype.ext hy⟩
  change ((lattice (d+2+k)).subgroupOf (lattice (d+2))).index = _
  rw [← hm]
  exact (Subgroup.index_map_of_bijective (f := e.toMonoidHom) e.bijective S).trans (gamma_index d k)

/-- The image of the lattice for a motion whose input cover is at depth `l+2a`. -/
noncomputable def movedLattice (g : SL) (d : ℕ) : Subgroup SL :=
  (lattice d).map (MulAut.conj g).toMonoidHom

/-- The moved lattice is sandwiched between two principal levels separated by `4a`. -/
theorem movedLattice_bounds {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    lattice (l+4*a) ≤ movedLattice g (l+2*a) ∧ movedLattice g (l+2*a) ≤ lattice l := by
  constructor
  · intro x hx
    have hx' : x ∈ lattice (l+2*a+2*a) := by rwa [show l+2*a+2*a = l+4*a by omega]
    refine ⟨g⁻¹*x*g, ?_, ?_⟩
    · simpa using conjugate_lattice hg.inv (l+2*a) hx'
    · change g*(g⁻¹*x*g)*g⁻¹ = x
      simp [mul_assoc]
  · rintro _ ⟨x,hx,rfl⟩
    exact conjugate_lattice hg l hx

/-- The covering index is positive and bounded by a function of the denominator alone. -/
theorem movedLattice_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    0 < (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ∧
    (movedLattice g (d+2+2*a)).relIndex (lattice (d+2)) ≤ (7^3)^(4*a) := by
  have hdiv := Subgroup.relIndex_dvd_of_le_left (lattice (d+2)) (movedLattice_bounds hg (d+2)).1
  rw [lattice_index] at hdiv
  have hpos : 0 < (7^3 : ℕ)^(4*a) := by positivity
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hpos.ne' hdiv), Nat.le_of_dvd hpos hdiv⟩

/-- The normalized frame at the deeper level is sent to the shallower one by left
multiplication by the motion. The conjugation estimate proves well-definedness. -/
noncomputable def descend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets (lattice (l+2*a)) → Cosets (lattice l) :=
  Quotient.map (g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    have hi := conjugate_lattice hg l (QuotientGroup.rightRel_apply.mp h)
    simpa [mul_assoc] using hi)

/-- Every frame on the shallower cover has a preimage on the deeper cover. -/
theorem descend_surjective {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Function.Surjective (descend hg l) := by
  rintro ⟨x⟩
  exact ⟨coset _ (g⁻¹*x), by change coset _ (g*(g⁻¹*x)) = coset _ x; rw [mul_inv_cancel_left]⟩

private theorem map_relIndex_dvd {G Q : Type*} [Group G] [Group Q] (p : G →* Q)
    {A B : Subgroup G} (hAB : A ≤ B) :
    (A.map p).relIndex (B.map p) ∣ A.relIndex B := by
  have he : (A.map p).subgroupOf (B.map p) = (A.subgroupOf B).map (p.subgroupMap B) := by
    ext x
    constructor
    · rintro ⟨y,hy,h⟩
      exact ⟨⟨y,hAB hy⟩,hy,Subtype.ext h⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,rfl⟩
  rw [Subgroup.relIndex, he]
  exact Subgroup.index_map_dvd _ (p.subgroupMap_surjective B)

/-- In the projective frame group the covering index is also positive and bounded
independently of the base depth. -/
theorem projective_index_bounds {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ) :
    let D := ((movedLattice g (d+2+2*a)).map project).relIndex ((lattice (d+2)).map project)
    0 < D ∧ D ≤ (7^3)^(4*a) := by
  have hdiv := map_relIndex_dvd project (movedLattice_bounds hg (d+2)).2
  have hb := movedLattice_index_bounds hg d
  exact ⟨Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hb.1.ne' hdiv),
    (Nat.le_of_dvd hb.1 hdiv).trans hb.2⟩

/-- Left multiplication gives the frame map between the actual projective covers. -/
noncomputable def projectiveDescend {g : SL} {a : ℕ} (hg : Clears g a) (l : ℕ) :
    Cosets ((lattice (l+2*a)).map project) → Cosets ((lattice l).map project) :=
  Quotient.map (project g * ·) fun x y h => QuotientGroup.rightRel_apply.mpr (by
    obtain ⟨v,hv,e⟩ := QuotientGroup.rightRel_apply.mp h
    refine ⟨g*v*g⁻¹,conjugate_lattice hg l hv,?_⟩
    simp [map_mul,e,mul_assoc])

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverChartBins

/-!
# Pulling finite configuration bins back through tile charts

Ties on seams are assigned exact representatives. The representatives may jump
there. Almost-everywhere continuity is sufficient for the finite-product Hecke
motion estimate on configuration bins, since the seams and the bin boundaries
have zero mass for the ideal law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CoverFrameMixing

open MeasureTheory Set Finset Filter
open scoped Topology

/-- A point of continuity outside the preimage of the target frontier is
outside the frontier of the preimage. -/
theorem notMem_preimage_frontier {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {B : Set Y} {x : X} (hc : ContinuousAt f x) (hb : f x ∉ frontier B) :
    x ∉ frontier (f ⁻¹' B) := by
  have h : f x ∈ interior B ∪ interior Bᶜ := by
    rwa [← compl_frontier_eq_union_interior]
  rcases h with h | h
  · have hpre : f ⁻¹' B ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    exact disjoint_interior_frontier.notMem_of_mem_left (mem_interior_iff_mem_nhds.mpr hpre)
  · have hpre : (f ⁻¹' B)ᶜ ∈ 𝓝 x := hc (mem_interior_iff_mem_nhds.mp h)
    simpa [frontier_compl] using disjoint_interior_frontier.notMem_of_mem_left
      (mem_interior_iff_mem_nhds.mpr hpre)

/-- A bin of null frontier still has null frontier when pulled back through a
measure-preserving chart that is continuous off the seams. -/
theorem chart_frontier_null {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {f : X → Y} (hp : MeasurePreserving f μ ν)
    (hc : ∀ᵐ x ∂μ, ContinuousAt f x) {B : Set Y} (hb : ν (frontier B) = 0) :
    μ (frontier (f ⁻¹' B)) = 0 := by
  have hn : μ (f ⁻¹' frontier B) = 0 :=
    (hp.measure_preimage isClosed_frontier.measurableSet.nullMeasurableSet).trans hb
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [hc, measure_eq_zero_iff_ae_notMem.mp hn] with x h h'
  exact notMem_preimage_frontier h h'

end CoverFrameMixing

namespace Hecke

open MeasureTheory Set Filter
open scoped Topology BoundedContinuousFunction

variable {G I : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Fintype I]
    (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)] [CompactSpace (Cosets Γ)]
    [SecondCountableTopology (Cosets Γ)] [TopologicalSpace.PseudoMetrizableSpace (Cosets Γ)]
    (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]

/-- The true finite word distribution approximates configuration-bin probabilities
uniformly in the product starting frame, with a different chart allowed for each
of the finitely many relative segment types. -/
theorem product_chart_bin_estimate {Y J T : Type*} [Finite J] [Finite T] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ y, operator Γ z f y ∂μ) = ∫ y, f y ∂μ)
    (hd : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (chart : T → (I → Cosets Γ) → Y) (ν : T → Measure Y)
    (hp : ∀ t, MeasurePreserving (chart t) (Measure.pi (fun _ : I => μ)) (ν t))
    (hc : ∀ t, ∀ᵐ y ∂Measure.pi (fun _ : I => μ), ContinuousAt (chart t) y)
    (bin : T → J → Set Y) (hB : ∀ t j, MeasurableSet (bin t j))
    (hnull : ∀ t j, ν t (frontier (bin t j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t j (x : I → G),
      |(productLaw Γ z n x).toMeasure.real (chart t ⁻¹' bin t j) - (ν t).real (bin t j)| < ε := by
  rw [Filter.eventually_all]
  intro t
  have h := product_bin_estimate Γ z μ hμ hd (fun j => chart t ⁻¹' bin t j)
    (fun j => CoverFrameMixing.chart_frontier_null (hp t) (hc t) (hnull t j)) hε
  filter_upwards [h] with n hn j x
  have he := congrArg ENNReal.toReal ((hp t).measure_preimage (hB t j).nullMeasurableSet)
  change (Measure.pi (fun _ : I => μ)).real (chart t ⁻¹' bin t j) = (ν t).real (bin t j) at he
  rw [← he]
  exact hn j x

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverProductSamples

/-!
# Exact finite rational expansion of independently sampled frame motions

One sample chooses a word length and the letters of the word. A product sample chooses
one such word per factor. Distinct samples that reach the same point contribute separately,
as they do in the Cesàro law.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset
open scoped ENNReal Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- Words for a simultaneous motion, one independent word for each factor. -/
abbrev ProductSample (I : Type*) (n : ℕ) := I → Samples (Cosets (intersection Γ z)) n

/-- Exact rational probability of a tuple of motion words. -/
noncomputable def productWeight (n : ℕ) (w : ProductSample Γ z I n) : ℚ :=
  ∏ i, weight _ n (w i)

/-- Every tuple of words in the product support has positive probability. -/
theorem productWeight_pos (n : ℕ) (w : ProductSample Γ z I n) : 0 < productWeight Γ z n w := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  exact Finset.prod_pos fun i _ => weight_pos n (w i)

/-- The rational probabilities of all independent word tuples add to one. -/
theorem sum_productWeight (n : ℕ) : ∑ w : ProductSample Γ z I n, productWeight Γ z n w = 1 := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  simp [productWeight, ← Fintype.prod_sum, sum_weight]

/-- Images of the starting frames under the actual tuple of words. -/
noncomputable def productPoint (n : ℕ) (x : I → G) (w : ProductSample Γ z I n) : I → Cosets Γ :=
  fun i => coset Γ (motion (step Γ z) (w i).1 (w i).2 * x i)

variable [MeasurableSpace (Cosets Γ)]

/-- The actual independent product of Cesàro word laws is the finite sum of the rationally
weighted Dirac masses of simultaneous motions. -/
theorem productLaw_eq_samples (n : ℕ) (x : I → G) :
    (productLaw Γ z n x).toMeasure =
      ∑ w : ProductSample Γ z I n, ENNReal.ofReal (productWeight Γ z n w : ℝ) •
        Measure.dirac (productPoint Γ z n x w) := by
  classical
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  change Measure.pi (fun i => (wordLaw Γ z n (x i)).toMeasure) = _
  apply Measure.pi_eq
  intro S hS
  have hbox := MeasurableSet.univ_pi hS
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hbox]
  simp only [wordLaw, ProbabilityMeasure.coe_mk, Measure.finsetSum_apply, Measure.smul_apply,
    smul_eq_mul, Measure.dirac_apply' _ (hS _), Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro w _
  have hweight : ENNReal.ofReal (productWeight Γ z n w : ℝ) =
      ∏ i, ENNReal.ofReal (weight _ n (w i) : ℝ) := by
    simp only [productWeight, Rat.cast_prod]
    exact ENNReal.ofReal_prod_of_nonneg fun _ _ => Rat.cast_nonneg.mpr (weight_pos ..).le
  by_cases h : ∀ i, productPoint Γ z n x w i ∈ S i
  · rw [Set.indicator_of_mem (Set.mem_univ_pi.mpr h), Pi.one_apply, mul_one, hweight]
    apply Finset.prod_congr rfl
    intro i _
    simp only [productPoint] at h
    rw [Set.indicator_of_mem (h i), Pi.one_apply, mul_one]
  · rw [Set.indicator_of_notMem (fun hs => h (Set.mem_univ_pi.mp hs)), mul_zero]
    push Not at h
    obtain ⟨i,hi⟩ := h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp only [productPoint] at hi
    rw [Set.indicator_of_notMem hi, mul_zero]

/-- Probability of any measurable event is its finite rational weighted indicator sum.
The statement includes tests pulled back from position, direction, or crossing bins. -/
theorem productLaw_real (n : ℕ) (x : I → G) (B : Set (I → Cosets Γ)) (hB : MeasurableSet B) :
    (productLaw Γ z n x).toMeasure.real B =
      ∑ w : ProductSample Γ z I n, (productWeight Γ z n w : ℝ) *
        B.indicator 1 (productPoint Γ z n x w) := by
  rw [Measure.real, productLaw_eq_samples]
  simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hB]
  rw [ENNReal.toReal_sum]
  · apply Finset.sum_congr rfl
    intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;>
      simp [h, Rat.cast_nonneg.mpr (productWeight_pos Γ z n w).le]
  · intro w _
    by_cases h : productPoint Γ z n x w ∈ B <;> simp [h]

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistogramNetwork

/-! # Two Batcher sorts and a shared segmented scan for weighted bucket queries -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- An input row has an address, a query tag, and one weight word. -/
abbrev Raw (b k w : ℕ) := Fin (2^b) × (Fin k ⊕ (Unit ⊕ Fin w))

/-- Expanded physical bit record, including the hardwired original ordinal. -/
abbrev Expanded (b k w : ℕ) := Pins b (((w+b)+1)+k)

variable {b k w : ℕ}

/-- Numerical value at the address pins of the raw input. -/
def keyValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inl j)

/-- Query bit distinguishes zero-weight requests from source rows. -/
def isQuery (x : Raw b k w → Bool) (i : Fin (2^b)) : Bool := x (i,.inr (.inl ()))

/-- Numerical payload of a source or query row. -/
def weightValue (x : Raw b k w → Bool) (i : Fin (2^b)) : ℕ := value fun j => x (i,.inr (.inr j))

/-- The fully expanded word for a physical row. -/
noncomputable def rawWord (x : Raw b k w → Bool) (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Bool :=
  record (fun j => x (i,.inl j)) (isQuery x i) ((numberWords b).symm i)
    (fun j => x (i,.inr (.inr j)))

private noncomputable def prepare (i : Fin (2^b)) : Fin (((w+b)+1)+k) → Expr (Raw b k w) :=
  record (fun j => .input (i,.inl j)) (.input (i,.inr (.inl ()))) (fun j => .const ((numberWords b).symm i j))
    (fun j => .input (i,.inr (.inr j)))

/-- Address sort input, with a hardwired ordinal accompanying each row. -/
noncomputable def expanded (b k w : ℕ) : Frame (Raw b k w) (Expanded b k w) :=
  (Frame.initial id).step fun ij => prepare ij.1 ij.2

theorem expanded_eval (x : Raw b k w → Bool) (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) :
    (expanded b k w).eval x (i,j) = rawWord x i j := by
  have hid : (Frame.initial (id : Raw b k w → Raw b k w)).eval x = x :=
    funext fun i => Frame.initial_eval id x i
  simp only [expanded, Frame.step_eval, hid]
  exact congrFun (record_map (StatementCircuit.Expr.eval x) ..) j

private theorem prepare_size (i : Fin (2^b)) (j : Fin (((w+b)+1)+k)) : (prepare i j).size = 1 := by
  let he := record_map StatementCircuit.Expr.size
    (fun l : Fin k => (StatementCircuit.Expr.input (i,.inl l) : Expr (Raw b k w)))
    (StatementCircuit.Expr.input (i,.inr (.inl ())))
    (fun l : Fin b => StatementCircuit.Expr.const ((numberWords b).symm i l))
    (fun l : Fin w => StatementCircuit.Expr.input (i,.inr (.inr l)))
  exact congrFun (he.trans (record_const 1)) j

/-- Width of the expanded input is charged once per row. -/
theorem expanded_size (b k w : ℕ) : (expanded b k w).size ≤ 2^b*((w+b)+1+k) := by
  have h := Frame.step_size_le (Frame.initial (id : Raw b k w → Raw b k w))
    (fun ij : Expanded b k w => prepare ij.1 ij.2) 1 (fun ij => (prepare_size ij.1 ij.2).le)
  simpa [expanded, Pins] using h

/-- Totalized physical row address for the scan. All accessed rows are in range. -/
def lane (b i : ℕ) : Fin (2^b) := ⟨i % 2^b, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

@[simp] theorem lane_val (i : Fin (2^b)) : lane b i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- Address pins fed into the segmented scan after sorting. -/
def addressWires (b k w : ℕ) (i : ℕ) (j : Fin k) : Expanded b k w := (lane b i, addressPin b w j)

/-- Weight pins fed into the segmented scan after sorting. -/
def weightWires (b k w : ℕ) (i : ℕ) (j : Fin w) : Expanded b k w := (lane b i, weightPin k b j)

/-- One shared scan on all sorted weights. -/
noncomputable def totals (b k w : ℕ) : Frame (Expanded b k w) (Pins b w) :=
  PackedScan.scan (addressWires b k w) (weightWires b k w) (2^b)

/-- Combine ordinal and computed total by rewiring alone. -/
noncomputable def returnBlock (b k w : ℕ) : Frame (Expanded b k w) (Pins b (w+b)) :=
  (totals b k w).withInput.select fun ij =>
    prepend (fun j => Sum.inl (ij.1, ordinalPin k w j)) (fun j => Sum.inr (ij.1,j)) ij.2

theorem returnBlock_eval (s : Expanded b k w → Bool) (i : Fin (2^b)) (j : Fin (w+b)) :
    (returnBlock b k w).eval s (i,j) =
      prepend (fun d => s (i,ordinalPin k w d)) (fun d => (totals b k w).eval s (i,d)) j := by
  simp only [returnBlock, Frame.select_eval]
  rw [show (totals b k w).withInput.eval s (prepend (fun d => Sum.inl (i,ordinalPin k w d))
    (fun d => Sum.inr (i,d)) j) = _ from congrFun (prepend_map ((totals b k w).withInput.eval s) ..) j]
  simp [Function.comp_def]

/-- The inputs for the second sort are the ordinals of the first sort and the computed totals. -/
noncomputable def returnRows (b k w : ℕ) : Frame (Raw b k w) (Pins b (w+b)) :=
  (returnBlock b k w).subst (phases b le_rfl (expanded b k w))

/-- The output row at the original physical ordinal holds its total at the first sort. -/
noncomputable def frame (b k w : ℕ) : Frame (Raw b k w) (Pins b w) :=
  (phases b le_rfl (returnRows b k w)).select fun ij => (ij.1,lowPin b ij.2)

/-- Gate count for both shared sorts, all additions, and both ordinal wiring layers. -/
theorem frame_size (b k w : ℕ) : (frame b k w).size ≤ 2^b *
    (((w+b)+1+k) + b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have h₁ := expanded_size b k w
  have h₂ := phases_size b le_rfl (expanded b k w)
  have h₃ := PackedScan.scan_size (addressWires b k w) (weightWires b k w) (2^b)
  have h₄ := phases_size b le_rfl (returnRows b k w)
  change (totals b k w).size ≤ _ at h₃
  simp only [returnRows, Frame.subst_size, returnBlock, Frame.select_size, Frame.withInput_size] at h₄
  simp only [frame, Frame.select_size, returnRows, returnBlock]
  nlinarith only [h₁,h₂,h₃,h₄]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryEquiv

/-! # Fixed public profile slots for an adaptive dependent history

Slots depend only on the public tree shape and level. Their valid contents
may depend on all child choices. Encoding a summand preserves its entire
ordered tuple of child histories, even when different summands output the
same physical state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Shortening.Adaptive Packing

/-- Public guess pins of a node: disjoint child transcripts and the local count words. -/
def Slot (k : ℕ) (G : ℕ → Type) : ℕ → Type
  | 0 => Empty
  | n+1 => (Fin k × Slot k G n) ⊕ G n

instance (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d : ℕ) : Fintype (Slot k G d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype Empty)
  | succ n ih => exact inferInstanceAs (Fintype ((Fin k × Slot k G n) ⊕ G n))

/-- The number of profile bits grows with the actual nodes, independently of the number of
mathematical histories. -/
theorem slot_card_le (k : ℕ) (G : ℕ → Type) [∀ n, Fintype (G n)] (d M : ℕ)
    (cap : ∀ n < d, Fintype.card (G n) ≤ M) :
    Fintype.card (Slot k G d) ≤ historyTreeCost k 0 M d := by
  apply le_historyTreeCost (fun j => Fintype.card (Slot k G j)) d
  · change Fintype.card Empty ≤ 0
    simp
  · intro j hj
    change Fintype.card ((Fin k × Slot k G j) ⊕ G j) ≤ _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    exact Nat.add_le_add_left (cap j hj) _

variable {k b : ℕ} {A : ℕ → Type*} {G : ℕ → Type}

/-- An injective, fixed-slot encoding of the actual local choice at each child tuple. -/
structure Codec (S : System k b A) (G : ℕ → Type) where
  /-- The bits written for the local term selected from the child-dependent sum. -/
  word : ∀ j (h : j<b) (c : Fin k → A j), (S.choose j h c).Index → G j → Bool
  /-- Local words uniquely identify each summand in that dependent profile enumeration. -/
  injective : ∀ j h c, Function.Injective (word j h c)

variable {S : System k b A} (C : Codec S G)

/-- The true physical output state for one indexed history of a fixed input leaf tuple. -/
def state (n : ℕ) (h : n ≤ b) (a : Leaves k (A 0) n) (q : (S.histories n h a).Index) : A n :=
  (S.layer n).state ((S.histories n h a).term q)

/-- The full transcript of an adaptive history. No fields are required at a bottom bundle. -/
def encode : (n : ℕ) → (h : n ≤ b) → (a : Leaves k (A 0) n) →
    (S.histories n h a).Index → Slot k G n → Bool
  | 0, _, _, _, j => j.elim
  | n+1, h, a, q, .inl (i,j) => encode n (by omega) (a i) (q.1 i) j
  | n+1, h, a, q, .inr j => C.word n (by omega) (fun i => state n (by omega) (a i) (q.1 i)) q.2 j

/-- Distinct adaptive histories have distinct complete public bit strings, even when some
choices lead to equal final layouts. -/
theorem encode_injective (n : ℕ) (hn : n ≤ b) (a : Leaves k (A 0) n) :
    Function.Injective (encode C n hn a) := by
  induction n with
  | zero => intro q q' _; exact Subsingleton.elim (α := PUnit) q q'
  | succ n ih =>
    rintro ⟨c,u⟩ ⟨d,v⟩ eq
    have hc : c=d := by
      funext i
      apply ih (by omega) (a i)
      exact funext (fun j => congrFun eq (.inl (i,j)))
    subst d
    have hu := C.injective n (by omega) (fun i => state n (by omega) (a i) (c i))
      (show C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) u =
          C.word n (by omega) (fun i => state n (by omega) (a i) (c i)) v from
        funext (fun j => congrFun eq (.inr j)))
    subst v
    rfl

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
