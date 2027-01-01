module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0143
public import OAI.Computability.BorderVNP.PlaneProof.S0145
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.QuantumFactoring.BitStackProcedures
public import OAI.Computability.BorderVNP.PlaneProof.S0096
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0116

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryReaderExtension

/-! # Choosing a small interpolation field for the common binary entry reader

The circuit uses one field extension for the whole matrix family. Its order is at most
the ground-field order times one more than the width of the interpolation interval.
Only the bit length of this order enters the Boolean circuit and advice bounds.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ExactQuantumFactoring Module ResidueFourier ResidueBox ResiduePins
open ResidueEntryInput ResidueEntryBudget ResidueIndex VPVNP
open scoped BigOperators Classical

universe u

private theorem gridField (E : Type u) [Field E] [Fintype E] (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : E →+* K),
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hw, hcard⟩ := exists_interpolation_field E width
  let _ : Fintype K := Fintype.ofFinite K
  exact ⟨↥K, inferInstance, inferInstance, algebraMap E K, hw, hcard⟩

private noncomputable def gridBasis (p : ℕ) [Fact p.Prime] (K : Type*) [Field K] [Finite K]
    [Algebra (ZMod p) K] : Basis (Fin (Module.finrank (ZMod p) K)) (ZMod p) K :=
  Module.finBasis _ _

/-- A bounded interpolation field with a numbered prime-field basis. This same field
can serve either the arbitrary scalar encoding or the gadget-product encoding. -/
theorem exists_bounded_grid_basis {E : Type u} [Field E] [Fintype E] (p : ℕ) [Fact p.Prime]
    [CharP E p] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (width : ℕ) :
    ∃ (K : Type u) (_ : Field K) (_ : Fintype K) (_ : Algebra (ZMod p) K),
      ∃ (_ : E →ₐ[ZMod p] K) (d : ℕ) (_ : Basis (Fin d) (ZMod p) K),
      width < Fintype.card Kˣ ∧ Fintype.card K ≤ Fintype.card E * (width+1) ∧
      D ≤ Nat.clog 2 (Fintype.card K) ∧ d ≤ Nat.clog 2 (Fintype.card K) ∧ p ≤ Fintype.card K := by
  obtain ⟨K, hK, hfinite, ιK, hwidth', hcard⟩ := gridField E width
  rw [Nat.card_eq_fintype_card] at hwidth' hcard
  let _ : CharP K p := charP_of_injective_ringHom ιK.injective p
  let _ : Algebra (ZMod p) K := ZMod.algebra _ _
  let φ : E →ₐ[ZMod p] K := { ιK with
    commutes' := DFunLike.congr_fun (RingHom.ext_zmod (ιK.comp (algebraMap _ _)) _) }
  let BK := gridBasis p K
  exact ⟨K, hK, hfinite, inferInstance, φ, _, BK, hwidth', hcard, field_dimensions φ.toRingHom BE BK⟩

/-- A common polynomially bounded binary reader for the multiplicative gadget query
at one scale, with explicit interpolation-field and bit-width bounds. -/
def GadgetEntryReader {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J] [Field E] [Fintype E]
    {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] {D : ℕ} (BE : Basis (Fin D) (ZMod p) E)
    (q : ℕ) (hq : 0 < q) (H s : ℕ) (g : ι → MvPolynomial (Option σ) E)
    (m : ℕ) (gadgets : J → E) : Prop :=
    let width := (q-1) * ∑ t, (g t).totalDegree
    let idx := workWidth q H width
    let h := Fintype.card (Option σ)
    let b := Nat.clog 2 p
    let w := b+1
    ∃ N ≤ Fintype.card E * (width+1), width < N-1 ∧
      ∃ d, D ≤ Nat.clog 2 N ∧ d ≤ Nat.clog 2 N ∧ p ≤ N ∧
      ∃ circuit : BooleanNetwork (Fintype.card (Input σ idx D J m d w b)) 1,
        circuit.net.count ≤ jointBudget h idx D d w (Fintype.card J) m
          (gadgetBudget (Fintype.card ι) h s (q-1).size (N-1-1).size idx (Fintype.card J) m) ∧
        ∀ (i j : Index (Fin D) σ H) (μ : Exponent σ), Fits H μ →
        ∀ δ : J → ℕ, (∀ l, δ l < 2^m) →
          (∑ guess : Guess σ d w b → Bool, if circuit.eval (number (Sum.elim
            (encodeQuery idx H m i.2.val μ j.2.val i.1 j.1 δ) guess)) 0 then
              (1 : ZMod p) else 0) =
          weights BE H q hq g (.id E) μ (∏ l, gadgets l ^ δ l) i j

/-- Choose the actual interpolation extension, the limb basis and the common reader
before all basis and box indices. The resulting AND/NOT network has a resource bound
depending only on ground-field, degree, width and circuit-size parameters. -/
theorem exists_reader_over_base {σ ι J E : Type*} [Fintype σ] [Fintype ι] [Fintype J]
    [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]
    {D : ℕ} (BE : Basis (Fin D) (ZMod p) E) (q H s m : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (hg : ∀ t, circuitSize (g t) ≤ s) (gadgets : J → E) :
    GadgetEntryReader BE q hq H s g m gadgets := by
  unfold GadgetEntryReader
  intro width idx h b w
  obtain ⟨K, hK, hfinite, hAlgebra, φ, d, BK, hwidth', hcard, hD, hd, hpN⟩ :=
    exists_bounded_grid_basis p BE width
  let N := Fintype.card K
  have hsize : Fintype.card Kˣ = N-1 := Fintype.card_units K
  have hp : p < 2^w := (ResidueEntryField.dimensions_le BK (Nat.le_pow_clog Nat.one_lt_two N)).2.2
  obtain ⟨c, hc, hcount⟩ := exists_reader_network (m := m) BE BK φ hp q H width s hq
    (workWidth_fit q H width) g rfl hwidth' hg gadgets
  refine ⟨N, hcard, hsize ▸ hwidth', _, hD, hd, hpN, c, ?_, hcount⟩
  rw [← hsize]; exact hc

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryScalar

/-!
# Canonical binary encoding of an arbitrary matrix scalar

Lemma 10.1 allows any element of the finite coefficient field in a matrix query.
The input supplies its prime-field basis coordinates in binary. A linear-size
arithmetic circuit reconstructs the scalar, so one reader handles the entire
coefficient field without storing a table of its elements.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryVerifier

open ResiduePins ResidueFourier ResidueBox ResidueIndex ResidueEntryInput ResidueEntryBudget
open ResidueEntryOutput ResidueEntryVerifierCore ResidueEntryField
open VPVNP ExactQuantumFactoring MvPolynomial
open scoped BigOperators Classical

/-- Little-endian base-two reconstruction using ring-valued bits. -/
def binaryValue {R : Type*} [Ring R] : (m : ℕ) → (Fin m → R) → R
  | 0, _ => 0
  | m+1, b => 2 * binaryValue m (b ∘ Fin.succ) + b 0

/-- Reconstruct the natural numeral inside the ring, in any characteristic. -/
theorem binaryValue_bits {R : Type*} [CommRing R] (m n : ℕ) (h : n < 2^m) :
    binaryValue m (fun i => if n.testBit i.val then (1 : R) else 0) = n := by
  induction m generalizing n with
  | zero =>
    have hn : n = 0 := by simpa using h
    simp [binaryValue, hn]
  | succ m ih =>
    let k := n >>> 1
    have hk : k < 2 ^ m := by rw [pow_succ] at h; exact (Nat.div_lt_iff_lt_mul (by decide)).mpr h
    have hbits : (fun i : Fin (m+1) => if n.testBit i.val then (1:R) else 0) ∘ Fin.succ =
        (fun i => if k.testBit i.val then 1 else 0) := by
      funext i; simp [k, Nat.testBit_shiftRight, Nat.add_comm]
    have ht := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) k = n at ht
    rw [binaryValue, hbits, ih _ hk]
    cases hbit : n.testBit 0 <;> simp [hbit, Nat.bit] at ht ⊢ <;> rw [← ht] <;> push_cast <;> ring

/-- Formal evaluation commutes with binary reconstruction. -/
theorem map_binaryValue {R S : Type*} [Ring R] [Ring S] (φ : R →+* S) (m : ℕ) (b : Fin m → R) :
    φ (binaryValue m b) = binaryValue m (φ ∘ b) := by
  induction m with
  | zero => simp [binaryValue]
  | succ m ih => simp [binaryValue, ih, Function.comp_assoc, map_ofNat]

private theorem size_binaryValue {R σ : Type*} [CommRing R] (m : ℕ) (x : Fin m → σ) :
    circuitSize (binaryValue m (fun i => X (x i) : Fin m → MvPolynomial σ R)) ≤ 2*m := by
  induction m with
  | zero => simpa only [binaryValue, Nat.mul_zero, map_zero] using (circuitSize_C (σ := σ) (0:R)).le
  | succ m ih =>
    rw [binaryValue]
    let V := binaryValue m (fun i => (X (x i.succ) : MvPolynomial σ R))
    have hv : circuitSize V ≤ 2*m := ih (x ∘ Fin.succ)
    have hm := circuitSize_binOp_le .mul (C (2:R)) V
    have ha := circuitSize_binOp_le .add (C (2:R) * V) (X (x 0))
    simp only [BinOp.apply, circuitSize_C, circuitSize_X, Nat.zero_add, Nat.add_zero] at hm ha
    change circuitSize ((2 : MvPolynomial σ R) * V + X (x 0)) ≤ 2*(m+1)
    have bound : circuitSize (C (2:R) * V + X (x 0)) ≤ 2*(m+1) := by omega
    simpa only [map_ofNat] using bound

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K] [Fintype K]
variable {p idx D d w : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- The input coordinate words, interpreted through the field basis and embedding. -/
noncomputable def scalarPolynomial (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : MvPolynomial (GadgetInput σ idx (Fin D) m) K :=
  ∑ j, C (φ (BE j)) * binaryValue m (fun i => X (.inr (j,i)))

omit [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_size (σ : Type*) (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E)
    (φ : E →+* K) : circuitSize (scalarPolynomial σ idx m BE φ) ≤ D*(2*m+2) := by
  let term := fun j : Fin D => C (φ (BE j)) * binaryValue m
    (fun i => (X (.inr (j,i)) : MvPolynomial (GadgetInput σ idx (Fin D) m) K))
  have size_term (j : Fin D) : circuitSize (term j) ≤ 2*m+1 := by
    apply (circuitSize_binOp_le .mul ..).trans
    rw [circuitSize_C, Nat.zero_add]
    exact Nat.add_le_add_right (size_binaryValue m _) 1
  have size_sum (s : Finset (Fin D)) : circuitSize (∑ j ∈ s, term j) ≤ s.card*(2*m+2) := by
    induction s using Finset.induction_on with
    | empty => simpa using (circuitSize_C (σ := GadgetInput σ idx (Fin D) m) (0:K)).le
    | insert j s hj ih =>
      rw [Finset.sum_insert hj, Finset.card_insert_of_notMem hj, Nat.add_mul, one_mul]
      have := size_term j
      exact (circuitSize_binOp_le .add ..).trans (by omega)
  simpa only [scalarPolynomial, term, Finset.card_univ, Fintype.card_fin] using size_sum Finset.univ

omit [Fintype σ] [Fintype K] [Algebra (ZMod p) K] in
private theorem scalar_eval (idx m : ℕ) (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (a : E) (hm : p ≤ 2^m) (z : GadgetInput σ idx (Fin D) m → K)
    (hz : ∀ j i, z (.inr (j,i)) = if (BE.coord j a).val.testBit i.val then 1 else 0) :
    eval z (scalarPolynomial σ idx m BE φ) = φ a := by
  rw [scalarPolynomial, map_sum]
  conv_rhs => rw [← BE.sum_repr a, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, eval_C, map_binaryValue]
  have e : eval z ∘ (fun i : Fin m => X (.inr (j,i))) =
      (fun i => if (BE.coord j a).val.testBit i.val then 1 else 0) := by
    funext i; rw [Function.comp_apply, eval_X, hz]
  rw [e, binaryValue_bits m _ ((ZMod.val_lt _).trans_le hm)]
  change φ (BE j) * ((BE.coord j a).val : K) = φ (BE.coord j a • BE j)
  have hs : BE.coord j a • BE j = ((BE.coord j a).val : E) * BE j := by
    rw [Algebra.smul_def, ← map_natCast (algebraMap (ZMod p) E), ZMod.natCast_zmod_val]
  rw [hs, map_mul, map_natCast, mul_comm]

omit [Algebra (ZMod p) K] in
/-- One shared field circuit works for all additive-coordinate encodings of a coefficient,
all basis rows and all exponents. -/
theorem exists_scalar_dag (BE : Module.Basis (Fin D) (ZMod p) E) (φ : E →+* K)
    (q H width idx s m : ℕ) (hq : 0 < q) (hm : p ≤ 2^m)
    (hw : 2*H*q+3*H+q+width+1 < 2^idx) (g : ι → MvPolynomial (Option σ) E)
    (hwidth : width = (q-1) * ∑ t, (g t).totalDegree) (hg : ∀ t, circuitSize (g t) ≤ s) :
    ∃ n ≤ entryGateBudget (Fintype.card ι) (Fintype.card (Option σ)) s (q-1).size
        (Fintype.card Kˣ-1).size idx + D*(2*m+2)+1,
      ∃ c : Circuit K (GadgetInput σ idx (Fin D) m) n, ∀ a b : E, ∀ e μ k : Exponent σ,
        Fits H e → Fits H μ → Fits H k → ∀ x : Option σ → Kˣ,
        c.eval id (Sum.elim (queryAssignment q H width idx x (encode idx H e μ k) 1 (φ b))
          (fun (j,i) => if (BE.coord j a).val.testBit i.val then 1 else 0)) =
          pathSummand φ q g a b e μ k x := by
  let A := GadgetInput σ idx (Fin D) m
  let S := scalarPolynomial σ idx m BE φ
  obtain ⟨n, hn, c, hc⟩ := exists_rawEntryCircuit φ q H width idx s hq hw g hwidth hg
  let c' := c.subst (fun i => Sum.inl (Sum.inl i : A)) id
  obtain ⟨r, hr⟩ := circuitSize_spec S
  refine ⟨n+circuitSize S+1, Nat.add_le_add_right (Nat.add_le_add hn (scalar_size σ idx m BE φ)) _,
    c'.combine .mul r, ?_⟩
  intro a b e μ k he hμ hk x
  let y := queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)
  let z := Sum.elim y (fun j : Fin D × Fin m => if (BE.coord j.1 a).val.testBit j.2.val then (1:K) else 0)
  have hbase : c'.eval id z = pathSummand φ q g 1 b e μ k x := by
    simp only [c', Circuit.eval_subst, Sum.elim_inl]
    change c.eval id (queryAssignment q H width idx x (encode idx H e μ k) (1:K) (φ b)) = _
    simpa only [map_one] using hc 1 b e μ k he hμ hk x
  have hscalar : r.eval id z = φ a := by
    trans eval z r.polynomial
    · rw [Circuit.polynomial, Circuit.eval_hom]
      congr 1 <;> funext i <;> simp
    · rw [hr]
      exact scalar_eval idx m BE φ a hm z (fun _ _ => rfl)
  change (c'.combine .mul r).eval id z = _
  rw [Circuit.eval_combine, hbase, hscalar]
  simp only [BinOp.apply, pathSummand, map_one, one_mul]
  split_ifs <;> ring

end ResidueEntryVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPrivateProcedure

/-! # Calling a finite Boolean-stack procedure inside a private cell

The source branch and loop both consume their tested symbol. They lower directly
to the native returning pop instructions, preserving their exact operational
step counts. An isolated call moves the encoded input and output through a private
register bank and clears every scratch stack at return.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.PrivateProcedure

open VPVNP.RAMTape ExactQuantumFactoring.BitStackProgram

variable {K : Type} [DecidableEq K]

/-- Compile a deterministic Boolean-stack program to a finite native instruction table. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => .ofRoutine (.push k b)
  | .seq p q => (lower p).followedBy (lower q)
  | .cases k p q r => .ofRoutine (Routine.popCase k (lower p).body (lower q).body (lower r).body)
  | .loop k p q => .ofRoutine (Routine.popLoop k (fun _ => true) (lower p).body (lower q).body)

/-- All source derivations lower to native returning stack traces with exactly the original clock. -/
theorem lower_runs {p : Program K} {s u : Store K} {t : ℕ} (h : Runs p s u t) :
    (lower p).Runs t s u := by
  induction h with
  | skip s => exact Routine.runs_ret s
  | push s k b => exact Routine.runs_push k b s
  | seq _ _ ih₁ ih₂ => rw [Nat.add_comm]; exact FiniteRoutine.Runs.followedBy ih₁ ih₂
  | cases_nil hs _ ih => exact Routine.runs_popCase_empty _ _ _ _ hs ih
  | cases_false hs _ ih => exact Routine.runs_popCase_false _ _ _ _ hs ih
  | cases_true hs _ ih => exact Routine.runs_popCase_true _ _ _ _ hs ih
  | @loop_nil k p q s hs => exact Routine.Runs.popLoop_empty k (fun _ => true) (lower p).body (lower q).body hs
  | @loop_false k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_false_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂
  | @loop_true k p q s t u xs a b hs _ _ ih₁ ih₂ =>
    rw [show b+a+1=1+a+b by omega]
    exact Routine.Runs.popLoop_true_continue k (fun _ => true) (lower p).body (lower q).body hs rfl ih₁ ih₂

variable {A B : Type} {ea : A → List Bool} {eb : B → List Bool} {f : A → B}

/-- Run the procedure using its own finite registers and replace one public argument word with its result. -/
def call (p : Procedure ea eb f) (port : K) : Fragment K :=
  let enter := Fragment.moveWord (.inl port) (.inr p.input)
  let body := (Fragment.plain (lower p.program)).mount (Sum.inr (α := K))
  let leave := Fragment.moveWord (.inr p.output) (.inl port)
  (enter.seq (body.seq leave)).hide

/-- The private invocation executes the source trace and spends at most eight
steps per input and output symbol plus twelve boundary steps for the two moves. -/
theorem call_runs (p : Procedure ea eb f) (port : K) {x y : List Bool} {c : ℕ}
    (h : Runs p.program (singletonStore p.input x) (singletonStore p.output y) c)
    (s : Stacks K) (hs : s port = x) :
    ∃ t ≤ c+8*x.length+8*y.length+12, (call p port).Runs t s (Function.update s port y) := by
  let cleared := Function.update s port []
  let s₀ : Stacks (K ⊕ p.K) := Sum.elim s (fun _ => [])
  let s₁ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.input x)
  let s₂ : Stacks (K ⊕ p.K) := Sum.elim cleared (singletonStore p.output y)
  let s₃ : Stacks (K ⊕ p.K) := Sum.elim (Function.update s port y) (fun _ => [])
  obtain ⟨t₁,ht₁,h₁⟩ := Fragment.moveWord_run (src := Sum.inl port) (dst := Sum.inr p.input) (by simp) s₀ rfl
  have e₁ : Function.update (Function.update s₀ (.inl port) []) (.inr p.input) (s₀ (.inl port)) = s₁ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (s port) = _
    rw [Fragment.update_left,Fragment.update_right,hs]
    rfl
  rw [e₁] at h₁
  let body := Fragment.plain (lower p.program)
  have h₂ : (body.mount Sum.inr).Runs c s₁ s₂ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain (lower_runs h))
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₃,ht₃,h₃⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl port) (by simp) s₂
    (Function.update_self ..)
  have hy : s₂ (.inr p.output) = y := by
    change singletonStore p.output y p.output = y
    rw [singletonStore,Function.update_self]
  have e₃ : Function.update (Function.update s₂ (.inr p.output) []) (.inl port) (s₂ (.inr p.output)) = s₃ := by
    rw [hy]
    dsimp only [s₂,s₃,cleared,singletonStore]
    rw [Fragment.update_right, Function.update_idem, Function.update_eq_self, Fragment.update_left, Function.update_idem]
  rw [e₃] at h₃
  refine ⟨t₁+(c+t₃), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁ (Fragment.runs_seq _ _ h₂ h₃))⟩
  change t₁ ≤ 2*(4*(s port).length+3) at ht₁
  rw [hs] at ht₁
  rw [hy] at ht₃
  omega

/-- An isolated compiled call has a polynomial clock evaluated at the original input length. -/
noncomputable def clock (p : Procedure ea eb f) : Polynomial ℕ := 16*Polynomial.X + 9*p.bound + 12

/-- The source procedure guarantee implies a total native run and a polynomial
bound, with all caller stacks except the argument preserved verbatim. -/
theorem call_run (p : Procedure ea eb f) (port : K) (a : A) (s : Stacks K) (hs : s port = ea a) :
    ∃ t ≤ (clock p).eval (ea a).length, (call p port).Runs t s (Function.update s port (eb (f a))) := by
  obtain ⟨c,hc,hr⟩ := p.runs a
  obtain ⟨t,ht,he⟩ := call_runs p port hr s hs
  refine ⟨t,?_,he⟩
  have := p.output_length_le a
  simp only [clock,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
  omega

end CellMacro.Generator.PrivateProcedure

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicPopulationKeys

/-! # Numeric bin addresses from moved product-tile wires

A marker combines the canonical quaternion wires with the finite relative-bin
ordinal. The same key is obtained on a moved row by rewiring its tile and bin
fields. The population network therefore needs one marker per geometric address,
independently of the gaps in its numerical key space.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicPopulation

open Cover Cover.AddressCircuit ParseBatchCounts ParseBatchSort ParseBatchLookup PackedHistogram
open VPVNP.VerifierNetwork (Frame)

variable {q l r w D : ℕ} {U σ : Type*} {B : Type}

/-- Fixed numerical encoding for the finite relative-bin alphabet, including an empty alphabet. -/
noncomputable def binCode (B : Type) [Fintype B] :
    B ↪ Fin (2^(Nat.clog 2 (Fintype.card B))) :=
  (Fintype.equivFin B).toEmbedding.trans (Fin.castLEEmb (Nat.le_pow_clog (by decide) _))

/-- Key of a legal pair consisting of a moved tile and a relative bin. -/
noncomputable def tileBinCode (q l : ℕ) (b : B ↪ Fin (2^r)) :
    ((Fin q → Deck l) × B) ↪ Fin (2^(r+keyWidth q l)) where
  toFun a := numberWords _ (prepend (keyWord q l a.1) ((numberWords r).symm (b a.2)))
  inj' := by
    intro a c h
    have he := (numberWords _).injective h
    apply Prod.ext
    · apply (productKey q l).injective
      apply congrArg (numberWords _)
      funext j
      simpa only [prepend_high] using congrFun he (highPin r j)
    · apply b.injective
      apply (numberWords r).symm.injective
      funext j
      simpa only [prepend_low] using congrFun he (lowPin (keyWidth q l) j)

/-- Join the moved tile's actual physical slots and the relative-bin wires without gates. -/
def tilePins (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) : Pins U σ (r+keyWidth q l) w where
  active := active
  key u := prepend (tile u ∘ (keySlots q l).symm) (rel u)
  width := width

/-- Rewiring a valid tile and relative field yields its numeric bin key. -/
theorem tilePins_address (active : U → σ) (tile : U → ProductSlots q l → σ)
    (rel : U → Fin r → σ) (width : U → Fin w → σ) (x : σ → Bool)
    (b : B ↪ Fin (2^r)) (u : U) (a : (Fin q → Deck l) × B)
    (ht : x ∘ tile u = productWires l a.1) (hb : x ∘ rel u = (numberWords r).symm (b a.2)) :
    value (x ∘ (tilePins active tile rel width).key u) = (tileBinCode q l b a).val := by
  have hp : x ∘ (tile u ∘ (keySlots q l).symm) = keyWord q l a.1 := by
    funext j
    exact congrFun ht ((keySlots q l).symm j)
  change value (x ∘ prepend _ _) = value (prepend _ _)
  rw [prepend_map,hp,hb]

variable [Fintype U] [Fintype B] [Fintype σ]
variable {P : Type*} {bits : P → ℕ} (N : Crossing.Network D P bits)
    (bin : N.Edge → Option ((Fin q → Deck l) × B)) (slot : N.Edge ↪ U)
    (active : U → σ) (tile : U → ProductSlots q l → σ) (rel : U → Fin r → σ)
    (width : U → Fin w → σ) (code : B ↪ Fin (2^r))

/-- Exact bin populations on all legal product-tile addresses of a sparse moved table. -/
theorem tileFrame_count (x : σ → Bool)
    (enabled : ∀ e, x (active (slot e)) = (bin e).isSome)
    (empty : ∀ u, u ∉ Set.range slot → x (active u) = false)
    (tileWord : ∀ e a, bin e = some a → x ∘ tile (slot e) = productWires l a.1)
    (binWord : ∀ e a, bin e = some a → x ∘ rel (slot e) = (numberWords r).symm (code a.2))
    (widthWord : ∀ e a, bin e = some a → value (x ∘ width (slot e)) = N.width e)
    (fits : ∀ a, SeedIntervals.count N bin a < 2^w) (a : (Fin q → Deck l) × B) :
    value (fun j => (frame (tilePins active tile rel width) (tileBinCode q l code)).eval x (a,j)) =
      SeedIntervals.count N bin a :=
  frame_count _ _ _ _ _ _ ⟨enabled, empty, fun e a he =>
    tilePins_address _ _ _ _ _ _ _ _ (tileWord e a he) (binWord e a he), widthWord⟩ fits a

/-- Size on the actual cover: one marker per legal tile/bin pair. The key has
ninety bits per cover level per factor, plus the relative-bin ordinal. -/
theorem tileFrame_size :
    let n := Fintype.card U + Fintype.card (Fin q → Deck l)*Fintype.card B
    (frame (tilePins active tile rel width) (tileBinCode q l code)).size ≤
      2*(n+1)*laneCost (Nat.clog 2 n) (r+q*(30*(l+1)*3)) w := by
  simpa only [Fintype.card_prod] using frame_size (tilePins active tile rel width) (tileBinCode q l code)

end Shortening.PublicPopulation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckInverseFrame

/-! # Inverting a dynamically selected product-deck key

The score uses pullback translation. Actual geometric posttranslation
therefore uses the inverse of the selected group element. For the norm-one
quaternion deck group, inversion conjugates the four coordinates, so its
gate cost is polynomial in the depth even before sharing it across rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open RationalHitting RationalHitting.StackLanguage BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private abbrev Input := {m : ℕ // 0 < m} × BinaryCoords

private def complement (m v : ℕ) := ((m : ℤ)-(v : ℤ)).natAbs % m

private def conjugateCoords (p : Input) : BinaryCoords :=
  let x := p.2
  (x.1,complement p.1 x.2.1,complement p.1 x.2.2.1,complement p.1 x.2.2.2)

private theorem conjugate_poly : Poly conjugateCoords := by
  have neg {f : Input → ℕ} (hf : Poly f) : Poly (fun p => complement p.1 (f p)) := by
    have h := Poly.natDifferenceAbs.comp ((Poly.subtypeVal _ |>.comp Poly.fst).pair hf)
    exact modularRemainder_poly.comp (h.pair Poly.fst)
  exact Poly.pair (by fun_prop) ((neg (by fun_prop)).pair
    ((neg (by fun_prop)).pair (neg (by fun_prop))))

private theorem complement_val {m : ℕ} [NeZero m] (v : ZMod m) :
    complement m v.val = (-v).val := by
  have hv := (ZMod.val_lt v).le
  have hd : (((m : ℤ) - (v.val : ℤ)).natAbs) = m-v.val := by
    rw [← Nat.cast_sub hv,Int.natAbs_natCast]
  rw [complement,hd,← ZMod.val_natCast,Nat.cast_sub hv,ZMod.natCast_self,zero_sub,ZMod.natCast_zmod_val]

private theorem conjugate_correct (l : ℕ) (x : Deck l) :
    conjugateCoords (⟨7^l,by positivity⟩,binaryCoords l (deckAddress l x).val) =
      binaryCoords l (deckAddress l x⁻¹).val := by
  obtain ⟨v,rfl⟩ := QuotientGroup.mk'_surjective ((gamma l).subgroupOf (gamma 1)) x
  change conjugateCoords (_,binaryCoords l (reduce l v.val.val)) =
    binaryCoords l (reduce l (v.val⁻¹ : Orderˣ).val)
  rw [inverse_star v.val v.2.1]
  rcases v.val.val with ⟨s,i,j,k⟩
  simp [conjugateCoords,binaryCoords,reduce,QuaternionAlgebra.star_mk,complement_val]

/-- Modular conjugation computes the inverse deck address on the physical
coordinate bits with a polynomial number of gates in the cover depth. -/
theorem deckInverse_frames :
    ∃ C e : ℕ, ∀ l, ∃ f : Frame (Slots (width l)) (Slots (width l)),
      f.size ≤ C*(l+1)^e ∧ ∀ x : Deck l, f.eval (deckWires l x) = deckWires l x⁻¹ := by
  obtain ⟨p⟩ := conjugate_poly
  let wt : TimeBound := 40*TimeBound.variable
  obtain ⟨C,e,hce⟩ := procedureFrames p wt
  let bound : TimeBound := 3*wt + .const C*TimeBound.variable^e
  obtain ⟨D,z,_,_,hb⟩ := bound.growth
  refine ⟨D,z,?_⟩
  intro l
  let W := 40*(l+1)
  let pre := codeWord (7^l).bits
  let prep := prependFrame (width l) W pre
  let run := programFrame p.program p.input p.output W (p.bound.eval W)
  have hw : width l ≤ W := by dsimp [width,W]; omega
  let pick (j : Slots (width l)) : Slots W := (j.1.castLE hw,j.2)
  refine ⟨(run.subst prep).select pick, ?_, ?_⟩
  · have hs : run.size ≤ C*(l+1)^e := hce l
    have hh := hb (l+1) (by omega)
    simp only [bound,wt,TimeBound.eval_add,TimeBound.eval_mul,TimeBound.eval_numeral,
      TimeBound.eval_const,TimeBound.eval_variable,TimeBound.eval_pow] at hh
    simpa only [Frame.select_size,Frame.subst_size] using
      (Nat.add_le_add (prependFrame_size (width l) W pre) hs).trans hh
  · intro x
    let X := (deckAddress l x).val
    let src : Input := (⟨7^l,by positivity⟩,binaryCoords l X)
    obtain ⟨t,ht,he⟩ := p.correct src
    have hs : (code src).length+1 ≤ W := by
      change (pre ++ word l X).length+1 ≤ W
      have hx := word_length l X
      have hm := modulus_length l
      simp only [pre,List.length_append,codeWord_length,W,width] at hx ⊢
      omega
    have hv := programFrame_correct p.program p.input p.output he (W := W) (by omega)
      (ht.trans (p.bound.monotone hs))
    have hpre := prependFrame_correct (width l) W pre (word l X) (word_length ..)
    funext i
    change ((run.subst prep).select pick).eval (padded (width l) (word l X)) i = _
    rw [Frame.select_eval,Frame.subst_eval,hpre]
    have heval := congrFun hv (pick i)
    change _ = padded W (code (conjugateCoords src)) (pick i) at heval
    rw [show conjugateCoords src = binaryCoords l (deckAddress l x⁻¹).val from conjugate_correct l x] at heval
    exact heval

/-- Inverting the key output by the score circuit and exposing all physical
posttranslation wires takes one modular conjugation per surface factor. -/
theorem inverseKey_frames :
    ∃ C e : ℕ, ∀ q l, ∃ f : Frame (Fin (keyWidth q l)) (ProductSlots q l),
      f.size ≤ 1+q*C*(l+1)^e ∧ ∀ h : Fin q → Deck l, f.eval (keyWord q l h) = productWires l h⁻¹ := by
  obtain ⟨C,e,hC⟩ := deckInverse_frames
  refine ⟨C,e,?_⟩
  intro q l
  obtain ⟨inv,hs,he⟩ := hC l
  let input (i : Fin q) := Frame.initial (fun b => keySlots q l (i,b))
  let each (i : Fin q) := inv.subst (input i)
  obtain ⟨all,ha,hev⟩ := Crossing.exists_parallelFrames each
  refine ⟨all.select (fun j : ProductSlots q l => ⟨j.1,j.2⟩), ?_, ?_⟩
  · have hsize : all.size ≤ 1 + q*inv.size := by simpa [each,input] using ha
    exact hsize.trans (Nat.add_le_add_left (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left q hs) 1)
  · intro h
    funext ⟨i,b⟩
    have hi : (input i).eval (keyWord q l h) = deckWires l (h i) := funext fun _ => by simp [input]
    rw [Frame.select_eval,hev,Frame.subst_eval,hi,he]
    rfl

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end
