module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0024
public import OAI.Computability.QuantumFactoring.ArithmeticPredicates
public import OAI.Computability.QuantumFactoring.BooleanFold
public import OAI.Computability.VPVNP.PolynomialBounds
public import OAI.Computability.RationalHitting.ProcedurePairs

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryFieldProgram

/-! # Compile field straight-line evaluations on a residue branch

The Boolean compiler retains every previously computed field value. Input variables and
gate references select already available wires. Thus the bit-gate cost grows linearly with
the arithmetic DAG size, regardless of fanout.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP

variable {p s d w k : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]

/-- Additional bit gates allowed per arithmetic gate, including two literal operands. -/
def stepCost (d w : ℕ) : ℕ := 2*(d*w*w) + fieldGateCost d w

private structure Bank (B : Module.Basis (Fin d) (ZMod p) K) (w : ℕ)
    (P : Program K (Fin s) k) where
  width : ℕ
  net : BooleanNetwork (s*(d*w)) width
  varWire : Fin s → Fin (d*w) → Fin width
  gateWire : Fin k → Fin (d*w) → Fin width
  cost : net.net.count ≤ k*stepCost d w
  inputs (x : Fin (s*(d*w)) → Bool) (i : Fin s) :
    net.eval x ∘ varWire i = block x i
  gates (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) (i : Fin k) :
    Represents B (net.eval x ∘ gateWire i) (P.run id f i)

private noncomputable def readNet {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) : Ref K (Fin s) k → BooleanNetwork A.width (d*w)
  | .var i => select (A.varWire i)
  | .gate j => select (A.gateWire j)
  | .const a => fieldConst A.width w B a

private theorem readNet_count {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (r : Ref K (Fin s) k) : (readNet A r).net.count ≤ d*w*w := by
  cases r with
  | var | gate => exact Nat.zero_le _
  | const => exact fieldConst_count _ _

private theorem readNet_value {B : Module.Basis (Fin d) (ZMod p) K} {P : Program K (Fin s) k}
    (A : Bank B w P) (hp : p < 2^w) (r : Ref K (Fin s) k) (x : Fin (s*(d*w)) → Bool)
    (f : Fin s → K) (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((readNet A r).eval (A.net.eval x)) (r.read id f (P.run id f)) := by
  cases r with
  | var i => simpa only [readNet, eval_select, A.inputs, Ref.read] using h i
  | gate i => exact A.gates _ _ h i
  | const a => exact fieldConst_value hp _ _ _

private noncomputable def bank (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (P : Program K (Fin s) k) : Bank B w P := by
  induction P with
  | nil => exact ⟨_, select id, fun i j => finProdFinEquiv (i,j), Fin.elim0,
      by simp, fun _ _ => rfl, fun _ _ _ i => i.elim0⟩
  | @snoc k P op r t A =>
    let new := ((readNet A r).pair (readNet A t)).comp (fieldGate w B op)
    let N := A.net.comp ((select id).pair new)
    let oldVar := fun i => Fin.castAdd (d*w) ∘ A.varWire i
    let oldGate := fun i => Fin.castAdd (d*w) ∘ A.gateWire i
    let gates : Fin (k+1) → Fin (d*w) → Fin (A.width + d*w) :=
      Fin.snoc oldGate (Fin.natAdd A.width)
    have hN (x) : N.eval x = Fin.append (A.net.eval x) (new.eval (A.net.eval x)) := by
      simp only [N, eval_comp, eval_pair, eval_select, Function.comp_id]
    refine ⟨_, N, oldVar, gates, ?_, ?_, ?_⟩
    · have hr := readNet_count A r
      have ht := readNet_count A t
      have hg := fieldGate_count (w := w) B op
      simp only [N, new, count_comp, count_pair, count_select, zero_add, Nat.succ_mul]
      have ha := A.cost
      unfold stepCost at *
      omega
    · intro x i
      rw [hN, ← A.inputs x i]
      funext j
      exact Fin.append_left _ _ _
    · intro x f h i
      rw [hN]
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [show gates (Fin.last k) = Fin.natAdd A.width from Fin.snoc_last ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ Fin.natAdd A.width) =
          new.eval (A.net.eval x) from funext (fun _ => Fin.append_right ..)]
        simp only [new, eval_comp, eval_pair, Program.run, Fin.lastCases_last]
        exact fieldGate_value hp _ _ _ _ _ _ (readNet_value A hp r x f h)
          (readNet_value A hp t x f h)
      · rw [show gates j.castSucc = oldGate j from Fin.snoc_castSucc ..]
        rw [show (Fin.append (A.net.eval x) (new.eval (A.net.eval x)) ∘ oldGate j) =
          A.net.eval x ∘ A.gateWire j from funext (fun _ => Fin.append_left ..)]
        simpa only [Program.run, Fin.lastCases_castSucc] using A.gates x f h j

/-- Simulate an exact field circuit on the guessed basis coordinates. -/
noncomputable def compile (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) : BooleanNetwork (s*(d*w)) (d*w) :=
  let A := bank B hp C.program
  A.net.comp (readNet A C.output)

/-- The simulation produces the canonical binary limbs of the evaluated field expression. -/
theorem compile_value (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (x : Fin (s*(d*w)) → Bool) (f : Fin s → K)
    (h : ∀ i, Represents B (block x i) (f i)) :
    Represents B ((compile B hp C).eval x) (C.eval id f) := by
  rw [compile, eval_comp]
  exact readNet_value _ hp _ _ _ h

/-- The arithmetic DAG may reuse gates without increasing the linear factor in its size. -/
theorem compile_count (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) :
    (compile B hp C).net.count ≤ k*stepCost d w + d*w*w := by
  rw [compile, count_comp]
  exact Nat.add_le_add (bank B hp C.program).cost (readNet_count _ _)

/-- The AND/NOT circuit for any requested output bit of the simulated field register. -/
noncomputable def outputCircuit (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (j : Fin (d*w)) :
    BooleanTranscript.Circuit (Fin (s*(d*w))) (compile B hp C).net.count :=
  Transcript.circuit _ j

/-- Every projected output bit is computed by the live processor's circuit interpreter. -/
theorem outputCircuit_eval (B : Module.Basis (Fin d) (ZMod p) K) (hp : p < 2^w)
    (C : Circuit K (Fin s) k) (j : Fin (d*w)) (x : Fin (s*(d*w)) → Bool) :
    (outputCircuit B hp C j).eval x = (compile B hp C).eval x j :=
  Transcript.circuit_eval _ _ _

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryBasis

/-! # Binary selection of residue basis elements and linear projections

The row index chooses one advised basis element and the column index chooses one
prime-field coordinate functional. Both indices are ordinary little-endian words.
Selection scans only the basis dimension, irrespective of the field cardinality.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryBasis

open ExactQuantumFactoring BooleanNetwork BitArithmetic BorderVNP.ResidueEntryField

variable {n r m D d w p : ℕ}

private def addressMatch (addr : Fin r → Fin n) (i : Fin D) : BooleanNetwork n 1 :=
  ((select addr).pair (literal n r i.val)).comp (wordEq r)

private theorem matches_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (x : Fin n → Bool) (i : Fin D) :
    (addressMatch addr i).eval x 0 = true ↔ value (x ∘ addr) = i.val := by
  rw [addressMatch,eval_comp,eval_pair,wordEq_eval,decide_eq_true_eq,eval_select]
  change bitsValue (x ∘ addr) = bitsValue ((wordConstant (.ofNat r i.val)).eval x) ↔ _
  rw [wordConstant_eval]
  change bitsValue (x ∘ addr) = BitVec.ofNat r i.val ↔ (bitsValue (x ∘ addr)).toNat = i.val
  have hi := i.isLt.trans_le hr
  constructor
  · intro e; rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi]
  · intro e; exact BitVec.eq_of_toNat_eq (by rw [e,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hi])

private theorem matches_count (addr : Fin r → Fin n) (i : Fin D) :
    (addressMatch addr i).net.count ≤ 97*r+21 := by
  have h := wordEq_count r
  simp only [addressMatch,count_comp,count_pair,count_select,literal,wordConstant_count]
  omega

/-- Scan all `D` possible binary indices and select the matching supplied output word.
Every bit is zero when the input index exceeds the last row. -/
def indexed (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) : BooleanNetwork n m :=
  vector fun b => any (List.ofFn fun i =>
    (addressMatch addr i).band ((rows i).rewire fun _ => b))

/-- Precise bitwise semantics, valid even on an out-of-range row. -/
theorem indexed_eval (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (b : Fin m) :
    (indexed addr rows).eval x b = true ↔ ∃ i : Fin D, value (x ∘ addr) = i.val ∧
      (rows i).eval x b = true := by
  simp only [indexed,eval_vector,any_eval,List.mem_ofFn,exists_exists_eq_and,eval_band,
    Bool.and_eq_true,matches_eval hr,eval_rewire,Function.comp_apply]

/-- At a given in-range index the whole selected word equals the corresponding row. -/
theorem indexed_at (hr : D ≤ 2^r) (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m)
    (x : Fin n → Bool) (i : Fin D) (hi : value (x ∘ addr) = i.val) :
    (indexed addr rows).eval x = (rows i).eval x := by
  funext b
  apply Bool.eq_iff_iff.mpr
  rw [indexed_eval hr,hi]
  constructor
  · rintro ⟨j,h,hb⟩
    exact Fin.ext h ▸ hb
  · intro h; exact ⟨i,rfl,h⟩

/-- The lookup gate cost is polynomial in both table dimensions, the address width,
and the maximum gate count of a supplied row. -/
def lookupBudget (D m r s : ℕ) := m*(D*(97*r+s+26)+1)

/-- Polynomially many rows of polynomial width and cost give polynomial lookup size. -/
theorem polynomiallyBounded_lookupBudget {D m r s : ℕ → ℕ}
    (hD : VPVNP.PolynomiallyBounded D) (hm : VPVNP.PolynomiallyBounded m)
    (hr : VPVNP.PolynomiallyBounded r) (hs : VPVNP.PolynomiallyBounded s) :
    VPVNP.PolynomiallyBounded fun n => lookupBudget (D n) (m n) (r n) (s n) :=
  let c := VPVNP.PolynomiallyBounded.const
  hm.mul ((hD.mul ((((c 97).mul hr).add hs).add (c 26))).add (c 1))

/-- The gate count of the complete word selector. -/
theorem indexed_count (addr : Fin r → Fin n) (rows : Fin D → BooleanNetwork n m) (s : ℕ)
    (hs : ∀ i, (rows i).net.count ≤ s) : (indexed addr rows).net.count ≤ lookupBudget D m r s := by
  apply count_vector_le
  intro b
  let cs := List.ofFn fun i => (addressMatch addr i).band ((rows i).rewire fun _ : Fin 1 => b)
  have h := any_count (c := 97*r+s+22) cs (by
    intro v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    simp only [count_band,count_rewire]
    have := matches_count addr i
    have := hs i
    omega)
  simpa only [cs,List.length_ofFn,Nat.add_assoc] using h

/-- Lookup of an arbitrary advised bit table with the minimal binary address width. -/
def adviceLookup (tab : Fin D → Fin m → Bool) : BooleanNetwork (Nat.clog 2 D) m :=
  indexed id fun i => vector fun b => constant (tab i b)

/-- The advised lookup returns exactly the addressed row. -/
theorem adviceLookup_at (tab : Fin D → Fin m → Bool) (x : Fin (Nat.clog 2 D) → Bool)
    (i : Fin D) (hi : value x = i.val) : (adviceLookup tab).eval x = tab i := by
  unfold adviceLookup
  rw [indexed_at (Nat.le_pow_clog Nat.one_lt_two D) _ _ _ i (by simpa using hi)]
  funext b
  simp

/-- Out-of-range addresses return the zero word. -/
theorem adviceLookup_outside (tab : Fin D → Fin m → Bool) (x : Fin (Nat.clog 2 D) → Bool)
    (hi : D ≤ value x) : (adviceLookup tab).eval x = fun _ => false := by
  funext b
  apply Bool.eq_false_iff.mpr
  intro hx
  rw [adviceLookup,indexed_eval (Nat.le_pow_clog Nat.one_lt_two D)] at hx
  obtain ⟨i,h,_⟩ := hx
  change value x = i.val at h
  exact (Nat.not_lt_of_ge hi) (h ▸ i.isLt)

/-- The advised table of width-`m` bit strings uses polynomially many gates. -/
theorem adviceLookup_count (tab : Fin D → Fin m → Bool) :
    (adviceLookup tab).net.count ≤ lookupBudget D m (Nat.clog 2 D) m :=
  indexed_count _ _ _ (fun _ => by simp)

variable {K : Type*} [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Select a supplied basis element or its image in the interpolation extension. -/
noncomputable def basisLookup (w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    BooleanNetwork (Nat.clog 2 D) (d*w) :=
  adviceLookup fun i => (fieldConst 0 w B (u i)).eval Fin.elim0

/-- An addressed row really represents its supplied element in the interpolation-field basis. -/
theorem basisLookup_at (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K)
    (x : Fin (Nat.clog 2 D) → Bool) (i : Fin D) (hi : value x = i.val) :
    Represents B ((basisLookup w B u).eval x) (u i) := by
  rw [basisLookup,adviceLookup_at _ x i hi]
  exact fieldConst_value hp B (u i) Fin.elim0

/-- Basis-word advice has polynomial size in both basis dimensions and the prime limb width. -/
theorem basisLookup_count (B : Module.Basis (Fin d) (ZMod p) K) (u : Fin D → K) :
    (basisLookup w B u).net.count ≤ lookupBudget D (d*w) (Nat.clog 2 D) (d*w) :=
  adviceLookup_count _

/-- Select the column's prime-field linear functional using its binary index. The input
is the column index followed by the interpolation-field element. -/
noncomputable def projectionLookup (r w : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (r+d*w) w :=
  indexed (Fin.castAdd (d*w)) fun i => (select (Fin.natAdd r)).comp (linearLimb B (π i))

/-- The selected linear form yields the actual prime-field value of the column. -/
theorem projectionLookup_at (hr : D ≤ 2^r) (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (idx : Fin r → Bool) (i : Fin D) (hi : value idx = i.val)
    (x : Fin (d*w) → Bool) (a : K) (hx : Represents B x a) :
    value ((projectionLookup r w B π).eval (Fin.append idx x)) = (π i a).val := by
  have hl : Fin.append idx x ∘ Fin.castAdd (d*w) = idx := by ext; simp
  have hh : Fin.append idx x ∘ Fin.natAdd r = x := by ext; simp
  rw [projectionLookup,indexed_at hr _ _ _ i (by rw [hl]; exact hi),eval_comp,eval_select,hh]
  exact linearLimb_value hp B (π i) a x hx

/-- Cost of the binary-indexed coordinate projection over the prime field. -/
theorem projectionLookup_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (projectionLookup r w B π).net.count ≤
      lookupBudget D w r (w+d*(w+limbCost w+limbCost w)) :=
  indexed_count _ _ _ fun i => by
    simpa only [count_comp,count_select,zero_add] using linearLimb_count (w := w) B (π i)

end ResidueEntryBasis

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.StackFramePairCode

/-!
# Framing two bounded serialized words

The first absent slot selects the length of the first field. With that length fixed,
each output wire reads one input bit or a literal. The first field uses a false marker
before each bit and a true terminator, exactly as in the stack language's pair encoding.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace StackFrame

open RationalHitting.StackLanguage
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

private def slotExpr {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ) (b : Option Bool) :
    Expr σ :=
  if h : i < W then .input (wire (⟨i, h⟩, b)) else .const (decide (none = b))

private theorem slotExpr_eval {σ : Type*} {W : ℕ} (wire : Slots W → σ) (u : σ → Bool)
    (w : List Bool) (hw : w.length ≤ W) (hu : ∀ j, u (wire j) = padded W w j)
    (i : ℕ) (b : Option Bool) :
    (slotExpr wire i b).eval u = decide (w[i]? = b) := by
  by_cases h : i < W
  · simp [slotExpr, h, Expr.eval, hu, padded]
  · simp [slotExpr, h, Expr.eval, List.getElem?_eq_none (show w.length ≤ i by omega)]

private theorem slotExpr_size {σ : Type*} {W : ℕ} (wire : Slots W → σ) (i : ℕ)
    (b : Option Bool) : (slotExpr wire i b).size = 1 := by
  unfold slotExpr
  split <;> rfl

private abbrev PairInput (W₁ W₂ : ℕ) := Slots W₁ ⊕ Slots W₂

private def atLength {W₁ W₂ : ℕ} (k : ℕ) : Expr (PairInput W₁ W₂) :=
  .and (slotExpr Sum.inl k none)
    (if k = 0 then .const true else .not (slotExpr Sum.inl (k-1) none))

private theorem atLength_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁) (k : ℕ) :
    (atLength k).eval (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (k = x.length) := by
  have hs (i : ℕ) := slotExpr_eval (W := W₁) Sum.inl
    (Sum.elim (padded W₁ x) (padded W₂ y)) x hx (fun _ => rfl) i none
  have hs' (i : ℕ) : (slotExpr Sum.inl i none).eval
      (Sum.elim (padded W₁ x) (padded W₂ y)) = decide (x.length ≤ i) := by
    rw [hs]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, List.getElem?_eq_none_iff]
  by_cases h : k = 0
  · subst k
    simp only [atLength, ite_true, Expr.eval, hs', Bool.and_true]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    omega
  · rw [atLength, ite_eq_right h]
    apply Bool.eq_iff_iff.mpr
    simp only [Expr.eval, hs', Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not]
    omega

private theorem atLength_size {W₁ W₂ : ℕ} (k : ℕ) : (atLength (W₁ := W₁) (W₂ := W₂) k).size ≤ 4 := by
  unfold atLength
  split_ifs <;> simp [Expr.size, slotExpr_size]

private theorem codeWord_lookup (x : List Bool) (j : ℕ) (hj : j < 2*x.length) :
    (codeWord x)[j]? = if j % 2 = 0 then some false else x[j / 2]? := by
  induction x generalizing j with
  | nil => simp at hj
  | cons b x ih =>
    cases j with
    | zero => rfl
    | succ j =>
      cases j with
      | zero => rfl
      | succ j =>
        have hj' : j < 2*x.length := by simp only [List.length_cons] at hj; omega
        have hd : (j+1+1)/2 = j/2+1 := by omega
        have hm : (j+1+1)%2 = j%2 := by omega
        simpa [codeWord, hd, hm] using ih j hj'

private theorem codeWord_end (x : List Bool) : (codeWord x)[2*x.length]? = some true := by
  induction x with
  | nil => rfl
  | cons b x ih => simpa [codeWord, Nat.mul_add] using ih

private def pairSlot {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) : Expr (PairInput W₁ W₂) :=
  if j < 2*k then
    if j % 2 = 0 then .const (decide (some false = b)) else slotExpr Sum.inl (j/2) b
  else if j = 2*k then .const (decide (some true = b))
  else slotExpr Sum.inr (j-(2*k+1)) b

private theorem pairSlot_eval {W₁ W₂ : ℕ} (x y : List Bool) (hx : x.length ≤ W₁)
    (hy : y.length ≤ W₂) (j : ℕ) (b : Option Bool) :
    (pairSlot x.length j b).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      decide ((codeWord x ++ y)[j]? = b) := by
  have hl := codeWord_length x
  by_cases h : j < 2*x.length
  · rw [List.getElem?_append_left (by omega), codeWord_lookup x j h]
    by_cases hm : j%2 = 0
    · simp [pairSlot, h, hm, Expr.eval]
    · simpa only [pairSlot, ite_eq_left h, ite_eq_right hm] using
        slotExpr_eval Sum.inl _ x hx (fun _ => rfl) (j/2) b
  · by_cases he : j = 2*x.length
    · rw [List.getElem?_append_left (by omega), he, codeWord_end]
      simp [pairSlot, Expr.eval]
    · rw [List.getElem?_append_right (by omega), hl]
      simpa only [pairSlot, ite_eq_right h, ite_eq_right he] using
        slotExpr_eval Sum.inr _ y hy (fun _ => rfl) _ b

private theorem pairSlot_size {W₁ W₂ : ℕ} (k j : ℕ) (b : Option Bool) :
    (pairSlot (W₁ := W₁) (W₂ := W₂) k j b).size = 1 := by
  unfold pairSlot
  split_ifs <;> simp [Expr.size, slotExpr_size]

private def pairOutput {W₁ W₂ Wout : ℕ} (o : Slots Wout) : Expr (PairInput W₁ W₂) :=
  Expr.disjoin (List.ofFn fun k : Fin (W₁+1) =>
    Expr.and (atLength k.val) (pairSlot k.val o.1.val o.2))

/-- Boolean frame for two separately padded fields in the stack language's pair format.
The output may be truncated to any desired width. -/
noncomputable def pairCodeFrame (W₁ W₂ Wout : ℕ) : Frame (Slots W₁ ⊕ Slots W₂) (Slots Wout) :=
  (Frame.initial id).step pairOutput

/-- Framing agrees bit for bit with the actual variable-length serialization. -/
theorem pairCodeFrame_correct {W₁ W₂ Wout : ℕ} (x y : List Bool)
    (hx : x.length ≤ W₁) (hy : y.length ≤ W₂) :
    (pairCodeFrame W₁ W₂ Wout).eval (Sum.elim (padded W₁ x) (padded W₂ y)) =
      padded Wout (pairCode id id (x,y)) := by
  let u := Sum.elim (padded W₁ x) (padded W₂ y)
  have hi : (Frame.initial id).eval u = u := funext fun _ => by simp
  funext o
  change ((Frame.initial id).step pairOutput).eval u o = _
  rw [Frame.step_eval, hi]
  apply Bool.eq_iff_iff.mpr
  simp only [pairOutput, Expr.eval_disjoin_true, List.mem_ofFn, exists_exists_eq_and,
    Expr.eval, Bool.and_eq_true, u, atLength_eval x y hx, decide_eq_true_eq,
    padded, pairCode, id_eq]
  constructor
  · rintro ⟨k,hk,hv⟩
    rw [hk,pairSlot_eval x y hx hy] at hv
    exact hv
  · intro h
    refine ⟨⟨x.length, by omega⟩,rfl,?_⟩
    rw [pairSlot_eval x y hx hy]
    exact h

/-- Each one-hot output slot uses a linear scan of the first-field width. -/
theorem pairCodeFrame_size (W₁ W₂ Wout : ℕ) :
    (pairCodeFrame W₁ W₂ Wout).size ≤ 30 * Wout * (W₁+1) := by
  have h (o : Slots Wout) : (pairOutput (W₁ := W₁) (W₂ := W₂) o).size ≤ 10*(W₁+1) := by
    unfold pairOutput
    apply (Expr.size_disjoin_le _ 6 ?_).trans
    · simp; omega
    · intro e he
      obtain ⟨k,rfl⟩ := List.mem_ofFn.mp he
      simp only [Expr.size, pairSlot_size]
      have h := atLength_size (W₁ := W₁) (W₂ := W₂) k.val
      omega
  apply (Frame.step_size_le (Frame.initial id) _ _ h).trans
  simp [Slots]
  nlinarith

end StackFrame

end BorderVNP
end Computability
end OAI

end
