module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0056
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import OAI.Computability.BorderVNP.PlaneProof.S0048
public import OAI.Computability.BorderVNP.PlaneProof.S0049
public import Mathlib.Order.Interval.Finset.Fin
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0006

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseBatchChildren

/-! # The physical child-address verifier for an ordered parse block

Each production requests two rows at its preorder child positions. The payload
is the declared layer and state. Canonical formatting, the root and interval
tests, and both sorted reads together certify the entire raw block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchChildren

open VPVNP VPVNP.VerifierNetwork ParseRecords ParseBatchSort ParseBatchLookup ParseBatchTrees
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {m g n : ℕ}

/-- Physical input and output fields available after running the local row verifier. -/
abbrev Live (m g n : ℕ) (d : Fin n) := RowPins m g n d ⊕ (Fin (2*d.val+1) × BitSlot (workingWidth m g n))

private def tabWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j =>
  (rawWord (workingWidth m g n) k j).rename (fun t => .inl (u,t))

private def reqWord (m g : ℕ) (d : Fin n) (u : Fin (2*d.val+1)) (k : Fin 6) :
    Fin (workingWidth m g n) → Expr (Live m g n d) := fun j => .input (.inr (u,.inr (k,j)))

/-- Each table payload and requested payload consists of a layer word and a state word. -/
def columns (m g : ℕ) (d : Fin n) : TwoReads.Columns (Live m g n d) (2*d.val+1)
    (workingWidth m g n) (workingWidth m g n + workingWidth m g n) where
  table u := prepend (tabWord m g d u 1) (tabWord m g d u 0)
  active u := .input (.inr (u,.inl true))
  address u s := reqWord m g d u (if s then 3 else 0)
  payload u s := prepend (reqWord m g d u (if s then 4 else 1))
    (reqWord m g d u (if s then 5 else 2))

private theorem columns_size (m g : ℕ) (d : Fin n) : TwoReads.UnitFields (columns m g d) := by
  have ht (u : Fin (2*d.val+1)) (k : Fin 6) (j) : (tabWord m g d u k j).size ≤ 1 := by
    simp [tabWord, rawWord_size]
  refine ⟨fun u => forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
    (tabWord m g d u 1) (tabWord m g d u 0) (ht u 1) (ht u 0), fun _ => le_rfl,
    fun _ _ _ => le_rfl, ?_⟩
  intro u s
  apply forall_prepend (fun e : Expr (Live m g n d) => e.size ≤ 1)
  · exact fun _ => le_rfl
  · exact fun _ => le_rfl

private theorem prepend_eq_iff {w a : ℕ} {u v : Fin a → Bool} {x y : Fin w → Bool} :
    prepend u x = prepend v y ↔ value u = value v ∧ value x = value y := by
  constructor
  · intro h
    have hi := congrArg (· ∘ highPin w) h
    have lo := congrArg (· ∘ lowPin a) h
    rw [high_prepend, high_prepend] at hi
    rw [low_prepend, low_prepend] at lo
    exact ⟨congrArg value hi, congrArg value lo⟩
  · rintro ⟨hi,lo⟩
    rw [value_injective _ hi, value_injective _ lo]

private theorem child_checks_iff (d : Fin n) (h : Fin g)
    (z : RowPins m g n d → Bool)
    (rs : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n)
    (hz : ∀ u, unpack m g n (fieldsOfBits fun j => z (u,j)) = some (rs u)) :
    TwoReads.Checks (columns m g d) ((rowFrame m d h).withInput.eval z) ↔
      ∀ u, ∀ q ∈ childRequests u.val (rs u), ∃ t : Fin (2*d.val+1),
        t.val = q.address ∧ depth (rs t) = q.layer ∧ state (rs t) = q.parent := by
  let E := fun e : Expr (Live m g n d) => e.eval ((rowFrame m d h).withInput.eval z)
  have tab (u : Fin (2*d.val+1)) (k : Fin 6) :
      value (E ∘ tabWord m g d u k) = (pack (rs u)).word k := by
    have he : E ∘ tabWord m g d u k = fun j =>
        (rawWord (workingWidth m g n) k j).eval (fun t => z (u,t)) := by
      funext j
      simp [E, tabWord]
    rw [he, ← unpack_eq_some_iff.mp (hz u)]
    exact rawWord_value (by dsimp [workingWidth]; omega) k (fun t => z (u,t))
  have td (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 1) = depth (rs u) := by
    rw [tab]
    cases rs u <;> rfl
  have ts (u : Fin (2*d.val+1)) : value (E ∘ tabWord m g d u 0) = (state (rs u)).val := by
    rw [tab]
    cases rs u <;> rfl
  have tag (u : Fin (2*d.val+1)) : E ((columns m g d).active u) = (pack (rs u)).binary := by
    change (rowFrame m d h).withInput.eval z (.inr (u,.inl true)) = _
    rw [Frame.withInput_eval_inr, rowFrame_tag, ← unpack_eq_some_iff.mp (hz u)]
    rfl
  unfold TwoReads.Checks
  apply forall_congr'
  intro u
  rcases hr : rs u with t | ⟨a,v,b,i,j⟩
  · have ha := tag u
    rw [hr] at ha
    change (∀ s, E ((columns m g d).active u) = true → _) ↔ _
    simp [ha, pack, childRequests]
  · have hp := hz u
    rw [hr] at hp
    have ha := tag u
    rw [hr] at ha
    have hc (k : Fin 6) :
        value (E ∘ reqWord m g d u k) = requestValues u.val a b i j k := by
      have he : E ∘ reqWord m g d u k = fun t => (rowFrame m d h).eval z (u,.inr (k,t)) := by
        funext t
        exact Frame.withInput_eval_inr ..
      rw [he]
      exact rowFrame_requestWords m d h u z a v i j b hp k
    change (∀ s, E ((columns m g d).active u) = true → ∃ t : Fin (2*d.val+1),
      t.val = value (E ∘ (columns m g d).address u s) ∧
      E ∘ (columns m g d).table t = E ∘ (columns m g d).payload u s) ↔ _
    change E ((columns m g d).active u) = true at ha
    rw [ha]
    simp only [true_implies, Bool.forall_bool, columns, Bool.false_eq_true, ite_false, ite_true,
      map_prepend, prepend_eq_iff, td, ts, hc, childRequests, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq]
    change ((∃ t : Fin (2*d.val+1), t.val = u.val+1 ∧ depth (rs t) = b.val ∧ (state (rs t)).val = i.val) ∧
      ∃ t : Fin (2*d.val+1), t.val = u.val+2*(b.val+1) ∧ depth (rs t) = a.val-1-b.val ∧
        (state (rs t)).val = j.val) ↔ _
    simp only [Fin.val_eq_val]


private noncomputable def localChecks (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (RowPins m g n d) Unit :=
  (rowFrame m d h).step fun _ => ParseBatchVerifier.every
    (fun u : Fin (2*d.val+1) => .input (u,.inl false))

private noncomputable def reads (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  TwoReads.frame (rowFrame m d h).withInput (by omega) (columns m g d)

/-- The one-tree shared-gate child verifier. Its inputs are precisely the physical
raw rows, with no additional guessed answers. -/
noncomputable def childFrame (m : ℕ) (d : Fin n) (h : Fin g) : Frame (RowPins m g n d) Unit :=
  (Crossing.parallelFrame (localChecks m d h) (reads m d h)).step fun _ =>
    .and (.input (.inl ())) (.input (.inr ()))

/-- Acceptance on arbitrary raw bits is equivalent to canonical decoding and all
typed preorder structure tests. -/
theorem childFrame_eval (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    (childFrame m d h).eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs := by
  let z : RowPins m g n d → Bool := fun ij => bs ij.1 ij.2
  have hwidth : 2*d.val+1 ≤ 2^workingWidth m g n := by
    have hw := workingWidth_bound m g n
    have hn : n ≤ max m (max g n) := (le_max_right g n).trans (le_max_right m _)
    have hd := d.isLt
    omega
  change (childFrame m d h).eval z () = true ↔ _
  rw [structure_iff_rows]
  simp only [childFrame, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, localChecks,
    ParseBatchVerifier.every_eval, reads, TwoReads.frame_eval _ _ hwidth, rowFrame_valid]
  constructor
  · rintro ⟨hl,hc⟩
    choose rs hu hk hr using hl
    refine ⟨rs, hu, (valid_ofFn_iff d h rs).mpr ⟨fun u => ⟨hk u, hr u⟩, ?_⟩⟩
    exact (child_checks_iff d h z rs hu).mp hc
  · rintro ⟨rs, hu, hv⟩
    obtain ⟨hrow, hc⟩ := (valid_ofFn_iff d h rs).mp hv
    exact ⟨fun u => ⟨rs u, hu u, hrow u⟩, (child_checks_iff d h z rs hu).mpr hc⟩

/-- Explicit one-tree gate bound before replacing all widths by a common logarithm. -/
theorem childFrame_size (m : ℕ) (d : Fin n) (h : Fin g) :
    let J := 2*d.val+1
    let a := workingWidth m g n
    let b := TwoReads.sortBits J
    let p := a+a
    (childFrame m d h).size ≤
      2*(J*(2+6*a)*(300*(a+1)^2)) + (2*J+1) + 2^b*((p+1)+a)*8 +
        b^2*(2^b*(24*((p+1)+a)+1)) + 2^b*(10*(a+p)+11) + 5 := by
  let J := 2*d.val+1
  let a := workingWidth m g n
  have hrow := rowFrame_size m d h
  have hl : (localChecks m d h).size ≤ (rowFrame m d h).size + (2*J+1) := by
    apply (Frame.step_size_le _ _ _ (fun _ => ParseBatchVerifier.every_size _ 1 (fun _ => le_rfl))).trans
    simp [J]
  have hr := TwoReads.frame_size (rowFrame m d h).withInput (by omega) (columns m g d) (columns_size m g d)
  change (reads m d h).size ≤ _ at hr
  have hall : (childFrame m d h).size ≤ (localChecks m d h).size + (reads m d h).size + 3 := by
    apply (Frame.step_size_le _ _ 3 (by intro _; exact le_rfl)).trans
    simp
  simp only [Frame.withInput_size] at hr
  dsimp only [J,a] at *
  omega

end ParseBatchChildren

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierTreesCost

/-! # Absolute gate bounds for the assembled batch verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP VPVNP.VerifierNetwork

variable {m g n r : ℕ}

/-- A structure test of cost A m L^E, where L is the batch word width,
gives a complete circuit of cost (A+607) m r L^max(E,3).
The constant covers the two leaf sorts and the final conjunction. -/
theorem exists_acceptFrame_of_shape (d : Fin n) (h : Fin g) (hm : m = d.val+1)
    (hr : 0 < r) (hw : max m (max g n) + 1 ≤ 2*m*r)
    (shape : Frame (RowPins m g n d) Unit)
    (hs : ∀ bs, shape.eval (fun ij => bs ij.1 ij.2) () = true ↔ Structure d h bs)
    (A E : ℕ) (hc : shape.size ≤ A*m*(Nat.clog 2 (2*m*r)+3)^E) :
    ∃ f : Frame (BatchPins m g n r d) Unit,
      f.size ≤ (A+607)*(m*r)*(Nat.clog 2 (2*m*r)+3)^(max E 3) ∧
      ∀ x bs, f.eval (batchInput d x bs) () = true ↔ ParseBatch.Accepted d h x bs := by
  let L := Nat.clog 2 (2*m*r)+3
  let M := max E 3
  let P := m * L^M
  have hp : 1 ≤ P := Nat.mul_pos (by omega : 0 < m) (Nat.pow_pos (by dsimp [L]; omega : 0 < L))
  have hl : 0 < L := by dsimp [L]; omega
  have hshape : shape.size ≤ A*P := hc.trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_left ..))
  have hleaf : (ParseBatchLeaves.frame m g n (2*d.val+1) (Nat.clog 2 (2*d.val+1))).size ≤
      600*P := (ParseBatchLeaves.frame_size_per_query d hm hr hw).trans <| by
    dsimp only [P, M]
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hl (le_max_right ..))
  have ht : (checkTree d shape).size+2 ≤ (A+605)*P := by
    have h₁ := checkTree_size d shape
    rw [Nat.add_mul]
    omega
  obtain ⟨f, hf, he⟩ := exists_batch_of_tree (r := r) d h (checkTree d shape) (checkTree_eval d h hm shape hs)
  refine ⟨f, hf.trans ?_, he⟩
  calc
    2 + r*((checkTree d shape).size+2) ≤ 2 + r*((A+605)*P) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left r ht) 2
    _ ≤ (A+607)*(r*P) := by
      have hpos : 1 ≤ r*P := Nat.mul_pos hr hp
      calc
        _ ≤ 2*(r*P) + (A+605)*(r*P) :=
          Nat.add_le_add (by omega) (le_of_eq (by ring))
        _ = _ := by ring
    _ = _ := by dsimp [P,M,L]; ring

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierNetwork

/-!
# The batched query network and its near-linear cost

The physical pin of each parameter/count-bit pair carries a single unary
weight. All other gates, all consistency checks and all fanout tensors have
Boolean entries. Both the exact contraction and the gate budget refer to the
same shared circuit.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP VPVNP.ParseGrammar VPVNP.VerifierNetwork
open ParseBatchTrees ParseBatch ParseBatchCounts MvPolynomial


variable {m g n r : ℕ}

/-- One and only one unary site for each parameter and each significant exponent bit. -/
abbrev WeightSites (m g r : ℕ) {n : ℕ} (d : Fin n) :=
  GrammarLabel (Fin m × Bool) (Fin g) n × Fin (Nat.clog 2 (r*(2*d.val+1)+1))

/-- Feed the physical guess carrying each exponent bit into its unary site. -/
noncomputable def weightedPin {d : Fin n} (j : WeightSites m g r d) :
    RawPin m g r d ⊕ AuxPin m g r d := .inr (weightPin d j.1 j.2)

/-- The two entries at a weighted vertex are exactly `1` and `X_t^(2^j)`. -/
noncomputable def unaryWeight {d : Fin n} (j : WeightSites m g r d) (b : Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  if b then X j.1 ^ (2^j.2.val) else 1

/-- All external bits and private guesses enter one shared binary-gate table. -/
noncomputable def verifier (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  (joined d trees).circuit ()

/-- The physical, degree-three network for a verified parse circuit. -/
noncomputable abbrev queryLayout (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :=
  BooleanLayout.layout (verifier d trees) (weightedPin (d := d))

/-- Contracting all of the internal wires gives the original product over all `r`
paired-monomial queries as a formal polynomial in the grammar parameters. -/
theorem queryLayout_value (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) :
    let L := queryLayout d trees
    L.network.value (L.tables (BooleanLayout.factor (verifier d trees) unaryWeight))
      (fun ij _ => x ij.1 ij.2) = ∏ i, labelQuery d h (x i) := by
  apply (BooleanLayout.value_eq (verifier d trees) (weightedPin (d := d)) unaryWeight (fun ij => x ij.1 ij.2)).trans
  have accept (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool) :
      (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw)) := by
    rw [verifier, Frame.circuit_eval]
    exact joined_eval d h trees he x raw aux
  classical
  trans ∑ w : RawPin m g r d ⊕ AuxPin m g r d → Bool,
    if (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) then guessedWeight d (w ∘ Sum.inr) else 0
  · apply Finset.sum_congr (Finset.ext fun w => by simp)
    intro w _
    by_cases hw : (verifier d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) w) = true
    · simp only [hw, ite_true, Fintype.prod_prod_type, WeightSites, guessedWeight, unaryWeight, weightedPin, Function.comp_apply]
      apply Finset.prod_congr (Finset.ext fun t => by simp)
      intro t _
      apply Finset.prod_congr (Finset.ext fun j => by simp)
      intro j _
      rfl
    · simp [hw]
  · exact weighted_sum_of_accept d h x (verifier d trees).eval accept

/-- The budget for the compiled query network includes all gate, histogram, fanout,
input and unary sites. Constants are absolute. -/
theorem queryLayout_volume (d : Fin m) (trees : Frame (BatchPins m g m r d) Unit)
    (hb : HistogramBudget m g r d) (hr : 0 < r)
    (ht : trees.size ≤ 1000607 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3) :
    let L := queryLayout d trees
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card (Fin r × Fin m) ≤
      180000000 * (m*r) * (Nat.clog 2 (2*m*r)+3)^3 := by
  let l := Nat.clog 2 (2*m*r)+3
  let T := m*r*l^3
  have hT : 1 ≤ T := Nat.mul_pos (Nat.mul_pos ((Nat.zero_le d.val).trans_lt d.isLt) hr) (Nat.pow_pos (by dsimp [l]; omega : 0 < l))
  have bound := BooleanLayout.volume_bound (verifier d trees) (weightedPin (d := d))
  apply bound.trans
  have hgate : (joined d trees).size ≤ trees.size + (histogramFrame (histogramLayout m g r d)).size + 3 := by
    unfold joined
    apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
    simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
      Fintype.card_unit, one_mul, le_refl]
  have hh := hb.gates
  have lift : (Nat.clog 2 (2*m*r)+1)^3 ≤ l^3 := Nat.pow_le_pow_left (by dsimp [l]; omega) 3
  have hhist : (histogramFrame (histogramLayout m g r d)).size ≤ 1152000*T := by
    exact hh.trans ((Nat.mul_le_mul_left _ lift).trans_eq (by dsimp [T]; ring))
  have htree : trees.size ≤ 1000607*T := ht.trans_eq (by dsimp [T,l]; ring)
  have hc := Frame.circuitSize_le (joined d trees) ()
  have hw := hb.wires
  have hw' : Fintype.card (Fin r × Fin m) + Fintype.card (RawPin m g r d ⊕ AuxPin m g r d) +
      Fintype.card (WeightSites m g r d) ≤ 20*T := by
    have hl : Nat.clog 2 (2*m*r)+1 ≤ l^3 := (show Nat.clog 2 (2*m*r)+1 ≤ l by dsimp [l]; omega).trans
      (Nat.le_self_pow (by decide : 3 ≠ 0) l)
    calc
      _ = m*r + r*(2*d.val+1)*labelWidth m g m + 2*2^labelWidth m g m*histogramWidth m g r d +
          Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m)*Nat.clog 2 (r*(2*d.val+1)+1)  := by
          simp only [RawPin, AuxPin, ArithmeticPin, WeightSites, Fintype.card_prod, Fintype.card_sum,
            Fintype.card_fin, Fintype.card_bool, labelWidth, ParseRecords.BitSlot]
          ring
      _ ≤ _ := hw.trans ((Nat.mul_le_mul_left _ hl).trans_eq (by dsimp [T]; ring))
  change 20 * (_ + (joined d trees).circuitSize () + 1) ≤ _
  rw [Nat.mul_assoc 180000000 (m*r)]
  change Fintype.card (Fin r × Fin m) + Fintype.card (Fin r × RowPins m g m d ⊕
    ArithmeticPin (2^labelWidth m g m) (histogramWidth m g r d)) + Fintype.card (WeightSites m g r d) ≤ 20*T at hw'
  change _ ≤ 180000000*T
  omega

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchFiniteCuts

/-!
# The retained point and the short weighted slices of Proposition 9.2

The same finite grid supplies the hyperplane constants and all weighted-slice scalars.
The field of definition of the original coefficients is preserved. The point on the
graph and the bounded equations used to prove the existence of the cuts need not be
encoded in the advice.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.SliceGeometry

variable {E₀ K I : Type*} [Field E₀] [Fintype E₀] [Field K] [IsAlgClosed K] [Algebra E₀ K]
  [Fintype I] {h : ℕ}

/-- Each output has its assigned digit exponent. The extra coordinate equations use the
successive larger powers, as in the second sum of the manuscript's `Dₐ`. -/
noncomputable def residualExponent (e : I → ℕ) (B : ℕ) (s : Finset (Fin (h+1))) : I ⊕ s → ℕ :=
  Sum.elim e (fun j => B + ((Fintype.equivFin s) j).val + 1)

omit [Fintype I] in
private theorem exponent_inj (e : I → ℕ) (B : ℕ) (he : Function.Injective e) (hB : ∀ j, e j < B)
    (s : Finset (Fin (h+1))) : Function.Injective (residualExponent e B s) := by
  intro x y eq
  cases x with
  | inl i =>
    cases y with
    | inl j => exact congrArg Sum.inl (he eq)
    | inr j => change e i = B + _ + 1 at eq; have := hB i; omega
  | inr i =>
    cases y with
    | inl j => change B + _ + 1 = e j at eq; have := hB j; omega
    | inr j =>
      apply congrArg Sum.inr
      apply (Fintype.equivFin s).injective
      apply Fin.ext
      change B + _ + 1 = B + _ + 1 at eq
      omega

/-- The actual slice on graph coordinates, with scalar `a` and coordinate pins `p`. -/
noncomputable def graphSliceRow {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) : MvPolynomial (Option (Fin h) ⊕ I) E :=
  ∑ j, fiberResiduals c s p j * C (a ^ residualExponent e B s j)

/-- Every actual weighted row is affine in the graph coordinates. -/
theorem graphSliceRow_degree {E : Type*} [Field E] (c : I → E) (s : Finset (Fin (h+1)))
    (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E) :
    (graphSliceRow c s p e B a).totalDegree ≤ 1 := by
  apply totalDegree_finsetSum_le
  intro j _
  simpa only [totalDegree_C, add_zero] using
    (totalDegree_mul (fiberResiduals c s p j) (C (a ^ residualExponent e B s j))).trans
      (Nat.add_le_add_right (fiberResiduals_degree c s p j) _)

omit [IsAlgClosed K] in
private theorem eval_row_map {E : Type*} [Field E] (i : E →+* K) (c : I → E)
    (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (e : I → ℕ) (B : ℕ) (a : E)
    (z : Option (Fin h) ⊕ I → K) :
    eval z (map i (graphSliceRow c s p e B a)) =
      ((weightedGraph (residualExponent e B s) (fiberResiduals (i ∘ c) s (i ∘ p))).map (eval z)).eval (i a) := by
  rw [eval_weightedGraph]
  simp only [graphSliceRow, map_sum, map_mul, map_C, eval_C, map_pow]
  refine Finset.sum_congr rfl fun j _ => ?_
  cases j <;> simp [fiberResiduals]

/-- Cardinality budget for the single field used for the hyperplanes and weighted rows. -/
def sliceGridBound (h d B n : ℕ) : ℕ :=
  max (fiberPinBound (h+1) (graphFiberDegree h d))
    (mixtureBound h (B+h+1) ((h+1)+n) (d+1))

/-- One finite extension, at most `h+1` coordinate pins and exactly `h` weighted rows
give a finite nonempty special fiber containing a point with the required outputs. -/
theorem exists_finite_slices (Y : I → MvPolynomial (Fin h) K) (c : I → E₀) (e : I → ℕ)
    (d B : ℕ) (hh : 0 < h) (hY : ∀ i, (Y i).totalDegree ≤ d)
    (he : Function.Injective e) (hB : ∀ i, e i < B)
    (hc : (algebraMap E₀ K) ∘ c ∈ imageClosure (Set.range (fun x : Fin h → K => fun i => eval x (Y i)))) :
    ∃ (k : Option (Fin h)) (E : IntermediateField E₀ K), Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (sliceGridBound h d B (Fintype.card I)) 1 ∧
      homogeneousParameters (Fin h) K k ≠ 0 ∧
      ∃ (s : Finset (Fin (h+1))) (p : Fin (h+1) → E) (a : Fin h → E),
        let D := fun i => map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a i))
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | ∀ i, eval v (D i) = 0}
        cut.Finite ∧ ∃ z, Sum.elim z ((algebraMap E₀ K) ∘ c) ∈ cut := by
  classical
  let ck := (algebraMap E₀ K) ∘ c
  obtain ⟨k, z, hk, _, hz⟩ := exists_graphChart_point Y ck hc
  obtain ⟨S, hS, hs⟩ := graphFiber_equations Y ck d hY k hk
  have hm : z ∘ (_root_.finSuccEquiv h) ∈ graphFiber Y ck k := by
    change Sum.elim ((z ∘ (_root_.finSuccEquiv h)) ∘ (_root_.finSuccEquiv h).symm) ck ∈ zeroLocus K _
    simpa [Function.comp_assoc] using hz
  have hv : graphFiber Y ck k = {x | ∀ q : S, eval x q.val = 0} := by simp [hs]
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (sliceGridBound h d B (Fintype.card I))
  let := Fintype.ofFinite E
  rw [Nat.card_eq_fintype_card] at hlo
  have hgrid : fiberPinBound (h+1) (graphFiberDegree h d) < Fintype.card E := (le_max_left ..).trans_lt hlo
  rw [hv] at hm
  obtain ⟨s,p,hp0,hp,_⟩ := finite_fiber_by_subfield_pins (K := E) (le_max_left ..)
    (fun q : S => q.val) (fun q => hS _ q.property) ⟨_,hm⟩ hgrid
  rw [← hv] at hp0 hp
  let idx := residualExponent e B s
  let residual := fiberResiduals ck s (E.subtype ∘ p)
  let F := weightedGraph idx residual
  have hidx : Function.Injective idx := exponent_inj e B he hB s
  have hbound (j) : idx j ≤ B+h+1 := by
    cases j with
    | inl i => exact (hB i).le.trans (by omega)
    | inr i =>
      have hj := ((Fintype.equivFin s) i).isLt
      have hcard := s.card_le_univ
      simp only [Fintype.card_coe, Fintype.card_fin] at *
      change B + _ + 1 ≤ B+h+1; omega
  obtain ⟨hFd,hFc⟩ := weightedGraph_bounds idx hidx _ hbound residual (fun j => fiberResiduals_degree ck s _ j)
  have hbase : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite := by
    simp only [F, map_weightedGraph_eq_zero_iff idx hidx]
    exact finite_residual_base Y ck k s p hp
  have hsize : mixtureBound h (B+h+1) (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E :=
    by simpa [Fintype.card_sum] using
      lt_of_le_of_lt (le_max_right _ _ : mixtureBound h (B+h+1) ((h+1)+Fintype.card I) (d+1) ≤
        sliceGridBound h d B (Fintype.card I)) hlo
  obtain ⟨a,ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hFd hFc hbase hsize
  have evalRow (w : Option (Fin h) ⊕ I → K) (j : Fin h) :
      eval w (map E.subtype (graphSliceRow ((algebraMap E₀ E) ∘ c) s p e B (a j))) =
        (F.map (eval w)).eval (E.subtype (a j)) :=
    eval_row_map (E := E) E.subtype _ s p e B (a j) w
  refine ⟨k,E,hE,hhi,hk,s,p,a,?_,?_⟩
  · apply ha.subset
    intro w hw
    exact ⟨hw.1, fun j => (evalRow w j).symm.trans (hw.2 j)⟩
  · obtain ⟨z',hz'⟩ := hp0
    let w := Sum.elim (z' ∘ (_root_.finSuccEquiv h).symm) ck
    have hzero : ∀ j, eval w (residual j) = 0 := by
      intro j
      cases j with
      | inl i => simp [residual, w, fiberResiduals]
      | inr i =>
        simp only [residual, w, fiberResiduals, Sum.elim_inr, eval_sub, eval_X, eval_C,
          Sum.elim_inl, Function.comp_apply, Equiv.symm_apply_apply, sub_eq_zero]
        exact hz'.2 i.val i.property
    refine ⟨_,hz'.1,fun j => ?_⟩
    have h0 := (map_weightedGraph_eq_zero_iff idx hidx residual w).mpr hzero
    exact (evalRow w j).trans (by simp only [F, h0, Polynomial.eval_zero])

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedIntervalsBundles

/-!
# The common matched ordinals and actual seed bundles

A matched physical cable is exactly one prefix of an old cable in the seed's
permuted bin. Concatenate the pieces by their old cable names. At both
terminals the resulting word uses the same ordinal in the same pool prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} [NeZero D] {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A) (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Direction field in a physical band name, used only on selected prefixes. -/
def direction (b : Band D) : Fin D := b.elim 0 Prod.fst

/-- Select exactly the matched prefixes in the seed's `D` permuted bins. -/
noncomputable def partition : AddressPartition (layout N bin perm m) A where
  part a := Finset.univ.filter fun c =>
    c.2 = some (direction c.2, true) ∧ bin c.1 = some (perm (direction c.2) a)
  unique := by
    intro a b c h₁ h₂
    have h := (Finset.mem_filter.mp h₁).2.2.symm.trans (Finset.mem_filter.mp h₂).2.2
    exact (perm (direction c.2)).injective (Option.some.inj h)

/-- Every selected old cable belongs to the correct permuted bin. -/
theorem bin_selected {a : A} (e : ↥((partition N bin perm m).part a)) :
    bin e.val.1 = some (perm (direction e.val.2) a) := (Finset.mem_filter.mp e.property).2.2

private abbrev AxisEdges (a : A) (d : Fin D) :=
  {e : ↥((partition N bin perm m).part a) // direction e.val.2 = d}

private noncomputable def selectedEquiv (a : A) (d : Fin D) :
    {e : N.Edge // bin e = some (perm d a)} ≃ AxisEdges N bin perm m a d where
  toFun e := ⟨⟨(e.val, some (d,true)), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, e.property⟩⟩, rfl⟩
  invFun e := ⟨e.val.val.1, (bin_selected N bin perm m e.val).trans (by rw [e.property])⟩
  left_inv _ := rfl
  right_inv e := by
    apply Subtype.ext
    apply Subtype.ext
    change (e.val.val.1, some (d,true)) = e.val.val
    refine Prod.ext (by rfl) ?_
    have h := (Finset.mem_filter.mp e.val.property).2.1
    rw [e.property] at h
    exact h.symm

private noncomputable def oldPrefix (a : A) (d : Fin D) :
    (Σ e : {c : N.Edge // bin c = some (perm d a)},
      N.BandBits (label N bin perm m) e.val (some (d,true))) ≃
    {t : BinBits N bin (perm d a) // label N bin perm m t.1.val t.2 = some (d,true)} where
  toFun t := ⟨⟨t.1,t.2.val⟩,t.2.property⟩
  invFun t := ⟨t.val.1,⟨t.val.2,t.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def orderedPrefix (a : A) (d : Fin D) :
    (Σ e : {e : N.Edge // bin e = some (perm d a)},
      Fin ((layout N bin perm m).width (e.val, some (d,true)))) ≃ Fin (blocks N bin perm m a * m) := by
  let c := perm d a
  let toBits := Equiv.sigmaCongrRight fun (e : {c' : N.Edge // bin c' = some c}) =>
    (N.bandOrder (label N bin perm m) e.val (some (d,true))).toEquiv
  let toRank := (rank N bin c).subtypeEquiv (p := fun t =>
      label N bin perm m t.1.val t.2 = some (d,true))
    (q := fun k => poolLabel (count N bin c / D) (take N bin perm m c) k.val = some (d,true))
    fun t => by rw [label_at N bin perm m t.1 t.2]
  let toPrefix := prefixOrder (take_le N bin perm m c)
    (Nat.mul_div_le (count N bin c) D) d
  exact toBits.trans ((oldPrefix N bin perm m a d).trans (toRank.trans
    (toPrefix.trans (finCongr (by simp [take, c, common])))))

/-- The matched prefix of an actual old cable, regarded as a selected interval in this direction. -/
noncomputable def prefixEdge (a : A) (d : Fin D) (e : {e : N.Edge // bin e = some (perm d a)}) :
    {z : ↥((partition N bin perm m).part a) // direction z.val.2 = d} :=
  selectedEquiv N bin perm m a d e

/-- One seed's bundle, with the common integer prefix ordinal used at both ends. -/
noncomputable def bundle (positive : N.Edge → Bool) (a : A) :
    Bundle (layout N bin perm m) ((partition N bin perm m).part a) (blocks N bin perm m a * m) where
  axis e := direction e.val.2
  positive e := positive e.val.1
  order d :=
    let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
    (Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)).symm.trans
      (orderedPrefix N bin perm m a d)

/-- At a matched prefix the joint terminal reads the old sorted bit ordinal minus the pool start. -/
theorem bundle_order_rank (positive : N.Edge → Bool) (a : A) (d : Fin D)
    (e : {e : N.Edge // bin e = some (perm d a)})
    (k : Fin ((layout N bin perm m).width (e.val,some (d,true)))) :
    ((bundle N bin perm m positive a).order d ⟨prefixEdge N bin perm m a d e,k⟩).val =
      (rank N bin (perm d a) ⟨e, (N.bandOrder (label N bin perm m) e.val (some (d,true)) k).val⟩).val -
        d.val * (count N bin (perm d a) / D) := by
  let W := fun e : AxisEdges N bin perm m a d => Fin ((layout N bin perm m).width e.val.val)
  let push := Equiv.sigmaCongrLeft (β := W) (selectedEquiv N bin perm m a d)
  change (orderedPrefix N bin perm m a d (push.symm (push ⟨e,k⟩))).val = _
  rw [push.symm_apply_apply]
  unfold orderedPrefix
  rfl

/-- Charged length selected by all seeds equals the sum of their matched bit counts times lengths. -/
theorem selectedLength_eq [Fintype A] {H : Type*} [PseudoMetricSpace H]
    (place : N.Site → H) (length : A → ℝ)
    (hℓ : ∀ e c, bin e = some c → dist (place (N.src e)) (place (N.dst e)) = length c)
    (hperm : ∀ d a, length (perm d a) = length a) :
    Epoch.selectedLength (layout N bin perm m) place (partition N bin perm m).selected =
      ∑ a, length a * Epoch.pooledBits m (fun d : Fin D => count N bin (perm d a)) := by
  let t := partition N bin perm m
  let L := layout N bin perm m
  let weight := fun e : ↥t.selected =>
    (L.width e.val : ℝ) * dist (place (L.src e.val)) (place (L.dst e.val))
  change (∑ e : ↥t.selected, weight e) = _
  rw [← t.edgeIndex.sum_comp weight, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro a _
  have hdist (e : ↥(t.part a)) :
      dist (place (L.src e.val)) (place (L.dst e.val)) = length a :=
    (hℓ _ _ (bin_selected N bin perm m e)).trans (hperm _ _)
  change (∑ e : ↥(t.part a), (L.width e.val : ℝ) *
    dist (place (L.src e.val)) (place (L.dst e.val))) = _
  simp_rw [hdist]
  rw [← Finset.sum_mul, ← Nat.cast_sum, pooledBits_eq]
  rw [(bundle N bin perm m (fun _ => true) a).totalWidth]
  exact mul_comm _ _

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedDescriptorRanks

/-!
# Computing a bin ordinal from public cable names and widths

The order is exactly the allocator's lexicographic order. A segmented prefix
sum over the cable descriptors therefore supplies the ordinal of every bit
of a cable, without enumerating its bit positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- Public finite name used in the allocator's cable sort. -/
noncomputable def cableName (e : N.Edge) : ℕ := (Fintype.equivFin N.Edge e).val

/-- Prefix sum of all earlier cable widths in the same bin. -/
noncomputable def cableOffset (a : A) (e : N.Edge) : ℕ :=
  ∑ c : {c : N.Edge // bin c = some a},
    if cableName N c.val < cableName N e then N.width c.val else 0

private theorem count_below {n : ℕ} (k : Fin n) : (∑ i : Fin n, if i < k then 1 else 0) = k.val := by
  rw [← Finset.sum_filter]
  have h : (Finset.univ.filter fun i => i < k) = Finset.Iio k := by ext; simp
  rw [h]
  simp [Fin.card_Iio]

private theorem rank_lt_iff (a : A) (u v : BinBits N bin a) :
    rank N bin a u < rank N bin a v ↔ cableName N u.1.val < cableName N v.1.val ∨
      ∃ h : u.1 = v.1, h ▸ u.2 < v.2 := by
  let : LinearOrder N.Edge := LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective
  let iso := (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm
  exact iso.lt_iff_lt.trans Sigma.Lex.lt_def

/-- The sorted global ordinal equals the segmented prefix sum plus the original local ordinal. -/
theorem rank_eq_offset (a : A) (e : {e : N.Edge // bin e = some a}) (k : Fin (N.width e.val)) :
    (rank N bin a ⟨e,k⟩).val = cableOffset N bin a e.val + k.val := by
  let r := rank N bin a
  let x : BinBits N bin a := ⟨e,k⟩
  rw [← count_below (r x), ← r.sum_comp (fun i => if i < r x then 1 else 0), Fintype.sum_sigma]
  have hf (c : {c : N.Edge // bin c = some a}) :
      (∑ t : Fin (N.width c.val), if r ⟨c,t⟩ < r x then 1 else 0) =
        (if cableName N c.val < cableName N e.val then N.width c.val else 0) +
          (if c = e then k.val else 0) := by
    by_cases he : c = e
    · subst c
      simp only [lt_irrefl, ite_false, ite_true, zero_add]
      have h (t : Fin (N.width e.val)) : r ⟨e,t⟩ < r x ↔ t < k := by
        rw [rank_lt_iff]
        simp [x]
      simp_rw [h]
      exact count_below k
    · have h (t : Fin (N.width c.val)) :
          r ⟨c,t⟩ < r x ↔ cableName N c.val < cableName N e.val := by
        rw [rank_lt_iff]
        simp [x, he]
      simp_rw [h]
      by_cases hl : cableName N c.val < cableName N e.val <;> simp [hl, he]
  simp_rw [hf]
  rw [Finset.sum_add_distrib]
  simp [cableOffset]

/-- Equivalent formula on the complete descriptor list, masking other bins. -/
theorem cableOffset_eq_sum (a : A) (e : N.Edge) :
    cableOffset N bin a e = ∑ c, if bin c = some a ∧ cableName N c < cableName N e
      then N.width c else 0 := by
  unfold cableOffset
  rw [← Finset.sum_subtype (p := fun c => bin c = some a) (Finset.univ.filter (fun c => bin c = some a)) (fun c => by simp)
    (fun c => if cableName N c < cableName N e then N.width c else 0), Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  split_ifs <;> grind

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameNormalizedHaar

/-! # Normalized Haar measure with full support on the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open MeasureTheory Matrix Set Hecke
open scoped ENNReal Pointwise

/-- The normalized measure of a tile induces a probability measure on frame cosets. -/
theorem tileHaar_probability (l : ℕ) (μ : Measure SL) {D : Set SL} (hmass : μ D = 1) :
    IsProbabilityMeasure (tileHaar (frameGroup l) μ D) := by
  constructor
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  simp [tileHaar, Measure.map_apply hq, hmass]

private theorem preimage_invariant (l : ℕ) (U : Set (Cosets (frameGroup l)))
    (a : frameGroup l) : a • (coset (frameGroup l) ⁻¹' U) = coset (frameGroup l) ⁻¹' U := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem]
  change coset (frameGroup l) ((a : SL)⁻¹ * x) ∈ U ↔ coset (frameGroup l) x ∈ U
  have e : coset (frameGroup l) ((a : SL)⁻¹ * x) = coset (frameGroup l) x := by
    apply Quotient.sound
    apply QuotientGroup.rightRel_apply.mpr
    simp
  rw [e]

/-- Every nonempty open set of frames has positive measure, for any Borel exact tile and
any nonzero Haar normalization on the ambient group. -/
theorem tileHaar_openPos (l : ℕ) (μ : Measure SL) [μ.IsHaarMeasure] {D : Set SL}
    (hD : MeasurableSet D) (hd : ExactTile (frameGroup l) D) :
    (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  constructor
  intro U hU hne hz
  let A := coset (frameGroup l) ⁻¹' U
  have hA : IsOpen A := hU.preimage (coset_openQuotient _).continuous
  have hn : A.Nonempty := hne.preimage (coset_openQuotient _).surjective
  apply hA.measure_ne_zero μ hn
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  apply hfund.measure_zero_of_invariant A (preimage_invariant l U)
  have hq : Measurable (coset (frameGroup l)) :=
    measurable_quotient_mk' (s := QuotientGroup.rightRel (frameGroup l))
  change (μ.restrict D).map (coset (frameGroup l)) U = 0 at hz
  rw [Measure.map_apply hq hU.measurableSet] at hz
  change (μ.restrict D) A = 0 at hz
  rwa [Measure.restrict_apply hA.measurableSet] at hz

/-- A normalized Haar measure and exact Borel tile for every level of the compact frame
quotient. In particular all measure hypotheses of the finite Hecke correspondence and its
uniform convergence theorem are available at the base level. -/
theorem exists_normalized_frameHaar (l : ℕ) :
    ∃ (μ : Measure SL) (D : Set SL), μ.IsHaarMeasure ∧ MeasurableSet D ∧
      ExactTile (frameGroup l) D ∧ μ D = 1 ∧ IsProbabilityMeasure (tileHaar (frameGroup l) μ D) ∧
      (tileHaar (frameGroup l) μ D).IsOpenPosMeasure := by
  obtain ⟨K,D,hK,hDK,hD,hd⟩ := exists_measurable_frame_tile l
  let μ : Measure SL := Measure.haar
  have hfund : IsFundamentalDomain (frameGroup l) D μ := .mk' hD.nullMeasurableSet hd
  have hp : μ D ≠ 0 := hfund.measure_ne_zero (NeZero.ne μ)
  have hf : μ D ≠ ∞ := ((measure_mono hDK).trans_lt (hK.measure_lt_top (μ := μ))).ne
  let ν := (μ D)⁻¹ • μ
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.smul μ
    (ENNReal.inv_ne_zero.mpr hf) (ENNReal.inv_ne_top.mpr hp)
  have hm : ν D = 1 := by
    simpa only [ν, Measure.smul_apply, smul_eq_mul] using ENNReal.inv_mul_cancel hp hf
  exact ⟨ν, D, hν, hD, hd, hm, tileHaar_probability l ν hm, tileHaar_openPos l ν hD hd⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverProductSamplesCount

/-!
# Counts of the actual wires in one moved pack

All wires in a given pack use one common permutation, one tuple of motion words and one
tuple of deck post-translations. Linearity of expectation identifies the exact rational
mean of these integer counts with a sum of frame bin probabilities, without requiring
independence between wires of the pack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open MeasureTheory Set Finset BorderVNP.Cover
open scoped Classical

variable {G I W : Type*} [Group G] (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]
    [Fintype I] [MeasurableSpace (Cosets Γ)] {d n : ℕ}

/-- Count wires of a pack arriving in the given tile and the indicated frame event. -/
noncomputable def packBinCount (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) : ℕ :=
  (wire.filter fun e => shiftedAddress s.2.2 (a e s.1 s.2.1) = tile ∧
    productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1).card

omit [Fintype (Cosets (intersection Γ z))] [MeasurableSpace (Cosets Γ)] in
/-- The actual count of distinct wire records (also when their positions coincide) is
bounded by the total number of wire records in the pack. -/
theorem packBinCount_le (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (s : PackSample Γ z I d n) :
    packBinCount Γ z wire x a tile B s ≤ wire.card := Finset.card_filter_le ..

/-- Exact expectation of an integer count in a shared pack motion, expressed as the
permutation-averaged sum of individual frame event probabilities divided by the tile count. -/
theorem packBinCount_mean (wire : Finset W) (x : W → Equiv.Perm I → I → G)
    (a : W → Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (tile : I → Deck d)
    (B : W → Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ e π, MeasurableSet (B e π)) :
    (↑(∑ s : PackSample Γ z I d n, packWeight Γ z s * (packBinCount Γ z wire x a tile B s : ℚ)) : ℝ) =
      ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
        ∑ e ∈ wire, ∑ π, (productLaw Γ z n (x e π)).toMeasure.real (B e π) := by
  push_cast
  simp only [packBinCount, Finset.natCast_card_filter, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have h := pack_single_address_mean Γ z (x e) (a e) tile (B e) (hB e)
  convert h using 1
  · apply Finset.sum_congr rfl
    intro s _
    by_cases ha : shiftedAddress s.2.2 (a e s.1 s.2.1) = tile <;>
      by_cases he : productPoint Γ z n (x e s.1) s.2.1 ∈ B e s.1 <;> simp [ha,he]
  · simp only [Finset.mul_sum]

omit [MeasurableSpace (Cosets Γ)] in
/-- Sampling independently across packs with these rational weights instantiates the
variance bound on the actual natural-valued bin tables. Within each pack one sample is
used for every wire. -/
theorem exists_concentrated_packSamples {P J : Type*} [Fintype P] [Nonempty P] [Fintype J]
    (counts : P → PackSample Γ z I d n → J → ℕ) {tiles radius : ℝ}
    (ht : 0 ≤ tiles) (hr : 0 ≤ radius)
    (hbound : ∀ i s, tiles * Epoch.binEnergy (fun b => (counts i s b : ℝ)) ≤ radius^2) :
    ∃ ω : P → PackSample Γ z I d n, Real.sqrt tiles *
      Real.sqrt (Epoch.binEnergy (fun b => (∑ i, (counts i (ω i) b : ℝ)) / Fintype.card P -
        (∑ i, ∑ s, (packWeight Γ z s : ℝ) * counts i s b) / Fintype.card P)) ≤
      radius / Real.sqrt (Fintype.card P) := by
  apply Epoch.exists_concentrated_motions (fun _ s => (packWeight Γ z s : ℝ))
    (fun _ s => Rat.cast_nonneg.mpr (packWeight_pos Γ z s).le) _
    (fun i s b => (counts i s b : ℝ)) ht hr hbound
  intro _
  exact_mod_cast sum_packWeight (I := I) Γ z d n

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistogramQueries

/-! # Padded layout for arbitrary source rows and sparse query ordinals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {U Q P σ : Type*} {b k w : ℕ}

/-- Physical lanes are source rows, query rows, and zero-weight padding. -/
abbrev Rows (U Q P : Type*) := U ⊕ (Q ⊕ P)

/-- Canonical padding to the first power of two accommodating both batches. -/
noncomputable def layout (U Q : Type*) [Fintype U] [Fintype Q] :
    let n := Fintype.card U + Fintype.card Q
    let b := Nat.clog 2 n
    Fin (2^b) ≃ Rows U Q (Fin (2^b-n)) := by
  dsimp only
  apply Fintype.equivOfCardEq
  simp only [Rows, Fintype.card_sum, Fintype.card_fin]
  have := Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card U + Fintype.card Q)
  omega

/-- Above zero rows the padded size is strictly less than twice the source plus query count. -/
theorem layout_size (U Q : Type*) [Fintype U] [Fintype Q] (h : 0 < Fintype.card U + Fintype.card Q) :
    2^(Nat.clog 2 (Fintype.card U + Fintype.card Q)) < 2*(Fintype.card U + Fintype.card Q) :=
  TeamSorting.padding_lt_twice h

/-- Raw row formulas for the two sorts. Source and query tags are hardwired. -/
def encode (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (p : Raw b k w) : Expr σ :=
  match e p.1, p.2 with
  | .inl u, .inl j => ks u j
  | .inl u, .inr (.inr j) => vs u j
  | .inr (.inl q), .inl j => qs q j
  | .inr (.inl _), .inr (.inl _) => .const true
  | _, _ => .const false

/-- The bits fed into the raw sort-and-scan network. -/
def assignment (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ) (vs : U → Fin w → Expr σ)
    (qs : Q → Fin k → Expr σ) (x : σ → Bool) (p : Raw b k w) : Bool :=
  (encode e ks vs qs p).eval x

private theorem zeroValue : ∀ w, value (fun _ : Fin w => false) = 0
  | 0 => rfl
  | w+1 => by simp [value, zeroValue w]

private theorem key_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    keyValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (ks u) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem key_query (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (q : Q) :
    keyValue (assignment e ks vs qs x) (e.symm (.inr (.inl q))) = wordValue x (qs q) := by
  simp [keyValue, assignment, encode, wordValue]

private theorem value_source (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (u : U) :
    weightValue (assignment e ks vs qs x) (e.symm (.inl u)) = wordValue x (vs u) := by
  simp [weightValue, assignment, encode, wordValue]

private theorem value_other (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (o : Q ⊕ P) :
    weightValue (assignment e ks vs qs x) (e.symm (.inr o)) = 0 := by
  cases o <;> simp [weightValue, assignment, encode, StatementCircuit.Expr.eval, zeroValue]

variable [Fintype U] [Fintype Q] [Fintype P]

private theorem assignment_bucket (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool) (a : ℕ) :
    bucket (keyValue (assignment e ks vs qs x)) (weightValue (assignment e ks vs qs x)) a =
      ∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0 := by
  classical
  unfold bucket
  rw [← e.symm.sum_comp (fun i => if keyValue (assignment e ks vs qs x) i = a then
    weightValue (assignment e ks vs qs x) i else 0), Fintype.sum_sum_type]
  simp [key_source, value_source, value_other]

variable [Fintype σ]

/-- Batch weighted bucket queries from arbitrary field formulas. Substitution can feed the pins
from an earlier shared circuit. -/
noncomputable def queries (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) : Frame σ (Q × Fin w) :=
  ((frame b k w).subst ((Frame.initial id).step (encode e ks vs qs))).select
    fun qj => (e.symm (.inr (.inl qj.1)),qj.2)

/-- Every request reads exactly the sum of source rows at its key. -/
theorem queries_value (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (x : σ → Bool)
    (fits : ∀ a, (∑ u, if wordValue x (ks u) = a then wordValue x (vs u) else 0) < 2^w) (q : Q) :
    value (fun j => (queries e ks vs qs).eval x (q,j)) =
      ∑ u, if wordValue x (ks u) = wordValue x (qs q) then wordValue x (vs u) else 0 := by
  let z := assignment e ks vs qs x
  have he : ((Frame.initial id).step (encode e ks vs qs)).eval x = z := by
    have hid : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval id x i
    funext p
    simp [z, assignment, hid]
  have hq : isQuery z (e.symm (.inr (.inl q))) = true := by simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval]
  have hz (l) (hl : isQuery z l = true) : weightValue z l = 0 := by
    obtain ⟨o,rfl⟩ := e.symm.surjective l
    rcases o with u | v
    · simp [z, isQuery, assignment, encode, StatementCircuit.Expr.eval] at hl
    · exact value_other _ _ _ _ _ v
  have hf a : bucket (keyValue z) (weightValue z) a < 2^w := (assignment_bucket _ _ _ _ _ _).trans_lt (fits a)
  simp only [queries, Frame.select_eval, Frame.subst_eval, he]
  rw [frame_value z hz hf _ hq, assignment_bucket, key_query]

omit [Fintype U] [Fintype P] in
/-- Charging at most D gates per raw address or payload bit preserves the near-linear gate count. -/
theorem queries_size (e : Fin (2^b) ≃ Rows U Q P) (ks : U → Fin k → Expr σ)
    (vs : U → Fin w → Expr σ) (qs : Q → Fin k → Expr σ) (D : ℕ) (hD : 1 ≤ D)
    (hk : ∀ u j, (ks u j).size ≤ D) (hv : ∀ u j, (vs u j).size ≤ D)
    (hq : ∀ q j, (qs q j).size ≤ D) :
    (queries e ks vs qs).size ≤ 2^b * ((k+1+w)*D + ((w+b)+1+k) +
      b^2*(24*((w+b)+1+k)+1) + w*(60*k+16*w+33) + b^2*(24*(w+b)+1)) := by
  have hb (p : Raw b k w) : (encode e ks vs qs p).size ≤ D := by
    rcases he : e p.1 with u | q | pad <;> rcases hp : p.2 with i | tag | j <;>
      simp [encode, he, hp, StatementCircuit.Expr.size, hD, hk, hv, hq]
  have hs := Frame.step_size_le (Frame.initial (id : σ → σ)) (encode e ks vs qs) D hb
  simp only [Raw, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin, Fintype.card_unit,
    Frame.initial_size, zero_add] at hs
  simp only [queries, Frame.select_size, Frame.subst_size]
  exact (Nat.add_le_add hs (frame_size b k w)).trans (by ring_nf; rfl)

end PackedHistogram

end BorderVNP
end Computability
end OAI

end
