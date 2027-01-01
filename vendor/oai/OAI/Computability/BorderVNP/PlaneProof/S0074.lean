module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0066
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import Mathlib.Data.Prod.Lex
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import Mathlib.Topology.Compactness.CompactlyGeneratedSpace
public import Mathlib.Topology.Metrizable.Urysohn
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import OAI.Computability.BorderVNP.PlaneProof.S0067
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0049
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import Mathlib.Data.Sigma.Order
public import Mathlib.Order.Preorder.Finite
public import OAI.Computability.BorderVNP.PlaneProof.S0004

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzTile

/-!
# Measurable fundamental tiles for the frame action

A compact window meets every orbit, and the window contains only finitely many
representatives of a given orbit. Taking the lexicographically least matrix in
each such finite set produces a bounded Borel tile with exact boundary choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set MeasureTheory
open scoped MatrixGroups

/-- The Borel σ-algebra on the real frame group. -/
local instance frameMeasurableSpace : MeasurableSpace SL(2,ℝ) := borel _
/-- The frame-group measurable structure is its topological Borel structure. -/
local instance frameBorelSpace : BorelSpace SL(2,ℝ) := ⟨rfl⟩

/-- Countability of the integral quaternion group follows from its four integer coordinates. -/
instance countableGamma (l : ℕ) : Countable (gamma l) := by
  apply Function.Injective.countable (f := fun u : gamma l => QuaternionAlgebra.equivTuple 2 0 3 u.val.val)
  exact (QuaternionAlgebra.equivTuple 2 0 3).injective.comp
    (Units.val_injective.comp Subtype.val_injective)

private def rankMatrix (g : SL(2,ℝ)) : ℝ ×ₗ ℝ ×ₗ ℝ ×ₗ ℝ :=
  toLex (g 0 0,toLex (g 0 1,toLex (g 1 0,g 1 1)))

private theorem rankMatrix_inj : Function.Injective rankMatrix := by
  intro g h he
  apply Subtype.ext
  have e : (g 0 0,(g 0 1,(g 1 0,g 1 1))) = (h 0 0,(h 0 1,(h 1 0,h 1 1))) := he
  simp only [Prod.mk.injEq] at e
  ext i j; fin_cases i <;> fin_cases j
  exacts [e.1,e.2.1,e.2.2.1,e.2.2.2]

private theorem rank_le_measurable (a : SL(2,ℝ)) :
    MeasurableSet {g : SL(2,ℝ) | rankMatrix g ≤ rankMatrix (a*g)} := by
  have hlt (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j < (a*g) i j} :=
    (isOpen_lt (by fun_prop) (by fun_prop)).measurableSet
  have heq (i j : Fin 2) : MeasurableSet {g : SL(2,ℝ) | g i j = (a*g) i j} :=
    (isClosed_eq (by fun_prop) (by fun_prop)).measurableSet
  have hle : MeasurableSet {g : SL(2,ℝ) | g 1 1 ≤ (a*g) 1 1} :=
    (isClosed_le (by fun_prop) (by fun_prop)).measurableSet
  simp only [rankMatrix,Prod.Lex.toLex_le_toLex]
  exact (hlt 0 0).union ((heq 0 0).inter ((hlt 0 1).union ((heq 0 1).inter
    ((hlt 1 0).union ((heq 1 0).inter hle)))))

private theorem finite_window (l : ℕ) {K : Set SL(2,ℝ)} (hK : IsCompact K) (g : SL(2,ℝ)) :
    {u : gamma l | gammaSL l u * g ∈ K}.Finite := by
  let L := (fun a : SL(2,ℝ) => (a*g⁻¹).val) '' K
  have hL : IsCompact L := hK.image (by fun_prop)
  let v (u : gamma l) := u.val.val
  have hi : Function.Injective v := Units.val_injective.comp Subtype.val_injective
  apply ((split_preimage_compact_finite hL).preimage hi.injOn).subset
  intro u hu
  refine ⟨gammaSL l u*g,hu,?_⟩
  change (gammaSL l u*g*g⁻¹).val = (gammaSL l u).val
  rw [mul_inv_cancel_right]

/-- A bounded Borel fundamental set for the actual right cosets of each quaternion level group. -/
theorem exists_measurable_frame_tile (l : ℕ) :
    ∃ K D : Set SL(2,ℝ), IsCompact K ∧ D ⊆ K ∧ MeasurableSet D ∧
      BorderVNP.Hecke.ExactTile (frameGroup l) D := by
  classical
  obtain ⟨K,hK,hmeet⟩ := exists_compact_representatives l
  let D := {g : SL(2,ℝ) | g ∈ K ∧ ∀ u : gamma l,
    gammaSL l u*g ∈ K → rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
  refine ⟨K,D,hK,fun _ h => h.1,?_,?_⟩
  · change MeasurableSet (K ∩ {g : SL(2,ℝ) | ∀ u : gamma l, _})
    apply hK.isClosed.measurableSet.inter
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro u
    change MeasurableSet {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)}
    rw [show {g : SL(2,ℝ) | g ∈ (fun z => gammaSL l u*z) ⁻¹' K →
      rankMatrix g ≤ rankMatrix (gammaSL l u*g)} =
      ((fun z => gammaSL l u*z) ⁻¹' K)ᶜ ∪ {g | rankMatrix g ≤ rankMatrix (gammaSL l u*g)} by
        ext; simp [imp_iff_not_or]]
    exact ((hK.isClosed.preimage (by fun_prop)).measurableSet.compl).union (rank_le_measurable _)
  · intro g
    let s := (finite_window l hK g).toFinset
    obtain ⟨j,hj⟩ := hmeet g
    have hs : s.Nonempty := ⟨j,(finite_window l hK g).mem_toFinset.mpr hj⟩
    obtain ⟨u,hu,hmin⟩ := s.exists_min_image (fun u => rankMatrix (gammaSL l u*g)) hs
    have hD : gammaSL l u*g ∈ D := by
      refine ⟨(finite_window l hK g).mem_toFinset.mp hu,?_⟩
      intro v hv
      have hmem : v*u ∈ s := (finite_window l hK g).mem_toFinset.mpr
        (by change gammaSL l (v*u)*g ∈ K; simpa only [map_mul,mul_assoc] using hv)
      simpa only [map_mul,mul_assoc] using hmin _ hmem
    refine ⟨⟨gammaSL l u,u,rfl⟩,hD,?_⟩
    rintro ⟨a,v,rfl⟩ hv
    change gammaSL l v*g ∈ D at hv
    have huv := hD.2 (v*u⁻¹)
    have hvu := hv.2 (u*v⁻¹)
    simp only [map_mul,map_inv,mul_assoc,inv_mul_cancel_left] at huv hvu
    exact Subtype.ext (mul_right_cancel (rankMatrix_inj (le_antisymm (hvu hD.1) (huv hv.1))))

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameQuotientTopology

/-! # Topology and Borel structure of the quaternion frame quotient -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix Set Hecke MeasureTheory TopologicalSpace

/-- The real frame group has the topology induced by its closed matrix embedding. -/
instance : LocallyCompactSpace SL := by
  let : LocallyCompactSpace Mat := inferInstanceAs (LocallyCompactSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- The real frame group is second countable. -/
instance : SecondCountableTopology SL := by
  let : SecondCountableTopology Mat := inferInstanceAs (SecondCountableTopology (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.isEmbedding.secondCountableTopology

/-- The closed matrix embedding supplies a Polish topology. -/
instance : PolishSpace SL := by
  let : PolishSpace Mat := inferInstanceAs (PolishSpace (Fin 2 → Fin 2 → ℝ))
  exact SpecialLinearGroup.isClosedEmbedding_val.polishSpace

/-- Frame events are measured in the Borel sigma-algebra. -/
noncomputable instance : MeasurableSpace SL := borel SL

instance : BorelSpace SL := ⟨rfl⟩

/-- Each congruence lattice is countable. -/
instance frameGroup_countable (l : ℕ) : Countable (frameGroup l) := by
  let : Countable Order := (QuaternionAlgebra.equivTuple 2 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  apply Function.Surjective.countable (f := (gammaSL l).rangeRestrict)
  rintro ⟨a, u, rfl⟩
  exact ⟨u, rfl⟩

/-- The frame lattice has finite intersection with every compact subset of the frame group. -/
theorem finite_inter_compact (l : ℕ) {K : Set SL} (hK : IsCompact K) :
    ((frameGroup l : Set SL) ∩ K).Finite := by
  let F : Set Mat := Subtype.val '' K
  have hF : IsCompact F := hK.image SpecialLinearGroup.isClosedEmbedding_val.continuous
  apply (((split_preimage_compact_finite hF).image split).preimage Subtype.val_injective.injOn).subset
  rintro A ⟨⟨u,rfl⟩, hu⟩
  exact ⟨u.val.val, ⟨gammaSL l u, hu, rfl⟩, rfl⟩

/-- The represented level group is closed in the real frame group. -/
theorem frameGroup_closed (l : ℕ) : IsClosed (frameGroup l : Set SL) :=
  (CompactlyGeneratedSpace.isClosed_iff_of_t2 _).mpr fun _ hK => (finite_inter_compact l hK).isClosed

/-- Two frame cosets are separated because the difference map detects the closed subgroup. -/
instance frameQuotient_t2 (l : ℕ) : T2Space (Cosets (frameGroup l)) := by
  apply (t2Space_iff_of_isOpenQuotientMap (coset_openQuotient (frameGroup l))).mpr
  have he : {v : SL × SL | coset (frameGroup l) v.1 = coset (frameGroup l) v.2} =
      (fun v : SL × SL => v.2 * v.1⁻¹) ⁻¹' (frameGroup l : Set SL) := by
    ext v
    exact Quotient.eq.trans QuotientGroup.rightRel_apply
  rw [he]
  exact (frameGroup_closed l).preimage (continuous_snd.mul continuous_fst.inv)

/-- The orbit quotient is second countable, since the frame projection is open. -/
instance frameQuotient_secondCountable (l : ℕ) : SecondCountableTopology (Cosets (frameGroup l)) :=
  Topology.IsOpenQuotientMap.secondCountableTopology (coset_openQuotient (frameGroup l))

/-- The compact Hausdorff frame quotient is metrizable. -/
theorem frameQuotient_metrizable (l : ℕ) : MetrizableSpace (Cosets (frameGroup l)) := inferInstance

/-- The quotient measurable structure is exactly the Borel sigma-algebra. -/
theorem frameQuotient_borel (l : ℕ) : BorelSpace (Cosets (frameGroup l)) := inferInstance

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierTreesStructure

/-! # Structure validity on raw bit arrays, field arrays and decoded record lists -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchTrees

open VPVNP BorderVNP.ParseRecords

variable {m g n rows : ℕ}

/-- The typed array produced by successful per-row decoding agrees with the decoded
record list in the same physical order. -/
theorem readBlock_of_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n)
    (ha : ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) :
    readBlock m g n (List.ofFn bs) = some (List.ofFn a) := by
  rw [readBlock_eq_some_iff, List.map_ofFn]
  exact congrArg List.ofFn (funext (fun i => unpack_bits_iff.mp (ha i)))

/-- Reading the raw bit block gives exactly the decoded typed array and its
per-slot canonical format checks. -/
theorem readBlock_iff_rows (bs : Fin rows → BitSlot (recordWidth m g n) → Bool)
    (rs : List (GrammarLabel (Fin m × Bool) (Fin g) n)) :
    readBlock m g n (List.ofFn bs) = some rs ↔
      ∃ a : Fin rows → GrammarLabel (Fin m × Bool) (Fin g) n,
        rs = List.ofFn a ∧ ∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i) := by
  constructor
  · intro h
    have hc := readBlock_eq_some_iff.mp h
    have hl : rows = rs.length := by simpa using congrArg List.length hc
    let a (i : Fin rows) := rs[i.val]'(hl ▸ i.isLt)
    have he : rs = List.ofFn a := by
      symm
      apply List.ext_getElem
      · simpa using hl
      · intro j hj hk; simp only [List.getElem_ofFn, a]
    rw [he, List.map_ofFn] at hc
    exact ⟨a, he, fun i => unpack_bits_iff.mpr (congrFun (List.ofFn_injective hc) i)⟩
  · rintro ⟨a, rfl, ha⟩
    exact readBlock_of_rows bs a ha

/-- The same structure predicate using an array of labels and explicit local
decoding instead of the list decoder. -/
theorem structure_iff_rows (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔
      ∃ a : Fin (2*d.val+1) → GrammarLabel (Fin m × Bool) (Fin g) n,
        (∀ i, unpack m g n (fieldsOfBits (bs i)) = some (a i)) ∧ Valid d h (List.ofFn a) := by
  constructor
  · rintro ⟨rs, hd, hv⟩
    obtain ⟨a, rfl, ha⟩ := (readBlock_iff_rows bs rs).mp hd
    exact ⟨a, ha, hv⟩
  · rintro ⟨a, ha, hv⟩
    exact ⟨List.ofFn a, readBlock_of_rows bs a ha, hv⟩

private theorem read_fields (bits : List (BitSlot (recordWidth m g n) → Bool)) :
    unpackRows m g n (bits.map fieldsOfBits) = readBlock m g n bits := by
  induction bits with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, unpackRows, readBlock, List.mapM_cons] at ih ⊢
    rw [ih]
    cases unpack m g n (fieldsOfBits b) <;>
      cases bs.mapM (fun b => unpack m g n (fieldsOfBits b)) <;> rfl

/-- The executable packed structure checker has the precise raw-bit acceptance
predicate needed for composing with the leaf circuit. -/
theorem structure_iff_checkPacked (d : Fin n) (h : Fin g)
    (bs : Fin (2*d.val+1) → BitSlot (recordWidth m g n) → Bool) :
    Structure d h bs ↔ checkPacked m d h (List.ofFn (fieldsOfBits ∘ bs)) = true := by
  rw [checkPacked, ← List.map_ofFn, read_fields, Option.any_eq_true]
  simp only [check_iff_valid, Structure]

end ParseBatchTrees

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierJoined

/-! # Joining the shared batch parse verifier and the sparse histogram verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open VPVNP.VerifierNetwork ParseBatchCounts ParseBatchTrees ParseBatch
open BinPackingGames.Foundations.Complexity.CookLevin

variable {m g n r : ℕ}

/-- Actual free inputs, in the order external query, guessed records, guessed marker data. -/
abbrev Pins (m g n r : ℕ) (d : Fin n) :=
  (Fin r × Fin m) ⊕ ((Fin r × RowPins m g n d) ⊕
    ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d))

private def treeInput (d : Fin n) : BatchPins m g n r d → Pins m g n r d :=
  Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

private noncomputable def histogramInput (d : Fin n) :
    HistogramPin (Use r d) (labelWidth m g n) (histogramWidth m g r d) → Pins m g n r d
  | .inl ((i,j),k) => .inr (.inl (i,j,labelPins m g n k))
  | .inr v => .inr (.inr v)

/-- Compile one AND of both accepting wires. All occurrence bits are shared
between the two verifiers, including all repeated input uses inside each verifier. -/
noncomputable def joined (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    Frame (Pins m g n r d) Unit :=
  (Crossing.parallelFrame
    (trees.subst (Frame.initial (treeInput d)))
    ((histogramFrame (histogramLayout m g r d)).subst (Frame.initial (histogramInput d)))).step
    (fun _ => .and (.input (.inl ())) (.input (.inr ())))

/-- The assembled circuit accepts exactly one histogram transcript for each
valid raw parse tuple. Malformed record tuples are always rejected. -/
theorem joined_eval (d : Fin n) (h : Fin g) (trees : Frame (BatchPins m g n r d) Unit)
    (he : ∀ x bs, trees.eval (batchInput d x bs) () = true ↔ Accepted d h x bs)
    (x : Fin r → Fin m → Bool) (raw : Fin r × RowPins m g n d → Bool)
    (aux : ArithmeticPin (2^labelWidth m g n) (histogramWidth m g r d) → Bool) :
    let bs : Guess m g n r d := fun i j k => raw (i,j,k)
    (joined d trees).eval (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) () = true ↔
      Accepted d h x bs ∧ aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits bs) := by
  let bs : Guess m g n r d := fun i j k => raw (i,j,k)
  let z : Pins m g n r d → Bool := Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)
  have ht : (Frame.initial (treeInput (m := m) (g := g) (r := r) d)).eval z = batchInput d x bs := by
    funext v
    cases v <;> simp [treeInput, batchInput, z, bs]
  have hh : (Frame.initial (histogramInput (m := m) (g := g) (r := r) d)).eval z =
      Sum.elim (occurrenceBits bs) aux := by
    funext v
    cases v <;> simp [histogramInput, occurrenceBits, z, bs]
  change (joined d trees).eval z () = true ↔ _
  simp only [joined, Frame.step_eval, StatementCircuit.Expr.eval, Bool.and_eq_true,
    Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr, Frame.subst_eval, ht, hh, he,
    histogramFrame_eval_iff_eq_canonicalGuess, bs]

/-- The joined circuit charges the two subcircuits once and adds only their
single accepting conjunction. -/
theorem joined_size (d : Fin n) (trees : Frame (BatchPins m g n r d) Unit) :
    (joined d trees).size ≤ trees.size +
      3000 * 2 ^ histogramWidth m g r d * (histogramWidth m g r d + 2)^3 + 3 := by
  unfold joined
  apply (Frame.step_size_le _ _ 3 (fun _ => le_rfl)).trans
  simp only [Crossing.parallelFrame_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_unit, one_mul]
  gcongr
  exact histogramFrame_size_per_row _

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierWeightedSum

/-!
# Contraction of the physical parse and histogram guesses

Sum over every bit of the flat witness input. For a valid tuple of parses exactly one
rank-and-count assignment passes the checks. Its count wires determine the unary powers
in the product, so no auxiliary multiplicity is introduced into the integer coefficients.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier

open MvPolynomial VPVNP VPVNP.ParseGrammar ParseRecords ParseBatch ParseBatchCounts
open scoped Classical

variable {m g n r : ℕ}

/-- A flat physical parse-guess bit indexed by query, preorder row, and field position. -/
abbrev RawPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  Fin r × Fin (2 * d.val + 1) × BitSlot (recordWidth m g n)

/-- The complete auxiliary input with a rank word and a count word for each potential key. -/
abbrev AuxPin {n : ℕ} (m g r : ℕ) (d : Fin n) :=
  ArithmeticPin (2 ^ labelWidth m g n) (histogramWidth m g r d)

/-- Regard a flat raw-bit array as a tuple of query blocks. -/
def decodeRaw (d : Fin n) (raw : RawPin m g r d → Bool) : Guess m g n r d :=
  fun i j s => raw (i, j, s)

private def rawEquiv (d : Fin n) : (RawPin m g r d → Bool) ≃ Guess m g n r d where
  toFun := decodeRaw d
  invFun := fun bs ij => bs ij.1 ij.2.1 ij.2.2
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

/-- Unary parameter factors selected by the actual guessed count wires. -/
noncomputable def guessedWeight (d : Fin n) (aux : AuxPin m g r d → Bool) :
    MvPolynomial (GrammarLabel (Fin m × Bool) (Fin g) n) ℤ :=
  ∏ t, ∏ j : Fin (Nat.clog 2 (r * (2 * d.val + 1) + 1)),
    if aux (weightPin d t j) then X t ^ (2 ^ j.val) else 1

/-- The unique accepted auxiliary words apply the factors for the actual multiplicities. -/
theorem guessedWeight_canonical (d : Fin n) (bs : Guess m g n r d) :
    guessedWeight d (canonicalGuess (histogramLayout m g r d) (occurrenceBits bs)) = bitWeight d bs := by
  simp only [guessedWeight, bitWeight, canonical_weightPin]

/-- Splitting a physical witness on disjoint pin types into independent Boolean guesses
introduces no change to the sum. -/
private theorem sum_split_pins {A B M : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] [DecidableEq (A ⊕ B)] [AddCommMonoid M]
    (f : (A ⊕ B → Bool) → M) :
    ∑ z, f z = ∑ x : A → Bool, ∑ y : B → Bool, f (Sum.elim x y) := by
  calc
    _ = ∑ p : (A → Bool) × (B → Bool), f (Sum.elim p.1 p.2) :=
      ((Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

/-- The checked Boolean acceptance condition and the prescribed unary factors contract to
the product of the original coefficient queries, with every physical guessed bit summed. -/
theorem weighted_sum_of_accept (d : Fin n) (h : Fin g) (x : Fin r → Fin m → Bool)
    (test : ((Fin r × Fin m) ⊕ (RawPin m g r d ⊕ AuxPin m g r d) → Bool) → Bool)
    (ht : ∀ (raw : RawPin m g r d → Bool) (aux : AuxPin m g r d → Bool),
      test (Sum.elim (fun ij => x ij.1 ij.2) (Sum.elim raw aux)) = true ↔
        Accepted d h x (decodeRaw d raw) ∧
          aux = canonicalGuess (histogramLayout m g r d) (occurrenceBits (decodeRaw d raw))) :
    (∑ z : RawPin m g r d ⊕ AuxPin m g r d → Bool,
      if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0) =
      ∏ i, labelQuery d h (x i) := by
  rw [product_eq_bit_sum]
  refine (sum_split_pins (A := RawPin m g r d) (B := AuxPin m g r d) (fun z =>
    if test (Sum.elim (fun ij => x ij.1 ij.2) z) then guessedWeight d (z ∘ Sum.inr) else 0)).trans ?_
  calc
    _ = ∑ raw : RawPin m g r d → Bool,
        if Accepted d h x (decodeRaw d raw) then bitWeight d (decodeRaw d raw) else 0 := by
      apply Finset.sum_congr rfl
      intro raw _
      simp only [ht, Sum.elim_comp_inr]
      by_cases accepted : Accepted d h x (decodeRaw d raw)
      · simp [accepted, guessedWeight_canonical]
      · simp [accepted]
    _ = _ := (rawEquiv d).sum_comp fun bs =>
      if Accepted d h x bs then bitWeight d bs else 0

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierBudget

/-!
# Near-linear resources of the batched histogram in Lemma 2.3

Once the number of copies dominates a fixed polynomial in the original circuit
size, all labels fit in that many distinct binary keys. The uses, key markers and
sorting padding occupy only linearly many rows. The raw guess bits, rank/count
bits, and weighted parameter occurrences have one logarithmic factor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchVerifier
open VPVNP ParseRecords ParseBatchCounts

/-- Numerical bounds on the actual label and histogram word layouts. -/
structure HistogramBudget (m g r : ℕ) (d : Fin m) : Prop where
  /-- The complete binary-label alphabet fits in the number of copies. -/
  keys : 2 ^ labelWidth m g m ≤ r
  /-- Every raw field fits the common size used for the logarithms. -/
  fieldRange : max m (max g m) + 1 ≤ 2 * m * r
  /-- Each use belongs to one of `r` trees with at most `2m` nodes. -/
  uses : r * (2 * d.val + 1) ≤ 2 * m * r
  /-- All use rows, key markers, and padding fit this many sorting lanes. -/
  lanes : 2 ^ histogramWidth m g r d ≤ 6 * m * r
  /-- The complete raw record has logarithmic width. -/
  labelBits : labelWidth m g m ≤ 6 * Nat.clog 2 (2 * m * r) + 2
  /-- The rank/count and sorting address words have logarithmic width. -/
  histogramBits : histogramWidth m g r d ≤ Nat.clog 2 (2 * m * r) + 2

/-- The absolute replication exponent 24 suffices for every smaller grammar and
all parse degrees below the matrix order. -/
theorem histogramBudget_of_replication {m g s r : ℕ} (d : Fin m)
    (hg : g ≤ 2 * m + s + 1) (hr : (m + s + 2) ^ 24 ≤ r) : HistogramBudget m g r d := by
  let z := m + s + 2
  let x := max m (max g m) + 1
  let a := labelWidth m g m
  let u := r * (2 * d.val + 1)
  have hm : 1 ≤ m := (Nat.zero_le d.val).trans_lt d.isLt
  have hx : 0 < x := Nat.succ_pos _
  have hz : 2 ≤ z := by dsimp [z]; omega
  have hxz : x ≤ 2 * z := by dsimp [x, z]; omega
  have hroot : 2 ^ Nat.clog 2 x ≤ 4 * z := (TeamSorting.padding_lt_twice hx).le.trans (by omega)
  have hkeys : 2 ^ a ≤ r := calc
    2 ^ a = 4 * (2 ^ Nat.clog 2 x) ^ 6 := by
      change 2 ^ (2 + 6 * Nat.clog 2 x) = _
      rw [pow_add, Nat.mul_comm 6 _, pow_mul]
      rfl
    _ ≤ 4 * (4 * z) ^ 6 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hroot _)
    _ = 4 ^ 7 * z ^ 6 := by ring
    _ ≤ z ^ 18 * z ^ 6 := by
      apply Nat.mul_le_mul_right
      exact (by decide : 4 ^ 7 ≤ 2 ^ 18).trans (Nat.pow_le_pow_left hz 18)
    _ = z ^ 24 := (pow_add z 18 6).symm
    _ ≤ r := hr
  have hzr : z ≤ r := (Nat.le_self_pow (by decide : 24 ≠ 0) z).trans hr
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left r hm
  have hrange : x ≤ 2 * m * r := hxz.trans (by nlinarith only [hzr, hmr])
  have huses : u ≤ 2 * m * r := by
    have hd := d.isLt
    change r * (2 * d.val + 1) ≤ _
    exact (Nat.mul_le_mul_left r (show 2 * d.val + 1 ≤ 2 * m by omega)).trans_eq (mul_comm ..)
  have hpos : 0 < u + 2 ^ a := Nat.add_pos_right _ (Nat.two_pow_pos a)
  have hpad := (TeamSorting.padding_lt_twice hpos).le
  have hbits : Nat.clog 2 (u + 2 ^ a) ≤ Nat.clog 2 (2 * m * r) + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add 2 (Nat.clog 2 (2 * m * r)) 2]
    have hcap := Nat.le_pow_clog (by decide : 1 < 2) (2 * m * r)
    change u + 2 ^ a ≤ 2 ^ Nat.clog 2 (2 * m * r) * 4
    nlinarith only [huses, hkeys, hmr, hcap]
  refine ⟨hkeys, hrange, huses, ?_, ?_, hbits⟩
  · change 2 ^ Nat.clog 2 (u + 2 ^ a) ≤ _
    exact hpad.trans (by nlinarith only [huses, hkeys, hmr])
  · change 2 + 6 * Nat.clog 2 x ≤ _
    have h := Nat.clog_mono_right 2 hrange
    omega

/-- The actual canonical grammar labels inject into the histogram keys, so the
number of unary-weight wires is bounded by the number of keys times the count width. -/
theorem grammarWeightCount_le {m g r : ℕ} (d : Fin m) :
    Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 2 ^ labelWidth m g m * histogramWidth m g r d := by
  have h := Fintype.card_le_of_injective (recordKey ∘ packBits :
    GrammarLabel (Fin m × Bool) (Fin g) m → Fin (2 ^ labelWidth m g m))
    ((recordKey_injective m g m).comp packBits_injective)
  rw [Fintype.card_fin] at h
  exact Nat.mul_le_mul h (countWidth_le m g r d)

/-- The histogram circuit, on the padded use/marker array with its actual widths,
costs at most a constant times `m*r` times the cube of the binary logarithm. -/
theorem HistogramBudget.gates {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    (histogramFrame (histogramLayout m g r d)).size ≤
      1152000 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) ^ 3 := by
  apply (histogramFrame_size_per_row _).trans
  have hw : histogramWidth m g r d + 2 ≤ 4 * (Nat.clog 2 (2 * m * r) + 1) := by
    have := h.histogramBits
    omega
  calc
    _ ≤ 3000 * (6 * m * r) * (4 * (Nat.clog 2 (2 * m * r) + 1)) ^ 3 := by gcongr; exact h.lanes
    _ = _ := by ring

/-- Total raw input, parse guess, auxiliary rank/count and unary-weight wire budget.
The first summand is the free query and the others are counted separately. -/
theorem HistogramBudget.wires {m g r : ℕ} {d : Fin m} (h : HistogramBudget m g r d) :
    m * r + r * (2 * d.val + 1) * labelWidth m g m +
      2 * 2 ^ labelWidth m g m * histogramWidth m g r d +
      Fintype.card (GrammarLabel (Fin m × Bool) (Fin g) m) * Nat.clog 2 (r * (2 * d.val + 1) + 1)
      ≤ 20 * (m * r) * (Nat.clog 2 (2 * m * r) + 1) := by
  let l := Nat.clog 2 (2 * m * r)
  have hmr : r ≤ m * r := Nat.le_mul_of_pos_left _ ((Nat.zero_le d.val).trans_lt d.isLt)
  have hk := h.keys.trans hmr
  have hraw := Nat.mul_le_mul h.uses h.labelBits
  have haux := Nat.mul_le_mul (Nat.mul_le_mul_left 2 hk) h.histogramBits
  have hweights := (grammarWeightCount_le (g := g) (r := r) d).trans (Nat.mul_le_mul hk h.histogramBits)
  change _ ≤ 20 * (m * r) * (l + 1)
  change _ ≤ 2 * m * r * (6 * l + 2) at hraw
  change _ ≤ 2 * (m * r) * (l + 2) at haux
  change _ ≤ m * r * (l + 2) at hweights
  nlinarith only [hraw, haux, hweights, Nat.zero_le (m * r * l), Nat.zero_le (m * r)]

end ParseBatchVerifier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchMixture

/-!
# Finite intersection by a short tuple of weighted slices

For the actual graph chart, a bounded tuple of affine residuals is encoded in one
univariate polynomial. After adjoining its roots to the generic parameter algebra,
each graph coordinate obeys a bounded relation with the roots. A common finite
constant grid keeps one coefficient of every relation nonzero. Thus the entire
intersection is finite, including all retained points of the original graph fiber.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Incidence

variable {I K : Type*} [Field K] [IsAlgClosed K] [Fintype I] {h : ℕ}

/-- Side length sufficient for the simultaneous incidence coefficient exclusions. -/
def mixtureBound (h B n d : ℕ) : ℕ := B * n * ((h+1) * radius h B d)

omit [IsAlgClosed K] in
/-- Over a sufficiently large finite grid, the weighted equations admit exactly `h`
scalar specializations with a finite intersection on the graph. -/
theorem finite_weighted_graph_slice {E : Type*} [Field E] [Fintype E] (embed : E →+* K)
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite)
    (hsize : mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1) < Fintype.card E) :
    ∃ a : Fin h → E, {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
      ∀ j, (F.map (eval v)).eval (embed (a j)) = 0}.Finite := by
  classical
  obtain ⟨den, num, hden, hd, hn, hg⟩ := graphValues_rational Y k hY
  let rrel (r : Fin B) (i : Option (Fin h) ⊕ I) :=
    exists_root_relation (affineParameter h K) (graphValues Y k) den num hden
      (hd.trans (by omega : 1 ≤ d+1)) hn hg (X i) (F.coeff (r.val+1))
      (fun j : Fin (r.val+1) => F.coeff j.val) (by simp) (hFc _) (fun _ => hFc _)
  choose W hw hdeg hspec using rrel
  have hD (r : Fin B) (i : Option (Fin h) ⊕ I) :
      (W r i).totalDegree ≤ (h+1)*radius h B (d+1) := by
    apply (hdeg r i).trans
    unfold radius
    gcongr
    exact r.isLt
  obtain ⟨a, ha⟩ := finite_coordinate_strata embed W _ hw hD (by simpa [mixtureBound] using hsize)
  refine ⟨a, (base.union ha).subset ?_⟩
  intro v hv
  by_cases he : F.map (eval v) = 0
  · exact Or.inl ⟨hv.1, he⟩
  obtain ⟨r, hr, hroots⟩ := top_stratum_of_roots F v (embed ∘ a) hh hF he hv.2
  apply Or.inr
  apply Set.mem_iUnion.mpr
  refine ⟨r, fun i => ?_⟩
  have hgraph (p : MvPolynomial (Option (Fin h) ⊕ I) K) (hp : aeval (graphValues Y k) p = 0) :
      eval v p = 0 := by
    rw [← aeval_eq_eval]
    apply hv.1 p
    rw [← graphChartAlgHom_toRingHom]
    exact hp
  simpa only [eval_X] using hspec r i v (embed ∘ a) hgraph hr hroots

/-- Choose the entire tuple in an extension of singly exponential cardinality.
Every retained point survives all the cuts. -/
theorem exists_short_weighted_slice (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    (Y : I → MvPolynomial (Fin h) K) (k : Option (Fin h)) {d B : ℕ}
    (hY : ∀ i, (Y i).totalDegree ≤ d) (hh : 0 < h)
    (F : Polynomial (MvPolynomial (Option (Fin h) ⊕ I) K)) (hF : F.natDegree ≤ B)
    (hFc : ∀ j, (F.coeff j).totalDegree ≤ 1)
    (base : {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0}.Finite) :
    ∃ (E : IntermediateField E₀ K), Finite E ∧ Nat.card E ≤ Fintype.card E₀ *
        max (mixtureBound h B (Fintype.card (Option (Fin h) ⊕ I)) (d+1)) 1 ∧
      ∃ a : Fin h → E,
        let cut := {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) |
          ∀ j, (F.map (eval v)).eval (a j : K) = 0}
        cut.Finite ∧ {v ∈ zeroLocus K (RingHom.ker (graphChartMap Y k)) | F.map (eval v) = 0} ⊆ cut := by
  obtain ⟨E, hf, hlo, hhi⟩ := exists_gridExtension E₀ K (mixtureBound h B _ (d+1))
  let := Fintype.ofFinite E
  obtain ⟨a, ha⟩ := finite_weighted_graph_slice E.subtype Y k hY hh F hF hFc base
    (by simpa only [Nat.card_eq_fintype_card] using hlo)
  exact ⟨E, hf, hhi, a, ha, fun _ hv => ⟨hv.1, by simp [hv.2]⟩⟩

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenSeedIntervals

/-!
# Allocating the actual intervals at every seed

Within each bin the charged bits are numbered in lexicographic cable-name
and bit-ordinal order. Direction `i` uses pool `i` of the permuted bin, with
one common, whole-block prefix at every direction. An uncharged cable uses
only its tail.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.SeedIntervals

open Crossing
open scoped Classical BigOperators

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {A : Type} (bin : N.Edge → Option A)

/-- The charged bits in a bin, tagged by their public old cable name. -/
abbrev BinBits (a : A) := Σ e : {c : N.Edge // bin c = some a}, Fin (N.width e.val)

/-- Integral bin population before any pool cuts. -/
noncomputable def count (a : A) := Fintype.card (BinBits N bin a)

/-- The population counts all and only the widths of the bin's old cables. -/
theorem count_eq_sum (a : A) : count N bin a = ∑ e, if bin e = some a then N.width e else 0 := by
  unfold count BinBits
  simp only [Fintype.card_sigma, Fintype.card_fin]
  rw [← Finset.sum_filter, Finset.sum_subtype (p := fun e => bin e = some a) _ (fun e => by simp) N.width]

private noncomputable abbrev cableOrder : LinearOrder N.Edge :=
  LinearOrder.lift' (Fintype.equivFin N.Edge) (Fintype.equivFin N.Edge).injective

attribute [local instance] cableOrder

/-- Enumerate all the bin's bits, with each cable consecutive and its bits increasing. -/
noncomputable def rank (a : A) : BinBits N bin a ≃ Fin (count N bin a) :=
  (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.toEquiv

/-- The bin numbering is increasing on every old cable. -/
theorem rank_mono (a : A) (e : {c : N.Edge // bin c = some a}) :
    Monotone fun k : Fin (N.width e.val) => (rank N bin a ⟨e,k⟩).val := by
  intro k l h
  apply (Fintype.orderIsoFinOfCardEq (Lex (BinBits N bin a)) rfl).symm.monotone
  exact Sigma.Lex.right _ _ h

variable [NeZero D] (perm : Fin D → Equiv.Perm A) (m : ℕ)

/-- Number of whole width-`m` blocks available on every direction of a seed. -/
noncomputable def blocks (a : A) : ℕ :=
  Epoch.leastCount (fun i : Fin D => count N bin (perm i a) / D) / m

/-- Actual width selected by the seed in each of its bins. -/
noncomputable def common (a : A) : ℕ := blocks N bin perm m a * m

/-- Total matched width is precisely the pooled-bit count used in (6.3). -/
theorem pooledBits_eq (a : A) :
    Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) = D * common N bin perm m a := by
  simp [Epoch.pooledBits, common, blocks, Nat.mul_comm]

/-- Width per direction, expressed as pooled bits divided by the dimension. -/
theorem common_eq_pooled_div (a : A) :
    common N bin perm m a = Epoch.pooledBits m (fun i : Fin D => count N bin (perm i a)) / D := by
  rw [pooledBits_eq, Nat.mul_div_cancel_left _ (NeZero.pos D)]

/-- Length of the prefix selected in pool `i` of actual bin `c`. -/
noncomputable def take (c : A) (i : Fin D) : ℕ := common N bin perm m ((perm i).symm c)

/-- Every matched prefix fits inside its own direction pool. -/
theorem take_le (c : A) (i : Fin D) : take N bin perm m c i ≤ count N bin c / D := by
  let a := (perm i).symm c
  let f := fun j : Fin D => count N bin (perm j a) / D
  have hmin : Epoch.leastCount f ≤ f i :=
    Finset.min'_le _ _ (Finset.mem_image_of_mem f (Finset.mem_univ i))
  exact (Nat.div_mul_le_self (Epoch.leastCount f) m).trans (by simpa [f, a] using hmin)

/-- Physical band containing one bit of one old cable. -/
noncomputable def label (e : N.Edge) (k : Fin (N.width e)) : Band D :=
  match h : bin e with
  | none => none
  | some c => poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨⟨e,h⟩, k⟩).val

/-- On a charged cable the bit's pool is read from its sorted bin ordinal. -/
theorem label_at {c : A} (e : {e : N.Edge // bin e = some c}) (k : Fin (N.width e.val)) :
    label N bin perm m e.val k = poolLabel (count N bin c / D) (take N bin perm m c)
      (rank N bin c ⟨e,k⟩).val := by
  unfold label
  split
  · rename_i he
    cases he.symm.trans e.property
  · rename_i b he
    obtain rfl := Option.some.inj (he.symm.trans e.property)
    rfl

private theorem label_none (e : N.Edge) (h : bin e = none) (k : Fin (N.width e)) :
    label N bin perm m e k = none := by
  unfold label
  split
  · rfl
  · rename_i b he
    cases he.symm.trans h

/-- The split layout has a matched and residual band per direction and one tail per cable. -/
noncomputable abbrev layout := N.bands (label N bin perm m)

/-- The number of pieces per old cable is bounded independently of its bit width. -/
theorem card_layout : Fintype.card (layout N bin perm m).Edge = Fintype.card N.Edge * (2 * D + 1) := by
  change Fintype.card (N.Edge × Band D) = _
  simp [Band, Nat.mul_comm]

/-- Each old cable has exactly one available piece name per band, including empty pieces. -/
theorem pieces_per_cable (e : N.Edge) :
    Fintype.card {c : (layout N bin perm m).Edge // c.1 = e} = 2 * D + 1 := by
  let E : {c : (layout N bin perm m).Edge // c.1 = e} ≃ Band D := {
    toFun c := c.val.2
    invFun b := ⟨(e,b), rfl⟩
    left_inv c := by
      rcases c with ⟨⟨u,b⟩,h⟩
      change u = e at h
      subst u
      rfl
    right_inv _ := rfl }
  simpa [Band, Nat.mul_comm] using Fintype.card_congr E

/-- At either endpoint every band is a single contiguous interval of old bit ordinals. -/
theorem label_convex (e : N.Edge) {k l t : Fin (N.width e)} (hkl : k ≤ l) (hlt : l ≤ t)
    {band : Band D} (hk : label N bin perm m e k = band) (ht : label N bin perm m e t = band) :
    label N bin perm m e l = band := by
  cases h : bin e with
  | none => exact (label_none N bin perm m e h l).trans ((label_none N bin perm m e h k).symm.trans hk)
  | some c =>
    let e' : {e : N.Edge // bin e = some c} := ⟨e,h⟩
    rw [label_at N bin perm m e' k] at hk
    rw [label_at N bin perm m e' t] at ht
    rw [label_at N bin perm m e' l]
    have h₁ := rank_mono N bin c e' hkl
    have h₂ := rank_mono N bin c e' hlt
    cases band with
    | none => rw [poolLabel_tail (take_le N bin perm m c)] at hk ⊢; exact hk.trans h₁
    | some z =>
      rcases z with ⟨i,b⟩
      cases b
      · rw [poolLabel_residual (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩
      · rw [poolLabel_prefix (take_le N bin perm m c)] at hk ht ⊢
        exact ⟨hk.1.trans h₁, h₂.trans_lt ht.2⟩

end Shortening.SeedIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverProductSamplesDeck

/-!
# Rational pack samples with uniform permutation and post-translation of deck labels

A pack chooses its speed permutation, one motion word per surface factor, and one deck
translation per factor. The pre-translation deck address can depend on the permutation and
on every word. Uniform post-translation still makes the resulting address uniform
conditionally on these choices.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open Finset Set MeasureTheory BorderVNP.Cover
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
    [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- A finite sample for the whole pack, with the speed permutation and all deck translations. -/
abbrev PackSample (I : Type*) (d n : ℕ) := Equiv.Perm I × ProductSample Γ z I n × (I → Deck d)

/-- Exact weight of one pack sample. Deck labels are independent and uniform on the product. -/
noncomputable def packWeight {d n : ℕ} (s : PackSample Γ z I d n) : ℚ :=
  ((Fintype.card (Equiv.Perm I) : ℚ) * Fintype.card (I → Deck d))⁻¹ * productWeight Γ z n s.2.1

/-- Every sample has strictly positive rational weight. -/
theorem packWeight_pos {d n : ℕ} (s : PackSample Γ z I d n) : 0 < packWeight Γ z s := by
  unfold packWeight
  exact mul_pos (by positivity) (productWeight_pos Γ z n _)

/-- The pack probabilities, including the permutation and deck choices, sum to one in ℚ. -/
theorem sum_packWeight (d n : ℕ) : ∑ s : PackSample Γ z I d n, packWeight Γ z s = 1 := by
  have hd : (Fintype.card (I → Deck d) : ℚ) ≠ 0 := by positivity
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  simp only [packWeight, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← mul_assoc, ← Finset.mul_sum, sum_productWeight, mul_one]
  field_simp

/-- A left post-translation, coordinate by coordinate, of any pre-existing deck address. -/
def shiftedAddress {d : ℕ} (h a : I → Deck d) : I → Deck d := h * a

/-- Conditional on all frame motions, summing over deck labels erases dependence on the old
address. It is the finite right-multiplication permutation of the product deck group. -/
theorem sum_shiftedAddress {d : ℕ} {R : Type*} [AddCommMonoid R] (a : I → Deck d)
    (test : (I → Deck d) → R) : ∑ h, test (shiftedAddress h a) = ∑ h, test h :=
  Equiv.sum_comp (Equiv.mulRight a) test

variable [MeasurableSpace (Cosets Γ)]

/-- The exact event mean of the actual finite pack samples. The expected value is the uniform
average of the true frame event probabilities over permutations and destination addresses.
The address before translation may depend arbitrarily on the selected words. -/
theorem pack_event_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d)
    (B : Equiv.Perm I → (I → Deck d) → Set (I → Cosets Γ)) (hB : ∀ π h, MeasurableSet (B π h)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (B s.1 (shiftedAddress s.2.2 (a s.1 s.2.1))).indicator 1 (productPoint Γ z n (x s.1) s.2.1)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, ∑ h, (productLaw Γ z n (x π)).toMeasure.real (B π h) := by
  simp only [packWeight, Rat.cast_mul, Rat.cast_inv, Rat.cast_natCast, Fintype.sum_prod_type,
    mul_assoc, ← Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro π _
  have hr (w : ProductSample Γ z I n) :
      (∑ h, (B π (shiftedAddress h (a π w))).indicator (1 : (I → Cosets Γ) → ℝ)
        (productPoint Γ z n (x π) w)) =
      ∑ h, (B π h).indicator 1 (productPoint Γ z n (x π) w) :=
    sum_shiftedAddress (a π w) (fun h => (B π h).indicator 1 (productPoint Γ z n (x π) w))
  simp_rw [hr]
  simp_rw [productLaw_real Γ z n (x π) _ (hB π _)]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

/-- For an individual destination address the expected indicator count is the corresponding
frame bin probability, averaged over permutations and divided by the number of product tiles. -/
theorem pack_single_address_mean {d n : ℕ} (x : Equiv.Perm I → I → G)
    (a : Equiv.Perm I → ProductSample Γ z I n → I → Deck d) (h₀ : I → Deck d)
    (B : Equiv.Perm I → Set (I → Cosets Γ)) (hB : ∀ π, MeasurableSet (B π)) :
    (∑ s : PackSample Γ z I d n, (packWeight Γ z s : ℝ) *
      (if shiftedAddress s.2.2 (a s.1 s.2.1) = h₀ then
        (B s.1).indicator 1 (productPoint Γ z n (x s.1) s.2.1) else 0)) =
    ((Fintype.card (Equiv.Perm I) : ℝ) * Fintype.card (I → Deck d))⁻¹ *
      ∑ π, (productLaw Γ z n (x π)).toMeasure.real (B π) := by
  let E (π : Equiv.Perm I) (h : I → Deck d) := if h = h₀ then B π else ∅
  have he π h : MeasurableSet (E π h) := by by_cases hh : h = h₀ <;> simp [E,hh,hB]
  have hb π h y : (E π h).indicator (1 : (I → Cosets Γ) → ℝ) y =
      if h = h₀ then (B π).indicator 1 y else 0 := by by_cases hh : h = h₀ <;> simp [E,hh]
  have hsum π : (∑ h, (productLaw Γ z n (x π)).toMeasure.real (E π h)) =
      (productLaw Γ z n (x π)).toMeasure.real (B π) := by
    rw [Finset.sum_eq_single h₀]
    · simp [E]
    · intro h _ hn; simp [E,hn]
    · simp
  simpa only [hb, hsum] using pack_event_mean Γ z x a E he

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistogram

/-! # Deterministic simultaneous weighted bucket queries

The first sort orders by address and source/query tag. The running total is
then copied beside its unique original ordinal, and the second sort returns
it to that ordinal. This is valid for repeated requests and empty buckets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistogram

open ParseBatchLookup ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork

variable {b k w : ℕ}

private theorem restore {σ : Type*} [Fintype σ] (f : Frame σ (Pins b (w+b))) (x : σ → Bool)
    (π : Equiv.Perm (Fin (2^b))) (v : Fin (2^b) → Fin w → Bool)
    (hw : ∀ i j, f.eval x (i,j) = prepend ((numberWords b).symm (π i)) (v i) j)
    (i : Fin (2^b)) (d : Fin w) :
    (phases b le_rfl f).eval x (i,lowPin b d) = v (π.symm i) d := by
  obtain ⟨τ, ht⟩ := phases_order f x
  have get (l j) : (phases b le_rfl f).eval x (l,j) =
      prepend ((numberWords b).symm (π (τ l))) (v (τ l)) j := (ht l j).trans (hw _ _)
  have hmono : Monotone fun l => π (τ l) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^w) (phases_monotone f x hlm)
    simp only [get, ordinal_of_return, value_encode] at h
    exact h
  have hid := (hmono.strictMono_of_injective (π.injective.comp τ.injective)).eq_id
  have hτ : τ i = π.symm i := π.eq_symm_apply.mpr (congrFun hid i)
  simpa only [prepend_low, hτ] using get i (lowPin b d)

/-- Under a per-bin capacity bound, each query in the original row order receives the
sum of all source weights at its address. Addresses and values may depend on input bits. -/
theorem frame_value (x : Raw b k w → Bool)
    (zero : ∀ u, isQuery x u = true → weightValue x u = 0)
    (fits : ∀ a, bucket (keyValue x) (weightValue x) a < 2^w)
    (i : Fin (2^b)) (query : isQuery x i = true) :
    value (fun j => (frame b k w).eval x (i,j)) =
      bucket (keyValue x) (weightValue x) (keyValue x i) := by
  let first := phases b le_rfl (expanded b k w)
  let s := first.eval x
  obtain ⟨π, hπ⟩ := phases_order (expanded b k w) x
  have wire (l j) : s (l,j) = rawWord x (π l) j := (hπ l j).trans (expanded_eval x _ _)
  let ks := PackedScan.read s (addressWires b k w)
  let ws := PackedScan.read s (weightWires b k w)
  let flag := isQuery x ∘ π
  have key (l : Fin (2^b)) : ks l.val = keyValue x (π l) := by
    simp [ks, PackedScan.read, addressWires, Function.comp_def, wire, rawWord, keyValue]
  have weight (l : Fin (2^b)) : ws l.val = weightValue x (π l) := by
    simp [ws, PackedScan.read, weightWires, Function.comp_def, wire, rawWord, weightValue]
  have order : Monotone (fun l : Fin (2^b) => 2*ks l.val + (flag l).toNat) := by
    intro l m hlm
    have h := Nat.div_le_div_right (c := 2^(w+b)) (phases_monotone (expanded b k w) x hlm)
    change value (fun j => s (l,j)) / 2^(w+b) ≤ value (fun j => s (m,j)) / 2^(w+b) at h
    simpa only [wire, rawWord, record, bits_key, key, keyValue, flag, Function.comp_apply] using h
  have bins (a : ℕ) : bucket (fun l : Fin (2^b) => ks l.val) (fun l => ws l.val) a =
      bucket (keyValue x) (weightValue x) a := by
    simpa only [Function.comp_def, key, weight] using bucket_perm (keyValue x) (weightValue x) π a
  have hf (j : ℕ) (hj : j < 2^b) : PackedScan.segmentTotal ks ws j < 2^w := by
    let l : Fin (2^b) := ⟨j,hj⟩
    have h := segment_le_bucket ks ws (key_mono _ flag order) l
    rw [bins] at h
    exact lt_of_le_of_lt h (fits _)
  let v := fun l : Fin (2^b) => fun d : Fin w => (totals b k w).eval s (l,d)
  have ret (l j) : (returnRows b k w).eval x (l,j) =
      prepend ((numberWords b).symm (π l)) (v l) j := by
    rw [returnRows, Frame.subst_eval, returnBlock_eval]
    change prepend (fun d => s (l,ordinalPin k w d)) (v l) j = _
    simp only [wire, rawWord, record_ordinal]
  have returned (j : Fin w) : (frame b k w).eval x (i,j) = v (π.symm i) j := by
    rw [frame, Frame.select_eval]
    exact restore _ x π v ret i j
  simp only [returned]
  change value (fun d => (PackedScan.scan _ _ _).eval s (π.symm i,d)) = _
  rw [PackedScan.scan_value _ _ _ s hf (π.symm i)]
  change PackedScan.segmentTotal ks ws (π.symm i).val = _
  have hq : flag (π.symm i) = true := by simpa [flag] using query
  have hz (l : Fin (2^b)) (hl : flag l = true) : ws l.val = 0 := (weight l).trans (zero _ hl)
  rw [segment_eq_bucket ks ws flag order hz _ hq, bins, key, π.apply_symm_apply]

end PackedHistogram

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryNode

/-! # One shared bottom-up circuit node of an adaptive public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork ParseBatchVerifier
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {k : ℕ} {σ : Type*} [Fintype σ] {U V G : Type} [Fintype U] [Fintype V] [Fintype G]

/-- Every compiled state carries its subtree validity wire. -/
abbrev Result (U : Type) := U ⊕ Unit

/-- Actual child state pins and static local profile guesses. -/
abbrev LocalPins (k : ℕ) (U G : Type) := (Fin k × U) ⊕ G

private abbrev NodePins (k : ℕ) (U G : Type) := (Fin k × Result U) ⊕ G

private def statePin : LocalPins k U G → NodePins k U G :=
  Sum.elim (fun j => .inl (j.1,.inl j.2)) Sum.inr

private def validExpr : Expr (NodePins k U G ⊕ Result V) :=
  .and (.input (.inr (.inr ()))) (every (fun i : Fin k => .input (.inl (.inl (i,.inr ())))))

private noncomputable def post : Frame (NodePins k U G ⊕ Result V) (Result V) :=
  (((Frame.initial id).step (fun _ : Unit => validExpr)).withInput).select
    (Sum.elim (fun u => .inl (.inr (.inl u))) Sum.inr)

private noncomputable def node (f : Frame (LocalPins k U G) (Result V)) :
    Frame (NodePins k U G) (Result V) :=
  post.subst (f.subst (Frame.initial statePin)).withInput

private theorem node_state (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) (v : V) :
    (node f).eval z (.inl v) = f.eval (z ∘ statePin) (.inl v) := by
  have he : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp [node,post,he]

private theorem node_flag (f : Frame (LocalPins k U G) (Result V)) (z : NodePins k U G → Bool) :
    (node f).eval z (.inr ()) = true ↔
      (∀ i, z (.inl (i,.inr ())) = true) ∧ f.eval (z ∘ statePin) (.inr ()) = true := by
  let u := (f.subst (Frame.initial statePin)).withInput.eval z
  have hi : (Frame.initial (id : NodePins k U G ⊕ Result V → _)).eval u = u := funext (Frame.initial_eval id u)
  have hf : (Frame.initial statePin).eval z = z ∘ statePin := funext (Frame.initial_eval statePin z)
  simp only [node, Frame.subst_eval]
  change post.eval u (.inr ()) = true ↔ _
  simp [post,hi,validExpr,StatementCircuit.Expr.eval,every_eval,u,hf,and_comm]

private theorem node_size (f : Frame (LocalPins k U G) (Result V)) : (node f).size ≤ f.size + 2*k+3 := by
  have hh := every_size (fun i : Fin k => (StatementCircuit.Expr.input (.inl (.inl (i,.inr ()))) : Expr (NodePins k U G ⊕ Result V)))
    1 (fun _ => le_rfl)
  have hv : (validExpr (k := k) (U := U) (V := V) (G := G)).size ≤ 2*k+3 := by
    simp only [validExpr, StatementCircuit.Expr.size]
    omega
  have h := Frame.step_size_le (Frame.initial (id : NodePins k U G ⊕ Result V → _)) (fun _ : Unit => validExpr)
    _ (fun _ => hv)
  simp only [Frame.initial_size,zero_add,Fintype.card_unit,one_mul] at h
  simpa only [node, post, Frame.subst_size, Frame.withInput_size, Frame.select_size, Frame.initial_size,
    Nat.zero_add, Nat.add_assoc] using Nat.add_le_add_left h f.size

/-- Concatenate child fragments once, exposing all of their gate references. -/
noncomputable def gather (children : Fin k → Frame σ (Result U)) : Frame σ (Fin k × Result U) :=
  ((Crossing.exists_parallelFrames (out := fun _ : Fin k => Result U) children).choose).select
    fun p => ⟨p.1,p.2⟩

theorem gather_eval (children : Fin k → Frame σ (Result U)) (x : σ → Bool) (p : Fin k × Result U) :
    (gather children).eval x p = (children p.1).eval x p.2 := by
  rw [gather,Frame.select_eval]
  exact (Crossing.exists_parallelFrames children).choose_spec.2 x p.1 p.2

theorem gather_size (children : Fin k → Frame σ (Result U)) :
    (gather children).size ≤ 1 + ∑ i, (children i).size := by
  rw [gather,Frame.select_size]
  exact (Crossing.exists_parallelFrames children).choose_spec.1

private noncomputable def sources (children : Fin k → Frame σ (Result U)) (guess : G → σ) :
    Frame σ (NodePins k U G) :=
  (gather children).withInput.select (Sum.elim Sum.inr (fun g => .inl (guess g)))

/-- Apply the actual local transform and profile check to the already computed child states.
Retaining child references makes the gate count additive over the children. -/
noncomputable def combine (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : Frame σ (Result V) := (node f).subst (sources children guess)

private theorem sources_state (children : Fin k → Frame σ (Result U)) (guess : G → σ) (x : σ → Bool) :
    (sources children guess).eval x ∘ statePin =
      Sum.elim (fun p : Fin k × U => (children p.1).eval x (.inl p.2)) (x ∘ guess) := by
  funext j
  cases j <;> simp [sources,statePin,Function.comp_def,gather_eval]

theorem combine_state (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) (u : V) :
    (combine f children guess).eval x (.inl u) =
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inl u) := by
  rw [combine, Frame.subst_eval, node_state, sources_state]

theorem combine_flag (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) (x : σ → Bool) :
    (combine f children guess).eval x (.inr ()) = true ↔
      (∀ i, (children i).eval x (.inr ()) = true) ∧
      f.eval (Sum.elim (fun p => (children p.1).eval x (.inl p.2)) (x ∘ guess)) (.inr ()) = true := by
  rw [combine, Frame.subst_eval, node_flag, sources_state]
  simp [sources,gather_eval]

theorem combine_size (f : Frame (LocalPins k U G) (Result V)) (children : Fin k → Frame σ (Result U))
    (guess : G → σ) : (combine f children guess).size ≤ (∑ i, (children i).size) + f.size + (2*k+4) := by
  rw [combine, Frame.subst_size, sources, Frame.select_size, Frame.withInput_size]
  have h₁ := gather_size children
  have h₂ := node_size f
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
