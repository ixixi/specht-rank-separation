module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0093
public import OAI.Computability.BorderVNP.PlaneProof.S0077
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.RationalHitting.StackWords
public import OAI.Computability.VPVNP.RAMTapeISAPorts

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMBoardNetwork

/-!
# The complete padded-pin query preprocessor

One advised Boolean network takes the actual two pin fields and the unsigned
team subtotals. Invalid pins produce zero. Valid pins select the exact joint
input of the field verifier, including a multiword addition of the advised
box radius.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ResiduePins ExactQuantumFactoring BooleanNetwork BitArithmetic
open scoped Classical

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

local notation "Source" => Physical h pin tally J ⊕ G
local notation "Target" => Query (Fin h) idx D J m ⊕ G

/-- All joint input pins, numbered exactly as in the chart verifier. -/
noncomputable def inputNet (H : ℕ) : BooleanNetwork (Fintype.card Source) (Fintype.card Target) :=
  vector (fun i => queryBit H ((Fintype.equivFin Target).symm i))

/-- Reject each invalid padded pin, and otherwise run the field verifier on
the prepared input. -/
noncomputable def guarded (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    BooleanNetwork (Fintype.card Source) 1 :=
  (((pinBits false).comp (Pins.guard h pin D H)).band ((pinBits true).comp (Pins.guard h pin D H))).band
    ((inputNet H).comp N)

/-- All preprocessed input bits, including the private guesses, agree with the
joint verifier input on a valid pin pair. -/
theorem inputNet_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (inputNet (idx := idx) (m := m) H).eval (number (Sum.elim raw guess)) =
      number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess) := by
  intro raw
  funext t
  rw [inputNet,eval_vector]
  exact queryBit_value hβ hH i j μ δ hm hd guess _

private theorem sideBits (side : Bool) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) :
    (pinBits side).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) =
      if side then col else row := by
  rw [pinBits,route_eval]
  cases side <;> rfl

/-- Full semantics on every pair of raw external pins, including out-of-box
words. The offsets and basis addresses come from the actual decoded indices. -/
theorem guarded_eval (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin) (N : BooleanNetwork (Fintype.card Target) 1)
    (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool) :
    let codec := boxPinCodec h hβ hH
    let raw := physicalInput (tally := tally) row col μ δ
    (guarded H N).eval (number (Sum.elim raw guess)) 0 =
      (codec.decode row).elim false fun i => (codec.decode col).elim false fun j =>
        N.eval (number (Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess)) 0 := by
  intro codec raw
  simp only [guarded, eval_band, eval_comp]
  rw [show (pinBits false).eval (number (Sum.elim raw guess)) = row from sideBits false row col μ δ guess,
      show (pinBits true).eval (number (Sum.elim raw guess)) = col from sideBits true row col μ δ guess]
  have check (b : Fin ((h+2)*pin) → Bool) : (Pins.guard h pin D H).eval b 0 = (codec.decode b).isSome :=
    Bool.eq_iff_iff.mpr (Pins.guard_correct hβ hH b)
  rw [check,check]
  cases hr : codec.decode row with
  | none => rfl
  | some i =>
    cases hc : codec.decode col with
    | none => rfl
    | some j =>
      obtain rfl := (codec.decode_eq_some row i).mp hr
      obtain rfl := (codec.decode_eq_some col j).mp hc
      rw [inputNet_value hβ hH i j μ δ hm hd guess]
      rfl

/-- A single output pin needs at most one width-indexed addition and two width
conversions. Constant zero, source selection and endianness use no extra gates. -/
theorem queryBit_count (H : ℕ) (t : Target) :
    ((queryBit H t : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      100*(idx+m+Nat.clog 2 D+1) := by
  have off (i : Option (Fin h)) :
      ((offsetNet idx H i : BooleanNetwork (Fintype.card Source) idx).net.count) ≤ 88*idx+6 := by
    cases i with
    | none => simp [offsetNet,literal,wordConstant_count]; omega
    | some j =>
      have hw := resizeWord_count tally idx
      have hAdd := add_count idx
      simp only [offsetNet,count_comp,count_pair,tallyBits,route_count,literal,wordConstant_count]
      omega
  rcases t with (⟨tag,i,j⟩ | (⟨side,j⟩ | ⟨l,j⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit,ite_eq_left one]
      simp only [pick,count_rewire]
      exact (off i).trans (by omega)
    · rw [queryBit,ite_eq_right one]
      simp only [pick,count_rewire, count_comp, pinBits,route_count, Pins.field,count_select]
      have := resizeWord_count pin idx
      omega
  · simp only [queryBit,pick,count_rewire,count_comp,pinBits,route_count,Pins.field,count_select]
    have := resizeWord_count pin (Nat.clog 2 D)
    omega
  · simp only [queryBit,pick,count_rewire,count_comp,tallyBits,route_count]
    have := resizeWord_count tally m
    omega
  · simp [queryBit]

/-- The physical-board preprocessing and both range guards have an explicit
polynomial budget, with one occurrence of the shared chart verifier. -/
theorem guarded_count (H : ℕ) (N : BooleanNetwork (Fintype.card Target) 1) :
    ((guarded H N : BooleanNetwork (Fintype.card Source) 1).net.count) ≤
      N.net.count + Fintype.card Target*(100*(idx+m+Nat.clog 2 D+1)) +
        2*((h+3)*(100*pin+25)) + 2 := by
  have hin := count_vector_le
    (fun t => (queryBit H ((Fintype.equivFin Target).symm t) : BooleanNetwork (Fintype.card Source) 1))
    (fun t => queryBit_count H ((Fintype.equivFin Target).symm t))
  have hguard := Pins.guard_count h pin D H
  simp only [guarded,inputNet,count_band,count_comp,pinBits,route_count]
  omega

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryOutputEvaluation

/-! # Acceptance of the binary residue-entry verifier on every raw guess -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic VPVNP
open ResidueEntryInput ResidueEntryField ResidueEntryVerifierCore ResidueFourier ResidueBox
open scoped Classical

variable {σ J ι E K : Type*} [Fintype σ] [Fintype J] [Fintype ι]
  [Field E] [Field K] [Fintype K] {idx D m d w b p gates : ℕ}
  [Fact p.Prime] [Algebra (ZMod p) K]

/-- For fixed query data and arbitrary binary guesses, the common verifier
accepts exactly when the final word is below the projected interpolation
summand. Out-of-range limbs and zero grid points give value zero. -/
theorem build_eval_scalar (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (a : E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g a (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g a (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val := by
  let query := encodeQuery idx H m e μ k row col δ
  let raw := number (Sum.elim query (encodeGuess grid y))
  let inputs := fieldNet (σ := σ) (idx := idx) (J := J) (m := m) (w := w) (b := b) q H width B (φ ∘ basis)
  let C' := build B hp C inputs (valid p) yNet (project w B π)
  let f (x : Option σ → Kˣ) : GadgetInput σ idx J m → K := Sum.elim
    (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
    (fun (j,i) => if (δ j).testBit i.val then (1 : K) else 0)
  let R (x : Option σ → Kˣ) := pathSummand φ q g a (basis row) e μ k x
  let limbs (i : Option σ) := limbWords d w (grid i)
  have guard := valid_eval hp query grid y
  have hg (hv : ∀ i, validLimbs p (limbs i)) (x : Option σ → Kˣ)
      (hx : ∀ i, (x i : K) = unpackScalar B (limbs i)) :
      C'.eval raw = true ↔ value y < (π col (R x)).val := by
    have hh := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw (f x) (π col (R x))
      (fun _ => fieldNet_represents_valid q H width hp B (φ ∘ basis) e μ k row col δ grid y x hv hx)
      (fun _ z hz => (project_eval hp B π H e μ k row col δ grid y z _ hz).trans
        (congrArg (fun a => (π col a).val) (hc x)))
    rw [yNet_eval query grid y] at hh
    exact hh.trans (and_iff_right (guard.mpr hv))
  change C'.eval raw = true ↔ value y < (packedValue B (fun x => π col (R x)) limbs).val
  rw [packedValue]
  split
  next hv => exact hg hv _ (fun _ => rfl)
  next hv =>
    have h := build_eval B hp hb C inputs (valid p) yNet (project w B π) raw
      (fun _ => 0) 0 (fun ok => (hv (guard.mp ok)).elim) (fun ok => (hv (guard.mp ok)).elim)
    exact h.trans (by simp)

/-- Specialization to the product of gadget values specified by their multiplicity words. -/
theorem build_eval_packed (hp : p < 2^w) (hb : b ≤ w) (B : Module.Basis (Fin d) (ZMod p) K)
    (φ : E →+* K) (basis : Fin D → E) (π : Fin D → K →ₗ[ZMod p] ZMod p)
    (C : Circuit K (GadgetInput σ idx J m) gates) (q H width : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (gadgets : J → E)
    (e μ k : Exponent σ) (row col : Fin D) (δ : J → ℕ)
    (hc : ∀ x : Option σ → Kˣ, C.eval id
        (Sum.elim (queryAssignment q H width idx x (ResidueIndex.encode idx H e μ k) 1 (φ (basis row)))
          (fun (j,i) => if (δ j).testBit i.val then 1 else 0)) =
        pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (build B hp C (fieldNet q H width B (φ ∘ basis)) (valid p) yNet (project w B π)).eval
        (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) = true ↔
      value y < (packedValue B (fun x => π col
        (pathSummand φ q g (∏ j, gadgets j^δ j) (basis row) e μ k x))
        (fun i => limbWords d w (grid i))).val :=
  build_eval_scalar hp hb B φ basis π C q H width g (∏ j, gadgets j^δ j) e μ k row col δ hc grid y

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverMotionTable

/-!
# Executable residue-table correction for a quaternion frame motion

The two cleared motion quaternions and the inverse low representatives form
fixed finite data. Given only the high-level modular address, the correction
uses a table lookup, three modular quaternion products, and exact division of
the four output coefficients. The table has no dependence on the high level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- Canonical nonnegative residue of a signed fixed-table entry. -/
def storedInt (m : ℕ) (z : ℤ) : ℕ :=
  if z < 0 then (m - z.natAbs % m) % m else z.natAbs % m

private theorem storedInt_correct (m : ℕ) (hm : 0 < m) (z : ℤ) :
    storedInt m z = (z : ZMod m).val := by
  let : NeZero m := ⟨hm.ne'⟩
  cases z with
  | ofNat n =>
    simp [storedInt,ZMod.val_natCast]
  | negSucc n =>
    have hh := Nat.mod_lt (n+1) hm
    have hneg : (Int.negSucc n : ℤ) < 0 := by omega
    simp only [storedInt,hneg,↓reduceIte,Int.natAbs_negSucc,Int.cast_negSucc]
    rw [← ZMod.val_natCast,Nat.cast_sub hh.le,ZMod.natCast_self,zero_sub,ZMod.natCast_mod]

/-- Canonical binary encoding of a fixed signed quaternion at the modulus
specified by the running instance. -/
def storedCoords (m : ℕ) (z : Order) : BinaryCoords :=
  (storedInt m z.re, storedInt m z.imI, storedInt m z.imJ, storedInt m z.imK)

/-- Stored constants reduce to the genuine quaternion residue coordinates. -/
theorem storedCoords_correct (l : ℕ) (z : Order) :
    storedCoords (7^l) z = binaryCoords l (reduce l z) := by
  simp only [storedCoords,storedInt_correct _ (show 0 < 7^l by positivity),binaryCoords,reduce,
    RingHom.coe_mk,MonoidHom.coe_mk,OneHom.coe_mk]

/-- Restrict a four-residue address to a lower modulus. -/
def lowCoords (m : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1%m,z.2.1%m,z.2.2.1%m,z.2.2.2%m)

private theorem low_word {l k : ℕ} (hk : k ≤ l) (z : ℤ) :
    (z : ZMod (7^l)).val % 7^k = (z : ZMod (7^k)).val := by
  let f := ZMod.castHom (Nat.pow_dvd_pow 7 hk) (ZMod (7^k))
  rw [← ZMod.val_natCast]
  apply congrArg ZMod.val
  calc
    _ = f (((z : ZMod (7^l)).val : ℕ) : ZMod (7^l)) := (map_natCast f _).symm
    _ = _ := by rw [ZMod.natCast_zmod_val,map_intCast]

/-- Reducing the four modular coordinates recovers the coordinates at every shallower level. -/
theorem lowCoords_correct {k l : ℕ} (hk : k ≤ l) (x : Order) :
    lowCoords (7^k) (binaryCoords l (reduce l x)) = binaryCoords k (reduce k x) :=
  Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (Prod.ext (low_word hk _) (low_word hk _)))

private def key (l : ℕ) (v : Deck l) : BinaryCoords := binaryCoords l (deckAddress l v).val

private theorem key_injective (l : ℕ) : Function.Injective (key l) := by
  intro x y h
  apply deckAddress_injective l
  apply Units.ext
  apply QuaternionAlgebra.ext
  · exact ZMod.val_injective _ (congrArg Prod.fst h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.1) h)
  · exact ZMod.val_injective _ (congrArg (fun z => z.2.2.2) h)

/-- The complete fixed inverse-representative table for one denominator
exponent. Its keys are canonical four-coordinate low addresses. -/
noncomputable def inverseTable (a : ℕ) : List (BinaryCoords × Order) :=
  (Finset.univ : Finset (Deck (1+2*a))).toList.map
    (fun v => (key (1+2*a) v, inverseRepresentative a v))

/-- Scan the fixed table. The fallback makes the operation total on malformed
addresses as well as on the valid quaternion tiles. -/
def lookupInverse (k : BinaryCoords) : List (BinaryCoords × Order) → Order
  | [] => 1
  | (v,g) :: tail => if k = v then g else lookupInverse k tail

private theorem lookup_map {S : Type*} (idx : S → BinaryCoords) (hidx : Function.Injective idx)
    (value : S → Order) (xs : List S) {x : S} (hx : x ∈ xs) :
    lookupInverse (idx x) (xs.map fun s => (idx s,value s)) = value x := by
  induction xs with
  | nil => simp at hx
  | cons s xs ih =>
    simp only [List.map_cons,lookupInverse]
    by_cases h : x = s
    · simp [h]
    · have hn : idx x ≠ idx s := fun he => h (hidx he)
      simpa only [hn,↓reduceIte] using ih ((List.mem_cons.mp hx).resolve_left h)

/-- Every valid tile retrieves its assigned integral low representative. -/
theorem lookupInverse_correct (a : ℕ) (v : Deck (1+2*a)) :
    lookupInverse (key (1+2*a) v) (inverseTable a) = inverseRepresentative a v :=
  lookup_map _ (key_injective _) _ _ (by simp)

/-- The four-coordinate procedure. The table and the two signed quaternions
are fixed for each motion. The varying inputs are the modulus and address. -/
def tableCorrection (a : ℕ) (u v : Order) (table : List (BinaryCoords × Order))
    (m : {n : ℕ // 0 < n}) (x : BinaryCoords) : BinaryCoords :=
  let δ := lookupInverse (lowCoords (7^(1+2*a)) x) table
  let t := binaryProduct (m, storedCoords m.val u, x)
  let r := binaryProduct (m, t, storedCoords m.val δ)
  divideCoords (7^(2*a)) (binaryProduct (m, r, storedCoords m.val v))

/-- The table calculation agrees with the matrix action for every valid input
tile and every output level of positive depth. -/
theorem tableCorrection_exact {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d)
    (u v : Order) (hu : (7:ℝ)^a • (g:Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL):Mat) = split v) (input : Deck (d+2*a)) :
    tableCorrection a u v (inverseTable a) ⟨7^(d+2*a), by positivity⟩
      (binaryCoords _ (deckAddress _ input).val) =
      binaryCoords d (deckAddress d (motionDeck hg hd input)).val := by
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2*a)).subgroupOf (gamma 1)) input
  change _ = binaryCoords d (deckAddress d (motionDeck hg hd (x : Deck (d+2*a)))).val
  rw [correctedUnit_address hg hd x]
  change tableCorrection _ _ _ _ _ (binaryCoords _ (reduce _ x.val.val)) =
    binaryCoords d (coordinates d (correctedUnit hg x).val)
  unfold tableCorrection
  rw [lowCoords_correct (show 1+2*a ≤ d+2*a by omega) x.val.val]
  change divideCoords _ (binaryProduct (_, binaryProduct (_, binaryProduct
    (_, storedCoords _ u, binaryCoords _ (reduce _ x.val.val)),
    storedCoords _ (lookupInverse (key _ (x : Deck (1+2*a))) (inverseTable a))), storedCoords _ v)) = _
  rw [lookupInverse_correct,storedCoords_correct,storedCoords_correct,storedCoords_correct,
    binaryProduct_correct,binaryProduct_correct,binaryProduct_correct]
  exact divided_numerator hg d u v hu hv x

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellStructured

/-! # Lowering binary stack procedures to the signed cell machine

The descriptor reader can use the project's structured list and binary arithmetic programs.
This translation implements their nondestructive tests with a pop followed by a push and
preserves ordinary successful returns. Its constant overhead is independent of the syntax.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Structured

open VPVNP.RAMTape RationalHitting.StackLanguage

variable {K : Type} [DecidableEq K]

private def push (k : K) (b : Bool) : FiniteRoutine K := .ofRoutine (.push k b)
private def pop (k : K) : FiniteRoutine K := .ofRoutine (Q := Unit) ⟨(), fun _ => .pop k fun _ => none⟩

private def test (k : K) (empty low high : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popCase k empty.body ((push k false).followedBy low).body
    ((push k true).followedBy high).body)

private def loop (k : K) (body : FiniteRoutine K) : FiniteRoutine K :=
  .ofRoutine (Routine.popLoop k (fun _ => true)
    ((push k false).followedBy body).body ((push k true).followedBy body).body)

/-- Compile any structured deterministic stack procedure into finite named controls. -/
def lower : Program K → FiniteRoutine K
  | .skip => .ret
  | .push k b => push k b
  | .drop k => pop k
  | .transfer a b => .ofRoutine (Routine.popCase a .ret (.push b false) (.push b true))
  | .seq p q => (lower p).followedBy (lower q)
  | .branch k p q r => test k (lower p) (lower q) (lower r)
  | .loop k p => loop k (lower p)

private theorem restore_head (s : Stacks K) (k : K) (b : Bool) (l : List Bool)
    (hs : s k = b :: l) :
    (push k b).Runs 1 (Function.update s k l) s := by
  have h := Routine.runs_push k b (Function.update s k l)
  simpa only [push, FiniteRoutine.ofRoutine, Function.update_self, Function.update_idem, ← hs, Function.update_eq_self] using h

private theorem test_empty {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    (hs : s k = []) (h : p.Runs t s v) : (test k p q r).Runs (t+1) s v :=
  Routine.runs_popCase_empty _ _ _ _ hs h

private theorem test_false {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = false :: l) (h : q.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_false _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

private theorem test_true {p q r : FiniteRoutine K} {k : K} {s v : Stacks K} {t : ℕ}
    {l : List Bool} (hs : s k = true :: l) (h : r.Runs t s v) : (test k p q r).Runs (1+t+1) s v :=
  Routine.runs_popCase_true _ _ _ _ hs ((restore_head _ _ _ _ hs).followedBy h)

private theorem loop_empty (k : K) (p : FiniteRoutine K) (s : Stacks K) (hs : s k = []) :
    (loop k p).Runs 1 s s := by
  refine StackRuns.cons (.pop rfl) ?_
  have hu : Function.update s k [] = s := by rw [← hs, Function.update_eq_self]
  simp only [hs, List.head?_nil, List.tail_nil, hu]
  exact .nil ..

private theorem loop_cons (k : K) (p : FiniteRoutine K) {s u v : Stacks K} {a d : ℕ}
    {b : Bool} {xs : List Bool} (hs : s k = b :: xs)
    (hp : p.Runs a s u) (hl : (loop k p).Runs d u v) :
    (loop k p).Runs ((1+a)+d+1) s v := by
  let r := (loop k p).body
  have h := (restore_head _ _ _ _ hs).followedBy hp
  cases b with
  | false =>
    have entered := h.link r (Sum.inr ∘ Sum.inl) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl
  | true =>
    have entered := h.link r (Sum.inr ∘ Sum.inr) (some r.entry) (fun _ => rfl)
    refine .cons (.pop rfl) ?_
    simp only [hs, List.head?_cons, List.tail_cons]
    exact entered.trans hl

/-- Every checked structured program evaluation executes as actual elementary stack steps,
with at most two elementary instructions per structured step. -/
theorem run {p : Program K} {s v : Stacks K} {t : ℕ} (h : Eval p s v t) :
    ∃ d ≤ 2*t, (lower p).Runs d s v := by
  induction h with
  | skip => exact ⟨1, by decide, Routine.runs_ret _⟩
  | push => exact ⟨1, by decide, Routine.runs_push ..⟩
  | drop => exact ⟨1, by decide, .cons (.pop rfl) (.nil ..)⟩
  | transfer a b s =>
    cases hs : s a with
    | nil =>
      exact ⟨2, le_rfl, Routine.runs_popCase_empty _ _ _ _ hs
        (by simpa [transfer, hs] using Routine.runs_ret s)⟩
    | cons x xs =>
      cases x
      · exact ⟨2, le_rfl, Routine.runs_popCase_false _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b false (Function.update s a xs))⟩
      · exact ⟨2, le_rfl, Routine.runs_popCase_true _ _ _ _ hs
          (by simpa [transfer, hs] using Routine.runs_push b true (Function.update s a xs))⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, hs⟩ := ih₂
    exact ⟨a+b, by omega, hr.followedBy hs⟩
  | branchNone hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨d+1, by omega, test_empty hs hr⟩
  | branchFalse hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_false hs hr⟩
  | branchTrue hs _ ih =>
    obtain ⟨d, hd, hr⟩ := ih
    exact ⟨1+d+1, by omega, test_true hs hr⟩
  | whileNil hs => exact ⟨1, by decide, loop_empty _ _ _ hs⟩
  | whileCons hs _ _ ih₁ ih₂ =>
    obtain ⟨a, ha, hr⟩ := ih₁
    obtain ⟨b, hb, ht⟩ := ih₂
    obtain ⟨bit, xs, he⟩ := List.exists_cons_of_ne_nil hs
    exact ⟨(1+a)+b+1, by omega, loop_cons _ _ he hr ht⟩

end CellMacro.Structured

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckGreedy

/-!
# Completing a deterministic deck translation down the tower

At each level the procedure chooses the first child minimizing the exact
histogram score. At the final level conditioning on the chosen residue is
conditioning on the translation itself. The resulting translation therefore
has no larger squared-deviation increment than the initial conditional mean.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

private theorem product_reduce_self (q l : ℕ) (x : Fin q → Deck l) :
    productReduction q (le_rfl : l ≤ l) x = x := by
  funext i
  change deckReduction le_rfl (x i) = x i
  obtain ⟨g,hg⟩ := QuotientGroup.mk'_surjective _ (x i)
  rw [← hg]
  rfl

private theorem self_mean (q l : ℕ) (f : (Fin q → Deck l) → ℚ) (x : Fin q → Deck l) :
    CoverDeck.residueMean (productReduction q (le_rfl : l ≤ l)) f x = f x := by
  have he : CoverDeck.fiber (productReduction q (le_rfl : l ≤ l)) x = {x} := by
    ext y
    simp [CoverDeck.fiber,product_reduce_self]
  simp [CoverDeck.residueMean,CoverDeck.histogram,he]

/-- Ascending canonical quaternion-address order breaks ties at every level. -/
noncomputable def digitChildren (q d : ℕ) (v : Fin q → Deck d) : List (Fin q → Deck (d+1)) :=
  letI := LinearOrder.lift' (AddressCircuit.productKey q (d+1)) (AddressCircuit.productKey q (d+1)).injective
  (CoverDeck.fiber (productReduction q (Nat.le_succ d)) v).sort

/-- Resolve `k` successive translation digits, retaining the selected
parent residue between steps. -/
noncomputable def refineDigits {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d) :
    (k : ℕ) → d+k ≤ l → Option (Fin q → Deck (d+k))
  | 0, _ => some start
  | k+1, hk => (refineDigits q d l prior candidate mean start k (by omega)).bind fun v =>
    CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hk) prior candidate mean)
      (digitChildren q (d+k) v)

private theorem resolve_mean {B : Type*} [Fintype B] (q d l : ℕ)
    (prior candidate : B → (Fin q → Deck l) → ℚ) (mean : B → ℚ) (start : Fin q → Deck d)
    (k : ℕ) (hk : d+k ≤ l) :
    ∃ v, refineDigits q d l prior candidate mean start k hk = some v ∧
      CoverDeck.residueMean (productReduction q hk) (CoverDeck.increment prior candidate mean) v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ l by omega))
        (CoverDeck.increment prior candidate mean) start := by
  induction k with
  | zero => exact ⟨start,rfl,le_rfl⟩
  | succ k ih =>
    obtain ⟨v,hv,hprior⟩ := ih (by omega)
    have hlist (w) : w ∈ digitChildren q (d+k) v ↔
        productReduction q (Nat.le_succ (d+k)) w = v := by
      simp [digitChildren,CoverDeck.fiber]
    obtain ⟨u,hu,_,hule⟩ := choose_product_digit q (d+k) l hk prior candidate mean
      v (digitChildren q (d+k) v) hlist
    exact ⟨u, by rw [refineDigits,hv,Option.bind_some]; exact hu, hule.trans hprior⟩

/-- Resolving every remaining digit returns an actual translation whose
unconditional increment in the selected placement meets the original
conditional bound. -/
theorem refineDigits_complete {B : Type*} [Fintype B] (q d k : ℕ)
    (prior candidate : B → (Fin q → Deck (d+k)) → ℚ) (mean : B → ℚ)
    (start : Fin q → Deck d) :
    ∃ v, refineDigits q d (d+k) prior candidate mean start k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
      CoverDeck.residueMean (productReduction q (show d ≤ d+k by omega))
        (CoverDeck.increment prior candidate mean) start := by
  obtain ⟨v,hv,h⟩ := resolve_mean q d (d+k) prior candidate mean start k le_rfl
  exact ⟨v,hv,by rwa [self_mean] at h⟩

/-- The level-one starting residue is unique, so the fully resolved translation
meets the expectation over all product deck translations. -/
theorem refineDigits_uniform {B : Type*} [Fintype B] (q k : ℕ)
    (prior candidate : B → (Fin q → Deck (1+k)) → ℚ) (mean : B → ℚ) :
    ∃ v, refineDigits q 1 (1+k) prior candidate mean 1 k le_rfl = some v ∧
      CoverDeck.increment prior candidate mean v ≤
        (∑ h, CoverDeck.increment prior candidate mean h) / Fintype.card (Fin q → Deck (1+k)) := by
  have hroot (v : Deck 1) : v = 1 := by
    obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective _ v
    exact (QuotientGroup.eq_one_iff _).mpr g.property
  have hπ (h : Fin q → Deck (1+k)) : productReduction q (show 1 ≤ 1+k by omega) h = 1 :=
    funext fun i => hroot _
  obtain ⟨v,hv,h⟩ := refineDigits_complete q 1 k prior candidate mean 1
  exact ⟨v,hv,by simpa [CoverDeck.residueMean,CoverDeck.histogram,CoverDeck.fiber,hπ] using h⟩

end Cover

end BorderVNP
end Computability
end OAI

end
