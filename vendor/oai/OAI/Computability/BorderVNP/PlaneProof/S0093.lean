module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0071
public import OAI.Computability.BorderVNP.PlaneProof.S0085
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0080
public import OAI.Computability.BorderVNP.PlaneProof.S0077
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0039
public import OAI.Computability.BorderVNP.PlaneProof.S0083

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMBoard

/-!
# Wiring external pins and unshifted team tallies to the residue verifier

The physical pin fields and tally words are little-endian. The Laurent
preprocessor expects three high-bit-first offset words. The only arithmetic
in this wiring adds the advised box radius to each parameter multiplicity
using a bit adder at the full index width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Board

open Diagonal ResidueEntryInput ResidueEntryField ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResiduePins ResidueBox VPVNP.RAMSerialization
open scoped Classical

/-- The row and column pin fields and the team's serialized parameter and gadget tallies. -/
abbrev Physical (h pin tally : ℕ) (J : Type*) :=
  (Bool × Fin ((h+2)*pin)) ⊕ ((Fin h ⊕ J) × Fin tally)

variable {h pin tally idx m D H : ℕ} {J G : Type*} [Fintype J] [Fintype G]

set_option maxHeartbeats 2000000

local notation "BoardTape" => Physical h pin tally J ⊕ G
local notation "Net" => BooleanNetwork (Fintype.card BoardTape)

/-- The actual public bits are packed pin fields and unsigned team tallies.
There is no tally for the distinguished time coordinate. -/
def physicalInput (row col : Fin ((h+2)*pin) → Bool) (μ : Fin h → ℕ) (δ : J → ℕ) :
    Physical h pin tally J → Bool :=
  Sum.elim (fun (side,j) => (if side then col else row) j)
    (fun (t,j) => (Sum.elim μ δ t).testBit j.val)

/-- Pin field zero holds the basis address, field one the time exponent. -/
def exponentField : Option (Fin h) → Fin (h+2)
  | none => 1
  | some j => j.succ.succ

/-- A physical packed pin selected from the joint input. -/
noncomputable def pinBits (side : Bool) : Net ((h+2)*pin) :=
  route (fun j => (.inl (.inl (side,j)) : BoardTape))

/-- A physical tally word selected from the joint input. -/
noncomputable def tallyBits (tag : Fin h ⊕ J) : Net tally :=
  route (fun j => (.inl (.inr (tag,j)) : BoardTape))

/-- The shifted unsigned multiplier at index width. Its time-coordinate power is zero. -/
noncomputable def offsetNet (idx H : ℕ) (i : Option (Fin h)) : Net idx :=
  match i with
  | none => literal _ idx H
  | some j => ((((tallyBits (.inl j)).comp (resizeWord tally idx)).pair (literal _ idx H)).comp (add idx))

/-- Select one bit of an already computed shared word. -/
def pick {n k : ℕ} (A : BooleanNetwork n k) (i : Fin k) : BooleanNetwork n 1 :=
  A.rewire (fun _ => i)

/-- A complete joint verifier input bit, routed from the physical packet.
Taking a bit after resizing zero-extends small fields and reverses the
exponent words to the preprocessor's high-bit-first convention. -/
noncomputable def queryBit (H : ℕ) : (Query (Fin h) idx D J m ⊕ G) → Net 1
  | .inl (.inl (tag,i,j)) =>
    if tag = 1 then pick (offsetNet idx H i) j.rev
    else pick (((pinBits (tag != 0)).comp (Pins.field (exponentField i))).comp
      (resizeWord pin idx)) j.rev
  | .inl (.inr (.inl (side,j))) =>
    pick (((pinBits side).comp (Pins.field 0)).comp (resizeWord pin (Nat.clog 2 D))) j
  | .inl (.inr (.inr (l,j))) => pick ((tallyBits (.inr l)).comp (resizeWord tally m)) j
  | .inr g => bit (Fintype.equivFin BoardTape (.inr g))

private theorem resizeBit {n a k : ℕ} (A : BooleanNetwork n a) (x : Basis n) (j : Fin k) :
    ((A.comp (resizeWord a k)).eval x j) = (value (A.eval x)).testBit j.val := by
  rw [eval_comp, ← bitsValue_bit ((resizeWord a k).eval (A.eval x)) j,resizeWord_value,BitVec.getLsbD_setWidth]
  simp [value,BitVec.getLsbD,j.isLt]

private theorem offset_value (H : ℕ) (i : Option (Fin h)) (row col : Fin ((h+2)*pin) → Bool)
    (μ : Fin h → ℕ) (δ : J → ℕ) (guess : G → Bool) (hm : ∀ j, μ j < 2^tally)
    (b : Fin idx) :
    (offsetNet idx H i).eval (number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)) b =
      ((i.elim 0 μ) + H).testBit b.val := by
  cases i with
  | none =>
    rw [offsetNet,literal,← bitsValue_bit ((wordConstant _).eval _) b,wordConstant_eval]
    simp only [BitVec.getLsbD_ofNat, b.isLt, decide_true, Bool.true_and, Option.elim_none, zero_add]
  | some j =>
    let x := number (Sum.elim (physicalInput (tally := tally) row col μ δ) guess)
    have hv : value ((tallyBits (.inl j)).eval x) = μ j := by
      change value ((route _).eval (number _)) = _
      rw [route_eval]
      exact bitsValue_ofFn ⟨μ j,hm j⟩
    rw [offsetNet,eval_comp,eval_pair,add_correct,leftWord_append,rightWord_append,eval_comp,resizeWord_value,
      literal,wordConstant_eval,BitVec.getLsbD,BitVec.toNat_add,
      BitVec.toNat_setWidth,BitVec.toNat_ofNat]
    change (((value ((tallyBits (.inl j)).eval x)) % 2^idx + H % 2^idx) % 2^idx).testBit b.val = _
    rw [hv, ← Nat.add_mod, Nat.testBit_mod_two_pow]
    simp

private theorem pin_field_val (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i : Index (Fin D) (Fin h) H) (f : Fin (h+2)) :
    value ((Pins.field f).eval ((boxPinCodec h hβ hH).encode i)) = (pinWords hβ hH i f).val := by
  rw [Pins.field_value]
  exact congrArg (fun z : Fin (h+2) → VPVNP.BurstRAM.Word pin => (z f).val)
    ((arrayBits (h+2) pin).symm_apply_apply _)

/-- On actual pin words and unsigned tally bits, each selected wire has the
exact value used in the residue coefficient formula. -/
theorem queryBit_value (hβ : D ≤ 2^pin) (hH : 2*H < 2^pin)
    (i j : Index (Fin D) (Fin h) H) (μ : Fin h →₀ ℕ) (δ : J → ℕ)
    (hm : ∀ l, μ l < 2^tally) (hd : ∀ l, δ l < 2^tally) (guess : G → Bool)
    (t : Query (Fin h) idx D J m ⊕ G) :
    let raw := physicalInput (tally := tally) ((boxPinCodec h hβ hH).encode i) ((boxPinCodec h hβ hH).encode j) μ δ
    (queryBit H t).eval (number (Sum.elim raw guess)) 0 =
      Sum.elim (encodeQuery idx H m i.2.val (parameterShift μ) j.2.val i.1 j.1 δ) guess t := by
  intro raw
  rcases t with (⟨tag,l,b⟩ | (⟨side,b⟩ | ⟨k,b⟩)) | g
  · by_cases one : tag = 1
    · rw [queryBit, ite_eq_left one]
      change (offsetNet idx H l).eval (number (Sum.elim raw guess)) b.rev = _
      rw [offset_value H l _ _ _ _ guess hm b.rev]
      cases l <;> simp [ResidueIndex.encode,encodeQuery,one,parameterShift,Fin.rev,Nat.sub_sub,Nat.add_comm]
      congr 1; omega
    · rw [queryBit, ite_eq_right one]
      change ((_ : Net pin).comp (resizeWord pin idx)).eval _ b.rev = _
      rw [resizeBit,eval_comp,pinBits,route_eval]
      by_cases zero : tag = 0
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode i := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH i]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
      · have bits : (Sum.elim raw guess ∘ fun k => Sum.inl (Sum.inl (tag != 0,k))) =
            (boxPinCodec h hβ hH).encode j := by funext k; simp [raw,physicalInput,zero]
        rw [bits,pin_field_val hβ hH j]
        cases l <;> simp [encodeQuery,ResidueIndex.encode,zero,one,pinWords,exponentField,Fin.rev,Nat.sub_sub,Nat.add_comm]
  · change ((_ : Net pin).comp (resizeWord pin (Nat.clog 2 D))).eval _ b = _
    rw [resizeBit,eval_comp,pinBits,route_eval]
    cases side <;> simp [raw,physicalInput,Function.comp_def,pin_field_val hβ hH,encodeQuery,
      addressWord, pinWords, -BitVec.getLsbD_eq_getElem, BitVec.getLsbD_ofNat]
  · change ((_ : Net tally).comp (resizeWord tally m)).eval _ b = _
    rw [resizeBit,tallyBits,route_eval]
    have hv := bitsValue_ofFn (⟨δ k,hd k⟩ : Fin (2^tally))
    rw [show value (Sum.elim raw guess ∘ fun z => Sum.inl (Sum.inr (Sum.inr k,z))) = δ k from hv]
    rfl
  · simp [queryBit,number]

end DiagonalResidueRAM.Board

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryOutput

/-! # Output wiring of the variable residue-entry verifier

A common input tape carries the queried column, a multiplicative grid tuple and
the final threshold word. The output circuit reads the column's linear form
from its advised basis table, rejects noncanonical and zero grid coordinates,
and tests the threshold against the resulting prime-field representative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryOutput

open ExactQuantumFactoring BooleanNetwork BitArithmetic
open ResidueEntryField ResidueEntryFieldGrid ResidueEntryInput ResidueFourier ResidueBox
open scoped Classical

variable {σ J K : Type*} [Fintype σ] [Fintype J] {idx D m d w b p : ℕ}
local notation "Tape" => Input σ idx D J m d w b

/-- A grid tuple is accepted only if all limb vectors encode nonzero field elements. -/
noncomputable def valid (p : ℕ) : BooleanNetwork (Fintype.card Tape) 1 :=
  gridGuard p fun i => route (gridWire ((Fintype.equivFin (Option σ)).symm i))

/-- Every grid coordinate, including the Laurent parameter, is checked. -/
theorem valid_eval (hp : p < 2^w) (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    (valid p).eval (number (Sum.elim query (encodeGuess grid y))) 0 = true ↔
      ∀ i, validLimbs p (limbWords d w (grid i)) := by
  rw [valid,gridGuard_eval hp]
  simp only [route_eval]
  have read (i : Option σ) : Sum.elim query (encodeGuess grid y) ∘ gridWire i = grid i := rfl
  simp only [read]
  constructor
  · intro h i
    simpa only [Equiv.symm_apply_apply] using h (Fintype.equivFin _ i)
  · intro h i
    exact h _

/-- The grid guard checks a polynomial number of binary limbs. -/
theorem valid_count (p : ℕ) :
    (valid (σ := σ) (idx := idx) (D := D) (J := J) (m := m) (d := d) (w := w) (b := b) p).net.count ≤
      Fintype.card (Option σ)*((d*(49*w+9)+d*(49*w+12)+3)+1)+1 := by
  exact (gridGuard_count (p := p) _ 0 (fun _ => le_rfl)).trans_eq (by simp)

/-- Final threshold word as supplied by the private guess. -/
noncomputable def yNet : BooleanNetwork (Fintype.card Tape) b := route thresholdWire

/-- Reading the threshold costs zero gates. -/
theorem yNet_count : (yNet (σ := σ) (idx := idx) (D := D) (J := J) (m := m)
    (d := d) (w := w) (b := b)).net.count = 0 := rfl

/-- The threshold reads all bits in their incoming little-endian order. -/
theorem yNet_eval (query : Query σ idx D J m → Bool)
    (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    yNet.eval (number (Sum.elim query (encodeGuess grid y))) = y := by
  rw [yNet,route_eval]
  rfl

variable [Field K] [Fact p.Prime] [Algebra (ZMod p) K]

/-- Feed the raw column address followed by the terminal register to the
advised table of prime-field coordinate functionals. -/
noncomputable def project (width : ℕ) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) : BooleanNetwork (Fintype.card (Input σ idx D J m d width b)+d*width) width :=
  let T := Input σ idx D J m d width b
  let column := select fun j => ((Fintype.equivFin T) (addressWire true j)).castAdd (d*width)
  let register := select (Fin.natAdd (Fintype.card T))
  (column.pair register).comp (ResidueEntryBasis.projectionLookup _ width B π)

/-- The linear functional selected from the tape is exactly the queried column's
functional on the represented field register. -/
theorem project_eval (hp : p < 2^w) (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) (H : ℕ) (e μ k : Exponent σ)
    (row col : Fin D) (δ : J → ℕ) (grid : Option σ → Fin (d*w) → Bool)
    (y : Fin b → Bool) (z : Fin (d*w) → Bool) (a : K) (hz : Represents B z a) :
    value ((project (idx := idx) (m := m) w B π).eval (Fin.append
      (number (Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y))) z)) =
        (π col a).val := by
  let tape : Tape → Bool := Sum.elim (encodeQuery idx H m e μ k row col δ) (encodeGuess grid y)
  let f := Fin.append (number tape) z
  have left : f ∘ (fun j => ((Fintype.equivFin Tape) (addressWire true j)).castAdd (d*w)) =
      addressWord col := by
    funext j
    simp only [f,Function.comp_apply,Fin.append_left,number,Equiv.symm_apply_apply]
    rfl
  have right : f ∘ Fin.natAdd (Fintype.card Tape) = z := funext (fun _ => Fin.append_right ..)
  change value ((project w B π).eval f) = _
  rw [project,eval_comp,eval_pair,eval_select,eval_select,left,right]
  exact ResidueEntryBasis.projectionLookup_at (Nat.le_pow_clog Nat.one_lt_two _) hp B π
    _ col (addressWord_value col) z a hz

/-- The routing before the projection table adds no gates. -/
theorem project_count (B : Module.Basis (Fin d) (ZMod p) K)
    (π : Fin D → K →ₗ[ZMod p] ZMod p) :
    (project (σ := σ) (idx := idx) (J := J) (m := m) (b := b) w B π).net.count ≤
      ResidueEntryBasis.lookupBudget D w (Nat.clog 2 D) (w+d*(w+limbCost w+limbCost w)) := by
  simpa only [project,count_comp,count_pair,count_select,zero_add] using
    ResidueEntryBasis.projectionLookup_count (r := Nat.clog 2 D) (w := w) B π

end ResidueEntryOutput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryInputWidths

/-! # Widths and multiplicity of the residue query and guess tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryInput

open ResidueFourier ResidueEntryField ExactQuantumFactoring

variable {σ J : Type*} {idx D m d w b : ℕ}

/-- The fixed input consists of three offset exponent vectors, two addresses and the
gadget multiplicity words. -/
theorem query_card [Fintype σ] [Fintype J] :
    Fintype.card (Query σ idx D J m) =
      3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m := by
  simp [Query,ResidueIndex.Raw,Nat.add_assoc]

/-- The guess uses exactly one binary field register per coordinate and one threshold. -/
theorem guess_card [Fintype σ] :
    Fintype.card (Guess σ d w b) = Fintype.card (Option σ)*(d*w)+b := by
  simp [Guess]

/-- Exact arity of the shared entry verifier. -/
theorem input_card [Fintype σ] [Fintype J] :
    Fintype.card (Input σ idx D J m d w b) =
      (3*(Fintype.card (Option σ)*idx) + 2*Nat.clog 2 D + Fintype.card J*m) +
      (Fintype.card (Option σ)*(d*w)+b) := by
  unfold Input
  rw [Fintype.card_sum, query_card, guess_card]

/-- The private named tape enumerates every tuple of candidate limb words and every
threshold word exactly once, including invalid candidates rejected by the grid guard. -/
def guessEquiv (σ : Type*) (d w b : ℕ) :
    (Guess σ d w b → Bool) ≃ ((Option σ → LimbWords d w) × Fin (2^b)) :=
  let grid := (Equiv.curry _ _ _).trans ((Equiv.refl _).arrowCongr (limbWords d w))
  (Equiv.sumArrowEquivProdArrow _ _ _).trans
    (grid.prodCongr ((bitsEquiv b).trans BitVec.equivFin.toEquiv))

/-- The guess equivalence on an encoded tuple performs ordinary little-endian decoding. -/
theorem guessEquiv_encodeGuess (grid : Option σ → Fin (d*w) → Bool) (y : Fin b → Bool) :
    guessEquiv σ d w b (encodeGuess grid y) =
      (fun i => limbWords d w (grid i), ⟨value y,(bitsValue y).isLt⟩) := rfl

/-- The inverse of the guess equivalence selects the binary representation of each limb
word and of the threshold. -/
theorem guessEquiv_symm (z : Option σ → LimbWords d w) (y : Fin (2^b)) :
    (guessEquiv σ d w b).symm (z,y) =
      encodeGuess (fun i => (limbWords d w).symm (z i))
        (((bitsEquiv b).trans BitVec.equivFin.toEquiv).symm y) := rfl

end ResidueEntryInput

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverMotionNumerator

/-!
# Exact integral numerator of a deck correction

For the finite-table formula on p. 16, clearing the denominator in both the
motion and its inverse leaves a factor of `7^(2*a)`. Dividing the canonical
residue of that numerator by this factor recovers the canonical output
residue, even if an underlying integral coefficient is negative.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

/-- The quaternion inverse representative stored for a fixed low tile. -/
noncomputable def inverseRepresentative (a : ℕ) (t : Deck (1+2*a)) : Order :=
  ((baseFrame.symm ((deckTileEquiv (1+2*a) t).out)).val⁻¹ : Orderˣ).val

/-- The integral representative of the matrix correction in the base group. -/
noncomputable def correctedUnit {g : SL} {a : ℕ} (hg : Clears g a) (x : gamma 1) : gamma 1 :=
  baseFrame.symm (correction hg (baseFrame x))

/-- The numerator formula before reduction to a finite address. Both cleared
quaternions belong to a fixed motion table. -/
theorem cleared_numerator {g : SL} {a : ℕ} (hg : Clears g a) (u v : Order)
    (hu : (7:ℝ)^a • (g : Mat) = split u) (hv : (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split v)
    (x : gamma 1) :
    u * x.val.val * inverseRepresentative a (x : Deck (1+2*a)) * v =
      (7:ℤ)^(2*a) • (correctedUnit hg x).val.val := by
  let y : gamma 1 := baseFrame.symm (lowRepresentative a (baseFrame x))
  let z := correctedUnit hg x
  have he : baseFrame y = lowRepresentative a (baseFrame x) := baseFrame.apply_symm_apply _
  have hy : split ((y.val⁻¹ : Orderˣ).val) = (((lowRepresentative a (baseFrame x))⁻¹ : lattice 1) : Mat) := by
    change ((baseFrame y⁻¹ : lattice 1) : Mat) = _
    rw [map_inv,he]
  have hz : split z.val.val = ((correction hg (baseFrame x) : lattice 1) : Mat) := by
    change ((baseFrame z : lattice 1) : Mat) = _
    rw [show baseFrame z = correction hg (baseFrame x) from baseFrame.apply_symm_apply _]
  apply split_injective
  change split (u*x.val.val*(y.val⁻¹ : Orderˣ).val*v) = split ((7:ℤ)^(2*a) • z.val.val)
  rw [map_mul,map_mul,map_mul,← hu,← hv,hy,map_zsmul,← Int.cast_smul_eq_zsmul ℝ,hz]
  change (((7:ℝ)^a • (g:Mat)) * split x.val.val * _ * ((7:ℝ)^a • ((g⁻¹:SL):Mat))) =
    (((7:ℤ)^(2*a) : ℤ) : ℝ) • ((g:Mat)*(split x.val.val * _)*((g⁻¹:SL):Mat))
  push_cast
  rw [two_mul,pow_add,smul_mul_assoc,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_smul]
  congr 1
  simp only [mul_assoc]

/-- Recover a signed integral coefficient at the smaller modulus by division
of the nonnegative canonical representative at the larger modulus. -/
theorem divide_scaled_residue (d e : ℕ) (z : ℤ) :
    (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val / 7^e = (z : ZMod (7^d)).val := by
  have h : (((7:ℤ)^e*z : ℤ) : ZMod (7^(d+e))).val = 7^e*(z : ZMod (7^d)).val := by
    apply Int.ofNat_inj.mp
    rw [ZMod.val_intCast,Int.natCast_mul,ZMod.val_intCast]
    push_cast
    rw [pow_add,mul_comm ((7:ℤ)^d) _,Int.mul_emod_mul_of_pos _ _ (by positivity)]
  rw [h,Nat.mul_div_cancel_left _ (by positivity)]

/-- Divide each of the four canonical numerator residues by the known
positive denominator. -/
def divideCoords (k : ℕ) (z : BinaryCoords) : BinaryCoords :=
  (z.1/k,z.2.1/k,z.2.2.1/k,z.2.2.2/k)

/-- The computed output consists of the exact four coordinates of the
geometric correction at level `d`. -/
theorem divided_numerator {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    (u v : Order) (hu : (7:ℝ)^a • (g : Mat) = split u)
    (hv : (7:ℝ)^a • ((g⁻¹:SL) : Mat) = split v) (x : gamma 1) :
    let l := d+2*a
    divideCoords (7^(2*a)) (binaryCoords l
      (reduce l u * coordinates l x.val * reduce l (inverseRepresentative a (x : Deck (1+2*a))) *
        reduce l v)) = binaryCoords d (coordinates d (correctedUnit hg x).val) := by
  dsimp only
  change divideCoords _ (binaryCoords _ (reduce _ _ * reduce _ _ * reduce _ _ * reduce _ _)) = _
  rw [← map_mul,← map_mul,← map_mul]
  change divideCoords _ (binaryCoords _ (reduce _
    (u*x.val.val*inverseRepresentative a (x : Deck (1+2*a))*v))) = _
  rw [cleared_numerator hg u v hu hv x]
  unfold divideCoords binaryCoords
  exact Prod.ext (divide_scaled_residue ..)
    (Prod.ext (divide_scaled_residue ..) (Prod.ext (divide_scaled_residue ..) (divide_scaled_residue ..)))

/-- Reading the correction coordinates gives the same label as the geometric
motion table, for every valid input tile. -/
theorem correctedUnit_address {g : SL} {a d : ℕ} (hg : Clears g a) (hd : 1 ≤ d) (x : gamma 1) :
    motionDeck hg hd (x : Deck (d+2*a)) = ((correctedUnit hg x) : Deck d) := by
  apply (deckTileEquiv d).injective
  rw [motionDeck_rep,deckTileEquiv_rep]
  exact congrArg (tile d) (baseFrame.apply_symm_apply _).symm

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckProductKey

/-!
# Binary keys for sparse product-cover tables

A product residue is keyed by the concatenated canonical quaternion address
wires of its factors. Sorting records by these keys needs one row per residue
even when many binary keys do not encode a tile.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BorderVNP.StackFrame

/-- Width of the ordinary binary sort key for a product residue. -/
abbrev keyWidth (q d : ℕ) := q * (width d * 3)

/-- Fixed ordering of the product factor, quaternion position, and symbol. -/
def keySlots (q d : ℕ) : Fin q × Slots (width d) ≃ Fin (keyWidth q d) :=
  let symbol : Option Bool ≃ Fin 3 :=
    (Equiv.optionCongr finTwoEquiv.symm).trans (finSuccEquiv 2).symm
  let slot := (Equiv.prodCongr (Equiv.refl (Fin (width d))) symbol).trans finProdFinEquiv
  (Equiv.prodCongr (Equiv.refl (Fin q)) slot).trans finProdFinEquiv

/-- Flattened product-address wires in numerical sort order. -/
def keyWord (q d : ℕ) (x : Fin q → Deck d) (b : Fin (keyWidth q d)) : Bool :=
  let i := (keySlots q d).symm b
  deckWires d (x i.1) i.2

@[simp] theorem keyWord_slot (q d : ℕ) (x : Fin q → Deck d) (i : Fin q) (j : Slots (width d)) :
    keyWord q d x (keySlots q d (i,j)) = deckWires d (x i) j := by simp [keyWord]

/-- A sparse numerical key directly readable from the quaternion wires. -/
noncomputable def productKey (q d : ℕ) : (Fin q → Deck d) ↪ Fin (2^(keyWidth q d)) where
  toFun x := ParseBatchCounts.numberWords _ (keyWord q d x)
  inj' := by
    intro x y h
    have hword := (ParseBatchCounts.numberWords _).injective h
    funext i
    apply deckWires_injective
    funext j
    simpa using congrFun hword (keySlots q d (i,j))

@[simp] theorem encode_productKey (q d : ℕ) (x : Fin q → Deck d) :
    (ParseBatchCounts.numberWords _).symm (productKey q d x) = keyWord q d x := by
  exact (ParseBatchCounts.numberWords _).symm_apply_apply _

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckLookupFrame

/-!
# Literal low-residue tables

The low residue is drawn from a fixed finite set. A shared first layer tests equality
with each possible key. Each output bit then reads its row from the fixed displacement
table. The cost counts every comparison and each output selector.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open BorderVNP.StackFrame
open VPVNP.VerifierNetwork (Frame)

private noncomputable def keyTest {σ : Type*} [Fintype σ] (key : σ → Bool) : Expr σ :=
  .not (Expr.disjoin (Finset.univ.toList.map fun i =>
    if key i then .not (.input i) else .input i))

private theorem keyTest_eval {σ : Type*} [Fintype σ] (key x : σ → Bool) :
    (keyTest key).eval x = true ↔ x = key := by
  have mismatch (i : σ) :
      ((if key i then .not (.input i) else .input i : Expr σ).eval x = true) ↔ x i ≠ key i := by
    cases key i <;> cases hx : x i <;> simp [hx,Expr.eval]
  simp only [keyTest,Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,Expr.eval_disjoin_true,
    List.mem_map,Finset.mem_toList,Finset.mem_univ,true_and,exists_exists_eq_and,mismatch,
    not_exists,not_not]
  exact ⟨fun h => funext h, fun h i => congrFun h i⟩

private theorem keyTest_size {σ : Type*} [Fintype σ] (key : σ → Bool) :
    (keyTest key).size ≤ 3*Fintype.card σ+2 := by
  unfold keyTest
  simp only [Expr.size]
  apply (Nat.add_le_add_right (Expr.size_disjoin_le _ 2 ?_) 1).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases key i <;> simp [Expr.size]

private noncomputable def tableBit {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    Expr α := Expr.disjoin (Finset.univ.toList.map fun a => if table a j then .input a else .const false)

private theorem tableBit_eval {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ)
    (hit : α → Bool) (a : α) (h : ∀ b, hit b = true ↔ b = a) :
    (tableBit table j).eval hit = table a j := by
  have term (b : α) :
      ((if table b j then .input b else .const false : Expr α).eval hit = true) ↔
        table b j = true ∧ b = a := by
    cases table b j <;> simp [Expr.eval,h]
  apply Bool.eq_iff_iff.mpr
  simp [tableBit,Expr.eval_disjoin_true,term]

private theorem tableBit_size {α ρ : Type*} [Fintype α] (table : α → ρ → Bool) (j : ρ) :
    (tableBit table j).size ≤ 2*Fintype.card α+1 := by
  apply (Expr.size_disjoin_le _ 1 ?_).trans
  · simp [mul_comm]
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    cases table i j <;> rfl

/-- One shared equality test for each encoded key, followed by a table-bit
selection for each output. The gate bound is independent of the table contents. -/
theorem lookupFrame {α σ ρ : Type*} [Fintype α] [Fintype σ] [Fintype ρ]
    (encode : α → σ → Bool) (injective : Function.Injective encode) (table : α → ρ → Bool) :
    ∃ f : Frame σ ρ,
      f.size ≤ Fintype.card α * (3*Fintype.card σ+2) + Fintype.card ρ * (2*Fintype.card α+1) ∧
      ∀ a, f.eval (encode a) = table a := by
  let selectors := (Frame.initial (id : σ → σ)).step (fun a => keyTest (encode a))
  refine ⟨selectors.step (tableBit table), ?_, ?_⟩
  · have hs := Frame.step_size_le (Frame.initial id) (fun a => keyTest (encode a)) _
      (fun a => keyTest_size (encode a))
    exact (Frame.step_size_le selectors (tableBit table) _ (tableBit_size table)).trans
      (Nat.add_le_add_right (by simpa [selectors] using hs) _)
  · intro a
    have hi : (Frame.initial id).eval (encode a) = encode a := funext fun _ => by simp
    have he (b : α) : selectors.eval (encode a) b = true ↔ b = a := by
      dsimp only [selectors]
      rw [Frame.step_eval,hi,keyTest_eval,injective.eq_iff,eq_comm]
    funext j
    rw [Frame.step_eval,tableBit_eval table j _ a he]

/-- Boolean lookup of an arbitrary displacement at a fixed low level. All high-level
output bits share the same low-level key comparisons. -/
theorem offsetFrame (k l : ℕ) (offset : Deck k → Deck l) :
    ∃ f : Frame (Slots (width k)) (Slots (width l)),
      f.size ≤ Fintype.card (Deck k) * (9*width k + 2) +
        3*width l * (2*Fintype.card (Deck k) + 1) ∧
      ∀ x, f.eval (deckWires k x) = deckWires l (offset x) := by

  obtain ⟨f,hf,he⟩ := lookupFrame (deckWires k) (deckWires_injective k) (fun x => deckWires l (offset x))
  refine ⟨f,?_,he⟩
  simpa [Slots,mul_assoc,mul_comm,mul_left_comm] using hf

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinRates

/-!
# Binary widths on the actual selected residue box

One bound on the coordinate count and on the binary lengths of the scalar
field, input degree and total chart degree suffices for the box addresses,
the Cartier power and the finite interpolation field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueRates

open Branch ResidueBox ResiduePins VPVNP

/-- Bit bound for the chosen extraction power on inputs with common size ceiling M. -/
def powerBits (M : ℕ) :=
  let b := 2*M+7
  let c := ((b+2)*(4*(M+3))+2)*(M+1)
  M+(c+b)+c*M

/-- Bit and dimension ceiling for the interpolation field, the power and the box. -/
def gridBits (M : ℕ) := powerBits M + 2*M + 8

theorem polynomiallyBounded_gridBits : PolynomiallyBounded gridBits := by
  let n := PolynomiallyBounded.id
  let k := PolynomiallyBounded.const
  have b := ((k 2).mul n).add (k 7)
  have c := (((b.add (k 2)).mul ((k 4).mul (n.add (k 3)))).add (k 2)).mul (n.add (k 1))
  exact (((n.add (c.add b)).add (c.mul n)).add ((k 2).mul n)).add (k 8)

/-- The padded pin has `h+2` fields of `M+6` bits. The same numerical ceiling
also bounds the binary lengths of the interpolation interval and its field. -/
theorem chart_bit_bounds {h L S card q D N M : ℕ} (hh : h ≤ M) (hL : L ≤ 2^M)
    (hS : S ≤ 2^M) (hE : card ≤ 2^M) (hD : D ≤ M)
    (hq : q ≤ card * max (chartBoxPoleBudget h (radius L S) S) 1)
    (hN : N ≤ card * ((q-1)*S+1)) :
    let H := radius L S
    let width := (q-1)*S
    D ≤ 2^(M+6) ∧ 2*H < 2^(M+6) ∧
      Nat.clog 2 q ≤ powerBits M ∧ Nat.clog 2 H ≤ gridBits M ∧
      Nat.clog 2 width ≤ gridBits M ∧ Nat.clog 2 N ≤ gridBits M ∧
      (h+2)*(M+6) ≤ (M+2)*(M+6) := by
  intro H width
  have hm : M ≤ 2^M := (Nat.lt_two_pow_self : M < 2^M).le
  have hp : 0 < 2^M := pow_pos (by decide) _
  have hH : H ≤ 2^(M+4) := by
    dsimp only [H, radius]
    rw [pow_add]
    omega
  have hdeg : boxEliminantInputDegree h H S ≤ 2^(2*M+7) := by
    dsimp only [boxEliminantInputDegree]
    have ha : h*H ≤ 2^M * 2^(M+4) := Nat.mul_le_mul (hh.trans hm) hH
    have hs : 2^M ≤ 2^M * 2^M := Nat.le_mul_of_pos_right _ hp
    rw [two_mul, pow_add, pow_add]
    rw [pow_add] at ha hH
    norm_num only [Nat.reducePow] at ha hH ⊢
    rw [← Nat.mul_assoc] at ha
    omega
  have hb := chart_box_pin_power_bits hE hdeg hq
  have hq' : Nat.clog 2 q ≤ powerBits M := by
    dsimp only [powerBits]
    apply hb.trans
    gcongr
  have hQ : q ≤ 2^powerBits M := (Nat.le_pow_clog (by decide) q).trans (Nat.pow_le_pow_right (by decide) hq')
  have hw : width ≤ 2^(powerBits M + M) := by
    rw [pow_add]
    exact Nat.mul_le_mul ((Nat.sub_le ..).trans hQ) hS
  have hN' : N ≤ 2^(powerBits M+2*M+1) := by
    have hw1 : width+1 ≤ 2^(powerBits M+M+1) := by
      rw [pow_succ]
      have : 0 < 2^(powerBits M+M) := pow_pos (by decide) _
      omega
    have hn := hN.trans (Nat.mul_le_mul hE hw1)
    rw [← pow_add] at hn
    convert hn using 1
    congr 1
    omega
  have h6 : M+6 ≤ gridBits M := by unfold gridBits; omega
  have hd6 := hD.trans (hm.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show M ≤ M+6 by omega)))
  have ht6 : 2*H < 2^(M+6) := by
    rw [pow_add] at hH ⊢
    omega
  refine ⟨hd6,ht6,hq', (Nat.clog_le_of_le_pow hH).trans (by omega),?_,?_, Nat.mul_le_mul_right _ (by omega)⟩
  · exact (Nat.clog_le_of_le_pow hw).trans (by unfold gridBits; omega)
  · exact (Nat.clog_le_of_le_pow hN').trans (by unfold gridBits; omega)

end ResidueRates

end BorderVNP
end Computability
end OAI

end
