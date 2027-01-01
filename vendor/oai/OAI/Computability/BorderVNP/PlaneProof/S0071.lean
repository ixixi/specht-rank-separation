module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0064
public import OAI.Computability.VPVNP.LiveHeaderBits
public import OAI.Computability.QuantumFactoring.BitNumbers

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalResidueRAMPins

/-!
# Checked bit guard for padded residue pins

A pin arrives as individual little-endian binary fields. The fixed advice
checks the basis address, the signed time exponent and all nonnegative
parameter exponents. No table of the exponentially many pins is needed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalResidueRAM.Pins

open Diagonal ResiduePins ResidueEntryField ExactQuantumFactoring ExactQuantumFactoring.BooleanNetwork
open ExactQuantumFactoring.BitArithmetic VPVNP.RAMSerialization

variable {h w β H : ℕ}

/-- Retrieve a chosen field of the packed pin directly from its contiguous wires. -/
def field (i : Fin (h+2)) : BooleanNetwork ((h+2)*w) w :=
  select (fun j => finProdFinEquiv (i,j))

/-- The little-endian Boolean word value is exactly the word decoded by the pin codec. -/
theorem field_value (i : Fin (h+2)) (b : Fin ((h+2)*w) → Bool) :
    value ((field i).eval b) = ((arrayBits (h+2) w).symm b i).val := by
  let a := (arrayBits (h+2) w).symm b
  have hbits : (field i).eval b = fun j => (a i).val.testBit j.val := by
    funext j
    rw [VPVNP.LiveHeader.testBit_wordBits]
    change b (finProdFinEquiv (i,j)) = wordBits w (a i) j
    rw [← arrayBits_at a i j]
    exact (congrFun ((arrayBits (h+2) w).apply_symm_apply b) _).symm
  exact hbits ▸ bitsValue_ofFn (a i)

/-- The range guard for an address works even when every bit pattern is legal,
and rejects the empty-basis case. -/
def basisCheck (h w β : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  if β = 0 then constant false else wordLe (field 0) (literal _ w (β-1))

/-- A parameter coordinate is shifted by H, so its word is in the closed interval [H,2H]. -/
def coordinate (w H : ℕ) (j : Fin h) : BooleanNetwork ((h+2)*w) 1 :=
  (wordLe (literal _ w H) (field j.succ.succ)).band
    (wordLe (field j.succ.succ) (literal _ w (2*H)))

/-- Complete range guard for one actual external pin field. -/
def guard (h w β H : ℕ) : BooleanNetwork ((h+2)*w) 1 :=
  (basisCheck h w β).band ((wordLe (field 1) (literal _ w (2*H))).band
    (all (List.ofFn (coordinate w H : Fin h → _))))

private theorem literal_value {n a w : ℕ} (ha : a < 2^w) (b : Basis n) :
    (bitsValue ((literal n w a).eval b)).toNat = a := by
  rw [literal,wordConstant_eval,BitVec.toNat_ofNat,Nat.mod_eq_of_lt ha]

/-- The actual bit guard accepts exactly the words that decode to box indices,
including the zero padding outside the allowed matrix dimension. -/
theorem guard_correct (hβ : β ≤ 2^w) (hH : 2*H < 2^w) (b : Fin ((h+2)*w) → Bool) :
    (guard h w β H).eval b 0 = true ↔ ((boxPinCodec h hβ hH).decode b).isSome = true := by
  rw [boxPinCodec_decode_isSome_iff]
  let a := (arrayBits (h+2) w).symm b
  have vb (i : Fin (h+2)) : (bitsValue ((field i).eval b)).toNat = (a i).val := field_value i b
  have hb : (basisCheck h w β).eval b 0 = true ↔ (a 0).val < β := by
    by_cases zero : β = 0
    · simp [basisCheck,zero]
    · simp [basisCheck,zero,wordLe_eval,vb,literal_value (show β-1<2^w by omega)]
      omega
  simp only [guard,eval_band,Bool.and_eq_true,hb,wordLe_eval,vb,literal_value hH,
    decide_eq_true_eq, all_eval, List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
    coordinate, literal_value (show H<2^w by omega), within, a]

/-- The Boolean node count is linear in the number of coordinates and in the pin word width. -/
theorem guard_count (h w β H : ℕ) : (guard h w β H).net.count ≤ (h+3)*(100*w+25) := by
  have lit (a) : (literal ((h+2)*w) w a).net.count = w := wordConstant_count _
  have fld (i : Fin (h+2)) : (field (w := w) i).net.count = 0 := rfl
  have hb : (basisCheck h w β).net.count ≤ 49*w+9 := by
    by_cases hz : β=0
    · unfold basisCheck
      rw [ite_eq_left hz]
      simp
    · unfold basisCheck
      rw [ite_eq_right hz]
      have bound := wordLe_count (field (h := h) (w := w) 0) (literal _ w (β-1))
      simp only [lit,fld] at bound
      omega
  have hwc (j : Fin h) : (coordinate w H j).net.count ≤ 98*w+19 := by
    have ha := wordLe_count (literal ((h+2)*w) w H) (field j.succ.succ)
    have hb := wordLe_count (field j.succ.succ) (literal ((h+2)*w) w (2*H))
    simp only [coordinate,count_band,lit,fld] at ha hb ⊢
    omega
  have ht := wordLe_count (field (h := h) (w := w) 1) (literal _ w (2*H))
  have hall := all_count (List.ofFn (coordinate w H : Fin h → _)) (c := 98*w+19)
    (by intro c hc; obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hc; exact hwc j)
  simp only [guard,count_band,lit,fld,List.length_ofFn] at ht hall ⊢
  nlinarith

end DiagonalResidueRAM.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryFieldBudget

/-! # Bit budget of residue-field arithmetic

The finite-field cardinality bound in §10.2 controls the limb width and the extension
degree simultaneously. The actual Boolean gate budget is polynomial in this bit bound.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueEntryField

variable {p m s k d w : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Fintype K]
  [Algebra (ZMod p) K]

/-- The characteristic and the number of basis limbs are both controlled by the field's
binary size. The extra bit accommodates the literal modulus also at characteristic two. -/
theorem dimensions_le (B : Module.Basis (Fin d) (ZMod p) K)
    (hcard : Fintype.card K ≤ 2^m) :
    d ≤ m ∧ Nat.clog 2 p + 1 ≤ m + 1 ∧ p < 2^(Nat.clog 2 p + 1) := by
  have hc : p^d = Fintype.card K := by
    rw [Module.card_eq_pow_finrank (K := ZMod p) (V := K), ZMod.card,
      Module.finrank_eq_card_basis B, Fintype.card_fin]
  have htwo := (Fact.out : Nat.Prime p).two_le
  have hd : 2^d ≤ 2^m := ((Nat.pow_le_pow_left htwo d).trans_eq hc).trans hcard
  have hp : p ≤ 2^m := by
    have h := Fintype.card_le_of_injective _ (algebraMap (ZMod p) K).injective
    rw [ZMod.card] at h
    exact h.trans hcard
  refine ⟨(Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hd,
    Nat.succ_le_succ (Nat.clog_le_of_le_pow hp), ?_⟩
  have h := Nat.le_pow_clog (by decide : 1 < 2) p
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

omit [Fact p.Prime] in
/-- The cost of an extension-field gate, including two advised constants, grows at most
as the sixth power of the binary size parameter. -/
theorem stepCost_le (hd : d ≤ m) (hw : w ≤ m+1) :
    stepCost d w ≤ 20000 * (m+2)^6 := by
  calc
    _ ≤ stepCost m (m+1) := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      gcongr
    _ ≤ _ := by
      unfold stepCost fieldGateCost productLimbCost limbCost
      ring_nf
      omega

/-- Concrete short-path bound for an arbitrary shared arithmetic DAG on a field with at
most `m` bits per element. Each output bit can be selected as an AND/NOT circuit. -/
theorem compile_count_of_card (B : Module.Basis (Fin d) (ZMod p) K) (C : VPVNP.Circuit K (Fin s) k)
    (hcard : Fintype.card K ≤ 2^m) :
    (compile B (dimensions_le B hcard).2.2 C).net.count ≤ (k+1)*20000*(m+2)^6 := by
  obtain ⟨hd,hw,_⟩ := dimensions_le B hcard
  have h := compile_count B (dimensions_le B hcard).2.2 C
  have hc := stepCost_le hd hw
  have hconst : d*(Nat.clog 2 p+1)*(Nat.clog 2 p+1) ≤ stepCost d (Nat.clog 2 p+1) := by
    unfold stepCost
    omega
  calc
    _ ≤ (k+1)*stepCost d (Nat.clog 2 p+1) := by rw [Nat.add_mul, one_mul]; omega
    _ ≤ (k+1)*(20000*(m+2)^6) := Nat.mul_le_mul_left _ hc
    _ = _ := by ring

end ResidueEntryField

end BorderVNP
end Computability
end OAI

end
