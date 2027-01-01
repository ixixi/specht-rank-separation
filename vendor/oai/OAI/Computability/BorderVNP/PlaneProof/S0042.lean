module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import OAI.Computability.BorderVNP.PlaneProof.S0031
public import OAI.Computability.BorderVNP.PlaneProof.S0021
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import OAI.Computability.VPVNP.LiveHeaderBits
public import OAI.Computability.BorderVNP.PlaneProof.S0032
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.VPVNP.JointScalarCore
public import OAI.Computability.BorderVNP.PlaneProof.S0022
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.VPVNP.BalancedCircuit
public import OAI.Computability.VPVNP.CircuitSize

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ResidueChartMap

/-! # Polynomial and mixed Laurent evaluation in a shifted chart

Chart equations are ordinary polynomials in all coordinates. Test expressions
may also use negative powers of the time parameter. These embeddings and
substitutions identify the same evaluations in both representations.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open ResidueBox MvPolynomial
open scoped Classical

variable {σ E B : Type*} [CommRing E] [CommRing B]

private def polynomialMixedIndex : ((Option σ) →₀ ℕ) →+ ((σ → ℕ) × ℤ) where
  toFun m := (fun i => m (some i), m none)
  map_zero' := by ext <;> simp
  map_add' _ _ := by ext <;> simp

/-- Embed chart polynomials in the algebra with signed exponents at time. -/
noncomputable def polynomialMixed : MvPolynomial (Option σ) E →+* Mixed σ E :=
  AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex

/-- Embedding again in the full Laurent algebra agrees with the direct polynomial embedding. -/
theorem mixedToLaurent_polynomialMixed (g : MvPolynomial (Option σ) E) :
    mixedToLaurent (polynomialMixed g) = toLaurent g := by
  have h : mixedIndex.comp (polynomialMixedIndex (σ := σ)) = polynomialExponents (Option σ) := by
    ext m i
    cases i <;> rfl
  change (AddMonoidAlgebra.mapDomainRingHom E mixedIndex).comp
    (AddMonoidAlgebra.mapDomainRingHom E polynomialMixedIndex) g = _
  rw [← AddMonoidAlgebra.mapDomainRingHom_comp, h]
  rfl

variable [Fintype σ]

/-- Evaluation of embedded chart equations at their parameter and unit time values. -/
theorem mixedEval_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    mixedEval φ x t (polynomialMixed g) = eval₂Hom φ (fun i => i.elim (t : B) x) g := by
  have h : (mixedEval φ x t).comp polynomialMixed = eval₂Hom φ (fun i => i.elim (t : B) x) := by
    apply ringHom_ext
    · intro c
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex (.single 0 c)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      simp [polynomialMixedIndex]
    · intro j
      change mixedEval φ x t (AddMonoidAlgebra.mapDomain polynomialMixedIndex
        (.single (Finsupp.single j 1) 1)) = _
      rw [AddMonoidAlgebra.mapDomain_single, mixedEval_single]
      cases j with
      | none => simp [polynomialMixedIndex]
      | some j =>
        simp only [polynomialMixedIndex, AddMonoidHom.coe_mk, ZeroHom.coe_mk, map_one, one_mul,
          Finsupp.single_apply, eval₂Hom_X', Option.elim_some]
        simp [apply_ite]
  exact DFunLike.congr_fun h g

/-- Shift ordinary chart coordinates by nilpotent variables while keeping signed time powers
in the coefficient ring, via the unit C(t). -/
noncomputable def shiftMixed (φ : E →+* B) (x : σ → B) (t : Bˣ) :
    Mixed σ E →+* MvPolynomial σ B :=
  mixedEval (C.comp φ) (fun i => C (x i) + X i) (Units.map C.toMonoidHom t)

/-- Its image in the truncated ring is the mixed evaluation at the nilpotent coordinates. -/
theorem mk_shiftMixed (d : ℕ) (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    JetRing.mk d (shiftMixed φ x t f) =
      mixedEval ((algebraMap B (JetRing.Carrier σ B d)).comp φ)
        (fun i => algebraMap B _ (x i) + JetRing.coord d i)
        (Units.map (algebraMap B _).toMonoidHom t) f := by
  rw [shiftMixed, mixedEval_map]
  congr 2

/-- The constant term of a shifted Laurent test is its branch evaluation. -/
theorem shiftMixed_constant (φ : E →+* B) (x : σ → B) (t : Bˣ) (f : Mixed σ E) :
    constantCoeff (shiftMixed φ x t f) = mixedEval φ x t f := by
  rw [shiftMixed, mixedEval_map]
  congr 2
  · ext c
    simp
  · funext i
    simp
  · apply Units.ext
    simp

/-- On the chart equations the mixed shift is the polynomial shift used for the Jacobian. -/
theorem shiftMixed_polynomialMixed (φ : E →+* B) (x : σ → B) (t : Bˣ)
    (g : MvPolynomial (Option σ) E) :
    shiftMixed φ x t (polynomialMixed g) = JetRing.shiftChart φ (fun i => i.elim (t : B) x) g := by
  rw [shiftMixed, mixedEval_polynomialMixed]
  unfold JetRing.shiftChart
  congr 2
  funext i
  cases i <;> rfl

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueApproximationPlace

/-! # A polynomial test of absolute residue one

At the chosen branch, multiply a lift of a suitable residue by an integral
power of its uniformizer. Against a nonzero test differential this attains
any prescribed residue. Laurent-polynomial approximation of the resulting
rational function preserves the residue and supplies the test of Section 10.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open HahnSeries IsLocalRing
open scoped PowerSeries

private theorem res_shift_regular {κ : Type*} [Field κ] (η : LaurentSeries κ) (w : κ⟦X⟧) :
    res (single (-1 - η.order) (1 : κ) * ofPowerSeries ℤ κ w * η) =
      PowerSeries.coeff 0 w * η.leadingCoeff := by
  let v := η.order
  have he : single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w * η =
      single (-1 : ℤ) 1 * ofPowerSeries ℤ κ (w * η.powerSeriesPart) := by
    calc
      _ = single (-1 - v) (1 : κ) * ofPowerSeries ℤ κ w *
            (single v 1 * ofPowerSeries ℤ κ η.powerSeriesPart) := by
              rw [LaurentSeries.single_order_mul_powerSeriesPart]
      _ = (single (-1 - v) (1 : κ) * single v 1) *
            (ofPowerSeries ℤ κ w * ofPowerSeries ℤ κ η.powerSeriesPart) := by ring
      _ = _ := by rw [single_mul_single, sub_add_cancel, one_mul, map_mul]
  rw [he, res, coeff_single_mul, sub_self, one_mul,
    show (0 : ℤ) = ↑(0 : ℕ) by rfl, LaurentSeries.coeff_coe_powerSeries,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero, leadingCoeff_eq]

variable {O K E ι : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (p : ℕ) [Fact p.Prime] [CharP O p] [CharP (ResidueField O) p] [Finite (ResidueField O)]
  (π : O) (hπ : Irreducible π) [Field K] [Algebra O K] [IsFractionRing O K]
  [Field E] [Algebra E K]

/-- Any residue is attained against a nonzero differential by a function
in the original function field of the branch. -/
theorem exists_function_residue (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0)
    (c : ResidueField O) : ∃ z : K, res (branchLaurentExpansion p π hπ K z * η) = c := by
  obtain ⟨w, hw⟩ := residue_surjective (c / η.leadingCoeff)
  let ρ := branchLaurentExpansion p π hπ K
  have hvar : ρ (algebraMap O K π) = single 1 1 := by
    change branchLaurentExpansion p π hπ K _ = _
    rw [branchLaurentExpansion_regular, branchExpansion_uniformizer]
    exact ofPowerSeries_X
  refine ⟨algebraMap O K π ^ (-1 - η.order) * algebraMap O K w, ?_⟩
  change res (ρ (_ * _) * _) = _
  rw [map_mul, map_zpow₀, hvar, ← RatFunc.single_zpow,
    show ρ (algebraMap O K w) = ofPowerSeries ℤ _ (branchExpansion p π hπ w) from
      branchLaurentExpansion_regular p π hπ K w,
    res_shift_regular, coeff_zero_branchExpansion, hw, div_mul_cancel₀ _ (leadingCoeff_eq_zero.not.mpr hη)]

/-- Canonical prime-field structure on the residue field of the branch. -/
@[instance_reducible] noncomputable def branchPrimeAlgebra : Algebra (ZMod p) (ResidueField O) := ZMod.algebra _ _

attribute [local instance] branchPrimeAlgebra

/-- Over the function field `E(t,x)`, an actual polynomial in `x,t,t⁻¹` attains
absolute trace one against any nonzero differential at the chosen finite place. -/
theorem exists_trace_one_polynomial (x : ι → K) (t : K)
    (hgen : IntermediateField.adjoin E (insert t (Set.range x)) = ⊤)
    (ht : 0 < (branchLaurentExpansion p π hπ K t).order)
    (η : LaurentSeries (ResidueField O)) (hη : η ≠ 0) :
    let ρ := branchLaurentExpansion p π hπ K
    ∃ f : MvPolynomial (ι ⊕ Bool) E, tracedRes p
      (MvPolynomial.eval₂ (ρ.comp (algebraMap E K)) (branchCoordinates (ρ ∘ x) (ρ t)) f * η) = 1 := by
  classical
  let κ := ResidueField O
  let := Fintype.ofFinite κ
  let ρ := branchLaurentExpansion p π hπ K
  let : Algebra E (LaurentSeries κ) := (ρ.comp (algebraMap E K)).toAlgebra
  let φ : K →ₐ[E] LaurentSeries κ := ⟨ρ, fun _ => rfl⟩
  let A := IntermediateField.adjoin E (Set.range (branchCoordinates (ρ ∘ x) (ρ t)))
  have hincl : (⊤ : IntermediateField E K) ≤ A.comap φ := by
    rw [← hgen, IntermediateField.adjoin_le_iff]
    rintro y (hy | ⟨i, rfl⟩)
    · subst y; exact IntermediateField.subset_adjoin E _ ⟨Sum.inr true, rfl⟩
    · exact IntermediateField.subset_adjoin E _ ⟨Sum.inl i, rfl⟩
  obtain ⟨c, hc⟩ := Algebra.trace_surjective (ZMod p) κ 1
  obtain ⟨z, hz⟩ := exists_function_residue (K := K) p π hπ η hη c
  have hmem : ρ z ∈ A := hincl (show z ∈ (⊤ : IntermediateField E K) from trivial)
  obtain ⟨f, hf⟩ := exists_residue_polynomial (E := E) (ρ ∘ x) ht hmem η
  refine ⟨f, ?_⟩
  change Algebra.trace (ZMod p) κ (res (MvPolynomial.aeval (branchCoordinates (ρ ∘ x) (ρ t)) f * η)) = 1
  rw [hf, hz, hc]

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionBinary

/-!
# Binary fields for a uniformly checkable fused cut

Each mode and the final occupation rank get their own fixed-width binary
field. This costs at most two extra base-`2^m` ports when `D ≤ m`, and each
field bit can then be checked at a single fixed position on a bridge port.
The exact mixed-radix encoding is given in `CrossingFusionTables`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP VPVNP.Crossing Filter
open scoped Topology

/-- The actual dynamic-programming numbering used in the checkable side tables. -/
def rankedStates : StateNumbering := fun E => (StateIndex.energyStateEquiv E).symm

/-- One bit position for a mode label or for the final occupation-state rank. -/
abbrev CutBit (d M s : ℕ) := (Fin d × Fin (Nat.clog 2 M)) ⊕ Fin (Nat.clog 2 s)

private theorem clog_lt (a : ℕ) (ha : 0 < a) :
    (Nat.clog 2 a : ℝ) < Real.logb 2 a + 1 := by
  rw [← Real.natCeil_logb_natCast]
  exact Nat.ceil_lt_add_one (Real.logb_nonneg (by norm_num) (by exact_mod_cast ha))

/-- At the manuscript's direction count the field-wise padding requires at
most two extra bridge ports. -/
theorem binary_capacity {m d : ℕ} (hm : 0 < m) (hd : d ≤ m) :
    d * Nat.clog 2 (2*leastEnergy m) + Nat.clog 2 (stateCountAt (d*leastEnergy m)) ≤
      (bridgePorts m d + 2)*m := by
  let H := leastEnergy m
  have hH : 0 < H := (leastEnergy_spec m).1
  have h₁ := (clog_lt (2*H) (by omega)).le
  have h₂ := (clog_lt (stateCountAt (d*H)) (VPVNP.Crossing.cutoffCount_pos _)).le
  have h₃ := Nat.le_ceil (((d:ℝ)*Real.logb 2 (2*(H:ℝ))+Real.logb 2 (stateCountAt (d*H)))/m)
  have h₄ := (div_le_iff₀ (show (0:ℝ) < m by exact_mod_cast hm)).mp h₃
  change _ ≤ (bridgePorts m d : ℝ) * m at h₄
  push_cast at h₁
  have hdm : (d:ℝ) ≤ m := by exact_mod_cast hd
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact_mod_cast (show (d:ℝ)*(Nat.clog 2 (2*H):ℝ) + Nat.clog 2 (stateCountAt (d*H)) ≤
      (bridgePorts m d+2:ℝ)*m by nlinarith only [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg d),
        h₂, h₄, hdm, hm1])

/-- Contiguous placement of the individual fields across the bridge ports. -/
def cutBitAddress {d M s p m : ℕ} (fits : d * Nat.clog 2 M + Nat.clog 2 s ≤ p*m) :
    CutBit d M s ↪ Fin p × Fin m :=
  ((((finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv).toEmbedding).trans
    (Fin.castLEEmb fits)).trans finProdFinEquiv.symm.toEmbedding

/-- The bit selected by a field coordinate in the modes and the occupation rank. -/
def cutValueBit {d M s : ℕ} (v : (Fin d → Fin M) × Fin s) : CutBit d M s → Bool
  | .inl (i,b) => (v.1 i).val.testBit b.val
  | .inr b => v.2.val.testBit b.val

private theorem fin_testBits_injective (t : ℕ) :
    Function.Injective (fun a : Fin t => fun b : Fin (Nat.clog 2 t) => a.val.testBit b.val) := by
  intro i j hij
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro b
  by_cases hb : b < Nat.clog 2 t
  · exact congrFun hij ⟨b,hb⟩
  · have h := (Nat.le_pow_clog Nat.one_lt_two t).trans
      (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hb))
    rw [Nat.testBit_eq_false_of_lt (i.isLt.trans_le h), Nat.testBit_eq_false_of_lt (j.isLt.trans_le h)]

private theorem cutValueBit_injective {d M s : ℕ} :
    Function.Injective (cutValueBit (d := d) (M := M) (s := s)) := by
  intro u v h
  apply Prod.ext
  · funext i
    apply fin_testBits_injective M
    exact funext (fun b => congrFun h (.inl (i,b)))
  · apply fin_testBits_injective s
    exact funext (fun b => congrFun h (.inr b))

/-- The bridge tuple seen by the two tensors, with zeroes at all unused bit
positions. The embedding is fixed before either tensor is evaluated. -/
noncomputable def binaryBridge {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) : Fin p → Fin (2^m) := fun a =>
  (RAMSerialization.wordBits m).symm (fun b => Function.extend addr (cutValueBit v) (fun _ => false) (a,b))

/-- Checking an occupied bridge position reads exactly its original bit. -/
theorem binaryBridge_bit {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (b : CutBit d M s) :
    ((binaryBridge addr v (addr b).1).val).testBit (addr b).2.val = cutValueBit v b := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact addr.injective.extend_apply _ _ _

/-- Bits outside the fields are zero and do not supply extra encodings. -/
theorem binaryBridge_unused {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m)
    (v : (Fin d → Fin M) × Fin s) (a : Fin p × Fin m) (h : a ∉ Set.range addr) :
    ((binaryBridge addr v a.1).val).testBit a.2.val = false := by
  rw [LiveHeader.testBit_wordBits, binaryBridge, Equiv.apply_symm_apply, Prod.mk.eta]
  exact Function.extend_apply' _ _ _ h

/-- There is at most one internal mode sequence and occupation rank for a given bridge word. -/
theorem binaryBridge_injective {d M s p m : ℕ} (addr : CutBit d M s ↪ Fin p × Fin m) :
    Function.Injective (binaryBridge addr) := by
  intro u v huv
  apply cutValueBit_injective
  funext b
  rw [← binaryBridge_bit addr u b, ← binaryBridge_bit addr v b, huv]

/-- Sum of a product of two zero-padded tables along a common injective port encoding. -/
theorem sum_padded_tables {I J : Type*} [Fintype I] [Fintype J] (e : I ↪ J) (a b : I → ℤ) :
    (∑ j, Function.extend e a (fun _ => 0) j * Function.extend e b (fun _ => 0) j) =
      ∑ i, a i * b i := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)),
    Finset.sum_image e.injective.injOn]
  · simp only [e.injective.extend_apply]
  · intro j _ hj
    have h : ¬ ∃ i, e i = j := by simpa using hj
    simp only [Function.extend_apply' _ _ _ h, zero_mul]

/-- The side table with bit fields, expressed directly on the canonical state
numbering and padded by zero on unavailable bridge words. -/
noncomputable def binarySide {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (left : Bool) (b : Fin d → Bool) (x : Fin d → Fin (2^m)) (u : Fin p → Fin (2^m)) : ℤ :=
  Function.extend (binaryBridge addr) (fun v =>
    fusedSide (numberedStep w rankedStates) left d b x v.1 v.2) (fun _ => 0) u

/-- The cut tensor identity with the explicit state-ranking algorithm and binary fields. -/
theorem binarySide_identity {m d p : ℕ} (w : WireStates (leastEnergy m) (2^m))
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (x y : Fin d → Fin (2^m)) :
    (∑ b, ∑ u, binarySide w addr true b (sideInputs b x y) u *
      binarySide w addr false b (sideInputs b y x) u) = ∏ i, if x i = y i then 1 else 0 := by
  have vacuum : stateCountAt (0 * leastEnergy m) = 1 := by
    simp [stateCountAt, cutoffCount, Lemmata.FockCircuits.partitionDimension_zero]
  rw [← fusedSides_identity vacuum (numberedStep w rankedStates)]
  apply Finset.sum_congr rfl
  intro b _
  let e := Function.Embedding.mk _ (binaryBridge_injective addr)
  change (∑ u, Function.extend e _ _ u * Function.extend e _ _ u) = _
  rw [sum_padded_tables, Fintype.sum_prod_type]

/-- Two extra ports still leave the displacement margin from §4.4 at every
sufficiently large width. -/
theorem binary_bridge_eventual {c₀ : ℝ} (hc : 0 < c₀) :
    ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m ∧
      ((bridgePorts m (directions c₀ m) + 2 : ℕ):ℝ) ≤ 21/20 * Real.sqrt (directions c₀ m) := by
  have hs := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop := tendsto_nat_floor_atTop.comp (hs.const_mul_atTop hc)
  have hm : ∀ᶠ m : ℕ in atTop, directions c₀ m ≤ m := by
    filter_upwards [hs.eventually_ge_atTop c₀] with m h
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      (directions c₀ m:ℝ) ≤ c₀ * Real.sqrt m := Nat.floor_le (mul_nonneg hc.le (Real.sqrt_nonneg _))
      _ ≤ _ := by simpa only [Function.comp_apply, Real.mul_self_sqrt (Nat.cast_nonneg m)] using
        mul_le_mul_of_nonneg_right h (Real.sqrt_nonneg (m:ℝ))
  have htwo : Tendsto (fun m : ℕ => (2:ℝ) / Real.sqrt (directions c₀ m)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_iff (R := ℝ)).mpr hd))
  have h := (bridgePorts_limit hd hm).add htwo
  rw [add_zero] at h
  filter_upwards [hm, h.eventually_lt_const (by norm_num : (1:ℝ)<21/20), hd.eventually_gt_atTop 0]
    with m hdm hlim hdpos
  rw [← add_div] at hlim
  refine ⟨hdm, ?_⟩
  push_cast
  exact ((div_lt_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hdpos))).mp hlim).le

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingRankMasks

/-!
# Unique Boolean encodings of admissible intermediate states

Guessing the occupation bits and checking the energy introduces exactly one witness
per state. The rank outputs of the same circuit use the numbering of the fused cut,
so checking the final rank fixes that state without an additional multiplicity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.StateIndex

open Lemmata.FockCircuits Lemmata.FockCircuits.Families

/-- Membership in the selected subset is precisely the bit at the corresponding mode. -/
theorem mem_occupancy {E : ℕ} (x : Fin E → Bool) (i : Fin E) :
    i.val ∈ occupancy x ↔ x i = true := by
  simp [occupancy, Finset.mem_map, ← Fin.ext_iff]

private theorem occupancy_indicator {E : ℕ} (S : EnergyState E) :
    occupancy (fun i : Fin E => decide (i.val ∈ S.val)) = S.val := by
  ext j
  by_cases hj : j < E
  · simpa only [decide_eq_true_eq] using
      mem_occupancy (fun i : Fin E => decide (i.val ∈ S.val)) ⟨j,hj⟩
  · have hs := Finset.mem_powerset.mp
        (CrossingCircuit.cutoffEmbedding (E := E) le_rfl S).property
    have hout : j ∉ S.val := fun hin => hj (Finset.mem_range.mp (hs hin))
    simp [occupancy, Finset.mem_map, hout]
    intro i _ hi
    exact hj (hi ▸ i.isLt)

/-- Masks surviving the Boolean verifier. -/
abbrev ValidMask (E : ℕ) := {x : Fin E → Bool // (validFrame E).eval x () = true}

/-- A checked occupation mask and an admissible state are interchangeable, including
at energy zero. No unused or noncanonical mask represents a second copy of a state. -/
noncomputable def validMaskEquiv (E : ℕ) : ValidMask E ≃ EnergyState E where
  toFun x := ⟨occupancy x.val, mem_fullCutoff.mpr
    (by simpa only [validFrame_eval, decide_eq_true_eq] using x.property)⟩
  invFun S := ⟨fun i => decide (i.val ∈ S.val), by
    rw [validFrame_eval, decide_eq_true_eq]
    rw [occupancy_indicator]; exact mem_fullCutoff.mp S.property⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    simp [mem_occupancy]
  right_inv S := Subtype.ext (occupancy_indicator S)

/-- Rank bits of every surviving guess use the canonical occupation-state ordinal. -/
theorem rankFrame_validMask (E : ℕ) (x : ValidMask E) (j : Fin (E+1)) :
    (rankFrame E).eval x.val j = (energyStateEquiv E (validMaskEquiv E x)).val.testBit j.val :=
  rankFrame_eval E x.val j

end Crossing.StateIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFrameProjection

/-! # Specializing the universal signed family to a weighted Boolean frame

The frame arities and number of gates bound its literal CNF linearly. The literal
query compiler then gives one fixed polynomial length bound, and padding supplies
the projection at every greater length.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open VPVNP HardnessCNF MvPolynomial VerifierNetwork
open scoped Classical

private theorem weightedLength_le (B k L : ℕ) (hk : k ≤ 2 + 6*B) (hL : L ≤ 3 + 32*B) :
    1000 * ((L+1)*(2+L)*(k+1)+1)^2+k ≤ 100000000000 * (B+1)^6 := by
  let b := B + 1
  have h1 : L+1 ≤ 33*b := by dsimp [b]; omega
  have h2 : 2+L ≤ 34*b := by dsimp [b]; omega
  have h3 : k+1 ≤ 7*b := by dsimp [b]; omega
  have hp : 1 ≤ b^3 := Nat.pow_pos (by dsimp [b]; omega)
  have hk6 : k ≤ 6 * b^6 := by
    have h := Nat.pow_le_pow_right (show 0 < b by dsimp [b]; omega) (show 1 ≤ 6 by decide)
    simp only [pow_one] at h
    dsimp [b] at *
    omega
  calc
    _ ≤ 1000 * ((33*b)*(34*b)*(7*b) + b^3)^2 + 6*b^6 := by gcongr
    _ ≤ 100000000000 * b^6 := by ring_nf; omega

/-- All sufficiently long signed polynomials project to the weighted Boolean-sum
of the frame, with a degree-six uniform length bound in its dimensions and gate count. -/
theorem frame_projection_at_length {R V σ O τ : Type*} [CommRing R] [Fintype σ]
    [Fintype O] [Fintype τ] (f : Frame σ O) (accept : O) (outputs : τ → O)
    (w : Projection R τ V) (B n : ℕ) (hσ : Fintype.card σ ≤ B) (hτ : Fintype.card τ ≤ B)
    (hf : f.size ≤ B) (hn : 100000000000 * (B+1)^6 ≤ n) :
    ∃ φ : Projection R (Fin n × Bool) V,
      φ.hom (MvPolynomial.map (Int.castRingHom R) (Pstar n)) =
        ∑ x : σ → Bool, if f.eval x accept then
          ∏ j, if f.eval x (outputs j) then (w j).elim X C else 1 else 0 := by
  obtain ⟨k, hk, c, hc, a, ha⟩ := FrameCNF.exists_weightedCNF f accept outputs w
  have h := weightedLength_le B k (literalCount c) (by omega) (by omega)
  obtain ⟨φ, hφ⟩ := weightedCNF_projection_at_length c a n (h.trans hn)
  exact ⟨φ, hφ.trans ha⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCoefficientFrame

/-!
# Boolean circuits for the scalar part of the crossing modes

The mode, the two endpoint energies and the source grade have polynomially many possible
values. One lookup enforces the energy shift and supplies the integer mark coefficient
or the bare orientation sign. The exterior-state paths are supplied by the word circuits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.CoefficientFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open VPVNP.VerifierNetwork (Frame)
open VPVNP.JointScalar (parallel parallel_eval parallel_size)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open scoped BigOperators

/-- Integer contributed by positive and negative Boolean outputs. -/
def value (o : Bool → Bool) : ℤ := (o false).toNat - ((o true).toNat : ℤ)

/-- Multiply signed Boolean outputs by combining the like and unlike sign pairs. -/
noncomputable def times {X : Type*} [Fintype X] (f g : Frame X Bool) : Frame X Bool :=
  (parallel f g).step fun neg => .or (.and (.input (.inl false)) (.input (.inr neg)))
    (.and (.input (.inl true)) (.input (.inr (!neg))))

/-- Product law even if both output flags are true. -/
theorem times_value {X : Type*} [Fintype X] (f g : Frame X Bool) (x : X → Bool) :
    value ((times f g).eval x) = value (f.eval x) * value (g.eval x) := by
  simp only [times, value, Frame.step_eval, Expr.eval, parallel_eval, Sum.elim_inl, Sum.elim_inr,
    Bool.not_false, Bool.not_true]
  cases f.eval x false <;> cases f.eval x true <;> cases g.eval x false <;> cases g.eval x true <;> decide

/-- Number of additional gates needed to multiply two signed output pairs. -/
theorem times_size {X : Type*} [Fintype X] (f g : Frame X Bool) :
    (times f g).size ≤ f.size + g.size + 14 := by
  apply (Frame.step_size_le (parallel f g) _ 7 (fun _ => le_rfl)).trans
  simp

/-- A quadratic upper bound for every doubled energy in an `L`-mode Fock space. -/
abbrev cap (L : ℕ) := L * (2*L+1)

/-- Inputs to the scalar circuit, in the order mode, source, output and input masks. -/
abbrev Query (L W : ℕ) := Fin W ⊕ Fin L ⊕ Fin L ⊕ Fin L

/-- The three unary grade/energy indices of a scalar lookup. -/
abbrev Grades (L : ℕ) := Fin (cap L+1) × Fin (cap L+1) × Fin (cap L+1)

/-- Bits required for the scalar multiplicity. -/
abbrev bits (L W : ℕ) := W + cap L + 1

private def sourceWeight (marked : Bool) (i : ℕ) : ℕ := if marked then 2*i+1 else 1

private def grade {L : ℕ} (marked : Bool) (A : Index L) : ℕ :=
  ∑ i ∈ A.val, sourceWeight marked i

private theorem grade_le {L : ℕ} (marked : Bool) (A : Index L) : grade marked A ≤ cap L := by
  calc
    grade marked A ≤ ∑ _ ∈ A.val, (2*L+1) := by
      apply Finset.sum_le_sum
      intro i hi
      have := Finset.mem_range.mp (Finset.mem_powerset.mp A.property hi)
      cases marked
      · simp [sourceWeight]
      · simp [sourceWeight]; omega
    _ ≤ _ := by
      have h := Finset.card_le_card (Finset.mem_powerset.mp A.property)
      simpa [cap] using Nat.mul_le_mul_right (2*L+1) h

private def scalar {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) : ℤ :=
  if (k.2.2.1.val : ℤ) - k.2.2.2.val = (if marked then shift W k.1 else -(shift W k.1)) then
    if marked then markCoefficient W k.2.1.val k.1 else (-1) ^ (k.2.1.val * (k.2.1.val-1) / 2)
  else 0

private theorem scalar_bound {L W : ℕ} (marked : Bool) (k : Fin W × Grades L) :
    (scalar marked k).natAbs ≤ 2 ^ bits L W := by
  cases marked with
  | false =>
    simp only [scalar, Bool.false_eq_true, ite_false]
    split_ifs
    · simpa using (Nat.one_le_two_pow : 1 ≤ 2 ^ bits L W)
    · simp
  | true =>
    simp only [scalar, ite_true]
    split_ifs
    · simp only [markCoefficient, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg, Int.natAbs_one,
        one_pow, one_mul, Int.natAbs_natCast]
      exact (Nat.choose_le_two_pow _ _).trans
        (Nat.pow_le_pow_right (by decide) (by have := k.2.1.isLt; unfold bits; omega))
    · simp

private abbrev Graded (L W : ℕ) := Fin W ⊕ Fin (cap L+1) ⊕ Fin (cap L+1) ⊕ Fin (cap L+1)

private abbrev Bus (L W : ℕ) := Graded L W ⊕ Fin (bits L W)

private noncomputable def energies (L W : ℕ) (marked : Bool) : Frame (Query L W) (Graded L W) := by
  exact parallel (Frame.initial Sum.inl) (parallel
    ((MaskCounter.counters (cap L) (fun i : Fin L => sourceWeight marked i)).subst
      (Frame.initial (fun i => Sum.inr (Sum.inl i)))) (parallel
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inl i)))))
    ((MaskCounter.energy L).subst (Frame.initial (fun i => Sum.inr (Sum.inr (Sum.inr i)))))))

private def chooseAddress {L W : ℕ} (i : (Fin W × Grades L) ⊕ Fin (bits L W)) : Expr (Bus L W) :=
  match i with
  | .inl (r,a,i,j) => .and (.and (.input (.inl (.inl r))) (.input (.inl (.inr (.inl a)))))
      (.and (.input (.inl (.inr (.inr (.inl i))))) (.input (.inl (.inr (.inr (.inr j))))))
  | .inr j => .input (.inr j)

private noncomputable def addresses (L W : ℕ) (marked : Bool) :
    Frame (Query L W ⊕ Fin (bits L W)) ((Fin W × Grades L) ⊕ Fin (bits L W)) :=
  (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)).step chooseAddress

/-- The actual signed Boolean program for the scalar multiplying an operator entry. -/
noncomputable def frame (L W : ℕ) (marked : Bool) : Frame (Query L W ⊕ Fin (bits L W)) Bool :=
  (Lookup.frame (scalar (L := L) (W := W) marked) (bits L W)).subst (addresses L W marked)

/-- Assignment describing the selected mode and three Fock-space basis states. -/
def query {L W : ℕ} (r : Fin W) (A I J : Index L) : Query L W → Bool :=
  Sum.elim (fun s => decide (r = s)) (Sum.elim (MaskCounter.mask A)
    (Sum.elim (MaskCounter.mask I) (MaskCounter.mask J)))

private def key {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : Fin W × Grades L :=
  (r, ⟨grade marked A, Nat.lt_succ_of_le (grade_le marked A)⟩,
    ⟨doubledEnergy I.val, Nat.lt_succ_of_le (grade_le true I)⟩,
    ⟨doubledEnergy J.val, Nat.lt_succ_of_le (grade_le true J)⟩)

private theorem grade_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    (energies L W marked).eval (query r A I J) =
      Sum.elim (fun s => decide (r = s)) (Sum.elim (fun a => decide (grade marked A = a.val))
        (Sum.elim (fun i => decide (doubledEnergy I.val = i.val)) (fun j => decide (doubledEnergy J.val = j.val)))) := by
  funext u
  rcases u with s | a | i | j
  · simp [energies, query]
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inl k))).eval (query r A I J) =
        MaskCounter.mask A := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.counters_eval, MaskCounter.total_index]
    rfl
  · simp only [energies, parallel_eval, Sum.elim_inr, Sum.elim_inl, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inl k)))).eval (query r A I J) =
        MaskCounter.mask I := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]
  · simp only [energies, parallel_eval, Sum.elim_inr, Frame.subst_eval]
    have he : (Frame.initial (fun k : Fin L => Sum.inr (Sum.inr (Sum.inr k)))).eval (query r A I J) =
        MaskCounter.mask J := funext (fun k => Frame.initial_eval _ _ k)
    rw [he, MaskCounter.energy_eval]

private theorem addresses_eval {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L)
    (x : Fin (bits L W) → Bool) :
    (addresses L W marked).eval (Sum.elim (query r A I J) x) =
      Sum.elim (fun t => decide (key marked r A I J = t)) x := by
  have he : (Frame.initial (Sum.inl : Query L W → Query L W ⊕ Fin (bits L W))).eval
      (Sum.elim (query r A I J) x) = query r A I J := funext (fun j => Frame.initial_eval _ _ j)
  funext u
  rcases u with ⟨s,a,i,j⟩ | k
  · simp [addresses, chooseAddress, Expr.eval, he, grade_eval, key, Prod.ext_iff, Fin.ext_iff, Bool.and_assoc]
  · simp [addresses, chooseAddress, Expr.eval]

/-- The scalar in the two energy-filtered operator modes. -/
def multiplier {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) : ℤ :=
  if (doubledEnergy I.val : ℤ) - doubledEnergy J.val = (if marked then shift W r else -shift W r) then
    if marked then markCoefficient W (doubledEnergy A.val) r else dualSign A.val
  else 0

/-- Summing the signed scalar witnesses enforces exactly the energy shift, binomial mark,
or bare-state orientation sign used in the coefficient tables. -/
theorem frame_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ x : Fin (bits L W) → Bool, value ((frame L W marked).eval (Sum.elim (query r A I J) x)) =
      multiplier marked r A I J := by
  simp only [frame, value, Frame.subst_eval, addresses_eval]
  rw [Lookup.frame_sum _ _ _ (scalar_bound marked _)]
  cases marked <;> simp [scalar, key, multiplier, grade, sourceWeight, doubledEnergy, dualSign]

/-- Polynomial scalar circuit bound in the three energies, the mode address count and the
binary multiplicity width. -/
theorem frame_size (L W : ℕ) (marked : Bool) :
    (frame L W marked).size ≤
      3*((L+cap L+1) + L*((L+cap L+1)*8)) +
      (W*(cap L+1)^3+bits L W)*7 + 2*(W*(cap L+1)^3*(1+3*bits L W+3)+1) := by
  let c := (L+cap L+1) + L*((L+cap L+1)*8)
  have hs : (energies L W marked).size ≤ 3*c := by
    simp only [energies, parallel_size, Frame.initial_size, Frame.subst_size, Nat.zero_add]
    have h1 := MaskCounter.counters_size (cap L) (fun i : Fin L => sourceWeight marked i)
    have h2 := MaskCounter.counters_size (cap L) (fun i : Fin L => 2*i.val+1)
    change _ + (_ + _) ≤ 3*c
    change (MaskCounter.energy L).size ≤ c at h2
    change (MaskCounter.counters _ _).size ≤ c at h1
    omega
  have hc : Fintype.card (Fin W × Grades L) = W*(cap L+1)^3 := by
    simp only [Grades, Fintype.card_prod, Fintype.card_fin]
    ring
  have ha := Frame.step_size_le
    (parallel ((energies L W marked).subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr))
    chooseAddress 7 (fun i => by cases i with
      | inl p => exact le_rfl
      | inr j => change 1 ≤ 7; decide)
  simp only [parallel_size, Frame.subst_size, Frame.initial_size, Nat.zero_add, Nat.add_zero,
    Fintype.card_sum, Fintype.card_fin, hc] at ha
  have hl := Lookup.frame_size (scalar (L := L) (W := W) marked) (bits L W)
  rw [hc] at hl
  change (addresses L W marked).size ≤ _ at ha
  rw [frame, Frame.subst_size]
  omega

end Crossing.Signed.CoefficientFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingWordPorts

/-! # Boolean input ports and erasure transitions for the signed field-word verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.WordFrame

open Lemmata.FockCircuits.FiniteIdentity (Index)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)

/-- The source, output and input occupation-mask ports. -/
abbrev Masks (L : ℕ) := Fin L ⊕ Fin L ⊕ Fin L
/-- The deletion bit and two binary guesses for one derivative row. -/
abbrev Fields (L : ℕ) := Unit ⊕ Fin (Padded.width L) ⊕ Fin (Padded.width L)
/-- The complete fixed-width signed witness. -/
abbrev Witnesses (L : ℕ) := Fin L × Fields L
/-- All free wires of the field-word verifier. -/
abbrev Inputs (L : ℕ) := Masks L ⊕ Witnesses L

/-- All source, requested-output and initial-input occupation bits, followed by the packets. -/
def pack {L : ℕ} (A I J : Finset ℕ) (x : Witnesses L → Bool) : Inputs L → Bool :=
  Sum.elim (Sum.elim (fun i => decide (i.val ∈ A))
    (Sum.elim (fun i => decide (i.val ∈ I)) (fun i => decide (i.val ∈ J)))) x

/-- Address of the creation/deletion selector. -/
def delPort {L : ℕ} (m : Fin L) : Inputs L := .inr (m,.inl ())
/-- Address of a bit of the guessed mode. -/
def modePort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inl i))
/-- Address of a bit of the guessed multiplicity. -/
def weightPort {L : ℕ} (m : Fin L) (i : Fin (Padded.width L)) : Inputs L := .inr (m,.inr (.inr i))

/-- Decode the Boolean fields of a packet into finite binary numbers. -/
def packet {L : ℕ} (x : Witnesses L → Bool) (m : Fin L) : Padded.Packet L :=
  (x (m, .inl ()), Lookup.number _ (fun i => x (m,.inr (.inl i))),
    Lookup.number _ (fun i => x (m,.inr (.inr i))))

/-- Each bit assignment encodes one packet tuple and each packet tuple has one encoding. -/
def packetEquiv (L : ℕ) : (Witnesses L → Bool) ≃ (Fin L → Padded.Packet L) where
  toFun := packet
  invFun p a := a.2.elim (fun _ => (p a.1).1)
    (Sum.elim ((Lookup.number _).symm (p a.1).2.1) ((Lookup.number _).symm (p a.1).2.2))
  left_inv x := by
    funext ⟨m,f⟩
    rcases f with u | k | k
    · cases u; rfl
    · simp [packet]
    · simp [packet]
  right_inv p := by funext m; simp [packet]

/-- Boolean equality test for the mode code and a fixed natural value. -/
def isMode {L : ℕ} (m : Fin L) (k : ℕ) : Expr (Inputs L) :=
  .and (Lookup.less _ (modePort m) (k+1)) (.not (Lookup.less _ (modePort m) k))

theorem isMode_eval {L : ℕ} (m : Fin L) (k : ℕ) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (isMode m k).eval (pack A I J x) = decide ((packet x m).2.1.val = k) := by
  rw [isMode, Expr.eval, Expr.eval, Lookup.less_eval, Lookup.less_eval]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  dsimp [packet, modePort, pack, Function.comp_def]
  omega

theorem isMode_size {L : ℕ} (m : Fin L) (k : ℕ) :
    (isMode m k).size ≤ 6 * Padded.width L + 4 := by
  simp only [isMode, Expr.size]
  have := Lookup.less_size _ (modePort m) (k+1)
  have := Lookup.less_size _ (modePort m) k
  omega

/-- Propagate all ports while erasing the chosen mode from the active endpoint. -/
def afterExpr {L : ℕ} (m : Fin L) : Inputs L → Expr (Inputs L)
  | .inl (.inr (.inl k)) =>
    .and (.input (.inl (.inr (.inl k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.not (.input (delPort m))) (isMode m k))))
  | .inl (.inr (.inr k)) =>
    .and (.input (.inl (.inr (.inr k)))) (.not (.and (.input (.inl (.inl m)))
      (.and (.input (delPort m)) (isMode m k))))
  | p => .input p

/-- Gate frame updating the live masks for the next derivative. -/
noncomputable def after {L : ℕ} (m : Fin L) : Frame (Inputs L) (Inputs L) :=
  (Frame.initial id).step (afterExpr m)

theorem after_eval {L : ℕ} (m : Fin L) (A I J : Finset ℕ) (x : Witnesses L → Bool) :
    (after m).eval (pack A I J x) =
      let ij := Padded.next (decide (m.val ∈ A)) (packet x m) I J
      pack A ij.1 ij.2 x := by
  funext p
  have h : (Frame.initial (id : Inputs L → Inputs L)).eval (pack A I J x) = pack A I J x := by ext; simp
  rw [after, Frame.step_eval, h]
  rcases p with (k | k | k) | w
  · rfl
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · simp only [afterExpr, Expr.eval, isMode_eval]
    by_cases hm : m.val ∈ A <;> cases hd : x (m,.inl ()) <;>
      simp [Padded.next, hm, hd, pack, packet, delPort, Finset.mem_erase, eq_comm, and_comm]
  · rfl

theorem after_size {L : ℕ} (m : Fin L) :
    (after m).size ≤ Fintype.card (Inputs L) * (6 * Padded.width L + 14) := by
  apply (Frame.step_size_le (Frame.initial id) (afterExpr m) (6 * Padded.width L + 14) ?_).trans (by simp)
  intro p
  rcases p with (k | k | k) | w
  · change 1 ≤ _; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · simp only [afterExpr, Expr.size]; have := isMode_size m k; omega
  · change 1 ≤ _; omega

/-- Sign-selecting circuit outputs. The zero value sets both outputs to false. -/
def flag (z : ℤ) (neg : Bool) : Bool := if neg then decide (z < 0) else decide (0 < z)

end Crossing.Signed.WordFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingThreeJunction

/-!
# Local tables for the split crossing tensor

Each terminal cable copies its external word. The opposite junction reads the opposite
terminals and every bridge. The two split junctions read only their respective terminals
and bridges, and both read the same rank word. Unused rank words contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

open scoped BigOperators Classical
open VPVNP

/-- A fixed labeling of the possible words on one cable. -/
noncomputable def cableLabels (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Fintype.equivFinOfCardEq (by simp)

/-- Extend a rank factor to all words of the minimal integral bit width, assigning zero to
unused words. -/
noncomputable def rankEntry {K : Type*} [Zero K] {r : ℕ} (f : Fin r → K)
    (w : Fin (Nat.clog 2 r) → Bool) : K :=
  if h : (cableLabels _ w).val < r then f ⟨(cableLabels _ w).val, h⟩ else 0

/-- Summing the product of two padded rank factors preserves the original rank contraction. -/
theorem sum_rankEntry_mul {K : Type*} [CommSemiring K] {r : ℕ} (f g : Fin r → K) :
    ∑ w, rankEntry f w * rankEntry g w = ∑ i, f i * g i := by
  classical
  let e := (Fin.castLEEmb (Nat.le_pow_clog (by decide : 1 < 2) r)).trans
    (cableLabels _).symm.toEmbedding
  let t (w : Fin (Nat.clog 2 r) → Bool) := rankEntry f w * rankEntry g w
  change ∑ w, t w = _
  calc
    _ = ∑ w ∈ Finset.univ.map e, t w := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro w _ hw
      have h : ¬ (cableLabels _ w).val < r := by
        intro hin
        apply hw
        apply Finset.mem_map.mpr
        refine ⟨⟨(cableLabels _ w).val, hin⟩, Finset.mem_univ _, ?_⟩
        apply (cableLabels _).injective
        simp [e]
      simp [t, rankEntry, h]
    _ = _ := by
      rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro i _
      simp [t, rankEntry, e, i.isLt]

/-- The index assigned to each terminal or bridge on a side of the crossing. -/
def sideLabels {D p q : ℕ} (x : Fin D → Fin q) (bridge : Fin p → Fin q) :
    (Fin D ⊕ Fin p) → Fin q := Sum.elim x bridge

variable {D p m r : ℕ} (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1)

local notation "N" => junctionNetwork m r negative I moveLeft z hz
local notation "Word" => Fin m → Bool
local notation "RankWord" => Fin (Nat.clog 2 r) → Bool

private abbrev Visible (side : Bool) :=
  ∀ e : {e : (N).Edge // (N).src e = .inr (.inr side) ∨ (N).dst e = .inr (.inr side)},
    Fin ((N).width e.val) → Bool

private def cutWord {side : Bool}
    (a : Visible (m := m) (r := r) negative I moveLeft z hz side) :
    (i : Fin D ⊕ Fin p) → decide (i ∈ I) = side → Word
  | .inl j, hj => a ⟨.inl (j, negative j), Or.inr (by simp [junctionNetwork, hj])⟩
  | .inr j, hj => a ⟨.inr (.inl j), Or.inr (by simp [junctionNetwork, hj])⟩

/-- All local tensors in the three-junction representation. A terminal equality table
forces a unique copy on its cable, and the cut uses zero-padded left and right factors. -/
noncomputable def junctionTables {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) : (N).Tables K
  | .inl port, a, x => if a ⟨.inl port, Or.inl rfl⟩ = x ⟨port, rfl⟩ then 1 else 0
  | .inr (.inl ()), a, _ => opposite (sideLabels
      (fun i => cableLabels _ (a ⟨.inl (i, !negative i), Or.inr (by cases h : negative i <;> simp [junctionNetwork, h])⟩))
      (fun j => cableLabels _ (a ⟨.inr (.inl j), Or.inl rfl⟩)))
  | .inr (.inr true), a, _ => rankEntry (fun k => F.left (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_true i.property))) k)
      (a ⟨.inr (.inr ()), Or.inl rfl⟩)
  | .inr (.inr false), a, _ => rankEntry (fun k => F.right k (fun i => cableLabels _
      (cutWord negative I moveLeft z hz a i.val (decide_eq_false (Finset.mem_compl.mp i.property)))))
      (a ⟨.inr (.inr ()), Or.inr rfl⟩)

private def assembleAssignment (x : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    (N).Assignment
  | .inl t => x t
  | .inr (.inl b) => j b
  | .inr (.inr ()) => k

private def junctionAssignmentEquiv :
    (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord) ≃ (N).Assignment where
  toFun a := assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2
  invFun a := (fun i => a (.inl i), fun b => a (.inr (.inl b)), a (.inr (.inr ())))
  left_inv _ := rfl
  right_inv a := by funext e; rcases e with t | ⟨b | ⟨⟩⟩ <;> rfl

private theorem cutWord_assemble {side : Bool} (x : (Fin D × Bool) → Word) (j : Fin p → Word)
    (k : RankWord) (i : Fin D ⊕ Fin p) (hi : decide (i ∈ I) = side) :
    cutWord negative I moveLeft z hz
      (fun e => assembleAssignment negative I moveLeft z hz x j k e.val) i hi =
      Sum.elim (fun t => x (t, negative t)) j i := by
  cases i <;> rfl

/-- Decode the selected terminals and a bridge assignment into the party labels of a side. -/
noncomputable def junctionLabels (m : ℕ) (negative : Fin D → Bool) (x : Ports (fun _ : Fin D × Bool => m))
    (j : Fin p → Fin (2 ^ m)) : (Fin D ⊕ Fin p) → Fin (2 ^ m) :=
  sideLabels (fun i => cableLabels m (x (i, negative i))) j

set_option backward.isDefEq.respectTransparency false in
private theorem assignment_product {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K)
    (x x' : (Fin D × Bool) → Word) (j : Fin p → Word) (k : RankWord) :
    ∏ v : (N).Site, (N).read (junctionTables negative I moveLeft z hz F opposite)
      (assembleAssignment negative I moveLeft z hz x' j k) x v =
      (if x' = x then 1 else 0) * (opposite (junctionLabels m (fun i => !negative i) x' (fun b => cableLabels m (j b))) *
        (rankEntry (fun a => F.left (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val) a) k *
         rankEntry (fun a => F.right a (fun i => junctionLabels m negative x' (fun b => cableLabels m (j b)) i.val)) k)) := by
  classical
  change (∏ v : (Fin D × Bool) ⊕ (Unit ⊕ Bool), (N).read _ _ x v) = _
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type, Fintype.prod_bool]
  have hcut (i : Fin D ⊕ Fin p) : cableLabels m (Sum.elim (fun t => x' (t, negative t)) j i) =
      junctionLabels m negative x' (fun b => cableLabels m (j b)) i := by cases i <;> rfl
  simp only [Network.read, junctionTables, Fintype.prod_unique]
  simp_rw [cutWord_assemble, hcut]
  have hterm : (∏ t : Fin D × Bool, (if x' t = x t then (1 : K) else 0)) =
      (if x' = x then 1 else 0) := by
    rw [Fintype.prod_boole]
    congr 1
    exact propext funext_iff.symm
  rw [← hterm]
  congr 1
  apply Finset.prod_congr rfl
  intro t _
  by_cases ht : x' t = x t <;> simp [assembleAssignment, ht]

set_option backward.isDefEq.respectTransparency false in
/-- Contracting the three junctions first sums over the shared rank label and then
sums over all bridges. Each valid terminal assignment contributes exactly once. -/
theorem junctionNetwork_value {K : Type*} [Field K]
    (F : CutFactors I (Fin r) (Fin (2 ^ m)) K)
    (opposite : ((Fin D ⊕ Fin p) → Fin (2 ^ m)) → K) (x : Ports (fun _ : Fin D × Bool => m)) :
    (N).value (junctionTables negative I moveLeft z hz F opposite) x =
      ∑ j, opposite (junctionLabels m (fun i => !negative i) x j) *
        F.matrix (fun i => junctionLabels m negative x j i.val)
          (fun i => junctionLabels m negative x j i.val) := by
  classical
  unfold Network.value
  rw [← (junctionAssignmentEquiv (m := m) (r := r) negative I moveLeft z hz).sum_comp]
  change (∑ a : (((Fin D × Bool) → Word) × (Fin p → Word) × RankWord), ∏ v : (N).Site, (N).read _ (assembleAssignment negative I moveLeft z hz a.1 a.2.1 a.2.2) x v) = _
  simp only [Fintype.sum_prod_type, assignment_product,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [← Finset.mul_sum, sum_rankEntry_mul]
  let e := Equiv.piCongrRight (fun _ : Fin p => cableLabels m)
  exact e.sum_comp (fun j => opposite (junctionLabels m (fun i => !negative i) x j) *
    F.matrix (fun i => junctionLabels m negative x j i.val) (fun i => junctionLabels m negative x j i.val))

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingJunctionCost

/-!
# Cost of a realized crossing network

The layout sum of Section 4.4 agrees with the edge-by-edge cost of the
network that implements its two cut factors and the opposite side tensor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p : ℕ}

private noncomputable def edgeCost {P : Type*} {bits : P → ℕ}
    (N : Network D P bits) (e : N.Edge) : ℝ :=
  N.width e * dist (N.position (N.src e)) (N.position (N.dst e))

private theorem antipode_costs (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (i : Fin D) :
    (∑ sign : Bool, edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inl (i,sign))) =
      m * (dist (-crossingTerminal negative i) 0 +
        if i ∈ (if moveLeft then I else Iᶜ).toLeft then dist (crossingTerminal negative i) z
        else dist (crossingTerminal negative i) 0) := by
  rw [Fintype.sum_bool]
  by_cases hi : Sum.inl i ∈ I <;> cases hn : negative i <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, antipodalPosition, crossingTerminal, hi, hn] <;> ring

private theorem bridge_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) (j : Fin p) :
    edgeCost (junctionNetwork m R negative I moveLeft z hz) (.inr (.inl j)) =
      if j ∈ (if moveLeft then I else Iᶜ).toRight then m * dist z 0 else 0 := by
  by_cases hj : Sum.inr j ∈ I <;> cases moveLeft <;>
    simp [edgeCost, junctionNetwork, hj, dist_comm]

private theorem split_sum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (f g : ι → ℝ) :
    (∑ i, if i ∈ S then f i else g i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, g i := by
  rw [Finset.sum_ite, Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sdiff_eq_filter]
  rfl

/-- The three-junction network charges exactly the physical layout cost, including
all rank bits, for either direction of displacement. -/
theorem junctionNetwork_cost (m R : ℕ) (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1) :
    (junctionNetwork m R negative I moveLeft z hz).cost =
      layoutCost negative (if moveLeft then I else Iᶜ) z m (Nat.clog 2 R) := by
  let N := junctionNetwork m R negative I moveLeft z hz
  let S := if moveLeft then I else Iᶜ
  let f (e : (Fin D × Bool) ⊕ (Fin p ⊕ Unit)) := edgeCost N e
  change (∑ e, f e) = layoutCost negative S z _ _
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_sum_type, Fintype.sum_unique (f := fun a : Unit ↦ f (.inr (.inr a)))]
  simp_rw [show ∀ i, (∑ sign : Bool, f (.inl (i,sign))) = _ from
    antipode_costs m R negative I moveLeft z hz]
  simp_rw [show ∀ j, f (.inr (.inl j)) = _ from bridge_cost m R negative I moveLeft z hz]
  have hr : f (.inr (.inr ())) = Nat.clog 2 R * dist z 0 := by
    cases moveLeft <;> simp [f, edgeCost, N, junctionNetwork, dist_comm]
  rw [hr, ← Finset.mul_sum, Finset.sum_add_distrib, split_sum, Finset.sum_ite_mem, Finset.univ_inter]
  unfold layoutCost
  simp only [← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  dsimp only [S]
  ring

/-- A balanced cut yields a concrete network with the prescribed antipodal ports
and cost at most `2Dm − 0.002m`. The original cut stays fixed and only its moved
factor changes. -/
theorem exists_junctionNetwork_saving (negative : Fin D → Bool) (I : Finset (Fin D ⊕ Fin p))
    {m R : ℕ} (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlo : D + p ≤ 3 * I.card) (hhi : 3 * I.card ≤ 2 * (D + p))
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (R : ℝ) ≤ (2 : ℝ) ^ (1 / 50 * m * Real.sqrt D)) :
    ∃ (moveLeft : Bool) (z : EuclideanSpace ℝ (Fin D)) (hz : ‖z‖ ≤ 1),
      (junctionNetwork m R negative I moveLeft z hz).cost ≤ 2 * D * m - m/500 := by
  obtain ⟨S, hs, z, hz, hcost⟩ := balanced_layout_saving negative I hD hp hlo hhi hlarge hrank
  rcases hs with rfl | rfl
  · exact ⟨true, z, hz, (junctionNetwork_cost m R negative S true z hz).le.trans hcost⟩
  · exact ⟨false, z, hz, (junctionNetwork_cost m R negative I false z hz).le.trans hcost⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ModelHomogenize

/-! # Homogenization of shared arithmetic circuits

For every original gate the new program retains its components of degrees zero through
`d`. The multiplication step uses one convolution for each of those degrees.
-/

namespace OAI
namespace Computability
namespace BorderVNP

open VPVNP MvPolynomial

variable {R σ : Type*} [CommRing R] {n m : ℕ}

namespace Homogenize

private theorem operand (p : Program R σ n) (q : Program R σ m) (d : ℕ)
    (h : ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)))
    (a : Ref R σ n) (i : ℕ) (hi : i ≤ d) :
    HasWire q (homogeneousComponent i (a.read C X (p.run C X))) := by
  cases a with
  | gate j => exact h j i hi
  | var x =>
    change HasWire q (homogeneousComponent i (X x))
    rw [homogeneousComponent_of_mem (isHomogeneous_X R x)]
    split
    · exact hasWire_var q x
    · simpa using hasWire_const q 0
  | const a =>
    change HasWire q (homogeneousComponent i (C a))
    rw [homogeneousComponent_of_mem (isHomogeneous_C σ a)]
    split
    · exact hasWire_const q a
    · simpa using hasWire_const q 0

/-- Append a gate component by reading already available components of the two operands. -/
theorem append_component (p : Program R σ n) (op : BinOp) (k : ℕ)
    {a b : MvPolynomial σ R}
    (ha : ∀ i ≤ k, HasWire p (homogeneousComponent i a))
    (hb : ∀ i ≤ k, HasWire p (homogeneousComponent i b)) :
    ∃ l ≤ n + 2*(k+1), ∃ q : Program R σ l,
      Preserves p q ∧ HasWire q (homogeneousComponent k (op.apply a b)) := by
  cases op with
  | mul => exact append_product_component p k ha hb
  | add =>
    obtain ⟨q, hq, h⟩ := append_binary p .add (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩
  | sub =>
    obtain ⟨q, hq, h⟩ := append_binary p .sub (ha k le_rfl) (hb k le_rfl)
    exact ⟨n+1, by omega, q, hq, by simpa [BinOp.apply] using h⟩

/-- Each gate of a shared program has all its components through degree `d` available in
a single program of size at most `2*(d+1)^2` times the original size. -/
theorem program_components (p : Program R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ q : Program R σ m,
      ∀ j i, i ≤ d → HasWire q (homogeneousComponent i (p.run C X j)) := by
  induction p with
  | nil => exact ⟨0, by simp, .nil, fun j => j.elim0⟩
  | @snoc n p op a b ih =>
    obtain ⟨m, hm, q, h⟩ := ih
    let x := a.read C X (p.run C X)
    let y := b.read C X (p.run C X)
    obtain ⟨m', hm', q', hqq', hnew⟩ :=
      extend_fin q (d+1) (2*(d+1)) (fun i => homogeneousComponent i (op.apply x y)) (by
        intro l r hqr i hi
        obtain ⟨l', hl', r', hrr', hr'⟩ := append_component r op i (a := x) (b := y)
          (fun j hj => hqr _ (operand p q d h a j (by omega)))
          (fun j hj => hqr _ (operand p q d h b j (by omega)))
        exact ⟨l', by omega, r', hrr', hr'⟩)
    refine ⟨m', ?_, q', ?_⟩
    · calc
        m' ≤ m + (d+1) * (2*(d+1)) := hm'
        _ ≤ 2*(d+1)^2*n + (d+1)*(2*(d+1)) := Nat.add_le_add_right hm _
        _ = 2*(d+1)^2*(n+1) := by ring
    · intro j
      refine Fin.lastCases ?_ (fun t => ?_) j
      · intro i hi
        simpa only [Program.run, Fin.lastCases_last, x, y] using hnew i (by omega)
      · intro i hi
        simpa only [Program.run, Fin.lastCases_castSucc] using hqq' _ (h t i hi)

/-- Components of the designated output are available at the same bound as those of
the internal wires, including outputs directly selecting a scalar or variable. -/
theorem circuit_component (c : Circuit R σ n) (d : ℕ) :
    ∃ m ≤ 2 * (d+1)^2 * n, ∃ b : Circuit R σ m,
      b.polynomial = homogeneousComponent d c.polynomial := by
  obtain ⟨m, hm, q, h⟩ := program_components c.program d
  obtain ⟨r, hr⟩ := operand c.program q d h c.output d le_rfl
  exact ⟨m, hm, ⟨q, r⟩, hr⟩

end Homogenize

/-- Taking one homogeneous component of a formal polynomial costs at most a quadratic
factor in its degree. Gate sharing and arbitrary scalar inputs are preserved. -/
theorem circuitSize_homogeneousComponent_le (d : ℕ) (p : MvPolynomial σ R) :
    circuitSize (homogeneousComponent d p) ≤ 2 * (d+1)^2 * circuitSize p := by
  obtain ⟨c, hc⟩ := circuitSize_spec p
  obtain ⟨m, hm, b, hb⟩ := Homogenize.circuit_component c d
  exact circuitSize_le_iff.mpr ⟨m, hm, b, hb.trans (congrArg _ hc)⟩

end BorderVNP
end Computability
end OAI

end
