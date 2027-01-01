module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0069
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.VPVNP.PolynomialBounds
public import OAI.Computability.BorderVNP.PlaneProof.S0033
public import OAI.Computability.BorderVNP.PlaneProof.S0060
public import OAI.Computability.BorderVNP.PlaneProof.S0073
public import OAI.Computability.BorderVNP.PlaneProof.S0075
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0074
public import OAI.Computability.BorderVNP.PlaneProof.S0043

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionBudget

/-! # Uniform sizes of the Boolean blocks in an iterated crossing

One envelope bounds the word lengths, cutoffs, and both resources of every
local signed checker. The resulting gate bounds are independent of the
orientations and of the chosen side.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Common bound on the scalar resource of any stage, expressed in the alphabet size. -/
def checkerCap (q : ℕ) : ℕ := (q+2)^420

/-- An envelope for all blocks before combining their Boolean outputs. -/
def blockCap (B : ℕ) : ℕ := 256*(B+1)^5

/-- The polynomial for local resource bounds has absolute degree and coefficient. -/
theorem checkerCap_polynomial : VPVNP.PolynomiallyBounded checkerCap :=
  (VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 420

/-- The local resource envelope is closed under the shared word and state checks. -/
theorem blockCap_polynomial : VPVNP.PolynomiallyBounded blockCap :=
  (VPVNP.PolynomiallyBounded.const 256).mul (VPVNP.PolynomiallyBounded.succ.pow 5)

set_option exponentiation.threshold 512 in
private theorem square_le_cap (q : ℕ) : (q+2)^2 ≤ checkerCap q :=
  @Nat.pow_le_pow_right (q+2) (Nat.zero_lt_succ _) 2 420 (by decide)

/-- All the parameters used in the fusion blocks, in the case of the paper's
polynomial local checkers. -/
theorem checkerCap_dimensions {m d p : ℕ} (hd : d ≤ m) (hp : p ≤ 2^m)
    (hH : 2*leastEnergy m ≤ 2^m) :
    let q := 2^m; let B := checkerCap q
    d ≤ B ∧ p ≤ B ∧ m ≤ B ∧ q ≤ B ∧ 2*leastEnergy m ≤ B ∧
    Nat.clog 2 (2*leastEnergy m) ≤ B ∧ d*leastEnergy m ≤ B := by
  let q := 2^m
  have hm : m ≤ q := Nat.lt_two_pow_self.le
  have hq : q ≤ checkerCap q := by
    refine (Nat.le_add_right q 2).trans ?_
    simpa only [checkerCap, pow_one] using Nat.pow_le_pow_right
      (show 0 < q+2 by omega) (by decide : 1≤420)
  have hlog : Nat.clog 2 (2*leastEnergy m) ≤ 2*leastEnergy m :=
    Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  refine ⟨(hd.trans hm).trans hq, hp.trans hq, hm.trans hq, hq, hH.trans hq,
    hlog.trans (hH.trans hq), ?_⟩
  calc
    _ ≤ q*q := Nat.mul_le_mul (hd.trans hm) (by omega)
    _ ≤ (q+2)^2 := by rw [pow_two]; gcongr <;> omega
    _ ≤ checkerCap q := square_le_cap q

/-- Count the physical input bits, including one shared mask per stage boundary. -/
theorem raw_card_le (f : Checkers w left b) (B : ℕ) (hd : d ≤ B) (hm : m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hg : ∀ i, (f i).guesses ≤ B) : Fintype.card (Raw f) ≤ blockCap B := by
  have hstates : ∑ i : Fin (d+1), i.val*leastEnergy m ≤ (d+1)*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ =>
      (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE))
    simp
  have hgs : ∑ i : Fin d, (f i).guesses ≤ d*B := by
    apply le_trans (Finset.sum_le_sum (g := fun _ => B) (fun i _ => hg i))
    simp
  simp only [Raw, Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin]
  calc
    _ ≤ d*m + (d*Nat.clog 2 (2*leastEnergy m) + ((d+1)*B + d*B)) := by gcongr
    _ ≤ B*B + (B*B + ((B+1)*B + B*B)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one local checker after reading the shared query bits. -/
theorem stage_size_le (f : Checkers w left b) (i : Fin d) (B : ℕ)
    (hq : 2^m ≤ B) (hm : m ≤ B) (hH : 2*leastEnergy m ≤ B)
    (hlog : Nat.clog 2 (2*leastEnergy m) ≤ B) (hE : d*leastEnergy m ≤ B)
    (hs : (f i).frame.size ≤ B) (hg : (f i).guesses ≤ B) :
    (stageFrame f i).size ≤ blockCap B := by
  have h₁ : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ i.isLt.le).trans hE
  have h₂ : i.val*leastEnergy m + leastEnergy m ≤ B := by
    rw [← Nat.succ_mul]
    exact (Nat.mul_le_mul_right _ i.isLt).trans hE
  calc
    _ ≤ _ := stageFrame_size f i
    _ ≤ B+(B+B+B+B+B)*(3*(B+B)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for one mask validity check. -/
theorem state_size_le (f : Checkers w left b) (i : Fin (d+1)) (B : ℕ)
    (hE : d*leastEnergy m ≤ B) : (stateFrame f i).size ≤ blockCap B := by
  have hi : i.val*leastEnergy m ≤ B :=
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ i.isLt)).trans hE
  rw [stateFrame_size]
  calc
    _ ≤ _ := StateIndex.validFrame_size _
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Gate bound for the final ranking and all terminal and bridge one-hot flags. -/
theorem flags_size_le {M E p : ℕ} (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)
    (B : ℕ) (hd : d ≤ B) (hp : p ≤ B) (hm : m ≤ B) (hq : 2^m ≤ B)
    (hM : M ≤ B) (hlog : Nat.clog 2 M ≤ B) (hE : E ≤ B) :
    (FusionFlags.frame addr).size ≤ blockCap B := by
  calc
    _ ≤ _ := FusionFlags.frame_size addr
    _ ≤ (B+(2*B+1)*(B+2))*(1+B*(4*B+17)) +
      ((B+B)*B+B*B) + ((B+B)*B+1)*(B*3+2+B*(B*(B*3+3)+3)+2) := by gcongr
    _ ≤ blockCap B := by unfold blockCap; ring_nf; omega

/-- Resource allowance for the complete gate frame, including its final acceptance
and output-selection layer. -/
def fullCap (B : ℕ) : ℕ := 1024*(B+2)^7

/-- Source length at which the signed universal family has room for the weighted
Boolean transcript of any crossing orientation. -/
def sourceCap (q : ℕ) : ℕ := 100000000000 * (fullCap (checkerCap q) + 1)^6

/-- The orientation-independent source length is an absolute polynomial in the alphabet size. -/
theorem sourceCap_polynomial : VPVNP.PolynomiallyBounded sourceCap := by
  have h : VPVNP.PolynomiallyBounded fullCap :=
    (VPVNP.PolynomiallyBounded.const 1024).mul ((VPVNP.PolynomiallyBounded.id.add (.const 2)).pow 7)
  exact (VPVNP.PolynomiallyBounded.const 100000000000).mul
    (((h.comp checkerCap_polynomial).add (.const 1)).pow 6)

/-- The gate allowance for one block fits the complete-frame allowance. -/
theorem blockCap_le_fullCap (B : ℕ) : blockCap B ≤ fullCap B := by
  unfold blockCap fullCap
  ring_nf
  omega

/-- The output slots consist of the signed flags and the external one-hot bits. -/
theorem output_count_le_fullCap {B d p q : ℕ} (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B) :
    d+(d+p)*q ≤ fullCap B := by
  calc
    _ ≤ B+(B+B)*B := by gcongr
    _ ≤ _ := by unfold fullCap; ring_nf; omega

/-- Sum the actual stage lists and include the cost of the final layer that reads
the shared status and output wires. -/
theorem total_size_le_fullCap {B d p q flags size : ℕ} (stage : Fin d → ℕ)
    (state : Fin (d+1) → ℕ) (hd : d ≤ B) (hp : p ≤ B) (hq : q ≤ B)
    (hf : flags ≤ blockCap B) (hg : ∀ i, stage i ≤ blockCap B)
    (hs : ∀ i, state i ≤ blockCap B)
    (hall : size ≤ flags + (1 + ∑ i, stage i) + (1 + ∑ i, state i) +
      (1+d+(d+p)*q) * (30*(d+2))) : size ≤ fullCap B := by
  have hstage : ∑ i, stage i ≤ d*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hg i)
  have hstate : ∑ i, state i ≤ (d+1)*blockCap B := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (g := fun _ => blockCap B) (fun i _ => hs i)
  refine hall.trans ?_
  calc
    _ ≤ blockCap B + (1 + d*blockCap B) + (1 + (d+1)*blockCap B) +
      (1+d+(d+p)*q) * (30*(d+2)) := by gcongr
    _ ≤ blockCap B + (1 + B*blockCap B) + (1 + (B+1)*blockCap B) +
      (1+B+(B+B)*B) * (30*(B+2)) := by gcongr
    _ ≤ fullCap B := by unfold blockCap fullCap; ring_nf; omega

/-- The three resource premises of the weighted-frame projection, uniformly over
the crossing's orientation and side. The input is the physical shared-bit layout. -/
theorem side_resources {p size : ℕ} (f : Checkers w left b)
    (addr : CutBit d (2*leastEnergy m) (stateCountAt (d*leastEnergy m)) ↪ Fin p × Fin m)
    (hd : d ≤ m) (hp : p ≤ 2^m) (hH : 2*leastEnergy m ≤ 2^m)
    (locals : ∀ i, (f i).guesses ≤ checkerCap (2^m) ∧ (f i).frame.size ≤ checkerCap (2^m))
    (hall : size ≤ (FusionFlags.frame addr).size +
      (1 + ∑ i, (stageFrame f i).size) + (1 + ∑ i, (stateFrame f i).size) +
      (1+d+(d+p)*2^m) * (30*(d+2))) :
    let B := fullCap (checkerCap (2^m))
    Fintype.card (Raw f) ≤ B ∧ d+(d+p)*2^m ≤ B ∧ size ≤ B := by
  obtain ⟨hd', hp', hm', hq', hH', hlog, hE⟩ := checkerCap_dimensions hd hp hH
  refine ⟨(raw_card_le f _ hd' hm' hlog hE (fun i => (locals i).1)).trans
    (blockCap_le_fullCap _), output_count_le_fullCap hd' hp' hq', ?_⟩
  apply total_size_le_fullCap _ _ hd' hp' hq' _ _ _ hall
  · exact flags_size_le addr _ hd' hp' hm' hq' hH' hlog hE
  · exact fun i => stage_size_le f i _ hq' hm' hH' hlog hE (locals i).2 (locals i).1
  · exact fun i => state_size_le f i _ hE

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFromApproximation

/-!
# From an exceptional border approximation to a fixed shortening

All wire-width, dimension, group and rank estimates hold simultaneously from
one absolute length threshold. At any such length where the fused signed
programs are projections of the universal polynomial, a circuit meeting
(4.2) supplies a fixed paid antipodal identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing
universe u

open Filter MvPolynomial VPVNP

/-- The two-padded-port encoding of the side programs, specialized by honest
variable-or-scalar projections of the signed universal source. -/
def HasBinarySideProjections (K : Type*) [Field K] (n m D : ℕ) : Prop :=
  let p := bridgePorts m D + 2
  ∃ (w : WireStates (leastEnergy m) (2^m))
      (addr : CutBit D (2*leastEnergy m) (stateCountAt (D*leastEnergy m)) ↪ Fin p × Fin m),
    ∀ o : Fin D → Bool, ∃ φ : Projection K (Fin n × Bool) ((Fin D ⊕ Fin p) × Fin (2^m)),
      φ.hom (map (Int.castRingHom K) (Pstar n)) = sidePolynomial (fieldSide K (binarySide w addr) true o)

private theorem alphabet_le_source {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {n : ℕ} (hn : 0 < n) :
    2 ^ width c n ≤ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hl := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn'
  have hm : (width c n : ℝ) ≤ Real.logb 2 n :=
    (Nat.floor_le (mul_nonneg hc.le hl)).trans (mul_le_of_le_one_left hl hc1)
  have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hm
  rw [Real.rpow_natCast, Real.rpow_logb (by norm_num) (by norm_num) (by exact_mod_cast hn)] at hp
  exact_mod_cast hp

private theorem group_count_le_alphabet {D p m : ℕ} (hD : 441 ≤ D) (hdm : D ≤ m)
    (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D) : D + p ≤ 2^m := by
  have hr : 21 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast hD)
  have hpr : (p : ℝ) ≤ D := by
    nlinarith only [hp, mul_le_mul_of_nonneg_right hr (Real.sqrt_nonneg (D:ℝ)),
      Real.mul_self_sqrt (Nat.cast_nonneg D), Real.sqrt_nonneg (D:ℝ)]
  have hpd : p ≤ D := by exact_mod_cast hpr
  have hm : 2 * m ≤ 2^m := by
    cases m with
    | zero => norm_num
    | succ k => rw [pow_succ]; have h := Nat.lt_two_pow_self (n := k); omega
  omega

/-- Numerical estimates needed for the placement, valid at every sufficiently large
input length and with the same bounds for all orientations and scalar fields. -/
theorem eventual_layout_dimensions {c₀ c₁ : ℝ} (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      let p := bridgePorts m D + 2
      0 < m ∧ 441 ≤ D ∧ D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D ∧
        100 ≤ (m : ℝ) * Real.sqrt D ∧ D + p ≤ n ∧ 2^m ≤ n := by
  have hm := tendsto_width h₁
  have hroot := Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hd : Tendsto (directions c₀) atTop atTop :=
    tendsto_nat_floor_atTop.comp (hroot.const_mul_atTop h₀)
  filter_upwards [hm.eventually (binary_bridge_eventual h₀),
    (hd.comp hm).eventually_ge_atTop 441, hm.eventually_ge_atTop 100,
    eventually_gt_atTop (0 : ℕ)] with n hcap hD hm' hn
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  change D ≤ m ∧ (p : ℝ) ≤ 21/20 * Real.sqrt D at hcap
  change 441 ≤ D at hD
  change 100 ≤ m at hm'
  have hq := alphabet_le_source h₁ hc₁ hn
  refine ⟨by omega, hD, hcap.1, hcap.2, ?_, (group_count_le_alphabet hD hcap.1 hcap.2).trans hq, hq⟩
  have hrootD : 1 ≤ Real.sqrt D := Real.le_sqrt_of_sq_le (by norm_num; exact_mod_cast (show 1 ≤ D by omega))
  exact (show (100:ℝ) ≤ m by exact_mod_cast hm').trans (le_mul_of_one_le_right (Nat.cast_nonneg m) hrootD)

/-- Applying degree-component approximation, (4.3), the actual rank-bounded networks
and their selector charge at the same length. In particular, all three parameters
`m,D,t` of the resulting fixed shortening are positive and `D≥2`. -/
theorem eventually_paidIdentity_of_small_approximation {c₀ c₁ : ℝ}
    (h₀ : 0 < c₀) (h₁ : 0 < c₁) (hc₁ : c₁ ≤ 1) (hc₀ : 6 * c₀ ^ 2 < 1/500) :
    ∀ᶠ n : ℕ in atTop, let m := width c₁ n
      let D := directions c₀ m
      ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
        (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
        geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
        2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m)) := by
  filter_upwards [eventual_layout_dimensions h₀ h₁ hc₁, eventually_splitWidth_le h₀ h₁] with n hg hr
  let m := width c₁ n
  let D := directions c₀ m
  let p := bridgePorts m D + 2
  obtain ⟨hm, hD, _, hp, hlarge, hℓ, hq⟩ := hg
  change 441 ≤ D at hD
  change (p : ℝ) ≤ 21/20 * Real.sqrt D at hp
  change ∀ (K : Type u) [Field K], HasBinarySideProjections K n m D → ∀ s : ℕ,
    (s : ℝ) ≤ (2 : ℝ) ^ (1/100 * (m * Real.sqrt D)) →
    geometricApprox n s (map (Int.castRingHom K) (Pstar n)) →
    2 ≤ D ∧ ∃ t : ℕ, 0 < t*m ∧ Nonempty (PaidIdentity K D (t*m))
  intro K _ hprojection s hs happrox
  obtain ⟨w, addr, hproj⟩ := hprojection
  let r := splitWidth n (D+p) (2^m) s
  have hR : (r : ℝ) ≤ (2:ℝ)^(1/50 * m * Real.sqrt D) := by
    have h := hr (D+p) (2^m) s hℓ hq (show (s : ℝ) ≤ (2:ℝ)^((m * Real.sqrt D)/100) by
      convert hs using 2; ring)
    convert h using 2; ring
  have hA (o : Fin D → Bool) : fieldSide K (binarySide w addr) true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin p) (Fin (2^m)) K r) := by
    obtain ⟨φ, hφ⟩ := hproj o
    have hcard : 3 ≤ Fintype.card (Fin D ⊕ Fin p) := by
      simp only [Fintype.card_sum, Fintype.card_fin]
      omega
    simpa only [r, Fintype.card_sum, Fintype.card_fin] using
      Pstar_projection_balancedCutSums _ φ hφ hcard happrox
  have hdir : (D : ℝ) ≤ c₀ * Real.sqrt m :=
    Nat.floor_le (mul_nonneg h₀.le (Real.sqrt_nonneg _))
  obtain ⟨t, ht, he⟩ := paidIdentity_of_binary_sides hm w addr hD hp hlarge hR hA hc₀ hdir
  exact ⟨by omega, t, Nat.mul_pos ht hm, he⟩

end Crossing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISARegisterFrame

/-! # Register preservation across structured native RAM executions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- A fixed assembly fragment never assigns to this register on either branch or inside a loop. -/
def Code.keeps (k : Reg) : Code → Bool
  | .constant d _ | .publicWord d _ | .copy d _ | .binary _ d _ _ | .load d _ => decide (k ≠ d)
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.keeps k && b.keeps k
  | .whileLt _ _ a => a.keeps k
  | _ => true

private theorem atom_keep {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s t : Bank w} {bs : List Bool} {vs : List (Word w)} {z : TeamRAM.Sign}
    {k : Reg} (keep : c.keeps k = true) (ok : (c.atom pub macros s).advance bs vs = some (t,z)) :
    t k = s k := by
  cases c <;> simp only [Code.keeps, decide_eq_true_eq] at keep <;> simp only [Code.atom] at ok
  case binary op d x y =>
    split at ok
    · simp [TeamRAM.Instr.advance] at ok
    · cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
      exact ok.1 ▸ Function.update_of_ne keep ..
  case load d a =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons v vs => cases vs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact ok.1 ▸ Function.update_of_ne keep ..
  case store a v =>
    cases vs with
    | nil => cases bs <;> simp [TeamRAM.Instr.advance] at ok
    | cons x xs => cases xs <;> cases bs <;> simp [TeamRAM.Instr.advance] at ok
                   exact congrFun ok.1.symm k
  case call j a l =>
    simp only [TeamRAM.Instr.advance] at ok
    split at ok
    · obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp ok
      exact congrFun (congrArg Prod.fst he).symm k
    · contradiction
  all_goals
    cases bs <;> cases vs <;> simp [TeamRAM.Instr.advance] at ok
  all_goals first | exact congrFun ok.1.symm k | exact ok.1 ▸ Function.update_of_ne keep ..

/-- Every genuine run preserves registers that are never destinations in the assembled code. -/
theorem Runs.keepsReg {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub macros c s m es t mt) {k : Reg}
    (keep : c.keeps k = true) : t k = s k := by
  induction run with
  | atom _ _ advance => exact atom_keep keep advance
  | seq _ _ h₁ h₂ =>
    obtain ⟨h₁',h₂'⟩ := Bool.and_eq_true_iff.mp keep
    exact (h₂ h₂').trans (h₁ h₁')
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨yes,no⟩ := Bool.and_eq_true_iff.mp keep
    apply ih
    split <;> assumption
  | whileDone => rfl
  | whileStep _ _ _ ih₁ ih₂ => exact (ih₂ keep).trans (ih₁ keep)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanFactors

/-! # Integer numerators for conditioned cable and delivery records -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C : Type*} [DecidableEq C] {z : ℕ}

/-- A single endpoint has probability numerator one while free and zero or the full
denominator after its label is pinned. -/
def factor (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) : ℕ :=
  if c ∈ s then if x c = v then z+1 else 0 else 1

/-- The endpoint numerator fits the common one-symbol denominator. -/
theorem factor_le (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    factor s x c v ≤ z+1 := by unfold factor; split_ifs <;> omega

/-- Fixing an unrelated cell leaves this endpoint's probability unchanged. -/
theorem factor_unaffected (s : Finset C) (x : C → Fin (z+1)) (c k : C) (v t : Fin (z+1)) (hk : k ≠ c) :
    factor (insert c s) (Function.update x c v) k t = factor s x k t := by simp [factor,hk]

private theorem one_sdiff (s : Finset C) (c : C) :
    ({c} \ s : Finset C) = if c ∈ s then ∅ else {c} := by
  ext i; by_cases hc : c ∈ s <;> simp [hc] <;> aesop

variable [Fintype C]

/-- The data numerator represents exactly the conditioned one-endpoint probability. -/
theorem factor_datum (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    (factor s x c v : ℝ) = (z+1 : ℝ)*pinnedChance (datum (fun _ : Unit => c) v ()) s x := by
  by_cases hc : c ∈ s <;> by_cases hv : x c = v <;>
    simp [factor,pinnedChance,datum,one_sdiff,hc,hv] <;> field_simp

/-- The two endpoint numerators represent the conditioned joint cable probability
even when the two requested labels coincide. Only the cable's cells must be distinct. -/
theorem factor_cable (s : Finset C) (x : C → Fin (z+1)) (a b : C) (u v : Fin (z+1)) (hne : a ≠ b) :
    (factor s x a u * factor s x b v : ℕ) = (z+1 : ℝ)^2*
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
  have dis : Disjoint (datum (fun _ : Unit => a) u ()).sites (datum (fun _ : Unit => b) v ()).sites := by
    simp [datum,hne]
  have together := pinned_independent (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x dis
  have hit_product (y : C → Fin (z+1)) :
      hit (datum (fun _ : Unit => a) u ()) y * hit (datum (fun _ : Unit => b) v ()) y =
      hit (cable (fun _ : Unit => a) (fun _ => b) u v ()) y := by
    by_cases hu : y a = u <;> by_cases hv : y b = v <;> simp [hit,datum,cable,hne.symm,hu,hv]
  have combined : jointChance (datum (fun _ : Unit => a) u ()) (datum (fun _ : Unit => b) v ()) s x =
      pinnedChance (cable (fun _ : Unit => a) (fun _ => b) u v ()) s x := by
    rw [← expect_pinned_product,← expect_pinned_hit]; simp_rw [hit_product]
  rw [Nat.cast_mul,factor_datum s x a u,factor_datum s x b v,← combined,together]
  ring

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeMeanLoads

/-! # Conditional mean loads, endpoint incidence, and conserved totals -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Balancing Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

/-- Ordered cable bins and single-symbol data-delivery bins. -/
abbrev Bins (z : ℕ) := (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1)

/-- Load functions for the two kinds of bins, on individual cable bits and data bits. -/
def loads (src dst : E → C) (recv : A → C) : Bins z → (C → Fin (z+1)) → ℝ
  | .inl (u,v) => Balancing.load (cable src dst u v)
  | .inr u => Balancing.load (datum recv u)

/-- Uniform target in each bin, before the first cell is pinned. -/
noncomputable def target (E A : Type*) [Fintype E] [Fintype A] (z : ℕ) : Bins z → ℝ
  | .inl _ => Fintype.card E/(z+1 : ℝ)^2
  | .inr _ => Fintype.card A/(z+1 : ℝ)

/-- Width of the cables or deliveries incident to the current cell. -/
def limits (src dst : E → C) (recv : A → C) (c : C) : Bins z → ℝ
  | .inl _ => (univ.filter (fun e => c ∈ ({src e,dst e} : Finset C))).card
  | .inr _ => (univ.filter (fun a => c = recv a)).card

omit [Fintype E] in
/-- A cable between distinct cells contributes precisely to the bin of the ordered pair of
its endpoint labels, also when those labels coincide. -/
theorem cable_hit {L : Type*} [DecidableEq L] (src dst : E → C) (h : ∀ e, src e ≠ dst e)
    (x : C → L) (e : E) (u v : L) :
    hit (cable src dst u v e) x = if (x (src e),x (dst e)) = (u,v) then 1 else 0 := by
  simp [hit,cable,(h e).symm, Prod.ext_iff]

omit [Fintype A] in
/-- A delivery contributes once, in the bin of its receiving cell. -/
theorem datum_hit {L : Type*} [DecidableEq L] (recv : A → C) (x : C → L) (a : A) (u : L) :
    hit (datum recv u a) x = if x (recv a) = u then 1 else 0 := by simp [hit,datum]

private theorem totals (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) :
    (∑ j : Fin (z+1) × Fin (z+1), loads src dst recv (.inl j) x) = Fintype.card E ∧
    (∑ j : Fin (z+1), loads src dst recv (.inr j) x) = Fintype.card A := by
  constructor
  · change (∑ j : Fin (z+1) × Fin (z+1), ∑ e, hit (cable src dst j.1 j.2 e) x) = _
    rw [sum_comm]
    simp [cable_hit src dst h]
  · change (∑ j : Fin (z+1), ∑ a, hit (datum recv j a) x) = _
    rw [sum_comm]
    simp [datum_hit]

private theorem constant_target (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (x : C → Fin (z+1)) : dot (target E A z) (fun j => loads src dst recv j x) =
      (Fintype.card E/(z+1 : ℝ)^2) * Fintype.card E + (Fintype.card A/(z+1 : ℝ))* Fintype.card A := by
  obtain ⟨he, ha⟩ := totals src dst recv h x
  rw [dot,Fintype.sum_sum_type]
  dsimp only [target]
  rw [← mul_sum, ← mul_sum, he, ha]

/-- The scalar product with the uniform target stays constant under every pinning,
because each cable still has one ordered label pair and each datum one receiving label. -/
theorem conserve (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e)
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    dot (target E A z) (mean (loads src dst recv) (insert c s) (Function.update x c v)) =
      dot (target E A z) (mean (loads src dst recv) s x) := by
  have fixed (s : Finset C) (x : C → Fin (z+1)) : dot (target E A z) (mean (loads src dst recv) s x) =
      (Fintype.card E/(z+1 : ℝ)^2)*Fintype.card E+(Fintype.card A/(z+1 : ℝ))*Fintype.card A := by
    unfold dot mean conditioned
    simp_rw [Finset.mul_expect]
    rw [← Finset.expect_sum_comm]
    change (𝔼 y, dot (target E A z) (fun j => loads src dst recv j (fill s x y))) = _
    simp_rw [constant_target src dst recv h]
    exact Fintype.expect_const _
  rw [fixed, fixed]

private theorem prob_bound {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] (p : Pattern C L) (s : Finset C)
    (x : C → L) : 0 ≤ pinnedChance p s x ∧ pinnedChance p s x ≤ 1 := by
  have hz : 1 ≤ (Fintype.card L : ℝ) := by exact_mod_cast (show 1 ≤ Fintype.card L from Fintype.card_pos)
  have hzinv : (Fintype.card L : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz
  unfold pinnedChance
  split
  · exact ⟨by positivity, pow_le_one₀ (by positivity) hzinv⟩
  · norm_num

private theorem mean_count {L : Type*} [Fintype L] [DecidableEq L] [Nonempty L] {I : Type*} [Fintype I]
    (p : I → Pattern C L) (s : Finset C) (x : C → L) :
    conditioned (Balancing.load p) s x = ∑ i, pinnedChance (p i) s x := by
  unfold conditioned Balancing.load
  rw [Finset.expect_sum_comm]; simp_rw [expect_pinned_hit]

private theorem jump_count {I : Type*} [Fintype I] (p : I → Pattern C (Fin (z+1)))
    (s : Finset C) (x : C → Fin (z+1)) (c : C) (v : Fin (z+1)) :
    |conditioned (Balancing.load p) (insert c s) (Function.update x c v) -
      conditioned (Balancing.load p) s x| ≤ (univ.filter fun i => c ∈ (p i).sites).card := by
  classical
  rw [mean_count,mean_count,← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  rw [card_filter, Nat.cast_sum]
  apply sum_le_sum
  intro i _
  by_cases hc : c ∈ (p i).sites
  · simp only [hc,ite_true,Nat.cast_one]
    have h₁ := prob_bound (p i) (insert c s) (Function.update x c v)
    have h₂ := prob_bound (p i) s x
    rw [abs_le]; constructor <;> linarith
  · simp [hc,pinnedChance_unchanged (p i) s x c hc v]

/-- Fixing one cell changes a bin by at most the total incident width. Other cells'
already pinned labels are arbitrary. -/
theorem mean_jump (src dst : E → C) (recv : A → C) (s : Finset C) (x : C → Fin (z+1))
    (c : C) (v : Fin (z+1)) (j : Bins z) :
    |mean (loads src dst recv) (insert c s) (Function.update x c v) j -
      mean (loads src dst recv) s x j| ≤ limits src dst recv c j := by
  cases j with
  | inl j => exact jump_count (cable src dst j.1 j.2) s x c v
  | inr j => simpa [mean, loads, limits, datum] using jump_count (datum recv j) s x c v

/-- With no pinned cells, the mean vector is the uniform target, also for equal-label bins. -/
theorem mean_empty (src dst : E → C) (recv : A → C) (h : ∀ e, src e ≠ dst e) (x : C → Fin (z+1)) :
    mean (loads src dst recv) ∅ x = target E A z := by
  funext j
  cases j with
  | inl p =>
    change conditioned (Balancing.load (cable src dst p.1 p.2)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,cable,target,Finset.card_pair (h _),div_eq_mul_inv,inv_pow]
  | inr u =>
    change conditioned (Balancing.load (datum recv u)) ∅ x = _
    rw [mean_count]
    simp [pinnedChance,datum,target,div_eq_mul_inv]

/-- With every cell pinned the cached mean is exactly the actual bit load. -/
theorem mean_univ (src dst : E → C) (recv : A → C) (x : C → Fin (z+1)) :
    mean (loads src dst recv) univ x = fun j => loads src dst recv j x := by
  funext j
  have hf (y : C → Fin (z+1)) : fill univ x y = x := by funext c; simp [fill]
  simp [mean,conditioned,hf]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupChargeRoom

/-! # Room for group communication at the rounded team scales

Rounding the packet capacity costs at most one block per ordered label pair.
The alphabet absorbs the fixed per-packet expansion and the number of teams,
while the exterior width absorbs the private description and the two possible literal fields.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Filter TeamScales

/-- One processor on one team already supplies half the real exterior scale. -/
theorem eventually_exterior_volume_lower {ξ : ℝ} (hξ : 0 < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R →
      (k : ℝ) ^ (1 - ξ) / 2 ≤ (exterior ξ r k * R : ℕ) := by
  filter_upwards [eventually_rpow_gap hξ 2] with k hk
  rw [Real.rpow_zero, mul_one] at hk
  have hfloor := Nat.lt_floor_add_one ((k : ℝ) ^ (1 - ξ))
  change _ < (width k (1 - ξ) : ℝ) + 1 at hfloor
  intro r R hr hR
  have hwidth : width k (1 - ξ) ≤ exterior ξ r k * R :=
    (Nat.le_mul_of_pos_left _ hr).trans (Nat.le_mul_of_pos_right _ hR)
  exact le_trans (by linarith only [hk, hfloor] : (k : ℝ) ^ (1 - ξ) / 2 ≤ width k (1 - ξ))
    (by exact_mod_cast hwidth)

/-- The sum of the rounded physical capacities is at most five volume budgets. -/
theorem eventually_padded_charge {α ξ : ℝ} (hα : 0 < α) (a bc : ℕ) (hbc : 0 < bc)
    (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ W : ℝ, (k : ℝ) ^ (1 - ξ) / 2 ≤ W →
      let Z := (alphabet α k) ^ a
      ((blocksFor W bc Z * bc * Z ^ 2 : ℕ) : ℝ) ≤ 5 * W := by
  filter_upwards [eventually_labelCount_power hα a 2,
    eventually_rpow_gap hgap (2 * bc), eventually_ge_atTop 1] with k hZ hgapk hk
  intro W hW Z
  have hpos : 0 < (k : ℝ) := by exact_mod_cast hk
  have hd : 0 < alphabet α k := Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hpos _)
  have hZpos : 0 < Z := pow_pos hd a
  have hWpos : 0 ≤ W := (by positivity : 0 ≤ (k : ℝ) ^ (1 - ξ) / 2).trans hW
  have hZ' : (Z : ℝ) ^ 2 ≤ (k : ℝ) ^ (8 * α * a) := by
    have he : 4 * α * a * (2 : ℕ) = 8 * α * a := by push_cast; ring
    rw [he] at hZ
    exact hZ
  have hround : (bc : ℝ) * Z ^ 2 ≤ W := by
    have h := (mul_le_mul_of_nonneg_left hZ' (by positivity : 0 ≤ 2 * (bc : ℝ))).trans hgapk
    linarith only [h, hW]
  have hp := (pairWidth_bounds hWpos hbc hZpos).2
  rw [pairWidth, Nat.mul_comm bc] at hp
  change ((blocksFor W bc Z * bc : ℕ) : ℝ) * Z ^ 2 < _ at hp
  rw [Nat.cast_mul, Nat.cast_pow]
  linarith only [hp, hround]

/-- Uniform thresholds for the coordinate fraction, single-group load, padded
volume and incoming data of a physical team schedule. -/
theorem eventually_group_charge_room {α ξ : ℝ} (hα : 0 < α) (hξ : ξ < α / 3)
    (a bc M : ℕ) (hbc : 0 < bc) (hgap : 8 * α * a < 1 - ξ) :
    ∀ᶠ k : ℕ in atTop, ∀ r R : ℕ, 1 ≤ r → 1 ≤ R → (R : ℝ) ≤ (k : ℝ) ^ (2 * α) →
      let d := alphabet α k
      let W := exterior ξ r k * R
      (a : ℝ) / d ≤ 1 / 10 ^ 6 ∧ 1024 * (10 * (M + 1) + 4) * R ≤ d ∧
        blocksFor W bc (d ^ a) * bc * (d ^ a) ^ 2 ≤ 5 * W ∧
        ∀ width : ℕ, width ≤ 3 * R * r * literal α k → 4096 * width ≤ W := by
  have hext : 0 < 1 - ξ := lt_of_le_of_lt (by positivity) hgap
  let C : ℕ := 1024 * (10 * (M + 1) + 4)
  filter_upwards [eventually_rpow_gap (show 0 < 3 * α by positivity) (10 ^ 6 * (a : ℝ)),
    eventually_rpow_gap (show 2 * α < 3 * α by linarith) C,
    eventually_padded_charge hα a bc hbc hgap, eventually_exterior_volume_lower hext,
    eventually_literals_le hξ 12288, eventually_ge_atTop 1] with k ha hC hpad hW hdata hk
  intro r R hr hR hRmax d W
  have hceil : (k : ℝ) ^ (3 * α) ≤ d := Nat.le_ceil _
  have hd : 0 < (d : ℝ) := (Real.rpow_pos_of_pos (by exact_mod_cast hk) _).trans_le hceil
  rw [Real.rpow_zero, mul_one] at ha
  refine ⟨(div_le_iff₀ hd).mpr (by linarith only [ha, hceil]), ?_, ?_, ?_⟩
  · have h := (mul_le_mul_of_nonneg_left hRmax (Nat.cast_nonneg C)).trans (hC.trans hceil)
    exact_mod_cast h
  · exact_mod_cast hpad W (hW r R hr hR)
  · intro width hwidth
    calc
      4096 * width ≤ 4096 * (3 * R * r * literal α k) := Nat.mul_le_mul_left _ hwidth
      _ = (12288 * r * literal α k) * R := by ring
      _ ≤ W := Nat.mul_le_mul_right R (hdata r)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRetainedFrame

/-! # Sharing the physical pass between the successor directory and retained records

Both consumers read the very same selected motions, measured widths, and
count words. The retained-record emitter may also query any successor row.
The source and the checked geometry are evaluated once. All old immutable
record references can be exposed alongside the newly appended words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained

open VPVNP.VerifierNetwork

variable {σ Pre Geo Word : Type*} [Fintype σ] [Fintype Pre] [Fintype Geo] [Fintype Word]
    (source : Frame σ Pre) (geometry : Frame Pre (Geo ⊕ Unit))
    (emit : Frame (Pre ⊕ (Geo ⊕ Unit)) Word)

/-- One shared state update. The geometric validity bit remains at the outer
flag position, and the immutable output words occupy the second state bank. -/
noncomputable def joint : Frame σ ((Geo ⊕ Word) ⊕ Unit) :=
  (emit.withInput.select (Sum.elim (Sum.elim (Sum.inl ∘ Sum.inr ∘ Sum.inl) Sum.inr)
    (Sum.inl ∘ Sum.inr ∘ Sum.inr))).subst (geometry.withInput.subst source)

/-- The complete common front-end and selected geometry are each charged only once. -/
theorem joint_size : (joint source geometry emit).size = source.size + geometry.size + emit.size := by
  simp only [joint,Frame.subst_size,Frame.withInput_size,Frame.select_size]

/-- Geometry and guard have exactly the values obtained before appending local records. -/
theorem joint_geometry (x : σ → Bool) (z : Geo) :
    (joint source geometry emit).eval x (.inl (.inl z)) = geometry.eval (source.eval x) (.inl z) := by
  simp [joint,Frame.subst_eval]

/-- The physical bank guard survives the addition of local payload words unchanged. -/
theorem joint_flag (x : σ → Bool) :
    (joint source geometry emit).eval x (.inr ()) = geometry.eval (source.eval x) (.inr ()) := by
  simp [joint,Frame.subst_eval]

/-- Each appended record sees exactly the evaluated pre-cut inputs and post-cut directory,
including the flag if the emitter uses it for invalid profiles. -/
theorem joint_words (x : σ → Bool) (z : Word) :
    (joint source geometry emit).eval x (.inl (.inr z)) =
      emit.eval (Sum.elim (source.eval x) (geometry.eval (source.eval x))) z := by
  simp only [joint,Frame.subst_eval,Frame.select_eval,Sum.elim_inl,Sum.elim_inr,Frame.withInput_eval_inr]
  congr 1
  funext j
  cases j <;> simp

variable {Old New : Type*} [Fintype Old] [Fintype New]

/-- Output all old immutable references and the new words. Selecting old references
from the common state incurs no extra gate and preserves exact readback. -/
noncomputable def append (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    Frame (Pre ⊕ (Geo ⊕ Unit)) (Old ⊕ New) :=
  fresh.withInput.select (Sum.elim (Sum.inl ∘ Sum.inl ∘ old) Sum.inr)

/-- All additional work in this immutable append is the work of the new-record writer. -/
theorem append_size (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New) :
    (append old fresh).size = fresh.size := by simp [append]

/-- The complete append returns the prior record unchanged on each of its old slots. -/
theorem append_old (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : Old) : (append old fresh).eval x (.inl z) = x (.inl (old z)) := by
  simp [append]

/-- Each new slot reads the actual newly generated record word. -/
theorem append_new (old : Old → Pre) (fresh : Frame (Pre ⊕ (Geo ⊕ Unit)) New)
    (x : Pre ⊕ (Geo ⊕ Unit) → Bool) (z : New) : (append old fresh).eval x (.inr z) = fresh.eval x z := by
  simp [append]

end PackedHistoryCircuit.Retained

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataAddresses

/-! # Absolute cell-bank addresses of the true compacted demands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- An actual bit of the compacted output of the public placement scan. -/
abbrev Layout.PopulatedBit (d : Layout) (pp lp : ℕ → ℕ × ℕ) :=
  (i : Fin (d.directory pp lp).length) × Fin ((d.directory pp lp)[i.val]).width

/-- Forget only the compression of empty rows. The bit number within the row
is retained unchanged. -/
def Layout.rawBit (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (b : d.PopulatedBit pp lp) : d.CandidateBit pp lp :=
  ⟨d.populatedIndex pp lp b.1, ⟨b.2.val, by simpa only [← d.populatedRow pp lp] using b.2.isLt⟩⟩

private theorem rawBit_injective (d : Layout) (pp lp : ℕ → ℕ × ℕ) :
    Injective (d.rawBit pp lp) := by
  rintro ⟨i,k⟩ ⟨i',k'⟩ e
  obtain rfl : i = i' := (d.populatedIndex pp lp).injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk i) (Fin.ext (congrArg (fun x : d.CandidateBit pp lp => x.2.val) e))

/-- Absolute destination of one packed demand lane in fixed-stride cell banks. -/
def Layout.deliveredAt (d : Layout) (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (b : d.PopulatedBit pp lp) : ℕ :=
  let r := (d.directory pp lp)[b.1.val]
  origin+r.cell*stride+r.slot+b.2.val

/-- The frame's private and live placement entries refer to distinct logical words
of the full supplied-input bank. Its prefix offsets may include other supplied words
that do not occur in this delivery directory. -/
structure BankPlacement (d : Layout) (pp lp : ℕ → ℕ × ℕ) (A : Type*) [Fintype A]
    {cells : ℕ} (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) where
  /-- Public supplied-word index corresponding to each private description or live-site word. -/
  key : d.DestinationKey ↪ A
  /-- The true number of private or live slots at each supplied word. -/
  width_eq : ∀ k, width (key k) = d.keyWidth k
  /-- The addressed physical placement table gives its actual owner and prefix displacement. -/
  entry : ∀ k, d.keyPlacement pp lp k =
    ((cell (key k)).val, DataSlabs.base cell id width (key k))

namespace BankPlacement

variable {d : Layout} {pp lp : ℕ → ℕ × ℕ} {A : Type*} [Fintype A] {cells : ℕ}
    {cell : A → Fin cells} {id : A ↪ ℕ} {width : A → ℕ}
    (place : BankPlacement d pp lp A cell id width)

/-- Send the logical word and lane to its actual typed bank index. -/
def slot (x : d.DestinationSlot) : (a : A) × Fin (width a) :=
  ⟨place.key x.1, x.2.cast (place.width_eq x.1).symm⟩

private theorem slot_injective : Injective place.slot := by
  rintro ⟨a,k⟩ ⟨b,j⟩ e
  obtain rfl : a = b := place.key.injective (congrArg Sigma.fst e)
  exact congrArg (Sigma.mk a) (Fin.ext (congrArg (fun x : (a : A) × Fin (width a) => x.2.val) e))

/-- The lowered absolute destination equals the injective typed slab address of the
private or live bit recovered from the true source candidate. -/
theorem deliveredAt_eq (bound : d.DestinationBounds) (origin stride : ℕ) (b : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride b = DataSlabs.address cell id width origin stride
      (place.slot (d.destinationKey pp lp bound (d.rawBit pp lp b))) := by
  let x := d.rawBit pp lp b
  let y := d.destinationKey pp lp bound x
  have row := d.populatedRow pp lp b.1
  obtain ⟨hc,hl⟩ := d.destinationKey_placement pp lp bound x
  change (d.row pp lp x.1).cell = (d.keyPlacement pp lp y.1).1 at hc
  change (d.row pp lp x.1).slot+b.2.val = (d.keyPlacement pp lp y.1).2+y.2.val at hl
  rw [place.entry] at hc hl
  change origin+((d.directory pp lp)[b.1.val]).cell*stride+((d.directory pp lp)[b.1.val]).slot+b.2.val =
    origin+(cell (place.key y.1)).val*stride+DataSlabs.base cell id width (place.key y.1)+y.2.val
  rw [congrArg Row.cell row, congrArg Row.slot row]
  change origin+(d.row pp lp x.1).cell*stride+(d.row pp lp x.1).slot+b.2.val = _
  rw [hc, Nat.add_assoc, hl, ← Nat.add_assoc]

include place

/-- Distinct populated data slots never overwrite each other, including demands split
at a processor or site boundary. -/
theorem deliveredAt_injective (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) : Injective (d.deliveredAt pp lp origin stride) := by
  intro x y eq
  rw [place.deliveredAt_eq bound, place.deliveredAt_eq bound] at eq
  exact rawBit_injective d pp lp ((d.destinationKey_injective pp lp bound)
    (place.slot_injective (DataSlabs.address_injective cell id width origin stride room eq)))

/-- Every actual delivery lane lies below the end of the complete allocated data bank. -/
theorem deliveredAt_lt (bound : d.DestinationBounds) (origin stride : ℕ)
    (room : ∀ c, DataSlabs.size cell width c ≤ stride) (x : d.PopulatedBit pp lp) :
    d.deliveredAt pp lp origin stride x < origin+cells*stride := by
  rw [place.deliveredAt_eq bound]
  generalize place.slot (d.destinationKey pp lp bound (d.rawBit pp lp x)) = y
  obtain ⟨a,i⟩ := y
  have h := (Nat.add_lt_add_left i.isLt (DataSlabs.base cell id width a)).trans_le
    ((DataSlabs.base_end_le cell id width a).trans (room _))
  have ht := Nat.mul_le_mul_right stride (Nat.succ_le_of_lt (cell a).isLt)
  rw [Nat.succ_mul] at ht
  change origin + (cell a).val * stride + DataSlabs.base cell id width a + i.val < _
  omega

end BankPlacement
end Packing.Directory

end BorderVNP
end Computability
end OAI

end
