module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0002
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import OAI.Computability.BorderVNP.ModelGateExtension
public import OAI.Computability.VPVNP.CircuitSize
public import Mathlib.Data.Nat.Size
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.VPVNP.RAMSerialization
public import Mathlib.Data.Fin.VecNotation
public import OAI.Computability.BorderVNP.PlaneProof.S0012

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSubstitution

/-!
# Substitution in the signed contraction

The two physical contractions in (11.1) have the same topology. A link has a
single summation index, a literal has its prescribed value, and a pin bit is
read at its prescribed processor position. The full degree-component table
is kept until the substitution into the query polynomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open MvPolynomial
open scoped BigOperators Classical

/-- A physical bit position holds a literal, a bit from the extra pin field,
or a link shared with another processor. -/
inductive InputSlot (Pin Wire : Type*) where
  | literal (bit : Bool)
  | pin (index : Pin)
  | link (index : Wire)

/-- Read one physical input position for a fixed pin and link assignment. -/
def InputSlot.read {Pin Wire : Type*} (pins : Pin → Bool) (links : Wire → Bool) :
    InputSlot Pin Wire → Bool
  | .literal bit => bit
  | .pin i => pins i
  | .link i => links i

variable {Pin Wire Proc : Type*} [Fintype Wire] [Fintype Proc] {n : ℕ}

/-- A link assignment and pin value address one coefficient of the full
degree-`n` table at each processor. -/
noncomputable def pairedQuery (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) (links : Wire → Bool) (proc : Proc) :
    DegreeMonomial (Fin n × Bool) n :=
  ⟨VPVNP.pairedExponent (fun j => (layout proc j).read pins links),
    by simp [VPVNP.pairedExponent, Finsupp.degree_single]⟩

/-- The integer live value `Z` includes the signs and the actual clock in
each processor's universal machine. -/
noncomputable def signedContraction (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) : ℤ :=
  ∑ links, ∏ proc, signedCount (fun j => (layout proc j).read pins links)

/-- Expanding each processor into its canonical choices recovers the signed
sum over the physical links and independent local machine paths. -/
theorem signedContraction_eq_paths (layout : Proc → Fin n → InputSlot Pin Wire)
    (pins : Pin → Bool) :
    signedContraction layout pins =
      ∑ links, ∑ w : Proc → Fin (n ^ 100) → Bool,
        ∏ proc, signedWitness (fun j => (layout proc j).read pins links) (w proc) := by
  simp only [signedContraction, signedCount_eq_sum_witnesses, Fintype.prod_sum]

/-- The live contraction is the evaluation of exactly the polynomial used
for substitution, at the coefficients of the signed universal family. -/
theorem live_eq_eval {K : Type*} [CommRing K]
    (layout : Proc → Fin n → InputSlot Pin Wire) (pins : Pin → Bool) :
    (signedContraction layout pins : K) =
      eval (coeffVector n (map (Int.castRingHom K) (Pstar n)))
        (queryPolynomial K (pairedQuery layout pins)) := by
  rw [eval_queryPolynomial]
  simp [signedContraction, coeffVector, pairedQuery, coeff_map]

/-- For each pin, compose its query polynomial with the universal integral
parse table and then take coefficients in the chosen characteristic. -/
noncomputable def substituted (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    MvPolynomial
      (VPVNP.GrammarLabel (Fin (k + 1) × Bool) (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1)) K :=
  ∑ links, ∏ proc,
    map (Int.castRingHom K) (ParseTable.table _ k s (pairedQuery layout pins links proc))

/-- Each processor contributes one coordinate of degree at most `2n−1`,
where `n=k+1`, before the links are summed. -/
theorem substituted_degree_le (K : Type*) [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤ Fintype.card Proc * (2*k+1) := by
  apply totalDegree_finsetSum_le
  intro links _
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _proc : Proc, (2*k+1) := by
      apply Finset.sum_le_sum
      intro proc _
      let f := ParseTable.table _ k s (pairedQuery layout pins links proc)
      have hmap : (map (Int.castRingHom K) f).totalDegree ≤ f.totalDegree :=
        Finset.sup_mono (support_map_subset _ _)
      exact hmap.trans (ParseTable.coordinate_degree ..)
    _ = _ := by simp

/-- The bound `L = R h (2^b−1)` chosen in Section 11 covers each full row
polynomial using the prescribed exponent width. -/
theorem substituted_degree_budget (K : Type*) [CommRing K] (k s r R h : ℕ) (hh : 1 ≤ h)
    (layout : (Fin R × Fin r) → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) :
    (substituted K k s layout pins).totalDegree ≤
      R * h * (2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1) := by
  apply (substituted_degree_le ..).trans
  have hclog := Nat.le_pow_clog (by decide : 1 < 2) (r * (2*k+1) + 1)
  have hw : r * (2*k+1) ≤ 2 ^ Nat.clog 2 (r * (2*k+1) + 1) - 1 := by omega
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_assoc]
  exact (Nat.mul_le_mul_left _ hw).trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ hh))

/-- Evaluating a substituted contraction at one assignment of the table
parameters gives the evaluation of its query polynomial on the table output. -/
theorem eval_substituted {K : Type*} [CommRing K] (k s : ℕ)
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire) (pins : Pin → Bool)
    (v : VPVNP.GrammarLabel (Fin (k + 1) × Bool)
      (ParseTable.State (Fin (k + 1) × Bool) s) (k + 1) → K) :
    eval v (substituted K k s layout pins) =
      eval (fun e => eval₂ (Int.castRingHom K) v (ParseTable.table _ k s e))
        (queryPolynomial K (pairedQuery layout pins)) := by
  simp only [substituted, map_sum, map_prod, eval_map, eval_queryPolynomial]

/-- If the signed polynomial is in the border image, all live pin values
belong *jointly* to the closure of the substituted contractions. One common
parameter assignment supplies every coordinate of that image. -/
theorem live_mem_substitutedClosure {K : Type*} [Field K] {k s : ℕ}
    (layout : Proc → Fin (k + 1) → InputSlot Pin Wire)
    (h : geometricApprox (k + 1) s (map (Int.castRingHom K) (Pstar (k + 1)))) :
    (fun pins => (signedContraction layout pins : K)) ∈
      imageClosure (Set.range (fun v pins => eval v (substituted K k s layout pins))) := by
  have htable := ParseTable.geometricApprox_mem_tableClosure _ h
  have hjoint := imageClosure_polynomial htable
    (fun pins => queryPolynomial K (pairedQuery layout pins))
  simp_rw [← live_eq_eval] at hjoint
  apply imageClosure_mono _ hjoint
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, funext (eval_substituted k s layout · v)⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingSchedule

/-!
# Public offsets for the physical round-robin links

The public work in §8.3 must compute the layout from cable lengths without
iterating through all padded wires. A length and a relay's rank determine a
list length by one division. The offset of an individual bit is the sum of
those lengths for earlier partners plus its own quotient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Routing

open Finset

variable {R : ℕ}

/-- Number of positions of the form `q * period + start` in `[0, width)`. -/
def strideCount (period start width : ℕ) : ℕ :=
  if width ≤ start then 0 else (width - 1 - start) / period + 1

private theorem lt_strideCount_iff {period start width q : ℕ} (hp : 0 < period) :
    q < strideCount period start width ↔ q * period + start < width := by
  unfold strideCount
  split
  · omega
  · rw [Nat.lt_succ_iff, Nat.le_div_iff_mul_le hp]
    omega

/-- Increasing index of the intermediate team among the permitted relays. -/
def relayRank {u w v : Fin R} (h : u ≠ w) (hv : v ∈ pool u w) : Fin (R - 2) :=
  ((pool u w).orderIsoOfFin (pool_card h)).symm ⟨v, hv⟩

private theorem relay_eq_iff_rank (hR : 2 < R) {u w v : Fin R} (h : u ≠ w)
    (hv : v ∈ pool u w) (j : ℕ) :
    relay hR h j = v ↔ j % (R - 2) = (relayRank h hv).val := by
  let f := (pool u w).orderIsoOfFin (pool_card h)
  let i : Fin (R - 2) := ⟨j % (R-2), Nat.mod_lt _ (by omega)⟩
  change (f i).val = v ↔ i.val = (f.symm ⟨v,hv⟩).val
  rw [← Fin.ext_iff, OrderIso.eq_symm_apply, Subtype.ext_iff]

/-- Public count of positions, computed from the width, independent of how many
actual bits the list contains. -/
def scheduledLength (u w v : Fin R) (width : ℕ) : ℕ :=
  if h : u ≠ w then
    if hv : v ∈ pool u w then strideCount (R - 2) (relayRank h hv).val width else 0
  else 0

/-- Length of a pair's list and the exact rank of each bit on its assigned
physical leg, both obtained by quotient arithmetic. -/
def ordinalEquiv (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    ↥(pairBits hR u w v width) ≃ Fin (scheduledLength u w v width) := by
  by_cases h : u ≠ w
  · by_cases hv : v ∈ pool u w
    · let t := relayRank h hv
      have hp : 0 < R - 2 := by omega
      have mem (j : ℕ) : j ∈ pairBits hR u w v width ↔ j < width ∧ j % (R-2) = t.val := by
        rw [pairBits, dite_eq_left h, mem_filter, mem_range, relay_eq_iff_rank hR h hv]
      have len : scheduledLength u w v width = strideCount (R-2) t.val width := by
        rw [scheduledLength, dite_eq_left h, dite_eq_left hv]
      refine ⟨fun j ↦ ⟨j.val / (R-2), ?_⟩, fun q ↦ ⟨q.val * (R-2) + t.val, ?_⟩, ?_, ?_⟩
      · obtain ⟨hw, ht⟩ := (mem j.val).1 j.2
        rw [len, lt_strideCount_iff hp, ← ht, Nat.div_add_mod']
        exact hw
      · apply (mem _).2
        refine ⟨(lt_strideCount_iff hp).1 (len ▸ q.isLt), ?_⟩
        simp [Nat.mod_eq_of_lt t.isLt]
      · intro j
        apply Subtype.ext
        change j.val / (R-2) * (R-2) + t.val = j.val
        rw [← ((mem j.val).1 j.2).2, Nat.div_add_mod']
      · intro q
        apply Fin.ext
        change (q.val * (R-2) + t.val) / (R-2) = q.val
        rw [Nat.mul_comm q.val, Nat.mul_add_div hp, Nat.div_eq_of_lt t.isLt, Nat.add_zero]
    · have hempty : pairBits hR u w v width = ∅ := by
        rw [pairBits, dite_eq_left h, filter_eq_empty_iff]
        intro j _ he
        exact hv (he ▸ (pool u w).orderEmbOfFin_mem _ _)
      rw [hempty, scheduledLength, dite_eq_left h, dite_eq_right hv]
      exact Equiv.equivOfIsEmpty _ _
  · rw [pairBits, dite_eq_right h, scheduledLength, dite_eq_right h]
    exact Equiv.equivOfIsEmpty _ _

/-- The scheduled ordinal of a transmitted bit is its quotient by the relay period. -/
theorem ordinalEquiv_val (hR : 2 < R) (u w v : Fin R) (width : ℕ)
    (j : ↥(pairBits hR u w v width)) :
    (ordinalEquiv hR u w v width j).val = j.val / (R - 2) := by
  by_cases h : u ≠ w
  · have he : j.val ∈ pairBits hR u w v width := j.property
    have result (j' : ℕ) (mem : j' ∈ pairBits hR u w v width) : v ∈ pool u w := by
      rw [pairBits, dite_eq_left h] at mem
      exact (mem_filter.mp mem).2 ▸ (pool u w).orderEmbOfFin_mem _ _
    have hm := result j.val he
    simp [ordinalEquiv, h, hm]
  · have he : j.val ∈ pairBits hR u w v width := j.property
    simp [pairBits, h] at he

/-- The width-only public count equals the cardinality of the actual routed bits. -/
theorem scheduledLength_eq (hR : 2 < R) (u w v : Fin R) (width : ℕ) :
    scheduledLength u w v width = pairLoad hR u w v width := by
  simpa [pairLoad] using (Fintype.card_congr (ordinalEquiv hR u w v width)).symm

/-- A whole physical leg is indexed by partner prefix sums. The table of list
lengths has just one entry per team. -/
def legEquiv (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R) :
    Hop hR width u v ≃ Fin (legLoad hR width u v) :=
  ((Equiv.sigmaCongrRight fun w ↦ ordinalEquiv hR u w v (demand width u w)).trans
    finSigmaFinEquiv).trans (finCongr (Finset.sum_congr rfl fun w _ ↦ scheduledLength_eq hR u w v _))

/-- The team's address calculation scans partner lengths, then adds the bit's
local ordinal. It can compute these lengths without visiting any individual wires. -/
theorem legEquiv_address (hR : 2 < R) (width : Fin R → Fin R → ℕ) (u v : Fin R)
    (p : Hop hR width u v) :
    (legEquiv hR width u v p).val =
      (∑ i : Fin p.1.val,
        let w := Fin.castLE p.1.isLt.le i
        scheduledLength u w v (demand width u w)) +
      p.2.val / (R - 2) := by
  rw [← ordinalEquiv_val hR u p.1 v (demand width u p.1) p.2]
  exact finSigmaFinEquiv_apply (n := fun w ↦ scheduledLength u w v (demand width u w))
    ⟨p.1, ordinalEquiv hR u p.1 v _ p.2⟩

end Routing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedTailCapacity

/-!
# Literal capacity for the private site descriptions

In Proposition 7.2 the public directory stores one description for each initial site of each
bottom bundle. The factor counting bottom bundles occurs on both sides of the storage budget.
The positive exponent gap absorbs the fixed index overhead uniformly in the allowed team size.
The floor of the literal width and its integer halving are both included.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- The volume and index overhead per processor, before dividing by the initial batch size,
are little-o of the batch size times the number of reserved bits in one processor's literal. -/
theorem eventually_private_tail_room {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A ε : ℝ, 0 ≤ A → 0 < ε → ∀ᶠ n : ℕ in atTop,
      ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D ≤
          ε * ((width n α * (literal α n / 2) : ℕ) : ℝ) := by
  obtain ⟨ω, hω, hlog⟩ := exists_polylog_budget D (show 0 < τ / 2000 by positivity)
  refine ⟨ω, hω, fun A ε hA hε ↦ ?_⟩
  have hlit : 0 < 1 - α / 3 := by linarith
  have batch := eventually_le_rounded_width (show α / 2 < α by linarith) hα
    (show (0 : ℝ) < 1 by norm_num) 1
  have data := eventually_le_rounded_width
    (show 1 + τ / 20 + τ / 2000 - α / 2 < 1 - α / 3 by linarith) hlit
    (show 0 < ε / 4 by positivity) A
  have two := eventually_le_rounded_width hlit hlit (show (0 : ℝ) < 1 by norm_num) 2
  filter_upwards [hlog, batch, data, two, eventually_ge_atTop 1] with n hl hb hd ht hn
  simp only [one_mul] at hb
  simp only [Real.rpow_zero, mul_one, one_mul] at ht
  have ht' : 2 ≤ literal α n := by exact_mod_cast ht
  have half : (literal α n : ℝ) ≤ 4 * ((literal α n / 2 : ℕ) : ℝ) := by
    exact_mod_cast (show literal α n ≤ 4 * (literal α n / 2) by omega)
  have hp : 0 < (n : ℝ) := by exact_mod_cast hn
  intro r hr hrmax
  calc
    _ ≤ A * (n : ℝ) ^ (1 + τ / 20) * (n : ℝ) ^ (τ / 2000) :=
      mul_le_mul_of_nonneg_left (hl r hr hrmax) (by positivity)
    _ = (n : ℝ) ^ (α / 2) * (A * (n : ℝ) ^ (1 + τ / 20 + τ / 2000 - α / 2)) := by
      rw [mul_assoc, mul_left_comm _ A, ← Real.rpow_add hp, ← Real.rpow_add hp]
      congr 2
      ring
    _ ≤ (width n α : ℝ) * (ε / 4 * literal α n) :=
      mul_le_mul hb hd (by positivity) (by positivity)
    _ ≤ (width n α : ℝ) * (ε / 4 * (4 * ((literal α n / 2 : ℕ) : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left half (by positivity)) (by positivity)
    _ = _ := by rw [Nat.cast_mul]; ring

/-- All bottom bundles' site strings fit into the reserved tails of the actual number of
teams in (7.1), using the site-data bound from the volume in (7.2). -/
theorem eventually_private_directory_fits {α τ : ℝ} (hα : 0 < α) (hsmall : α < 1 / 1000)
    (hτ : 0 < τ) (hτsmall : τ < α / 100) (D : ℕ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A → ∀ᶠ n : ℕ in atTop,
      ∀ r K V dB : ℕ, 1 ≤ r → (r : ℝ) ≤ 2 ^ ((n : ℝ) ^ ω) →
        ((V * dB : ℕ) : ℝ) ≤ A * volume τ r n * (logWidth r n : ℝ) ^ D →
        K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2) := by
  obtain ⟨ω, hω, room⟩ := eventually_private_tail_room hα hsmall hτ hτsmall D
  refine ⟨ω, hω, fun A hA ↦ ?_⟩
  filter_upwards [room A 1 hA (by norm_num)] with n hn
  intro r K V dB hr hrmax hsite
  have hcap := hn r hr hrmax
  simp only [one_mul] at hcap
  have hper : V * dB ≤ r * (width n α * (literal α n / 2)) := by
    apply (Nat.cast_le (α := ℝ)).mp
    calc
      _ ≤ (r : ℝ) * (A * (n : ℝ) ^ (1 + τ / 20) * (logWidth r n : ℝ) ^ D) := by
        simpa only [volume, mul_assoc, mul_left_comm] using hsite
      _ ≤ _ := by
        rw [Nat.cast_mul]
        exact mul_le_mul_of_nonneg_left hcap (by positivity)
  simpa only [teams, mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul_left (K ^ epochs τ n) hper

/-- Under the computed capacity, the publicly ordered directory recovers one string per
initial site and bottom bundle from the reserved processor tails. -/
theorem deliver_packed_directory {α τ : ℝ} {n K r V dB : ℕ} {Cell : Type*}
    (cell : Fin (K ^ epochs τ n) × Fin V → Cell)
    (fits : K ^ epochs τ n * V * dB ≤ teams α τ K n * r * (literal α n / 2))
    (strings : Fin (K ^ epochs τ n * V) → Fin dB → Bool)
    (key : Fin (K ^ epochs τ n) × Fin V) :
    let capacity : ∑ _j : Fin (K ^ epochs τ n * V), dB ≤
        teams α τ K n * r * (literal α n / 2) := by simpa using fits
    ∃! j, privateDemand cell j = (key, cell key) ∧ ∀ bit : Fin dB,
      storeTails (fun _ ↦ dB) strings (tailAddress (fun _ ↦ dB) capacity ⟨j, bit⟩) = strings j bit :=
  private_delivery_once cell (fun _ ↦ dB) _ strings key

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinsBasis

/-!
# Coordinates of the finite test space

Each test coordinate consists of a ground-field basis element and an actual Laurent
monomial in the box of §10.2. A coefficient of (10.3) in this basis is one entry of
the matrix in (10.1). The matrix depends linearly on the scalar of the input monomial.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

variable {σ ι β E k : Type*} [Field E] [Field k] [Algebra k E] [Fintype σ] [Fintype ι] [Fintype β]

/-- The basis labels in (10.1), consisting of a constant basis label and a box exponent. -/
abbrev Index (β σ : Type*) (H : ℕ) := β × {e : Exponent σ // InBox H e}

/-- The test with a given basis scalar and monomial exponent. -/
noncomputable def test (B : Basis β k E) {H : ℕ} (i : Index β σ H) : Laurent σ E :=
  AddMonoidAlgebra.single i.2.val (B i.1)

/-- A supported Laurent polynomial is the sum of its single monomials over the finite box. -/
theorem sum_box_single (H : ℕ) (f : Laurent σ E)
    (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    ∑ i : {e : Exponent σ // InBox H e}, AddMonoidAlgebra.single i.val (f.coeff i.val) = f := by
  classical
  apply AddMonoidAlgebra.coeffEquiv.injective
  ext e
  simp only [AddMonoidAlgebra.coeffEquiv_apply, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply, AddMonoidAlgebra.coeff_single]
  by_cases he : InBox H e
  · rw [Finset.sum_eq_single ⟨e, he⟩]
    · simp
    · intro j _ hne
      exact Finsupp.single_eq_of_ne (fun h => hne (Subtype.ext h.symm))
    · simp
  · have hz : f.coeff e = 0 := Finsupp.notMem_support_iff.mp (fun h => he (hs e h))
    rw [hz]
    apply Finset.sum_eq_zero
    intro j _
    exact Finsupp.single_eq_of_ne (fun h => he (h.symm ▸ j.property))

/-- The box-indexed pin vector of a linear functional. -/
noncomputable def pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k) : Index β σ H → k :=
  fun i => ℓ (test B i)

/-- The dual pairing of the prime-field coordinates with the pin vector recovers the
functional on any Laurent polynomial supported in the box. -/
theorem coordinates_pair (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) :
    (∑ i : Index β σ H, B.repr (f.coeff i.2.val) i.1 * pin B H ℓ i) = ℓ f := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  calc
    _ = ∑ e : {e : Exponent σ // InBox H e}, ℓ (AddMonoidAlgebra.single e.val (f.coeff e.val)) := by
      apply Finset.sum_congr rfl
      intro e _
      let L := ℓ.comp (AddMonoidAlgebra.lsingle (R := k) e.val)
      have h := congrArg L (B.sum_repr (f.coeff e.val))
      simpa only [map_sum, map_smul, smul_eq_mul, L, LinearMap.comp_apply,
        AddMonoidAlgebra.lsingle_apply, pin, test] using h
    _ = _ := by rw [← map_sum, sum_box_single H f hs]

/-- Prime-field-linear dependence of the entire matrix on the monomial scalar.
Each row is the coefficient vector of (10.3). -/
noncomputable def weights (B : Basis β k E) (H q : ℕ) (hq : 0 < q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (μ : Exponent σ) :
    E →ₗ[k] Matrix (Index β σ H) (Index β σ H) k where
  toFun a i j := B.repr ((rowPolynomial q hq g root a (B i.1) i.2.val μ).coeff j.2.val) j.1
  map_add' a b := by
    ext i j
    simp only [rowPolynomial_coeff, add_mul, map_add, Finsupp.add_apply]
    rfl
  map_smul' r a := by
    ext i j
    simp only [rowPolynomial_coeff, smul_mul_assoc, map_smul, Finsupp.smul_apply]
    rfl

/-- Multiplication by the concrete coefficient matrix evaluates each transformed basis test. -/
theorem weights_mul_pin (B : Basis β k E) (L q : ℕ) (hq : 2 ≤ q)
    (g : ι → MvPolynomial (Option σ) E) (root : E →+* E) (a : E)
    (μ : Exponent σ) (hμt : μ none = 0) (hμ : ∀ i, 0 ≤ μ (some i) ∧ μ (some i) ≤ L)
    (ℓ : Laurent σ E →ₗ[k] k) :
    let H := radius L (∑ t, (g t).totalDegree)
    weights B H q (by omega) g root μ a *ᵥ pin B H ℓ =
      fun i => ℓ (rowPolynomial q (by omega) g root a (B i.1) i.2.val μ) := by
  funext i
  apply coordinates_pair
  exact fun _ he => row_supported hq g root a (B i.1) i.2.val μ i.2.property hμt hμ he

/-- One nonzero test supported in the box suffices for nonvanishing of the concrete pin. -/
theorem exists_nonzero_pin (B : Basis β k E) (H : ℕ) (ℓ : Laurent σ E →ₗ[k] k)
    (f : Laurent σ E) (hs : ∀ e ∈ f.coeff.support, InBox H e) (hne : ℓ f ≠ 0) :
    ∃ i, pin B H ℓ i ≠ 0 := by
  by_contra! h
  apply hne
  rw [← coordinates_pair B H ℓ f hs]
  simp [h]

end ResiduePins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueFourierEntry

/-!
# Evaluating the matrix-entry interpolation summands

For the specific product in (10.3), a grid summand only evaluates the input chart
equations, monomials, and powers in a finite field. The extraction includes the
zero case when the requested exponent falls outside the shifted interval.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open ResidueBox
open scoped BigOperators Classical

variable {σ ι E K : Type*} [Fintype σ] [Fintype ι] [Field E] [Field K]

private def gridCharacter (x : Option σ → Kˣ) : Multiplicative (Exponent σ) →* K where
  toFun a := monomialValue x a.toAdd
  map_one' := by simp [monomialValue]
  map_mul' a b := by
    change (∏ i, (x i : K) ^ (a.toAdd i + b.toAdd i)) = _
    simp only [zpow_add₀ (Units.ne_zero _), Finset.prod_mul_distrib]
    rfl

private noncomputable def gridHom (φ : E →+* K) (x : Option σ → Kˣ) : Laurent σ E →+* K :=
  AddMonoidAlgebra.liftNCRingHom φ (gridCharacter x) fun _ _ => Commute.all _ _

private theorem gridHom_toLaurent (φ : E →+* K) (x : Option σ → Kˣ) :
    (gridHom φ x).comp toLaurent = MvPolynomial.eval₂Hom φ (fun i => (x i : K)) := by
  apply MvPolynomial.ringHom_ext
  · intro c
    rw [MvPolynomial.eval₂Hom_C]
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _) (.single 0 c)) = φ c
    simp [gridHom, gridCharacter, monomialValue]
  · intro k
    rw [MvPolynomial.eval₂Hom_X']
    change gridHom φ x (AddMonoidAlgebra.mapDomain (polynomialExponents _)
      (.single (Finsupp.single k 1) 1)) = (x k : K)
    simp only [AddMonoidAlgebra.mapDomain_single, gridHom, AddMonoidAlgebra.liftNCRingHom_single,
      map_one, one_mul, gridCharacter, MonoidHom.coe_mk, OneHom.coe_mk, monomialValue,
      polynomialExponents, AddMonoidHom.coe_mk, ZeroHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single k]
    · simp
    · intro j _ hj
      simp [Finsupp.single_eq_of_ne hj]
    · simp

/-- Evaluation of the source product by evaluating its chart factors separately. -/
theorem gridValue_source_product (φ : E →+* K) (x : Option σ → Kˣ) (q : ℕ)
    (g : ι → MvPolynomial (Option σ) E) (e : Exponent σ) (b : E) :
    gridValue φ (AddMonoidAlgebra.single e b * equationProduct q g).coeff x =
      (φ b * monomialValue x e) * ∏ k, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g k)) ^
        (q - 1) := by
  change gridHom φ x (AddMonoidAlgebra.single e b * toLaurent (∏ k, g k ^ (q - 1))) = _
  rw [map_mul, ← RingHom.comp_apply, gridHom_toLaurent, map_prod]
  simp only [map_pow, gridHom, AddMonoidAlgebra.liftNCRingHom_single, gridCharacter,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  rfl

/-- Membership in the exact interval where the unextracted coefficient may be nonzero. -/
def inShiftedBox (e j : Exponent σ) (width : ℕ) : Prop :=
  ∀ i, e i ≤ j i ∧ j i ≤ e i + width

variable [Fintype K]

/-- The actual §10.2 coefficient reader. The tests use the identity as inverse Frobenius
when the extraction power is a power of the coefficient-field cardinality. -/
theorem entry_on_grid (φ : E →+* K) (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial (Option σ) E)
    (a b : E) (e μ k : Exponent σ)
    (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ) :
    let j := sourceIndex q (k - μ)
    let width := (q - 1) * ∑ t, (g t).totalDegree
    φ ((rowPolynomial q hq g (RingHom.id E) a b e μ).coeff k) =
      if inShiftedBox e j width then
        φ a * (((Fintype.card Kˣ : K) ^ Fintype.card (Option σ))⁻¹ *
          ∑ x : Option σ → Kˣ, ((φ b * monomialValue x e) *
            ∏ t, (MvPolynomial.eval₂ φ (fun i => (x i : K)) (g t)) ^ (q - 1)) *
            monomialValue x (-j))
      else 0 := by
  classical
  dsimp only
  let V := AddMonoidAlgebra.single e b * equationProduct q g
  let j := sourceIndex q (k - μ)
  let w := (q - 1) * ∑ t, (g t).totalDegree
  have bounds (s : Exponent σ) (hs : s ∈ V.coeff.support) : inShiftedBox e s w := by
    obtain ⟨f, hf, h⟩ := before_extraction_bounds q g (.single e b) hs
    have : f = e := Finset.mem_singleton.mp (Finsupp.support_single_subset hf)
    rw [this] at h
    exact h
  rw [rowPolynomial_coeff, RingHom.id_apply, map_mul]
  change φ a * φ (V.coeff j) = if inShiftedBox e j w then _ else 0
  by_cases hj : inShiftedBox e j w
  · rw [ite_eq_left hj, coefficient_on_box φ V.coeff j e w hwidth hj bounds]
    simp_rw [V, gridValue_source_product]
    congr 2
    apply Finset.sum_congr (Finset.ext fun _ => by simp)
    intro x _
    rfl
  · have hzero : V.coeff j = 0 :=
      Finsupp.notMem_support_iff.mp fun h => hj (bounds j h)
    rw [ite_eq_right hj, hzero, map_zero, mul_zero]

/-- A single interpolation field inside the algebraic closure works for all translated boxes
of width at most the requested width. Its cardinality has a multiplicative upper bound. -/
theorem exists_interpolation_field (E : Type*) [Field E] [Fintype E] (width : ℕ) :
    ∃ K : IntermediateField E (AlgebraicClosure E), Finite K ∧
      width < Nat.card Kˣ ∧ Nat.card K ≤ Fintype.card E * (width + 1) := by
  obtain ⟨K, hfinite, hlarge, hsmall⟩ :=
    Branch.exists_gridExtension E (AlgebraicClosure E) (width + 1)
  refine ⟨K, hfinite, ?_, ?_⟩
  · rw [Nat.card_units]
    omega
  · simpa only [max_eq_left (Nat.le_add_left 1 width)] using hsmall

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueEntryCircuitPower

/-! # Shared arithmetic gates for powers with an input exponent

The exponent in a residue entry varies with the two pin indices. Its bits are
input operands. Horner's rule in base two squares the preceding result and
uses the current bit to select multiplication by the original base.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResidueFourier

open VPVNP Homogenize MvPolynomial

/-- Binary powering on little-endian ring-valued bit inputs. -/
def binaryPower {R : Type*} [Ring R] (x : R) : (w : ℕ) → (Fin w → R) → R
  | 0, _ => 1
  | w+1, b => (binaryPower x w (b ∘ Fin.succ)) ^ 2 * (1 + b 0 * (x - 1))

/-- Evaluating the powering polynomial at the bits of an integer gives the specified power. -/
theorem binaryPower_testBit {R : Type*} [Ring R] (x : R) (w n : ℕ) (hn : n < 2 ^ w) :
    binaryPower x w (fun j => if n.testBit j.val then 1 else 0) = x ^ n := by
  induction w generalizing n with
  | zero =>
    have h : n = 0 := by simpa using hn
    simp [binaryPower, h]
  | succ w ih =>
    let m := n >>> 1
    have hm : m < 2^w := by
      rw [pow_succ] at hn
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr hn
    have hbits : (fun (j : Fin (w+1)) => if n.testBit j.val then (1:R) else 0) ∘ Fin.succ =
        fun j => if m.testBit j.val then 1 else 0 := by
      funext j
      simp [m, Nat.testBit_shiftRight, Nat.add_comm]
    have h := n.bit_testBit_zero_shiftRight_one
    change Nat.bit (n.testBit 0) m = n at h
    rw [binaryPower, hbits, ih _ hm, ← pow_mul]
    cases hb : n.testBit 0 <;> simp [hb, Nat.bit, Nat.mul_comm] at h ⊢
    · rw [h]
    · rw [← pow_succ, h]

/-- Binary powering commutes with evaluating all input wires. -/
theorem map_binaryPower {R S : Type*} [Ring R] [Ring S] (φ : R →+* S)
    (x : R) (w : ℕ) (b : Fin w → R) :
    φ (binaryPower x w b) = binaryPower (φ x) w (φ ∘ b) := by
  induction w with
  | zero => simp [binaryPower]
  | succ w ih => simp [binaryPower, ih, Function.comp_assoc]

variable {R σ : Type*} [CommRing R]

/-- The shared binary powering circuit needs five additional gates per exponent bit,
regardless of the cost of the original base and bit operands. -/
theorem binaryPower_wires {n : ℕ} (p : Program R σ n) (x : MvPolynomial σ R)
    (hx : HasWire p x) (w : ℕ) (b : Fin w → MvPolynomial σ R) (hb : ∀ i, HasWire p (b i)) :
    ∃ q : Program R σ (n+5*w), Preserves p q ∧ HasWire q (binaryPower x w b) := by
  induction w with
  | zero =>
    exact ⟨p, fun _ h => h, by simpa [binaryPower] using hasWire_const p 1⟩
  | succ w ih =>
    obtain ⟨q, hpq, hacc⟩ := ih (b ∘ Fin.succ) (fun i => hb _)
    obtain ⟨q₁, h₁, hs⟩ := append_binary q .mul hacc hacc
    obtain ⟨q₂, h₂, hd⟩ := append_binary q₁ .sub (h₁ _ (hpq _ hx)) (hasWire_const q₁ 1)
    obtain ⟨q₃, h₃, hm⟩ := append_binary q₂ .mul (h₂ _ (h₁ _ (hpq _ (hb 0)))) hd
    obtain ⟨q₄, h₄, ht⟩ := append_binary q₃ .add (hasWire_const q₃ 1) hm
    obtain ⟨q₅, h₅, hr⟩ := append_binary q₄ .mul (h₄ _ (h₃ _ (h₂ _ hs))) ht
    rw [Nat.mul_succ, ← Nat.add_assoc]
    exact ⟨q₅, fun f hf => h₅ f (h₄ f (h₃ f (h₂ f (h₁ f (hpq f hf))))),
      by simpa [binaryPower, BinOp.apply, pow_two] using hr⟩

/-- A fixed exponent uses the bit constants in the same bounded circuit. -/
theorem circuitSize_power_le (x : MvPolynomial σ R) (n : ℕ) :
    circuitSize (x ^ n) ≤ circuitSize x + 5*n.size := by
  obtain ⟨c, hc⟩ := circuitSize_spec x
  have hx : HasWire c.program x := ⟨c.output, hc⟩
  let b (j : Fin n.size) : MvPolynomial σ R := if n.testBit j.val then 1 else 0
  obtain ⟨q, _, v, hv⟩ := binaryPower_wires c.program x hx n.size b (by
    intro i
    dsimp [b]
    split
    · simpa only [map_one] using hasWire_const c.program (1 : R)
    · simpa only [map_zero] using hasWire_const c.program (0 : R))
  refine circuitSize_le_iff.mpr ⟨_, le_rfl, ⟨q,v⟩, hv.trans ?_⟩
  exact binaryPower_testBit x n.size n (Nat.lt_size_self n)

end ResidueFourier

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordBits

/-! # Bit encodings of preorder records, with canonical fixed-width padding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

/-- Two single-bit fields and the bit positions of the six word fields. -/
abbrev BitSlot (w : ℕ) := Bool ⊕ (Fin 6 × Fin w)

/-- The parse verifier guesses this many bits per node. -/
theorem card_bitSlot (w : ℕ) : Fintype.card (BitSlot w) = 2+6*w := by simp [BitSlot]

/-- Read the unsigned fields in their fixed physical order. -/
def Fields.word (a : Fields) : Fin 6 → ℕ := ![a.parent, a.layer, a.split, a.left, a.right, a.pos]

/-- All indexed numerical fields of a canonical record fit the common word. -/
theorem word_lt {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) (i : Fin 6) :
    (pack t).word i < 2 ^ recordWidth m g n := by
  obtain ⟨ha,hb,hc,hd,he,hf⟩ := fields_fit t
  fin_cases i <;> first | exact ha | exact hb | exact hc | exact hd | exact he | exact hf

/-- All bits of the canonical representation, least significant word bit first. -/
def packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    BitSlot (recordWidth m g n) → Bool
  | .inl false => (pack t).binary
  | .inl true => (pack t).bit
  | .inr (i,j) => RAMSerialization.wordBits _ ⟨(pack t).word i, word_lt t i⟩ j

/-- Decode each fixed-width unsigned word from its bit positions. -/
def fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) : Fields :=
  let val := fun i => ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val
  ⟨bs (.inl false), val 0, val 1, val 2, val 3, val 4, val 5, bs (.inl true)⟩

/-- Parsing the words of a canonical bit assignment recovers all of its fields. -/
theorem fieldsOfBits_packBits {m g n : ℕ} (t : GrammarLabel (Fin m × Bool) (Fin g) n) :
    fieldsOfBits (packBits t) = pack t := by
  simp only [fieldsOfBits, packBits, Equiv.symm_apply_apply]
  rfl

/-- Reading an indexed numerical field recovers its word value. -/
theorem word_fieldsOfBits {w : ℕ} (bs : BitSlot w → Bool) (i : Fin 6) :
    (fieldsOfBits bs).word i =
      ((RAMSerialization.wordBits w).symm (fun j => bs (.inr (i,j)))).val := by
  fin_cases i <;> rfl

/-- A guessed bit assignment is accepted as the given label precisely when it equals
that label's one canonical encoding. Thus guessing the padding adds no multiplicity. -/
theorem unpack_bits_iff {m g n : ℕ} {t : GrammarLabel (Fin m × Bool) (Fin g) n}
    {bs : BitSlot (recordWidth m g n) → Bool} :
    unpack m g n (fieldsOfBits bs) = some t ↔ bs = packBits t := by
  rw [unpack_eq_some_iff]
  constructor
  · intro h
    funext s
    rcases s with tag | ⟨i,j⟩
    · cases tag with
      | false => exact congrArg Fields.binary h
      | true => exact congrArg Fields.bit h
    · have e : (RAMSerialization.wordBits _).symm (fun j => bs (.inr (i,j))) =
          (⟨(pack t).word i, word_lt t i⟩ : Fin (2^recordWidth m g n)) :=
        Fin.ext ((word_fieldsOfBits bs i).symm.trans (congrArg (fun a : Fields => a.word i) h))
      exact ((congrFun ((RAMSerialization.wordBits _).apply_symm_apply
        (fun j => bs (.inr (i,j)))) j).symm).trans (congrFun (congrArg (RAMSerialization.wordBits _) e) j)
  · rintro rfl
    exact fieldsOfBits_packBits t

/-- Distinct table labels have distinct fixed-width bit patterns. -/
theorem packBits_injective {m g n : ℕ} : Function.Injective (packBits (m := m) (g := g) (n := n)) := by
  intro a b he
  have ha := (unpack_bits_iff (t := a) (bs := packBits a)).mpr rfl
  have hb := (unpack_bits_iff (t := b) (bs := packBits a)).mpr he
  exact Option.some.inj (ha.symm.trans hb)

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteOutputWriter

/-!
# Writing finite-field values in the literal universal machine

An accepting command enters a fixed output routine. It writes the numbered field code
backwards, moving the head to the left. At the final tick it writes the first cell and
halts with the head on that cell. The routine overwrites the entire output word even
when the work tape initially holds arbitrary data.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FieldTape

open VPVNP.RAMTape VPVNP.UniversalMachine Turing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0012 (lookup_signed encodeRow)

variable {Q F : Type*} [Fintype Q] [Fintype F] [Field F]

/-- Logical states and the field output writer's descending cell counter. -/
abbrev State (Q F : Type*) [Fintype F] := Q ⊕ (F × Fin (Fintype.card F))

private noncomputable def mark (a : F) (i : ℕ) : Bool :=
  decide (i = (Fintype.equivFin F a).val)

private noncomputable def symbol (a : F) (i : ℕ) : Symbol :=
  if mark a i then 2 else 0

private def lastCell (F : Type*) [Fintype F] [Nonempty F] : Fin (Fintype.card F) :=
  ⟨Fintype.card F - 1, by have := Fintype.card_pos (α := F); omega⟩

private def liftCommand (v : F) (x y : Symbol) : Command Q → Command (State Q F)
  | .halt true => .next (.inr (v, lastCell F)) x 0 y 0
  | .halt false => .halt false
  | .next r a d b e => .next (.inl r) a d b e

private def liftChoices (v : F) (x y : Symbol) : Choices Q → Choices (State Q F)
  | .stop => .stop
  | .one a => .one (liftCommand v x y a)
  | .two a b => .two (liftCommand v x y a) (liftCommand v x y b)

private noncomputable def writerRows (code : Control Q) (weight : Q → F) : Control (State Q F)
  | .inl q, x, y => liftChoices (weight q) x y (code q x y)
  | .inr (v,i), x, _ =>
    if i.val = 0 then .one (.halt true) else
      .one (.next (.inr (v, ⟨i.val - 1, by omega⟩)) x 0 (symbol v i.val) 1)

private noncomputable def finalMark : State Q F → Bool
  | .inl _ => false
  | .inr (v,_) => mark v 0

/-- A literal program for a finite branching control with an arbitrary field weight on each
accepting instruction. Two occupied branch slots always count separately. -/
noncomputable abbrev machine (start : Q) (code : Control Q) (weight : Q → F) : Program :=
  TeamTape.table (.inl start) (writerRows code weight) finalMark

private noncomputable def physical (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : F :=
  FPath.paths F (machine start code weight) ticks (running (.inl start) q t u)

private noncomputable def nextValue (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) : Command (State Q F) → F
  | .halt true => FPath.decodeWord F fun i =>
      decide (((u.write (if finalMark q then 2 else 0)).right₀.nth i.val).val = 2)
  | .halt false => 0
  | .next r a d b e => physical start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem next_eq (start : Q) (code : Control Q) (weight : Q → F)
    (ticks : ℕ) (q : State Q F) (t u : Tape Symbol) (cmd : Command (State Q F)) :
    FPath.paths F (machine start code weight) ticks
      (advance (running (.inl start) q t u) (TeamTape.signedInstruction (.inl start) (finalMark q) cmd)) =
        nextValue start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b <;> cases ticks <;>
      simp [FPath.paths, FPath.output, TeamTape.signedInstruction, nextValue, instruction, advance, updateTape, running]

private theorem physical_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : State Q F) (t u : Tape Symbol) : physical start code weight (ticks + 1) q t u =
      match writerRows code weight q t.head u.head with
      | .stop => 0
      | .one a => nextValue start code weight ticks q t u a
      | .two a b => nextValue start code weight ticks q t u a + nextValue start code weight ticks q t u b := by
  have h := running_state_ge_two (.inl start) q t u
  have h₁ : (running (.inl start) q t u).state.val ≠ 1 := by omega
  have h₀ : (running (.inl start) q t u).state.val ≠ 0 := by omega
  unfold physical
  rw [FPath.paths.eq_def]
  simp only [h₀, h₁, ite_false, machine, lookup_signed]
  cases writerRows code weight q t.head u.head <;> simp only [encodeRow, next_eq]

omit [Field F] in
private theorem mark_eq_code (v : F) (i : Fin (Fintype.card F)) :
    mark v i.val = FPath.code F v i := by
  simp [mark, FPath.code, Fin.ext_iff]

omit [Field F] in
private theorem bit_symbol (v : F) (k : ℕ) : decide ((symbol v k).val = 2) = mark v k := by
  unfold symbol
  cases mark v k <;> rfl

private theorem written (start : Q) (code : Control Q) (weight : Q → F) (v : F) (i : ℕ)
    (hi : i < Fintype.card F) (t u : Tape Symbol) (ticks : ℕ) (hc : i + 1 ≤ ticks)
    (tail : ∀ k, i+1+k < Fintype.card F → u.right.nth k = symbol v (i+1+k)) :
    physical start code weight ticks (.inr (v, ⟨i, hi⟩)) t u = v := by
  induction i generalizing t u ticks with
  | zero =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, ite_true, nextValue, finalMark]
    refine Eq.trans ?_ (FPath.decodeWord_code F v)
    congr 1
    funext j
    rw [← mark_eq_code]
    change decide (((u.write (symbol v 0)).right₀.nth j.val).val = 2) = mark v j.val
    rcases j with ⟨k,hk⟩
    cases k with
    | zero => simpa [Tape.right₀, Tape.write] using bit_symbol v 0
    | succ k =>
      have ht : u.right.nth k = symbol v (k+1) := by
        simpa only [Nat.zero_add, Nat.add_comm 1 k] using tail k (by omega)
      simpa only [Tape.right₀, ListBlank.nth_succ, ListBlank.tail_cons, Tape.write, ht] using
        bit_symbol v (k+1)
  | succ i ih =>
    obtain ⟨fuel, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : ticks ≠ 0)
    rw [physical_step]
    simp only [writerRows, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one, nextValue, update_stay]
    apply ih _ _ _ _ (by omega)
    intro k hk
    change ((u.write (symbol v (i+1))).move .left).right.nth k = symbol v (i+1+k)
    cases k with
    | zero => simp [Tape.move, Tape.write]
    | succ k =>
      simpa only [Tape.move, Tape.write, ListBlank.nth_succ, ListBlank.tail_cons,
        Nat.add_succ, Nat.succ_add] using tail k (by omega)

/-- Field-valued path sum of the actual universal machine in a named original state. -/
noncomputable def value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : F := physical start code weight ticks (.inl q) t u

/-- Continuation value of a logical command. A valid accepting halt returns its field weight. -/
noncomputable def after (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (q : Q) (t u : Tape Symbol) : Command Q → F
  | .halt b => if b then weight q else 0
  | .next r a d b e => value start code weight ticks r (updateTape t a d) (updateTape u b e)

private theorem lift_value (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ)
    (h : Fintype.card F ≤ ticks) (q : Q) (t u : Tape Symbol) (cmd : Command Q) :
    nextValue start code weight ticks (.inl q) t u (liftCommand (weight q) t.head u.head cmd) =
      after start code weight ticks q t u cmd := by
  cases cmd with
  | next => rfl
  | halt b =>
    cases b with
    | false => rfl
    | true =>
      simp only [liftCommand, nextValue, update_stay, after, ite_true]
      have pos := Fintype.card_pos (α := F)
      exact written start code weight (weight q) _ (lastCell F).isLt t u ticks
        (by dsimp [lastCell]; omega) (fun k hk => by dsimp [lastCell] at hk; omega)

/-- One logical tick has its prescribed weighted continuations as long as the fixed field
output trailer fits the remaining clock. -/
theorem value_step (start : Q) (code : Control Q) (weight : Q → F) (ticks : ℕ) (q : Q)
    (t u : Tape Symbol) (h : Fintype.card F ≤ ticks) :
    value start code weight (ticks+1) q t u =
      match code q t.head u.head with
      | .stop => 0
      | .one a => after start code weight ticks q t u a
      | .two a b => after start code weight ticks q t u a + after start code weight ticks q t u b := by
  unfold value
  rw [physical_step]
  simp only [writerRows]
  cases code q t.head u.head <;> simp only [liftChoices, lift_value start code weight ticks h]

/-- An ordinary deterministic run retains its exact step count and every subsequent path
weight. This includes runs that leave no time to finish an output. -/
theorem runs_value {code : Control Q} {n q t u q' x y} (h : Runs code n q t u q' x y)
    (start : Q) (weight : Q → F) (fuel : ℕ) :
    value start code weight (fuel+n) q t u = value start code weight fuel q' x y := by
  induction h with
  | nil => rfl
  | cons hs _ ih =>
    rw [Nat.add_succ, value, physical_step]
    simp only [writerRows, hs, liftChoices, liftCommand, nextValue]
    exact ih

/-- Executing the prefixed program inside the finite-field processor reads the entire word,
including its own literal transition table. -/
theorem initial_value (start : Q) (code : Control Q) (weight : Q → F) (payload : Word) :
    let raw := programPrefix (machine start code weight) ++ payload
    FPath.U F raw.get = value start code weight (raw.length^100) start
      (Tape.mk₁ (raw.map fun b => if b then 2 else 1)) (Tape.mk₁ []) := by
  intro raw
  rw [FPath.U_eq_paths, List.ofFn_get]
  simp only [raw, decode_programPrefix, Option.elim_some]
  have he := initial_eq_running (Sum.inl start : State Q F) (writerRows code weight) raw
  change FPath.paths F (machine start code weight)
    (raw.length^100) (initial (compile (Sum.inl start) (writerRows code weight)) raw) = _
  rw [he]
  rfl

end FieldTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkCut

/-!
# Cutting charged cables and inserting profile networks

A selected cable gives two new slots, one at each of its old endpoint sites.
Imposing equality on the slots recovers the original contraction. Consequently
a sum that realizes the joint wire equality may be inserted even when the
selected cables previously carried selector bits.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Network

open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)

/-- Each selected cable has one exposed source slot and one exposed destination slot. -/
abbrev CutPorts (S : Finset N.Edge) := ↥S ⊕ ↥S

/-- Both exposed slots have the original cable's full bit width. -/
abbrev cutWidths (S : Finset N.Edge) : N.CutPorts S → ℕ :=
  Sum.elim (fun e => N.width e.val) (fun e => N.width e.val)

/-- The exterior of the selected cables. It keeps every old site, other
cable, external port, and location. -/
noncomputable def cut (S : Finset N.Edge) :
    Network D (P ⊕ N.CutPorts S) (Sum.elim bits (N.cutWidths S)) where
  Site := N.Site
  Edge := {e : N.Edge // e ∉ S}
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src e := N.src e.val
  dst e := N.dst e.val
  width e := N.width e.val
  attach := Sum.elim N.attach (Sum.elim (fun e => N.src e.val) (fun e => N.dst e.val))
  position := N.position
  in_ball := N.in_ball

variable {R : Type*} [CommSemiring R]

/-- The local tables in the exterior. At a loop, the old table reads one
index; the equality of the two new slots enforces their common value. -/
noncomputable def cutTables (S : Finset N.Edge) (table : N.Tables R) : (N.cut S).Tables R :=
  fun v a x => table v (fun e =>
    if h : e.val ∈ S then
      if hs : N.src e.val = v then x ⟨.inr (.inl ⟨e.val, h⟩), hs⟩
      else x ⟨.inr (.inr ⟨e.val, h⟩), e.property.resolve_left hs⟩
    else a ⟨⟨e.val, h⟩, e.property⟩) (fun p => x ⟨.inl p.val, p.property⟩)

/-- The joint equality tensor on the cut ends, including the empty cut. -/
noncomputable def cutEquality (S : Finset N.Edge) (s : Ports (N.cutWidths S)) : R :=
  if (fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e)) then 1 else 0

private def doubled (S : Finset N.Edge) (a : ∀ e : ↥S, Fin (N.width e.val) → Bool) :
    Ports (N.cutWidths S) := joinedPorts a a

private theorem sum_cutEquality (S : Finset N.Edge) (f : Ports (N.cutWidths S) → R) :
    (∑ s, f s * N.cutEquality S s) = ∑ a, f (N.doubled S a) := by
  let half := (e : ↥S) → Fin (N.width e.val) → Bool
  let split : Ports (N.cutWidths S) ≃ half × half :=
    Equiv.sumPiEquivProdPi (fun i : N.CutPorts S => Fin (N.cutWidths S i) → Bool)
  calc
    _ = ∑ q, f (split.symm q) * (if q.1 = q.2 then 1 else 0) :=
      Fintype.sum_equiv split _ _ fun s => by
        rw [split.symm_apply_apply]
        have hcond : ((fun e : ↥S => s (.inl e)) = (fun e : ↥S => s (.inr e))) ↔
            (split s).1 = (split s).2 := Iff.rfl
        by_cases h : (split s).1 = (split s).2
        · simp only [cutEquality, ite_eq_left h, ite_eq_left (hcond.mpr h)]
        · simp only [cutEquality, ite_eq_right h, ite_eq_right (fun he => h (hcond.mp he))]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.sum_eq_single a]
      · simp
        apply congrArg f
        funext i
        cases i <;> rfl
      · intro b _ hne
        simp [Ne.symm hne]
      · simp

/-- Equality on all selected cable ends contracts to exactly one shared
assignment per cable in the original graph. -/
theorem value_cut (S : Finset N.Edge) (table : N.Tables R) (x : Ports bits) :
    N.value table x =
      ∑ s, (N.cut S).value (N.cutTables S table) (joinedPorts x s) * N.cutEquality S s := by
  rw [N.sum_cutEquality S]
  let split : N.Assignment ≃ (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment :=
    Equiv.piEquivPiSubtypeProd (fun e : N.Edge => e ∈ S) (fun e => Fin (N.width e) → Bool)
  let weight := fun (a : (∀ e : ↥S, Fin (N.width e.val) → Bool) × (N.cut S).Assignment) =>
    ∏ v, (N.cut S).read (N.cutTables S table) a.2 (joinedPorts x (N.doubled S a.1)) v
  calc
    _ = ∑ a, weight a := by
      unfold Network.value
      refine Fintype.sum_equiv split _ weight ?_
      intro a
      apply Finset.prod_congr rfl
      intro v _
      change table v _ _ = table v _ _
      congr 1
      funext e
      by_cases he : e.val ∈ S
      · by_cases hs : N.src e.val = v <;> simp [he, hs, joinedPorts, doubled, split] <;> rfl
      · simp [he, split]; rfl
    _ = _ := Fintype.sum_prod_type weight

/-- Replacing any finite set of cables of a finite pack by a joint profile
identity preserves its full tensor on every old external assignment. -/
theorem value_replace {J : Type*} [Fintype J] (S : Finset N.Edge) (table : N.Tables R)
    (profile : J → Network D (N.CutPorts S) (N.cutWidths S))
    (entry : ∀ j, (profile j).Tables R)
    (identity : ∀ s, N.cutEquality S s = ∑ j, (profile j).value (entry j) s)
    (x : Ports bits) :
    N.value table x = ∑ j, ((N.cut S).sew (profile j)).value
      ((N.cut S).sewTables (profile j) (N.cutTables S table) (entry j)) x := by
  rw [N.value_cut S table]
  simp only [identity, value_sew, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  funext j
  congr 1
  exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

end Crossing.Network

end BorderVNP
end Computability
end OAI

end
