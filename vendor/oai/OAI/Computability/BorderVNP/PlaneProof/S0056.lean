module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0046
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import OAI.Computability.BorderVNP.PlaneProof.S0038
public import OAI.Computability.BorderVNP.PlaneProof.S0048
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import OAI.Computability.BorderVNP.PlaneProof.S0028

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkBundle

/-!
# Inserting a paid crossing at a matched group of cable intervals

At every axis, the chosen old cable intervals contain exactly one terminal
word's worth of bits. Their public order is used at both ends. The wiring below
reads these words at the physical histogram network's terminals, then sews
one hook to each retained old slot. The reversal flag can vary per cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening

open Crossing
open scoped BigOperators Classical

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}

/-- A matched group, with a common public order for the bits on both ends of each axis. -/
structure Bundle (N : Network D P bits) (S : Finset N.Edge) (w : ℕ) where
  /-- The canonical crossing direction of a matched interval. -/
  axis : ↥S → Fin D
  /-- Whether the source endpoint hooks to the positive terminal. -/
  positive : ↥S → Bool
  /-- Public concatenation order on all matched interval bits of a direction. -/
  order : ∀ d, (Σ e : {e : ↥S // axis e = d}, Fin (N.width e.val.val)) ≃ Fin w

namespace Bundle

variable {S : Finset N.Edge} {w : ℕ} (b : Bundle N S w)

/-- Canonical terminal to which each old slot is connected. -/
def terminal : N.CutPorts S → Fin D × Bool :=
  Sum.elim (fun e => (b.axis e, b.positive e)) (fun e => (b.axis e, !b.positive e))

private def locatePart (p : Fin D × Bool) (t : Σ e : {e : ↥S // b.axis e = p.1}, Fin (N.width e.val.val)) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) := by
  let e := t.1.val
  have hd : b.axis e = p.1 := t.1.property
  by_cases h : b.positive e = p.2
  · exact ⟨⟨.inl e, Prod.ext hd h⟩, t.2⟩
  · have hn : (!b.positive e) = p.2 := by
      cases he : b.positive e <;> cases hp : p.2 <;> simp_all
    exact ⟨⟨.inr e, Prod.ext hd hn⟩, t.2⟩

/-- Locate a particular bit at a canonical terminal among its incident old slots. -/
def locate (p : Fin D × Bool) (k : Fin w) :
    Σ q : {q : N.CutPorts S // b.terminal q = p}, Fin (N.cutWidths S q.val) :=
  b.locatePart p ((b.order p.1).symm k)

/-- Gather old interval words into the ordered words read by the histogram network. -/
def gather (s : Ports (N.cutWidths S)) (p : Fin D × Bool) (k : Fin w) : Bool :=
  let loc := b.locate p k
  s loc.1.val loc.2

/-- Reading the common ordinal at a terminal retrieves the correctly oriented old slot. -/
theorem gather_order (s : Ports (N.cutWidths S)) (e : ↥S) (k : Fin (N.width e.val))
    (side : Bool) :
    b.gather s (b.axis e, side) (b.order (b.axis e) ⟨⟨e, rfl⟩, k⟩) =
      if b.positive e = side then s (.inl e) k else s (.inr e) k := by
  let t : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) := ⟨⟨e,rfl⟩, k⟩
  let read := fun z : Σ u : {u : ↥S // b.axis u = b.axis e}, Fin (N.width u.val.val) =>
    let loc := b.locatePart (b.axis e, side) z
    s loc.1.val loc.2
  change read ((b.order (b.axis e)).symm ((b.order (b.axis e)) t)) = _
  refine (congrArg read ((b.order (b.axis e)).symm_apply_apply t)).trans ?_
  let readSlot := fun z : Σ q : {q : N.CutPorts S // b.terminal q = (b.axis e, side)},
        Fin (N.cutWidths S q.val) => s z.1.val z.2
  by_cases hs : b.positive e = side
  · rw [ite_eq_left hs]
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inl e, Prod.ext rfl hs⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc
  · rw [ite_eq_right hs]
    have hn : (!b.positive e) = side := by cases he : b.positive e <;> cases side <;> simp_all
    have hloc : b.locatePart (b.axis e, side) t = ⟨⟨.inr e, Prod.ext rfl hn⟩, k⟩ := by
      simp [locatePart, t, hs]
    exact congrArg readSlot hloc

/-- Equality of the gathered antipodal words tests exactly the joint equality
on all cut ends, irrespective of the orientation of their intervals. -/
theorem cutEquality_gather {K : Type*} [Field K] (s : Ports (N.cutWidths S)) :
    N.cutEquality S s = antipodalTensor K D w (b.gather s) := by
  have hiff : ((fun e : ↥S => s (.inl e)) = fun e : ↥S => s (.inr e)) ↔
      ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true) := by
    constructor
    · intro h i
      funext k
      obtain ⟨⟨⟨e, he⟩, t⟩, rfl⟩ := (b.order i).surjective k
      subst i
      have hbit := congrFun (congrFun h e) t
      simp only [gather_order]
      cases b.positive e
      · simpa using hbit
      · simpa using hbit.symm
    · intro h
      funext e k
      have hbit := congrFun (h (b.axis e)) (b.order (b.axis e) ⟨⟨e,rfl⟩, k⟩)
      have eq := (b.gather_order s e k false).symm.trans
        (hbit.trans (b.gather_order s e k true))
      cases he : b.positive e
      · simpa [he] using eq
      · simpa [he] using eq.symm
  unfold Network.cutEquality antipodalTensor
  by_cases h : ∀ i : Fin D, b.gather s (i, false) = b.gather s (i, true)
  · rw [ite_eq_left (hiff.mpr h), ite_eq_left h]
  · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h]

/-- Give every selected old slot its own port at the corresponding physical
terminal of the profile network. All its internal edges and tables stay local. -/
def expose (G : Network D (Fin D × Bool) (fun _ => w)) : Network D (N.CutPorts S) (N.cutWidths S) where
  Site := G.Site
  Edge := G.Edge
  finiteSite := inferInstance
  finiteEdge := inferInstance
  src := G.src
  dst := G.dst
  width := G.width
  attach := G.attach ∘ b.terminal
  position := G.position
  in_ball := G.in_ball

/-- The terminal table concatenates the words at its attached slots. -/
def exposeTables {K : Type*} (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) : (b.expose G).Tables K := fun v a x =>
  table v a (fun p k =>
    let z := b.locate p.val k
    x ⟨z.1.val, (congrArg G.attach z.1.property).trans p.property⟩ z.2)

/-- Gathering changes only the numbering of the free bits. -/
theorem value_expose {K : Type*} [CommSemiring K] (G : Network D (Fin D × Bool) (fun _ => w))
    (table : G.Tables K) (s : Ports (N.cutWidths S)) :
    (b.expose G).value (b.exposeTables G table) s = G.value table (b.gather s) := rfl

end Bundle

/-- The actual paid identity of Definition 3.1 produces a pack replacement.
Only attained histograms are included, once each. -/
noncomputable def paidReplacement {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) : Replacement p := by
  let H := Finset.univ.image (@Profile.histogram e.count j)
  let index := (Fintype.equivFin ↥H).symm
  exact {
    cables := S
    count := Fintype.card ↥H
    profile := fun i => b.expose (e.profile j (index i).val)
    entry := fun i => b.exposeTables _ (e.profileTables j (index i).val first)
    joint := fun s => by
      rw [b.cutEquality_gather]
      simp only [Bundle.value_expose]
      rw [index.sum_comp (fun h => (e.profile j h.val).value (e.profileTables j h.val first)
        (b.gather s))]
      exact (e.profile_sum j first (b.gather s)).symm.trans (Finset.sum_coe_sort H _).symm }

/-- Every matched group of intervals can be replaced in any pack, with no
algebraic hypothesis beyond the paid crossing identity itself. -/
theorem paidReplacement_sum {K : Type*} [Field K] {m j : ℕ} (p : Pack D P bits K)
    (e : PaidIdentity K D m) (first : Fin D × Bool) (S : Finset p.layout.Edge)
    (b : Bundle p.layout S (j*m)) (x : Ports bits) :
    p.tensor x = ∑ i, ((paidReplacement p e first S b).branch i).tensor x :=
  (paidReplacement p e first S b).sum_branches x

end Shortening

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEvaluator

/-!
# The evaluator with independent substituted and live indices

Section 11 first guesses the substituted index and one assigned network term.
Only after aggregating the team's gadget and parameter counts does it read
one Fourier matrix entry. This module computes the integer path sum of these
choices and proves its reduction is the corresponding column of the matrix.
Unassigned binary index codes contribute zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open ResiduePins ResidueFourier Module
open scoped BigOperators Classical

variable {σ β ι Team Gadget E K : Type*} [Fintype σ] [Fintype β] [Fintype ι]
    [Fintype Team] [Fintype Gadget] [Field E] [Field K] [Fintype K]
    {p H q b pinBits : ℕ} [Fact p.Prime] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- A fully assigned term supplies each individual unary use bit and each
team's count of every fixed gadget position. -/
structure Tally (Team Param Gadget : Type*) (b : ℕ) where
  /-- Selected parameter powers, separated by substituted batch. -/
  powers : Team → Param → Fin b → Bool
  /-- Occurrence counts for gadget entries, including zero-valued entries. -/
  counts : Team → Gadget → ℕ

/-- Sum the parameter exponents across the teams exactly once. -/
noncomputable def Tally.exponents (t : Tally Team σ Gadget b) : σ →₀ ℕ :=
  ∑ team, batchExponent (t.powers team)

/-- Reconstruct the coefficient of a fully assigned term from the scalar subtotals. -/
noncomputable def Tally.coefficient (values : Gadget → E) (t : Tally Team σ Gadget b) : E :=
  ∏ g, values g ^ (∑ team, t.counts team g)

/-- The finite integer evaluation mode for a supplied live pin. Its physical
branches choose the row, assigned term, interpolation grid, and threshold. -/
noncomputable def evaluationMode (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (projection : β → K →ₗ[ZMod p] ZMod p)
    (g : ι → MvPolynomial (Option σ) E) (values : Gadget → E)
    {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (q : ℕ)
    (codec : PinCodec (Index β σ H) pinBits) (h : Index β σ H) : ℤ :=
  ∑ bin, (codec.decode bin).elim 0 (fun i => ∑ path, ∑ guess : EntryChoices σ K p,
    let t := assigned i path
    entryBranch B φ enc projection q g (t.coefficient values) t.exponents i h guess)

/-- For every live pin, reduction of the full evaluation mode is the sum
of the selected entries of the actual substituted row polynomials. The
coordinate advice is independent of all expansion and pin guesses. -/
theorem evaluationMode_reduction (B : Basis β (ZMod p) E) (φ : E →ₐ[ZMod p] K)
    (enc : K ≃ Fin (Fintype.card K)) (g : ι → MvPolynomial (Option σ) E)
    (hq : 0 < q) (hwidth : (q - 1) * ∑ t, (g t).totalDegree < Fintype.card Kˣ)
    (values : Gadget → E) {Path : Index β σ H → Type*} [∀ i, Fintype (Path i)]
    (assigned : ∀ i, Path i → Tally Team σ Gadget b) (codec : PinCodec (Index β σ H) pinBits) :
    ∃ projection : β → K →ₗ[ZMod p] ZMod p, ∀ h,
      (evaluationMode B φ enc projection g values assigned q codec h : ZMod p) =
        ∑ i, pinEntry (entryWeight p B H q hq g) i h
          (∑ path, MvPolynomial.monomial (assigned i path).exponents
            ((assigned i path).coefficient values)) := by
  obtain ⟨projection, _, correct⟩ := exists_entry_reader (σ := σ) (ι := ι) B φ enc
  refine ⟨projection, fun h => ?_⟩
  rw [evaluationMode, codec.sum_decode]
  simp only [map_sum, pinEntry_monomial, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun path _ => ?_
  simpa only [Int.cast_sum] using
    (correct H q hq g hwidth ((assigned i path).coefficient values)
      (assigned i path).exponents i h).symm

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenNetworkHost

/-!
# Charging an actual profile replacement in the product host

Only the selected, charged intervals are removed. The retained exterior
includes all old local and uncharged wires. Every hook and every wire of
the inserted profile (including its selectors) is added to the charge.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Crossing
open scoped BigOperators Classical

variable {H : Type*} [PseudoMetricSpace H] {D : ℕ} {P : Type*} {bits : P → ℕ}

/-- Total width-weighted length of the designated charged wires at their host sites. -/
noncomputable def chargedLength (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) : ℝ :=
  ∑ e, if charged e then (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0

/-- Cost of the selected old segments before a joint replacement. -/
noncomputable def selectedLength (N : Network D P bits) (place : N.Site → H)
    (S : Finset N.Edge) : ℝ :=
  ∑ e : ↥S, (N.width e.val : ℝ) * dist (place (N.src e.val)) (place (N.dst e.val))

/-- The actual retained endpoint of a hook. -/
noncomputable def oldEndpoint (N : Network D P bits) (S : Finset N.Edge) (place : N.Site → H)
    (i : N.CutPorts S) := place ((N.cut S).attach (.inr i))

/-- Charge every new hook and profile cable, and inherit the old mask on the exterior. -/
def profileCharges (N : Network D P bits) (S : Finset N.Edge)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (charged : N.Edge → Bool) :
    ((N.cut S).sew G).Edge → Bool :=
  Sum.elim (fun _ => true) (Sum.elim (fun e => charged e.val) (fun _ => true))

/-- Exact accounting for the network that computes a profile summand. -/
theorem chargedLength_replace (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) =
      chargedLength N place charged - selectedLength N place S +
        (placedCost G sites + hookCost G sites (oldEndpoint N S place)) := by
  let old := fun e : N.Edge => if charged e then
    (N.width e : ℝ) * dist (place (N.src e)) (place (N.dst e)) else 0
  let sides : ↥S ⊕ {e : N.Edge // e ∉ S} ≃ N.Edge := Equiv.sumCompl (fun e => e ∈ S)
  have hsplit := sides.sum_comp old
  rw [Fintype.sum_sum_type] at hsplit
  change (∑ e : ↥S, old e.val) + (∑ e : {e : N.Edge // e ∉ S}, old e.val) = ∑ e, old e at hsplit
  have hsel : (∑ e : ↥S, old e.val) = selectedLength N place S := by
    unfold selectedLength
    exact Finset.sum_congr rfl fun e _ => by simp [old, hc e.val e.property]
  rw [hsel] at hsplit
  unfold chargedLength
  change (∑ e : N.CutPorts S ⊕ ({e : N.Edge // e ∉ S} ⊕ G.Edge), _) = _
  rw [Fintype.sum_sum_type]
  conv_lhs => rhs; rw [Fintype.sum_sum_type]
  change hookCost G sites (oldEndpoint N S place) +
    ((∑ e : {e : N.Edge // e ∉ S}, old e.val) + placedCost G sites) =
    (∑ e, old e) - selectedLength N place S + _
  linarith only [hsplit]

/-- A fractional profile saving (including its hooks) subtracts that same
fraction of the selected old length from the total charged length of the pack. -/
theorem chargedLength_replace_le (N : Network D P bits) (place : N.Site → H)
    (charged : N.Edge → Bool) (S : Finset N.Edge) (hc : ∀ e ∈ S, charged e = true)
    (G : Network D (N.CutPorts S) (N.cutWidths S)) (sites : G.Site → H)
    {ν : ℝ} (hs : placedCost G sites + hookCost G sites (oldEndpoint N S place) ≤
      (1 - ν) * selectedLength N place S) :
    chargedLength ((N.cut S).sew G) (Sum.elim place sites) (profileCharges N S G charged) ≤
      chargedLength N place charged - ν * selectedLength N place S := by
  rw [chargedLength_replace N place charged S hc]
  linarith only [hs]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverLorentzCompact

/-!
# Compact reduction for the congruence groups

The matrices found by Minkowski have determinants in a fixed finite interval.
For each determinant and congruence residue choose one integral quaternion with
these invariants. Division by this fixed representative gives a norm-one
integral unit at the required level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

open Matrix Set
open scoped Matrix

private theorem norm_bounded {x : Order} {g : Mat} (hg : g.det = 1)
    (h : ∀ i j, |(split x*g) i j| ≤ 3) : |norm x| ≤ 18 := by
  have hmul (a b c d : Fin 2) : |(split x*g) a b * (split x*g) c d| ≤ 9 := by
    rw [abs_mul]
    exact le_trans (mul_le_mul (h a b) (h c d) (abs_nonneg _) (by norm_num)) (by norm_num)
  have habs : |(norm x : ℝ)| ≤ 18 := calc
    _ = |(split x*g).det| := by rw [Matrix.det_mul, hg, mul_one, det_split]
    _ ≤ _ := by
      rw [Matrix.det_fin_two]
      exact (abs_sub _ _).trans (by linarith [hmul 0 0 1 1,hmul 0 1 1 0])
  exact_mod_cast habs

private theorem norm_unit_factor {x₀ x z : Order} (l : ℕ) (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hz : x = x₀ + ((7:ℤ)^l * norm x₀) • z) :
    ∃ u : gamma l, x₀ * (u.val : Order) = x := by
  let a := atDepth l (star x₀*z)
  have hstar : x₀*star x₀ = QuaternionAlgebra.coe (norm x₀) := by
    rw [QuaternionAlgebra.mul_star_eq_coe]
    congr 1
    rcases x₀ with ⟨r,i,j,k⟩
    simp only [QuaternionAlgebra.star_mk, QuaternionAlgebra.mk_mul_mk, norm]
    ring
  have hmul : x₀ * a = x := by
    rw [hz]
    simp only [a,atDepth,mul_add,mul_one,mul_smul_comm,← mul_assoc x₀ (star x₀),
      hstar, QuaternionAlgebra.coe_mul_eq_smul, smul_smul]
  have ha : norm a = 1 := by
    have h := congrArg norm hmul
    rw [norm_mul,he] at h
    exact (mul_eq_left₀ h0).1 h
  exact ⟨⟨normUnit a ha, ha, _,rfl⟩,hmul⟩

private def modCoords (m : ℕ) (x : Order) : Fin 4 → ZMod m :=
  fun i => (↑(![x.re, x.imI, x.imJ, x.imK] i) : ZMod m)

private theorem common_factor {l m : ℕ} {x₀ x : Order} (h0 : norm x₀ ≠ 0)
    (he : norm x = norm x₀) (hm : (7:ℤ)^l * norm x₀ ∣ (m:ℤ))
    (hr : modCoords m x₀ = modCoords m x) : ∃ u : gamma l, x₀*(u.val : Order) = x := by
  have h (i : Fin 4) : (m:ℤ) ∣
      (![x.re, x.imI, x.imJ, x.imK] i - ![x₀.re, x₀.imI, x₀.imJ, x₀.imK] i) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).1
    exact congrFun hr i
  obtain ⟨r,hr⟩ := hm.trans (h 0)
  obtain ⟨i,hi⟩ := hm.trans (h 1)
  obtain ⟨j,hj⟩ := hm.trans (h 2)
  obtain ⟨k,hk⟩ := hm.trans (h 3)
  exact norm_unit_factor l h0 he (z := ⟨r,i,j,k⟩) (QuaternionAlgebra.ext
    (by change x.re = x₀.re + (7^l * norm x₀)*r; linarith only [show x.re - x₀.re = _ from hr])
    (by change x.imI = x₀.imI + (7^l * norm x₀)*i; linarith only [show x.imI - x₀.imI = _ from hi])
    (by change x.imJ = x₀.imJ + (7^l * norm x₀)*j; linarith only [show x.imJ - x₀.imJ = _ from hj])
    (by change x.imK = x₀.imK + (7^l * norm x₀)*k; linarith only [show x.imK - x₀.imK = _ from hk]))

/-- A single compact set meets every left orbit of the represented level group in `SL₂(ℝ)`. -/
theorem exists_compact_representatives (l : ℕ) :
    ∃ K : Set (Matrix.SpecialLinearGroup (Fin 2) ℝ), IsCompact K ∧
      ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℝ, ∃ u : gamma l, gammaSL l u * g ∈ K := by
  classical
  let m := 7^l * Nat.factorial 18
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.factorial_pos _))
  have : NeZero m := ⟨hm⟩
  let Good := {x : Order // x ≠ 0 ∧ |norm x| ≤ 18}
  let key (x : Good) : Icc (-18:ℤ) 18 × (Fin 4 → ZMod m) :=
    (⟨norm x.val, abs_le.mp x.2.2⟩, modCoords m x.val)
  let rep (t : range key) := t.2.choose
  have hrep (t : range key) : key (rep t) = t.val := t.2.choose_spec
  let box : Set Mat := Set.pi univ (fun _ => Set.pi univ (fun _ => Icc (-3:ℝ) 3))
  have hc : IsCompact box := isCompact_univ_pi (fun _ => isCompact_univ_pi (fun _ => isCompact_Icc))
  let S : Set Mat := ⋃ t : range key, (fun y : Mat => (split (rep t).val)⁻¹ * y) '' box
  have hS : IsCompact S := isCompact_iUnion (fun t => hc.image (by fun_prop :
    Continuous fun y : Mat => (split (rep t).val)⁻¹ * y))
  refine ⟨Subtype.val ⁻¹' S, Matrix.SpecialLinearGroup.isClosedEmbedding_val.isCompact_preimage hS,?_⟩
  intro g
  obtain ⟨x,hx,hb⟩ := exists_bounded_translate g.val g.property
  let w : Good := ⟨x,hx,norm_bounded g.property hb⟩
  let t : range key := ⟨key w,w,rfl⟩
  let x₀ := (rep t).val
  have hnorm : norm x₀ = norm x := congrArg (fun t => t.1.val) (hrep t)
  have hr : modCoords m x₀ = modCoords m x := congrArg Prod.snd (hrep t)
  have hn : norm x₀ ≠ 0 := fun h => (rep t).2.1 (eq_zero_of_norm_eq_zero _ h)
  have hdvd : norm x₀ ∣ (Nat.factorial 18 : ℤ) := by
    apply Int.dvd_natCast.mpr
    have ha : (norm x₀).natAbs ≤ 18 := by
      have hh : ((norm x₀).natAbs : ℤ) ≤ 18 := by simpa only [Int.natCast_natAbs] using (rep t).2.2
      exact_mod_cast hh
    exact Nat.dvd_factorial (Int.natAbs_pos.mpr hn) ha
  obtain ⟨u,hu⟩ := common_factor hn hnorm.symm (m := m) (l := l)
    (by simpa only [m,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] using
      mul_dvd_mul_left ((7:ℤ)^l) hdvd) hr
  refine ⟨u, mem_iUnion.mpr ⟨t, split x * g.val, ?_, ?_⟩⟩
  · exact fun i _ j _ => abs_le.mp (hb i j)
  · have hu' := congrArg split hu
    rw [map_mul] at hu'
    change (split x₀)⁻¹ * (split x * g.val) = split u.val.val * g.val
    rw [← hu',← mul_assoc,← mul_assoc,Matrix.nonsing_inv_mul,one_mul]
    rw [det_split,isUnit_iff_ne_zero]
    exact_mod_cast hn

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverHeckeDenominators

/-!
# Denominators and congruence levels in the quaternion frame motions

The rational element of §5.2 and its inverse have denominator seven. Products
add denominator exponents, and conjugation can use the denominator twice.
Consequently the images of level `l+2a` under such conjugation land in level `l`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.Frame

open Matrix BorderVNP.Hecke
open scoped Matrix

/-- Multiplying a motion and its inverse by `7^a` gives integral quaternions. -/
def Clears (g : SL) (a : ℕ) : Prop :=
  (∃ x : Order, (7:ℝ)^a • (g : Mat) = split x) ∧
    (∃ y : Order, (7:ℝ)^a • ((g⁻¹ : SL) : Mat) = split y)

/-- Inversion preserves the same denominator exponent. -/
theorem Clears.inv {g : SL} {a : ℕ} (h : Clears g a) : Clears g⁻¹ a :=
  ⟨h.2, by simpa using h.1⟩

/-- Multiplying motions adds the two denominator exponents. -/
theorem Clears.mul {g h : SL} {a b : ℕ} (hg : Clears g a) (hh : Clears h b) :
    Clears (g*h) (a+b) := by
  rcases hg with ⟨⟨s,hs⟩,⟨s',hs'⟩⟩
  rcases hh with ⟨⟨t,ht⟩,⟨t',ht'⟩⟩
  refine ⟨⟨s*t, ?_⟩, ⟨t'*s', ?_⟩⟩
  · change (7:ℝ)^(a+b) • ((g : Mat)*(h : Mat)) = _
    rw [map_mul,← hs,← ht,pow_add,smul_mul_assoc,mul_smul_comm,smul_smul]
  · rw [_root_.mul_inv_rev]
    change (7:ℝ)^(a+b) • (((h⁻¹:SL):Mat)*((g⁻¹:SL):Mat)) = _
    rw [map_mul,← ht',← hs',pow_add,smul_mul_assoc,mul_smul_comm,smul_smul,mul_comm ((7:ℝ)^a)]

/-- The lattice elements and their inverses are integral. -/
theorem clears_lattice (d : ℕ) {g : SL} (hg : g ∈ (gammaSL d).range) : Clears g 0 := by
  obtain ⟨u, rfl⟩ := hg
  refine ⟨⟨u.val.val, by simp; rfl⟩, ⟨u⁻¹.val.val, ?_⟩⟩
  rw [pow_zero,one_smul,← map_inv]
  rfl

/-- The denominator of the elliptic quaternion and its conjugate is at most seven. -/
theorem clears_elliptic : Clears elliptic 1 := by
  refine ⟨⟨_, by simpa using elliptic_numerator⟩, ⟨⟨-5,0,0,-2⟩, ?_⟩⟩
  rw [pow_one]
  change (7:ℝ) • (((rotation _)⁻¹ : SL) : Mat) = _
  rw [← rotation_neg]
  have h := elliptic_numerator
  ext i j
  have he := congrArg (fun M : Mat => M i j) h
  fin_cases i <;> fin_cases j <;> simp [elliptic,rotation,split, neg_div] at he ⊢ <;> linarith

/-- The level represented in the frame group. -/
noncomputable abbrev lattice (d : ℕ) : Subgroup SL := (gammaSL d).range

private theorem split_depth (d : ℕ) (b : Order) :
    split (atDepth d b) = 1 + (7:ℝ)^d • split b := by
  simp only [atDepth,map_add,map_one,map_zsmul]
  ext i j
  simp [← Int.cast_smul_eq_zsmul ℝ]

/-- Two occurrences of the denominator suffice for conjugation of every element of
the deeper congruence subgroup. -/
theorem conjugate_lattice {g : SL} {a : ℕ} (hg : Clears g a) (d : ℕ)
    {u : SL} (hu : u ∈ lattice (d+2*a)) : g*u*g⁻¹ ∈ lattice d := by
  obtain ⟨v,rfl⟩ := hu
  obtain ⟨⟨s,hs⟩,⟨t,ht⟩⟩ := hg
  obtain ⟨_, b, hb⟩ := v.property
  let x := atDepth d (s*b*t)
  have hm : split x = ((g * gammaSL (d+2*a) v * g⁻¹ : SL) : Mat) := by
    change split (atDepth d (s*b*t)) = (g : Mat) * split v.val.val * ((g⁻¹ : SL) : Mat)
    rw [hb,split_depth,split_depth,map_mul,map_mul,← hs,← ht]
    have h1 : (g : Mat) * ((g⁻¹ : SL) : Mat) = 1 := congrArg (fun a : SL => (a : Mat)) (mul_inv_cancel g)
    simp only [mul_add, add_mul, mul_one, h1, smul_mul_assoc, mul_smul_comm, smul_smul]
    congr 1
    rw [pow_add, two_mul, pow_add]
  have hn : norm x = 1 := by
    have hd := det_split x
    rw [hm,(g * gammaSL (d+2*a) v * g⁻¹).property] at hd
    exact_mod_cast hd.symm
  exact ⟨⟨normUnit x hn,hn,s*b*t,rfl⟩,Subtype.ext hm⟩

/-- A chosen Hecke step uses just one denominator seven. -/
theorem clears_step (i : Cosets (intersection (lattice 1) elliptic)) :
    Clears (step (lattice 1) elliptic i) 1 := by
  exact clears_elliptic.mul (clears_lattice 1 i.out.property)

/-- A motion sampled from the j-fold operator uses denominator at most `7^j`. -/
theorem clears_motion (j : ℕ) (w : Fin j → Cosets (intersection (lattice 1) elliptic)) :
    Clears (motion (step (lattice 1) elliptic) j w) j := by
  induction j with
  | zero => exact clears_lattice 1 (Subgroup.one_mem _)
  | succ j ih => exact (ih _).mul (clears_step _)

/-- The subgroup indexing the Hecke branches has finite index for a motion with denominator seven. -/
theorem finite_intersection_of_clears {g : SL} (hg : Clears g 1) :
    Finite (Cosets (intersection (lattice 1) g)) := by
  let e : gamma 1 ≃* lattice 1 := MonoidHom.ofInjective (gammaSL_injective 1)
  let S := (gamma 3).subgroupOf (gamma 1)
  have hs : S.FiniteIndex := by
    constructor
    change tileCount 3 ≠ 0
    rw [tileCount_eq 1]
    exact mul_ne_zero (by norm_num) tileCount_two_bounds.1.ne'
  have hm : (S.map e.toMonoidHom).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S e.surjective
  have hle : S.map e.toMonoidHom ≤ intersection (lattice 1) g := by
    rintro _ ⟨a, ha, rfl⟩
    change g * gammaSL 1 a * g⁻¹ ∈ lattice 1
    apply conjugate_lattice hg 1
    exact ⟨⟨a.val,ha⟩, rfl⟩
  let : (intersection (lattice 1) g).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Both correspondence indices for the specific quaternion are finite. -/
theorem finite_elliptic_indices :
    Finite (Cosets (intersection (lattice 1) elliptic)) ∧
      Finite (Cosets (intersection (lattice 1) elliptic⁻¹)) :=
  ⟨finite_intersection_of_clears clears_elliptic, finite_intersection_of_clears clears_elliptic.inv⟩

/-- Any larger common denominator exponent also clears the motion. -/
theorem Clears.mono {g : SL} {a b : ℕ} (h : Clears g a) (hle : a ≤ b) : Clears g b := by
  obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le hle
  have hc {M : Mat} {s : Order} (hs : (7:ℝ)^a • M = split s) :
      ∃ x : Order, (7:ℝ)^(a+c) • M = split x := by
    refine ⟨(7:ℤ)^c • s, ?_⟩
    rw [map_zsmul, ← hs, ← Int.cast_smul_eq_zsmul ℝ, smul_smul, pow_add]
    push_cast
    rw [mul_comm]
  exact ⟨h.1.elim fun _ hs => hc hs, h.2.elim fun _ hs => hc hs⟩

/-- Mapping a lattice and motion through a homomorphism preserves finiteness of
the set of Hecke branches, including when the map has a central kernel. -/
theorem finite_map_branches {G P : Type*} [Group G] [Group P] (Γ : Subgroup G) (z : G)
    (p : G →* P) [Finite (Cosets (intersection Γ z))] :
    Finite (Cosets (intersection (Γ.map p) (p z))) := by
  let S := intersection Γ z
  have hq : Finite (Γ ⧸ S) := Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel S)
  have hs : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  have hm : (S.map (p.subgroupMap Γ)).FiniteIndex :=
    Subgroup.FiniteIndex.map_of_surjective S (p.subgroupMap_surjective Γ)
  have hle : S.map (p.subgroupMap Γ) ≤ intersection (Γ.map p) (p z) := by
    rintro _ ⟨a, ha, rfl⟩
    change p z * p a.val * (p z)⁻¹ ∈ Γ.map p
    exact ⟨z*a.val*z⁻¹,ha,by simp⟩
  let : (intersection (Γ.map p) (p z)).FiniteIndex := Subgroup.finiteIndex_of_le hle
  exact Finite.of_equiv _ (QuotientGroup.quotientRightRelEquivQuotientLeftRel _).symm

/-- Projection from the double cover to the actual projective frame group. -/
abbrev project : SL →* Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ :=
  QuotientGroup.mk' (Subgroup.center SL)

/-- The integral lattice and its projective image are countable. -/
theorem countable_projective_lattice (d : ℕ) : Countable ((lattice d).map project) := by
  let : Countable Order := (QuaternionAlgebra.equivProd (2:ℤ) 0 3).injective.countable
  let : Countable Orderˣ := Units.val_injective.countable
  let : Countable (lattice d) := (gammaSL d).rangeRestrict_surjective.countable
  exact (project.subgroupMap_surjective _).countable

/-- Finite degree of both projective frame correspondences for the quaternion. -/
theorem finite_projective_indices :
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic))) ∧
    Finite (Cosets (intersection ((lattice 1).map project) (project elliptic)⁻¹)) := by
  have h₁ := finite_elliptic_indices.1
  have h₂ := finite_elliptic_indices.2
  exact ⟨finite_map_branches _ _ project, by
    rw [← map_inv]
    exact finite_map_branches _ _ project⟩

/-- Every sample in the projective frame correspondence lifts to a rational motion
with both denominators bounded by the common averaging length exponent. -/
theorem lift_projective_sample (n : ℕ)
    (s : Samples (Cosets (intersection ((lattice 1).map project) (project elliptic))) n) :
    ∃ g : SL, Clears g n ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) s.1.val s.2 := by
  let I := Cosets (intersection ((lattice 1).map project) (project elliptic))
  have letters (i : I) : ∃ g : SL, Clears g 1 ∧
      project g = step ((lattice 1).map project) (project elliptic) i := by
    obtain ⟨v,hv,e⟩ := i.out.property
    exact ⟨elliptic*v,clears_elliptic.mul (clears_lattice 1 hv),by rw [map_mul,e]; rfl⟩
  have words (j : ℕ) (w : Fin j → I) : ∃ g : SL, Clears g j ∧ project g =
      motion (step ((lattice 1).map project) (project elliptic)) j w := by
    induction j with
    | zero => exact ⟨1, clears_lattice 1 (Subgroup.one_mem _), map_one project⟩
    | succ j ih =>
      obtain ⟨g,hg,eg⟩ := ih (Fin.tail w)
      obtain ⟨v,hv,ev⟩ := letters (w 0)
      exact ⟨g*v,hg.mul hv,by rw [map_mul,eg,ev]; rfl⟩
  obtain ⟨g,h,e⟩ := words s.1.val s.2
  exact ⟨g,h.mono (Nat.le_of_lt_succ s.1.isLt),e⟩

end Cover.Frame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckEnumeration

/-!
# Listing all tile addresses using congruence digits

Lemma 5.1 can be implemented without a visited-address dictionary. Each
first-layer tile has a fixed representative, and each subsequent digit is a
triple modulo seven. Repeated seventh powers of a fixed depth-two table give
all these digits. All multiplications in the listing algorithm take place
modulo the final level.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- Raise to the seventh power once per congruence level. -/
def seventhIterate {M : Type*} [Monoid M] : ℕ → M → M
  | 0, x => x
  | n+1, x => (seventhIterate n x)^7

private theorem map_seventh {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (n : ℕ) (x : M) : f (seventhIterate n x) = seventhIterate n (f x) := by
  induction n <;> simp [seventhIterate, *]

/-- Enumerate the products of a first-layer table and `d` successive digit
tables. Each stage computes the digit powers once and shares them among all
prefixes. -/
def expandDigits {M : Type*} [Monoid M] (first digits : List M) : ℕ → List M
  | 0 => first
  | d+1 =>
    let layer := digits.map (seventhIterate d)
    (expandDigits first digits d).flatMap (fun x => layer.map (x * ·))

private theorem expand_map {M N : Type*} [Monoid M] [Monoid N] (f : M →* N)
    (a b : List M) (d : ℕ) :
    (expandDigits a b d).map f = expandDigits (a.map f) (b.map f) d := by
  induction d with
  | zero => rfl
  | succ d h =>
    simp only [expandDigits, List.map_flatMap, ← h, List.flatMap_map, List.map_map,
      Function.comp_def, map_mul, map_seventh]

/-- The length of the list is the initial count times the radix to the number
of digit levels. -/
theorem expand_length {M : Type*} [Monoid M] (a b : List M) (d : ℕ) :
    (expandDigits a b d).length = a.length * b.length^d := by
  induction d with
  | zero => simp [expandDigits]
  | succ d h =>
    simp only [expandDigits, List.length_flatMap, List.length_map]
    change (List.map (Function.const M b.length) (expandDigits a b d)).sum = _
    rw [List.map_const, List.sum_replicate, h, nsmul_eq_mul, Nat.cast_id, pow_succ, mul_assoc]

/-- The finite table of first-layer representatives, fixed for every instance. -/
noncomputable def firstTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftFirst r).val)

/-- The 343 fixed depth-two lifts used to form higher congruence digits. -/
noncomputable def digitTable : List Orderˣ := by
  classical
  exact Finset.univ.toList.map (fun r => (liftBase 0 r).val)

/-- The initial table has exactly one entry per first-layer tile. -/
theorem first_length : firstTable.length = tileCount 2 := by
  classical
  rw [tileCount,Subgroup.relIndex,← leading_kernel 0,Subgroup.index_ker,Nat.card_eq_fintype_card]
  simp [firstTable]

/-- The branching number of the enumerator is exactly seven cubed. -/
theorem digit_length : digitTable.length = 7^3 := by
  classical
  simp [digitTable,Layer]

private theorem lift_by_power (d : ℕ) (r : Layer) : ∃ x : gamma (d+2),
    x.val = seventhIterate d (liftBase 0 r).val ∧ (leading (d+1) x).toAdd = r := by
  induction d with
  | zero =>
    exact ⟨liftBase 0 r,rfl,congrArg Multiplicative.toAdd (leading_surj 0 (.ofAdd r)).choose_spec⟩
  | succ d ih =>
    obtain ⟨x,hx,hl⟩ := ih
    let a := coefficient (d+2) x
    have ha : x.val.val = atDepth (d+2) a := coefficient_spec _ x
    obtain ⟨b,hb,hr⟩ := depth_seventh (d+1) a
    let y : gamma (d+3) := ⟨x.val^7, by rw [Units.val_pow_eq_pow_val,norm_pow,x.2.1,one_pow],
      b,by rw [Units.val_pow_eq_pow_val,ha,hb]⟩
    have hc : coefficient (d+3) y = b := by
      apply atDepth_inj
      rw [← coefficient_spec]
      change (↑(x.val^7) : Order) = atDepth (d+3) b
      rw [Units.val_pow_eq_pow_val,ha,hb]
    refine ⟨y, by change x.val^7 = _; rw [hx]; rfl, ?_⟩
    change residues (coefficient (d+3) y) = r
    rw [hc,residues_congr hr]
    exact hl

private theorem integral_list_complete (d : ℕ) (g : gamma 1) :
    ∃ x ∈ expandDigits firstTable digitTable d, x⁻¹*g.val ∈ gamma (d+2) := by
  classical
  induction d with
  | zero =>
    let r := (leading 0).rangeRestrict g
    let s := liftFirst r
    have h : leading 0 s = leading 0 g :=
      congrArg Subtype.val ((leading 0).rangeRestrict_surjective r).choose_spec
    have hn := ((leading 0).eq_iff.mp h.symm)
    rw [leading_kernel] at hn
    exact ⟨s.val,List.mem_map.mpr ⟨r,by simp,rfl⟩,hn⟩
  | succ d ih =>
    obtain ⟨x,hx,hr⟩ := ih
    let r : gamma (d+2) := ⟨x⁻¹*g.val,hr⟩
    let v := (leading (d+1) r).toAdd
    obtain ⟨u,hu,hl⟩ := lift_by_power d v
    have he : leading (d+1) r = leading (d+1) u := by
      exact Multiplicative.toAdd.injective hl.symm
    have hn := (leading (d+1)).eq_iff.mp he
    rw [leading_kernel] at hn
    refine ⟨x*u.val, List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨u.val, ?_, rfl⟩⟩, ?_⟩
    · exact List.mem_map.mpr ⟨(liftBase 0 v).val, List.mem_map.mpr ⟨v,by simp,rfl⟩, hu.symm⟩
    · change u.val⁻¹*(x⁻¹*g.val) ∈ gamma (d+3) at hn
      simpa only [mul_inv_rev,mul_assoc] using hn

/-- Reduce an integral quaternion unit to the four coordinates at the given level. -/
def coordinates (l : ℕ) : Orderˣ →* Address l :=
  (reduce l).toMonoidHom.comp (Units.coeHom Order)

/-- The listing algorithm, reducing before any instance-dependent product is
taken. The two finite input tables are absolute constants. -/
noncomputable def listAddresses (d : ℕ) : List (Address (d+2)) :=
  expandDigits (firstTable.map (coordinates (d+2))) (digitTable.map (coordinates (d+2))) d

/-- All actual tile addresses occur in the output list. -/
theorem listAddresses_complete (d : ℕ) (t : Deck (d+2)) :
    ((deckAddress (d+2) t : (Address (d+2))ˣ) : Address (d+2)) ∈ listAddresses d := by
  classical
  obtain ⟨g,rfl⟩ := QuotientGroup.mk'_surjective ((gamma (d+2)).subgroupOf (gamma 1)) t
  obtain ⟨x,hx,hr⟩ := integral_list_complete d g
  have hm : x ∈ gamma 1 := by
    have ht := gamma_le_one (d+1) hr
    have hu := (gamma 1).mul_mem g.2 ((gamma 1).inv_mem ht)
    simpa using hu
  let y : gamma 1 := ⟨x,hm⟩
  have he : addressHom (d+2) g = addressHom (d+2) y := by
    apply (addressHom (d+2)).eq_iff.mpr
    rw [addressHom_ker]
    exact hr
  unfold listAddresses
  rw [← expand_map]
  exact List.mem_map.mpr ⟨x,hx,congrArg Units.val he.symm⟩

/-- The output list has exactly one entry per tile. -/
theorem listAddresses_length (d : ℕ) : (listAddresses d).length = tileCount (d+2) := by
  rw [listAddresses,expand_length,List.length_map,List.length_map,first_length,digit_length,
    tileCount_eq d,mul_comm]

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckProductRoute

/-!
# Paths in the product tile graph

The single-factor cubic word bound of Lemma 5.1 gives a path in the product
host by using one coordinate at a time, as required by §5.3.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover

/-- A generator in one surface factor, acting trivially on all others. -/
def productStep (q l : ℕ) (letter : Fin q × gamma 1) : Fin q → Deck l :=
  fun i => if i = letter.1 then (letter.2 : Deck l) else 1

private theorem block_value (q l : ℕ) (i j : Fin q) (w : List (gamma 1)) :
    ((w.map (fun s => productStep q l (j,s))).prod) i =
      if i = j then (w.prod : Deck l) else 1 := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Pi.mul_apply, productStep, ih]
    by_cases h : i = j <;> simp [h]

private theorem blocks_value (q l : ℕ) (ws : Fin q → List (gamma 1))
    (factors : List (Fin q)) (hd : factors.Nodup) (i : Fin q) :
    (((factors.flatMap fun j => (ws j).map fun s => (j,s)).map (productStep q l)).prod) i =
      if i ∈ factors then ((ws i).prod : Deck l) else 1 := by
  induction factors with
  | nil => simp
  | cons j js ih =>
    simp only [List.flatMap_cons, List.map_append, List.prod_append, Pi.mul_apply,
      List.map_map,Function.comp_def, block_value, ih hd.of_cons]
    by_cases h : i = j
    · subst i
      simp [(List.nodup_cons.mp hd).1]
    · simp [h]

/-- In the product of `q` covers at level `d+2`, a path of at most
`q*(1+3*d³)` fixed one-coordinate generators joins any two tiles. -/
theorem product_deck_diameter (q d : ℕ) (start target : Fin q → Deck (d+2)) :
    ∃ w : List (Fin q × gamma 1), (∀ s ∈ w, s.2.val ∈ routingGenerators) ∧
      w.length ≤ q*(1+3*d^3) ∧ start * (w.map (productStep q (d+2))).prod = target := by
  classical
  choose ws hgen hlen hprod using (fun i => deck_diameter d (start i) (target i))
  let factors := (Finset.univ : Finset (Fin q)).toList
  refine ⟨factors.flatMap (fun j => (ws j).map fun s => (j,s)), ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨j,_,hh⟩ := List.mem_flatMap.mp ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hh
    exact hgen _ _ hs
  · rw [List.length_flatMap]
    simp only [List.length_map]
    have hh := List.sum_le_sum (l := factors) (g := Function.const _ (1+3*d^3))
      (fun i _ => hlen i)
    simpa only [List.map_const,List.sum_replicate,factors,Finset.length_toList,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] using hh
  · funext i
    rw [Pi.mul_apply, blocks_value q (d+2) ws factors Finset.univ.nodup_toList]
    simpa [factors] using hprod i

end Cover

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBooleanPhysical

/-! # The physical degree and entry types of a Boolean verifier network -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.BooleanLayout

open VPVNP.BooleanTranscript
open scoped Classical

variable {X W J : Type} {s : ℕ} [Fintype X] [Fintype W] [Fintype J]
variable (c : Circuit (X ⊕ W) s) (weighted : J → W)

/-- Every wire carries a single bit and every physical site has degree at most three. -/
theorem trivalent : (layout c weighted).network.Trivalent := by
  refine ⟨fun _ => rfl, fun v => ?_⟩
  unfold Crossing.Network.bitDegree
  convert degree_bound c weighted v using 2
  ext e
  rcases e with i | ⟨e,b⟩
  · simp [Layout.incident]
  · cases b <;> simp [Layout.incident]

/-- There is one distinct physical site per designated weight. -/
def weightSite : J ↪ (layout c weighted).Site where
  toFun j := .inl (.inr (.inr (.inr j)))
  inj' := by intro i j h; simpa using h

/-- The unique occurrence wire at a unary weight site. -/
noncomputable def weightEdge (j : J) : (layout c weighted).Edge :=
  .inr ((layout c weighted).slots.symm ⟨.inr (.inr (.inr j)), (0 : Fin 1)⟩)

/-- The occurrence wire enters the weight site. -/
theorem weightEdge_dst (j : J) :
    (layout c weighted).network.dst (weightEdge c weighted j) = weightSite c weighted j := by
  simp [weightEdge, weightSite, Layout.network]
  rfl

variable {R : Type*} [CommSemiring R] (weight : J → Bool → R)

/-- The only value at a weighted site is its weight applied to its single incident bit. -/
theorem weight_table (j : J) (a p) :
    (layout c weighted).tables (factor c weight) (weightSite c weighted j) a p =
      weight j (a ⟨weightEdge c weighted j, Or.inr (weightEdge_dst c weighted j)⟩ 0) := rfl

/-- Every entry at every other physical vertex is zero or one. -/
theorem other_tables_zero_one (v : (layout c weighted).Site)
    (hv : ∀ j, v ≠ weightSite c weighted j) (a p) :
    (layout c weighted).tables (factor c weight) v a p = 0 ∨
      (layout c weighted).tables (factor c weight) v a p = 1 := by
  rcases v with t | (u | (i | u))
  · exact factor_zero_one c weight t (fun j h => hv j (congrArg Sum.inl h)) _
  · cases u with
    | inl x => simp only [Layout.tables]; split <;> simp
    | inr w => exact Or.inr rfl
  · rcases i with ⟨u,i⟩
    simp only [Layout.tables]
    split <;> simp
  · exact Or.inr rfl

end ParseBatch.BooleanLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchKeyPins

/-! # Physical pins of concatenated binary keys -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

/-- Pointwise functions commute with binary field concatenation. -/
theorem map_prepend {α β : Type*} {a w : ℕ} (f : α → β)
    (high : Fin a → α) (low : Fin w → α) :
    f ∘ prepend high low = prepend (f ∘ high) (f ∘ low) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- Pointwise evaluation commutes with packing all three fields. -/
theorem map_bits {α β : Type*} {a w : ℕ} (f : α → β) (high : Fin a → α) (tag : α)
    (low : Fin w → α) : f ∘ bits high tag low = bits (f ∘ high) (f tag) (f ∘ low) := by
  simp only [bits, map_prepend]
  congr 1
  funext i
  exact Fin.cases rfl (fun _ => rfl) i

/-- The physical high-field pins are a left inverse to packing the high field. -/
theorem high_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ highPin w = high := by
  induction a with
  | zero => exact Subsingleton.elim ..
  | succ a ih =>
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    exact congrFun (ih (fun k => high k.succ)) j

/-- The physical low-field pins are a left inverse to packing the low field. -/
theorem low_prepend {α : Type*} {a w : ℕ} (high : Fin a → α) (low : Fin w → α) :
    prepend high low ∘ lowPin a = low := by
  induction a with
  | zero => rfl
  | succ a ih =>
    funext j
    exact congrFun (ih (fun k => high k.succ)) j

/-- All payload pins of a packed record read its original payload. -/
theorem selectedPayload_bits {a w : ℕ} (address : Fin a → Bool) (tag : Bool)
    (payload : Fin w → Bool) : selectedPayload a id (bits address tag payload) = payload := by
  funext j
  exact congrFun (low_prepend address (Fin.cons tag payload)) j.succ

/-- Every position of a concatenation has either a high-field or a low-field source. -/
theorem forall_prepend {α : Type*} {a w : ℕ} (P : α → Prop)
    (high : Fin a → α) (low : Fin w → α) (hh : ∀ i, P (high i)) (hl : ∀ j, P (low j)) :
    ∀ k, P (prepend high low k) := by
  induction a with
  | zero => exact hl
  | succ a ih => exact Fin.cases (hh 0) (ih (fun k => high k.succ) (fun k => hh k.succ))

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRowFrame

/-!
# Physical Boolean frame for the rows of a parse block

The first output flag tests the canonical encoding, the record interval, and the label
of the root. The second flag identifies rows that emit child reads. The six output
words give the two addresses and their expected layer/state payloads. The raw inputs
remain available to the other parts of the batched verifier for leaf and weight checks.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VerifierNetwork ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

private def eqWord {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) : Expr ι :=
  (wordLE a b).and (wordLE b a)

private theorem eqWord_eval {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι) (z : ι → Bool) :
    (eqWord a b).eval z = true ↔ wordValue z a = wordValue z b := by
  simp only [eqWord, StatementCircuit.Expr.eval, wordLE_eval, Bool.and_eq_true, decide_eq_true_eq]
  exact le_antisymm_iff.symm

private theorem eqWord_size {ι : Type*} {w : ℕ} (a b : Fin w → Expr ι)
    (ha : ∀ k, (a k).size ≤ 1) (hb : ∀ k, (b k).size ≤ 1) :
    (eqWord a b).size ≤ 30*w+3 := by
  have h := wordLE_size a b (by decide : 1 ≤ 1) ha hb
  have h' := wordLE_size b a (by decide : 1 ≤ 1) hb ha
  simp only [eqWord, StatementCircuit.Expr.size]
  omega

/-- Actual AND/OR/NOT check on one raw row, including the fixed state at index zero. -/
def localFlag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    Expr (BitSlot (recordWidth m g n)) :=
  let w := workingWidth m g n
  let root := if u.val = 0 then
    (eqWord (rawWord w 1) (constWord w d.val)).and (eqWord (rawWord w 0) (constWord w h.val))
    else .const true
  let inside := wordLE (rawWord w 1) (constWord w ((2*d.val - u.val)/2))
  (rawFormat m g n).and (inside.and root)

/-- The three local tests hold exactly when this row is a canonical label, fits in
its interval, and has the prescribed layer and state if it is at the root. -/
theorem localFlag_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : BitSlot (recordWidth m g n) → Bool) :
    (localFlag m d h u).eval z = true ↔
      ∃ t, unpack m g n (fieldsOfBits z) = some t ∧ u.val + 2*depth t < 2*d.val+1 ∧
        (u.val = 0 → depth t = d.val ∧ state t = h) := by
  let w := workingWidth m g n
  have hw : recordWidth m g n ≤ w := by dsimp [w, workingWidth]; omega
  have hW := workingWidth_bound m g n
  have hidx := u.isLt
  have hd := d.isLt
  have hg := h.isLt
  have layer := rawWord_value hw 1 z
  have parent := rawWord_value hw 0 z
  change wordValue z (rawWord w 1) = (fieldsOfBits z).layer at layer
  change wordValue z (rawWord w 0) = (fieldsOfBits z).parent at parent
  have cb := constWord_value z w ((2*d.val-u.val)/2) (by dsimp [w]; omega)
  have cd := constWord_value z w d.val (by dsimp [w]; omega)
  have ch := constWord_value z w h.val (by dsimp [w]; omega)
  have payload {t : GrammarLabel (Fin m × Bool) (Fin g) n} (ht : unpack m g n (fieldsOfBits z) = some t) :
      (fieldsOfBits z).layer = depth t ∧ (fieldsOfBits z).parent = (state t).val := by
    rw [unpack_eq_some_iff.mp ht]
    rcases t with t | ⟨a,i,b,j,k⟩ <;> exact ⟨rfl,rfl⟩
  change ((rawFormat m g n).and ((wordLE (rawWord w 1) (constWord w ((2*d.val-u.val)/2))).and
    (if u.val = 0 then (eqWord (rawWord w 1) (constWord w d.val)).and
      (eqWord (rawWord w 0) (constWord w h.val)) else .const true))).eval z = true ↔ _
  by_cases hu : u.val = 0
  · simp only [hu, ite_true, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, eqWord_eval, layer, parent, cd, ch, true_implies,
      Nat.sub_zero, Nat.zero_add] at cb ⊢
    rw [cb]
    constructor
    · rintro ⟨⟨t,ht⟩, hl, he, hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨t,ht,by omega, by omega, Fin.ext (hS.symm.trans hs)⟩
    · rintro ⟨t,ht,hl,he,hs⟩
      obtain ⟨hL,hS⟩ := payload ht
      exact ⟨⟨t,ht⟩, by omega, hL.trans he, hS.trans (congrArg Fin.val hs)⟩
  · simp only [hu, ite_false, StatementCircuit.Expr.eval, Bool.and_eq_true, rawFormat_eval,
      wordLE_eval, decide_eq_true_eq, layer, cb, and_true, false_implies]
    constructor
    · rintro ⟨⟨t, ht⟩, hle⟩
      have hh := (payload ht).1
      exact ⟨t, ht, by omega⟩
    · rintro ⟨t, ht, hle⟩
      have hh := (payload ht).1
      exact ⟨⟨t,ht⟩, by omega⟩

private theorem localFlag_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    (localFlag m d h u).size ≤ 300*(workingWidth m g n + 1)^2 := by
  let w := workingWidth m g n
  have raw (a : Fin 6) (i : Fin w) : ((rawWord (v := recordWidth m g n) w a i).size) ≤ 1 :=
    (rawWord_size ..).le
  have con (a : ℕ) (i : Fin w) : ((constWord w a i : Expr (BitSlot (recordWidth m g n))).size) ≤ 1 := le_rfl
  have hf : (rawFormat m g n).size ≤ 165*w+40 := rawFormat_size ..
  have hi := wordLE_size _ _ (by decide : 1 ≤ 1) (raw 1) (con ((2*d.val-u.val)/2))
  have hd := eqWord_size _ _ (raw 1) (con d.val)
  have hh := eqWord_size _ _ (raw 0) (con h.val)
  change _ ≤ 300*(w+1)^2
  unfold localFlag
  split <;> simp only [StatementCircuit.Expr.size] <;> nlinarith

/-- The outputs for one row. Words are ordered as left and right address/layer/state
triples, with the most significant bit first. -/
def rowExpressions {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1)) :
    BitSlot (workingWidth m g n) → Expr (BitSlot (recordWidth m g n))
  | .inl false => localFlag m d h u
  | .inl true => .input (.inl false)
  | .inr (k,j) => requestWordExpr m g n u.val k j

/-- Parallel local frame over one tree's entire block, taking the raw record bits as its inputs. -/
noncomputable def rowFrame {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    Frame (Fin (2*d.val+1) × BitSlot (recordWidth m g n))
      (Fin (2*d.val+1) × BitSlot (workingWidth m g n)) :=
  (Frame.initial id).step fun (t : Fin (2*d.val+1) × BitSlot (workingWidth m g n)) =>
    (rowExpressions m d h t.1 t.2).rename (fun i => (t.1,i))

/-- Each row is read directly from its own physical bits. -/
theorem rowFrame_eval {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) (i : BitSlot (workingWidth m g n)) :
    (rowFrame m d h).eval z (u,i) = (rowExpressions m d h u i).eval (fun j => z (u,j)) := by
  simp [rowFrame]

/-- The frame's format/interval/root output is equivalent to the exact local conditions. -/
theorem rowFrame_valid {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl false) = true ↔
      ∃ t, unpack m g n (fieldsOfBits fun j => z (u,j)) = some t ∧
        u.val + 2*depth t < 2*d.val+1 ∧ (u.val = 0 → depth t = d.val ∧ state t = h) := by
  rw [rowFrame_eval]
  exact localFlag_eval ..

/-- The second flag is the raw row's binary-production tag. -/
theorem rowFrame_tag {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool) :
    (rowFrame m d h).eval z (u,.inl true) = z (u,.inl false) :=
  rowFrame_eval ..

/-- The selected word on a checked production has the exact address, layer, or state
of the appropriate child. -/
theorem rowFrame_requestWords {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) (u : Fin (2*d.val+1))
    (z : Fin (2*d.val+1) × BitSlot (recordWidth m g n) → Bool)
    (a : Fin n) (v i j : Fin g) (b : Fin a.val)
    (hz : unpack m g n (fieldsOfBits fun k => z (u,k)) = some (.inr ⟨a,v,b,i,j⟩)) (k : Fin 6) :
    value (fun t => (rowFrame m d h).eval z (u,.inr (k,t))) = requestValues u.val a b i j k := by
  simp only [rowFrame_eval]
  exact requestWordExpr_eval u.val (by have := u.isLt; have := d.isLt; omega) a v i j b _
    (unpack_eq_some_iff.mp hz) k

/-- The total AND/OR/NOT gate count is linear in the number of rows times a cubic
polynomial in the working width. -/
theorem rowFrame_size {n g : ℕ} (m : ℕ) (d : Fin n) (h : Fin g) :
    let w := workingWidth m g n
    (rowFrame m d h).size ≤ (2*d.val+1) * (2+6*w) * (300*(w+1)^2) := by
  let w := workingWidth m g n
  apply (Frame.step_size_le _ _ (300*(w+1)^2) ?_).trans
  · simp only [Frame.initial_size, zero_add, Fintype.card_prod, Fintype.card_fin, card_bitSlot]
    rfl
  · rintro ⟨u, flag | ⟨k,j⟩⟩ <;> rw [StatementCircuit.Expr.size_rename]
    · cases flag
      · exact localFlag_size ..
      · exact Nat.succ_le_of_lt (Nat.mul_pos (by decide) (pow_pos (Nat.succ_pos w) _))
    · exact requestWordExpr_size ..

end ParseRecords

end BorderVNP
end Computability
end OAI

end
