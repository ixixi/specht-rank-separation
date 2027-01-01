module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0059
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import Mathlib.Data.Nat.Log
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import OAI.Computability.BorderVNP.PlaneProof.S0051
public import OAI.Computability.BorderVNP.PlaneProof.S0042
public import OAI.Computability.VPVNP.VerifierMachineSplice
public import OAI.Computability.BorderVNP.PlaneProof.S0052
public import OAI.Computability.BorderVNP.PlaneProof.S0060
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0031

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBankBoxLayout

/-! # Consecutive incident cable words at a paid-term site

The incident internal cables and terminal feeders each supply a consecutive word
with a fixed one-copy width. Their widths may differ. A single affine port per
one-copy lane reads all copies from this layout. The local staging array follows
the last input bit, including at sites with no copies or no lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.PaidBox

open CellSparse Crossing Crossing.CellBox
open scoped Classical

/-- Incident cable bundles of one local tensor, including its terminal feeders. -/
abbrev Bundle {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits) (v : N.Site) :=
  {u : N.Edge // N.src u = v ∨ N.dst u = v} ⊕ {u : P // N.attach u = v}

private def bundleWidth {D : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Bundle N v → ℕ := Sum.elim (fun u => N.width u.val) (fun u => bits u.val)

/-- Fixed one-copy widths in the public site's cable order. -/
noncomputable def widths {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) (r : Fin (Fintype.card (Bundle N v))) : ℕ :=
  bundleWidth N v ((Fintype.equivFin (Bundle N v)).symm r)

/-- One-copy lane order in the staged private box. -/
noncomputable def laneOrder {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (v : N.Site) : Lane N v ≃ Fin (∑ r, widths N v r) :=
  ((Equiv.sumSigmaDistrib (fun r : Bundle N v => Fin (bundleWidth N v r))).symm.trans
    (Equiv.sigmaCongrLeft' (Fintype.equivFin (Bundle N v)))).trans finSigmaFinEquiv

variable {n : ℕ} (w : Fin n → ℕ)

/-- Fixed one-copy offset of a bundle, before scaling by the histogram multiplicity. -/
def start (r : Fin n) : ℕ := ∑ t : Fin r.val, w (Fin.castLE r.isLt.le t)

/-- Position of one one-copy lane within the concatenated input cables. -/
def src (copies : ℕ) (k : Fin (∑ r, w r)) : Port :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  ⟨copies * start w b.1 + b.2.val, w b.1, 1⟩

private def inputSlot (copies : ℕ) (i : Fin copies) (k : Fin (∑ r, w r)) :
    Fin (∑ r, copies*w r) :=
  let b := (finSigmaFinEquiv (n := w)).symm k
  finSigmaFinEquiv ⟨b.1,finProdFinEquiv (i,b.2)⟩

private theorem slot_addr {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (inputSlot w copies i k).val = (src w copies k).atBit i.val 0 := by
  simp only [inputSlot,finSigmaFinEquiv_apply,src,Port.atBit,start,Finset.mul_sum,
    finProdFinEquiv_apply_val,zero_mul,add_zero]
  ac_rfl

/-- Each source read fits strictly before the start of staging. -/
theorem src_lt {copies : ℕ} (i : Fin copies) (k : Fin (∑ r, w r)) :
    (src w copies k).atBit i.val 0 < copies * ∑ r, w r := by
  simpa only [← slot_addr,Finset.mul_sum] using (inputSlot w copies i k).isLt

/-- Input-cable storage of the stipulated copy and lane data, in cable-major order. -/
def inputBank {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool) (t : ℕ) : Bool :=
  if h : t < ∑ r, copies*w r then
    let b := (finSigmaFinEquiv (n := fun r => copies*w r)).symm ⟨t,h⟩
    let l := (finProdFinEquiv (m := copies) (n := w b.1)).symm b.2
    data l.1 (finSigmaFinEquiv ⟨b.1,l.2⟩)
  else false

set_option backward.isDefEq.respectTransparency false in
/-- Each public affine source port reads precisely its copy and lane. -/
theorem inputBank_read {copies : ℕ} (data : Fin copies → Fin (∑ r, w r) → Bool)
    (i : Fin copies) (k : Fin (∑ r, w r)) :
    inputBank w data ((src w copies k).atBit i.val 0) = data i k := by
  rw [← slot_addr, inputBank, dite_eq_left (inputSlot w copies i k).isLt]
  let b := (finSigmaFinEquiv (n := w)).symm k
  let x : Σ r, Fin (copies*w r) := ⟨b.1,finProdFinEquiv (i,b.2)⟩
  have hx := (finSigmaFinEquiv (n := fun r => copies*w r)).symm_apply_apply x
  have hi := (finProdFinEquiv (m := copies) (n := w b.1)).symm_apply_apply (i,b.2)
  simp only [Fin.eta]
  change data (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).1
    (finSigmaFinEquiv ⟨(finSigmaFinEquiv.symm (finSigmaFinEquiv x)).1,
      (finProdFinEquiv.symm ((finSigmaFinEquiv.symm (finSigmaFinEquiv x)).2)).2⟩) = _
  rw [hx]
  change data (finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).1
    (finSigmaFinEquiv ⟨b.1,(finProdFinEquiv.symm (finProdFinEquiv (i,b.2))).2⟩) = _
  rw [hi]
  exact congrArg (data i) ((finSigmaFinEquiv (n := w)).apply_symm_apply k)

set_option backward.isDefEq.respectTransparency false in
/-- Every bit in the input storage is some source bit, even with zero-width bundles. -/
theorem src_cover {copies t : ℕ} (ht : t < copies * ∑ r, w r) :
    ∃ (i : Fin copies) (k : Fin (∑ r, w r)), (src w copies k).atBit i.val 0 = t := by
  rw [Finset.mul_sum] at ht
  obtain ⟨⟨r,b⟩,hb⟩ := (finSigmaFinEquiv (n := fun r => copies*w r)).surjective (⟨t,ht⟩ : Fin _)
  obtain ⟨⟨i,l⟩,rfl⟩ := finProdFinEquiv.surjective b
  refine ⟨i, finSigmaFinEquiv ⟨r,l⟩, ?_⟩
  rw [← slot_addr]
  unfold inputSlot
  rw [(finSigmaFinEquiv (n := w)).symm_apply_apply ⟨r,l⟩]
  exact congrArg Fin.val hb

end Packing.PaidBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellProfileRecords

/-!
# Sparse records for the profile origin and its terminals

Each terminal needs one profile record. The origin reads a route-free profile
on its reference spoke and compares all selector spokes with that spoke.
The resulting record predicates equal the local physical network tables.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Profile.Cell

open CellSparse
open scoped Classical
variable {A j D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type*} [CommSemiring K]

/-- One private cell record at a terminal, with one compact feeder for each term. -/
def terminalRecord (j b : ℕ) (p : Fin A → ℕ) (s original : Port) (compact : Fin A → Port) :
    Record :=
  .profile j s (Nat.clog 2 A) (List.ofFn p) (routes A b original compact)

/-- One reference header and one whole-selector equality per terminal spoke. -/
noncomputable def originRecords (j : ℕ) (p : Fin A → ℕ) (first : P) (spokes : P → Port) :
    List Record :=
  .profile j (spokes first) (Nat.clog 2 A) (List.ofFn p) [] ::
    List.ofFn fun i : Fin (Fintype.card P) =>
      .equal j (Nat.clog 2 A) (spokes ((Fintype.equivFin P).symm i)) (spokes first)

/-- Equality of all addressed binary lanes is exactly equality of the physical selector blocks. -/
theorem equalValid_selector (bank : ℕ → Bool) (s t : Port) (j A : ℕ) :
    equalValid bank j (Nat.clog 2 A) s t ↔
      selector (A := A) (j := j) bank s = selector bank t := by
  constructor
  · intro h
    funext i l
    exact congrArg finTwoEquiv.symm (h i i.isLt l l.isLt)
  · intro h i hi l hl
    exact finTwoEquiv.symm.injective (congrFun (congrFun h (⟨i, hi⟩ : Fin j))
      (⟨l, hl⟩ : Fin (Nat.clog 2 A)))

/-- The route-free reference record checks exactly the common selector's codes and counts. -/
theorem reference_record_iff (bank : ℕ → Bool) (s : Port) (j : ℕ) (p : Fin A → ℕ) :
    profileValid bank j s (Nat.clog 2 A) (List.ofFn p) [] ↔
      ∃ w : Fin j → Fin A, decode (selector bank s) = some w ∧ histogram w = p := by
  simp only [profileValid, List.length_ofFn, List.not_mem_nil, false_implies, implies_true, and_true]
  exact (and_congr_right fun _ => histRow_iff (fun a => earlier bank s (Nat.clog 2 A) a j) p).trans
    (header_iff bank s p)

/-- Simultaneous validity of the origin's sparse records is exactly the origin table predicate. -/
theorem origin_records_iff (bank : ℕ → Bool) (j : ℕ) (p : Fin A → ℕ) (first : P)
    (spokes : P → Port) (boxes : List (List Factor)) :
    (∀ r ∈ originRecords j p first spokes, r.Valid boxes bank) ↔
      originTest (j := j) first p (fun u => selector bank (spokes u)) := by
  simp only [originRecords, List.forall_mem_cons, Record.Valid, List.forall_mem_ofFn_iff,
    reference_record_iff, equalValid_selector]
  constructor
  · rintro ⟨⟨w, hd, hp⟩, hs⟩
    have he (u : P) : selector (A := A) (j := j) bank (spokes u) = selector bank (spokes first) := by
      simpa using hs (Fintype.equivFin P u)
    refine ⟨w, ?_, hp⟩
    rw [readSpokes, ite_eq_left he]
    exact hd
  · rintro ⟨w, hd, hp⟩
    have hb := (readSpokes_eq_some_iff first _ w).1 hd
    refine ⟨⟨w, (decode_eq_some_iff _ w).2 (congrFun hb first), hp⟩, fun i => ?_⟩
    exact (congrFun hb _).trans (congrFun hb first).symm

variable (N : Fin A → Network D P bits) (place : P → EuclideanSpace ℝ (Fin D))
variable (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ) (first : P) (T : ∀ a, (N a).Tables K)
variable (y : (network N place hball j p).Assignment) (x : Ports (fun u => j * bits u))

/-- Evaluating the actual terminal table agrees with the sparse record whenever
its selector, external bundle and compact feeders address those physical ports. -/
theorem terminal_read_record (u : P) (bank : ℕ → Bool) (s original : Port)
    (compact : Fin A → Port) (boxes : List (List Factor))
    (hs : selector bank s = (assignmentEquiv N place hball j p y).1 u)
    (hf : feeders p bank compact = fun a i => (assignmentEquiv N place hball j p y).2.1 a i u)
    (hx : external (j := j) (b := bits u) bank original = x u) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inr (.inl u)) =
      if (terminalRecord j (bits u) p s original compact).Valid boxes bank then 1 else 0 := by
  change (if terminalTest p ((assignmentEquiv N place hball j p y).1 u)
      (fun a i => (assignmentEquiv N place hball j p y).2.1 a i u) (x u) then 1 else 0) = _
  rw [← hs, ← hf, ← hx]
  rw [terminalRecord, Record.Valid, terminal_record_iff]

/-- Evaluating the actual origin table agrees with its sparse row list when
the origin reads the same selector bundles at its physical spokes. -/
theorem origin_read_records (bank : ℕ → Bool) (spokes : P → Port) (boxes : List (List Factor))
    (hs : (fun u => selector bank (spokes u)) = (assignmentEquiv N place hball j p y).1) :
    (network N place hball j p).read (tables N place hball j p first T) y x (.inl ()) =
      if ∀ r ∈ originRecords j p first spokes, r.Valid boxes bank then 1 else 0 := by
  change (if originTest first p (assignmentEquiv N place hball j p y).1 then 1 else 0) = _
  rw [← hs]
  have h := origin_records_iff bank j p first spokes boxes
  by_cases ho : originTest (j := j) first p (fun u => selector bank (spokes u))
  · rw [ite_eq_left ho, ite_eq_left (h.mpr ho)]
  · rw [ite_eq_right ho, ite_eq_right (mt h.mp ho)]

end Crossing.Profile.Cell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResiduePinsFinite

/-! # One bounded extraction power for all residue matrices

The pin vector is determined by the tests alone. The extraction power used by every matrix
can be selected once from the pole bound and the finite coefficient field. Being a power of
the field cardinality makes its inverse Frobenius the identity on every coefficient.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ResiduePins

open Residue ResidueBox Module Matrix
open scoped Matrix BigOperators Classical

/-- The exact number of rows (and of columns) in (10.1). -/
theorem pin_dimension {σ β E k : Type*} [Fintype σ] [Fintype β] [Field E] [Field k]
    [Algebra k E] (B : Basis β k E) (H : ℕ) :
    Fintype.card (Index β σ H) =
      Module.finrank k E * (H + 1) ^ Fintype.card σ * (2 * H + 1) := by
  change Fintype.card (β × {e : Exponent σ // InBox H e}) = _
  rw [Fintype.card_prod, box_card, Module.finrank_eq_card_basis B]
  ac_rfl

/-- The first positive power of the ground-field cardinality above a pole budget.
The integer exponent is expressed as a power of the characteristic to use Cartier. -/
theorem exists_pin_power (p : ℕ) [Fact p.Prime] (E : Type*) [Field E] [Fintype E]
    [CharP E p] [PerfectRing E p] (D : ℕ) :
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧
      (iterateFrobeniusEquiv E p u).symm.toRingHom = RingHom.id E := by
  obtain ⟨e, _, he⟩ := FiniteField.card E p
  let m := Nat.log (Fintype.card E) D + 1
  have hpow : p ^ ((e : ℕ) * m) = Fintype.card E ^ m := by rw [he, pow_mul]
  refine ⟨(e : ℕ) * m, Nat.mul_pos e.pos (Nat.succ_pos _), ?_, ?_, ?_⟩
  · rw [hpow]
    exact Nat.lt_pow_succ_log_self Fintype.one_lt_card D
  · rw [hpow, show m = Nat.log (Fintype.card E) D + 1 from rfl, pow_succ']
    apply Nat.mul_le_mul_left
    rcases D with _ | n
    · simp
    · exact (Nat.pow_log_le_self _ n.succ_ne_zero).trans (le_max_left ..)
  · ext a
    apply (iterateFrobeniusEquiv E p ((e : ℕ) * m)).injective
    change (iterateFrobeniusEquiv E p ((e : ℕ) * m))
      ((iterateFrobeniusEquiv E p ((e : ℕ) * m)).symm a) = a ^ p ^ ((e : ℕ) * m)
    rw [RingEquiv.apply_symm_apply, hpow, FiniteField.pow_card_pow]

/-- The finite residue-pin construction of Lemma 10.1 from the coordinate Cartier formula,
one trace-one test, and a common bound on the test poles. The fixed pin and power serve every
regular polynomial of the prescribed degree, and the matrices use the identity coefficient map. -/
theorem residue_pins_of_branch {σ ι β E κ : Type*} [Fintype σ] [Fintype ι] [Fintype β]
    [Field E] [Fintype E] [Field κ]
    (p : ℕ) [Fact p.Prime] [Algebra (ZMod p) E] [CharP E p] [PerfectRing E p]
    [Algebra (ZMod p) κ] [CharP κ p] [PerfectRing κ p]
    (φ : E →+* LaurentSeries κ) (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (η₀ : LaurentSeries κ) (B : Basis β (ZMod p) E) (L D : ℕ)
    (g : ι → MvPolynomial (Option σ) E)
    (hCartier : ∀ u > 0, CartierCompatibility p φ x t η₀ u g
      (iterateFrobeniusEquiv E p u).symm.toRingHom)
    (htrace : ∃ f : Mixed σ E, tracedRes p (mixedEval φ x t f * η₀) = 1)
    (hpole : ∀ i : Index β σ (radius L (∑ j, (g j).totalDegree)),
      -(D : ℤ) ≤ (evaluate φ x t (test B i) * η₀).order) :
    let H := radius L (∑ j, (g j).totalDegree)
    let Ω := pin B H (testFunctional p φ x t η₀)
    ∃ u > 0, D < p ^ u ∧ p ^ u ≤ Fintype.card E * max D 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧ (∃ i, Ω i ≠ 0) ∧
      ∀ (A : MvPolynomial σ E), A.totalDegree ≤ L → ∀ z : ZMod p,
        0 ≤ (MvPolynomial.eval₂ φ x A).order →
        (MvPolynomial.eval₂ φ x A).coeff 0 = algebraMap (ZMod p) κ z →
        (∑ μ ∈ A.support, weights B H (p ^ u) (pow_pos (Fact.out : p.Prime).pos u) g
          (RingHom.id E) (mixedIndex (polynomialIndex μ)) (A.coeff μ)) *ᵥ Ω = z • Ω := by
  obtain ⟨u, hu, hD, hbound, hroot⟩ := exists_pin_power p E D
  obtain ⟨f, hf⟩ := htrace
  have hpin := nonzero_of_trace_one p φ x t η₀ B L g _ hCartier f hf
  have hfix (a : E) : a ^ (p^u) = a := by
    have h := (iterateFrobeniusEquiv E p u).apply_symm_apply a
    have hs : (iterateFrobeniusEquiv E p u).symm a = a := RingHom.congr_fun hroot a
    rw [hs] at h
    exact h
  refine ⟨u, hu, hD, hbound, hfix, hpin, ?_⟩
  intro A hL z hr hz
  apply polynomial_eigenvector p φ x t η₀ B L u _ g (RingHom.id E) _ A hL z hr hz
  · exact fun i => le_trans (by exact_mod_cast (neg_le_neg (by exact_mod_cast hD.le : (D : ℤ) ≤ p ^ u))) (hpole i)
  · exact (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow hu.ne' p)
  · exact hroot ▸ hCartier u hu

end ResiduePins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveBoxEliminants

/-! # Bounded eliminants for all the coordinate functions and box tests

The denominator always contains the Jacobian. Its nonvanishing removes the
singular components before elimination. Coordinate eliminants use `xᵢJ/J`,
and box eliminants use the explicitly cleared `tʲxᵅ/J`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial ResidueBox Residue.JetRing

variable {E L : Type*} [Field E] [Field L] {h : ℕ}

private theorem chart_ratio_eliminant (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (A U : MvPolynomial (Option (Fin h)) E)
    (d : ℕ) (hd : 2 ≤ d) (hg : ∀ i, (g i).totalDegree ≤ d)
    (hA : A.totalDegree ≤ d) (hB : (U * boxJacobian g).totalDegree ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hden : eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (U * boxJacobian g) ≠ 0) :
    let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x)
    ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧ Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (v A / v (U * boxJacobian g)) = 0 := by
  let T := optionEquivRight E (Fin h)
  let B := U * boxJacobian g
  let ψ := (algebraMap L (AlgebraicClosure L)).comp φ
  have simple (y : Fin h → AlgebraicClosure L) (hy : eval₂ ψ y (T B) ≠ 0) :
      (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))).det ≠ 0 := by
    let v := eval₂Hom (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y)
    have hden' : v (U * boxJacobian g) ≠ 0 :=
      fun hz => hy ((eval_parameter_coefficients ψ y B).trans hz)
    rw [map_mul, eval_boxJacobian] at hden'
    have e : (Matrix.of fun i j => eval₂ ψ y (pderiv j (T (g i)))) =
        chartJacobian (ψ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (ψ Polynomial.X) y) g := by
      ext i j
      rw [Matrix.of_apply, parameter_pderiv, eval_parameter_coefficients]
      rfl
    rw [e]
    exact right_ne_zero_of_mul hden'
  obtain ⟨Q, hQ, hW, hD, ha⟩ := nonsingular_fiber_ratio_eliminant_over_field φ (fun i => T (g i))
    (T A) (T B) hd (fun i => (parameter_totalDegree_le _).trans (hg i))
    ((parameter_totalDegree_le A).trans hA) ((parameter_totalDegree_le B).trans hB)
    (fun i m => (parameter_coeff_natDegree_le _ m).trans (hg i))
    (fun m => (parameter_coeff_natDegree_le A m).trans hA)
    (fun m => (parameter_coeff_natDegree_le B m).trans hB) (fun y _ => simple y)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  have hAx := ha x (fun i => (eval_parameter_coefficients φ x (g i)).trans (hx i))
    (fun e => hden ((eval_parameter_coefficients φ x B).symm.trans e))
  rwa [eval_parameter_coefficients φ x A, eval_parameter_coefficients φ x B] at hAx

/-- The affine coordinates of a nonsingular solution satisfy bivariate
eliminants with bounded degrees in both the coordinate and the parameter. -/
theorem chart_coordinate_eliminants (φ : Polynomial E →+* L)
    (g : Fin h → MvPolynomial (Option (Fin h)) E) (d : ℕ) (hd : 2 ≤ d)
    (hS : (∑ j, (g j).totalDegree) + 1 ≤ d) (x : Fin h → L)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0)
    (hJ : eval₂Hom (φ.comp Polynomial.C)
      (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (boxJacobian g) ≠ 0) :
    ∀ i : Fin h, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      Q.natDegree ≤ eliminantWidth (h+1) (d+1) ∧
      (∀ k, (Q.coeff k).natDegree ≤ eliminantWidth (h+1) (d+1) * d) ∧
      Q.eval₂ φ (x i) = 0 := by
  intro i
  let A := X (some i) * boxJacobian g
  have hg (j) : (g j).totalDegree ≤ d := (Finset.single_le_sum
    (fun l _ => Nat.zero_le (g l).totalDegree) (Finset.mem_univ j)).trans (Nat.le_succ _ |>.trans hS)
  have hA : A.totalDegree ≤ d := (totalDegree_mul ..).trans (by
    rw [totalDegree_X, Nat.add_comm]
    exact (Nat.add_le_add_right (boxJacobian_degree g) 1).trans hS)
  have hB : (1 * boxJacobian g).totalDegree ≤ d := by
    simpa using (boxJacobian_degree g).trans (Nat.le_succ _ |>.trans hS)
  obtain ⟨Q, hQ, hW, hD, hr⟩ := chart_ratio_eliminant φ g A 1 d hd hg hA hB x hx (by simpa using hJ)
  refine ⟨Q, hQ, hW, hD, ?_⟩
  rwa [one_mul, show A = X (some i) * boxJacobian g from rfl, map_mul, eval₂Hom_X',
    Option.elim_some, mul_div_cancel_right₀ _ hJ] at hr

/-- A uniform degree bound for the cleared coordinate and box quotients. -/
def boxEliminantInputDegree (h H S : ℕ) : ℕ := 2 + H + h * H + S

/-- Coordinate and ratio eliminants at one actual simple root, over the coefficient
field of the equations. Both degree bounds are independent of the chosen root. -/
theorem chart_box_eliminants (φ : Polynomial E →+* L) (t : Lˣ) (ht : φ Polynomial.X = t)
    (x : Fin h → L) (g : Fin h → MvPolynomial (Option (Fin h)) E) (H : ℕ)
    (hx : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) (g i) = 0)
    (hJ : (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det ≠ 0) :
    let S := ∑ i, (g i).totalDegree
    let d := boxEliminantInputDegree h H S
    let C := eliminantWidth (h+1) (d+1)
    let J := (chartJacobian (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x) g).det
    (∀ i : Fin h, ∃ R : Polynomial (Polynomial E), R ≠ 0 ∧ R.natDegree ≤ C ∧ R.eval₂ φ (x i) = 0) ∧
    (∀ e : {a : Exponent (Fin h) // InBox H a}, ∃ Q : Polynomial (Polynomial E), Q ≠ 0 ∧
      (∀ j ∈ Q.support, (Q.coeff j).natDegree ≤ C*d) ∧
      Q.eval₂ φ ((t : L) ^ (e.val none) * (∏ i, x i ^ (e.val (some i)).toNat) / J) = 0) := by
  let S := ∑ i, (g i).totalDegree
  let d := boxEliminantInputDegree h H S
  let v := eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (t : L) x)
  have hd : 2 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hS : S + 1 ≤ d := by dsimp [d, boxEliminantInputDegree]; omega
  have hg (i) : (g i).totalDegree ≤ d := (Finset.single_le_sum
    (fun j _ => Nat.zero_le (g j).totalDegree) (Finset.mem_univ i)).trans (Nat.le_succ S |>.trans hS)
  have hx' : ∀ i, eval₂Hom (φ.comp Polynomial.C) (fun j : Option (Fin h) => j.elim (φ Polynomial.X) x) (g i) = 0 :=
    ht ▸ hx
  have hjv : v (boxJacobian g) ≠ 0 := by
    change eval₂Hom _ _ (boxJacobian g) ≠ 0
    rw [eval_boxJacobian]
    exact hJ
  dsimp only
  constructor
  · intro i
    obtain ⟨Q, hQ, hW, _, hr⟩ := chart_coordinate_eliminants φ g d hd hS x hx' (ht ▸ hjv) i
    exact ⟨Q, hQ, hW, hr⟩
  · intro e
    let U : MvPolynomial (Option (Fin h)) E := X none ^ (-(e.val none)).toNat
    have hA : (boxNumerator (E := E) e.val).totalDegree ≤ d :=
      (boxNumerator_degree _ e.property).trans (by simp only [Fintype.card_fin]; dsimp [d, boxEliminantInputDegree]; omega)
    have hB : (U * boxJacobian g).totalDegree ≤ d := (boxDenominator_degree _ _ e.property).trans (by
      dsimp [d, boxEliminantInputDegree, S]; omega)
    obtain ⟨Q, hQ, _, hD, hr⟩ := chart_ratio_eliminant φ g (boxNumerator e.val) U d hd hg hA hB x hx'
      (by rw [ht, map_mul]; apply mul_ne_zero _ hjv; simp [U])
    refine ⟨Q, hQ, fun k _ => hD k, ?_⟩
    rw [ht] at hr
    exact (eval_boxRatio (φ.comp Polynomial.C) (t : L) x g e.val) ▸ hr

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueChartFormula

/-!
# The complete-intersection Cartier formula

Lemma 10.2 computes the Cartier extraction at a branch from the chart equations
and the parameter Jacobian. The equations vanish on the branch, but the
individual chart parameters may have poles. The calculation uses finite jets
over the Laurent completion, so only the time coordinate is required to be a
unit and its derivative nonzero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Residue

open BranchJet CoordinateJets JetRing ResidueBox
open scoped BranchJet Classical

variable {E κ σ : Type*} [Field E] [Field κ] [Fintype σ] [DecidableEq σ]
  (p : ℕ) [Fact p.Prime] [CharP E p] [PerfectRing E p] [CharP κ p] [PerfectRing κ p]

/-- Lemma 10.2 for one Frobenius extraction in the full chart. -/
theorem branch_formula_prime (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p 1 (mixedToLaurent f * equationProduct (p ^ 1) g) ∧
      cartier p 1 (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ := by
  let F := LaurentSeries κ
  let B := BranchJet.Ring κ p
  let Q := Combined σ κ p
  let d := p-1
  let a (i : Option σ) : F := i.elim (t : F) x
  let J : F := (chartJacobian φ a g).det
  let dt : F := LaurentSeries.derivative κ (t : LaurentSeries κ)
  let ρ := algebraMap B Q
  let ψ : F →+* B := jet p
  let τ := Units.map ψ.toMonoidHom t
  let ε := delta p x (t : F)
  let H := (∏ i, polynomialMixed (g i) ^ d) * f
  have : ExpChar Q p := expChar_of_injective_ringHom (JetRing.algebraMap_injective d) p
  have htime : (↑(Units.map ρ.toMonoidHom τ) : Q) = algebraMap F Q (t : F) + ε none := by
    change ρ (ψ (t : F)) = algebraMap F Q (t : F) + ρ (ψ (t : F) - algebraMap F B (t : F))
    rw [map_sub, IsScalarTower.algebraMap_eq F B Q]
    change _ = ρ _ + (_ - ρ _)
    abel
  obtain ⟨z, hz, htval⟩ := ambient_top_jet p 1 φ x t (Units.map ρ.toMonoidHom τ) ε htime
    (fun i => by simpa using delta_pow p x (t : F) i) (chartTop p (t : F))
    (fun b hb => by simpa using chartTop_monomial p x (t : F) ht b (by simpa using hb)) H
  refine ⟨z, ?_, ?_⟩
  · simpa only [H, equationProduct, map_mul, map_prod, map_pow, mixedToLaurent_polynomialMixed,
      pow_one, mul_comm] using hz
  have hφ : (algebraMap F Q).comp φ = ρ.comp (ψ.comp φ) := by
    rw [IsScalarTower.algebraMap_eq F B Q, jet_comp_of_perfect p φ]
    rfl
  have hx (i : σ) : algebraMap F Q (x i) + ε (some i) = ρ (ψ (x i)) + coord d i := by
    change algebraMap F Q (x i) + (ρ (ψ (x i) - algebraMap F B (x i)) + coord d i) = _
    rw [IsScalarTower.algebraMap_eq F B Q, map_sub]
    change ρ _ + (ρ _ - ρ _ + _) = _
    abel
  rw [hφ, show (fun i => algebraMap F Q (x i) + ε (some i)) =
      (fun i => ρ (ψ (x i)) + coord d i) from funext hx, ← mk_shiftMixed] at htval
  let f' := shiftMixed (ψ.comp φ) (ψ ∘ x) τ f
  have ha : (fun j : Option σ => j.elim (τ : B) (ψ ∘ x)) = ψ ∘ a := by
    funext j
    cases j <;> rfl
  have hrows : JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) =
      ψ (J ^ d) * ψ (mixedEval φ x t f) := by
    simp only [H, map_mul, map_prod, map_pow, shiftMixed_polynomialMixed, ha]
    have h := top_shiftChart_product p 1 φ ψ a g hg f'
    rw [pow_one] at h
    rw [h, shiftMixed_constant]
    exact congrArg₂ (· * ·) (map_pow ψ J d) (mixedEval_map φ ψ x t f).symm
  change (dt ^ p)⁻¹ * BranchJet.top p
    (JetRing.top d (mk d (shiftMixed (ψ.comp φ) (ψ ∘ x) τ H)) * ψ dt) =
    (mixedEval φ x t z) ^ p ^ 1 at htval
  rw [hrows, jacobian_weight p J _ dt hJ, pow_one] at htval
  have he := (frobenius F p).injective htval
  change J / dt * cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z at he
  change cartier p 1 (mixedEval φ x t f * (dt / J)) = mixedEval φ x t z * (dt / J)
  rw [← he]
  field_simp [show J ≠ 0 from hJ, show dt ≠ 0 from ht]

/-- Lemma 10.2 for every Frobenius power, with the chart Jacobian and actual
Laurent-series Cartier operator. -/
theorem branch_cartier_formula (g : σ → MvPolynomial (Option σ) E) (φ : E →+* LaurentSeries κ)
    (x : σ → LaurentSeries κ) (t : (LaurentSeries κ)ˣ)
    (hg : ∀ i, MvPolynomial.eval₂Hom φ (fun j => j.elim (t : LaurentSeries κ) x) (g i) = 0)
    (hJ : (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det ≠ 0)
    (ht : LaurentSeries.derivative κ (t : LaurentSeries κ) ≠ 0) (u : ℕ) (f : Mixed σ E) :
    let η₀ := LaurentSeries.derivative κ (t : LaurentSeries κ) /
      (chartJacobian φ (fun j => j.elim (t : LaurentSeries κ) x) g).det
    ∃ z : Mixed σ E, mixedToLaurent z =
      ambientCartier p u (mixedToLaurent f * equationProduct (p ^ u) g) ∧
      cartier p u (mixedEval φ x t f * η₀) = mixedEval φ x t z * η₀ :=
  branch_formula_iterate p g φ x t _ (branch_formula_prime p g φ x t hg hJ ht) u f

end Residue

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionVerifierInput

/-!
# Bit blocks of the full side verifier

There is a block for each terminal word, padded mode code, occupation mask
and private path. The good assignments have a unique encoding. Rejecting
other mode codes or invalid occupation masks therefore preserves the
multiplicity of the full signed path sum.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionStage

open VPVNP

variable {m d : ℕ} {w : WireStates (leastEnergy m) (2^m)} {left : Bool} {b : Fin d → Bool}

/-- Coordinates of the bit assignment passed to all of the circuit blocks. -/
abbrev Raw (f : Checkers w left b) :=
  (Fin d × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 (2*leastEnergy m))) ⊕
    (Σ i : Fin (d+1), Fin (i.val * leastEnergy m)) ⊕ (Σ i : Fin d, Fin (f i).guesses)

/-- All typed inputs and witnesses of the signed path sum. -/
abbrev Data (f : Checkers w left b) := (Fin d → Fin (2^m)) ×
  (Fin d → Fin (2*leastEnergy m)) × States d (leastEnergy m) × LocalGuesses f

/-- Terminal words, padded mode words, occupation masks and private witnesses written into the shared input. -/
noncomputable def encode (f : Checkers w left b) (g : Data f) : Raw f → Bool :=
  Sum.elim (fun t => RAMSerialization.wordBits m (g.1 t.1) t.2)
    (Sum.elim (fun t => RAMSerialization.wordBits _ ((g.2.1 t.1).castLE (Nat.le_pow_clog Nat.one_lt_two _)) t.2)
      (Sum.elim (fun t => (g.2.2.1 t.1).val t.2) (fun t => g.2.2.2 t.1 t.2)))

/-- Read the terminal words from a supplied bit assignment. -/
noncomputable def readTerm (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) : Fin (2^m) :=
  (RAMSerialization.wordBits m).symm (fun k => r (.inl (i,k)))

/-- Read the padded mode code. The range test enforces the published mode bound. -/
noncomputable def readMode (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) :
    Fin (2 ^ Nat.clog 2 (2*leastEnergy m)) :=
  (RAMSerialization.wordBits _).symm (fun k => r (.inr (.inl (i,k))))

/-- The state mask at one boundary of the chain. -/
def readState (f : Checkers w left b) (r : Raw f → Bool) (i : Fin (d+1)) (k : Fin (i.val * leastEnergy m)) :
    Bool := r (.inr (.inr (.inl ⟨i,k⟩)))

/-- Private path bits of one stage. -/
def readPath (f : Checkers w left b) (r : Raw f → Bool) (i : Fin d) (k : Fin (f i).guesses) :
    Bool := r (.inr (.inr (.inr ⟨i,k⟩)))

@[simp] theorem readTerm_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readTerm f (encode f g) i = g.1 i := by simp [readTerm, encode]

@[simp] theorem readMode_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readMode f (encode f g) i = (g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _) := by
  simp [readMode, encode]

@[simp] theorem readState_encode (f : Checkers w left b) (g : Data f) (i : Fin (d+1)) :
    readState f (encode f g) i = (g.2.2.1 i).val := rfl

@[simp] theorem readPath_encode (f : Checkers w left b) (g : Data f) (i : Fin d) :
    readPath f (encode f g) i = g.2.2.2 i := rfl

/-- No two assignments of the typed tensor path give the same bit pattern. -/
theorem encode_injective (f : Checkers w left b) : Function.Injective (encode f) := by
  intro g g' h
  apply Prod.ext
  · funext i
    simpa using congrArg (fun r => readTerm f r i) h
  apply Prod.ext
  · funext i
    apply Fin.ext
    simpa using congrArg (fun r => (readMode f r i).val) h
  apply Prod.ext
  · funext i
    apply Subtype.ext
    simpa using congrArg (fun r => readState f r i) h
  · funext i
    simpa using congrArg (fun r => readPath f r i) h

/-- Legal raw assignments use valid modes and satisfy every local energy cutoff. -/
def legal (f : Checkers w left b) (r : Raw f → Bool) : Prop :=
  (∀ i, (readMode f r i).val < 2*leastEnergy m) ∧
    ∀ i, (StateIndex.validFrame (i.val * leastEnergy m)).eval (readState f r i) () = true

/-- Testing mode ranges and energies gives precisely the image of the typed encoding. -/
theorem legal_iff (f : Checkers w left b) (r : Raw f → Bool) :
    legal f r ↔ r ∈ Set.range (encode f) := by
  constructor
  · rintro ⟨hm, hs⟩
    let g : Data f := ⟨readTerm f r, fun i => ⟨(readMode f r i).val, hm i⟩,
      fun i => ⟨readState f r i, hs i⟩, readPath f r⟩
    refine ⟨g, ?_⟩
    funext t
    rcases t with ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩ | ⟨i,k⟩
    · simp [g, encode, readTerm]
    · have e : ((g.2.1 i).castLE (Nat.le_pow_clog Nat.one_lt_two _)) = readMode f r i := Fin.ext rfl
      simp [encode, e, readMode]
    · rfl
    · rfl
  · rintro ⟨g,rfl⟩
    exact ⟨fun i => by simp,
      fun i => by simpa using (g.2.2.1 i).property⟩

private theorem next_occupancy_cast {E E' : ℕ} (h : E = E') (v : StateIndex.ValidMask E) :
    (rankedStates E' (Fin.cast (congrArg stateCountAt h) (maskIndex E v))).val =
      StateIndex.occupancy v.val := by
  cases h
  simp [rankedStates, maskIndex, StateIndex.validMaskEquiv]

/-- Canonical input bits read by the mode verifier at its lower-energy boundary. -/
theorem stageQuery_old (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inl k))) = (v i.castSucc).val k := by
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy _ _)

/-- Canonical input bits read by the mode verifier at the shared upper-energy boundary. -/
theorem stageQuery_next (i : Fin d) (x : Fin d → Fin (2^m)) (j : Fin d → Fin (2*leastEnergy m))
    (v : States d (leastEnergy m)) (k : Fin (i.val*leastEnergy m + leastEnergy m)) :
    stageQuery i x j v (.inr (.inr (.inr k))) =
      (v i.succ).val (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm) := by
  change decide (k.val ∈ (rankedStates _ (Fin.cast _ (maskIndex _ (v i.succ)))).val) = _
  refine (congrArg (fun S : Finset ℕ => decide (k.val ∈ S))
    (next_occupancy_cast (Nat.succ_mul i.val (leastEnergy m)) (v i.succ))).trans ?_
  apply Bool.eq_iff_iff.mpr
  exact decide_eq_true_iff.trans (StateIndex.mem_occupancy (v i.succ).val
    (k.cast (Nat.succ_mul i.val (leastEnergy m)).symm))

end Crossing.FusionStage

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingFusionFlags

/-!
# Physical output flags for a fused crossing side

A shared dynamic-programming circuit ranks the final occupation mask. Fixed wires place
these bits and the mode fields into the bridge blocks, filling unused positions with
zero. A binary equality test for each label gives the actual one-hot output used by the
weighted coefficient verifier. The additional validity flag rejects unused mode codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.FusionFlags

open VPVNP
open VPVNP.VerifierNetwork (Frame)
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit

/-- Terminal bit fields, raw mode fields, and the final occupation mask. -/
abbrev EncodedInput (d m a E : ℕ) := (Fin d × Fin m) ⊕ (Fin d × Fin a) ⊕ Fin E

/-- A one-hot indicator for each port value and one check on all mode fields. -/
abbrev Output (d p m : ℕ) := ((Fin d ⊕ Fin p) × Fin (2^m)) ⊕ Unit

variable {d p m M E : ℕ}
local notation "Raw" => EncodedInput d m (Nat.clog 2 M) E
local notation "Ranked" => Raw ⊕ Fin (E+1)
local notation "Bus" => ((Fin d ⊕ Fin p) × Fin m) ⊕ (Fin d × Fin (Nat.clog 2 M))

/-- Physical bit representation of a legal terminal/mode tuple and final mask. -/
def encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M) (v : StateIndex.ValidMask E) : Raw → Bool :=
  Sum.elim (fun ib => (x ib.1).val.testBit ib.2.val)
    (Sum.elim (fun ib => (j ib.1).val.testBit ib.2.val) v.val)

private theorem rankWidth (E : ℕ) : Nat.clog 2 (stateCountAt E) ≤ E+1 := by
  apply (Nat.clog_le_iff_le_pow Nat.one_lt_two).mpr
  rw [stateCountAt, ← StateIndex.count_eq_cutoff]
  exact (StateIndex.count_bound _ _).trans (Nat.pow_le_pow_right (by decide) (by omega))

private noncomputable def rankWires : Frame Raw Ranked :=
  ((StateIndex.rankFrame E).subst (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw))).withInput

private def fieldExpr (b : CutBit d M (stateCountAt E)) : Expr Ranked :=
  match b with
  | .inl ib => .input (.inl (.inr (.inl ib)))
  | .inr i => .input (.inr (i.castLE (rankWidth E)))

variable (addr : CutBit d M (stateCountAt E) ↪ Fin p × Fin m)

private noncomputable def busExpr : Bus → Expr Ranked
  | .inl (.inl i, b) => .input (.inl (.inl (i,b)))
  | .inl (.inr i, b) => Function.extend addr fieldExpr (fun _ => .const false) (i,b)
  | .inr ib => .input (.inl (.inr (.inl ib)))

private noncomputable def busFrame : Frame Raw Bus := rankWires.step (busExpr addr)

private def outputExpr : Output d p m → Expr Bus
  | .inl (i,z) => OracleBinaryTarget.expr (fun b => .inl (i,b)) z.val
  | .inr _ => modeValidity (fun i b => .inr (i,b))

/-- The shared frame producing the physical labels for the output monomial. -/
noncomputable def frame : Frame Raw (Output d p m) := (busFrame addr).step outputExpr

private theorem field_eval (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (b : CutBit d M (stateCountAt E)) :
    (fieldExpr b).eval (rankWires.eval (encoded x j v)) =
      cutValueBit (j,FusionStage.maskIndex E v) b := by
  cases b with
  | inl ib => simp [fieldExpr, rankWires, Expr.eval, encoded, cutValueBit]
  | inr i =>
    have h : (Frame.initial (fun k => Sum.inr (Sum.inr k) : Fin E → Raw)).eval (encoded x j v) =
        v.val := by funext k; simp [encoded]
    simp only [fieldExpr, rankWires, Expr.eval, Frame.withInput_eval_inr, Frame.subst_eval, h,
      StateIndex.rankFrame_validMask, FusionStage.maskIndex, cutValueBit, Equiv.trans_apply, Fin.val_castLE]

private theorem bus_port (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (b : Fin m) :
    (busFrame addr).eval (encoded x j v) (.inl (i,b)) =
      ((Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v))) i).val.testBit b.val := by
  cases i with
  | inl i => simp [busFrame, busExpr, rankWires, Expr.eval, encoded]
  | inr i =>
    simp only [busFrame, Frame.step_eval, busExpr, Sum.elim_inr]
    by_cases h : (i,b) ∈ Set.range addr
    · obtain ⟨c,hc⟩ := h
      have hw := binaryBridge_bit addr (j,FusionStage.maskIndex E v) c
      rw [hc] at hw
      rw [← hc, addr.injective.extend_apply, field_eval, hw]
    · rw [Function.extend_apply' _ _ _ h, binaryBridge_unused _ _ _ h]
      rfl

/-- Each legal encoding lights precisely the selected terminal or bridge label. -/
theorem frame_flag (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) (i : Fin d ⊕ Fin p) (z : Fin (2^m)) :
    (frame addr).eval (encoded x j v) (.inl (i,z)) =
      decide (Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i = z) := by
  rw [frame, Frame.step_eval, outputExpr]
  let u := Sum.elim x (binaryBridge addr (j,FusionStage.maskIndex E v)) i
  simpa only [Fin.ext_iff] using OracleBinaryTarget.expr_eval (fun b => Sum.inl (i,b)) z.val u.val
    u.isLt ((busFrame addr).eval (encoded x j v)) (bus_port addr x j v i)

/-- The validity output reads the original physical mode fields even on arbitrary masks. -/
theorem frame_modeValid (u : Raw → Bool) :
    (frame addr).eval u (.inr ()) = true ↔
      ∀ i : Fin d, (decoded (fun b => u (.inr (.inl (i,b))))).val < M := by
  rw [frame, Frame.step_eval, outputExpr, modeValidity_eval]
  simp [busFrame, busExpr, rankWires, Function.comp_def, Expr.eval]

/-- Every canonical mode tuple passes the validity output. -/
theorem frame_valid_encoded (x : Fin d → Fin (2^m)) (j : Fin d → Fin M)
    (v : StateIndex.ValidMask E) : (frame addr).eval (encoded x j v) (.inr ()) = true := by
  apply (frame_modeValid addr _).mpr
  intro i
  let y : Fin (2 ^ Nat.clog 2 M) := ⟨(j i).val, (j i).isLt.trans_le (Nat.le_pow_clog Nat.one_lt_two M)⟩
  have he : (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val) = RAMSerialization.wordBits _ y :=
    funext (fun b => LiveHeader.testBit_wordBits y b)
  change (decoded (fun b : Fin (Nat.clog 2 M) => (j i).val.testBit b.val)).val < M
  rw [he, decoded, Equiv.symm_apply_apply]
  exact (j i).isLt

/-- Explicit polynomial gate bound, including the shared state-ranking circuit, the physical
bit wiring, all one-hot equality tests, and the rejection of unused mode codes. -/
theorem frame_size :
    (frame addr).size ≤ (E+(2*E+1)*(E+2)) * (1+E*(4*E+17)) +
      ((d+p)*m + d*Nat.clog 2 M) +
      ((d+p)*2^m+1) * (m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2) := by
  have hwire (i : Bus) : (busExpr addr i).size ≤ 1 := by
    rcases i with ⟨i|i,b⟩ | ib
    · rfl
    · by_cases he : (i,b) ∈ Set.range addr
      · obtain ⟨c,hc⟩ := he
        simp only [busExpr, ← hc, addr.injective.extend_apply]
        cases c <;> rfl
      · simp only [busExpr, Function.extend_apply' _ _ _ he, Expr.size, le_rfl]
    · rfl
  have hbus := Frame.step_size_le rankWires (busExpr addr) 1 hwire
  have hr := StateIndex.rankFrame_size E
  have hsize (i : Output d p m) : (outputExpr (M := M) i).size ≤
      m*3+2 + d*(M*(Nat.clog 2 M*3+3)+3)+2 := by
    rcases i with ⟨i,z⟩ | ⟨⟩
    · exact (OracleBinaryTarget.expr_size_le _ _).trans (by omega)
    · exact (modeValidity_size _).trans (by omega)
  have hout := Frame.step_size_le (busFrame addr) outputExpr _ hsize
  simp only [rankWires, Frame.withInput_size, Frame.subst_size, Frame.initial_size, zero_add,
    Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, mul_one] at hbus
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_unit] at hout
  exact hout.trans (Nat.add_le_add_right (hbus.trans (Nat.add_le_add_right hr _)) _)

end Crossing.FusionFlags

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingKernelFrame

/-!
# The signed Boolean verifier for each integral mode entry

The packed normally ordered word circuits, the signed scalar circuit and the bounded
occupation-state guesses together give the path descriptions required by Lemma 4.1.
The hidden variables are numbered as one Boolean word. Size and witness bounds hold for
every pair of mode cutoff and source weight, independently of the coefficient field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.Signed.KernelFrame

open Lemmata.FockCircuits Lemmata.FockCircuits.FiniteIdentity
open Lemmata.FockCircuits.CrossingCircuit
open VPVNP.VerifierNetwork (Frame)
open CoefficientFrame (Query value query)
open scoped BigOperators

/-- Actual local verifier, with one numbered Boolean witness bank. -/
noncomputable def gates (marked : Bool) (L W : ℕ) : Frame (Query L W ⊕ Fin (width marked L W)) Bool :=
  (assemble marked W (WordFrame.frame true L) (WordFrame.frame false L)).subst
    (Frame.initial (Sum.map id (Fintype.equivFin (Hidden marked L W))))

/-- Lemma 4.1's signed path counts for the marked and bare modes, realized by Boolean circuits. -/
theorem gates_sum {L W : ℕ} (marked : Bool) (r : Fin W) (A I J : Index L) :
    ∑ y : Fin (width marked L W) → Bool, value ((gates marked L W).eval (Sum.elim (query r A I J) y)) =
      if marked then markedMode ℤ L W r (dualState ℤ L A.val) I J
      else oppositeMode ℤ L W r (dualSign A.val • Pi.single A 1) I J := by
  let e : Hidden marked L W ≃ Fin (width marked L W) := Fintype.equivFin _
  let reindex := e.arrowCongr (Equiv.refl Bool)
  refine (reindex.sum_comp (fun y => value ((gates marked L W).eval (Sum.elim (query r A I J) y)))).symm.trans ?_
  refine Eq.trans (Finset.sum_congr rfl (fun y _ => ?_))
    (assemble_sum marked (WordFrame.frame true L) (WordFrame.frame false L) (WordFrame.frame_sum true) (WordFrame.frame_sum false) r A I J)
  apply congrArg value
  funext out
  rw [gates, Frame.subst_eval]
  congr 1
  funext j
  rw [Frame.initial_eval]
  cases j with
  | inl j => rfl
  | inr j => exact congrArg y (e.symm_apply_apply j)

/-- Polynomial number of shared Boolean gates, including all signs and binary multiplicities. -/
theorem gates_size (marked : Bool) (L W : ℕ) : (gates marked L W).size ≤ (L+W+2)^100 := by
  rw [gates, Frame.subst_size, Frame.initial_size, Nat.zero_add]
  exact assemble_size marked _ _ (WordFrame.frame_size true L) (WordFrame.frame_size false L)

end Crossing.Signed.KernelFrame

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingBorderNetwork

/-!
# The border identity with a strict wire saving

For a fixed width, the orientation sum of the two explicitly numbered integral side
tables is the antipodal tensor. Replacing its first sides by independent balanced
approximations yields fixed, affordable three-junction networks. Border interpolation
and the selector charge then give an exact paid identity at a positive multiple of
the original width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing

variable {D p m r : ℕ} {K : Type*} [Field K]

/-- A pair of integer side tensors with `D` terminal groups and `p` bridge groups.
The orientation selects one terminal from each antipodal pair. -/
abbrev SidePair (D p m : ℕ) :=
  Bool → (Fin D → Bool) → (Fin D → Fin (2^m)) → (Fin p → Fin (2^m)) → ℤ

/-- Extend the integer entries to a field and collect the two types of ports into one tensor. -/
def fieldSide (K : Type*) [Field K] (B : SidePair D p m)
    (left : Bool) (o : Fin D → Bool) (labels : (Fin D ⊕ Fin p) → Fin (2^m)) : K :=
  B left o (fun i ↦ labels (.inl i)) (fun i ↦ labels (.inr i))

/-- An exact sum of fused two-side integer contractions, before extension to a field. -/
def IsAntipodalDecomposition (B : SidePair D p m) : Prop :=
  ∀ x y, (∑ o, ∑ j, B true o (sideInputs o x y) j * B false o (sideInputs o y x) j) =
    ∏ i, if x i = y i then 1 else 0

/-- The integral mixed-radix side as a field-valued tensor on the terminal and bridge parties. -/
noncomputable abbrev scalarSide (K : Type*) [Field K] (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (D : ℕ) :=
  fieldSide K (fun left ↦ sideTable w num left D)

/-- Contracting the integral fused sides on bit-word ports gives the antipodal tensor
after any change of characteristic. -/
theorem sidesContraction_fieldSide (B : SidePair D p m) (hB : IsAntipodalDecomposition B) :
    sidesContraction (fieldSide K B true) (fieldSide K B false) =
      antipodalTensor K D m := by
  classical
  funext x
  let X (i : Fin D) := cableLabels m (x (i,true))
  let Y (i : Fin D) := cableLabels m (x (i,false))
  have h := congrArg (Int.castRingHom K) (hB X Y)
  simp only [map_sum, map_mul, map_prod, apply_ite, map_one, map_zero] at h
  have hL (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B true o (junctionLabels m o x j) =
        (B true o (sideInputs o X Y) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho]
  have hR (o : Fin D → Bool) (j : Fin p → Fin (2^m)) :
      fieldSide K B false o (junctionLabels m (fun i ↦ !o i) x j) =
        (B false o (sideInputs o Y X) j : ℤ) := by
    unfold fieldSide
    congr 2
    funext i
    cases ho : o i <;> simp [X, Y, junctionLabels, sideLabels, sideInputs, ho] <;> rw [ho] <;> rfl
  unfold sidesContraction
  simp_rw [hL, hR]
  have heq : (∏ i, if X i = Y i then (1 : K) else 0) = antipodalTensor K D m x := by
    rw [Fintype.prod_boole]
    simp only [X, Y, Equiv.apply_eq_iff_eq, antipodalTensor, eq_comm]
  rw [← heq, ← h]
  apply Finset.sum_congr rfl
  intro o _
  exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Section 4.4, including the actual fixed topologies, the finite term count,
antipodal placement and bit-cable cost. The hypothesis is exactly the balanced
border approximation (4.3) of each of the first sides. -/
theorem antipodal_border_networks_of_decomposition (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r)) :
    ∃ L : ℕ, 0 < L ∧ L ≤ 2 ^ (D + (D + p)) ∧
      ∃ N : Fin L → Network D (Fin D × Bool) (fun _ ↦ m),
        (∀ i, (N i).PlacedAt antipodalPosition) ∧
        (∀ i, (N i).cost ≤ 2 * D * m - m/500) ∧
        antipodalTensor K D m ∈ imageClosure
          (Set.range fun T : ∀ i, (N i).Tables K ↦ ∑ i, (N i).value (T i)) := by
  classical
  obtain ⟨g, hcost⟩ := exists_balancedPlacements hD hp hlarge hrank
  let e := (Fintype.equivFin (LayoutIndex D p)).symm
  let N (i : Fin (Fintype.card (LayoutIndex D p))) := g.net m r (e i)
  have h := split_contraction_mem_closure (fieldSide K B true)
    (fieldSide K B false) hA g
  rw [sidesContraction_fieldSide B hB] at h
  refine ⟨_, card_layoutIndex_pos (D := D) (p := p) (by omega), card_layoutIndex_le D p,
    N, fun _ _ ↦ rfl, fun i ↦ hcost (e i), imageClosure_mono ?_ h⟩
  rintro _ ⟨tab, rfl⟩
  refine ⟨fun i ↦ tab (e i), ?_⟩
  funext x
  simp only [Finset.sum_apply]
  exact e.sum_comp fun i ↦ (g.net m r i).value (tab i) x

/-- Choosing the dimension constant as on page 14 pays for the broadcast selector.
The resulting finite identity is exact over the same field as the approximations. -/
theorem paidIdentity_of_decomposition (hm : 0 < m) (B : SidePair D p m) (hB : IsAntipodalDecomposition B)
    (hD : 441 ≤ D) (hp : (p : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, fieldSide K B true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (p)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) := by
  obtain ⟨L, hL, hcount, N, hplace, hcost, hclosure⟩ :=
    antipodal_border_networks_of_decomposition B hB hD hp hlarge hrank hA
  exact paidIdentity_of_border (by omega) hL N (fun T ↦ T) hclosure hplace hcost
    (strict_selector_budget hm hD hp hc hdir hcount hL le_rfl)

/-- Application to the manuscript’s mixed-radix encoding of the integral side tables. -/
theorem paidIdentity_of_balanced_sides (hm : 0 < m) (w : WireStates (leastEnergy m) (2 ^ m))
    (num : StateNumbering) (hD : 441 ≤ D) (hp : (bridgePorts m D : ℝ) ≤ 21/20 * Real.sqrt D)
    (hlarge : 100 ≤ (m : ℝ) * Real.sqrt D)
    (hrank : (r : ℝ) ≤ (2 : ℝ) ^ (1/50 * m * Real.sqrt D))
    (hA : ∀ o, scalarSide K w num D true o ∈
      imageClosure (balancedCutSums (Fin D ⊕ Fin (bridgePorts m D)) (Fin (2^m)) K r))
    {c₀ : ℝ} (hc : 6 * c₀ ^ 2 < 1/500) (hdir : (D : ℝ) ≤ c₀ * Real.sqrt m) :
    ∃ t : ℕ, 0 < t ∧ Nonempty (PaidIdentity K D (t*m)) :=
  paidIdentity_of_decomposition hm (fun left ↦ sideTable w num left D)
    (sideTable_identity hm w num D) hD hp hlarge hrank hA hc hdir

end Crossing

end BorderVNP
end Computability
end OAI

end
