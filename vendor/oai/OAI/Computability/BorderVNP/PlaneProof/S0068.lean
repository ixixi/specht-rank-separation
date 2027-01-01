module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0058
public import OAI.Computability.BorderVNP.PlaneProof.S0057
public import OAI.Computability.BorderVNP.PlaneProof.S0050
public import OAI.Computability.BorderVNP.PlaneProof.S0019
public import OAI.Computability.BorderVNP.PlaneProof.S0059
public import OAI.Computability.BorderVNP.PlaneProof.S0007
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import OAI.Computability.BorderVNP.PlaneProof.S0005
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.BorderVNP.PlaneProof.S0031
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.RingTheory.Polynomial.Ideal

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDeckEnergyArrays

/-! # Recovering the normalized bin arrays and motion means in equation (6.2) -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckEnergy

open CoverDeck PackedDeckCandidate Epoch Finset

variable {B G J : Type*} [Fintype B] [Fintype G] [Group G] [Fintype J] {K : ℕ}

/-- Physical moved counts on the tile-by-bin grid for one candidate and deck posttranslation. -/
def moved (C : Fin K → J → B → G → ℕ) (i : Fin K) (s : J × G) (a : G × B) : ℝ :=
  C i s.1 a.2 (s.2*a.1)

/-- Candidate probability times the uniform probability of its deck translation. -/
noncomputable def motionWeight (prob : Fin K → J → ℚ) (i : Fin K) (s : J × G) : ℝ :=
  (prob i s.1 : ℝ) / Fintype.card G

omit [Fintype B] in

/-- The rational accumulator mean is exactly the real motionMean of the placed pack. -/
theorem mean_cast (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ) (i : Fin K) (a : G × B) :
    ((PackedDeckMean.mean (prob i) (C i) a.2 1 : ℚ) : ℝ) =
      motionMean (motionWeight prob) (moved C) i a := by
  rw [PackedDeckMean.mean_eq _ _ _ 1, ← PackedDeckMean.mean_eq _ _ _ a.1]
  simp only [PackedDeckMean.mean, Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast,
    motionMean, motionWeight, moved, Fintype.sum_prod_type, ← mul_sum]
  apply sum_congr rfl
  intro j _
  ring

omit [Group G] in

/-- The unshifted count matrix in the geometric single-pack bound has the same energy as
the cast of its exact rational energy. -/
theorem energy_cast_counts (f : B → G → ℕ) :
    ((energy (fun b g => (f b g : ℚ)) : ℚ) : ℝ) =
      binEnergy (fun a : G × B => (f a.2 a.1 : ℝ)) := by
  simp only [energy, binEnergy, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Fintype.sum_prod_type]
  rw [sum_comm]

omit [Fintype B] in

/-- For every coordinate, the final centered bank is the sum of the chosen counts minus
the sum of the true independent-motion means. -/
theorem centered_final (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1)
    (a : G × B) :
    (bank K a.2 a.1 : ℝ) - (base K a.2 : ℝ) =
      (∑ i, moved C i (choice i,deck i) a) - ∑ i, motionMean (motionWeight prob) (moved C) i a := by
  let diff (i : Fin K) := moved C i (choice i,deck i) a - motionMean (motionWeight prob) (moved C) i a
  let term (j : ℕ) := if h : j < K then diff ⟨j,h⟩ else 0
  have hb (t : ℕ) (ht : t ≤ K) : (bank t a.2 a.1 : ℝ) - (base t a.2 : ℝ) = ∑ j ∈ range t, term j := by
    induction t with
    | zero =>
      have he : (bank 0 a.2 a.1 : ℝ) = (base 0 a.2 : ℝ) := by exact_mod_cast start a.2 a.1
      simp [he]
    | succ t ih =>
      let i : Fin K := ⟨t,ht⟩
      have ha := update i a.2 a.1
      have hμ := means i a.2
      change bank (t+1) a.2 a.1 = bank t a.2 a.1 + C i (choice i) a.2 (deck i*a.1) at ha
      change base (t+1) a.2 = base t a.2 + PackedDeckMean.mean (prob i) (C i) a.2 1 at hμ
      rw [ha,hμ,Nat.cast_add,Rat.cast_add,mean_cast _ _ i a, sum_range_succ, ← ih (by omega)]
      have hs : term t = diff i := by simp [term, i, show t < K from ht]
      rw [hs]
      dsimp only [diff,moved]
      ring
  rw [hb K le_rfl, ← Fin.sum_univ_eq_sum_range term, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by simp [term,diff,i.isLt]

/-- The left side of (6.2) in the independent-motion convention is precisely the normalized
final-bank energy controlled by the actual greedy run. -/
theorem normalized_array (prob : Fin K → J → ℚ) (C : Fin K → J → B → G → ℕ)
    (bank : ℕ → B → G → ℕ) (base : ℕ → B → ℚ) (choice : Fin K → J) (deck : Fin K → G)
    (start : ∀ b g, (bank 0 b g : ℚ) = base 0 b)
    (update : ∀ (i : Fin K) b g, bank (i.val+1) b g = bank i.val b g + C i (choice i) b (deck i*g))
    (means : ∀ (i : Fin K) b, base (i.val+1) b = base i.val b + PackedDeckMean.mean (prob i) (C i) b 1) :
    binEnergy (fun a : G × B => (bank K a.2 a.1 : ℝ)/K - (base K a.2 : ℝ)/K) =
      binEnergy (fun a => (∑ i, moved C i (choice i,deck i) a)/K -
        (∑ i, motionMean (motionWeight prob) (moved C) i a)/K) := by
  apply congrArg binEnergy
  funext a
  rw [← sub_div, ← sub_div, centered_final prob C bank base choice deck start update means a]

end PackedDeckEnergy

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBooleanBytecode

/-! # Boolean constraints in the bounded-loop cell compiler

A formula leaves one result above the original bank. Every argument is evaluated once.
Negation duplicates the result by a read of stack offset zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse

open CellMacro

/-- Boolean expressions used in a sparse guard, with parameter-dependent static addresses. -/
inductive Term where
  | lit (b : Bool)
  | wire (a : NatExpr)
  | paramBit (a i : NatExpr)
  | not (a : Term)
  | and (a b : Term)
  | or (a b : Term)
  deriving DecidableEq

/-- Value of a guard at its lexical counters and immutable wire bank. -/
def Term.eval (env : List ℕ) (bank : ℕ → Bool) : Term → Bool
  | .lit b => b
  | .wire a => bank (a.eval env)
  | .paramBit a i => (a.eval env).testBit (i.eval env)
  | .not a => !(a.eval env bank)
  | .and a b => a.eval env bank && b.eval env bank
  | .or a b => a.eval env bank || b.eval env bank

/-- Value of the named wire, with the zero extension used by the private machine. -/
def lookup (v : List Bool) (i : ℕ) : Bool := (v.drop i).head?.getD false

/-- Negate the top of the value stack. -/
def flip : Stmt := .seq (.fixed (.read 0)) (.fixed .nand)

/-- Emit an arithmetic-indexed Boolean expression above `d` scratch values. -/
def Term.emit : Term → ℕ → Stmt
  | .lit b, _ => .fixed (.literal b)
  | .wire a, d => .read (.add (.lit d) a)
  | .paramBit a i, _ => .bit a i
  | .not a, d => .seq (a.emit d) flip
  | .and a b, d => sequence [a.emit d, b.emit (d + 1), .fixed .nand, flip]
  | .or a b, d => sequence [a.emit d, flip, b.emit (d + 1), flip, .fixed .nand]

private theorem value_flip (ops : List Op) (f : Flags) (b : Bool) (v : List Bool) :
    value (.read 0 :: .nand :: ops) f (b :: v) = value ops f ((!b) :: v) := by
  cases b <;> rfl

private theorem drop_prefix (tmp v : List Bool) (i : ℕ) :
    (tmp ++ v).drop (tmp.length + i) = v.drop i := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by omega)]
  simp

/-- The emitted instructions produce exactly one result and restore every earlier
stack bit. The continuation can be arbitrary, including further private choices. -/
theorem Term.value_emit (a : Term) (env : List ℕ) (ops : List Op)
    (f : Flags) (tmp bank : List Bool) :
    value (((a.emit tmp.length).expand env) ++ ops) f (tmp ++ bank) =
      value ops f (a.eval env (lookup bank) :: (tmp ++ bank)) := by
  induction a generalizing tmp ops with
  | lit b => rfl
  | paramBit a i => rfl
  | wire a =>
    change value ops f (((tmp ++ bank).drop (tmp.length + a.eval env)).head?.getD false :: _) = _
    rw [drop_prefix]
    rfl
  | not a ih =>
    simp only [emit, Stmt.expand, List.append_assoc, flip, List.singleton_append, eval]
    rw [ih]
    apply value_flip
  | and a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha]
    have h := hb (.nand :: .read 0 :: .nand :: ops) (a.eval env (lookup bank) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl
  | or a b ha hb =>
    simp only [emit, expand_sequence, List.flatMap_cons, List.flatMap_nil, Stmt.expand,
      flip, List.append_nil, List.append_assoc, List.cons_append, List.nil_append, eval]
    rw [ha, value_flip]
    have h := hb (.read 0 :: .nand :: .nand :: ops) ((!(a.eval env (lookup bank))) :: tmp)
    simp only [List.length_cons, List.cons_append] at h
    rw [h, value_flip]
    cases a.eval env (lookup bank) <;> cases b.eval env (lookup bank) <;> rfl

/-- Boolean equality, used for cable and transcript checks. -/
def Term.equal (a b : Term) : Term := .or (.and a b) (.and (.not a) (.not b))

/-- Boolean implication, used to guard a routing equality by a selector code. -/
def Term.implies (a b : Term) : Term := .or (.not a) b

/-- Conjunction of a list of local tests. -/
def Term.all (xs : List Term) : Term := xs.foldr Term.and (.lit true)

/-- Disjunction of a list of local tests. -/
def Term.any (xs : List Term) : Term := xs.foldr Term.or (.lit false)

@[simp] theorem Term.eval_equal (a b : Term) (env : List ℕ) (bank : ℕ → Bool) :
    (a.equal b).eval env bank = decide (a.eval env bank = b.eval env bank) := by
  simp only [equal, eval]
  cases a.eval env bank <;> cases b.eval env bank <;> rfl

@[simp] theorem Term.eval_all (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.all xs).eval env bank = xs.all (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.all, eval] at ih ⊢; rw [ih]

@[simp] theorem Term.eval_any (xs : List Term) (env : List ℕ) (bank : ℕ → Bool) :
    (Term.any xs).eval env bank = xs.any (Term.eval env bank) := by
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [Term.any, eval] at ih ⊢; rw [ih]

/-- Compile a guard while preserving the immutable bank. -/
def Term.guard (a : Term) : Stmt := .seq (a.emit 0) (.fixed .guard)

/-- Multiply the private sign by minus one exactly when the expression holds. -/
def Term.sign (a : Term) : Stmt := .seq (a.emit 0) (.fixed .sign)

/-- Failed guards propagate to the signed halt, with all input bits restored. -/
theorem Term.value_guard (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.guard.expand env) ++ ops) f v =
      value ops ⟨f.ok && a.eval env (lookup v), f.minus⟩ v := by
  simpa [guard, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.guard :: ops) f [] v

/-- A sign instruction toggles parity without consuming a wire assignment. -/
theorem Term.value_sign (a : Term) (env : List ℕ) (ops : List Op) (f : Flags) (v : List Bool) :
    value ((a.sign.expand env) ++ ops) f v =
      value ops ⟨f.ok, f.minus ^^ a.eval env (lookup v)⟩ v := by
  simpa [sign, Stmt.expand, List.append_assoc, value, Op.effect] using
    a.value_emit env (.sign :: ops) f [] v

end CellSparse

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeCableChoice

/-!
# Compressed cable labels and their bitwise loads

The public label scan runs on weighted descriptors. Expanding a descriptor of width
`w` into `w` bit indicators gives the identical objective. This identifies the
executable scan's output with the labeling satisfying Lemma 8.2.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [DecidableEq E]
  [Fintype A] [DecidableEq A] {z : ℕ}

/-- Individual bit positions of compressed public descriptors. -/
abbrev Bits {I : Type*} (w : I → ℕ) := (i : I) × Fin (w i)

/-- All ordered cable and incoming-data bins of the public label scan.
Unused descriptor kinds have zero width and empty support. -/
def labelBins (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    (Fin (z+1) × Fin (z+1)) ⊕ Fin (z+1) → Bin C (Fin (z+1)) (E ⊕ A)
  | .inl (u,t) =>
    ⟨Sum.elim (cable src dst u t) (fun _ ↦ ⟨∅, fun _ ↦ u⟩),
     Sum.elim (fun e ↦ w e) (fun _ ↦ 0), Fintype.card (Bits w)/(z+1 : ℚ)^2⟩
  | .inr u =>
    ⟨Sum.elim (fun _ ↦ ⟨∅,fun _ ↦ u⟩) (datum recv u),
     Sum.elim (fun _ ↦ 0) (fun a ↦ v a), Fintype.card (Bits v)/(z+1 : ℚ)⟩

/-- Summing over individual bits of a descriptor is multiplication by its width. -/
theorem sum_bits {I : Type*} [Fintype I] (w : I → ℕ) (f : I → ℝ) :
    (∑ i : Bits w, f i.1) = ∑ i : I, (w i : ℝ)*f i := by
  rw [Fintype.sum_sigma]; simp

omit [DecidableEq E] [DecidableEq A] in
/-- The objective computed from compressed descriptors equals the true bitwise objective. -/
theorem labelBins_deviation (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ) :
    binDeviation (labelBins (z := z) src dst recv w v) =
      deviation (L := Fin (z+1)) (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1)
        (fun b : Bits v ↦ recv b.1) := by
  funext x
  rw [binDeviation,deviation,Fintype.sum_sum_type]
  simp only [labelBins,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Rat.cast_natCast,
    Rat.cast_zero,zero_mul,Finset.sum_const_zero,add_zero,zero_add,Rat.cast_div,Rat.cast_pow,
    Rat.cast_add,Rat.cast_one,Fintype.card_fin,Nat.cast_add,Nat.cast_one]
  congr 1
  · apply Finset.sum_congr rfl; intro p _
    rw [load]
    change ((∑ e, (w e : ℝ)*hit (cable src dst p.1 p.2 e) x)-_)^2 =
      ((∑ e : Bits w, hit (cable src dst p.1 p.2 e.1) x)-_)^2
    rw [sum_bits w (fun e ↦ hit (cable src dst p.1 p.2 e) x)]
  · apply Finset.sum_congr rfl; intro u _
    rw [load]
    change ((∑ a, (v a : ℝ)*hit (datum recv u a) x)-_)^2 =
      ((∑ a : Bits v, hit (datum recv u a.1) x)-_)^2
    rw [sum_bits v (fun a ↦ hit (datum recv u a) x)]

/-- The public executable labeling operating on weighted cable and data descriptors
meets the simultaneous bit-load bounds of Lemma 8.2. -/
theorem public_labels_balanced (src dst : E → C) (recv : A → C) (w : E → ℕ) (v : A → ℕ)
    (cs : List C) (hcs : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e)
    (hcable : (Fintype.card (Bits w) : ℝ) ≤ 2*W) (hdata : (Fintype.card (Bits v) : ℝ) ≤ W)
    (hE : ∀ c, (univ.filter (fun b : Bits w ↦ c ∈ ({src b.1,dst b.1} : Finset C))).card ≤ M)
    (hA : ∀ c, (univ.filter (fun b : Bits v ↦ c = recv b.1)).card ≤ M)
    (hbudget : (z+1 : ℝ)^2 * (4*W*M) + (z+1)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let bins := labelBins (z := z) src dst recv w v
    let x := publicLabels bins (fun j ↦ index (bins j)) cs ∅ (fun _ ↦ 0)
      (initialMoments bins ∅ (fun _ ↦ 0))
    (∀ u t, load (cable (fun b : Bits w ↦ src b.1) (fun b ↦ dst b.1) u t) x ≤
      4*W/(z+1 : ℝ)^2) ∧
      ∀ u, load (datum (fun b : Bits v ↦ recv b.1) u) x ≤ 4*W/(z+1 : ℝ) := by
  dsimp only
  rw [publicLabels_eq,labelBins_deviation]
  exact chosen_labels_balanced _ _ _ _ cs hcs W M (fun b ↦ hne b.1) hcable hdata hE hA hbudget

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTableSpecialization

/-!
# Integral equations for a fixed cube identity

The local maps in Lemma 8.1 are a finite array of constants. Each input
coefficient of the identity gives one integral polynomial equation in
these constants. Their specialization preserves the chosen widths,
summand counts, and local table positions simultaneously.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open VPVNP.WireTensor VPVNP.MotifBase MvPolynomial
open scoped BigOperators Classical

/-- The copy and ordered sequence of cube edges selecting an ordinary summand. -/
abbrev Selector (n K h : ℕ) := Fin K × (Fin h → Edge (n+1))

/-- Endpoint words incident to one site of a binary wire topology. -/
abbrev PortWords {I V : Type} (a b : I → V) (w : I → ℕ) (v : V) :=
  ((i : I) → v = a i → Fin (2 ^ w i)) × ((i : I) → v = b i → Fin (2 ^ w i))

/-- The local input basis of the antipodal binary-wire tensor. -/
abbrev DemandBasis (n b h : ℕ) := PortWords (@start n) (@stop n) (fun _ => h*b)

/-- The local basis for the supply edges of one ordinary summand. -/
abbrev SupplyBasis {n K h : ℕ} (s : ℕ) (u : Selector n K h) :=
  PortWords (@Prod.fst (Vertex (n+1)) (Fin (n+1))) head (payload (onEdge s) u.2)

/-- An address in one of the actual local matrices chosen for Lemma 8.1. -/
abbrev TableEntry (n b h K s : ℕ) :=
  Σ u : Selector n K h, Σ v : Vertex (n+1), DemandBasis n b h v × SupplyBasis s u v

/-- All local matrix positions form a fixed finite alphabet of gadget labels. -/
noncomputable instance tableEntryFintype (n b h K s : ℕ) : Fintype (TableEntry n b h K s) := by
  let (v : Vertex (n+1)) : Fintype (DemandBasis n b h v) :=
    (binaryWires (k := ℤ) (@start n) (@stop n) (fun _ => h*b)).finiteBasis v
  let (u : Selector n K h) (v : Vertex (n+1)) : Fintype (SupplyBasis s u v) :=
    (binaryWires (k := ℤ) Prod.fst head (payload (onEdge s) u.2)).finiteBasis v
  unfold TableEntry
  infer_instance

variable {n b h K s : ℕ} {R : Type*} [CommRing R]

/-- The product of all old wire equalities is a zero-one integer tensor. -/
private noncomputable def targetCoeff (a : ∀ v, DemandBasis n b h v) : ℤ :=
  ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then 1 else 0

private theorem targetCoeff_cast (a : ∀ v, DemandBasis n b h v) :
    (Int.castRingHom R) (targetCoeff a) =
      (binaryWires (k := R) (@start n) (@stop n) (fun _ => h*b)).coeff a := by
  rw [targetCoeff, map_prod]
  apply Finset.prod_congr rfl
  intro i _
  split <;> simp_all

/-- Evaluation of one ordinary summand uses one shared index per supply edge. -/
private noncomputable def term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) : R := by
  letI : DecidableEq (Edge (n+1)) := Classical.decEq _
  exact ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
    ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩

private theorem local_eq_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    @applyLocal R (Vertex (n+1)) _ _ (SupplyBasis s u) (DemandBasis n b h)
      (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).finiteBasis
      (fun v i z => x ⟨u,v,i,z⟩) (binaryWires (k := R) Prod.fst head (payload (onEdge s) u.2)).coeff a = term x u a :=
  applyLocal_wireNetwork Prod.fst head (fun e => Fin (2 ^ payload (onEdge s) u.2 e))
    (C := DemandBasis n b h) (fun v i z => x ⟨u,v,i,z⟩) a

/-- The fixed entry tuple satisfies the base identity coordinate by coordinate. -/
def ValidTables (x : TableEntry n b h K s → R) : Prop :=
  ∀ a : ∀ v, DemandBasis n b h v, (Int.castRingHom R) (targetCoeff a) = ∑ u, term x u a

set_option backward.isDefEq.respectTransparency false in
/-- Naming the tuple loses none of the local-map data in the base identity. -/
theorem exists_validTables_iff :
    (∃ x : TableEntry n b h K s → R, ValidTables x) ↔
      BaseIdentity R (@start n) (@stop n) Prod.fst head (fun _ => b) (onEdge s) K h := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨fun u v a z => x ⟨u,v,a,z⟩, ?_⟩
    funext a
    rw [Finset.sum_apply, ← targetCoeff_cast (R := R) (b := b) (h := h) a]
    have heq := hx a
    rw [heq]
    apply Finset.sum_congr _ (fun u _ => (local_eq_term x u a).symm)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)
  · rintro ⟨L,hL⟩
    let x : TableEntry n b h K s → R := fun i => L i.1 i.2.1 i.2.2.1 i.2.2.2
    refine ⟨x, fun a => ?_⟩
    have he := congrFun hL a
    rw [targetCoeff_cast (R := R), he, Finset.sum_apply]
    apply Finset.sum_congr _ (fun u _ => local_eq_term x u a)
    exact congrArg (@Fintype.elems (Selector n K h)) (Subsingleton.elim _ _)

/-- One integral equation per demand-tensor coordinate. Its variables are the
matrix positions, so even equal-valued entries retain distinct addresses. -/
noncomputable def tableEquation (K s : ℕ) (a : ∀ v, DemandBasis n b h v) :
    MvPolynomial (TableEntry n b h K s) ℤ :=
  C (targetCoeff a) - ∑ u : Selector n K h, term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a

private theorem eval_term (x : TableEntry n b h K s → R) (u : Selector n K h)
    (a : ∀ v, DemandBasis n b h v) :
    eval₂Hom (Int.castRingHom R) x (term (R := MvPolynomial (TableEntry n b h K s) ℤ) X u a) =
      term x u a := by
  simp only [term, map_sum, map_prod, eval₂Hom_X']

/-- The vanishing of the explicit integral equations is equivalent to the exact
ordinary tensor identity over the current coefficient ring. -/
theorem validTables_iff_equations (x : TableEntry n b h K s → R) :
    ValidTables x ↔ ∀ a, eval₂Hom (Int.castRingHom R) x (tableEquation K s a) = 0 := by
  simp only [ValidTables, tableEquation, map_sub, eval₂Hom_C, map_sum, eval_term, sub_eq_zero]

/-- Read the fixed cube matrices using one shared index per supply edge.
The right side tests every original antipodal wire and allows loops to retain
their separate endpoint slots. -/
theorem ValidTables.read {x : TableEntry n b h K s → R} (hx : ValidTables x)
    (a : ∀ v, DemandBasis n b h v) :
    (∑ u : Selector n K h, ∑ z : ∀ e : Edge (n+1), Fin (2 ^ payload (onEdge s) u.2 e),
      ∏ v, x ⟨u,v,a v,edgeAssignment Prod.fst head z v⟩) =
      ∏ i, if (a (start i)).1 i rfl = (a (stop i)).2 i rfl then (1 : R) else 0 := by
  calc
    _ = ∑ u, term x u a := by
      apply Finset.sum_congr rfl
      intro u _
      unfold term
      apply Finset.sum_congr _ fun _ _ => rfl
      exact congrArg (@Fintype.elems ((e : Edge (n+1)) → Fin (2 ^ payload (onEdge s) u.2 e)))
        (Subsingleton.elim _ _)
    _ = (Int.castRingHom R) (targetCoeff a) := (hx a).symm
    _ = _ := by simp only [targetCoeff, map_prod, apply_ite, map_one, map_zero]

/-- Specialize all local matrices without changing the underlying cube, its
ports, any edge width, or its exact ordinary sum. -/
theorem ValidTables.specialize {E : Type*} [CommRing E] {x : TableEntry n b h K s → R}
    (hx : ValidTables x) (y : TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (TableEntry n b h K s) ℤ, eval₂Hom (Int.castRingHom R) x q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables y :=
  (validTables_iff_equations y).mpr fun a => hrel _ ((validTables_iff_equations x).mp hx a)

/-- Joint relations of the paid shortening and cube tuple preserve the latter
as well, using the right-hand block of the same specialization. -/
theorem ValidTables.specializeWith {F E : Type*} [Field F] [Field E] {D m : ℕ}
    (e : Crossing.PaidIdentity F D m) {x : TableEntry n b h K s → F} (hx : ValidTables x)
    (y : e.Entry ⊕ TableEntry n b h K s → E)
    (hrel : ∀ q : MvPolynomial (e.Entry ⊕ TableEntry n b h K s) ℤ,
      eval₂Hom (Int.castRingHom F) (Sum.elim e.entry x) q = 0 →
      eval₂Hom (Int.castRingHom E) y q = 0) : ValidTables (y ∘ Sum.inr) := by
  apply hx.specialize
  intro q hq
  have hs := hrel (rename (Sum.inr : TableEntry n b h K s → e.Entry ⊕ TableEntry n b h K s) q)
  simpa [eval₂Hom_rename, Function.comp_def, hq] using hs

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalCommon

/-! # Removing zero padding from the original cell contraction

The sum with shared antipodal words is the same as the original fine
network's contraction. The correspondence uses the public bit-slot
injection and the private/public partition of the actual network edges.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical

open Crossing Diagonal.CellEntries MvPolynomial
open scoped Classical

set_option synthInstance.maxSize 512
set_option maxRecDepth 3000

variable {n d blocks width D : ℕ} {P : Type*} {bits : P → ℕ}
variable {Cell : Type} [Fintype Cell] [DecidableEq Cell]
variable {Param Gadget E : Type*} [CommSemiring E]

private theorem split_sum {A U V R : Type*} [Fintype A] [Fintype U] [Fintype V] [AddCommMonoid R]
    (e : A ≃ U × V) (f : U → V → R) (g : A → R) (he : ∀ x y, f x y = g (e.symm (x,y))) :
    ∑ x, ∑ y, f x y = ∑ a, g a :=
  (Fintype.sum_prod_type (fun v : U × V => f v.1 v.2)).symm.trans
    (Fintype.sum_equiv e.symm _ g fun v => he v.1 v.2)

private theorem same_sum {A R : Type*} [AddCommMonoid R] (i j : Fintype A) (f : A → R) :
    ∑ x ∈ @Finset.univ A i, f x = ∑ x ∈ @Finset.univ A j, f x :=
  congrArg (fun t : Fintype A => ∑ x ∈ @Finset.univ A t, f x) (Subsingleton.elim i j)

private theorem pinned_explicit {A B R : Type*} [Fintype A] [Fintype B] [AddCommMonoid R]
    (bi : Fintype (B → Bool)) (ai : Fintype (A → Bool)) (e : A ↪ B) (w : (A → Bool) → R) :
    (∑ x ∈ @Finset.univ (B → Bool) bi, if ∀ j ∉ Set.range e, x j = false then w (x ∘ e) else 0) =
      ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  exact (same_sum bi _ _).trans ((sum_pinned e w).trans (same_sum _ ai w))

private theorem split_pinned {A B U V R : Type*} [Fintype A] [Fintype B] [Fintype U] [Fintype V]
    [AddCommMonoid R] (ai : Fintype (A → Bool)) (e : (B → Bool) ≃ U × V) (slot : A ↪ B)
    (f : U → V → R) (w : (A → Bool) → R)
    (hp : ∀ u v, (∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = w (e.symm (u,v) ∘ slot))
    (hn : ∀ u v, (¬∀ j ∉ Set.range slot, e.symm (u,v) j = false) → f u v = 0) :
    (∑ u, ∑ v, f u v) = ∑ y ∈ @Finset.univ (A → Bool) ai, w y := by
  let g (x : B → Bool) := if ∀ i ∉ Set.range slot, x i = false then w (x ∘ slot) else 0
  have hg (u v) : f u v = g (e.symm (u,v)) := by
    unfold g
    split
    · exact hp _ _ ‹_›
    · exact hn _ _ ‹_›
  exact (split_sum e f g hg).trans (pinned_explicit inferInstance ai slot w)

/-- Fix the private assignments. The two equal end words of each antipodal
pair and the retained singleton wires are exactly the original exterior bits
after deleting the zero-filled tails. -/
theorem sum_host_common (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits)
    (privateBits : ∀ c, N.InsideAssignment cell c) :
    (∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    ∑ y : LiveBit N cell → Bool, interpret values (assignmentEntry N tags
      ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x) := by
  let w (y : LiveBit N cell → Bool) := interpret values (assignmentEntry N tags
    ((N.cellAssignmentEquiv cell).symm ((fun e j => y ⟨e,j⟩), privateBits)) x)
  let f (single : SingleSlot n d blocks width → Bool) (pairs : Packet n d blocks → Vertex n → Fin width → Bool) :=
    interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))
  apply split_pinned inferInstance (commonEquiv n d blocks width) slot f w
  · intro single pairs hp
    unfold f
    rw [host_common, ite_eq_left hp]
    rfl
  · intro single pairs hn
    unfold f
    rw [host_common, ite_eq_right hn, map_zero]

/-- Sum all shared crossing bits and all private cell assignments, counting
each full assignment once and reading the original exterior port values. -/
theorem sum_common_eq_value (N : Network D P bits) (cell : N.Site → Cell)
    (slot : LiveBit N cell ↪ Slot n d blocks width)
    (tags : N.Tables (Entry Param Gadget)) (values : Gadget → E) (x : Ports bits) :
    (∑ privateBits, ∑ single, ∑ pairs : Packet n d blocks → Vertex n → Fin width → Bool,
      interpret values (host N cell slot tags x privateBits single (fun p e => pairs p e.1))) =
    N.value (fun v r p => interpret values (tags v r p)) x := by
  simp_rw [sum_host_common N cell slot tags values x]
  rw [value_eq_tag_sum, Finset.sum_comm]
  let outer : (LiveBit N cell → Bool) ≃ N.CrossingAssignment cell :=
    Equiv.piCurry (fun e : N.CrossingEdge cell => fun _ : Fin (N.width e.val) => Bool)
  let e := (outer.prodCongr (Equiv.refl (∀ c, N.InsideAssignment cell c))).trans
    (N.cellAssignmentEquiv cell).symm
  let f (v : (LiveBit N cell → Bool) × (∀ c, N.InsideAssignment cell c)) :=
    interpret values (assignmentEntry N tags (e v) x)
  exact (Fintype.sum_prod_type f).symm.trans (Fintype.sum_equiv e _ _ fun _ => rfl)

end Cube.Physical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchRelationsBaseChange

/-! # Base change of graph relations

The deformation component initially gives a point satisfying the graph equations
over the constant field. Effective avoidance is performed over the field of rational
functions in the deformation parameter. The two tests agree on that component:
expand an extension-field equation in an independent finite set of coefficient
scalars and test each coefficient polynomial on the rationally parametrized graph.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

variable {K T L I : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L]
  [Algebra K L] [IsScalarTower K T L] {m : ℕ}

set_option maxHeartbeats 800000 in
/-- A polynomial over an extension is a finite combination of polynomials over its base
with linearly independent coefficient multipliers. -/
theorem decompose_extension_polynomial (p : MvPolynomial I T) :
    ∃ (n : ℕ) (b : Fin n → T) (P : Fin n → MvPolynomial I K),
      LinearIndependent K b ∧ p = ∑ i, C (b i) * map (algebraMap K T) (P i) := by
  classical
  let c (a : p.support) := p.coeff a.val
  let S := Submodule.span K (Set.range c)
  have : Module.Finite K S := Module.Finite.span_of_finite K (Set.finite_range c)
  let B := Module.finBasis K S
  let v (a : p.support) : S := ⟨c a, Submodule.subset_span ⟨a, rfl⟩⟩
  let r (a : p.support) (i : Fin (Module.finrank K S)) := B.repr (v a) i
  let b (i : Fin (Module.finrank K S)) := S.subtype (B i)
  let P (i : Fin (Module.finrank K S)) := ∑ a : p.support, monomial a.val (r a i)
  have hb : LinearIndependent K b := B.linearIndependent.map' S.subtype (Submodule.ker_subtype _)
  have hcoeff (a : p.support) : ∑ i, b i * algebraMap K T (r a i) = c a := by
    have h := congrArg S.subtype (B.sum_repr (v a))
    have hv : S.subtype (v a) = c a := rfl
    rw [hv] at h
    calc
      _ = ∑ i, r a i • b i := Finset.sum_congr rfl fun i _ => by
        rw [Algebra.smul_def, mul_comm]
      _ = c a := by simpa only [r, b, map_sum, map_smul] using h
  refine ⟨_, b, P, hb, ?_⟩
  simp only [P, map_sum, Finset.mul_sum, map_monomial, C_mul_monomial]
  rw [Finset.sum_comm]
  simp_rw [← map_sum, hcoeff]
  exact p.as_sum.trans (Finset.sum_coe_sort _ _).symm

/-- Equations over the extension field holding on all base points also hold at
any extension-valued point satisfying the base-field vanishing ideal. -/
theorem extend_ground_relations (S : Set (I → K)) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, (∀ x ∈ S, eval x q = 0) → aeval z q = 0)
    (p : MvPolynomial I T) (hp : ∀ x ∈ S, eval (algebraMap K T ∘ x) p = 0) : aeval z p = 0 := by
  obtain ⟨n, b, P, hb, rfl⟩ := decompose_extension_polynomial (K := K) p
  have he (x) (hx : x ∈ S) : ∀ i, eval x (P i) = 0 := by
    apply Fintype.linearIndependent_iff.mp hb
    have h := hp x hx
    simpa only [map_sum, map_mul, eval_C, ← map_eval, Algebra.smul_def, mul_comm] using h
  have map_eval' (q : MvPolynomial I K) : aeval z (map (algebraMap K T) q) = aeval z q := by
    rw [aeval_def, eval₂_map, ← IsScalarTower.algebraMap_eq K T L]
    rfl
  simp only [map_sum, map_mul, map_eval', hz _ (fun x hx => he x hx _), mul_zero, Finset.sum_const_zero]

/-- Formal vanishing on the generic rational chart is equivalent to vanishing at
all base-field affine parameters off the common denominator. -/
theorem generic_rational_relation_iff [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (p : MvPolynomial I K) :
    aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) / algebraMap _ _ den) p = 0 ↔
      ∀ z : Fin m → K, eval z den ≠ 0 → eval (fun i => eval z (num i) / eval z den) p = 0 := by
  refine ⟨specialize_rational_relation den num hd p, fun h => ?_⟩
  let F := clearedSubstitution den num p.totalDegree p
  have hF : F * den = 0 := by
    apply MvPolynomial.funext
    intro z
    rw [map_mul, map_zero]
    by_cases he : eval z den = 0
    · rw [he, mul_zero]
    · have hs := eval_clearedSubstitution z (fun i => eval z (num i) / eval z den) den num
          (fun i => div_mul_cancel₀ _ he) p le_rfl
      change eval z F = eval _ p * _ at hs
      rw [hs, h z he, zero_mul, zero_mul]
  have hzero := (mul_eq_zero.mp hF).resolve_right hd
  let inc := algebraMap (MvPolynomial (Fin m) K) (ParameterField (Fin m) K)
  have hd' : inc den ≠ 0 := (map_ne_zero_iff inc (IsFractionRing.injective _ _)).mpr hd
  have h := eval_clearedSubstitution (affineParameter m K) (fun i => inc (num i) / inc den) den num
    (fun i => by rw [eval_affineParameter, eval_affineParameter]; exact div_mul_cancel₀ _ hd') p le_rfl
  change aeval _ F = _ at h
  rw [hzero, map_zero, eval_affineParameter] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hd')

/-- An extension-field equation for a rational chart vanishes on a point satisfying
every base-field equation of the same chart. -/
theorem rational_kernel_baseChange [Infinite K] (den : MvPolynomial (Fin m) K)
    (num : I → MvPolynomial (Fin m) K) (hd : den ≠ 0) (z : I → L)
    (hz : ∀ q : MvPolynomial I K, aeval (fun i => algebraMap _ (ParameterField (Fin m) K) (num i) /
      algebraMap _ _ den) q = 0 → aeval z q = 0) (p : MvPolynomial I T)
    (hp : aeval (fun i => algebraMap _ (ParameterField (Fin m) T) (map (algebraMap K T) (num i)) /
      algebraMap _ _ (map (algebraMap K T) den)) p = 0) : aeval z p = 0 := by
  let S := {y : I → K | ∃ x : Fin m → K, eval x den ≠ 0 ∧ y = fun i => eval x (num i) / eval x den}
  apply extend_ground_relations S z
  · intro q hq
    apply hz q
    apply (generic_rational_relation_iff den num hd q).mpr
    intro x hx
    exact hq _ ⟨x, hx, rfl⟩
  · rintro _ ⟨x, hx, rfl⟩
    let inc := algebraMap K T
    have hn := (map_ne_zero_iff (map inc) (map_injective _ inc.injective)).mpr hd
    have hx' : eval (inc ∘ x) (map inc den) ≠ 0 := by
      rw [← map_eval]
      exact (map_ne_zero_iff inc inc.injective).mpr hx
    have h := specialize_rational_relation (map inc den) (fun i => map inc (num i)) hn p hp (inc ∘ x) hx'
    have e : (fun i => eval (inc ∘ x) (map inc (num i)) / eval (inc ∘ x) (map inc den)) =
        inc ∘ (fun i => eval x (num i) / eval x den) := by
      funext i
      rw [← map_eval, ← map_eval, ← map_div₀]
      rfl
    rw [e] at h
    exact h

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchTarget

/-! # Choosing the constant displacement in Proposition 9.2

A single target over a finite extension avoids both the parameter boundary and the
zero of the deformed Jacobian. The construction works over the rational function
field in `t`, but the coordinates of the displacement are constants. The displayed
bound controls the cardinality of their finite advice field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial VPVNP.RadicalCertificate

variable {K T I : Type*} [Field K] [Field T] [Algebra K T] {m d D : ℕ}

/-- Total degree of the target equation used to choose the finite grid. -/
def displacementDegree (h tableDegree rowDegree : ℕ) : ℕ :=
  perronSimplexBound (h+1) ((h*(2*rowDegree)+1)*(tableDegree+1)+1)

/-- The product of the boundary coordinate and the cleared Jacobian determinant
on the specified chart. -/
noncomputable def chartException (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T) :
    MvPolynomial (Option (Fin m) ⊕ I) T :=
  X (.inl none) * rename (Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det

/-- One polynomial identity excludes the boundary and singular locus on all generic
fibers over targets where its left side is nonzero. -/
theorem graph_deformation_exception [Infinite K] [Infinite T] [Algebra (Polynomial K) T]
    [IsScalarTower K (Polynomial K) T] [IsFractionRing (Polynomial K) T]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (hd : ∀ i, (Y i).totalDegree ≤ d)
    (den : MvPolynomial (Fin m) K) (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0)
    (hden : den.totalDegree ≤ D) (hnum : ∀ j, (num j).totalDegree ≤ D)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T) (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ f : MvPolynomial (Fin m) T, f ≠ 0 ∧ f.totalDegree ≤ displacementDegree m d D ∧
      ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  let inc := algebraMap K T
  let t := algebraMap (Polynomial K) T Polynomial.X
  let J := (jacobianNumerator t (map inc den) (fun i => map inc (num i))).det
  have hJ : J ≠ 0 := generic_jacobianNumerator_ne_zero den num hne
  have hN : graphChartMap Y k (X (.inl none)) ≠ 0 := by
    change eval₂Hom _ _ (X _) ≠ 0
    rw [eval₂Hom_X']
    change 1 / homogeneousParameters (Fin m) T k ≠ 0
    cases k with
    | none => simp [homogeneousParameters]
    | some i =>
      apply div_ne_zero one_ne_zero
      exact (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)
  let exc : MvPolynomial (Option (Fin m) ⊕ I) T := X (.inl none) * rename (Sum.inl ∘ chartIndex k) J
  have he : graphChartMap Y k exc ≠ 0 := by
    change graphChartMap Y k (_ * _) ≠ 0
    rw [map_mul]
    exact mul_ne_zero hN (graphChart_rename_ne_zero Y k J hJ)
  have hm (p : MvPolynomial (Fin m) K) : (map inc p).totalDegree = p.totalDegree := by
    simp only [totalDegree, support_map_of_injective p inc.injective]
  have hJD : J.totalDegree ≤ m*(2*D) := by
    simpa using jacobianNumerator_det_degree t (map inc den) (fun i => map inc (num i))
      ((hm den) ▸ hden) (fun i => (hm (num i)) ▸ hnum i)
  have hED : exc.totalDegree ≤ m*(2*D)+1 := by
    apply (totalDegree_mul ..).trans
    rw [totalDegree_X, Nat.add_comm]
    exact Nat.add_le_add_right ((totalDegree_rename_le ..).trans hJD) _
  exact graphChart_bad_locus Y k hd exc ψ he hED (fun i => (hψ i).trans (by omega))

/-- Choose a finite extension and a single constant target for the generic deformation.
Its field cardinality is at most the ground cardinality times the target degree bound. -/
theorem exists_good_displacement (E₀ : Type*) [Field E₀] [Fintype E₀] [Algebra E₀ K]
    [IsAlgClosed K] [Infinite T] [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m))
    (hd : ∀ i, (Y i).totalDegree ≤ d) (den : MvPolynomial (Fin m) K)
    (num : Fin m → MvPolynomial (Fin m) K) (hne : den ≠ 0) (hden : den.totalDegree ≤ D)
    (hnum : ∀ j, (num j).totalDegree ≤ D) (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (hψ : ∀ i, (ψ i).totalDegree ≤ 1) :
    let t := algebraMap (Polynomial K) T Polynomial.X
    let exc : MvPolynomial (Option (Fin m) ⊕ I) T :=
      chartException k t (map (algebraMap K T) den) (fun i => map (algebraMap K T) (num i))
    ∃ E : IntermediateField E₀ K, Finite E ∧
      Nat.card E ≤ Fintype.card E₀ * max (displacementDegree m d D) 1 ∧
      ∃ (v : Fin m → E) (f : MvPolynomial (Fin m) T),
        eval (fun i => algebraMap K T (v i : K)) f ≠ 0 ∧
        ∃ q, graphChartMap Y k (aeval ψ f - exc*q) = 0 := by
  classical
  obtain ⟨f, hf, hfd, q, hq⟩ := graph_deformation_exception Y k hd den num hne hden hnum ψ hψ
  obtain ⟨E, hE, hlo, hhi⟩ := exists_gridExtension E₀ K (displacementDegree m d D)
  let := Fintype.ofFinite E
  let inc := (algebraMap K T).comp E.subtype
  obtain ⟨v, hv⟩ := exists_constants_avoiding inc (fun _ : Fin 1 => f) (fun _ => hf)
    (by simpa [← Nat.card_eq_fintype_card] using hfd.trans_lt hlo)
  exact ⟨E, hE, hhi, v, f, hv 0, q, hq⟩

/-- At a graph point above a good target both the boundary coordinate and the chart
Jacobian numerator are nonzero. This applies to points over arbitrary extensions. -/
theorem good_displacement_regular {L : Type*} [Field L] [Algebra T L]
    (Y : I → MvPolynomial (Fin m) T) (k : Option (Fin m)) (t : T)
    (den : MvPolynomial (Fin m) T) (num : Fin m → MvPolynomial (Fin m) T)
    (ψ : Fin m → MvPolynomial (Option (Fin m) ⊕ I) T)
    (f : MvPolynomial (Fin m) T) (q : MvPolynomial (Option (Fin m) ⊕ I) T)
    (he : graphChartMap Y k (aeval ψ f - chartException k t den num * q) = 0)
    (z : Option (Fin m) ⊕ I → L) (hz : RingHom.ker (graphChartMap Y k) ≤ RingHom.ker (aeval z).toRingHom)
    (hf : aeval (fun i => aeval z (ψ i)) f ≠ 0) :
    z (.inl none) ≠ 0 ∧ aeval (z ∘ Sum.inl ∘ chartIndex k) (jacobianNumerator t den num).det ≠ 0 := by
  have h : aeval z (aeval ψ f - chartException k t den num * q) = 0 := hz he
  rw [map_sub, map_mul, sub_eq_zero, ← AlgHom.comp_apply (aeval z) (aeval ψ), comp_aeval] at h
  rw [h, mul_ne_zero_iff] at hf
  simpa only [chartException, map_mul, aeval_X, aeval_rename, mul_ne_zero_iff, Function.comp_assoc]
    using hf.1

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchAffineJacobian

/-! # The Jacobian in the original affine parameters

The cleared deformation equations are expressed in the original affine coordinates.
At a root their Jacobian differs by a nonzero row factor from the quotient-rule matrix
of the displacement map. Its leading term in the deformation parameter is the chart
change. At a single coordinate point this chart change is diagonal with entries `±1`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial
open scoped Matrix

variable {K T L : Type*} [Field K] [Field T] [Field L] [Algebra K T] [Algebra T L] {m : ℕ}

/-- Original-affine-coordinate denominator for chart `k`. -/
noncomputable def affineChartDen (k : Option (Fin m)) : MvPolynomial (Fin m) K := k.elim 1 X

/-- Original-affine-coordinate numerator of the `j`th independent chart variable. -/
noncomputable def affineChartNum (k : Option (Fin m)) (j : Fin m) : MvPolynomial (Fin m) K :=
  (chartIndex k j).elim 1 X

/-- The chart numerator and denominator degrees in the affine parameters. -/
theorem affineChart_degrees (k : Option (Fin m)) :
    (affineChartDen (K := K) k).totalDegree ≤ 1 ∧
      ∀ j, (affineChartNum (K := K) k j).totalDegree ≤ 1 := by
  constructor
  · cases k <;> simp [affineChartDen]
  · intro j
    rcases h : chartIndex k j with _ | i <;> simp [affineChartNum, h]

omit [Algebra K T] in
private theorem generic_two_matrix (inc : K →+* T) (lift : Polynomial K →+* T)
    (hi : Function.Injective lift) (hc : ∀ k, lift (Polynomial.C k) = inc k)
    (A B : Matrix (Fin m) (Fin m) K) (hB : B.det ≠ 0) :
    (inc.mapMatrix A + (lift Polynomial.X) • inc.mapMatrix B).det ≠ 0 := by
  let t := lift Polynomial.X
  have hfactor : inc.mapMatrix A + t • inc.mapMatrix B =
      (Matrix.scalar (Fin m) t + inc.mapMatrix (A*B⁻¹)) * inc.mapMatrix B := by
    rw [add_mul, ← map_mul, B.nonsing_inv_mul_cancel_right _ (isUnit_iff_ne_zero.mpr hB), add_comm]
    congr 1
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  rw [hfactor, Matrix.det_mul, ← RingHom.map_det]
  exact mul_ne_zero (determinant_generic_scalar inc lift hi hc _) ((map_ne_zero_iff inc inc.injective).mpr hB)

private theorem chart_jacobian_at_axis (k : Option (Fin m)) :
    let z : Fin m → K := fun i => if k = some i then 1 else 0
    (eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k)) =
      Matrix.diagonal (fun i => if k = some i then (-1 : K) else 1) := by
  intro z
  ext i j
  cases k with
  | none =>
    by_cases h : i = j <;> simp [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
      Matrix.scalar, Matrix.diagonal, Pi.single_apply, h]
  | some k =>
    by_cases hki : k = i <;> by_cases hkj : k = j <;> by_cases hij : i = j <;>
      simp_all [jacobianNumerator, affineChartDen, affineChartNum, chartIndex,
        Matrix.scalar, Matrix.diagonal, Pi.single_apply, z, eq_comm]

/-- Determinant numerator for `Aᵢ(x) / den(x) + t zᵢ(x)`, written in the original
affine variables. -/
noncomputable def affineDisplacementJacobian (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) : MvPolynomial (Fin m) T :=
  (jacobianNumerator 0 (affineChartDen k) (fun i => A i + C t * affineChartNum k i)).det

private theorem affine_displacement_pencil (k : Option (Fin m)) (t : T) (z : Fin m → K)
    (A : Fin m → MvPolynomial (Fin m) K) :
    let inc := algebraMap K T
    (eval (inc ∘ z)).mapMatrix (jacobianNumerator 0 (affineChartDen k)
      (fun i => map inc (A i) + C t * affineChartNum k i)) =
      inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) +
      t • inc.mapMatrix ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))) := by
  intro inc
  have hd : map inc (affineChartDen (K := K) k) = affineChartDen (K := T) k := by
    cases k <;> simp [affineChartDen]
  have hn (i) : map inc (affineChartNum (K := K) k i) = affineChartNum (K := T) k i := by
    cases he : chartIndex k i <;> simp [affineChartNum, he]
  ext i j
  simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add,
    RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, map_sub, map_mul, map_add, pderiv_C_mul, eval_C]
  rw [← hd, ← hn, pderiv_map, pderiv_map, pderiv_map]
  simp only [← map_eval]
  ring

/-- The actual affine-coordinate displacement determinant is a nonzero polynomial over
the rational deformation field, in every characteristic. -/
theorem affineDisplacementJacobian_generic [Algebra (Polynomial K) T] [IsScalarTower K (Polynomial K) T]
    [IsFractionRing (Polynomial K) T] (k : Option (Fin m)) (A : Fin m → MvPolynomial (Fin m) K) :
    affineDisplacementJacobian k (algebraMap (Polynomial K) T Polynomial.X)
      (fun i => map (algebraMap K T) (A i)) ≠ 0 := by
  let z : Fin m → K := fun i => if k = some i then 1 else 0
  let inc := algebraMap K T
  let lift := algebraMap (Polynomial K) T
  have hB : ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) (affineChartNum k))).det ≠ 0 := by
    rw [chart_jacobian_at_axis (K := K) k, Matrix.det_diagonal]
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    split <;> simp
  have hn := generic_two_matrix inc lift (IsFractionRing.injective _ _)
    (fun a => (IsScalarTower.algebraMap_apply K (Polynomial K) T a).symm)
    ((eval z).mapMatrix (jacobianNumerator 0 (affineChartDen k) A)) _ hB
  intro hz
  have h := congrArg (eval (inc ∘ z)) hz
  change eval (inc ∘ z) (jacobianNumerator 0 (affineChartDen k)
    (fun i => map inc (A i) + C (lift Polynomial.X) * affineChartNum k i)).det = _ at h
  rw [RingHom.map_det, affine_displacement_pencil, map_zero] at h
  exact hn h

/-- A degree bound on the affine displacement determinant, independent of the target. -/
theorem affineDisplacementJacobian_degree (k : Option (Fin m)) (t : T)
    (A : Fin m → MvPolynomial (Fin m) T) {d : ℕ} (hd : 1 ≤ d) (hA : ∀ i, (A i).totalDegree ≤ d) :
    (affineDisplacementJacobian k t A).totalDegree ≤ m*(2*d) := by
  obtain ⟨hb, hn⟩ := affineChart_degrees (K := T) k
  have h (i) : (A i + C t * affineChartNum k i).totalDegree ≤ d := by
    apply (totalDegree_add ..).trans (max_le (hA i) _)
    exact (totalDegree_mul ..).trans (by simpa using (hn i).trans hd)
  simpa [affineDisplacementJacobian] using jacobianNumerator_det_degree 0 _ _ (hb.trans hd) h

/-- The original affine row after clearing the common chart denominator. -/
noncomputable def affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (i : Fin m) : MvPolynomial (Fin m) T :=
  A i + C t * affineChartNum k i - C (t*v i) * affineChartDen k

/-- Nonvanishing of the target-independent numerator at a root gives a nonsingular
Jacobian for the actual cleared affine equations. -/
theorem nonsingular_affineRow (k : Option (Fin m)) (t : T) (A : Fin m → MvPolynomial (Fin m) T)
    (v : Fin m → T) (x : Fin m → L) (hroot : ∀ i, aeval x (affineRow k t A v i) = 0)
    (hn : aeval x (affineDisplacementJacobian k t A) ≠ 0) :
    (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))).det ≠ 0 := by
  let P := fun i => A i + C t * affineChartNum k i
  let den := affineChartDen (K := T) k
  have hr (i) : aeval x (P i) = algebraMap T L (t*v i) * aeval x den := by
    have h := hroot i
    change aeval x (P i - C _ * den) = 0 at h
    simpa only [map_sub, map_mul, aeval_C, sub_eq_zero] using h
  have he : (aeval x).mapMatrix (jacobianNumerator 0 den P) =
      (aeval x den) • (Matrix.of fun i j => aeval x (pderiv j (affineRow k t A v i))) := by
    ext i j
    change _ = _ * aeval x (pderiv j (P i - C (t*v i) * den))
    rw [(pderiv j).map_sub, pderiv_C_mul]
    simp only [jacobianNumerator, map_zero, zero_mul, Matrix.scalar, zero_add, AlgHom.mapMatrix_apply,
      Matrix.map_apply, Matrix.of_apply, map_sub, map_mul, aeval_C, hr]
    ring
  change aeval x (jacobianNumerator 0 den P).det ≠ 0 at hn
  rw [(aeval x).map_det, he, Matrix.det_smul] at hn
  exact (mul_ne_zero_iff.mp hn).2

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveIsolated

/-!
# Isolation of a retained point of the weighted special fiber

A finite common zero locus of the chart equations and the special-fiber
cuts implies that every prime of the corresponding fiber is a closed
point. This remains true for any polynomial deformation with the same
constant terms.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial

/-- For a deformation of finitely many cuts in an affine presentation, a
character at a retained point is minimal over the special-fiber ideal. -/
theorem isolated_point_of_finite_fiber {K R σ ι : Type*}
    [Field K] [IsAlgClosed K] [Finite σ] [CommRing R] [Algebra K R]
    (ρ : MvPolynomial σ K →+* R) (surj : Function.Surjective ρ)
    (D : ι → MvPolynomial σ K) (δ : ι → Polynomial R)
    (constant : ∀ i, (δ i).eval 0 = ρ (D i))
    (finite : {x ∈ zeroLocus K (RingHom.ker ρ) | ∀ i, eval x (D i) = 0}.Finite)
    (χ : R →ₐ[K] K) (retained : ∀ i, χ (ρ (D i)) = 0) :
    RingHom.ker (Polynomial.aevalTower χ 0) ∈
      (Ideal.span (Set.range δ) ⊔ Ideal.span {Polynomial.X}).minimalPrimes := by
  let m := RingHom.ker (Polynomial.aevalTower χ 0)
  let e := Polynomial.evalRingHom (0 : R)
  have esurj : Function.Surjective e := fun r => ⟨Polynomial.C r, Polynomial.eval_C⟩
  have hcomp : (Polynomial.aevalTower χ 0).toRingHom = χ.toRingHom.comp e := by
    apply Polynomial.ringHom_ext
    · intro r
      change (Polynomial.aevalTower χ 0) (Polynomial.C r) = χ ((Polynomial.C r).eval 0)
      rw [Polynomial.aevalTower_C, Polynomial.eval_C]
    · change (Polynomial.aevalTower χ 0) Polynomial.X = χ (Polynomial.X.eval 0)
      rw [Polynomial.aevalTower_X, Polynomial.eval_X, map_zero]
  have hm : m.IsMaximal := RingHom.ker_isMaximal_of_surjective (Polynomial.aevalTower χ 0)
    fun r => ⟨algebraMap K _ r, (Polynomial.aevalTower χ 0).commutes r⟩
  refine ⟨⟨hm.isPrime, sup_le (Ideal.span_le.mpr (Set.range_subset_iff.mpr ?_))
    ((Ideal.span_le.mpr ∘ Set.singleton_subset_iff.mpr) (Polynomial.aevalTower_X χ 0))⟩, ?_⟩
  · intro i
    change (Polynomial.aevalTower χ 0).toRingHom (δ i) = 0
    rw [hcomp]
    change χ ((δ i).eval 0) = 0
    rw [constant, retained]
  · intro Q hQ hQm
    let :=  hQ.1
    have kerle : RingHom.ker e ≤ Q := by
      simpa [e, Polynomial.ker_evalRingHom] using (le_sup_right.trans hQ.2)
    let J := Q.map e
    have : J.IsPrime := Ideal.map_isPrime_of_surjective esurj kerle
    have hd (i : ι) : D i ∈ J.comap ρ := by
      have inc : Ideal.span (Set.range δ) ≤ Q := le_sup_left.trans hQ.2
      have mem : δ i ∈ Q := inc (Ideal.subset_span (Set.mem_range_self i))
      change ρ (D i) ∈ Q.map e
      rw [← constant]
      exact Ideal.mem_map_of_mem e mem
    have : (J.comap ρ).IsMaximal := prime_isMaximal_of_finite_locus (J.comap ρ)
      (finite.subset (fun x hx => ⟨fun p hp => hx p
        (show ρ p ∈ J from (RingHom.mem_ker.mp hp) ▸ J.zero_mem),
        fun i => hx (D i) (hd i)⟩))
    have hJ : ((J.comap ρ).map ρ).IsMaximal := Ideal.IsMaximal.map_of_surjective_of_ker_le surj
      (fun _ hx => show _ ∈ J from (RingHom.mem_ker.mp hx) ▸ J.zero_mem)
    have : J.IsMaximal := by simpa only [Ideal.map_comap_of_surjective ρ surj] using hJ
    have hQmax := Ideal.comap_isMaximal_of_surjective e esurj (K := J)
    rw [show J.comap e = Q from (Ideal.comap_map_of_surjective e esurj Q).trans
      (sup_eq_left.mpr kerle)] at hQmax
    exact (hQmax.eq_of_le hm.ne_top hQm).ge

end Branch

end BorderVNP
end Computability
end OAI

end
