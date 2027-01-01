module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0120
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0088
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import Mathlib.Tactic.IntervalCases
public import OAI.Computability.BorderVNP.PlaneProof.S0122
public import OAI.Computability.BorderVNP.PlaneProof.S0003

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableAddressImage

/-! # The scheduler's word image gives the abstract routing address tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- The unordered pair-width array as the matrix required by the round-robin layout. -/
def TableLayout.widthMatrix (l : TableLayout) (row : ℕ → TableRow) (u v : Fin l.teams) : ℕ :=
  l.pairWidth row l.count (u.val*l.teams+v.val)

/-- The word-level partner length equals the public schedule's list length. -/
theorem TableLayout.partnerLength_eq (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.partnerLength row u v j = Routing.scheduledLength u j v (Routing.demand (l.widthMatrix row) u j) := by
  simp only [TableLayout.partnerLength, u.isLt, v.isLt, j.isLt, and_self, dite_true]
  by_cases h : u = j
  · subst j
    simp [Routing.scheduledLength]
  · rw [Routing.demand, ite_eq_right h]
    rfl

/-- Every word of the cubic prefix array equals its corresponding abstract base offset. -/
theorem TableLayout.legPrefix_eq_baseOffset (l : TableLayout) (row : ℕ → TableRow) (u v j : Fin l.teams) :
    l.legPrefix row u v j = Routing.baseOffset (l.widthMatrix row) u v j := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun i _ => l.partnerLength_eq row u v (Fin.castLE j.isLt.le i)

/-- The square array of used lengths agrees with the oriented load computed from actual
cyclic relay assignment. -/
theorem TableLayout.legPrefix_eq_legLoad (l : TableLayout) (row : ℕ → TableRow) (hR : 2 < l.teams)
    (u v : Fin l.teams) : l.legPrefix row u v l.teams = Routing.legLoad hR (l.widthMatrix row) u v := by
  rw [TableLayout.legPrefix, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => (l.partnerLength_eq row u v j).trans (Routing.scheduledLength_eq ..)

/-- The four constructed arrays and the complement of their allocated workspace. -/
structure TableLayout.Image (l : TableLayout) (row : ℕ → TableRow) (before after : ℕ → ℕ) : Prop where
  /-- The square width table includes the unused lower triangle. -/
  widths : ∀ k < l.teams^2, after (l.widths+k) = l.pairWidth row l.count k
  /-- Record ordinals agree with the prefix before that record. -/
  ordinals : ∀ i < l.count, after (l.ordinals+i) = l.ordinal row i
  /-- Every oriented partner prefix is present. -/
  offsets : ∀ u < l.teams, ∀ v < l.teams, ∀ j < l.teams,
    after (tripleIndex l.offsets l.teams u v j) = l.legPrefix row u v j
  /-- All oriented totals are present. -/
  totals : ∀ u < l.teams, ∀ v < l.teams,
    after (pairIndex l.used l.teams u v) = l.legPrefix row u v l.teams
  /-- No memory outside the four output arrays was written. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x →
    ¬ l.contains .offsets x → ¬ l.contains .used x → after x = before x

/-- The constructed physical arrays satisfy the frame-addressed `AddressTables`
predicate consumed by the endpoint and relay code. -/
theorem TableLayout.Image.addressTables {l : TableLayout} {row : ℕ → TableRow} {w : ℕ}
    {before after : ℕ → ℕ} (image : l.Image row before after) (al : l.Allocated w)
    (pub : Arg → ℕ) (hf : pub 0 = l.frame) (loaded : l.frameFields before) :
    AddressTables al.teamCount (l.widthMatrix row) pub after := by
  have frame (i : ℕ) (hi : i < 21) : frameField pub after i = before (l.frame+i) := by
    rw [frameField, hf]
    have inside := l.contains_offset (a := .frame) hi
    exact image.outside _ (al.separate .frame .widths _ (by decide) inside)
      (al.separate .frame .ordinals _ (by decide) inside)
      (al.separate .frame .offsets _ (by decide) inside)
      (al.separate .frame .used _ (by decide) inside)
  obtain ⟨ht,_,_,_,ho,hu,_⟩ := loaded
  refine ⟨(frame 1 (by decide)).trans ht, fun u v j => ?_, fun u v => ?_⟩
  · rw [frame 17 (by decide), ho, image.offsets _ u.isLt _ v.isLt _ j.isLt]
    exact l.legPrefix_eq_baseOffset row u v j
  · rw [frame 18 (by decide), hu, image.totals _ u.isLt _ v.isLt]
    exact l.legPrefix_eq_legLoad row al.teamCount u v

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueGeometricBranch

/-!
# Applying the residue diagonal to the geometric branch of Proposition 9.2

The affine time coordinate and Jacobian are recovered from the generic
equations over `E(t)`. The discrete place provides its own uniformizer
and preserves the original prime-field boundary values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Residue ResidueBox ResiduePins Residue.JetRing Module Matrix MvPolynomial IsLocalRing
open scoped BigOperators Matrix Classical

universe u

variable {Pin Wire Proc β E : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] (p : ℕ) [Fact p.Prime] [CharP E p] [Algebra (ZMod p) E]

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a nonzero pin acting on every signed row. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_rows (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ Ω : I → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : I),
        ∑ j, pinEntry (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  let F := DeformationField E
  let K := branch.L
  let V := branch.place
  let ψ := (algebraMap F K).comp (algebraMap (Polynomial E) F)
  let : Algebra (Polynomial E) K := ψ.toAlgebra
  let : IsScalarTower (Polynomial E) F K := .of_algebraMap_eq fun _ => rfl
  have he : ψ.comp Polynomial.C = algebraMap E K := by
    apply RingHom.ext
    intro a
    change algebraMap F K (algebraMap (Polynomial E) F (algebraMap E (Polynomial E) a)) = _
    rw [← IsScalarTower.algebraMap_apply E (Polynomial E) F, ← IsScalarTower.algebraMap_apply E F K]
  let : IsScalarTower E (Polynomial E) K := .of_algebraMap_eq fun a => (RingHom.congr_fun he a).symm
  let : CharP K p := charP_of_injective_ringHom (algebraMap E K).injective p
  let : Algebra (ZMod p) K := ZMod.algebra _ _
  let : IsDiscreteValuationRing V := branch.discrete
  let coeff : E →+* V := (algebraMap E K).codRestrict V.toSubring
    (finite_constants_regular (algebraMap E K) V)
  let : CharP V p := charP_of_injective_ringHom coeff.injective p
  let : CharP (ResidueField V) p := charP_of_injective_ringHom ((residue V).comp coeff).injective p
  let : Finite (ResidueField V) := inferInstanceAs (Finite (ResidueField branch.place))
  obtain ⟨π,hπ⟩ := IsDiscreteValuationRing.exists_irreducible V
  have hψ : Function.Injective ψ := (algebraMap F K).injective.comp (IsFractionRing.injective _ _)
  let t : Kˣ := Units.mk0 (ψ Polynomial.X) ((map_ne_zero_iff ψ hψ).mpr Polynomial.X_ne_zero)
  obtain ⟨hg,hJ⟩ := branch_affine_equations branch
  change ∀ i, eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (g i) = 0 at hg
  change eval₂Hom (ψ.comp Polynomial.C) (fun j => j.elim (t : K) branch.x) (boxJacobian g) ≠ 0 at hJ
  rw [he] at hg hJ
  rw [eval_boxJacobian] at hJ
  apply signed_branch_rows V p π hπ t rfl branch.parameter_zero k s e
    branch.x branch.generates g hg hJ B L hL
  · exact fun i => (branch.outputs i).1
  · intro i
    have hc := (branch.outputs i).2
    change eval₂ (algebraMap E K) branch.x (numberedTable E _ k s i) -
      algebraMap E K ((Int.castRingHom E) ((rename e (Pstar (k+1))).coeff i.val)) ∈ V.nonunits at hc
    have hh (z : ℤ) : algebraMap E K (Int.castRingHom E z) =
        algebraMap (ZMod p) K (Int.castRingHom (ZMod p) z) := RingHom.congr_fun
      (Subsingleton.elim ((algebraMap E K).comp (Int.castRingHom E))
        ((algebraMap (ZMod p) K).comp (Int.castRingHom (ZMod p)))) z
    simpa only [coeffVector, coeff_map, hh] using hc

/-- The genuine arithmetic branch constructed for the entire signed table yields
a uniformly bounded Frobenius power and a distinguished nonzero pin. These are
chosen before every subsequent layout, input encoding, and term expansion. -/
theorem geometric_branch_excludes_unit_evaluator (k s : ℕ)
    (e : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (branch : GeometricBranch (numberedTable E (2*(k+1)) k s)
      (Int.castRingHom E ∘ coeffVector (k+1) (rename e (Pstar (k+1))))
      (fun i => genericRow (g i)))
    [Finite (ResidueField branch.place)]
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    let I := Index β (Fin h) H
    ∃ r > 0, p^r ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^r) = a) ∧
      ∃ (Ω : I → ZMod p) (star : I), Ω star ≠ 0 ∧
      ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (encode : I → Pin → Bool)
        (Path : I → Type u) [∀ i, Fintype (Path i)]
        (μ : ∀ i, Path i → Fin h →₀ ℕ) (a : ∀ i, Path i → E),
        (∀ i, numberedSubstituted E k s e layout (encode i) =
          ∑ j, monomial (μ i j) (a i j)) →
        ∃ j, (signedContraction layout (encode j) : ZMod p) ≠
          (if j = star then 1 else 0) + ∑ i, ∑ l,
            entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g (μ i l) i j (a i l) := by
  intro h S H I
  obtain ⟨r, hr, hbound, hfix, Ω, ⟨star, hstar⟩, hrow⟩ :=
    geometric_branch_rows (Pin := Pin) (Wire := Wire) p k s e g branch B L hL
  refine ⟨r, hr, hbound, hfix, Ω, star, hstar, ?_⟩
  intro layout encode Path _ μ a hex
  by_contra! hcol
  exact incompatible_assignment_evaluator
    (entryWeight p B H (p^r) (pow_pos (Fact.out : p.Prime).pos r) g)
    star Ω (fun j => (signedContraction layout (encode j) : ZMod p)) hstar
    (fun i => numberedSubstituted E k s e layout (encode i)) μ a hex
    (fun i => hrow layout (encode i) i) hcol

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableIntervalImage

/-! # The accumulating unordered width and ordinal arrays

One store saves the old pair width at the record's ordinal slot. A nonlocal record
then updates its single pair-width entry. This recurrence proves the exact prefix
image and preserves all addresses outside the two writable arrays.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory update for one complete interval in the record pass. -/
def TableLayout.storeRecord (l : TableLayout) (r : TableRow) (i : ℕ) (mem : ℕ → ℕ) : ℕ → ℕ :=
  let k := l.widths+l.pairKey r.first r.second
  if r.first = r.second then Function.update mem (l.ordinals+i) 0
  else Function.update (Function.update mem (l.ordinals+i) (mem k)) k (mem k+r.width)

/-- The full width table, completed ordinal prefix, and preserved external contents
after processing exactly the first `i` descriptors. -/
structure TableLayout.IntervalImage (l : TableLayout) (row : ℕ → TableRow)
    (before : ℕ → ℕ) (i : ℕ) (mem : ℕ → ℕ) : Prop where
  /-- The square table records every unordered pair's cumulative width. -/
  widths : ∀ k < l.teams^2, mem (l.widths+k) = l.pairWidth row i k
  /-- Every processed interval has the starting ordinal of that interval. -/
  ordinals : ∀ j < i, mem (l.ordinals+j) = l.ordinal row j
  /-- Other arrays and unallocated addresses retain their initial contents. -/
  outside : ∀ x, ¬ l.contains .widths x → ¬ l.contains .ordinals x → mem x = before x

/-- A transmission's accessed fields lie in the actual allocated record array. -/
theorem TableLayout.contains_record {l : TableLayout} {i q : ℕ} (hi : i < l.count) (hq : q < 7) :
    l.contains .records (7*i+l.records+q) := by
  change l.records ≤ _ ∧ _ < l.records+7*l.count
  omega

/-- Neither of the two output stores can alter a source descriptor. -/
theorem TableLayout.IntervalImage.recordsMatch {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (initial : l.recordsMatch row before) : l.recordsMatch row mem := by
  intro j hj
  have hold (q : ℕ) (hq : q < 7) : mem (7*j+l.records+q) = before (7*j+l.records+q) :=
    h.outside _ (al.separate .records .widths _ (by decide) (l.contains_record hj hq))
      (al.separate .records .ordinals _ (by decide) (l.contains_record hj hq))
  have e := initial j hj
  dsimp only
  rw [← Nat.add_zero (7*j+l.records), hold 0 (by decide), Nat.add_zero, hold 1 (by decide),
    hold 2 (by decide), hold 3 (by decide)]
  exact e

/-- The prefix invariant is preserved by the exact ordinal and width stores. -/
theorem TableLayout.IntervalImage.store {l : TableLayout} {w i : ℕ} {row : ℕ → TableRow}
    {before mem : ℕ → ℕ} (h : l.IntervalImage row before i mem) (al : l.Allocated w)
    (fit : l.RowsFit w row) (hi : i < l.count) :
    l.IntervalImage row before (i+1) (l.storeRecord (row i) i mem) := by
  have hk : (l.pairKey (row i).first (row i).second) < l.teams^2 := l.pairKey_lt (fit.labels i hi).2.1 (fit.labels i hi).2.2
  have ha : l.contains .widths (l.widths+(l.pairKey (row i).first (row i).second)) := l.contains_offset (a := .widths) hk
  have ho : l.contains .ordinals (l.ordinals+i) := l.contains_offset (a := .ordinals) hi
  have disjoint (k j : ℕ) (kfit : k < l.teams^2) (jfit : j < l.count) : l.widths+k ≠ l.ordinals+j :=
    fun e => al.separate .widths .ordinals _ (by decide) (l.contains_offset (a := .widths) kfit)
      (e ▸ l.contains_offset (a := .ordinals) jfit)
  constructor
  · intro k kfit
    have hd := disjoint k i kfit hi
    rw [TableLayout.pairWidth, Finset.sum_range_succ]
    by_cases eq : (row i).first = (row i).second
    · simp only [TableLayout.storeRecord, eq, ite_true, Function.update_of_ne hd,
        ne_eq, not_true_eq_false, false_and, ite_false, Nat.add_zero]
      exact h.widths k kfit
    · by_cases he : (l.pairKey (row i).first (row i).second) = k
      · subst k
        simpa [TableLayout.storeRecord, eq, TableLayout.pairWidth] using congrArg (· + (row i).width) (h.widths (l.pairKey (row i).first (row i).second) hk)
      · have hn : l.widths+k ≠ l.widths+(l.pairKey (row i).first (row i).second) := by omega
        simp only [TableLayout.storeRecord, eq, ite_false, Function.update_of_ne hn, Function.update_of_ne hd,
          he, and_false, Nat.add_zero]
        exact h.widths k kfit
  · intro j hj
    have hji : j ≤ i := by omega
    have hd := (disjoint (l.pairKey (row i).first (row i).second) j hk (by omega)).symm
    by_cases e : j = i
    · subst j
      by_cases eq : (row i).first = (row i).second
      · simp only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_true, Function.update_self]
      · simpa only [TableLayout.storeRecord, TableLayout.ordinal, eq, ite_false, Function.update_of_ne hd,
          Function.update_self] using h.widths (l.pairKey (row i).first (row i).second) hk
    · have hn : l.ordinals+j ≠ l.ordinals+i := by omega
      by_cases eq : (row i).first = (row i).second <;>
        simpa [TableLayout.storeRecord, eq, Function.update_of_ne hd, Function.update_of_ne hn]
          using h.ordinals j (by omega)
  · intro x hn ho'
    have ha' : x ≠ l.widths+(l.pairKey (row i).first (row i).second) := fun e => hn (e ▸ ha)
    have ho'' : x ≠ l.ordinals+i := fun e => ho' (e ▸ ho)
    by_cases eq : (row i).first = (row i).second <;>
      simpa [TableLayout.storeRecord, eq, Function.update_of_ne ha', Function.update_of_ne ho'']
        using h.outside x hn ho'

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PrivatePlacementPass

/-! # Native placement of private descriptions after supplied cell inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.PrivatePlacement

open VPVNP.BurstRAM

/-- Geometry and public dimensions read at the start of the placement pass. -/
structure Layout where
  /-- Start of the public frame. -/
  frame : ℕ
  /-- The two-word placement table for original sites. -/
  raw : ℕ
  /-- Number of original sites. -/
  entries : ℕ
  /-- Padded description width. -/
  desc : ℕ
  /-- Number of final cells. -/
  cells : ℕ
  /-- Number of physical cables. -/
  cables : ℕ
  /-- Base of the two incidence words per cable. -/
  incidence : ℕ
  /-- Reserved address capacity for the checked report tail following supplied words. -/
  gap : ℕ

/-- Supplied counts follow the two incidence entries of each physical cable. -/
def Layout.supplied (l : Layout) := l.incidence+2*l.cables

/-- Zero-initialized running counts immediately follow the supplied counts. -/
def Layout.scratch (l : Layout) := l.supplied+l.cells

/-- Original cell destination in the first word of a placement record. -/
def Layout.owner (l : Layout) (before : ℕ → ℕ) (i : ℕ) := before (l.raw+2*i)

/-- Total private description width in earlier records assigned to cell `c`. -/
def prefixCounts (owner : ℕ → ℕ) (desc i c : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, if owner j = c then desc else 0

/-- Read public configuration, calculate the two count-array pointers, and clear the row index. -/
def setup : Code := .block [
  .constant 1 1, .constant 2 2, readFrame 3 62 63 64, readFrame 4 62 63 66,
  readFrame 5 62 63 69, readFrame 6 62 63 87, readFrame 7 62 63 11,
  readFrame 8 62 63 7, .binary .mul 8 2 8, .binary .add 6 6 8,
  .binary .add 7 6 7, readFrame 9 62 63 92, .constant 8 8, .binary .add 9 9 8,
  .load 9 9, .constant 10 0]

/-- Read the original cell, write its new private slot, and add one description
width to that cell's running count. -/
def step : Code := .block [
  .binary .mul 11 2 10, .binary .add 11 3 11, .load 12 11, .binary .add 11 11 1,
  .binary .add 13 6 12, .load 14 13, .binary .add 15 7 12, .load 16 15,
  .binary .add 17 14 9, .binary .add 17 17 16, .store 11 17, .binary .add 16 16 5, .store 15 16,
  .binary .add 10 10 1]

/-- The pass traverses the original sites exactly once. -/
def program : Code := .seq setup (.whileLt 10 4 step)

end RoutingISA.PrivatePlacement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressOutputs

/-! # Checked canonical outputs of the sparse cell allocation program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressViews

open Crossing CellAddresses CellAddressPhysical ParseBatchSort CellAddressCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0105 (srcKey dstKey sourceRow destRow)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit

/-- The site-view column gives the beginning of the private staging slab in its current cell. -/
theorem site_value (v : N.Site) :
    value (fun j => (frame F).eval x (.inr (.inl (siteID v)),j)) =
      siteBase N cell (cell v) siteID aux ⟨v,rfl⟩ := by
  simp only [frame_eval,row]
  exact frame_absolute N cell aux siteID edgeID portID F (cell v) h fit (.inl (.inr ⟨v,rfl⟩))

/-- The port-view column gives the absolute position of its attached supplied word. -/
theorem port_value (p : P) :
    value (fun j => (frame F).eval x (.inl (.inr (portID p)),j)) =
      portBase N cell (cell (N.attach p)) edgeID portID aux ⟨N.attach p,rfl⟩ ⟨p,rfl⟩ := by
  simp only [frame_eval,row]
  apply (frame_absolute N cell aux siteID edgeID portID F (cell (N.attach p)) h fit (.inr (.inr ⟨p,rfl⟩))).trans
  simp only [absolute,Sum.elim_inr,portBase,CellSlabs.start]
  congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The source sees the unique private cable word or its own crossing endpoint. -/
theorem source_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inl (edgeID e))),j)) =
      wireBase N cell (cell (N.src e)) edgeID portID aux ⟨N.src e,rfl⟩ ⟨e,.inl rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,rfl,hs.symm⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.src e)) := ⟨⟨e,hs⟩,.inl rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [sourceRow N cell siteID edgeID portID _ u rfl] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- The destination sees precisely the same compact private word in the internal case. -/
theorem dest_value (e : N.Edge) :
    value (fun j => (frame F).eval x (.inl (.inl (.inr (edgeID e))),j)) =
      wireBase N cell (cell (N.dst e)) edgeID portID aux ⟨N.dst e,rfl⟩ ⟨e,.inr rfl⟩ := by
  have he : (data F x).loc (.inl (.inl (edgeID e))) = (data F x).loc (.inl (.inr (edgeID e))) ↔
      cell (N.src e) = cell (N.dst e) := by
    rw [srcKey N cell aux siteID edgeID portID F h, dstKey N cell aux siteID edgeID portID F h,
      Fin.val_inj, F.cells.injective.eq_iff]
  simp only [frame_eval,row,he]
  by_cases hs : cell (N.src e) = cell (N.dst e)
  · simp only [wireBase,hs,dite_true,ite_true]
    apply (frame_absolute N cell aux siteID edgeID portID F _ h fit (.inl (.inl ⟨e,hs,rfl⟩))).trans
    simp only [absolute,Sum.elim_inl,CellSlabs.start]
    exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let u : Boundary N cell (cell (N.dst e)) := ⟨⟨e,hs⟩,.inr rfl⟩
    have f := frame_absolute N cell aux siteID edgeID portID F _ h fit (.inr (.inl u))
    rw [destRow N cell siteID edgeID portID _ u hs] at f
    simp only [wireBase,hs,dite_false,ite_false]
    apply f.trans
    simp only [absolute,Sum.elim_inr,CellSlabs.start]
    congr 2; exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- A returned marker is the exact compact end of its region. -/
theorem marker_value (c : Fin C) (i : Fin 3) :
    value (fun j => (frame F).eval x (.inr (.inr (i,c)),j)) =
      guessedSize N cell c + (if i = 0 then 0 else siteSize N cell c aux) +
        (if i = 2 then suppliedSize N cell c else 0) := by
  simp only [frame_eval,row]
  exact frame_marker N cell aux siteID edgeID portID F c h fit i

end Packing.CellAddressViews

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketLayout

/-! # Physical arrays of the per-cell sparse input interval directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA

/-- Bases of the source quadruples, two-word cell headers, output triples and
one writable cursor per cell. All counts are in words or records as indicated. -/
structure Layout where
  /-- Base address of the four-word input records, each carrying a cell index and three payload words. -/
  quads : ℕ
  /-- Number of input records to distribute among the cells. -/
  rows : ℕ
  /-- Number of cell buckets in the directory. -/
  cells : ℕ
  /-- Base address of the two-word headers holding each cell’s start and record count. -/
  pairs : ℕ
  /-- Base address of the three-word payload records after stable grouping by cell. -/
  triples : ℕ
  /-- Base address of the writable cursor for each cell during the distribution pass. -/
  cursors : ℕ

/-- Half-open disjoint address ranges, allowing either physical order. -/
def apart (a width b size : ℕ) : Prop := a+width ≤ b ∨ b+size ≤ a

/-- Exact allocated extents, including the zero-row and zero-cell cases. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  literals : 4 < 2^w
  rowCount : l.rows < 2^w
  cellCount : l.cells < 2^w
  quadEnd : l.quads+4*l.rows ≤ 2^w
  pairEnd : l.pairs+2*l.cells ≤ 2^w
  tripleEnd : l.triples+3*l.rows ≤ 2^w
  cursorEnd : l.cursors+l.cells ≤ 2^w
  qp : apart l.quads (4*l.rows) l.pairs (2*l.cells)
  qt : apart l.quads (4*l.rows) l.triples (3*l.rows)
  qc : apart l.quads (4*l.rows) l.cursors l.cells
  pt : apart l.pairs (2*l.cells) l.triples (3*l.rows)
  pc : apart l.pairs (2*l.cells) l.cursors l.cells
  tc : apart l.triples (3*l.rows) l.cursors l.cells

/-- Six persistent register values for all three stable counting-sort passes. -/
def Layout.Ready (l : Layout) (z : NatState) : Prop :=
  z.reg 2 = l.quads ∧ z.reg 3 = l.rows ∧ z.reg 4 = l.cells ∧
    z.reg 5 = l.pairs ∧ z.reg 6 = l.triples ∧ z.reg 7 = l.cursors

/-- The input emission has produced these sparse positive intervals, in public
occurrence order. Positivity of their lengths is checked by the producer. -/
structure Layout.Input (l : Layout) (tag : Fin l.rows → Fin l.cells)
    (payload : Fin l.rows → Fin 3 → ℕ) (mem : ℕ → ℕ) : Prop where
  cell : ∀ i, mem (l.quads+4*i.val) = (tag i).val
  field : ∀ i j, mem (l.quads+4*i.val+1+j.val) = payload i j

/-- Writes within disjoint half-open arrays cannot alter the same address. -/
theorem apart_ne {a b w v i j : ℕ} (h : apart a w b v) (hi : i < w) (hj : j < v) : a+i ≠ b+j := by
  rcases h with h|h <;> omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexRuns

/-! # Exact memory image and time of the compressed label-index initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) :
    (readFrame d 62 63 f).fixedEval pub z = ⟨Function.update (Function.update
      (Function.update z.reg 63 f.val) 62 (pub 0+f.val)) d (z.mem (pub 0+f.val)),z.mem⟩ := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (z : NatState) (w : ℕ)
    (h : pub 0+f.val < 2^w) : (readFrame d 62 63 f).fixedSafe w pub z := by
  simp (config := { decide := true }) [readFrame, Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

set_option maxHeartbeats 4000000 in
/-- Configuration is obtained from the public words without altering memory. -/
theorem setup_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hf : (pub 0).val+56 < 2^w)
    (hz : let l := layout (pub 0).val (readings m); l.labels*l.labels < 2^w) :
    BoundedRun pub macros setup s m setup.slots
      (Ready (layout (pub 0).val (readings m)) ⟨readings m,0,0⟩) := by
  let z := NatState.ofWords s m
  have safe (d : Reg) (f : Word 8) (z' : NatState) (h : f.val ≤ 56) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z' := frame_safe d f _ z' w (by
    change (pub 0).val+f.val < 2^w; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    constructor
    · rintro ⟨j,hj⟩ hj'
      change j < 18 at hj'
      interval_cases j <;>
        simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          addressOp,layout,Layout.param,NatState.ofWords,readings]
    · simp (config := { decide := true }) [setup,Code.block,Code.fixedEval,frame_eval,Code.evalNat,
          NatState.ofWords]
  · change setup.fixedSafe w (readings pub) z
    change readings m ((pub 0).val+56)*readings m ((pub 0).val+56) < 2^w at hz
    simp (config := { decide := true }) [setup,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,frame_eval,safe,z,NatState.ofWords,readings]
    exact ⟨fun he => by subst w; simp at hf, by omega, by omega, by omega, by omega, hz⟩

/-- Bound register of the physical pass holds precisely its number of rows. -/
theorem Phase.bound_eq (p : Phase) {l : Layout} {a : Acc} {z : NatState}
    (h : Ready l a z) : z.reg p.boundReg = p.count l := by
  cases p <;> exact h.1 _ (by decide)

/-- One tick for each guard and advance, the row slots, and two ticks at the ends. -/
def Phase.ticks (p : Phase) (l : Layout) := p.count l*(p.row.slots+2)+2

/-- Under natural address and volume bounds, the physical counted pass has exactly
the specified memory and volumes at its last iteration. -/
theorem Phase.scan_runs {w : ℕ} (p : Phase) (l : Layout) (a : Acc) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (h : Ready l a (.ofWords s m)) (fit : ∀ i < p.count l, p.room l w i (p.prefix l a i)) :
    BoundedRun pub macros p.scan s m (p.ticks l) (Ready l (p.prefix l a (p.count l))) := by
  let P (i : ℕ) (z : NatState) := Ready l (p.prefix l a i) z ∧ z.reg 20 = i
  let body := Code.seq p.row (.binary .add 20 20 1)
  have hr (i : ℕ) (z : NatState) (hp : P i z) :
      z.reg 20 = i ∧ z.reg p.boundReg = p.count l := ⟨hp.2,p.bound_eq hp.1⟩
  have bound : p.count l < 2^w := (p.bound_eq h) ▸ (s p.boundReg).isLt
  have step (i : ℕ) (hi : i < p.count l) (u : Bank w) (mu : Memory w)
      (hu : P i (.ofWords u mu)) : BoundedRun pub macros body u mu (p.row.slots+1) (P (i+1)) := by
    have row := p.row_eval l _ _ (readings pub) i hu.1 hu.2
    let t := p.row.fixedEval (readings pub) (.ofWords u mu)
    change Ready l _ t ∧ t.reg 20 = i at row
    have one : t.reg 1 = 1 := row.1.1 1 (by decide)
    have safe : body.fixedSafe w (readings pub) (.ofWords u mu) :=
      ⟨p.row_safe l w i _ _ _ hu.1 hu.2 (fit i hi), show t.reg 20+t.reg 1 < 2^w by rw [row.2,one]; omega⟩
    apply (body.runFixed pub macros u mu safe).mono le_rfl
    rintro y rfl
    refine ⟨⟨?_,?_,?_,row.1.2.2.2⟩,?_⟩
    · intro j hj
      exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (row.1.1 j hj)
    · exact row.1.2.1
    · exact row.1.2.2.1
    · change (Function.update t.reg 20 (t.reg 20+t.reg 1)) 20 = _
      simp [row.2,one]
  have init := (Code.constant 20 0).runFixed pub macros s m (by
    change (0 : Word 8).val < 2^w; simp)
  have run := init.seq (b := .whileLt 20 p.boundReg body)
    (t := (p.count l-0)*((p.row.slots+1)+1)+1) (Q := P (p.count l)) (fun u mu hu =>
      run_counted_loop pub macros 20 p.boundReg body _ _ P hr step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨⟨?_,?_,?_,h.2.2.2⟩,?_⟩
        · intro j hj
          exact (Function.update_of_ne (show j ≠ (20:Reg) by intro eq; subst j; exact (by decide : ¬ (20 : Reg).val < 18) hj) ..).trans (h.1 j hj)
        · exact h.2.1
        · exact h.2.2.1
        · rfl))
  exact run.mono (by unfold Phase.ticks; change 1+_ ≤ _; simp only [Nat.sub_zero, Nat.add_assoc, show 1 + 1 = (2 : ℕ) by decide]; omega) fun _ hp => hp.1

/-- Concrete address and cumulative width conditions in all five passes. -/
def room (l : Layout) (w : ℕ) (m : ℕ → ℕ) : Prop :=
  let a : Acc := ⟨m,0,0⟩
  let b := Phase.clear.prefix l a l.cells
  let c := Phase.cable.prefix l b l.cableCount
  let d := Phase.delivery.prefix l c l.deliveryCount
  let e := Phase.cableBins.prefix l d (l.labels*l.labels)
  (∀ i < l.cells, Phase.clear.room l w i (Phase.prefix .clear l a i)) ∧
    (∀ i < l.cableCount, Phase.cable.room l w i (Phase.prefix .cable l b i)) ∧
    (∀ i < l.deliveryCount, Phase.delivery.room l w i (Phase.prefix .delivery l c i)) ∧
    (∀ i < l.labels*l.labels, Phase.cableBins.room l w i (Phase.prefix .cableBins l d i)) ∧
    (∀ i < l.labels, Phase.dataBins.room l w i (Phase.prefix .dataBins l e i))

/-- The complete native initialization takes linear time in the descriptors, cells
and mean bins, regardless of the bit width represented by any one descriptor. -/
theorem program_runs {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :
    let l := layout (pub 0).val (readings m)
    (pub 0).val+56 < 2^w → l.labels*l.labels < 2^w → room l w (readings m) →
    BoundedRun pub macros program s m
      (setup.slots + (Phase.clear.ticks l + (Phase.cable.ticks l + (Phase.delivery.ticks l +
        (Phase.cableBins.ticks l + Phase.dataBins.ticks l)))))
      (Ready l (image l (readings m))) := by
  intro l hf hz fit
  obtain ⟨h0,h1,h2,h3,h4⟩ := fit
  exact (setup_runs pub macros s m hf hz).seq fun u mu hu =>
    (Phase.clear.scan_runs l _ pub macros u mu hu h0).seq fun v mv hv =>
    (Phase.cable.scan_runs l _ pub macros v mv hv h1).seq fun t mt ht =>
    (Phase.delivery.scan_runs l _ pub macros t mt ht h2).seq fun z mz hh =>
    (Phase.cableBins.scan_runs l _ pub macros z mz hh h3).seq fun k mk hk =>
    Phase.dataBins.scan_runs l _ pub macros k mk hk h4

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISABins

/-! # Fixed ISA calculation of a cable or delivery bin in §8.1

Ordered cable bins occupy the first `Z²` positions in row-major order. The next
`Z` positions hold the delivery bins. Every numerator, including delivery, has
the common denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Dimensions and the six arrays used during the trial and commit passes. -/
structure Frame where
  /-- Alphabet size. -/
  Z : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Output label array. -/
  labels : ℕ
  /-- One-based heads of the incident lists. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Total delivery width per cell. -/
  demands : ℕ
  /-- Scaled ordered cable-bin means. -/
  cables : ℕ
  /-- Scaled delivery-bin means. -/
  data : ℕ

/-- Load the sparse layout already constructed in the public frame. -/
def Frame.decode (b : ℕ) (m : ℕ → ℕ) : Frame :=
  ⟨m (b+56),m (b+11),m (b+48),m (b+49),m (b+50),m (b+51),m (b+52),m (b+53)⟩

/-- The common 13 parameters preserved by all trials. -/
def params : List Reg := [0,19,20,21,23,28,29,30,34,35,36,38,39]

/-- Value of a fixed parameter register. -/
def Frame.param (p : Frame) : ℕ → ℕ
  | 0 => p.Z | 19 => p.cells | 20 => 1 | 21 => p.labels | 23 => 0
  | 28 => p.heads | 29 => p.nodes | 30 => 4 | 34 => p.demands | 35 => p.cables
  | 36 => p.data | 38 => p.Z^2 | 39 => p.Z^2+p.Z | _ => 0

/-- The common layout is in the physical register bank. -/
def Frame.loaded (p : Frame) (z : NatState) := ∀ k ∈ params, z.reg k = p.param k.val

/-- Register 37 ranges over all bins for the particular cell and label in 1 and 2. -/
def Frame.ready (p : Frame) (c v i : ℕ) (z : NatState) := p.loaded z ∧
  z.reg 1 = c ∧ z.reg 2 = v ∧ z.reg 37 = i

/-- Physical cache address for one bin ordinal. -/
def Frame.cacheAddr (p : Frame) (i : ℕ) := if i < p.Z^2 then p.cables+i else p.data+(i-p.Z^2)

/-- Cable query associated to a row-major bin. -/
def Frame.query (p : Frame) (c v i : ℕ) : Query :=
  ⟨p.Z,c,v,i/p.Z,i%p.Z,p.labels,p.nodes⟩

/-- Total contribution of the incident rows before and after assigning this label. -/
def Frame.incident (p : Frame) (c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : ℕ × ℕ :=
  if i < p.Z^2 then (p.query c v i).sums m es else
    let old := m (p.demands+c)*p.Z
    (old, if v = i-p.Z^2 then old*p.Z else 0)

/-- The linked list has this physical image, the probes are in address space,
and the scaled incident masses fit the selected word width. -/
def Frame.room (p : Frame) (w c v i : ℕ) (m : ℕ → ℕ) (es : List Incident) : Prop :=
  0 < p.Z ∧ p.cacheAddr i < 2^w ∧
  (if i < p.Z^2 then
     let q := p.query c v i
     let ptr := m (p.heads+c)
     p.heads+c < 2^w ∧ Chain m p.nodes ptr es ∧ q.room w m ptr es ∧
       (q.sums m es).1 < 2^w ∧ (q.sums m es).2 < 2^w
   else p.demands+c < 2^w ∧ m (p.demands+c)*p.Z^2 < 2^w)

/-- Compute both indices, fetch the head, and clear the incident sum registers. -/
def cableStart : Code := .block [.binary .div 3 37 0, .binary .mod 4 37 0,
  .binary .add 31 35 37, .binary .add 25 28 1, .load 24 25, .copy 26 23, .copy 27 23]

/-- A data bin needs one aggregated data word and no traversal. -/
def dataBin : Code := .block [.binary .sub 3 37 38, .binary .add 31 36 3,
  .binary .add 25 34 1, .load 26 25, .binary .mul 26 26 0,
  .ifEq 2 3 (.binary .mul 27 26 0) (.copy 27 23)]

/-- Obtain a true cache address and the two sums of its incident contributions. -/
def binContrib : Code := .ifLt 37 38 (.seq cableStart scan) dataBin

/-- The per-bin scan is deterministic and read-only. -/
theorem binContrib_deterministic : binContrib.deterministic = true := by decide

/-- Parameters and the surrounding loop cursors survive each bin. -/
theorem binContrib_keeps : ∀ k ∈ params ++ [1,2,16,17,18,37], binContrib.keeps k = true := by decide

private theorem cable_start (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : i < p.Z^2)
    (addr : p.cacheAddr i < 2^w) (head : p.heads+c < 2^w) :
    let t := cableStart.fixedEval pub z
    cableStart.fixedSafe w pub z ∧ (p.query c v i).loaded t ∧ t.reg 31 = p.cacheAddr i ∧
      t.reg 24 = z.mem (p.heads+c) ∧ t.reg 26 = 0 ∧ t.reg 27 = 0 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₀ := l 20 (by decide)
  have h₂₁ := l 21 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₂₈ := l 28 (by decide)
  have h₂₉ := l 29 (by decide)
  have h₃₀ := l 30 (by decide)
  have h₃₅ := l 35 (by decide)
  simp [Frame.param] at h₀ h₂₀ h₂₁ h₂₃ h₂₈ h₂₉ h₃₀ h₃₅
  simp [Frame.cacheAddr,hc] at addr
  simp [cableStart, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
    addressOp, addressOpFits, Function.update, Frame.query, Frame.cacheAddr, Query.loaded,
    h₀,h₁,h₂,h₂₀,h₂₁,h₂₃,h₂₈,h₂₉,h₃₀,h₃₅,h₃₇,hz,hc,head,addr]

private theorem data_bin (p : Frame) (w c v i : ℕ) (z : NatState) (pub : Arg → ℕ)
    (h : p.ready c v i z) (hz : 0 < p.Z) (hc : ¬ i < p.Z^2) (es : List Incident)
    (addr : p.cacheAddr i < 2^w) (dat : p.demands+c < 2^w)
    (fit : z.mem (p.demands+c)*p.Z^2 < 2^w) :
    let t := dataBin.fixedEval pub z
    dataBin.fixedSafe w pub z ∧ t.reg 31 = p.cacheAddr i ∧ t.reg 26 = (p.incident c v i z.mem es).1 ∧
      t.reg 27 = (p.incident c v i z.mem es).2 ∧ t.mem = z.mem := by
  obtain ⟨l,h₁,h₂,h₃₇⟩ := h
  have h₀ := l 0 (by decide)
  have h₂₃ := l 23 (by decide)
  have h₃₄ := l 34 (by decide)
  have h₃₆ := l 36 (by decide)
  have h₃₈ := l 38 (by decide)
  simp [Frame.param] at h₀ h₂₃ h₃₄ h₃₆ h₃₈
  simp [Frame.cacheAddr,hc] at addr
  rw [pow_two, ← Nat.mul_assoc] at fit
  have partFit := (Nat.le_mul_of_pos_right _ hz).trans_lt fit
  by_cases hv : v = i - p.Z^2 <;>
    simp [dataBin, Code.block, Code.fixedSafe, Code.fixedEval, Code.evalNat, Code.safeReadOnly,
      addressOp, addressOpFits, Function.update, Frame.incident,Frame.cacheAddr,
      h₀,h₁,h₂,h₂₃,h₃₄,h₃₆,h₃₇,h₃₈,hc,hv,le_of_not_gt hc,addr,dat,partFit,fit]

/-- One complete physical bin calculation returns both scaled sums and the correct
cache address. Its only nonconstant work is a walk along this cell's incidence list. -/
theorem binContrib_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (p : Frame) (c v i : ℕ) (s : Bank w) (m : Memory w) (es : List Incident)
    (ready : p.ready c v i (.ofWords s m)) (room : p.room w c v i (readings m) es) :
    ∃ tr t, Runs pub macros binContrib s m tr t m ∧ traceCost tr ≤ 24*es.length+12 ∧
      (t 31).val = p.cacheAddr i ∧ (t 26).val = (p.incident c v i (readings m) es).1 ∧
      (t 27).val = (p.incident c v i (readings m) es).2 := by
  obtain ⟨hz,addr,space⟩ := room
  have h₃₇ : (s 37).val = i := ready.2.2.2
  have h₃₈ : (s 38).val = p.Z^2 := ready.1 38 (by decide)
  by_cases hc : i < p.Z^2
  · have guard : s 37 < s 38 := show (s 37).val < (s 38).val by omega
    simp only [hc,ite_true] at space
    obtain ⟨head,chain,fit,lo,hi⟩ := space
    obtain ⟨safe,qload,h31,ptr,h26,h27,hm⟩ := cable_start p w c v i _ (readings pub) ready hz hc addr head
    obtain ⟨gs,b,mb,start,cs,he⟩ := cableStart.runFixed pub macros s m safe
    rw [← he] at qload h31 ptr h26 h27 hm
    have hmem : mb = m := funext fun k => Fin.ext (congrFun hm k)
    subst mb
    change (b 26).val = 0 at h26
    change (b 27).val = 0 at h27
    obtain ⟨fs,t,run,cost,a,d⟩ := scan_run pub macros (p.query c v i) hz b m qload ptr chain fit
      (by simpa [h26] using lo) (by simpa [h27] using hi)
    refine ⟨_,t,.ifLt (by simpa [guard] using start.seq run),?_,?_,?_,?_⟩
    · change 1 + traceCost (gs++fs) ≤ _
      rw [show traceCost (gs++fs) = traceCost gs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
      change traceCost gs ≤ 7 at cs
      omega
    · rw [run.keepsReg (k := 31) (by decide)]; exact h31
    · simpa [Frame.incident,hc,h26] using a
    · simpa [Frame.incident,hc,h27] using d
  · have guard : ¬ s 37 < s 38 := show ¬ (s 37).val < (s 38).val by omega
    simp only [hc,ite_false] at space
    obtain ⟨safe,h31,h26,h27,hm⟩ := data_bin p w c v i _ (readings pub) ready hz hc es addr space.1 space.2
    obtain ⟨gs,t,mt,run,cost,he⟩ := dataBin.runFixed pub macros s m safe
    rw [← he] at h31 h26 h27 hm
    have hmem : mt = m := funext fun k => Fin.ext (congrFun hm k)
    subst mt
    refine ⟨_,t,.ifLt (by simpa [guard] using run),?_,h31,h26,h27⟩
    change 1 + traceCost gs ≤ _
    change traceCost gs ≤ 8 at cost
    omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePairDirectoryPass

/-! # Building the ordered label-pair directory by one native traversal

Each row uses the two labels decoded from the pair counter. Its three output
words are written consecutively, and the rest of the shared memory is retained.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeFields : Code := .block [.constant 35 3,.binary .mul 36 9 35,.binary .add 36 7 36,
  .store 36 24,.binary .add 36 36 1,.binary .mul 35 25 2,.binary .add 35 35 26,
  .binary .mul 35 35 6,.store 36 35,.binary .add 36 36 1,.store 36 27]

/-- Store the kind, first packet ordinal and vertex ordinal, then increment the row counter. -/
def commit : Code := .seq storeFields (.binary .add 9 9 1)

/-- Complete native per-key operation. -/
def writeRow : Code := .seq kernel commit

/-- Directory construction, with exactly one digit scan for each ordered pair. -/
def pass : Code := .seq (.copy 9 0) (.whileLt 9 8 writeRow)

/-- Stable registers, row cursor, and exact RAM image at an outer-loop boundary. -/
structure RowState (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  ready : l.Ready z
  cursor : z.reg 9 = q
  image : Image l orig q z.mem

private def writeFields (l : Layout) (mem : ℕ → ℕ) (q : ℕ) : ℕ → ℕ :=
  let base := l.table+3*q
  Function.update (Function.update (Function.update mem base (l.entry q 0))
    (base+1) (l.entry q 1)) (base+2) (l.entry q 2)

private theorem image_write (l : Layout) (orig mem : ℕ → ℕ) (q : ℕ) (h : Image l orig q mem) :
    Image l orig (q+1) (writeFields l mem q) := by
  constructor
  · intro i hi f hf
    by_cases hit : i=q
    · subst i
      interval_cases f <;> simp (disch := omega) only [writeFields,Nat.add_zero,Function.update_self,Function.update_of_ne]
    · have h0 : l.table+3*i+f ≠ l.table+3*q := by omega
      have h1 : l.table+3*i+f ≠ l.table+3*q+1 := by omega
      have h2 : l.table+3*i+f ≠ l.table+3*q+2 := by omega
      simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
        using h.fields i (by omega) f hf
  · intro a ha
    have h0 : a ≠ l.table+3*q := by omega
    have h1 : a ≠ l.table+3*q+1 := by omega
    have h2 : a ≠ l.table+3*q+2 := by omega
    simpa only [writeFields,Function.update_of_ne h2,Function.update_of_ne h1,Function.update_of_ne h0]
      using h.outside a (by omega)

set_option maxRecDepth 5000 in
private theorem commit_spec (p : Arg → ℕ) (l : Layout) {w q : ℕ} (orig mem : ℕ → ℕ) (z : NatState)
    (st : Prefix l q l.axes mem z) (himg : Image l orig q mem) (fit : l.Fits w) (hq : q < l.count) :
    commit.fixedSafe w p z ∧ RowState l orig (q+1) (commit.fixedEval p z) := by
  let u := q/l.Z
  let v := q%l.Z
  have r1 : z.reg 1 = 1 := st.ready 1 (by decide) (by decide)
  have r2 : z.reg 2 = 2 := st.ready 2 (by decide) (by decide)
  have r6 : z.reg 6 = l.blocks := st.ready 6 (by decide) (by decide)
  have r7 : z.reg 7 = l.table := st.ready 7 (by decide) (by decide)
  have rank : z.reg 25 = cubeRank l.d u v l.axes := st.rank
  have orient : z.reg 26 = orientation l.d u v l.axes := st.orient
  have hr := cubeRank_lt l.d u v l.axes fit.positive
  rw [l.radixPower] at hr
  have ho : orientation l.d u v l.axes ≤ 1 := by unfold orientation; split; omega; exact Bool.toNat_le _
  have hi : cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes ≤ 2*l.count := by omega
  have hsmall : 2*l.count < 2^w := (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans_lt fit.packets
  have hscale : (cubeRank l.d u v l.axes*2 + orientation l.d u v l.axes)*l.blocks < 2^w :=
    (Nat.mul_le_mul hi (Nat.le_succ _)).trans_lt fit.packets
  have ht := fit.directory
  have hw : 3 < 2^w := by omega
  have h0 : q*3 < 2^w := by omega
  have hbase : l.table+q*3 < 2^w := by omega
  have hnext : l.table+q*3+1 < 2^w := by omega
  have hend : l.table+q*3+1+1 < 2^w := by omega
  have hkey : q+1 < 2^w := by omega
  have ht0 : cubeRank l.d u v l.axes*2 < 2^w := by omega
  have ht1 := hi.trans_lt hsmall
  constructor
  · change (3 < 2^w ∧ z.reg 9*3 < 2^w ∧ z.reg 7+z.reg 9*3 < 2^w ∧ True ∧
      z.reg 7+z.reg 9*3+z.reg 1 < 2^w ∧ z.reg 25*z.reg 2 < 2^w ∧
      z.reg 25*z.reg 2+z.reg 26 < 2^w ∧ (z.reg 25*z.reg 2+z.reg 26)*z.reg 6 < 2^w ∧
      True ∧ z.reg 7+z.reg 9*3+z.reg 1+z.reg 1 < 2^w ∧ True) ∧ z.reg 9+z.reg 1 < 2^w
    rw [st.key,rank,orient,r1,r2,r6,r7]
    exact ⟨⟨hw,h0,hbase,trivial,hnext,ht0,ht1,hscale,trivial,hend,trivial⟩,hkey⟩
  · have keep (j : Reg) (hj : j.val ≤ 10) (hj9 : j.val ≠ 9) :
        (commit.fixedEval p z).reg j = z.reg j := by
      have ne9 : j ≠ 9 := fun h => hj9 (congrArg Fin.val h)
      exact (Function.update_of_ne ne9 ..).trans (storeFields.fixedEval_protected p z
        (lo := 35) (by decide) j (by omega))
    refine ⟨fun j hj h9 => (keep j hj h9).trans (st.ready j hj h9), ?_, ?_⟩
    · change z.reg 9+z.reg 1=q+1
      rw [st.key,r1]
    · have eqmem : (commit.fixedEval p z).mem = writeFields l mem q := by
        change Function.update (Function.update (Function.update z.mem (z.reg 7+z.reg 9*3) (z.reg 24))
          (z.reg 7+z.reg 9*3+z.reg 1) ((z.reg 25*z.reg 2+z.reg 26)*z.reg 6))
          (z.reg 7+z.reg 9*3+z.reg 1+z.reg 1) (z.reg 27) = writeFields l mem q
        rw [st.memory,st.key,st.flag,st.rank,st.orient,st.vertex,r1,r2,r6,r7,Nat.mul_comm q 3]
        rfl
      rw [eqmem]
      exact image_write l orig mem q himg

/-- A single row scan has a cost linear in the number of coordinates and gives
the next exact directory prefix. -/
theorem run_writeRow {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (orig : ℕ → ℕ) {q : ℕ} (s : Bank w) (m : Memory w) (fit : l.Fits w) (hq : q < l.count)
    (st : RowState l orig q (.ofWords s m)) :
    BoundedRun pub mac writeRow s m (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l orig (q+1)) := by
  apply (run_kernel pub mac l s m q fit st.ready st.cursor).seq
  intro t mt ht
  obtain ⟨safe, out⟩ := commit_spec (readings pub) l orig (readings m) (.ofWords t mt) ht st.image fit hq
  exact (commit.runFixed pub mac t mt safe).mono le_rfl (fun _ he => he ▸ out)

/-- The pass emits all `Z²` directory rows, with total work bounded by a fixed
linear function of the dimension times the number of pairs. -/
theorem run_pass {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (l : Layout)
    (s : Bank w) (m : Memory w) (fit : l.Fits w) (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub mac pass s m (2+l.count*(start.slots+l.axes*(body.slots+1)+1+commit.slots+1))
      (RowState l (readings m) l.count) := by
  have init : BoundedRun pub mac (.copy 9 0) s m 1 (RowState l (readings m) 0) := by
    apply ((Code.copy 9 0).runFixed pub mac s m trivial).mono le_rfl
    rintro z rfl
    refine ⟨fun j hj hj9 => ?_, ready 0 (by decide) (by decide), ⟨fun _ h => (Nat.not_lt_zero _ h).elim, fun _ _ => rfl⟩⟩
    exact (Function.update_of_ne (show j ≠ 9 from fun h => hj9 (congrArg Fin.val h)) ..).trans (ready j hj hj9)
  have loop (t : Bank w) (mt : Memory w) (ht : RowState l (readings m) 0 (.ofWords t mt)) :=
    run_counted_loop pub mac 9 8 writeRow l.count (start.slots+l.axes*(body.slots+1)+1+commit.slots)
      (RowState l (readings m)) (fun _ _ h => ⟨h.cursor,h.ready 8 (by decide) (by decide)⟩)
      (fun _ h t mt ht => run_writeRow pub mac l _ t mt fit h ht) 0 (Nat.zero_le _) t mt ht
  apply (init.seq loop).mono _ (fun _ => id)
  simp only [Nat.sub_zero]; omega

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryGeometryTable

/-! # Shared geometry output words for a physically addressed profile reservation

The public row emitter can read all original pins, the physical profile bank, and the final
history state. Its reference to the history's validity flag is kept separate from the words.
Only profile bits are runtime queries to the installed gate table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP.VerifierNetwork GeometryFrameEncoding Crossing

variable {σ S V : Type*} [Fintype σ] [Fintype S] [Fintype V] {active reserve o b : ℕ}

/-- All fixed public inputs are encoded in the advised gate descriptions. The varying
queries are exactly the bits copied from the physical profile reservation. -/
def profilePins (x : σ → Bool) : σ ⊕ Fin reserve → (Fin reserve ⊕ Fin 0) ⊕ Bool :=
  Sum.elim (Sum.inr ∘ x) (Sum.inl ∘ Sum.inl)

omit [Fintype σ] in
/-- Semantic interpretation of this literal pin table. -/
theorem profilePins_eval (x : σ → Bool) (word : Fin reserve → Bool) :
    (fun i => (profilePins x i).elim (Sum.elim word Fin.elim0) id) = Sum.elim x word := by
  funext i; cases i <;> rfl

/-- Retain the exact profile validity wire while sharing its entire history evaluation among
all public sparse output rows. The emitter may refer back to an earlier raw profile field. -/
noncomputable def exportRows (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) : Frame (σ ⊕ Fin reserve) (Outputs o b) :=
  let take : (σ ⊕ Fin reserve) ⊕ V → (σ ⊕ Fin reserve) ⊕ (V ⊕ Unit) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)
  let h := paddedFrame history order fit
  (parallelFrame (emit.subst (Frame.initial take)) (Frame.initial (Sum.inr ∘ Sum.inr))).subst h.withInput

/-- Reading an emitted bit uses the true public pins and represented terminal state. -/
theorem exportRows_bit (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) (p : Fin o × Fin b) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inl p) =
      emit.eval (Sum.elim (Sum.elim x word) (fun v => history.eval (Sum.elim x (readProfile order fit word)) (.inl v))) p := by
  simp only [exportRows,Frame.subst_eval,parallelFrame_eval_inl]
  congr 1
  funext i
  cases i <;> simp [paddedFrame_state]

/-- The complete row emitter preserves the canonical profile test. -/
theorem exportRows_valid (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) (word : Fin reserve → Bool) :
    (exportRows history order fit emit).eval (Sum.elim x word) (.inr ()) = true ↔
      validProfile order fit (fun g => history.eval (Sum.elim x g) (.inr ()) = true) word := by
  simp [exportRows,paddedFrame_valid]

/-- The final compiled geometry advice uses the history and emitter gates exactly once, plus
three gates per padding bit and a constant guard cost. -/
theorem exportRows_size (history : Frame (σ ⊕ S) (V ⊕ Unit)) (order : S ≃ Fin active) (fit : active ≤ reserve)
    (emit : Frame ((σ ⊕ Fin reserve) ⊕ V) (Fin o × Fin b)) (x : σ → Bool) :
    (GeometryFrameEncoding.compile (exportRows history order fit emit) (profilePins x)).size ≤
      4*(history.size+emit.size+3*(reserve-active)+3) := by
  apply (GeometryFrameEncoding.size_le ..).trans
  have h := paddedFrame_size history order fit
  simp only [exportRows,Frame.subst_size,parallelFrame_size,Frame.initial_size,Frame.withInput_size]
  omega

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end
