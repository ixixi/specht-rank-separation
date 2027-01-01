module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0029
public import Mathlib.Logic.Equiv.Fin.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0018
public import OAI.Computability.BorderVNP.PlaneProof.S0027
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0030
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Algebra.Group.PUnit
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.List.FinRange
public import Mathlib.Algebra.Order.Floor.Ring

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddresses

/-! # Internal wire and supplied argument addresses of a contracted cell

Internal cables occupy one consecutive guessed word per cable in physical row order.
Supplied words are ordered by crossing source endpoint, crossing destination endpoint,
then external port. Both fine endpoints of a cell-internal cable read the same address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddresses

open Crossing Function
open scoped Classical BigOperators

variable {D m n s : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {C : Type} (cell : N.Site → C) (c : C)

/-- Cross-cell wires having an endpoint in this cell. -/
abbrev Boundary := {e : N.CrossingEdge cell // cell (N.src e.val) = c ∨ cell (N.dst e.val) = c}

/-- Supplied words consist of crossing cables and attached argument ports. -/
abbrev Supplied := Boundary N cell c ⊕ {p : P // cell (N.attach p) = c}

/-- Live width of each supplied word. -/
def suppliedWidth : Supplied N cell c → ℕ := Sum.elim (fun e => N.width e.val.val) (fun p => bits p.val)

/-- Compact size of the guessed wire block. Each loop is counted once. -/
noncomputable def guessedSize : ℕ := ∑ e : N.InsideEdge cell c, N.width e.val

/-- Compact size of the supplied argument block. -/
noncomputable def suppliedSize [Fintype P] : ℕ := ∑ u : Supplied N cell c, suppliedWidth N cell c u

/-- Compact size of the private per-site staging storage for this cell. -/
noncomputable def siteSize (aux : N.Site → ℕ) : ℕ := ∑ v : {v : N.Site // cell v = c}, aux v.val

variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- Internal cables use their original sparse public cable number. -/
def guessedRow : N.InsideEdge cell c ↪ ℕ :=
  ((Embedding.subtype _).trans edgeID).trans Fin.valEmbedding

private noncomputable def endRow : Boundary N cell c ↪ Fin m ⊕ Fin m where
  toFun e := if cell (N.src e.val.val) = c then .inl (edgeID e.val.val) else .inr (edgeID e.val.val)
  inj' := by
    intro e f eqn
    apply Subtype.ext
    apply Subtype.ext
    apply edgeID.injective
    have h := congrArg (Sum.elim id id) eqn
    dsimp only at h
    split at h <;> split at h <;> exact h

/-- Supplied rows reserve both endpoint columns and the port column, skipping empty slots. -/
noncomputable def suppliedRow : Supplied N cell c ↪ ℕ :=
  ((((endRow N cell c edgeID).trans finSumFinEquiv.toEmbedding).sumMap
    ((Embedding.subtype _).trans portID)).trans finSumFinEquiv.toEmbedding).trans Fin.valEmbedding

/-- An auxiliary site slab follows the canonical internal words and earlier sites of the cell. -/
noncomputable def siteBase (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) : ℕ :=
  guessedSize N cell c + CellSlabs.start (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding)
    (fun w => aux w.val) v

/-- Site slab bounds in the complete private part of the assignment stack. -/
theorem siteBase_fits (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (v : {v : N.Site // cell v = c}) :
    siteBase N cell c siteID aux v + aux v.val ≤ guessedSize N cell c + siteSize N cell c aux := by
  rw [siteBase, Nat.add_assoc]
  exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The private bit vector is equivalent to all the cell's internal cable words. -/
noncomputable def guessedWords : (Fin (guessedSize N cell c) → Bool) ≃ N.InsideAssignment cell c :=
  CellSlabs.words (guessedRow N cell c edgeID) (fun e => N.width e.val)

/-- The supplied bit vector is equivalent to all crossing endpoints and argument ports. -/
noncomputable def suppliedWords [Fintype P] :
    (Fin (suppliedSize N cell c) → Bool) ≃ (∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool) :=
  CellSlabs.words (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c)

/-- Bijection used to guess one copy of every private site staging slab. -/
noncomputable def siteWords (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ) :
    (Fin (siteSize N cell c aux) → Bool) ≃ (∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool) :=
  CellSlabs.words (((Embedding.subtype _).trans siteID).trans Fin.valEmbedding) (fun v => aux v.val)

private theorem ends {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v)
    (same : cell (N.src e) = cell (N.dst e)) : cell (N.src e) = c ∧ cell (N.dst e) = c := by
  rcases he with h | h
  · exact ⟨h ▸ hv, same.symm.trans (h ▸ hv)⟩
  · exact ⟨same.trans (h ▸ hv), h ▸ hv⟩

private theorem incidence {v : N.Site} (hv : cell v = c) {e : N.Edge} (he : N.src e = v ∨ N.dst e = v) :
    cell (N.src e) = c ∨ cell (N.dst e) = c := by
  rcases he with h | h
  · exact Or.inl (h ▸ hv)
  · exact Or.inr (h ▸ hv)

variable [Fintype P]

/-- The position of a supplied bit within the compact external vector. -/
noncomputable def suppliedOrdinal (u : Supplied N cell c) (k : Fin (suppliedWidth N cell c u)) :
    Fin (suppliedSize N cell c) := CellSlabs.ordinal (suppliedRow N cell c edgeID portID) _ ⟨u,k⟩

/-- Address of the same shared wire bit as seen by a fine site inside the cell. -/
noncomputable def wire (v : {v : N.Site // cell v = c})
    (e : {e : N.Edge // N.src e = v.val ∨ N.dst e = v.val}) (k : Fin (N.width e.val)) :
    Fin (guessedSize N cell c) ⊕ Fin (suppliedSize N cell c) :=
  if h : cell (N.src e.val) = cell (N.dst e.val) then
    .inl (CellSlabs.ordinal (guessedRow N cell c edgeID) _ ⟨⟨e.val, ends N cell c v.property e.property h⟩, k⟩)
  else .inr (suppliedOrdinal N cell c edgeID portID
    (.inl ⟨⟨e.val,h⟩, incidence N cell c v.property e.property⟩) k)

/-- The external port word is supplied only to its attached fine site's cell. -/
noncomputable def port (v : {v : N.Site // cell v = c}) (p : {p : P // N.attach p = v.val})
    (k : Fin (bits p.val)) : Fin (suppliedSize N cell c) :=
  suppliedOrdinal N cell c edgeID portID (.inr ⟨p.val, (congrArg cell p.property).trans v.property⟩) k

variable {R : Type*} [CommSemiring R]

/-- The product read from two physical bit vectors. -/
noncomputable def factor (table : N.Tables R) (g : Fin (guessedSize N cell c) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) : R :=
  ∏ v : {v : N.Site // cell v = c}, table v.val
    (fun e k => (wire N cell c edgeID portID v e k).elim g x)
    (fun p k => x (port N cell c edgeID portID v p k))

/-- Summing compact internal guesses computes the contracted tensor's actual cell entry. -/
theorem sum_factor [Fintype C] [DecidableEq C]
    (pos : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (table : N.Tables R) (w : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (args : ∀ p : {p : P // cell (N.attach p) = c}, Fin (bits p.val) → Bool) :
    let values : ∀ u : Supplied N cell c, Fin (suppliedWidth N cell c u) → Bool := fun u =>
      match u with | .inl e => w e | .inr p => args p
    let x := (suppliedWords N cell c edgeID portID).symm values
    (∑ g, factor N cell c edgeID portID table g x) = N.cellTables cell pos table c w args := by
  intro values x
  have read (u : Supplied N cell c) (i : Fin (suppliedWidth N cell c u)) :
      x (suppliedOrdinal N cell c edgeID portID u i) = values u i :=
    congrFun (congrFun ((suppliedWords N cell c edgeID portID).apply_symm_apply values) u) i
  unfold Network.cellTables
  apply Fintype.sum_equiv (guessedWords N cell c edgeID)
  intro g
  unfold factor
  apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
  intro v _
  congr 1
  · funext e k
    by_cases h : cell (N.src e.val) = cell (N.dst e.val)
    · simp only [wire,h,dite_true]
      rfl
    · simp only [wire,h,dite_false,Sum.elim_inr]
      apply read
  · funext p k
    apply read

omit [Fintype P] in
/-- A site staging area forced to specified values has exactly one valid assignment,
for each setting of the internal wires. -/
theorem sum_staged (siteID : N.Site ↪ Fin s) (aux : N.Site → ℕ)
    (expected : (Fin (guessedSize N cell c) → Bool) → ∀ v : {v : N.Site // cell v = c}, Fin (aux v.val) → Bool)
    (f : (Fin (guessedSize N cell c) → Bool) → R) :
    (∑ g, ∑ y : Fin (siteSize N cell c aux) → Bool,
      if siteWords N cell c siteID aux y = expected g then f g else 0) = ∑ g, f g := by
  apply Finset.sum_congr rfl
  intro g _
  simp only [← Equiv.eq_symm_apply]
  simp

end Packing.CellAddresses

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CrossingCellBox

/-!
# Reading one-copy gadget entries from a repeated private box

At a bank site of the physical profile, the tables read one row per
occurrence. A fixed directory lists the rows once, in little-endian
order. Repetitions of a box need only its starting address, stride and
copy count. The selected position is reported even when its scalar is zero.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Crossing.CellBox

open CellSparse
open scoped Classical BigOperators
variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}

/-- All individual input lanes of one local table at a given site. -/
abbrev Lane (N : Network D P bits) (v : N.Site) :=
  (Σ e : {e : N.Edge // N.src e = v ∨ N.dst e = v}, Fin (N.width e.val)) ⊕
  (Σ u : {u : P // N.attach u = v}, Fin (bits u.val))

/-- Recover the two port arguments of a site from its individual lanes. -/
def localRow {Y : Type*} (N : Network D P bits) (id : N.Tables Y) (v : N.Site)
    (bit : Lane N v → Bool) : Y :=
  id v (fun e k => bit (.inl ⟨e,k⟩)) (fun u k => bit (.inr ⟨u,k⟩))

/-- The fixed little-endian row directory for one site. -/
noncomputable def rows {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) : List ℕ :=
  List.ofFn fun k : Fin (2^d) =>
    localRow N id v fun l => finTwoEquiv (finFunctionFinEquiv.symm k (order l))

/-- A single sparse gadget factor. The row table and relative bit addresses are
independent of the number of times this one-copy box is invoked. -/
noncomputable def factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) : Factor :=
  .gadget (List.ofFn addr) (rows N id v order)

omit [Fintype P] in
/-- The sparse reader records exactly the position selected by the actual
local table when the advertised addresses hold its lane values. -/
theorem observe_factor {d : ℕ} (N : Network D P bits) (id : N.Tables ℕ) (v : N.Site)
    (order : Lane N v ≃ Fin d) (addr : Fin d → ℕ) (bank : ℕ → Bool) (offset copy : ℕ) :
    (factor N id v order addr).observe bank offset copy =
      some (false, some (localRow N id v fun l => bank (offset + addr (order l)))) := by
  let f (i : Fin d) := finTwoEquiv.symm (bank (offset + addr i))
  let r : Fin (2 ^ d) := finFunctionFinEquiv f
  have hword : word bank ((List.ofFn addr).map (offset + ·)) = r.val := by
    rw [List.map_ofFn]
    exact word_ofFn _ _
  have he : (rows N id v order)[r.val]? =
      some (localRow N id v fun l => bank (offset + addr (order l))) := by
    rw [List.getElem?_eq_getElem (by simp [rows])]
    simp only [rows, List.getElem_ofFn, Fin.eta, r, Equiv.symm_apply_apply, f, Equiv.apply_symm_apply]
  simp only [factor, Factor.observe, hword, he, Option.map_some]

/-- The lanes used by a bank site are read at its own copy ordinal from the
actual bank cable and the forced terminal feeders. -/
def bankLanes {A j : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1) (p : Fin A → ℕ)
    (y : (Profile.network N place hball j p).Assignment) (a : Fin A) (v : (N a).Site)
    (i : Fin (p a)) : Lane (N a) v → Bool
  | .inl ⟨e,k⟩ => Profile.blocks (y (.inr (.inr ⟨a,e.val⟩))) i k
  | .inr ⟨u,k⟩ => Profile.blocks (y (.inr (.inl (a,u.val)))) i k

/-- Repacking a site's lane values uses one consecutive word per occurrence. -/
def packedBank {d copies : ℕ} (b : Fin copies → Fin d → Bool) (k : ℕ) : Bool :=
  if h : k < copies * d then
    let ix := finProdFinEquiv.symm (⟨k,h⟩ : Fin (copies*d))
    b ix.1 ix.2
  else false

/-- The canonical repeated box layout has the advertised stride. -/
theorem packedBank_read {d copies : ℕ} (b : Fin copies → Fin d → Bool)
    (i : Fin copies) (l : Fin d) : packedBank b (i.val*d+l.val) = b i l := by
  have h : i.val*d+l.val = (finProdFinEquiv (i,l)).val := by
    simp [Nat.add_comm, Nat.mul_comm]
  rw [h]
  simp only [packedBank, (finProdFinEquiv (i,l)).isLt, dite_true, Fin.eta, Equiv.symm_apply_apply]

/-- Reading each actual bank row by the same one-copy sparse box reports its
gadget ID. The table is fixed before the copy multiplicity or wire values. -/
theorem observe_bank {A j d : ℕ} (N : Fin A → Network D P bits)
    (place : P → EuclideanSpace ℝ (Fin D)) (hball : ∀ u, ‖place u‖ ≤ 1)
    (p : Fin A → ℕ) (y : (Profile.network N place hball j p).Assignment)
    (a : Fin A) (v : (N a).Site) (order : Lane (N a) v ≃ Fin d)
    (id : (N a).Tables ℕ) (i : Fin (p a)) :
    let lanes := bankLanes N place hball p y a v
    let bank := packedBank (fun l k => lanes l (order.symm k))
    (factor (N a) id v order Fin.val).observe bank (i.val*d) i.val =
      some (false, some (localRow (N a) id v (lanes i))) := by
  dsimp only
  rw [observe_factor]
  simp only [packedBank_read, Equiv.symm_apply_apply]

end Crossing.CellBox

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverFrameConvergence

/-!
# Ergodicity of the compact Hecke correspondence

For a compact frame quotient, preservation of full-support Haar measure and
density of the subgroup generated by the lattice and its commensurator element
force every harmonic continuous function to be constant. This identifies the
uniform limit of the actual Hecke Cesàro averages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Hecke

open BoundedContinuousFunction MeasureTheory Set Finset Filter
open scoped Topology

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (Γ : Subgroup G) (z : G) [Fintype (Cosets (intersection Γ z))]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
private theorem branch_sum (f : Cosets Γ → ℝ) (x : G) :
    ∑ i, f (branch Γ z x i) = (Fintype.card (Cosets (intersection Γ z)) : ℝ) *
      average Γ z f (coset Γ x) := by
  have : Nonempty (Cosets (intersection Γ z)) := ⟨coset _ 1⟩
  rw [average_coset, mul_inv_cancel_left₀ (by positivity)]

private def leftInvariants (f : Cosets Γ → ℝ) : Subgroup G where
  carrier := {a | ∀ x, f (coset Γ (a*x)) = f (coset Γ x)}
  one_mem' := by simp
  mul_mem' := by intro a b ha hb x; rw [mul_assoc, ha, hb]
  inv_mem' := by intro a ha x; simpa using (ha (a⁻¹*x)).symm

private theorem invariants_closed (f : Cosets Γ →ᵇ ℝ) : IsClosed (leftInvariants Γ f : Set G) := by
  have h : (leftInvariants Γ f : Set G) = ⋂ x : G, {a | f (coset Γ (a*x)) = f (coset Γ x)} := by
    ext a; simp [leftInvariants]
  rw [h]
  exact isClosed_iInter fun x => isClosed_eq (f.continuous.comp
    ((coset_openQuotient Γ).continuous.comp (continuous_id.mul continuous_const))) continuous_const

variable [CompactSpace (Cosets Γ)] [MeasurableSpace (Cosets Γ)] [OpensMeasurableSpace (Cosets Γ)]

/-- Harmonic functions of the finite Hecke correspondence are constant under density and stationarity. -/
theorem harmonic_const (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G))
    (f : Cosets Γ →ᵇ ℝ) (hfixed : operator Γ z f = f) :
    f = const (Cosets Γ) (f (coset Γ 1)) := by
  let value (x : Cosets Γ) i := f (branch Γ z x.out i)
  let card : ℝ := Fintype.card (Cosets (intersection Γ z))
  have hout (x : Cosets Γ) : coset Γ x.out = x := Quotient.out_eq x
  have hav (x : Cosets Γ) : ∑ i, value x i = card * f x := by
    rw [show (∑ i, value x i) = card * operator Γ z f (coset Γ x.out) from branch_sum Γ z _ _,
      hout, hfixed]
  have hs (x : Cosets Γ) : ∑ i, (value x i)^2 = card * operator Γ z (f*f) x := by
    calc
      _ = ∑ i, (f*f) (branch Γ z x.out i) := by simp [value, sq]
      _ = card * operator Γ z (f*f) (coset Γ x.out) := branch_sum Γ z _ _
      _ = _ := by rw [hout]
  have hv (x : Cosets Γ) (i) : value x i = f x := by
    apply CoverFrameMixing.branch_eq_of_stationary μ f value f.continuous hav
    · simp_rw [hs]
      exact continuous_const.mul (operator Γ z (f*f)).continuous
    · simp_rw [hs, integral_const_mul, hμ, sq, mul_apply]
      rfl
  have hzinv : z ∈ leftInvariants Γ f := by
    intro x
    have hx : coset Γ (coset Γ x).out = coset Γ x := Quotient.out_eq _
    obtain ⟨a,ha⟩ : ∃ a : Γ, x = (a:G) * (coset Γ x).out := by
      have hmem := QuotientGroup.rightRel_apply.mp (Quotient.exact hx)
      exact ⟨⟨x * (coset Γ x).out⁻¹, hmem⟩, by simp⟩
    have h := hv (coset Γ x) (coset (intersection Γ z) a)
    change f (coset Γ (z * a * (coset Γ x).out)) = f (coset Γ x) at h
    rwa [mul_assoc, ← ha] at h
  have hsub : Subgroup.closure ((Γ:Set G) ∪ {z}) ≤ leftInvariants Γ f := by
    rw [Subgroup.closure_le]
    rintro a (ha|rfl)
    · intro x
      apply congrArg f
      apply Quotient.sound
      exact QuotientGroup.rightRel_apply.mpr (by simpa [mul_assoc] using Γ.inv_mem ha)
    · exact hzinv
  have hall : ∀ a : G, a ∈ leftInvariants Γ f := fun a =>
    closure_minimal hsub (invariants_closed Γ f) (hdense a)
  ext ⟨a⟩
  change f (coset Γ a) = f (coset Γ 1)
  simpa only [mul_one] using (hall a : ∀ x, f (coset Γ (a*x)) = f (coset Γ x)) 1

/-- Integration as a bounded linear observable on the compact quotient. -/
noncomputable def observable (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] :
    (Cosets Γ →ᵇ ℝ) →L[ℝ] ℝ :=
  let L : (Cosets Γ →ᵇ ℝ) →ₗ[ℝ] ℝ := {
    toFun := fun f => ∫ x, f x ∂μ
    map_add' := by
      intro f g
      exact integral_add (f.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)) (g.continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
    map_smul' := by intro c f; exact integral_const_mul c _ }
  L.mkContinuous (μ.real univ) (fun f => by
    rw [mul_comm]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall (f.norm_coe_le_norm)))

omit [IsTopologicalGroup G] in
/-- The observable gives the ordinary real integral against the quotient measure. -/
theorem observable_apply (μ : Measure (Cosets Γ)) [IsFiniteMeasure μ] (f : Cosets Γ →ᵇ ℝ) :
    observable Γ μ f = ∫ x, f x ∂μ := rfl

/-- Uniform convergence of the finite Hecke means to the Haar integral. -/
theorem frame_means_tendsto (μ : Measure (Cosets Γ)) [IsProbabilityMeasure μ] [μ.IsOpenPosMeasure]
    (hμ : ∀ f : Cosets Γ →ᵇ ℝ, (∫ x, operator Γ z f x ∂μ) = ∫ x, f x ∂μ)
    (hdense : Dense (Subgroup.closure ((Γ : Set G) ∪ {z}) : Set G)) (f : Cosets Γ →ᵇ ℝ) :
    Tendsto (CoverFrameMixing.mean (operator Γ z) f) atTop
      (𝓝 (const (Cosets Γ) (∫ x, f x ∂μ))) := by
  apply CoverFrameMixing.mean_tendsto _ (operator_norm_le Γ z) (observable Γ μ)
    (fun u => by simpa [observable_apply] using hμ u) _ _ (average_compact Γ z f)
  intro g hg hi
  have hc := harmonic_const Γ z μ hμ hdense g hg
  rw [observable_apply, observable_apply, hc] at hi
  exact hc.trans (congrArg (const (Cosets Γ)) (by simpa using hi))

end Hecke

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEpochEndpoints

/-!
# Endpoint tolerance inside direction and position bins

For either orientation of a segment, two configurations in the same bin
give close terminal points. The proof uses the uniform hook estimate
between the spatial hyperboloid chart and the true geodesic, followed by
uniform continuity of the chart on the compact lifted configuration set.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Epoch

open Metric Set MeasureTheory

variable {I : Type*} [Fintype I]

omit [Fintype I] in
/-- The placed chart varies continuously with both the center and the tangent
coordinate. This uses Mathlib's product and hyperbolic topologies. -/
theorem continuous_placed_chart :
    Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) := by
  have hc : Continuous tangentChart := (LipschitzWith.of_dist_le_mul (K := 1)
    (fun v w => by simpa using dist_tangentChart_le v w)).continuous
  apply (PiLp.continuous_toLp 2 _).comp
  apply continuous_pi
  intro i
  have hcenter := (PiLp.continuous_apply (p := 2) (β := fun _ : I => UpperHalfPlane) i).comp
    (continuous_fst (Y := PiLp 2 fun _ : I => ℂ))
  have hcoord := hc.comp ((PiLp.continuous_apply (p := 2) (β := fun _ : I => ℂ) i).comp
    (continuous_snd (X := HyperbolicHost I)))
  apply UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr
  change Continuous (fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
    ((cv.1 i).re : ℂ) + (cv.1 i).im • ((tangentChart (cv.2 i) : UpperHalfPlane) : ℂ))
  exact (Complex.continuous_ofReal.comp (UpperHalfPlane.continuous_re.comp hcenter)).add
    ((UpperHalfPlane.continuous_im.comp hcenter).smul (UpperHalfPlane.continuous_coe.comp hcoord))

/-- At every positive, sufficiently small scale one can choose null-frontier
bins so that both true endpoints of each oriented segment are within
`η * s` of the corresponding endpoints of its representative, including
zero-speed surface components. -/
theorem exists_endpointBins {G X : Type*} [Group G] [Fintype G] [PseudoMetricSpace X]
    [MeasurableSpace X] [BorelSpace X] [MulAction G X] [ContinuousConstSMul G X]
    (μ : Measure X) [SFinite μ] [SMulInvariantMeasure G X μ] {S : Set X} (hS : IsCompact S)
    (center : X → HyperbolicHost I) (v : X → PiLp 2 (fun _ : I => ℂ))
    (hc : ContinuousOn center S) (hv : ContinuousOn v S) (hunit : ∀ x ∈ S, ‖v x‖ ≤ 1)
    {η s : ℝ} (hη : 0 < η) (hs : 0 < s)
    (hhook : ∀ d : PiLp 2 (fun _ : I => ℂ), ‖d‖ ≤ 1 →
      dist (productChart (s • d)) (productLine d s) ≤ η/3*s) :
    ∃ bins : DirectionBins G X,
      (∀ b, MeasurableSet (bins.code ⁻¹' {b}) ∧ μ (frontier (bins.code ⁻¹' {b})) = 0) ∧
      (∀ x ∈ S, ∀ y, bins.code x = bins.code y → dist x y < 1) ∧
      ∀ x ∈ S, ∀ y ∈ S, bins.code x = bins.code y → ∀ positive : Bool,
        let dir := fun z => if positive then v z else -v z
        dist (shiftTo (center x) (productLine (dir x) s))
          (shiftTo (center y) (productLine (dir y) s)) ≤ η * s := by
  let d (b : Bool) (x : X) := if b then v x else -v x
  let chart (b : Bool) (x : X) := shiftTo (center x) (productChart (s • d b x))
  let endpoint (b : Bool) (x : X) := shiftTo (center x) (productLine (d b x) s)
  have tol (b : Bool) (x : X) (hx : x ∈ S) :
      dist (chart b x) (endpoint b x) ≤ (η / 3) * s := by
    dsimp only [chart, endpoint]
    rw [(shiftTo_isometry (center x)).dist_eq]
    apply hhook
    cases b <;> simpa [d] using hunit x hx
  have cont (b : Bool) : ContinuousOn (chart b) S := by
    change ContinuousOn ((fun cv : HyperbolicHost I × PiLp 2 (fun _ : I => ℂ) =>
      shiftTo cv.1 (productChart cv.2)) ∘ (fun z => (center z, s • d b z))) S
    apply continuous_placed_chart.continuousOn.comp (t := univ) _ (mapsTo_univ _ _)
    apply hc.prodMk
    apply (continuous_const_smul s).comp_continuousOn
    cases b <;> [exact hv.neg; exact hv]
  have scale (b : Bool) := uniformContinuousOn_iff.mp (hS.uniformContinuousOn_of_continuous (cont b))
    (η/3*s) (mul_pos (by positivity) hs)
  choose δ hδ hdiam using scale
  obtain ⟨bins, hnull, hfine⟩ := exists_directionBins (G := G) μ hS
    (lt_min (lt_min (hδ true) (hδ false)) (show (0 : ℝ) < 1 by norm_num))
  refine ⟨bins, hnull, fun x hx y he => (hfine x hx y he).trans_le (min_le_right _ _), ?_⟩
  intro x hx y hy he b
  have hxy := (hfine x hx y he).trans_le (min_le_left _ _)
  have hxy' : dist x y < δ b := by cases b <;> exact lt_of_lt_of_le hxy (by simp)
  have hcxy := hdiam b x hx y hy hxy'
  have ht := dist_triangle4 (endpoint b x) (chart b x) (chart b y) (endpoint b y)
  change dist (endpoint b x) (endpoint b y) ≤ η*s
  rw [dist_comm (endpoint b x) (chart b x)] at ht
  linarith only [ht, hcxy, tol b x hx, tol b y hy]

end Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryCircuitCost

/-! # Gate and count-field budgets of the full public history tree

Proposition 7.2 traverses the selected history bottom up. Each of its `T` epochs
contains `b` shortening subrounds of fan-in `k`, so one output visits
`(k^b)^T` bottom bundles. The following counts allow different costs at the
bottom bundles and at the internal nodes. They apply to gate counts and to
public count fields, which are reserved once per internal node.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Filter TeamScales

/-- Cost of a full ordered history tree with the specified costs at leaves and internal nodes. -/
def historyTreeCost (k leaf node : ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => k * historyTreeCost k leaf node d + node

/-- An upper bound on the local compilation recurrence bounds the whole tree,
including depth zero and a unary tree. -/
theorem le_historyTreeCost {k leaf node : ℕ} (cost : ℕ → ℕ) (d : ℕ)
    (base : cost 0 ≤ leaf) (step : ∀ j < d, cost (j+1) ≤ k * cost j + node) :
    cost d ≤ historyTreeCost k leaf node d := by
  induction d with
  | zero => exact base
  | succ d ih =>
    exact (step d (Nat.lt_succ_self d)).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left k (ih (fun j hj => step j (by omega)))) node)

/-- There are `k^d` leaves and at most `d*k^d` internal nodes, including the root. -/
theorem historyTreeCost_le {k : ℕ} (hk : 0 < k) (leaf node d : ℕ) :
    historyTreeCost k leaf node d ≤ k^d * (leaf + d*node) := by
  induction d with
  | zero => simp [historyTreeCost]
  | succ d ih =>
    calc
      _ ≤ k * (k^d * (leaf + d*node)) + node :=
        Nat.add_le_add_right (Nat.mul_le_mul_left k ih) node
      _ ≤ k * (k^d * (leaf + d*node)) + k^(d+1)*node :=
        Nat.add_le_add_left (Nat.le_mul_of_pos_left node (pow_pos hk _)) _
      _ = _ := by rw [pow_succ]; ring

/-- Traversal of all subrounds uses exactly the epoch pack multiplicity in the leaf factor. -/
theorem historyTreeCost_epochs {k : ℕ} (hk : 0 < k) (b t leaf node : ℕ) :
    historyTreeCost k leaf node (b*t) ≤ (k^b)^t * (leaf + (b*t)*node) := by
  rw [← pow_mul]
  exact historyTreeCost_le hk leaf node (b*t)

/-- The count bits of one public profile are indexed by seed, term, and word position.
There are no count fields at the leaves. -/
theorem historyProfileBits_le {k : ℕ} (hk : 0 < k) (b t seeds terms word : ℕ) :
    historyTreeCost k 0 (Fintype.card (Fin seeds × Fin terms × Fin word)) (b*t) ≤
      (k^b)^t * (b*t) * (seeds*terms*word) := by
  simpa [mul_assoc] using historyTreeCost_epochs hk b t 0 (seeds*terms*word)

/-- The strict Section 7.3 budget for a complete public traversal. The assumptions
on `leaf` and `node` are the sparse per-pack costs: tile count times maximum
descriptor count times a fixed power of the address width. The threshold is
independent of `r` and of the costs within those caps. -/
theorem eventually_historyTreeCost_below {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α + 9/10 + 1/100 + τ/2000 < γ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^γ := by
  have hK : 1 ≤ k^b := pow_pos hk b
  obtain ⟨ω,hω,work⟩ := eventually_sparse_resources_below hα hτ hτ' hK hteams hg hgrowth D γ hγ
  refine ⟨ω,hω,fun A hA => ?_⟩
  have hT : ∀ᶠ n : ℕ in atTop, 1 ≤ epochs τ n :=
    (VPVNP.Compression.tendsto_blockCount hτ).eventually_ge_atTop 1
  filter_upwards [hT, eventually_ge_atTop 1, work 1 (by norm_num),
    work (((b:ℝ)+1)*A) (by positivity)] with n hTn hn hrow hcost
  intro r hr hmax T cap leaf node hleaf hnode
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have ht' : 1 ≤ (T : ℝ) := by exact_mod_cast hTn
  have hα' : 0 ≤ α := by linarith
  have hwidth : 1 ≤ width n α := Nat.le_floor (by simpa using Real.one_le_rpow hn' hα')
  have hteam : (k^b)^T ≤ teams α τ (k^b) n := Nat.le_mul_of_pos_left _ hwidth
  have htile : growth^T * (width n α : ℝ) ≤ (n : ℝ)^(1/100 : ℝ) :=
    (by simpa only [one_mul] using (hrow r hr hmax).2.1 :
      growth^T * (width n α : ℝ) ≤ width n (1/100)).trans
        (Nat.floor_le (Real.rpow_nonneg (by positivity) _))
  have ht := (hcost r hr hmax).2.2
  have hsum : (leaf : ℝ) + b*T*node ≤ (((b : ℝ)+1)*T)*cap := by
    calc
      _ ≤ cap + (b:ℝ)*T*cap := add_le_add hleaf (mul_le_mul_of_nonneg_left hnode (by positivity))
      _ ≤ T*cap + (b:ℝ)*T*cap := add_le_add_left
        (le_mul_of_one_le_left (hleaf.trans' (Nat.cast_nonneg leaf)) ht') _
      _ = _ := by ring
  have htree := historyTreeCost_epochs hk b T leaf node
  have htree' : (historyTreeCost k leaf node (b*T) : ℝ) ≤ ((k^b)^T : ℕ) *
      ((leaf : ℝ) + (b:ℝ)*T*node) := by exact_mod_cast htree
  calc
    _ ≤ _ := htree'
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T)*cap) :=
      mul_le_mul (by exact_mod_cast hteam) hsum (by positivity) (by positivity)
    _ ≤ (teams α τ (k^b) n : ℝ) * ((((b:ℝ)+1)*T) *
          (A * (r * (n : ℝ)^(9/10 : ℝ)) * (n : ℝ)^(1/100 : ℝ) * (logWidth r n : ℝ)^D)) := by
      dsimp only [cap]
      gcongr
    _ = _ := by ring
    _ < _ := ht

/-- The manuscript's strict exponent for reconstructing all public histories. -/
theorem eventually_historyTreeCost {α τ growth : ℝ} {k : ℕ} (b D : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ leaf node : ℕ, (leaf : ℝ) ≤ cap → (node : ℝ) ≤ cap →
        (historyTreeCost k leaf node (b*T) : ℝ) < r * (n : ℝ)^(93/100 : ℝ) :=
  eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth (93/100) (by linarith)

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateMath

/-! # Exact finite-candidate comparison before deck refinement

For different candidates the centered norm in §6 varies. A full first-level
score retains the sum of squares, the translated correlation and the rational
mean correction. Positive and negative integer numerators are kept separately.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open CoverDeck Finset

variable {B G : Type*} [Fintype B] [Fintype G] [Group G]

/-- The positive terms in the cleared-denominator score for one finite candidate. -/
def positive (D : ℕ) (A C : B → G → ℕ) : ℕ :=
  ∑ t, (D * Fintype.card G * (∑ g, C t g * C t g) +
    2*D*(∑ g, A t g)*(∑ g, C t g))

/-- Cleared-denominator contribution of the previously centered mean plus the current mean. -/
def negative (T : B → ℕ) (C : B → G → ℕ) : ℕ :=
  ∑ t, 2*Fintype.card G * T t * ∑ g, C t g

/-- The exact score of a candidate before its deck digits are exposed. -/
def uniformScore (A C : B → G → ℕ) (base mean : B → ℚ) : ℚ :=
  (∑ h, increment (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean h) / Fintype.card G

private theorem unshifted (A C : B → G → ℕ) (base mean : B → ℚ) :
    uniformScore A C base mean =
      ∑ t, ((∑ g, (((C t g : ℚ) - mean t)^2 - 2*((A t g : ℚ) - base t)*mean t)) +
        2*((∑ g, (C t g : ℚ)) * ((∑ g, (A t g : ℚ)) - Fintype.card G * base t) / Fintype.card G)) := by
  let π : G →* PUnit.{1} := 1
  have hπ : Function.Surjective π := fun v => ⟨1, Subsingleton.elim ..⟩
  have h := conditionalScore_eq π hπ (fun b g => (A b g : ℚ) - base b)
    (fun b g => (C b g : ℚ)) mean PUnit.unit
  have hf (u : PUnit.{1}) : fiber π u = Finset.univ := by ext; simp [fiber]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simpa only [uniformScore, conditionalScore, offset, residueMean, histogram, hf, Finset.card_univ,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, Fintype.card_unique, Nat.cast_one, one_mul] using h.symm

omit [Fintype B] [Group G] in
private theorem squareSum (A C : G → ℕ) (base mean : ℚ) :
    (∑ g, (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean)) =
      (∑ g, (C g : ℚ)*(C g : ℚ)) - 2*(∑ g, (C g : ℚ))*mean +
        (Fintype.card G : ℚ)*mean^2 - 2*((∑ g, (A g : ℚ)) - Fintype.card G * base)*mean := by
  have term (g) : (((C g : ℚ)-mean)^2 - 2*((A g : ℚ)-base)*mean) =
      ((C g : ℚ)*(C g : ℚ) - (C g : ℚ)*(2*mean) + mean^2) - ((A g : ℚ)-base)*(2*mean) := by ring
  simp only [term, sum_sub_distrib, sum_add_distrib, ← sum_mul, sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- The exact rational score after multiplication by the common positive denominator
differs from the signed integer numerator by a candidate-independent constant. -/
theorem scaled_eq (D : ℕ) (T : B → ℕ) (A : B → G → ℕ) (base mean : B → ℚ)
    (hT : ∀ t, (D : ℚ)*(base t + mean t) = (T t : ℚ)) :
    ∃ K : ℚ, ∀ C : B → G → ℕ,
      (D : ℚ)*Fintype.card G * uniformScore A C base mean =
        K + ((positive D A C : ℕ) : ℚ) - ((negative T C : ℕ) : ℚ) := by
  let n : ℚ := Fintype.card G
  have hn : n ≠ 0 := by dsimp [n]; exact_mod_cast (Fintype.card_pos (α := G)).ne'
  refine ⟨∑ t, (D : ℚ)*n*(n*mean t^2 - 2*((∑ g, (A t g : ℚ))-n*base t)*mean t), ?_⟩
  intro C
  rw [unshifted, positive, negative]
  simp only [Nat.cast_sum, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl
  intro t _
  rw [squareSum, ← hT t]
  change (D : ℚ)*n * (((∑ g, (C t g : ℚ)*(C t g : ℚ)) - 2*(∑ g, (C t g : ℚ))*mean t +
    n*mean t^2 - 2*((∑ g, (A t g : ℚ)) - n*base t)*mean t) +
    2*((∑ g, (C t g : ℚ))*((∑ g, (A t g : ℚ)) - n*base t)/n)) = _
  dsimp only [n] at hn ⊢
  field_simp
  ring

/-- Cross-addition of the two unsigned channels compares the complete rational scores. -/
theorem score_le_iff (D : ℕ) (hD : 0 < D) (T : B → ℕ) (A C C' : B → G → ℕ)
    (base mean : B → ℚ) (hT : ∀ t, (D : ℚ)*(base t+mean t) = T t) :
    uniformScore A C base mean ≤ uniformScore A C' base mean ↔
      positive D A C + negative T C' ≤ positive D A C' + negative T C := by
  obtain ⟨K,hK⟩ := scaled_eq D T A base mean hT
  have hn : (0:ℚ) < Fintype.card G := by exact_mod_cast (Fintype.card_pos (α := G))
  have hd : (0:ℚ) < D := by exact_mod_cast hD
  rw [← mul_le_mul_iff_right₀ (mul_pos hd hn), hK C, hK C']
  constructor
  · intro h
    exact_mod_cast (show ((positive D A C : ℕ) : ℚ) + negative T C' ≤
      ((positive D A C' : ℕ) : ℚ) + negative T C by linarith)
  · intro h
    have h' : ((positive D A C : ℕ) : ℚ) + negative T C' ≤ ((positive D A C' : ℕ) : ℚ) + negative T C := by
      exact_mod_cast h
    linarith

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGreedy

/-!
# Deterministic minimization of conditional label scores

Section 8.1 fixes the labels in a public order, breaking ties by label order.
An explicit finite minimum and the tower identity for one uniform coordinate
show that the completed labeling costs at most the initial mean. The conditional
scores for cable and data bins are the sparse expressions in `CubeConditioning`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- Find the first minimum by scanning the finite indices in their natural order. -/
def firstMinimum {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β) : Fin (n+1) :=
  ((List.finRange (n+1)).argmin f).getD 0

/-- The result of the scan has value no greater than any other index. -/
theorem firstMinimum_le {β : Type*} [LinearOrder β] {n : ℕ} (f : Fin (n+1) → β)
    (i : Fin (n+1)) : f (firstMinimum f) ≤ f i := by
  cases h : (List.finRange (n+1)).argmin f with
  | none =>
    have hm := List.mem_finRange i
    rw [List.argmin_eq_none.mp h] at hm
    contradiction
  | some j =>
    simpa only [firstMinimum,h,Option.getD_some] using
      List.le_of_mem_argmin (List.mem_finRange i) (show j ∈ (List.finRange (n+1)).argmin f from h)

namespace Balancing

open scoped BigOperators
open Finset

variable {C L : Type*} [Fintype C] [DecidableEq C] [Fintype L] [Nonempty L]

/-- Conditional mean of an arbitrary score, given the current fixed labels. -/
noncomputable def conditioned (f : (C → L) → ℝ) (s : Finset C) (x : C → L) : ℝ :=
  𝔼 y, f (fill s x y)

private def coordinateSwap (c : C) : L × (C → L) ≃ (C → L) × L where
  toFun p := (Function.update p.2 c p.1,p.2 c)
  invFun p := (p.1 c,Function.update p.1 c p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem mean_product {A B : Type*} [Fintype A] [Fintype B] (f : A × B → ℝ) :
    (𝔼 p, f p) = 𝔼 a, 𝔼 b, f (a,b) := by
  simpa using Finset.expect_product univ univ f

/-- Averaging the possible values for one fresh cell recovers the parent score. -/
theorem conditioned_insert (f : (C → L) → ℝ) (s : Finset C) (x : C → L) {c : C}
    (hc : c ∉ s) : (𝔼 v, conditioned f (insert c s) (Function.update x c v)) =
      conditioned f s x := by
  let g (p : L × (C → L)) := f (fill (insert c s) (Function.update x c p.1) p.2)
  let h (p : (C → L) × L) := f (fill s x p.1)
  have same (p : L × (C → L)) : g p = h (coordinateSwap c p) := by
    apply congrArg f; funext j
    by_cases hj : j = c
    · subst j; simp [fill,coordinateSwap,hc]
    · simp [fill,coordinateSwap,hj]
  calc
    _ = 𝔼 p, g p := (mean_product g).symm
    _ = 𝔼 p, h p := Fintype.expect_equiv (coordinateSwap c) g h same
    _ = _ := by rw [mean_product]; simp only [h,Fintype.expect_const,conditioned]

/-- Fix labels in the supplied cell order, each time using the first minimizing symbol. -/
noncomputable def chooseLabels {z : ℕ} (f : (C → Fin (z+1)) → ℝ) :
    List C → Finset C → (C → Fin (z+1)) → (C → Fin (z+1))
  | [], _, x => x
  | c :: cs, s, x =>
    if c ∈ s then chooseLabels f cs s x else
      let score v := conditioned f (insert c s) (Function.update x c v)
      chooseLabels f cs (insert c s) (Function.update x c (firstMinimum score))

/-- Conditional expected cost never increases during the greedy traversal. -/
theorem chooseLabels_bound {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (s : Finset C) (x : C → Fin (z+1)) :
    conditioned f (cs.toFinset ∪ s) (chooseLabels f cs s x) ≤ conditioned f s x := by
  induction cs generalizing s x with
  | nil => simp [chooseLabels]
  | cons c cs ih =>
    by_cases hc : c ∈ s
    · have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ s := by ext; simp; grind
      simpa only [chooseLabels,ite_eq_left hc,he] using ih s x
    · let score v := conditioned f (insert c s) (Function.update x c v)
      have hmean : score (firstMinimum score) ≤ 𝔼 v, score v := by
        apply Finset.le_expect univ_nonempty; exact fun v _ ↦ firstMinimum_le score v
      have hr : (𝔼 v, score v) = conditioned f s x := conditioned_insert f s x hc
      have he : (c::cs).toFinset ∪ s = cs.toFinset ∪ insert c s := by ext; simp
      rw [chooseLabels,ite_eq_right hc,he]
      exact (ih _ _).trans (hmean.trans hr.le)

/-- After every cell has been visited, the deterministic labeling's actual score
is at most the uniform mean. The initial labels are arbitrary. -/
theorem chooseLabels_le_mean {z : ℕ} (f : (C → Fin (z+1)) → ℝ) (cs : List C)
    (hcs : cs.toFinset = univ) (x : C → Fin (z+1)) :
    f (chooseLabels f cs ∅ x) ≤ 𝔼 y, f y := by
  have h := chooseLabels_bound f cs ∅ x
  have all (x y : C → Fin (z+1)) : fill univ x y = x := by ext; simp [fill]
  have none (x y : C → Fin (z+1)) : fill ∅ x y = y := by ext; simp [fill]
  simpa [hcs,conditioned,all,none,Fintype.expect_const] using h

end Balancing
end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeSparseRecords

/-!
# Endpoint indexing for conditional-expectation records

In Section 8.1 the public computation processes compressed cable descriptors with
widths. Each covariance record concerns two descriptors sharing a cell and is
indexed at the at most three cells in their union. Fixing a different cell has
no effect on that record. Counting visits to these indices bounds the total work
over the traversal, without expanding the cable widths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Balancing

open Finset
open scoped BigOperators

variable {C L E : Type*} [Fintype C] [DecidableEq C] [Fintype L] [DecidableEq L]
  [Nonempty L] [Fintype E] [DecidableEq E]

/-- The list of descriptors touching a cell, before any labels have been fixed. -/
def incident (sites : E → Finset C) (c : C) := univ.filter fun i ↦ c ∈ sites i

/-- Ordered covariance records. A descriptor also has its own self-pair record. -/
def overlapRecords (sites : E → Finset C) : Finset (E × E) :=
  univ.filter fun p ↦ ¬ Disjoint (sites p.1) (sites p.2)

/-- Listing pairs in each incidence list gives a quadratic bound in the maximum
number of descriptors at a single cell. -/
theorem overlapRecords_card (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) :
    (overlapRecords sites).card ≤ Fintype.card C * M^2 := by
  let lists (c : C) := (incident sites c) ×ˢ (incident sites c)
  have cover : overlapRecords sites = univ.biUnion lists := by
    ext p; simp [overlapRecords,lists,incident,Finset.not_disjoint_iff]
  rw [cover]
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ _c : C, M^2 := Finset.sum_le_sum fun c _ ↦ by
      simp only [lists,Finset.card_product,sq]; exact Nat.mul_le_mul (hM c) (hM c)
    _ = _ := by simp

/-- Total indexed covariance visits over the entire traversal. This counts a
record once for each of its endpoint cells, even when the same pair shares two. -/
theorem overlapRecord_visits (sites : E → Finset C) {M : ℕ}
    (hM : ∀ c, (incident sites c).card ≤ M) (hr : ∀ i, (sites i).card ≤ 2) :
    (∑ c : C, ((overlapRecords sites).filter fun p ↦ c ∈ sites p.1 ∪ sites p.2).card) ≤
      3 * Fintype.card C * M^2 := by
  have support (p : E × E) (hp : p ∈ overlapRecords sites) : (sites p.1 ∪ sites p.2).card ≤ 3 := by
    have hinter : (sites p.1 ∩ sites p.2).Nonempty := by
      obtain ⟨c,hc,hc'⟩ := Finset.not_disjoint_iff.mp (Finset.mem_filter.mp hp).2
      exact ⟨c,mem_inter.mpr ⟨hc,hc'⟩⟩
    have hc := Finset.card_union_add_card_inter (sites p.1) (sites p.2)
    have := hinter.card_pos
    have := hr p.1
    have := hr p.2
    omega
  calc
    _ = ∑ p ∈ overlapRecords sites, (sites p.1 ∪ sites p.2).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro p _
      simp only [Fintype.sum_ite_mem,Finset.sum_const,nsmul_eq_mul,mul_one,Nat.cast_id]
    _ ≤ ∑ _p ∈ overlapRecords sites, 3 := Finset.sum_le_sum support
    _ ≤ _ := by
      rw [Finset.sum_const,smul_eq_mul]
      calc
        _ ≤ (Fintype.card C * M^2) * 3 := Nat.mul_le_mul_right _ (overlapRecords_card _ hM)
        _ = _ := by ring

omit [Nonempty L] in
/-- An unaffected descriptor keeps its exact pinned chance during a trial assignment. -/
theorem pinnedChance_unchanged (p : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites) (v : L) :
    pinnedChance p (insert c s) (Function.update x c v) = pinnedChance p s x := by
  have hsites : p.sites ∩ insert c s = p.sites ∩ s := by ext; simp; grind
  have condition : (∀ i ∈ p.sites ∩ s, Function.update x c v i = p.value i) ↔
      ∀ i ∈ p.sites ∩ s, x i = p.value i := by
    have eq (i : C) (hi : i ∈ p.sites ∩ s) : Function.update x c v i = x i :=
      Function.update_of_ne (show i ≠ c from fun h ↦ hc (h ▸ (mem_inter.mp hi).1)) _ _
    exact ⟨fun h i hi ↦ (eq i hi).symm.trans (h i hi), fun h i hi ↦ (eq i hi).trans (h i hi)⟩
  simp only [pinnedChance,hsites,condition,Finset.sdiff_insert_of_notMem hc]

omit [Nonempty L] in
/-- A covariance is unchanged at every cell outside the union of its two supports. -/
theorem covariance_unchanged (p q : Pattern C L) (s : Finset C) (x : C → L)
    (c : C) (hc : c ∉ p.sites ∪ q.sites) (v : L) :
    jointChance p q (insert c s) (Function.update x c v) -
      pinnedChance p (insert c s) (Function.update x c v) *
      pinnedChance q (insert c s) (Function.update x c v) =
    jointChance p q s x - pinnedChance p s x * pinnedChance q s x := by
  rw [pinnedChance_unchanged p s x c (fun h ↦ hc (mem_union_left _ h)) v,
    pinnedChance_unchanged q s x c (fun h ↦ hc (mem_union_right _ h)) v]
  unfold jointChance
  split
  · rw [pinnedChance_unchanged _ s x c hc v]
  · rfl

end Cube.Balancing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeGroupLoad

/-!
# Padding and group incidence in the cube schedule

Every ordered pair of labels receives the same width, an integer multiple of the
packet block width. A group selected by one coordinate contains exactly a (1/d)
fraction of the labels. Every raw wire in a packet meeting the group has one end
in that group, giving the factor two in the raw-load estimate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Finset

/-- Padded width per ordered pair in Section 8.2. -/
noncomputable def pairWidth (W : ℝ) (b Z : ℕ) : ℕ :=
  b * ⌈4*W/(b*Z^2 : ℕ)⌉₊

/-- Padding uses less than one extra block per label pair. -/
theorem pairWidth_bounds {W : ℝ} (hW : 0 ≤ W) {b Z : ℕ} (hb : 0 < b) (hZ : 0 < Z) :
    4*W ≤ (pairWidth W b Z : ℝ)*Z^2 ∧
      (pairWidth W b Z : ℝ)*Z^2 < 4*W + b*Z^2 := by
  let D := (b * Z^2 : ℕ)
  have hD : (0 : ℝ) < D := by dsimp [D]; positivity
  have lo := (div_le_iff₀ hD).mp (Nat.le_ceil (4*W/D))
  have hi := Nat.ceil_lt_add_one (show 0 ≤ 4*W/D by positivity)
  have hi' := (mul_lt_mul_iff_left₀ hD).mpr hi
  rw [add_mul,div_mul_cancel₀ _ hD.ne',one_mul] at hi'
  simp only [pairWidth,Nat.cast_mul]
  dsimp [D] at lo hi'
  push_cast at lo hi' ⊢
  constructor <;> linarith only [lo,hi']

/-- A group with symbol `s` at coordinate `i` counts exactly the padded wires
having at least one endpoint in that group. -/
def groupRaw {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :=
  ∑ u : Label (n+1) d, ∑ v : Label (n+1) d, if u i = s ∨ v i = s then S else 0

/-- Fixing one coordinate leaves exactly one free choice at each of the other coordinates. -/
theorem card_fixed_symbol {n d : ℕ} (i : Fin (n+1)) (s : Fin d) :
    (Finset.univ.filter fun u : Label (n+1) d ↦ u i = s).card = d^n := by
  simpa only [Fintype.piFinset_univ, Finset.card_univ, Fintype.card_fin,
      Nat.add_sub_cancel] using Fintype.card_filter_piFinset_const_eq_of_mem
        (Finset.univ : Finset (Fin d)) i (Finset.mem_univ s)

/-- Raw load is at most `2P/d` with `P = S*(d^(n+1))²`. -/
theorem groupRaw_le {n d : ℕ} (S : ℕ) (i : Fin (n+1)) (s : Fin d) :
    groupRaw S i s * d ≤ 2*(S*(d^(n+1))^2) := by
  let wt (u : Label (n+1) d) := if u i = s then S else 0
  have hs : (∑ u, wt u) = d^n*S := by
    unfold wt
    rw [← Finset.sum_filter]
    simp only [Finset.sum_const,nsmul_eq_mul,card_fixed_symbol,Nat.cast_id]
  have hc : Fintype.card (Label (n+1) d) = d^(n+1) := by simp [Label]
  have h (u v : Label (n+1) d) :
      (if u i = s ∨ v i = s then S else 0) ≤ wt u + wt v := by
    unfold wt; split_ifs <;> omega
  have sum := Finset.sum_le_sum (s := univ) (fun u _ ↦ Finset.sum_le_sum (s := univ) (fun v _ ↦ h u v))
  change groupRaw S i s ≤ _ at sum
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hc,
    ← Finset.mul_sum,hs,Nat.cast_id] at sum
  calc
    _ ≤ _ := Nat.mul_le_mul_right d sum
    _ = _ := by ring

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeBudget

/-!
# Communication budget for the selected cube coordinate

Every padding slot in a full label pair appears in exactly one packet. Summing
Lemma 8.1 over the resulting packets and adding the singleton pairs gives (8.1)
for every choice of the local selectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

/-- A packet's subcube, orientation, and consecutive block number. -/
abbrev Packet (n d blocks : ℕ) :=
  (((Fin (n+1) → Symbols d) × Bool) × Fin blocks)

/-- The number of padded slots over all ordered pairs of product labels. -/
def padded (n d blocks b : ℕ) := (blocks*b) * (d^(n+1))^2

/-- The packet incidences occupy at most all padded slots. -/
theorem packet_count (n d blocks b : ℕ) :
    Fintype.card (Packet n d blocks) * (2^n*b) ≤ padded n d blocks b := by
  classical
  have hi := Fintype.card_congr (packetEquiv n d blocks b)
  have cardTail : Fintype.card ((Fin n → Bool) × Fin b) = 2^n*b := by simp
  change _ = Fintype.card ((Packet n d blocks) × ((Fin n → Bool) × Fin b)) at hi
  rw [Fintype.card_prod (Packet n d blocks) _] at hi
  rw [cardTail] at hi
  rw [← hi]
  simp only [Fintype.card_prod, Fintype.card_fin]
  have h := Fintype.card_subtype_le (fun p : Label (n+1) d × Label (n+1) d ↦
    ∀ i, p.1 i ≠ p.2 i)
  change Fintype.card (FullPair (n+1) d) ≤ _ at h
  simpa only [padded, Label, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, sq, mul_comm]
    using Nat.mul_le_mul_right (blocks*b) h

/-- Total selected cube-edge width across one coordinate cut. -/
noncomputable def edgeLoad {n d blocks : ℕ} (w : Packet n d blocks → Edge (n+1) → ℝ)
    (i : Fin (n+1)) := ∑ p, ∑ x : Vertex (n+1), w p (x,i)

/-- The contribution of the singleton wires to a coordinate's crossing width. -/
def singletonLoad (n d blocks b : ℕ) (i : Fin (n+1)) : ℕ :=
  ∑ u : Label (n+1) d, (blocks*b) * ((singletons u).filter fun v ↦ u i ≠ v i).card

/-- The global cut and selector budget (8.1), for the actual enumerated packets and
singleton pairs. The two per-packet hypotheses are exactly the bounds of Lemma 8.1. -/
theorem coordinate_budget (n d blocks b : ℕ) (hd : 0 < d) {η : ℝ} (hη : 0 ≤ η)
    (w : Packet n d blocks → Edge (n+1) → ℝ) (sel : Packet n d blocks → ℝ)
    (hw : ∀ p, ∑ e, w p e ≤ 2*2^n*Real.sqrt (n+1)*b)
    (hs : ∀ p, sel p ≤ η*b) :
    ∃ i, (∀ j, edgeLoad w i + singletonLoad n d blocks b i ≤
        edgeLoad w j + singletonLoad n d blocks b j) ∧
      edgeLoad w i + singletonLoad n d blocks b i + ∑ p, sel p ≤
        padded n d blocks b * (2/Real.sqrt (n+1) + (n+1)/d + η) := by
  have packetBits : (Fintype.card (Packet n d blocks) : ℝ) * (2^n*b) ≤ padded n d blocks b :=
    by exact_mod_cast packet_count n d blocks b
  have edgeSum : (∑ i, edgeLoad w i) ≤ 2 * Real.sqrt (n+1) * padded n d blocks b := by
    unfold edgeLoad
    rw [Finset.sum_comm]
    simp_rw [← Fintype.sum_prod_type_right]
    apply (Finset.sum_le_sum fun p _ ↦ hw p).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    calc
      _ = 2 * Real.sqrt (n+1) * ((Fintype.card (Packet n d blocks) : ℝ) * (2^n*b)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left packetBits (by positivity)
  have single (i : Fin (n+1)) : (singletonLoad n d blocks b i : ℝ) ≤
      padded n d blocks b * ((n+1)/(d : ℝ)) := by
    unfold singletonLoad
    rw [Nat.cast_sum]
    apply (Finset.sum_le_sum (fun u _ ↦ ?_)).trans
      (by simpa only [Nat.cast_add, Nat.cast_one, padded] using singleton_fraction n d (blocks*b) hd)
    exact_mod_cast Nat.mul_le_mul_left (blocks*b) (Finset.card_filter_le _ _)
  have selectors : (∑ p, sel p) ≤ padded n d blocks b * η := by
    apply (Finset.sum_le_sum (fun p _ ↦ hs p)).trans
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hone : 1 ≤ (2:ℝ)^n := one_le_pow₀ (by norm_num)
    have hb : (b:ℝ) ≤ 2^n*b := le_mul_of_one_le_left (Nat.cast_nonneg b) hone
    calc
      _ = (Fintype.card (Packet n d blocks) : ℝ) * b * η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)).trans packetBits) hη
  exact minimizing_coordinate (edgeLoad w) (fun i ↦ singletonLoad n d blocks b i)
    edgeSum single selectors

end Cube

end BorderVNP
end Computability
end OAI

end
