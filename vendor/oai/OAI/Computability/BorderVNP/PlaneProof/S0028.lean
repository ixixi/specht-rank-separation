module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0017
public import Mathlib.Logic.Equiv.Sum
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.Data.Fin.Embedding
public import OAI.Computability.BorderVNP.PlaneProof.S0012
public import OAI.Computability.BorderVNP.PlaneProof.S0015
public import OAI.Computability.BorderVNP.PlaneProof.S0003
public import OAI.Computability.BorderVNP.PlaneProof.S0004
public import Mathlib.Data.List.Sort
public import Mathlib.Data.Multiset.Sort
public import OAI.Computability.BorderVNP.PlaneProof.S0013
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
public import Mathlib.Data.Nat.Choose.Sum

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.ParseFanoutBounds

/-! # Degree and volume of the equality-chain network

Each argument of a factor contributes one junction and one leaf wire. The
description covers variables with zero uses and counts both ends of a cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch.Layout

open scoped Classical

variable {X W T : Type} [Fintype X] [Fintype W] [Fintype T]

/-- Enumerate occurrences of each variable from a factor's explicit argument list. -/
noncomputable def ofArguments (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W) :
    Layout X W T where
  arity := arity
  fanout u := Fintype.card {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}
  slots := (Equiv.sigmaCongrRight (fun u => (Fintype.equivFin
    {j : Σ t, Fin (arity t) // arg j.1 j.2 = u}).symm)).trans
      (Equiv.sigmaFiberEquiv (fun j : Σ t, Fin (arity t) => arg j.1 j.2))

omit [Fintype X] [Fintype W] in
/-- Each slot in the enumeration refers to the originally supplied variable. -/
theorem ofArguments_wire (arity : T → ℕ) (arg : (t : T) → Fin (arity t) → X ⊕ W)
    (t : T) (i : Fin (arity t)) : ((ofArguments arity arg).slots.symm ⟨t,i⟩).1 = arg t i := rfl

variable (L : Layout X W T)

/-- An external pin or one of the two ends of an internal edge. -/
abbrev Endpoint := X ⊕ (L.Edge × Bool)

/-- Vertex incident to an endpoint; `true` denotes the destination. -/
noncomputable def incident : L.Endpoint → L.Site
  | .inl x => .inr (.inl (.inl x))
  | .inr (e,b) => if b then L.network.dst e else L.network.src e

/-- The candidate endpoints of a site, including the first and last link of each chain. -/
noncomputable def sitePorts : L.Site → Finset L.Endpoint
  | .inl t => Finset.univ.image (fun i : Fin (L.arity t) => .inr (.inr (L.slots.symm ⟨t,i⟩), true))
  | .inr (.inl (.inl x)) => {.inl x, .inr (.inl ⟨.inl x, 0⟩, false)}
  | .inr (.inl (.inr w)) => {.inr (.inl ⟨.inr w, 0⟩, false)}
  | .inr (.inr (.inl ⟨u,i⟩)) => {
      .inr (.inl ⟨u,i.castSucc⟩,true), .inr (.inl ⟨u,i.succ⟩,false), .inr (.inr ⟨u,i⟩,false)}
  | .inr (.inr (.inr u)) => {.inr (.inl ⟨u,Fin.last (L.fanout u)⟩,true)}

private theorem mem_sitePorts (e : L.Endpoint) : e ∈ L.sitePorts (L.incident e) := by
  rcases e with x | ⟨e,b⟩
  · simp [incident, sitePorts]
  rcases e with ⟨u,i⟩ | j
  · cases b
    · induction i using Fin.cases with
      | zero => cases u <;> simp [incident, sitePorts]
      | succ i => simp [incident, sitePorts]
    · induction i using Fin.lastCases with
      | last => simp [incident, sitePorts]
      | cast i => simp [incident, sitePorts]
  · cases b
    · obtain ⟨u,i⟩ := j
      simp [incident, sitePorts]
    · change Sum.inr (Sum.inr j, true) ∈ L.sitePorts (.inl (L.slots j).1)
      apply Finset.mem_image.mpr
      exact ⟨(L.slots j).2, Finset.mem_univ _, by rw [Sigma.eta, L.slots.symm_apply_apply]⟩

/-- Every vertex has degree at most three when every original factor has at most three slots. -/
theorem degree_le_three (harity : ∀ t, L.arity t ≤ 3) (v : L.Site) :
    (Finset.univ.filter (fun e : L.Endpoint => L.incident e = v)).card ≤ 3 := by
  classical
  apply (Finset.card_le_card (t := L.sitePorts v) _).trans
  · rcases v with t | (u | (j | u))
    · exact (Finset.card_image_le.trans (by simpa using harity t))
    · cases u with
      | inl x => exact Finset.card_insert_le .. |>.trans (by simp)
      | inr w => simp [sitePorts]
    · rcases j with ⟨u,i⟩
      apply (Finset.card_insert_le ..).trans
      apply Nat.succ_le_succ
      exact (Finset.card_insert_le ..).trans (by simp)
    · simp [sitePorts]
  · intro e he
    exact (Finset.mem_filter.mp he).2 ▸ L.mem_sitePorts e

/-- The number of vertices plus all internal wires and external ports grows linearly in the
numbers of factors, variables and argument occurrences. -/
theorem volume_eq :
    Fintype.card L.Site + Fintype.card L.Edge + Fintype.card X =
      Fintype.card T + 3 * Fintype.card L.Use + 3 * Fintype.card (X ⊕ W) + Fintype.card X := by
  simp only [Site, Edge, Use, Spine, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]
  omega

/-- The number of uses is the sum of the original factor arities. -/
theorem uses_eq : Fintype.card L.Use = ∑ t, L.arity t := by
  simpa only [Fintype.card_sigma, Fintype.card_fin] using Fintype.card_congr L.slots

end ParseBatch.Layout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInitialLayout

/-! # Public grid of initial boxes in Proposition 7.2

Leaves occupy successive blocks in processor/field/position order. Internal vertices cycle
through the sites. This placement bounds the number of port incidences before a private
intermediate site is chosen for each wire.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing

open Finset
open scoped Classical

/-- The integral public block length for storing `count` items over `sites` cells. -/
def blockWidth (count sites : ℕ) : ℕ := count ⌈/⌉ sites

private theorem le_total_width {sites : ℕ} (hs : 0 < sites) (count : ℕ) :
    count ≤ sites * blockWidth count sites := (ceilDiv_le_iff_le_mul hs).mp le_rfl

/-- The row-major address of a leaf. In the linear input order, the site changes only after a
whole block of width `⌈leaves / sites⌉` has been consumed. -/
def leafSlot {sites : ℕ} (hs : 0 < sites) (leaves : ℕ) :
    Fin leaves ↪ Fin sites × Fin (blockWidth leaves sites) :=
  (Fin.castLEEmb (le_total_width hs leaves)).trans finProdFinEquiv.symm.toEmbedding

/-- Internal vertices cycle through the sites before taking a second slot in any site. -/
def internalSlot {sites : ℕ} (hs : 0 < sites) (other : ℕ) :
    Fin other ↪ Fin sites × Fin (blockWidth other sites) :=
  ((Fin.castLEEmb ((le_total_width hs other).trans_eq (Nat.mul_comm ..))).trans
    finProdFinEquiv.symm.toEmbedding).trans (Equiv.prodComm _ _).toEmbedding

/-- The full address distinguishes a leaf from an internal vertex even if their local slot
numbers coincide. -/
def initialAddress {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) :
    (Fin leaves ⊕ Fin other) ↪ Fin sites × (Fin (blockWidth leaves sites) ⊕ Fin (blockWidth other sites)) where
  toFun
    | .inl i => ((leafSlot hs leaves i).1, .inl (leafSlot hs leaves i).2)
    | .inr j => ((internalSlot hs other j).1, .inr (internalSlot hs other j).2)
  inj' := by
    rintro (i | i) (j | j) h <;> simp only [Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq,
      reduceCtorEq, and_false] at h
    · exact congrArg Sum.inl ((leafSlot hs leaves).injective (Prod.ext h.1 h.2))
    · exact congrArg Sum.inr ((internalSlot hs other).injective (Prod.ext h.1 h.2))

/-- The number of vertices at any initial site, with both public block widths rounded up. -/
theorem initial_occupancy {sites : ℕ} (hs : 0 < sites) (leaves other : ℕ) (s : Fin sites) :
    (univ.filter fun v => (initialAddress hs leaves other v).1 = s).card ≤
      blockWidth leaves sites + blockWidth other sites := by
  let e := initialAddress hs leaves other
  let slot (v : {v // (e v).1 = s}) := (e v.val).2
  have hinj : Function.Injective slot := by
    intro i j h
    exact Subtype.ext (e.injective (Prod.ext (i.property.trans j.property.symm) h))
  simpa [Fintype.card_subtype] using Fintype.card_le_of_injective slot hinj

private theorem placed_endpoints_le {G V W : Type*} [DecidableEq G] [DecidableEq V] [Fintype V] [Fintype W]
    (place : V → G) (endpt : W → V) {occupancy degree : ℕ} (g : G)
    (ho : (univ.filter fun v => place v = g).card ≤ occupancy)
    (hd : ∀ v, (univ.filter fun e => endpt e = v).card ≤ degree) :
    (univ.filter fun e => place (endpt e) = g).card ≤ degree * occupancy := by
  classical
  let atSite := univ.filter fun v => place v = g
  calc
    _ = ∑ v ∈ atSite, (univ.filter fun e => endpt e = v).card := by
      simpa [atSite] using (sum_card_fiberwise_eq_card_filter univ atSite endpt).symm
    _ ≤ ∑ _ ∈ atSite, degree := sum_le_sum (fun v _ => hd v)
    _ ≤ _ := by simpa [mul_comm] using Nat.mul_le_mul_left degree ho

/-- The private routes for a degree-three bit network can all be chosen after the public leaf
and internal-vertex layout has been fixed. The bound depends only on the numbers of vertices,
sites and path length, independently of the contents of the local tables. -/
theorem exists_initial_routing {G W : Type*} [Group G] [Fintype G] [DecidableEq G] [Fintype W]
    (order : Fin (Fintype.card G) ≃ G) {leaves other h : ℕ} (path : G → Finset G)
    (left right : W → Fin leaves ⊕ Fin other)
    (degree : ∀ v, (univ.filter fun w => left w = v).card +
      (univ.filter fun w => right w = v).card ≤ 3)
    (hpath : ∀ g, (path g).card ≤ h) :
    let place := fun v => order ((initialAddress (Fintype.card_pos (α := G)) leaves other v).1)
    let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
    ∃ middle : W → G, ∀ s : G,
      (∑ w : W, (routeVisit path (place ∘ left) (place ∘ right) w s (middle w) : ℝ)) ≤
        8 * (3 * m : ℕ) * h + Real.log (Fintype.card G) := by
  classical
  let a := initialAddress (Fintype.card_pos (α := G)) leaves other
  let place := fun v => order (a v).1
  let m := blockWidth leaves (Fintype.card G) + blockWidth other (Fintype.card G)
  have ho (g : G) : (univ.filter fun v => place v = g).card ≤ m := by
    simp only [place, ← Equiv.eq_symm_apply]
    exact initial_occupancy (Fintype.card_pos (α := G)) leaves other _
  have hl (g : G) := placed_endpoints_le (degree := 3) place left g (ho g)
    (fun v => by have := degree v; omega)
  have hr (g : G) := placed_endpoints_le (degree := 3) place right g (ho g)
    (fun v => by have := degree v; omega)
  exact exists_low_congestion_routes path (place ∘ left) (place ∘ right) (3 * m) h hl hr hpath

end Packing

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchLookup

/-!
# Simultaneous addressed reads in Lemma 2.3

Each read proposes its answer before sorting. The table row comes first on
ties of the address. Comparing adjacent records therefore forces every proposed
answer, even if many requests read the same address. A request for an absent
address fails. The answers are already attached to the original request ports.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLookup

open BorderVNP.ParseBatchSort

/-- A table row or a request, carrying an address and its value. -/
structure Row (α : Type*) where
  /-- The table address used by the row. -/
  address : ℕ
  /-- Table rows have the zero tag and requests have the one tag. -/
  request : Bool
  /-- Supplied table data or a proposed read result. -/
  payload : α

/-- Address-major sorting puts a table row before all reads of its address. -/
def Row.key {α : Type*} (r : Row α) : ℕ := 2 * r.address + r.request.toNat

/-- All table entries are present, and the provided table rows have their true values. -/
def TableSpec {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α) : Prop :=
  (∀ i, (rows i).request = false → table (rows i).address = some (rows i).payload) ∧
  (∀ a v, table a = some v → ∃ i, (rows i).request = false ∧ (rows i).address = a)

/-- A read must immediately follow a row of the same address and value. This local check
also excludes a first-position request, since that position has no predecessor. -/
def Adjacent {k : ℕ} {α : Type*} (rows : Fin k → Row α) : Prop :=
  ∀ i, (rows i).request = true → ∃ j : Fin k, j.val + 1 = i.val ∧
    (rows j).address = (rows i).address ∧ (rows j).payload = (rows i).payload

private theorem address_mono {k : ℕ} {α : Type*} {rows : Fin k → Row α}
    (hs : Monotone (fun i => (rows i).key)) : Monotone (fun i => (rows i).address) := by
  intro i j hij
  change (rows i).address ≤ (rows j).address
  have h := hs hij
  cases ha : (rows i).request <;> cases hb : (rows j).request <;>
    simp only [Row.key, ha, hb, Bool.toNat_true, Bool.toNat_false] at h <;> omega

/-- The adjacent checks accept exactly the true values of all simultaneous reads.
No injectivity of the requested addresses is required. -/
theorem adjacent_iff {k : ℕ} {α : Type*} (table : ℕ → Option α) (rows : Fin k → Row α)
    (ht : TableSpec table rows) (hs : Monotone (fun i => (rows i).key)) :
    Adjacent rows ↔ ∀ i, table (rows i).address = some (rows i).payload := by
  constructor
  · intro h i
    generalize he : i.val = n
    induction n using Nat.strong_induction_on generalizing i with
    | h n ih =>
      cases hr : (rows i).request with
      | false => exact ht.1 i hr
      | true =>
        obtain ⟨j, hj, ha, hv⟩ := h i hr
        rw [← ha, ← hv]
        exact ih j.val (by omega) j rfl
  · intro h i hi
    obtain ⟨j, hj, ha⟩ := ht.2 _ _ (h i)
    have hji : j < i := by
      by_contra! hn
      have hh := hs hn
      simp only [Row.key, hi, hj, ha, Bool.toNat_true, Bool.toNat_false] at hh
      omega
    let prev : Fin k := ⟨i.val - 1, by have := i.isLt; omega⟩
    have hjprev : j ≤ prev := by change j.val ≤ i.val - 1; change j.val < i.val at hji; omega
    have hprevi : prev ≤ i := by change i.val - 1 ≤ i.val; omega
    have hp : (rows prev).address = (rows i).address := le_antisymm (address_mono hs hprevi)
      (ha ▸ address_mono hs hjprev)
    refine ⟨prev, ?_, hp, Option.some.inj ?_⟩
    · change i.val - 1 + 1 = i.val
      change j.val < i.val at hji
      omega
    · rw [← h prev, ← h i, hp]

/-- Concatenate high bits with a lower field. The width is written with the lower field
first in the addition so that recursion exposes the high bits in order. -/
def prepend {α : Type*} {w : ℕ} : {a : ℕ} → (Fin a → α) → (Fin w → α) → Fin (w + a) → α
  | 0, _, tail => tail
  | _ + 1, head, tail => Fin.cons (head 0) (prepend (fun i => head i.succ) tail)

/-- The numeric sort key of concatenated fields has the high field in the high bits. -/
theorem value_prepend {a w : ℕ} (head : Fin a → Bool) (tail : Fin w → Bool) :
    value (prepend head tail) = value head * 2 ^ w + value tail := by
  induction a with
  | zero => simp [prepend, value]
  | succ a ih =>
    simp only [prepend, value, Fin.cons_zero, Fin.cons_succ]
    change (head 0).toNat * 2 ^ (w + a) + value (prepend (fun i => head i.succ) tail) = _
    rw [ih, pow_add]
    ring

/-- An address, followed by its table/read tag and then an arbitrary payload, forms a
binary sort key. Low fields can also include a request number or fixed padding. -/
def bits {α : Type*} {a w : ℕ} (address : Fin a → α) (request : α) (tail : Fin w → α) :
    Fin ((w + 1) + a) → α := prepend address (Fin.cons request tail)

/-- The numeric address/tag key is recovered by discarding exactly the low field. -/
theorem bits_key {a w : ℕ} (address : Fin a → Bool) (request : Bool) (tail : Fin w → Bool) :
    value (bits address request tail) / 2 ^ w = 2 * value address + request.toNat := by
  have hval : value (bits address request tail) =
      value tail + (2 * value address + request.toNat) * 2 ^ w := by
    rw [bits, value_prepend]
    simp only [value, Fin.cons_zero, Fin.cons_succ, pow_succ]
    ring
  rw [hval, Nat.add_mul_div_right _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_lt _), zero_add]

/-- Sorting the complete binary keys orders the address and tag even when lower
fields break ties. -/
theorem keys_mono_of_bits {k a w : ℕ} (address : Fin k → Fin a → Bool)
    (request : Fin k → Bool) (tail : Fin k → Fin w → Bool)
    (h : Monotone (fun i => value (bits (address i) (request i) (tail i)))) :
    Monotone (fun i => 2 * value (address i) + (request i).toNat) := by
  intro i j hij
  dsimp only
  rw [← bits_key (address i) (request i) (tail i), ← bits_key (address j) (request j) (tail j)]
  exact Nat.div_le_div_right (h hij)

end ParseBatchLookup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchSortBounds

/-!
# Correctness, multiplicity and size of the bit-record sort

The sorting phases retain all records, even duplicates. Padding any positive batch to
the next power of two costs less than a factor of two, so logarithmic-width records have
a Boolean gate bound linear in the batch size times a cubic logarithm.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP VPVNP.VerifierNetwork VPVNP.RAMSort

variable {σ : Type*} [Fintype σ] {b w : ℕ}

/-- The complete bit records are in ascending numeric order after all phases. -/
theorem phases_monotone (f : Frame σ (Pins b w)) (x : σ → Bool) :
    Monotone (fun i : Fin (2 ^ b) => value (fun k => (phases b le_rfl f).eval x (i,k))) := by
  rw [phases_correct]
  exact sort_monotone ..

/-- All sorted bit records form a permutation of the original records, including
the full payload fields, padding rows, and all multiplicities. -/
theorem phases_perm (f : Frame σ (Pins b w)) (x : σ → Bool) :
    (List.ofFn (fun i : Fin (2 ^ b) => fun k => (phases b le_rfl f).eval x (i,k))).Perm
      (List.ofFn (fun i : Fin (2 ^ b) => fun k => f.eval x (i,k))) := by
  let raw := fun i : Fin (2 ^ b) => fun k => f.eval x (i,k)
  have h := sort_perm b true (fun i => value (raw i))
  change (List.ofFn (sort b true (fun i => value (fun k => f.eval x (i,k))))).Perm _ at h
  rw [← phases_correct] at h
  have hbits := h.map (Function.invFun (@value w))
  have hinv (v : Fin w → Bool) : Function.invFun value (value v) = v :=
    Function.leftInverse_invFun (value_injective w) v
  simpa only [List.map_ofFn, Function.comp_def, hinv, raw] using hbits

/-- Explicit gate overhead for an arbitrary positive number of rows, including
power-of-two padding. -/
theorem padded_size (k : ℕ) (hk : 0 < k) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤
      f.size + 50 * k * (Nat.clog 2 k) ^ 2 * (w + 1) := by
  apply (phases_size _ le_rfl f).trans
  apply Nat.add_le_add_left
  calc
    _ ≤ (Nat.clog 2 k) ^ 2 * (2 * k * (25 * (w + 1))) := by
      gcongr
      · exact (TeamSorting.padding_lt_twice hk).le
      · omega
    _ = _ := by ring

/-- For a sort of at most `A*n*r` rows with `B(1+⌈log₂(2nr)⌉)` bits per row, the
absolute overhead is bounded by `C*n*r*(1+⌈log₂(2nr)⌉)^3` with the displayed constant. -/
theorem batch_size (n r A B k w : ℕ) (hk : 0 < k) (hm : k ≤ A * (n*r))
    (hw : w ≤ B * (Nat.clog 2 (2*n*r) + 1)) (f : Frame σ (Pins (Nat.clog 2 k) w)) :
    (phases (Nat.clog 2 k) le_rfl f).size ≤ f.size +
      (50*A*(Nat.clog 2 A+1)^2*(B+1)) * (n*r) * (Nat.clog 2 (2*n*r)+1)^3 := by
  apply (padded_size k hk f).trans
  apply Nat.add_le_add_left
  let L := Nat.clog 2 (2*n*r)
  have hn : n*r ≤ 2*n*r := by nlinarith
  have hlog : Nat.clog 2 k ≤ Nat.clog 2 A + L := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    rw [pow_add]
    exact hm.trans (Nat.mul_le_mul (Nat.le_pow_clog (by decide) A)
      (hn.trans (Nat.le_pow_clog (by decide) _)))
  have hlog' : Nat.clog 2 k ≤ (Nat.clog 2 A + 1) * (L + 1) := hlog.trans (by nlinarith)
  have hw' : w + 1 ≤ (B + 1) * (L + 1) := by change w ≤ B * (L + 1) at hw; nlinarith
  calc
    _ ≤ 50 * (A * (n*r)) * ((Nat.clog 2 A + 1) * (L+1)) ^ 2 * ((B+1) * (L+1)) := by gcongr
    _ = _ := by dsimp [L]; ring

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchFormatCircuit

/-!
# A fixed-width Boolean expression for the local field checks

The bounds on the variable set, the state set and the number of layers may be supplied
as fixed words shared by all records. The validity expression is linear in the word width.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin

/-- Word operands used by a local field check, including the fixed bounds. -/
inductive FormatWord
  | parent | layer | split | left | right | position | variables | states | layers | zero
  deriving DecidableEq

instance : Fintype FormatWord := Fintype.ofList
  [.parent, .layer, .split, .left, .right, .position, .variables, .states, .layers, .zero]
  (by intro a; cases a <;> simp)

/-- Two single bits (the production tag and terminal bit) and fixed-width word operands. -/
abbrev FormatPin (w : ℕ) := Bool ⊕ (FormatWord × Fin w)

/-- Read one high-bit-first word. -/
def formatWord {w : ℕ} (z : FormatPin w → Bool) (f : FormatWord) : ℕ :=
  value (fun k => z (.inr (f, k)))

/-- Interpret the eight guessed fields of a local record. -/
def fieldsFromPins {w : ℕ} (z : FormatPin w → Bool) : Fields :=
  ⟨z (.inl false), formatWord z .parent, formatWord z .layer, formatWord z .split,
    formatWord z .left, formatWord z .right, formatWord z .position, z (.inl true)⟩

private def leWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  leExpr (fun i => .inr (a, i)) (fun i => .inr (b, i))

private def ltWord (w : ℕ) (a b : FormatWord) : Expr (FormatPin w) :=
  .not (leWord w b a)

/-- Boolean expression checking precisely the canonical range and unused-field constraints
of `unpack` for a single record. -/
def formatExpr (w : ℕ) : Expr (FormatPin w) :=
  let bin := (ltWord w .layer .layers).and ((ltWord w .split .layer).and
    ((ltWord w .left .states).and ((ltWord w .right .states).and
    ((leWord w .position .zero).and (.not (.input (.inl true)))))))
  let leaf := (ltWord w .position .variables).and ((leWord w .layer .zero).and
    ((leWord w .split .zero).and ((leWord w .left .zero).and (leWord w .right .zero))))
  (ltWord w .parent .states).and (mux (.input (.inl false)) bin leaf)

/-- Exact size of the per-row range and canonical-padding test. -/
theorem formatExpr_size (w : ℕ) : (formatExpr w).size ≤ 165*w + 40 := by
  simp [formatExpr, leWord, ltWord, mux, StatementCircuit.Expr.size, leExpr_size]
  omega

/-- The local bit test accepts precisely when the decoded row is a canonical in-range record. -/
theorem formatExpr_eval {w : ℕ} (z : FormatPin w → Bool) (hzero : formatWord z .zero = 0) :
    (formatExpr w).eval z = true ↔
      ∃ t, unpack (formatWord z .variables) (formatWord z .states) (formatWord z .layers)
        (fieldsFromPins z) = some t := by
  have cmp (a b : FormatWord) : (leWord w a b).eval z = decide (formatWord z a ≤ formatWord z b) :=
    leExpr_eval _ _ _
  rw [← Option.isSome_iff_exists]
  simp only [formatExpr, ltWord, mux_eval, StatementCircuit.Expr.eval, cmp, fieldsFromPins]
  cases z (.inl false) <;> cases z (.inl true) <;>
    simp [hzero, unpack, apply_dite]

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchExprSubstitution

/-! # Connecting fixed-width Boolean expressions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchSort

open VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin

variable {ι κ : Type*} {w : ℕ}

/-- Replace each input pin by a supplied Boolean expression. -/
def plugExpr (f : ι → Expr κ) : Expr ι → Expr κ
  | .input i => f i
  | .const b => .const b
  | .not e => .not (plugExpr f e)
  | .and e g => .and (plugExpr f e) (plugExpr f g)
  | .or e g => .or (plugExpr f e) (plugExpr f g)

/-- The interpreted plugged expression is the original expression on the computed inputs. -/
theorem plugExpr_eval (f : ι → Expr κ) (e : Expr ι) (x : κ → Bool) :
    (plugExpr f e).eval x = e.eval (fun i => (f i).eval x) := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.eval]

/-- Replacing input pins by expressions of size at most `D` multiplies total size by at
most `D`, even if every occurrence is copied. -/
theorem plugExpr_size (f : ι → Expr κ) (e : Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (hf : ∀ i, (f i).size ≤ D) : (plugExpr f e).size ≤ e.size * D := by
  induction e <;> simp_all [plugExpr, StatementCircuit.Expr.size, Nat.add_mul] <;> omega

/-- Compare the values of two computed words. -/
def wordLE (a b : Fin w → Expr ι) : Expr ι :=
  plugExpr (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k))

/-- Comparison tests the mathematical order on the unsigned values. -/
theorem wordLE_eval (a b : Fin w → Expr ι) (x : ι → Bool) :
    (wordLE a b).eval x = decide (wordValue x a ≤ wordValue x b) := by
  rw [wordLE, plugExpr_eval, leExpr_eval]
  rfl

/-- Explicit cost of comparing two computed words with a common per-bit expression bound. -/
theorem wordLE_size (a b : Fin w → Expr ι) {D : ℕ} (hd : 1 ≤ D)
    (ha : ∀ k, (a k).size ≤ D) (hb : ∀ k, (b k).size ≤ D) :
    (wordLE a b).size ≤ (15*w+1)*D := by
  simpa only [wordLE, leExpr_size] using
    plugExpr_size (Sum.elim a b) (leExpr (fun k => Sum.inl k) (fun k => Sum.inr k)) hd
      (fun i => Sum.recOn i ha hb)

end ParseBatchSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordsCheck

/-!
# The child requests and local tests of a preorder block

A verifier checks one interval per row. Its one root read and two reads per production can
all be issued simultaneously: no returned value is used to choose the address of another
read. The payload of a read consists only of the layer and grammar state.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP

variable {V H : Type*} {n : ℕ}

/-- One addressed layer/state check. A missing table row causes rejection. -/
structure ChildRequest (H : Type*) where
  /-- Row index inside this tree's block. -/
  address : ℕ
  /-- Required layer (number of leaves minus one). -/
  layer : ℕ
  /-- Required grammar state. -/
  parent : H

/-- A production at `u` emits its two child reads. A terminal emits none. -/
def childRequests (u : ℕ) : GrammarLabel V H n → List (ChildRequest H)
  | .inl _ => []
  | .inr ⟨d, _, b, i, j⟩ => [⟨u + 1, b.val, i⟩, ⟨u + 2*(b.val+1), d.val-1-b.val, j⟩]

/-- Reads for a consecutive block of records, beginning at the specified address. -/
def requestsFrom (u : ℕ) : List (GrammarLabel V H n) → List (ChildRequest H)
  | [] => []
  | r :: rs => childRequests u r ++ requestsFrom (u+1) rs

/-- The full batch contains the root read followed by the reads for each production. -/
def allRequests (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : List (ChildRequest H) :=
  ⟨0, d.val, h⟩ :: requestsFrom 0 rs

/-- Check the returned layer and state, rejecting an out-of-range address. -/
def readOK [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) : Bool :=
  match table[q.address]? with
  | none => false
  | some r => decide (depth r = q.layer ∧ state r = q.parent)

/-- Read acceptance is precisely the root-at-address predicate. -/
theorem readOK_iff [DecidableEq H] (table : List (GrammarLabel V H n)) (q : ChildRequest H) :
    readOK table q = true ↔ RootAt table q.address q.layer q.parent := by
  unfold readOK RootAt
  cases table[q.address]? <;> simp

/-- An internal-node interval must stay inside the block. The same inequality checks
that a terminal's own address is present. -/
def boundsFrom (size u : ℕ) : List (GrammarLabel V H n) → Bool
  | [] => true
  | r :: rs => decide (u + 2*depth r < size) && boundsFrom size (u+1) rs

/-- The range and padding tests on the raw fields occur in `unpack`; on typed labels
only the length, interval checks and returned child labels remain. -/
def check [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) : Bool :=
  decide (rs.length = 2*d.val+1) && boundsFrom rs.length 0 rs &&
    (allRequests d h rs).all (readOK rs)

private theorem rowCheck_iff [DecidableEq H] (table : List (GrammarLabel V H n))
    (u : ℕ) (r : GrammarLabel V H n) :
    (u + 2*depth r < table.length ∧ (childRequests u r).all (readOK table) = true) ↔
      Local table u r := by
  rcases r with v | ⟨d, h, b, i, j⟩ <;>
    simp [childRequests, Local, readOK_iff]

private theorem scan_iff [DecidableEq H] (table xs : List (GrammarLabel V H n)) (u : ℕ) :
    (boundsFrom table.length u xs = true ∧ (requestsFrom u xs).all (readOK table) = true) ↔
      ∀ k r, xs[k]? = some r → Local table (u+k) r := by
  induction xs generalizing u with
  | nil => simp [boundsFrom, requestsFrom]
  | cons a xs ih =>
    simp only [boundsFrom, requestsFrom, List.all_append, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hsize, hrest⟩, hread, htail⟩ k r hr
      cases k with
      | zero =>
        have : a = r := Option.some.inj hr
        subst r
        simpa only [Nat.add_zero] using (rowCheck_iff table u a).mp ⟨hsize, hread⟩
      | succ k =>
        have hl := (ih (u+1)).mp ⟨hrest, htail⟩ k r hr
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hl
    · intro hall
      have root := (rowCheck_iff table u a).mpr (by simpa using hall 0 a rfl)
      have tail := (ih (u+1)).mpr fun k r hr => by
        simpa only [Nat.add_right_comm u 1 k, Nat.add_assoc] using hall (k+1) r hr
      exact ⟨⟨root.1, tail.1⟩, root.2, tail.2⟩

/-- The executable simultaneous verifier recognizes exactly the valid preorder blocks. -/
theorem check_iff_valid [DecidableEq H] (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    check d h rs = true ↔ Valid d h rs := by
  simp only [check, allRequests, List.all_cons, Bool.and_eq_true, decide_eq_true_eq, readOK_iff,
    Valid]
  have hi := scan_iff rs rs 0
  simp only [Nat.zero_add] at hi
  exact ⟨fun ⟨⟨hlen, hbounds⟩, hroot, hreads⟩ =>
    ⟨hlen, hroot, hi.mp ⟨hbounds, hreads⟩⟩, fun ⟨hlen, hroot, hvalid⟩ =>
    ⟨⟨hlen, (hi.mpr hvalid).1⟩, hroot, (hi.mpr hvalid).2⟩⟩

/-- Every production emits exactly two child addresses, and hence the whole batch has
at most two reads per input record. -/
theorem requestsFrom_length_le (u : ℕ) (rs : List (GrammarLabel V H n)) :
    (requestsFrom u rs).length ≤ 2*rs.length := by
  induction rs generalizing u with
  | nil => simp [requestsFrom]
  | cons r rs ih =>
    have h := ih (u+1)
    rcases r with t | ⟨d, h, b, i, j⟩ <;> simp [requestsFrom, childRequests] <;> omega

/-- The root and all child reads together use at most `1+2r` requests on an `r`-row block. -/
theorem allRequests_length_le (d : Fin n) (h : H) (rs : List (GrammarLabel V H n)) :
    (allRequests d h rs).length ≤ 1 + 2*rs.length := by
  have := requestsFrom_length_le 0 rs
  simp only [allRequests, List.length_cons]
  omega

/-- All computed child addresses fit below `4n` when the current row is within a
`2n-1`-row block. This also bounds addresses from malformed guesses prior to lookup. -/
theorem child_address_lt (r : GrammarLabel V H n) {u : ℕ} (hu : u < 2*n-1)
    {q : ChildRequest H} (hq : q ∈ childRequests u r) : q.address < 4*n := by
  rcases r with t | ⟨d, h, b, i, j⟩
  · simp [childRequests] at hq
  · simp only [childRequests, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> dsimp <;> have := d.isLt <;> have := b.isLt <;> omega

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchVerifierLeavesSort

/-!
# Multiset comparison of two fixed-width bit arrays

The two Batcher sorts preserve multiplicities. A linear scan tests equality of
every output bit. All gates are deterministic, including the treatment of ties.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatchLeaves

open VPVNP VPVNP.VerifierNetwork BorderVNP.ParseBatchSort
open BinPackingGames.Foundations.Complexity.CookLevin
open scoped Classical

variable {τ : Type*} [Fintype τ]

private def different (i : τ) : Expr (τ ⊕ τ) :=
  .or (.and (.input (.inl i)) (.not (.input (.inr i))))
    (.and (.not (.input (.inl i))) (.input (.inr i)))

private noncomputable def same : Expr (τ ⊕ τ) :=
  .not (StatementCircuit.Expr.disjoin (Finset.univ.toList.map different))

private theorem same_eval (z : τ ⊕ τ → Bool) :
    same.eval z = true ↔ ∀ i, z (.inl i) = z (.inr i) := by
  have hd (i : τ) : (different i).eval z = true ↔ z (.inl i) ≠ z (.inr i) := by
    cases hl : z (.inl i) <;> cases hr : z (.inr i) <;> simp [different, StatementCircuit.Expr.eval, hl, hr]
  simp only [same, StatementCircuit.Expr.eval, Bool.not_eq_true']
  rw [Bool.eq_false_iff]
  change (¬ _ = true) ↔ _
  simp only [StatementCircuit.Expr.eval_disjoin_true]
  simp [hd]

private theorem same_size : (same (τ := τ)).size ≤ 10 * Fintype.card τ + 2 := by
  have hd := StatementCircuit.Expr.size_disjoin_le (Finset.univ.toList.map (different (τ := τ))) 9
    (by rintro _ hx; obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx; exact (show 9 ≤ 9 from le_rfl))
  simp only [same, StatementCircuit.Expr.size]
  simp at hd
  omega

variable {b w : ℕ}

/-- Input wires of the two arrays, each padded to a power-of-two row count. -/
abbrev SortInputs (b w : ℕ) := Pins b w ⊕ Pins b w

private noncomputable def sortLeft (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inl)

private noncomputable def sortRight (b w : ℕ) : Frame (SortInputs b w) (Pins b w) :=
  phases b le_rfl (Frame.initial Sum.inr)

/-- Concrete Boolean network comparing the multisets of two word arrays. -/
noncomputable def compareFrame (b w : ℕ) : Frame (SortInputs b w) Unit :=
  (Crossing.parallelFrame (sortLeft b w) (sortRight b w)).step fun _ => same

private theorem sort_eq_iff (a c : Fin (2^b) → ℕ) :
    RAMSort.sort b true a = RAMSort.sort b true c ↔ (List.ofFn a).Perm (List.ofFn c) := by
  have ha := RAMSort.sort_perm b true a
  have hc := RAMSort.sort_perm b true c
  constructor
  · intro e
    rw [← e] at hc
    exact ha.symm.trans hc
  · intro e
    apply List.ofFn_injective
    apply ((ha.trans e).trans hc.symm).eq_of_pairwise' (r := (· ≤ ·))
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le
    · exact List.pairwise_ofFn.mpr fun _ _ hij => RAMSort.sort_monotone _ _ hij.le

/-- The frame accepts precisely equal multisets of the actual fixed-width words. -/
theorem compareFrame_eval (z : SortInputs b w → Bool) :
    (compareFrame b w).eval z () = true ↔
      (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inl (i,j)))).Perm
        (List.ofFn fun i : Fin (2^b) => value (fun j : Fin w => z (.inr (i,j)))) := by
  rw [compareFrame, Frame.step_eval, same_eval]
  simp only [Crossing.parallelFrame_eval_inl, Crossing.parallelFrame_eval_inr]
  have ha := phases_correct (Frame.initial (Sum.inl : Pins b w → SortInputs b w)) z
  have hc := phases_correct (Frame.initial (Sum.inr : Pins b w → SortInputs b w)) z
  simp only [Frame.initial_eval] at ha hc
  rw [← sort_eq_iff, ← ha, ← hc]
  constructor
  · intro h
    funext i
    exact congrArg value (funext fun j => h (i,j))
  · intro h i
    exact congrFun (value_injective w (congrFun h i.1)) i.2

/-- Two quadratic-depth sorting networks and a single linear scan suffice. -/
theorem compareFrame_size (b w : ℕ) : (compareFrame b w).size ≤
    2 * (b^2 * (2^b * (24*w+1))) + 10 * (2^b * w) + 2 := by
  have h₁ := phases_size b le_rfl (Frame.initial (Sum.inl : Pins b w → SortInputs b w))
  have h₂ := phases_size b le_rfl (Frame.initial (Sum.inr : Pins b w → SortInputs b w))
  have h₃ := Frame.step_size_le (Crossing.parallelFrame (sortLeft b w) (sortRight b w))
    (fun _ : Unit => same) (10 * Fintype.card (Pins b w) + 2) (fun _ => same_size)
  simp only [Crossing.parallelFrame_size, Fintype.card_unit, one_mul, Pins, Fintype.card_prod, Fintype.card_fin] at h₃
  simp only [Frame.initial_size, zero_add] at h₁ h₂
  change (sortLeft b w).size ≤ _ at h₁
  change (sortRight b w).size ≤ _ at h₂
  change (compareFrame b w).size ≤ _ at h₃
  omega

end ParseBatchLeaves

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchRecordsQuery

/-! # Comparing padded query records and counting each ordered parse once -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseRecords

open VPVNP VPVNP.ParseGrammar

variable {V H : Type*} {n m : ℕ}

/-- The list of records emits one key per slot, with a single dummy key for every
internal node. -/
def keys (rs : List (GrammarLabel V H n)) : Multiset (Option V) :=
  (rs.map terminal : List (Option V))

/-- The preorder encoding produces exactly one dummy for each internal node and the
multiset of the actual terminal variables with all repetitions. -/
theorem keys_encode (d : Fin n) (h : H) (p : OrderedParse V H d.val) :
    keys (encode d h p) =
      Multiset.replicate d.val none + (p.leaves : Multiset V).map some := by
  induction d using (measure (fun d : Fin n => d.val)).wf.induction generalizing h with
  | h d ih =>
    obtain ⟨k, hk⟩ := d
    cases k with
    | zero => cases p; rw [encode]; rfl
    | succ k =>
      cases p with
      | node b i j l r =>
        let d : Fin n := ⟨k+1,hk⟩
        let L := encode (leftDegree d b) i l
        let R := encode (rightDegree d b) j r
        rw [encode]
        simp only [keys, List.map_cons, List.map_append, terminal, OrderedParse.leaves]
        change none ::ₘ (keys L + keys R) =
          Multiset.replicate (k+1) none + ((l.leaves : Multiset V) + r.leaves).map some
        have hl := ih _ (leftDegree_lt d b) i l
        have hr := ih _ (rightDegree_lt d b) j r
        change keys L = Multiset.replicate b.val none + _ at hl
        change keys R = Multiset.replicate (k-b.val) none + _ at hr
        have split : b.val + (k-b.val) = k := by have := b.isLt; omega
        have hrep : Multiset.replicate k (none : Option V) =
            Multiset.replicate b.val none + Multiset.replicate (k-b.val) none :=
          (congrArg (fun z => Multiset.replicate z none) split.symm).trans
            (Multiset.replicate_add ..)
        rw [hl, hr, Multiset.replicate_succ, Multiset.cons_add, Multiset.map_add, hrep]
        congr 1
        ac_rfl

/-- Padded comparison against the requested variables. Both sides contain one key for
each of the `2m−1` slots when the query has the prescribed degree. -/
def Matches (d : Fin n) (q : Fin m → V) (rs : List (GrammarLabel V H n)) : Prop :=
  keys rs = Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some

/-- The comparison can be implemented by sorting both key blocks and testing equality. -/
theorem matches_iff_sorted [LinearOrder (Option V)] (d : Fin n) (q : Fin m → V)
    (rs : List (GrammarLabel V H n)) :
    Matches d q rs ↔ (keys rs).sort (· ≤ ·) =
      (Multiset.replicate d.val none + (List.ofFn q : Multiset V).map some).sort (· ≤ ·) := by
  constructor
  · exact congrArg (fun s : Multiset (Option V) => s.sort (· ≤ ·))
  · intro he
    have := congrArg (fun xs : List (Option V) => (xs : Multiset (Option V))) he
    simpa only [Matches, Multiset.sort_eq] using this

/-- For an encoded tree the padded-key comparison is exactly the leaf assignment
condition of the coefficient query. -/
theorem matches_encode_iff (d : Fin n) (h : H) (p : OrderedParse V H d.val) (q : Fin m → V) :
    Matches d q (encode d h p) ↔ Nonempty (LeafBijection p.leaves q) := by
  rw [Matches, keys_encode, add_right_inj, LeafBijection.nonempty_iff]
  exact (Multiset.map_injective (Option.some_injective _)).eq_iff

/-- Ordered parse choices for a paired variable query are in bijection with the accepted
preorder blocks. Equality of variables includes the queried position, making the assignment
of the leaves to positions unique. -/
noncomputable def queryEquiv (d : Fin n) (h : H) (x : Fin m → Bool) :
    ParseChoice H d x ≃ {rs : List (GrammarLabel (Fin m × Bool) H n) //
      Valid d h rs ∧ Matches d (fun i => (i, x i)) rs} := by
  classical
  let f := fun a : ParseChoice H d x =>
    (⟨encode d h a.1, encode_valid d h a.1,
      (matches_encode_iff ..).mpr ⟨a.2⟩⟩ :
      {rs : List (GrammarLabel (Fin m × Bool) H n) //
        Valid d h rs ∧ Matches d (fun i => (i, x i)) rs})
  apply Equiv.ofBijective f
  constructor
  · rintro ⟨p, bp⟩ ⟨q, bq⟩ he
    have hpq := encode_injective d h (congrArg Subtype.val he)
    change p = q at hpq
    subst q
    have := LeafBijection.subsingleton_of_injective p.leaves (q := fun i => (i, x i))
      fun _ _ he => congrArg Prod.fst he
    rw [Subsingleton.elim bp bq]
  · rintro ⟨rs, hvalid, hmatch⟩
    obtain ⟨p, rfl, _⟩ := existsUnique_encode_of_valid hvalid
    obtain ⟨b⟩ := (matches_encode_iff ..).mp hmatch
    exact ⟨⟨p, b⟩, rfl⟩

/-- The bijection sends each counted parse to its actual preorder records. -/
theorem queryEquiv_apply (d : Fin n) (h : H) (x : Fin m → Bool) (p : ParseChoice H d x) :
    (queryEquiv d h x p).val = encode d h p.1 := rfl

end ParseRecords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ParseBatchWeights

/-! # Binary parameter factors for a batch of coefficient queries

In Lemma 2.3 each parameter has one unary factor per count bit for the entire
batch. Sorting and checking the records must preserve the multiplicities in the
sum below. No parameter value is copied once per occurrence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseBatch

open MvPolynomial VPVNP VPVNP.ParseGrammar
open scoped Classical

/-- The contribution of the low `w` bits of a natural number to its binary value. -/
private theorem low_sum (a w : ℕ) :
    (∑ j ∈ Finset.range w, if a.testBit j then 2 ^ j else 0) = a % 2^w := by
  induction w with
  | zero => simp [Nat.mod_one]
  | succ w ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    have expand := Nat.mod_add_div (a % (2^w * 2)) (2^w)
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _), Nat.mod_mul_right_div_self] at expand
    have bound := Nat.mod_lt (a / 2^w) (by decide : 0 < 2)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases he : a / 2^w % 2 = 1
    · simpa [he] using expand
    · have hz : a / 2^w % 2 = 0 := by omega
      simpa [hz] using expand

/-- The product of unary weights for a fixed parameter reads exactly its count. -/
theorem prod_unary {R : Type*} [CommMonoid R] (z : R) {w a : ℕ} (ha : a < 2 ^ w) :
    (∏ j : Fin w, if a.testBit j.val then z ^ (2 ^ j.val) else 1) = z ^ a := by
  rw [Fin.prod_univ_eq_prod_range (fun j => if a.testBit j then z ^ (2^j) else 1)]
  convert (Finset.prod_pow_eq_pow_sum (Finset.range w)
    (fun j => if a.testBit j then 2^j else 0) z) using 1
  · apply Finset.prod_congr rfl
    intro j _
    split <;> simp
  · rw [low_sum, Nat.mod_eq_of_lt ha]

variable {H : Type*} [Fintype H] {m n r : ℕ}

/-- Histogram of the parameter uses in the whole ordered batch. -/
noncomputable def counts (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) : GrammarLabel (Fin m × Bool) H n →₀ ℕ :=
  ∑ i, histogram d h (p i).1

/-- No count exceeds the total number of parse nodes in the batch. -/
theorem count_le (d : Fin n) (h : H) (x : Fin r → Fin m → Bool)
    (p : ∀ i, ParseChoice H d (x i)) (j : GrammarLabel (Fin m × Bool) H n) :
    counts d h x p j ≤ r * (2*d.val + 1) := by
  classical
  rw [counts, Finsupp.finsetSum_apply]
  calc
    _ ≤ ∑ _ : Fin r, (2*d.val + 1) := by
      apply Finset.sum_le_sum
      intro i _
      rw [← histogram_sum d h (p i).1]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
    _ = _ := by simp

/-- Multiplying full-batch query polynomials and expanding gives one monomial for each
ordered tuple of valid parses, with its original multiplicity. -/
theorem product_eq_sum (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), monomial (counts d h x p) (1 : ℤ) := by
  classical
  simp only [labelQuery_eq_sum_histogram, Fintype.prod_sum, counts, monomial_sum_one]

/-- Lemma 2.3's parameter weights: each pair of a parameter and count bit appears at a
single fixed position, irrespective of how many occurrences chose that parameter. -/
theorem product_eq_binary_weights (d : Fin n) (h : H) (x : Fin r → Fin m → Bool) :
    let w := Nat.clog 2 (r * (2*d.val + 1) + 1)
    (∏ i, labelQuery d h (x i)) =
      ∑ p : ∀ i, ParseChoice H d (x i), ∏ j : GrammarLabel (Fin m × Bool) H n, ∏ b : Fin w,
        if (counts d h x p j).testBit b.val then
          (X j : MvPolynomial _ ℤ) ^ (2 ^ b.val) else 1 := by
  classical
  dsimp only
  rw [product_eq_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [monic_monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  refine Finset.prod_congr rfl fun j _ => (prod_unary _ ?_).symm
  exact (Nat.lt_succ_of_le (count_le d h x p j)).trans_le (Nat.le_pow_clog (by decide) _)

end ParseBatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchSpecializationHeight

/-!
# Size of the coefficient matrix in characteristic-zero specialization

For Lemma 9.1 the number of columns may be enormous. The number of parameter
monomials and the coefficient height of each substituted monomial control the
maximal minor, independently of the number of columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace BranchSpecialization

open MvPolynomial

variable {σ ι : Type*}

/-- Sum of the absolute values of all integer coefficients. -/
noncomputable def coefficientNorm (p : MvPolynomial σ ℤ) : ℕ :=
  ∑ a ∈ p.support, (p.coeff a).natAbs

/-- Compatibility with the integer coefficient sum in the universal parse table. -/
theorem intCast_coefficientNorm (p : MvPolynomial σ ℤ) :
    (coefficientNorm p : ℤ) = ∑ a ∈ p.support, |p.coeff a| := by
  simp [coefficientNorm]

private theorem partial_norm_le (s : Finset (σ →₀ ℕ)) (p : MvPolynomial σ ℤ) :
    ∑ a ∈ s, (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  calc
    _ = ∑ a ∈ s ∩ p.support, (p.coeff a).natAbs := by
      symm
      apply Finset.sum_subset (Finset.inter_subset_left)
      intro a ha hn
      have h : a ∉ p.support := fun hs => hn (Finset.mem_inter.mpr ⟨ha, hs⟩)
      simp [notMem_support_iff.mp h]
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.inter_subset_right)

/-- Each coefficient is bounded by the coefficient norm, including exponents
outside the support. -/
theorem natAbs_coeff_le_norm (p : MvPolynomial σ ℤ) (a : σ →₀ ℕ) :
    (p.coeff a).natAbs ≤ coefficientNorm p := by
  classical
  simpa only [Finset.sum_singleton] using partial_norm_le {a} p

private theorem norm_sum_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, coefficientNorm (f i) := by
  let t := (∑ i ∈ s, f i).support
  calc
    coefficientNorm (∑ i ∈ s, f i) = ∑ a ∈ t, (∑ i ∈ s, (f i).coeff a).natAbs := by
      simp only [coefficientNorm, t, coeff_sum]
    _ ≤ ∑ a ∈ t, ∑ i ∈ s, ((f i).coeff a).natAbs :=
      Finset.sum_le_sum fun _ _ => Int.natAbs_sum_le _ _
    _ = ∑ i ∈ s, ∑ a ∈ t, ((f i).coeff a).natAbs := Finset.sum_comm
    _ ≤ _ := Finset.sum_le_sum fun _ _ => partial_norm_le _ _

private theorem norm_monomial (a : σ →₀ ℕ) (z : ℤ) :
    coefficientNorm (monomial a z) = z.natAbs := by
  classical
  by_cases h : z = 0 <;> simp [coefficientNorm, support_monomial, coeff_monomial, h]

/-- Submultiplicativity of the integral coefficient norm. Each pair of source
monomials contributes at most its product of absolute coefficients. -/
theorem coefficientNorm_mul_le (p q : MvPolynomial σ ℤ) :
    coefficientNorm (p * q) ≤ coefficientNorm p * coefficientNorm q := by
  classical
  have hex : p * q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a + b) (p.coeff a * q.coeff b) := by
    conv_lhs => rw [p.as_sum, q.as_sum]
    simp only [Finset.sum_mul, Finset.mul_sum, monomial_mul_monomial]
    exact Finset.sum_comm
  rw [hex]
  calc
    _ ≤ _ := norm_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support,
        coefficientNorm (monomial (a + b) (p.coeff a * q.coeff b)) :=
      Finset.sum_le_sum fun _ _ => norm_sum_le _ _
    _ = _ := by
      simp only [norm_monomial, Int.natAbs_mul]
      simp only [coefficientNorm, Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_comm

private theorem norm_one : coefficientNorm (1 : MvPolynomial σ ℤ) = 1 :=
  norm_monomial (0 : σ →₀ ℕ) 1

private theorem norm_pow_le (p : MvPolynomial σ ℤ) (e : ℕ) :
    coefficientNorm (p ^ e) ≤ coefficientNorm p ^ e := by
  induction e with
  | zero => simp [norm_one]
  | succ e ih =>
    rw [pow_succ, pow_succ]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

private theorem norm_prod_le {α : Type*} (s : Finset α) (f : α → MvPolynomial σ ℤ) :
    coefficientNorm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, coefficientNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [norm_one]
  | insert i s hi ih =>
    simp only [Finset.prod_insert hi]
    exact (coefficientNorm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- An entry of the substitution matrix needs at most the degree bound times
the number of bits bounding the coefficient norm of a coordinate. -/
theorem relationMatrix_entry_bound (Y : ι → MvPolynomial σ ℤ) (d D b : ℕ)
    (hY : ∀ i, coefficientNorm (Y i) ≤ 2 ^ b)
    (a : BoundedMonomial σ (d * D)) (u : BoundedMonomial ι D) :
    ((relationMatrix Y d D) a u).natAbs ≤ 2 ^ (b * D) := by
  calc
    _ ≤ _ := natAbs_coeff_le_norm _ _
    _ ≤ _ := norm_prod_le u.val.support _
    _ ≤ ∏ i ∈ u.val.support, (2 ^ b) ^ u.val i :=
      Finset.prod_le_prod fun i _ =>
        (norm_pow_le _ _).trans (Nat.pow_le_pow_left (hY i) _)
    _ = 2 ^ (b * u.val.degree) := by
      rw [pow_mul, Finsupp.degree_apply, Finset.prod_pow_eq_pow_sum]
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left b u.property)

/-- Exact count by grouping exponent vectors by total degree and applying
stars and bars in each degree. -/
theorem card_boundedMonomial (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) = (D + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let deg (a : BoundedMonomial σ D) : Fin (D + 1) := ⟨a.val.degree, Nat.lt_succ_of_le a.property⟩
  have fiber (i : Fin (D + 1)) :
      Fintype.card {a : BoundedMonomial σ D // deg a = i} =
        (Fintype.card σ).multichoose i.val := by
    let eqv : {a : BoundedMonomial σ D // deg a = i} ≃
        ((Finset.univ : Finset σ).finsuppAntidiag i.val) :=
      { toFun := fun a => ⟨a.val.val, Finset.mem_finsuppAntidiag.mpr
          ⟨(Finsupp.degree_eq_sum _).symm.trans (congrArg Fin.val a.property), Finset.subset_univ _⟩⟩
        invFun := fun a => by
          have hd : a.val.degree = i.val :=
            (Finsupp.degree_eq_sum _).trans (Finset.mem_finsuppAntidiag.mp a.property).1
          exact ⟨⟨a.val, hd.le.trans (Nat.le_of_lt_succ i.isLt)⟩, Fin.ext hd⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_multichoose, Finset.card_univ]
      using Fintype.card_congr eqv
  calc
    _ = ∑ i, Fintype.card {a : BoundedMonomial σ D // deg a = i} := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv deg).symm
    _ = ∑ i : Fin (D + 1), (Fintype.card σ).multichoose i.val :=
      Finset.sum_congr rfl fun i _ => fiber i
    _ = _ := by rw [Fin.sum_univ_eq_sum_range ((Fintype.card σ).multichoose), Nat.sum_range_multichoose]

/-- The row index injects into the box of exponents in `0,…,D`. -/
theorem card_boundedMonomial_le (σ : Type*) [Fintype σ] (D : ℕ) :
    Fintype.card (BoundedMonomial σ D) ≤ (D + 1) ^ Fintype.card σ := by
  classical
  let f (a : BoundedMonomial σ D) (i : σ) : Fin (D + 1) :=
    ⟨a.val i, Nat.lt_succ_of_le ((Finsupp.le_degree i a.val).trans a.property)⟩
  have hf : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext i
    exact congrArg Fin.val (congrFun hab i)
  simpa only [Fintype.card_fun, Fintype.card_fin] using Fintype.card_le_of_injective f hf

/-- A single-exponential bound for the number of rows, with an explicit binary
exponent. The target coordinate count does not enter this estimate. -/
theorem relationMatrix_row_bound (σ : Type*) [Fintype σ] (d D : ℕ) :
    Fintype.card (BoundedMonomial σ (d * D)) ≤
      2 ^ (Nat.clog 2 (d * D + 1) * Fintype.card σ) := by
  rw [pow_mul]
  exact (card_boundedMonomial_le _ _).trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _)

end BranchSpecialization

end BorderVNP
end Computability
end OAI

end
