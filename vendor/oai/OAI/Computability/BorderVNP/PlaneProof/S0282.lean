module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0268
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0016
public import OAI.Computability.BorderVNP.PlaneProof.S0164
public import OAI.Computability.BorderVNP.PlaneProof.S0222
public import OAI.Computability.BorderVNP.PlaneProof.S0267
public import OAI.Computability.BorderVNP.PlaneProof.S0187
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0242
public import OAI.Computability.BorderVNP.PlaneProof.S0246
public import OAI.Computability.BorderVNP.PlaneProof.S0181

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedDenseValue

/-! # The same private program models a densely saved site

The dense input vector and the original vector agree at every physical
ordinal. Consequently the stored site program, including its private
choices and weights, realizes the reindexed table on all input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening DirectoryCircuit

variable {D M np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (rows : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : N.Site)

private noncomputable abbrev dense := Names.denseLayout N rows
private noncomputable abbrev savedID := CutCircuit.denseRows N rows

/-- Each stored wire lane keeps its numerical ordinal in the full local input. -/
theorem dense_wireOrdinal (z : Incident N v) (k : Fin (N.width z.val)) :
    sourceOrder (dense N rows) (savedID N rows) portID v
      (.inl ⟨denseIncident N rows v z, Fin.cast (dense_width N rows z.val).symm k⟩) =
    Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inl ⟨z,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,wireOrdinal,wireOrdinal,dense_wireStart]
  rfl

/-- Every lane of an exterior argument keeps its original full-input ordinal. -/
theorem dense_portOrdinal (u : Attached N v) (k : Fin (bits u.val)) :
    sourceOrder (dense N rows) (savedID N rows) portID v (.inr ⟨u,k⟩) =
      Fin.cast (dense_incoming N rows v).symm (sourceOrder N rows portID v (.inr ⟨u,k⟩)) := by
  apply Fin.ext
  rw [Fin.val_cast,portOrdinal,portOrdinal,dense_portStart]

/-- Reading a vector packed from the saved layout gives the old site's live words at every address. -/
theorem dense_inputWords
    (z : ∀ c : Incident (dense N rows) v, Fin ((dense N rows).width c.val) → Bool)
    (x : ∀ u : Attached N v, Fin (bits u.val) → Bool) (k : Fin (incoming N v)) :
    inputWords (dense N rows) (savedID N rows) portID v z x (Fin.cast (dense_incoming N rows v).symm k) =
      inputWords N rows portID v
        (liveWords N (Names.denseRank N rows).toEmbedding (fun i => N.src ((Names.denseRank N rows).symm i)) v z) x k := by
  obtain ⟨t,rfl⟩ := (sourceOrder N rows portID v).surjective k
  rcases t with ⟨c,k⟩ | ⟨u,k⟩
  · rw [←dense_wireOrdinal,inputWords_wire,inputWords_wire]
    rfl
  · rw [←dense_portOrdinal,inputWords_port,inputWords_port]

/-- Dense save reuses the old site's stored private program without modifying its records. -/
theorem Site.Models.densePack {R : Type*} [AddCommMonoid R] (p : Pack D P bits R)
    (rows : p.layout.Edge ↪ Fin M) (portID : P ↪ Fin np) (v : p.layout.Site)
    (s : Site) (hsize : s.incoming = Inherited.incoming p.layout v) (weight : List (Bool × Option ℕ) → R)
    (models : s.Models p.layout rows portID v hsize weight p.table) :
    let saved := DirectoryCircuit.densePack p rows
    s.Models saved.layout (CutCircuit.denseRows p.layout rows) portID v
      (hsize.trans (dense_incoming p.layout rows v).symm) weight saved.table := by
  dsimp only
  intro z x
  have hbits (k : Fin s.incoming) := dense_inputWords p.layout rows portID v z x (Fin.cast hsize k)
  exact (congrArg (s.value weight) (funext hbits)).trans (models _ _)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionSlices

/-! # Exact incidence intervals at a retained site of a wire subdivision

A former source reads hop zero; a destination reads the last hop. When a
subdivided loop returns to its source, the old table's single word comes from
hop zero. Equality relays test all adjacent hops separately. Exterior ports
keep their original attachments. One whole-word interval per nonempty input
binds the old sparse tape to the corresponding new physical lanes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision

open Crossing Placement
open scoped Classical

variable {D m n np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (route : N.WireRoutes) (v : N.Site)
local notation "G" => N.subdivide route

/-- Source-first endpoint choice of the subdivided local table, including self-loops. -/
noncomputable def endpoint (e : Incident N v) : Incident G (.inl v) :=
  if h : N.src e.val = v then ⟨⟨e.val,0⟩,Or.inl (congrArg Sum.inl h)⟩
  else ⟨⟨e.val,Fin.last _⟩,Or.inr (by simp [Network.subdivide,e.property.resolve_left h])⟩

omit [Fintype P] in
/-- The subdivided table always reads a word of exactly the old width. -/
@[simp] theorem endpoint_width (e : Incident N v) : (G).width (endpoint N route v e).val = N.width e.val := by
  unfold endpoint
  split <;> rfl

/-- An exterior port keeps its old name and attaches to the retained source site. -/
def attached (p : Attached N v) : Attached G (.inl v) := ⟨p.val,congrArg Sum.inl p.property⟩

/-- The actual new incident word used by the prior site table. -/
noncomputable def nextRow : Row N v → Row G (.inl v) :=
  Sum.map (endpoint N route v) (attached N route v)

variable (oldID : N.Edge ↪ Fin m) (newID : (N.subdivide route).Edge ↪ Fin n) (portID : P ↪ Fin np)

/-- One physical copy from a chosen endpoint word into its old site-local input slot. -/
noncomputable def slice (r : Row N v) : Slice :=
  ⟨localStart N oldID portID v r,localStart G newID portID (.inl v) (nextRow N route v r),width N v r⟩

/-- The public rows are emitted in source ID order. Empty old words consume no records. -/
noncomputable def cuts : List Slice :=
  ((ordered N oldID portID v).filter fun r => decide (0 < width N v r)).map (slice N route v oldID newID portID)

/-- The location of each old input bit in the newly presented incidence array. -/
noncomputable def nextLane : InputLane N v → InputLane G (.inl v)
  | .inl ⟨e,j⟩ => .inl ⟨endpoint N route v e,Fin.cast (endpoint_width N route v e).symm j⟩
  | .inr ⟨p,j⟩ => .inr ⟨attached N route v p,j⟩

/-- Project the subdivided incidence vector onto the old source-first table input. -/
noncomputable def read : Fin (incoming N v) → Fin (incoming G (.inl v)) :=
  sourceOrder G newID portID (.inl v) ∘ nextLane N route v ∘ (sourceOrder N oldID portID v).symm

private theorem limits (r : Row N v) :
    (slice N route v oldID newID portID r).oldStart+width N v r ≤ incoming N v ∧
    (slice N route v oldID newID portID r).newStart+width N v r ≤ incoming G (.inl v) := by
  cases r with
  | inl e =>
    refine ⟨wireEnd_le N oldID portID v e,?_⟩
    change wireStart G newID portID (.inl v) (endpoint N route v e) + N.width e.val ≤ _
    rw [←endpoint_width N route v e]
    exact wireEnd_le G newID portID (.inl v) (endpoint N route v e)
  | inr p =>
    exact ⟨portEnd_le N oldID portID v p,portEnd_le G newID portID (.inl v) (attached N route v p)⟩

private theorem lane (r : Row N v) (j : Fin (width N v r)) :
    ∃ k : Fin (incoming N v), k.val = (slice N route v oldID newID portID r).oldStart+j.val ∧
      (read N route v oldID newID portID k).val = (slice N route v oldID newID portID r).newStart+j.val := by
  cases r with
  | inl e =>
    refine ⟨sourceOrder N oldID portID v (.inl ⟨e,j⟩),wireOrdinal N oldID portID v e j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact wireOrdinal G newID portID (.inl v) (endpoint N route v e) _
  | inr p =>
    refine ⟨sourceOrder N oldID portID v (.inr ⟨p,j⟩),portOrdinal N oldID portID v p j,?_⟩
    simp only [read,Function.comp_apply,Equiv.symm_apply_apply,nextLane]
    exact portOrdinal G newID portID (.inl v) (attached N route v p) j

private theorem has_cut (r : Row N v) (positive : 0 < width N v r) :
    slice N route v oldID newID portID r ∈ cuts N route v oldID newID portID := by
  apply List.mem_map.mpr ⟨r,?_,rfl⟩
  apply List.mem_filter.mpr
  exact ⟨by simp [ordered],decide_eq_true positive⟩

/-- The sparse whole-word rows cover exactly the canonical reading of every old bit. -/
theorem covers : Covers (incoming N v) (incoming G (.inl v)) (cuts N route v oldID newID portID)
    (read N route v oldID newID portID) := by
  refine { oldFit := ?old, newFit := ?new, agrees := ?agrees, covers := ?covers }
  case old =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).1
  case new =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    exact (limits N route v oldID newID portID r).2
  case agrees =>
    rintro p hp
    obtain ⟨r,_,rfl⟩ := List.mem_map.mp hp
    intro j
    obtain ⟨k,ho,hn⟩ := lane N route v oldID newID portID r j
    exact (congrArg (fun t => (read N route v oldID newID portID t).val) (Fin.ext ho).symm).trans hn
  case covers =>
    intro k
    obtain ⟨a,rfl⟩ := (sourceOrder N oldID portID v).surjective k
    rcases a with ⟨e,j⟩ | ⟨p,j⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inl e) (Nat.zero_lt_of_lt j.isLt),j,
        (wireOrdinal N oldID portID v e j).symm⟩
    · exact ⟨_,has_cut N route v oldID newID portID (.inr p) (Nat.zero_lt_of_lt j.isLt),j,
        (portOrdinal N oldID portID v p j).symm⟩

/-- One record per nonempty old incidence, independent of each represented word's width. -/
theorem cuts_count : (cuts N route v oldID newID portID).length ≤
    Fintype.card (Incident N v)+Fintype.card (Attached N v) := by
  simp only [cuts,List.length_map]
  exact (List.length_filter_le ..).trans_eq (by simp [ordered,Row])

end Packing.Inherited.Subdivision

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerFilter

/-! # Stable filtering of the inherited-layer rectangle at a real site

The static source rectangle enumerates all candidate edge-side and port slots.
Selecting exactly the names incident at a site yields the precise chronological
order used in its installed program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open scoped Classical

variable {D m old np : ℕ} {K : Type*} {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable (edgeID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (v : p.layout.Site)

/-- Reading all live names in ascending rectangular ordinal produces exactly the
ordered local row list, including all zero-width real bands. -/
theorem filtered_names (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) :
    ((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm =
      List.ofFn (fun i => name p edgeID portID v (index p edgeID portID v i)) := by
  let M := Fintype.card (Row old D np)
  let n := Fintype.card (LayerRow p v)
  let ids := fun i : Fin n => order (name p edgeID portID v (index p edgeID portID v i))
  let left := (List.finRange M).filter fun i => keep (order.symm i)
  have mono : StrictMono ids := fun i j h => (index_lt p edgeID portID v i j).2 h
  have mem (i : Fin M) : i ∈ left ↔ i ∈ List.ofFn ids := by
    simp only [left,List.mem_filter,List.mem_finRange,true_and,real,List.mem_ofFn]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨(index p edgeID portID v).symm a,by
        simp only [ids,Equiv.apply_symm_apply,ha]⟩
    · rintro ⟨a,ha⟩
      exact ⟨index p edgeID portID v a,by rw [←ha]; simp [ids]⟩
  have dup : (List.ofFn ids).Nodup := List.nodup_ofFn.mpr mono.injective
  have perm := (List.perm_ext_iff_of_nodup ((List.nodup_finRange _).filter _) dup).mpr mem
  have sortedFin : (List.finRange M).Pairwise (· ≤ ·) :=
    List.ofFn_id M ▸ (monotone_id : Monotone (id : Fin M → Fin M)).sortedLE_ofFn.pairwise
  have eqn : left = List.ofFn ids := perm.eq_of_pairwise' (sortedFin.filter _) mono.monotone.sortedLE_ofFn.pairwise
  change left.map order.symm = _
  rw [eqn,List.map_ofFn]
  simp only [ids,Function.comp_def,Equiv.symm_apply_apply]
  rfl

variable [NeZero D] [Field K] (e : PaidIdentity K D m) {A : Type} [Fintype A]
variable (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A) (binName : A → ℕ)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable {next : ℕ} (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next)

/-- If each surviving physical row decodes its own slice, the dense section reads
exactly the entire layer of the site's private retained program. -/
theorem filtered_cuts (keep : Row old D np → Bool)
    (real : ∀ r, keep r = true ↔ ∃ a, name p edgeID portID v a = r) (read : Row old D np → Slice)
    (correct : ∀ a, read (name p edgeID portID v a) = layerSlice e p bin perm binName positive first q v edgeID nextID portID a) :
    (((List.finRange (Fintype.card (Row old D np))).filter (fun i => keep (order.symm i))).map order.symm).map read =
      orderedCuts p edgeID portID v e bin perm binName positive first q nextID := by
  rw [filtered_names p edgeID portID v keep real,List.map_ofFn]
  simp only [Function.comp_def,correct,orderedCuts]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBirthOperandBounds

/-! # Numerical bounds for the physical operands of fresh crossing sites

The intrinsic program uses the singleton cell at its site before any later
placement. Its bank therefore contains exactly its own work and incidence
words. The expanded tile counts bound both, even for an empty cable.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals
  Shortening.StaticRows Inherited InheritedBank CellAddresses BankSite BankJoint BankCircuit
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
private noncomputable abbrev L := (output e p bin perm positive first q).layout
local notation "G" => L e p bin perm positive first q
local notation "work" => workAt e p bin perm positive first q

/-- The genuine expanded record cap on every tile of the selected crossing. -/
abbrev BirthTileCap {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ) : Prop :=
  ∀ t, localRecords G true (Sum.elim prior (fun _ => 0))
    (Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2))
    (fun v => tile v = t) ≤ M

/-- A common bound on the work and incident wires in every singleton birth bank. -/
noncomputable def birthCapacity (M : ℕ) := (BankCharges.bound e+1)*M

variable {T : Type*} (tile : (L e p bin perm positive first q).Site → T) (prior payload : p.layout.Site → ℕ) (M : ℕ)
    (cap : BirthTileCap e p bin perm positive first q tile prior payload M)

include cap in
/-- Singleton bank addresses remain bounded at the exact start of a zero-width row. -/
theorem birthBank_le (v : (G).Site) :
    guessedSize G id v + siteSize G id v work + suppliedSize G id v ≤ birthCapacity e M := by
  have hw : work v ≤ BankCharges.bound e*M := by
    rcases v with v | ⟨a,z⟩
    · exact Nat.zero_le _
    · exact (Nat.le_add_left _ _).trans (BankCharges.site_le e p bin perm positive first q tile prior payload M cap a z)
  let old : (G).Site → ℕ := Sum.elim prior (fun _ => 0)
  let pay : (G).Site → ℕ := Sum.elim payload (fun z => bankUses e (blocks p.layout bin perm m z.1) (q z.1).val z.2)
  have hi : incoming G v ≤ M :=
    (Nat.le_add_left _ _).trans ((payload_incoming_le G old pay v (fun z => tile z = tile v) rfl).trans (cap (tile v)))
  have hs : siteSize G id v work = work v := by rw [siteSize_eq]; simp [testedWidth]
  rw [hs]
  change guessedSize G id v + suppliedSize G id v ≤ M at hi
  unfold birthCapacity
  rw [Nat.add_mul,Nat.one_mul]
  omega

variable (a : S) {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns) (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation "fields" => raw e p bin perm positive first q a siteID edgeID portID

include cap in
/-- The actual origin or terminal location comes from a finite site offset, its
local zero box number, or a true incident cable at the selected end. -/
theorem birthLocation_le (z : Σ v : TemplateSite e, Location e v) : fields (.inr z) ≤ birthCapacity e M := by
  have bank := birthBank_le e p bin perm positive first q tile prior payload M cap
  rcases z with ⟨v,(_ | _ | b)⟩
  · let u : (G).Site := .inr ⟨a,v⟩
    have h := siteBase_fits G id u siteID work ⟨u,rfl⟩
    exact ((Nat.le_add_right _ _).trans h).trans ((Nat.le_add_right _ _).trans (bank u))
  · exact Nat.zero_le _
  · change (reference e v b).elim 0 _ ≤ _
    cases hr : reference e v b with
    | none => exact Nat.zero_le _
    | some z =>
      let wire : (G).Edge := .inr (.inr ⟨a,z.1⟩)
      let u := incidentSite G wire z.2
      exact (wireBase_le G id u edgeID portID work ⟨u,rfl⟩ (incidentWire G wire z.2)).trans (bank u)

include cap in
/-- All prepared origin, terminal and paid operand words fit a single linear
bound from the true tile cap, including the selected counts and physical bases. -/
theorem birthPrepared_le (hm : 0 < m) (r : Prepared e) : word e fields r ≤ birthCapacity e M := by
  obtain ⟨hh,hp⟩ := BankCharges.header_le_of_tile_cap e p bin perm positive first q hm tile prior payload M cap a
  have h : BankCharges.bound e*M ≤ birthCapacity e M := by unfold birthCapacity; rw [Nat.add_mul]; omega
  rcases r with r | ⟨i,v,b⟩ | z
  · exact (hh r).trans h
  · exact (hp i v b).trans h
  · exact birthLocation_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID z

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingPrivateViews

/-! # The real private assignment extent and original site staging addresses

The caller's remaining output array starts after the live placement pairs.
Its first words can provide the private assignment length per cell, followed
by the staging base of every original box and the internal-wire length per
cell. These references use the same physical address scan as cable offsets.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open CellAddressCircuit CellAddressViews CellAddressPhysical Crossing ParseBatchSort
open GeometryFrameEncoding VPVNP.VerifierNetwork

variable {s m n C d k w J A o : ℕ} {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)

/-- Stable markers and sites to feed the owned-cell and original-box row producers. -/
noncomputable def privateViews (old : Fin J → Fin s) : Frame σ (Fin (C+(J+C)) × Fin w) :=
  (CellAddressViews.frame F).select fun q =>
    (Fin.addCases (fun c => .inr (.inr (1,c)))
      (Fin.addCases (fun i => .inr (.inl (old i))) (fun c => .inr (.inr (0,c)))) q.1,q.2)

/-- Appending these views leaves the geometry validity check and all subsequent words accessible. -/
noncomputable def withPrivateViews (old : Fin J → Fin s) (rest : Frame σ (Outputs o w)) :
    Frame σ (Outputs ((C+(J+C))+o) w) := GeometryOutput.prepend (privateViews F old) rest

/-- Only references to the address scan are selected. -/
theorem privateViews_size (old : Fin J → Fin s) : (privateViews F old).size = (CellAddressViews.frame F).size := rfl

variable {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {x : σ → Bool} (net : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux+
  CellAddresses.suppliedSize N cell c < 2^w)

include net fit

/-- The first appended array is the full private region length of each true cell,
used by the compact cell-call initializer. -/
theorem privateViews_wires (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (c.castAdd (J+C),j)) =
      CellAddresses.guessedSize N cell c+CellAddresses.siteSize N cell c aux := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 1

/-- The second array is the absolute staging base of each retained original box. -/
theorem privateViews_site (old : Fin J → N.Site) (i : Fin J) :
    value (fun j => (privateViews F (siteID ∘ old)).eval x (Fin.natAdd C (i.castAdd C),j)) =
      CellAddresses.siteBase N cell (cell (old i)) siteID aux ⟨old i,rfl⟩ := by
  simpa [privateViews] using site_value N cell aux siteID edgeID portID F net fit (old i)

/-- The final marker array is the start of site staging after the internal cable guesses. -/
theorem privateViews_internal (old : Fin J → Fin s) (c : Fin C) :
    value (fun j => (privateViews F old).eval x (Fin.natAdd C (Fin.natAdd J c),j)) =
      CellAddresses.guessedSize N cell c := by
  simpa [privateViews] using marker_value N cell aux siteID edgeID portID F net fit c 0

end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedTieFields

/-! # Numeric fields of the installed final incidence ties

Both half-open intervals of a tie fit the physical assignment bank. The
proof uses the ends of the allocated words, including a zero-width word at
the very end of its region. The finite row IDs determine ordering only.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
    (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
    (v : {v : N.Site // cell v = c})

/-- The physical cable or port word ends within the owning cell's three allocated regions. -/
theorem physicalStart_end_le (r : Row N v.val) :
    physicalStart N cell c edgeID portID state v r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c := by
  let aux := fun u => (state u).size
  cases r with
  | inl e =>
    change wireBase N cell c edgeID portID aux v e + N.width e.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    unfold wireBase
    split
    · apply (CellSlabs.end_le_capacity _ _ _).trans
      change guessedSize N cell c ≤ guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c
      omega
    · rw [Nat.add_assoc]
      exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _
  | inr p =>
    change portBase N cell c edgeID portID aux v p + bits p.val ≤
      externalBase N cell c aux + suppliedSize N cell c
    rw [portBase,Nat.add_assoc]
    exact Nat.add_le_add_left (CellSlabs.end_le_capacity _ _ _) _

/-- The staged copy of the row ends within the site's actual allocated slab. -/
theorem stagedStart_end_le (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    siteBase N cell c siteID (fun u => (state u).size) v + (state v.val).work +
      localStart N edgeID portID v.val r + width N v.val r ≤
      guessedSize N cell c + siteSize N cell c (fun u => (state u).size) := by
  have localEnd : localStart N edgeID portID v.val r + width N v.val r ≤ incoming N v.val := by
    cases r with
    | inl e => exact wireEnd_le N edgeID portID v.val e
    | inr p => exact portEnd_le N edgeID portID v.val p
  have h := siteBase_fits N cell c siteID (fun u => (state u).size) v
  change siteBase N cell c siteID (fun u => (state u).size) v + ((state v.val).work+(state v.val).incoming) ≤ _ at h
  rw [hin] at h
  omega

/-- All numeric guard fields of one installed equality are bounded by the bank
length plus one. The extra one also covers the unit lane stride when the bank is empty. -/
theorem tie_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Row N v.val) :
    (tie N cell c siteID edgeID portID state v r).GuardBound
      (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  have hl := stagedStart_end_le N cell c siteID edgeID portID state v hin r
  have hr := physicalStart_end_le N cell c edgeID portID state v r
  let U := guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1
  change 1 ≤ U ∧ width N v.val r ≤ U ∧
    (siteBase N cell c siteID (fun u => (state u).size) v+(state v.val).work+localStart N edgeID portID v.val r ≤ U ∧
      0 ≤ U ∧ 1 ≤ U) ∧ (physicalStart N cell c edgeID portID state v r ≤ U ∧ 0 ≤ U ∧ 1 ≤ U)
  dsimp only [U]
  omega

/-- Every installed final tie satisfies the compact guard bound, in its actual public row order. -/
theorem ties_guardBound (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    r.GuardBound (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) + suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact tie_guardBound N cell c siteID edgeID portID state v hin row

/-- The full transported fields of every final binding record satisfy the same local bound. -/
theorem ties_recordFields (hin : (state v.val).incoming = incoming N v.val) (r : Record)
    (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    Packet.RecordFields r (guessedSize N cell c + siteSize N cell c (fun u => (state u).size) +
      suppliedSize N cell c + 1) := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨tie_guardBound N cell c siteID edgeID portID state v hin row,trivial⟩

/-- The transported equality has nine scalar fields regardless of its width and base addresses. -/
theorem ties_record_length (r : Record) (hr : r ∈ ties N cell c siteID edgeID portID state v) :
    (Packet.record r).length = 9 := by
  obtain ⟨row,_,rfl⟩ := List.mem_map.mp hr
  rfl

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedRoutingPlaced

/-! # The native geometry arrays supply the true cell-bank placement

Old descriptions and grouped ports are resolved by their retained sparse IDs.
The separate private prefix pass then places each description after supplied
words, the reserved report gap, and the earlier descriptions for the same cell.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0105 (portKey)
open scoped Classical

variable {D s m n C d k w J A : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}
variable (net : Represents N cell aux siteID edgeID portID F x)
variable (code : ∀ c, (F.cells c).val = c.val)
variable (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)

include net code fit in
/-- The source directory of original sites is read at the current retained vertex.
The count row and the live placement are exact network-supplied positions. -/
theorem Image.placed (original : Fin J → N.Site) (live : Fin A → P) (origin : ℕ) (mem : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live) x origin mem) :
    (∀ j : Fin J, Directory.ISA.placement mem (bases origin m C J).privatePairs j =
      ((cell (original j)).val,0)) ∧
    (∀ c : Fin C, mem ((bases origin m C J).supplied+c.val) = suppliedSize N cell c) ∧
    (∀ c : Fin C, mem ((bases origin m C J).counters+c.val) = 0) ∧
    ∀ i : Fin A, let p := live i; let c := cell (N.attach p)
      Directory.ISA.placement mem (bases origin m C J).livePairs i =
        (c.val,CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) (.inr ⟨p,rfl⟩)) := by
  refine ⟨?_,?_,img.counterAt,?_⟩
  · intro j
    exact (img.privateAt j).trans (Prod.ext ((net.owner _).trans (code _)) rfl)
  · intro c
    exact (img.suppliedAt c).trans (SuppliedOffsets.cell_size N cell aux siteID edgeID portID F net fit c)
  · intro i
    exact (img.liveAt i).trans (Prod.ext ((portKey N cell aux siteID edgeID portID F net _).trans (code _))
      (SuppliedOffsets.port_base N cell aux siteID edgeID portID F net fit _))

/-- The layout the fixed private-prefix program reads for these arrays. -/
def privateLayout (head origin m C J desc gap : ℕ) : PrivatePlacement.Layout :=
  ⟨head,(bases origin m C J).privatePairs,J,desc,C,m,(bases origin m C J).ends,gap⟩

/-- Its six public operands and indirect tail capacity are the installed frame fields. -/
theorem privateFields {head origin m C J desc gap : ℕ} {mem : ℕ → ℕ} (h : Header head origin m C J mem)
    (entries : mem (head+66) = J) (width : mem (head+69) = desc) (tail : mem (mem (head+92)+8) = gap) :
    (privateLayout head origin m C J desc gap).Fields mem :=
  ⟨⟨h.privatePairs,entries,width⟩,⟨h.ends,h.cells,h.edges⟩,tail⟩

/-- The computed current owners, counts and live offsets are exactly the inputs of
the proved native bank allocation, in the true team-major grouped-port order. -/
noncomputable def Image.networkPlacement (dir : Directory.Layout) (original : Fin dir.entries → N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (width : ∀ p, bits (live p) = dir.block)
    (head origin gap : ℕ) (before after : ℕ → ℕ)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin before) {W : ℕ}
    (run : (privateLayout head origin m C dir.entries dir.description gap).Image before dir.entries after)
    (room : (privateLayout head origin m C dir.entries dir.description gap).Fits W before) :=
  let b := bases origin m C dir.entries
  let l := privateLayout head origin m C dir.entries dir.description gap
  let facts := img.placed N cell aux siteID edgeID portID F net code fit original (live ∘ finProdFinEquiv.symm) origin before
  Directory.PrivateBank.networkPlacement N cell edgeID portID dir l before after run room rfl rfl (cell ∘ original)
    (fun i => by
      change before (b.privatePairs+2*i.val) = (cell (original i)).val
      simpa only [Directory.ISA.placement,Nat.mul_comm i.val 2] using congrArg Prod.fst (facts.1 i))
    live width
    (fun c => by simpa only [l,privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m] using facts.2.1 c)
    b.livePairs
    (by dsimp only [l,b,privateLayout,bases]; rw [Nat.mul_comm 2 dir.entries])
    (by dsimp only [l,b,privateLayout,bases,PrivatePlacement.Layout.scratch,PrivatePlacement.Layout.supplied]
        rw [Nat.mul_comm 2 m]; omega)
    (fun a => by
      let result (p : P) := ( (cell (N.attach p)).val,CellSlabs.start
        (suppliedRow N cell (cell (N.attach p)) edgeID portID) (suppliedWidth N cell (cell (N.attach p)))
        (.inr ⟨p,rfl⟩))
      have hp := facts.2.2.2 (finProdFinEquiv a)
      change Directory.ISA.placement before b.livePairs (finProdFinEquiv a).val =
        result (live (finProdFinEquiv.symm (finProdFinEquiv a))) at hp
      rw [Equiv.symm_apply_apply] at hp
      change Directory.ISA.placement before b.livePairs (a.1.val*dir.sites+a.2.val) = result (live a)
      simpa only [finProdFinEquiv_apply_val,Nat.mul_comm dir.sites,Nat.add_comm a.2.val] using hp)


end Packing.RoutingOutputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalNativeClaims

/-! # A common subtotal broadcast is forced by the actual allocated native team paths

The data conditions describe the RAM before allocation. Every returning native path reads
the words and claims of that original memory. Once the physical team rows have passed,
there is only one possible common subtotal broadcast; the post-call continuation uses the
same event trace and final state as the actual allocated tally instructions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyRAM

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM
open DiagonalTallyMaterialize (Operand supplied)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0192 (force_field)

variable {w : ℕ}

/-- Data in the genuine pre-allocation memory used by the compiled subtotal allocator. -/
structure AllocationInput (a : Arena) (pub : Arg → Word w) (m : Memory w)
    (os : List Operand) (xs : List (List Bool)) (p : ℕ) : Prop where
  /-- The real source counts, width, team and allocation base. -/
  seed : a.seed pub m p
  /-- Actual arithmetic and scratch bounds. -/
  fit : a.Fits w (pub 0).val
  /-- The extended-frame fields are addressable. -/
  frameFit : (pub 0).val+101 < 2^w
  /-- Every descriptor has its actual stored coordinate, place and digit words. -/
  operands : supplied m a.fresh p os
  /-- The allocation does not overwrite any operand-source word. -/
  operandsDisjoint : ∀ q, operandReads p os q → outsidePointers (pub 0).val q
  /-- All common-broadcast source bits are preserved by allocation. -/
  broadcastDisjoint : ∀ q, a.raw≤q → q<a.raw+(a.teams*a.dim)*a.width → outsidePointers (pub 0).val q
  /-- The physical descriptor count matches its list. -/
  count : os.length = a.count
  /-- Each coordinate is in the tally array. -/
  coords : ∀ o∈os, o.pair.1 < a.dim
  /-- All local integer increments fit the machine words. -/
  sums : ∀ c<a.dim, a.localRow os c < 2^w
  /-- The common fields are actual words of the allocated input tape. -/
  raw : DiagonalTallyBits.WordsAt m a.raw xs
  /-- There is one field for every team and coordinate. -/
  number : xs.length = a.teams*a.dim
  /-- Each broadcast field has the chosen bit width. -/
  lengths : ∀ bs∈xs, bs.length = a.width

/-- Converse for the entire allocator followed by its true tally evaluator. This
forces the caller's row even when the common broadcast is an arbitrary guess. -/
theorem allocateAndEvaluate_sound (a : Arena) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (os : List Operand) (xs : List (List Bool)) (p : ℕ)
    (h : AllocationInput a pub m os xs p) {es t mt} (run : Runs pub mac allocateAndEvaluate s m es t mt) :
    ∀ c<a.dim, word w (a.localRow os c) = claimWord a.frame xs a.team c := by
  obtain ⟨bs,u,mu,first,_,image,dir,out,ptr⟩ := allocateTallies_runs a pub mac s m p h.seed h.fit h.frameFit
  obtain ⟨v,mv,_,_,_,alloc,tail⟩ := Runs.seq_iff.mp run
  obtain ⟨_,eq,eqm⟩ := alloc.unique_of_deterministic (by decide) first
  subst v
  subst mv
  exact evaluateTallies_sound a pub mac u mu os xs p
    (a.source_after_allocation pub m mu os xs p h.fit image dir out ptr h.operands h.operandsDisjoint
      h.broadcastDisjoint h.count h.coords h.sums h.raw h.number h.lengths) tail

/-- A shared guess accepted by every actual allocator and subtotal program is exactly
the canonical encoding of their physical natural rows, bit for bit. -/
theorem broadcast_of_allocated_runs {R d width : ℕ} (rows : Fin R → Fin d → ℕ)
    (xs : List (List Bool)) (length : xs.length = R*d) (sizes : ∀ bs∈xs, bs.length = width)
    (widthFit : width ≤ w) (rowFit : ∀ i c, rows i c < 2^width) (arenas : Fin R → Arena)
    (pub : Fin R → Arg → Word w) (mac : Fin R → TeamOpcode.Macros w 8) (state : Fin R → Bank w)
    (mem : Fin R → Memory w) (os : Fin R → List Operand) (ptr : Fin R → ℕ)
    (dim : ∀ i, (arenas i).dim = d) (team : ∀ i, (arenas i).team = i.val)
    (source : ∀ i, AllocationInput (arenas i) (pub i) (mem i) (os i) xs (ptr i))
    (actual : ∀ i (c : Fin d), (arenas i).localRow (os i) c.val = rows i c)
    (returns : ∀ i, ∃ es t mt, Runs (pub i) (mac i) allocateAndEvaluate (state i) (mem i) es t mt) :
    xs = broadcast width rows := by
  apply force_field rows widthFit rowFit xs length sizes
  intro i j
  obtain ⟨es,t,mt,run⟩ := returns i
  have h := allocateAndEvaluate_sound (arenas i) (pub i) (mac i) (state i) (mem i) (os i) xs
    (ptr i) (source i) run j.val (j.isLt.trans_eq (dim i).symm)
  rw [team i,claimWord_fieldWord _ (dim i) xs i j,actual] at h
  exact h.symm

/-- The allocator, materializer, clear and subtotal completion are exactly the same
chronological instructions as the native evaluator's post-call continuation. -/
theorem allocateAndEvaluate_iff_finish {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} :
    Runs pub mac allocateAndEvaluate s m es t mt ↔
      Runs pub mac (Evaluator.finishExpansion (.seq allocateTallies prepareTallies)) s m es t mt := by
  constructor
  · intro r
    obtain ⟨_,_,xs,_,rfl,first,tail⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,ys,zs,rfl,second,last⟩ := Runs.seq_iff.mp tail
    simpa only [Evaluator.finishExpansion,List.append_assoc] using (first.seq second).seq last
  · intro r
    obtain ⟨_,_,_,zs,rfl,both,last⟩ := Runs.seq_iff.mp r
    obtain ⟨_,_,xs,ys,rfl,first,second⟩ := Runs.seq_iff.mp both
    simpa only [allocateAndEvaluate,evaluateTallies,List.append_assoc] using first.seq (second.seq last)

end DiagonalTallyRAM

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSigned

/-! # Signed private validation inside the combined finite-field library -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM TeamRAM TeamSite TeamPrivateFragment TeamPrivateTape TeamPrivateValue FieldProcessor
open FiniteScalarLibrary

variable {w m g a : ℕ} {Q Γ : Type} {F : Type*} [Field F]

/-- Give an existing signed routine its native signed field scalar at every actual
successful terminal. Its signed zero event corresponds to a rejecting private halt. -/
def signedReturn : FieldSelect.Return Q Γ F m := fun _ _ b => signed b 1

private theorem trackSigned {d : ℕ} (T : Table Q d) (f : ℕ) (q : Q) (ts : Fin d → Track) (bs : List Bool) :
    (trackReturn T (fun _ _ b => signed b (1:F)) f q ts bs).getD 0 =
      ((TeamPrivateCall.evaluate T f q ts bs).map (fun x => ((TeamPrivateCall.sign x.1).value : F))).getD 0 := by
  induction f generalizing q ts bs with
  | zero => rfl
  | succ f ih =>
    cases h : T q (heads ts) with
    | halt ok neg => cases bs <;> cases ok <;> cases neg <;> simp [trackReturn,TeamPrivateCall.evaluate,h,signed,TeamPrivateCall.sign,Sign.value]
    | one => simpa only [trackReturn,TeamPrivateCall.evaluate,h] using ih _ _ _
    | two =>
      cases bs with
      | nil => simp [trackReturn,TeamPrivateCall.evaluate,h]
      | cons b bs => simpa only [trackReturn,TeamPrivateCall.evaluate,h] using ih _ _ _

/-- Every genuine signed private event, including an absorbed zero, has the same
weight when the terminal scalar is interpreted in the finite-field evaluator. -/
theorem signed_return (M : TeamSite.Macro Q Γ m g) (fuel : ℕ) (e : TeamRAM.Event w)
    (h : M.eval fuel e.old e.choices = some e.sign) :
    (returned M (signedReturn (F := F)) fuel e).getD 0 = (e.sign.value : F) := by
  unfold returned
  rw [← trackReturn_eq]
  change (trackReturn (trackTable M.alphabet M.table) (fun _ _ b => signed b (1:F)) fuel M.start (M.initial e.old) e.choices).getD 0 = _
  rw [trackSigned]
  have applied := congrArg (fun x : Option Sign => (x.map (fun z => (z.value:F))).getD 0) h
  simpa only [TeamSite.Macro.eval,Option.map_map,Function.comp_def,Option.map_some,Option.getD_some] using applied

/-- Every original private identifier remains a true signed weight in the combined
library on its fetched finite-field trajectory. -/
theorem combined_signed [Fintype F] (lib : Fin 8 → TeamSite.Macro Q (Option Bool) m AlphabetWidth)
    (fuel : ℕ) (j : Fin 8) (hj : j≠1) (e : TeamRAM.Event w) (h : (combine F lib j).eval fuel e.old e.choices = some e.sign) :
    (returned (combine F lib j) (returns F lib (fun _ => signedReturn) j) fuel e).getD 0 = (e.sign.value:F) := by
  rw [original_return F lib _ j hj]
  rw [original_eval F lib j hj] at h
  exact signed_return (lib j) fuel e h

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteScalarLibrarySign

/-! # Exact signed path of the finite-field scalar opcode

The word-RAM still asks its private routine for a signed outcome. On the
canonically packed count interval the field-returning opcode has one accepting
empty choice string, positive in that signed control, even if its actual scalar
output is zero. Every nonempty choice tape is rejected.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteScalarLibrary

open TeamPrivateTape TeamSite VPVNP.BurstRAM

variable {F : Type*} [Field F] [Fintype F] {Q : Type} {m w d : ℕ}

/-- A deterministic bit-track table with a positive sign at every accepting halt. -/
private def Positive {S : Type} {k : ℕ} (P : Table S k) := ∀ q heads,
  match P q heads with
  | .halt _ sign => sign = false
  | .one _ => True
  | .two .. => False

private def positiveSymbol {S Γ : Type} {k : ℕ} : TapeChoice S Γ k → Prop
  | .halt _ b => b=false
  | .one _ => True
  | .two .. => False

private theorem round_rows (q : FiniteScalarRounds.Phase (Fintype.card F)) (h : Fin 1 → Option Bool) :
    positiveSymbol (FiniteScalarRounds.table F q h) := by
  cases q <;> cases val : h 0 <;> first
    | (simp only [FiniteScalarRounds.table,val,positiveSymbol]; trivial)
    | (rename_i b; cases b <;> simp only [FiniteScalarRounds.table,val,positiveSymbol] <;> trivial)

private theorem scalar_rows (tape : Fin m) :
    let M := scalarMacro (Q := Q) F tape
    Positive (trackTable M.alphabet M.table) := by
  intro M q heads
  have rule (v : Control Q F) (sym : Fin m → Option Bool) : positiveSymbol (M.table v sym) := by
    cases v with
    | inl _ => rfl
    | inr z =>
      change positiveSymbol (rightTable _ (FiniteScalarRounds.table F) (.inr z) sym)
      have hs := round_rows z (fun _ => sym tape)
      cases h : FiniteScalarRounds.table F z (fun _ => sym tape) <;> simp only [rightTable,h,positiveSymbol] at hs ⊢; exact hs
  let sym := fun i => M.alphabet.read (fun j => heads (finProdFinEquiv (i,j)))
  have hs := rule q sym
  unfold trackTable
  cases h : M.table q sym <;> simp only [sym,h,positiveSymbol] at hs ⊢; exact hs

private theorem nonempty_rejected {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (f : ℕ) (q : S) (t : Fin k → Track) (b : Bool) (bs : List Bool) :
    TeamPrivateCall.evaluate P f q t (b::bs) = none := by
  induction f generalizing q t with
  | zero => rfl
  | succ f ih =>
    have pp := pos q (heads t)
    cases h : P q (heads t) with
    | halt ok sg => simp [TeamPrivateCall.evaluate,h]
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply t)
    | two l r => simp [h] at pp

omit [Field F] [Fintype F] in
private theorem positive_halt {S : Type} {k : ℕ} (P : Table S k) (pos : Positive P)
    (weight : S → (Fin k → Bool) → Bool → F) (fuel : ℕ) (q : S) (ts : Fin k → Track) (v : F)
    (accept : FieldProcessor.trackReturn P weight fuel q ts [] = some v) :
    ∃ u, TeamPrivateCall.evaluate P fuel q ts [] = some (some false,u) := by
  induction fuel generalizing q ts with
  | zero => simp [FieldProcessor.trackReturn] at accept
  | succ fuel ih =>
    have pp := pos q (heads ts)
    cases h : P q (heads ts) with
    | halt ok sg =>
      have sign : sg=false := by simpa only [h] using pp
      cases ok with
      | false => simp [FieldProcessor.trackReturn,h] at accept
      | true => exact ⟨ts,by simp [TeamPrivateCall.evaluate,h,sign]⟩
    | one c => simpa only [TeamPrivateCall.evaluate,h] using ih c.next (c.apply ts) (by simpa only [FieldProcessor.trackReturn,h] using accept)
    | two l r => simp [h] at pp

/-- Exact signed acceptance of the fetched scalar routine on the authentic
word-RAM interval. Surplus bits cannot create a second accepted path. -/
theorem scalar_eval (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    (combine F lib 1).eval fuel (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none := by
  let M := scalarMacro (Q := Q) F (lib 1).inputTape
  let T := trackTable M.alphabet M.table
  let vs := RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)
  have hp : Positive T := scalar_rows _
  rw [combine,ite_eq_left rfl]
  change (TeamPrivateCall.evaluate T fuel M.start (M.initial vs) bs).map _ = _
  cases bs with
  | cons b bs => rw [nonempty_rejected T hp]; rfl
  | nil =>
    let ew := rightReturn (Q := Q) (lib 1).inputTape (FiniteScalarRounds.result F)
    let E : TeamRAM.Event w := ⟨.burst 0 vs.length,vs,[],.plus⟩
    have hr := scalar_return F lib (fun _ _ _ _ => 1) c hw E fuel rfl budget
    change FieldSelect.nativeReturn M.table M.alphabet.blank ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) [] = some _ at hr
    have ht := (FieldProcessor.trackReturn_eq M ew fuel M.start
      (input M.alphabet.blank M.digit M.inputTape (TeamPrivateCall.inputBits vs)) []).trans hr
    obtain ⟨u,h⟩ := positive_halt T hp _ fuel M.start (M.initial vs) _ ht
    rw [h]
    rfl

/-- The actual library passed to the finite team instruction at slot one. -/
theorem macro_one (F : Type*) [Field F] [Fintype F]
    (lib : Fin 8 → Macro Q (Option Bool) m AlphabetWidth) (c : FiniteScalarRounds.Index F → Fin d → Bool)
    (hw : 0<w) (fuel : ℕ) (budget : 2*d*Fintype.card F < fuel) (bs : List Bool) :
    TeamSiteEvents.macros (combine F lib) fuel 1 (RoutingISA.CompactFrame.pack w (FiniteScalarRounds.stream F c)) bs =
      if bs.isEmpty then some .plus else none :=
  scalar_eval F lib c hw fuel budget bs

end FiniteScalarLibrary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeScan

/-! # Finite-field scalar calls on the owned cube vertices

The native scan reads the vertex count from frame word 46 and the start of the
stored scalar column from frame word 71. Each iteration supplies a single
consecutive memory word to private routine one.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeScan

open VPVNP.BurstRAM RoutingISA RoutingISA.CellDispatch
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0273 (noBursts)

/-- Load the owned vertex count and scalar pointer, and initialize the row counter. -/
def setup : Code := .block [readFrame 42 62 63 46,readFrame 41 62 63 71,.constant 43 0,.constant 47 1]

/-- Each successful private return advances both the pointer and the row counter. -/
def body : Code := .block [.call 1 41 47,.binary .add 41 41 47,.binary .add 43 43 47]

/-- Fixed code of the scalar scan over the local vertex column. -/
def code : Code := .seq setup (.whileLt 43 42 body)

/-- The private event at address `a` records the actual previous memory word. -/
def event {w : ℕ} (m : Memory w) (a : ℕ) : TeamRAM.Event w :=
  FiniteScalarCall.event a [m a]

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The cursor at the terminating guard may wrap when the column fills the
word address space. Every address supplied to the routine is in range. -/
private def Ready (base count i : ℕ) (s : Bank w) : Prop :=
  (s 41).val = (base+i) % 2^w ∧ (s 42).val=count ∧ (s 43).val=i ∧ (s 47).val=1

private theorem setup_run {base count : ℕ} (s : Bank w) (m : Memory w)
    (frame : (pub 0).val+71 < 2^w) (num : (m ((pub 0).val+46)).val=count)
    (ptr : (m ((pub 0).val+71)).val=base) :
    ∃ es t, Runs pub mac setup s m es t m ∧ traceCost es ≤ setup.slots ∧ Ready base count 0 t := by
  have safe : setup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [setup,readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOp,addressOpFits,readings]
    have pos : w ≠ 0 := by rintro rfl; simp at frame
    omega
  obtain ⟨es,t,r,c,hr⟩ := setup.runReadOnly pub mac m s safe
  refine ⟨es,t,r,c,?_⟩
  change readings t 41 = _ ∧ readings t 42 = _ ∧ readings t 43 = _ ∧ readings t 47 = _
  have fit : base < 2^w := ptr ▸ (m ((pub 0).val+71)).isLt
  rw [hr]
  simp (config := {decide := true}) [setup,readFrame,Code.block,Code.evalNat,addressOp,readings,num,ptr,Nat.mod_eq_of_lt fit]

private theorem body_run {base count i : ℕ} (s : Bank w) (m : Memory w) (ready : Ready base count i s)
    (lt : i<count) (space : base+count ≤ 2^w)
    (scalar : ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    let es := [event m (base+i),tick w,tick w]
    ∃ t, Runs pub mac body s m es t m ∧ Ready base count (i+1) t ∧
      ∀ fs z mz, Runs pub mac body s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  intro es
  obtain ⟨ptr,num,idx,one⟩ := ready
  rw [Nat.mod_eq_of_lt (by omega)] at ptr
  have read : TeamRAM.previous m (.burst (base+i) 1) = [m (base+i)] := rfl
  have call : Runs pub mac (.call 1 41 47) s m [event m (base+i)] s m := by
    rw [private_iff]
    dsimp only
    rw [ptr,one,read]
    exact ⟨by omega,rfl,rfl,([], .plus),by simpa only [List.isEmpty_nil,ite_true] using scalar [],rfl⟩
  let u := Function.update s (41 : Reg) (PrivateRAM.BinaryOp.add.eval (s 41) (s 47))
  let t := Function.update u (43 : Reg) (PrivateRAM.BinaryOp.add.eval (u 43) (u 47))
  have a : Runs pub mac (.binary .add 41 41 47) s m [tick w] u m := .localStep _ rfl rfl
  have b : Runs pub mac (.binary .add 43 43 47) u m [tick w] t m := .localStep _ rfl rfl
  refine ⟨t,call.seq (a.seq b),?_,?_⟩
  · have limit := num ▸ (s 42).isLt
    simp (config := {decide := true}) [Ready,u,t,PrivateRAM.BinaryOp.eval,Fin.val_add,
      ptr,num,idx,one,Nat.mod_eq_of_lt (by omega : i+1 < 2^w),Nat.add_assoc]
  · intro fs z mz r
    obtain ⟨v,mv,gs,hs,rfl,first,rest⟩ := Runs.seq_iff.mp r
    obtain ⟨_,rfl,rfl,o,path,rfl⟩ := private_iff.mp first
    rw [ptr,one,read,scalar] at path
    obtain ⟨choices,sign⟩ : o.1=[] ∧ o.2=.plus := by cases h : o.1 <;> simp_all
    obtain ⟨rfl,rfl,rfl⟩ := (a.seq b).unique_of_deterministic (by decide) rest
    rw [ptr,one,read,choices,sign]
    exact ⟨rfl,rfl,rfl⟩

private theorem loop {base count : ℕ} (m : Memory w) (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none)
    (i : ℕ) (hi : i≤count) (s : Bank w) (ready : Ready base count i s) :
    ∃ es t, Runs pub mac (.whileLt 43 42 body) s m es t m ∧ traceCost es = 5*(count-i)+1 ∧
      FiniteScalarBatch.bursts es = (List.range' i (count-i)).map (fun j => event m (base+j)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac (.whileLt 43 42 body) s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  have num := ready.2.1
  have idx := ready.2.2.1
  by_cases done : i=count
  · rw [done]
    have guard : ¬ s 43 < s 42 := show ¬ (s 43).val < (s 42).val by omega
    refine ⟨_,s,.whileDone guard,?_,?_,?_,fun _ _ _ r => while_last r guard⟩
    · simp only [Nat.sub_self,Nat.mul_zero,Nat.zero_add]; rfl
    · simp [FiniteScalarBatch.bursts,FiniteScalarBatch.isBurst,tick]
    · simp [tick]
  · have lt : i<count := by omega
    have guard : s 43 < s 42 := show (s 43).val < (s 42).val by omega
    obtain ⟨u,first,next,unique⟩ := body_run (pub:=pub) s m ready lt space (scalar i lt)
    obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop m space scalar (i+1) lt u next
    refine ⟨_,t,.whileStep guard first rest,?_,?_,?_,?_⟩
    · change 1+(2+(1+(1+traceCost ys))) = _
      omega
    · have h : count-i = (count-(i+1))+1 := by omega
      change event m (base+i) :: FiniteScalarBatch.bursts ys = _
      rw [bursts,h,List.range'_succ,List.map_cons]
    · intro e he
      simp only [List.cons_append,List.nil_append,List.mem_cons] at he
      rcases he with rfl | rfl | rfl | rfl | h
      all_goals first | exact ⟨rfl,rfl⟩ | exact clean _ h
    · intro fs z mz r
      obtain ⟨gs,b,mb,zs,rfl,step,tailRun⟩ := while_next r guard
      obtain ⟨rfl,rfl,rfl⟩ := unique _ _ _ step
      obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ tailRun
      exact ⟨rfl,rfl,rfl⟩
termination_by count-i

/-- All returning runs have the same trace, terminal bank, and original memory.
Their ordered bursts call routine one on exactly the stored local scalar words.
The charge is at most ten setup ticks, five ticks per word, and one final guard. -/
theorem run {base count : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (frame : (pub 0).val+71 < 2^w)
    (num : (m ((pub 0).val+46)).val=count) (ptr : (m ((pub 0).val+71)).val=base)
    (space : base+count ≤ 2^w)
    (scalar : ∀ i<count, ∀ bs, mac 1 [m (base+i)] bs = if bs.isEmpty then some .plus else none) :
    ∃ es t, Runs pub mac code s m es t m ∧ traceCost es ≤ setup.slots+5*count+1 ∧
      FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i)) ∧
      (∀ e ∈ es, e.choices=[] ∧ e.sign=.plus) ∧
      ∀ fs z mz, Runs pub mac code s m fs z mz → fs=es ∧ z=t ∧ mz=m := by
  obtain ⟨gs,u,first,setupCost,ready⟩ := setup_run (mac:=mac) s m frame num ptr
  obtain ⟨ys,t,rest,cost,bursts,clean,only⟩ := loop (pub:=pub) m space scalar 0 (Nat.zero_le _) u ready
  refine ⟨_,t,first.seq rest,?_,?_,?_,?_⟩
  · rw [show traceCost (gs++ys) = traceCost gs+traceCost ys from VPVNP.RAMBuckets.cost_append ..]
    omega
  · have empty := noBursts first (by decide)
    change FiniteScalarBatch.bursts (gs++ys) = _
    rw [show FiniteScalarBatch.bursts (gs++ys) = FiniteScalarBatch.bursts gs++FiniteScalarBatch.bursts ys from List.filter_append ..,
      empty,List.nil_append,bursts]
    simp [List.range_eq_range']
  · exact fun e h => (List.mem_append.mp h).elim (first.unsigned_events (by decide) e) (clean e)
  · intro fs z mz r
    obtain ⟨v,mv,ts,ss,rfl,init,last⟩ := Runs.seq_iff.mp r
    obtain ⟨rfl,rfl,rfl⟩ := first.unique_of_deterministic (by decide) init
    obtain ⟨rfl,rfl,rfl⟩ := only _ _ _ last
    exact ⟨rfl,rfl,rfl⟩

/-- Every native instruction of the scan respects a cap of one extra word. -/
theorem burst_bound {m : Memory w} {base count : ℕ} {es : List (TeamRAM.Event w)}
    (calls : FiniteScalarBatch.bursts es = (List.range count).map (fun i => event m (base+i))) :
    ∀ e ∈ es, e.action.extra ≤ 1 := by
  intro e he
  cases ha : e.action with
  | ordinary => exact Nat.zero_le 1
  | burst a n =>
    have h : e ∈ FiniteScalarBatch.bursts es :=
      List.mem_filter.mpr ⟨he,by simp [FiniteScalarBatch.isBurst,ha]⟩
    rw [calls] at h
    obtain ⟨i,_,hi⟩ := List.mem_map.mp h
    rw [← hi] at ha
    cases ha
    exact le_rfl

end FiniteEvaluator.CubeScan

end BorderVNP
end Computability
end OAI

end
