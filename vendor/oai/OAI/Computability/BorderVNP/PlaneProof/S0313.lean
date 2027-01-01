module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0298
public import OAI.Computability.BorderVNP.PlaneProof.S0181
public import OAI.Computability.BorderVNP.PlaneProof.S0292
public import OAI.Computability.BorderVNP.PlaneProof.S0178
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0229
public import OAI.Computability.BorderVNP.PlaneProof.S0303
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0197
public import OAI.Computability.BorderVNP.PlaneProof.S0301

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedProfileLocal

/-! # Intrinsic locality of born origin and terminal sites

The full public records at a new profile site use only its finite work and
input area. They produce an empty observation list on acceptance, since these
sites have no paid factors. This establishes the locality invariant needed to
carry these blocks through subsequent interval layers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open Crossing.Profile.Cell Inherited BankSite BankJoint BankCircuit BankPacket CellSparse
open scoped Classical

/-- A site with an empty private box directory returns only its record validity bit. -/
theorem observe_empty_boxes (s : Site) (empty : s.boxes = []) (f : ℕ → Bool) :
    s.observe f = if ∀ r ∈ s.rows,r.Valid [] f then some [] else none := by
  have ho : s.directory.occurrences = [] := by
    simp only [Site.directory,Directory.occurrences,empty]
    apply List.flatMap_eq_nil_iff.mpr
    intro r _
    cases r <;> simp
  have hobs : s.directory.observations f = some [] := by simp [Directory.observations,ho]
  simp [Site.observe,empty,hobs]

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
variable (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm) (a : S)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {ns ne np : ℕ} (siteID : (G e p bin perm positive first q).Site ↪ Fin ns)
variable (edgeID : (G e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "j₀" => blocks p.layout bin perm m a
local notation3 "v₀" => seedSite e p bin perm positive first q a
local notation3 "work₀" => workAt e p bin perm positive first q
local notation3 "raw₀" => raw e p bin perm positive first q a siteID edgeID portID
local notation3 "orig₀" => originSite e p bin perm positive first q a siteID edgeID portID

/-- The origin's single block remains a local site program on arbitrary bank functions. -/
theorem origin_local : (orig₀).Local := by
  intro f g h
  let x := originWords e raw₀
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inl ())
  have hr := origin_congr m j₀ (q a).val x hx [] f g first
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (orig₀).work _)))
    (fun t i k => h _ (origin_room e p bin perm positive first q a siteID edgeID portID t i k))
  have ht : (∀ r ∈ (orig₀).rows,r.Valid [] f) ↔ ∀ r ∈ (orig₀).rows,r.Valid [] g := by
    simp only [Site.rows,originSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil]
    exact hr
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (orig₀).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

variable (binName : S → ℕ)
local notation3 "term₀" => terminalSite e p bin perm positive first q a siteID edgeID portID binName

/-- A new terminal's header, feeders, padding, and all incoming clipped hooks
use only the finite intrinsic bank, for arbitrary choices of its staged input. -/
theorem terminal_local (t : Fin D × Bool) : (term₀ t).Local := by
  intro f g h
  let x := terminalWords e raw₀ t
  have hx : localHeader x = headerWord m (fun i => i.elim j₀ (q a).val) := rfl
  have ho : x none = 0 := profile_start e p bin perm positive first q a siteID (.inr t)
  have hr := terminal_congr m j₀ (q a).val x hx [] f g (profileCounts_total e _ q a)
    (fun k => by rw [ho,zero_add]; exact h _ (k.isLt.trans_le (Nat.le_add_right (term₀ t).work _)))
    (fun i k => h _ (terminal_spoke_room e p bin perm positive first q a siteID edgeID portID binName t i k))
    (fun u i k => h _ (terminal_feeder_room e p bin perm positive first q a siteID edgeID portID binName t u i k))
  have hh : (∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] f) ↔
      ∀ r ∈ hookRows e p bin perm positive first q a siteID edgeID portID binName t,r.Valid [] g := by
    simp only [hookRows,List.forall_mem_map]
    apply forall_congr'; intro z
    apply imp_congr_right; intro _
    exact hook_local e p bin perm positive first q a siteID edgeID portID binName t z f g h
  have ht : (∀ r ∈ (term₀ t).rows,r.Valid [] f) ↔ ∀ r ∈ (term₀ t).rows,r.Valid [] g := by
    simp only [Site.rows,terminalSite,List.reverse_cons,List.reverse_nil,List.nil_append,List.flatten_cons,
      List.flatten_nil,List.append_nil,List.forall_mem_append]
    exact and_congr hr hh
  rw [observe_empty_boxes _ rfl,observe_empty_boxes _ rfl]
  by_cases hv : ∀ r ∈ (term₀ t).rows,r.Valid [] f
  · rw [ite_eq_left hv,ite_eq_left (ht.mp hv)]
  · rw [ite_eq_right hv,ite_eq_right (mt ht.mpr hv)]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenTapeRows

/-! # Stable record order in the parallel frozen history tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape

open Shortening.PublicParallel ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {R B : Type*}

/-- Static field layout of a list of public records. The stored scalar width
belongs to the producing stage, and need not equal the later owner-key width. -/
structure Schema (R B : Type*) where
  /-- Source order in which this rectangle contributes to each site's row list. -/
  rows : List R
  /-- Each scalar has a fixed relocation role. -/
  tags : R → List Kind
  /-- Bit width at the stage at which the fields were frozen. -/
  width : R → ℕ
  /-- Actual immutable field bits inside the payload part of the pin array. -/
  pin : ∀ r, Fin (tags r).length → Fin (width r) → B

variable {d d' : ℕ} (S : Schema R B)

/-- The scalar and relocation tag actually stored for every field of this record. -/
def Schema.read (x : Pins R B d → Bool) (r : R) : List (Kind × ℕ) :=
  List.ofFn fun i : Fin (S.tags r).length => ((S.tags r)[i],value fun j => x (.inr (S.pin r i j)))

/-- Public owner word of a frozen row. -/
def owner (x : Pins R B d → Bool) (r : R) : ℕ := value fun j => x (.inl (r,.inr j))

/-- Extract the complete list of records tagged by one site, keeping every scalar of each row. -/
def Schema.atSite (x : Pins R B d → Bool) (key : ℕ) : List (List (Kind × ℕ)) :=
  S.rows.filterMap fun r => if x (.inl (r,.inl ())) ∧ owner x r = key then some (S.read x r) else none

/-- All live records belong to an actual named site, and each site's fields are
exactly its chronological sparse directory. -/
structure Schema.Image {V : Type*} (x : Pins R B d → Bool) (id : V ↪ ℕ) (states : V → Site) : Prop where
  /-- Every enabled row has an attained site owner. -/
  owners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = id v
  /-- Complete canonical tagged rows, in their physical execution order. -/
  records : ∀ v, S.atSite x (id v) = (states v).rows.map marked

variable {copies V : ℕ} [Fintype R] [Fintype B]
variable (oldCode : Fin V ↪ Fin (2^d)) (newCode : Fin (copies*V) ↪ Fin (2^d'))
variable (f : Frame (Fin copies × Pins R B d) (Fin copies × Pins R B d'))
variable (carry : Carries oldCode newCode f) (x : Fin copies × Pins R B d → Bool)
variable (live : ∀ i r, r ∈ S.rows → x (i,.inl (r,.inl ())) = true → ∃ v, owner (fun z => x (i,z)) r = (oldCode v).val)

include carry in
private theorem read_carry (i : Fin copies) (r : R) :
    S.read (fun z => f.eval x (i,z)) r = S.read (fun z => x (i,z)) r := by
  simp only [Schema.read,carry.payload]

include carry live in
private theorem piece (j i : Fin copies) (v : Fin V) :
    S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val =
      if j=i then S.atSite (fun z => x (j,z)) (oldCode v).val else [] := by
  have equal (u : Fin V) : (newCode (flat j u)).val = (newCode (flat i v)).val ↔ j=i ∧ u=v := by
    simp only [Fin.val_inj,newCode.injective.eq_iff,flat,finProdFinEquiv.injective.eq_iff,Prod.mk.injEq]
  by_cases hi : j=i
  · subst i
    rw [ite_eq_left rfl,Schema.atSite,Schema.atSite]
    apply List.filterMap_congr
    intro r hr
    rw [carry.active,read_carry S oldCode newCode f carry]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp only [active,true_and,hu,hv,equal,Fin.val_inj,oldCode.injective.eq_iff]
    · simp [active]
  · rw [ite_eq_right hi,Schema.atSite,List.filterMap_eq_nil_iff]
    intro r hr
    rw [carry.active]
    by_cases active : x (j,.inl (r,.inl ())) = true
    · obtain ⟨u,hu⟩ := live j r hr active
      have hv := carry.owner x j r u hu
      change owner (fun z => f.eval x (j,z)) r = _ at hv
      simp [active,hv,equal,hi]
    · simp [active]

private theorem flat_single {A T : Type*} [DecidableEq A] (L : List A) (v : A) (g : A → List T)
    (h : L.Nodup) :
    (L.flatMap fun i => if i=v then g i else []) = if v ∈ L then g v else [] := by
  induction L with
  | nil => simp
  | cons a L ih =>
    obtain ⟨absent,nd⟩ := List.nodup_cons.mp h
    by_cases ha : a=v
    · subst a; simp [ih nd,absent]
    · simp [ha,Ne.symm ha,ih nd]

include carry live in
/-- On a retained site, the global parallel tape contains exactly the one old child's
complete row list. The other child rectangles contribute no fields. -/
theorem parallel_rows (i : Fin copies) (v : Fin V) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) (newCode (flat i v)).val) =
    S.atSite (fun z => x (i,z)) (oldCode v).val := by
  simp_rw [piece S oldCode newCode f carry x live _ i v]
  simpa using flat_single (List.finRange copies) i (fun j => S.atSite (fun z => x (j,z)) (oldCode v).val)
    (List.nodup_finRange _)

include carry live in
/-- Fresh seed or relay names outside the retained rectangle have no inherited records. -/
theorem fresh_rows (key : ℕ) (fresh : ∀ i v, (newCode (flat i v)).val ≠ key) :
    (List.finRange copies).flatMap (fun j => S.atSite (fun z => f.eval x (j,z)) key) = [] := by
  apply List.flatMap_eq_nil_iff.mpr
  intro j _
  rw [Schema.atSite,List.filterMap_eq_nil_iff]
  intro r hr
  rw [carry.active]
  by_cases active : x (j,.inl (r,.inl ())) = true
  · obtain ⟨u,hu⟩ := live j r hr active
    have hv := carry.owner x j r u hu
    change owner (fun z => f.eval x (j,z)) r = _ at hv
    simp [active,hv,fresh]
  · simp [active]

end Packing.Inherited.FrozenTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankRoundSchema

/-! # Local box references and selector widths throughout a physical round

Retaining a history adds only equalities. The origin and terminal use fixed
selector widths with the actual histogram alphabet. A new paid box references
its single local table at ordinal zero. These facts supply the preconditions of
the final merged directory and its private profile checker.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse Crossing Shortening Shortening.CombiningStep Shortening.StaticRows
  BankPacket BankJoint InheritedProfile
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0227 (origin_blocks terminal_blocks)

/-- Every stored reference names an existing site-local box, and every profile
has a selector width admitted by the private compiler. -/
def Site.Schema (s : Site) : Prop :=
  ∀ r ∈ s.rows, r.BoxRefFits s.boxes.length ∧ r.ProfileWidthOK

private theorem refs_of_empty (boxes : List (List Factor)) (rs : List Record)
    (empty : Directory.resolvedRows boxes rs = []) (r : Record) (hr : r ∈ rs) :
    r.BoxRefFits boxes.length := by
  cases r with
  | box i b c st =>
    have hm : (⟨b,c,st,boxes.getD i []⟩ : BoxBlock) ∈ Directory.resolvedRows boxes rs :=
      List.mem_filterMap.mpr ⟨_,hr,rfl⟩
    rw [empty] at hm
    cases hm
  | _ => exact trivial

/-- The inherited cut list consists solely of equalities, so local references
and profile widths keep their certified bounds. -/
theorem Site.schema_retain (s : Site) (hs : s.Schema) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).Schema := by
  intro r hr
  rw [s.retain_rows,List.mem_append] at hr
  rcases hr with hr | hr
  · exact hs r hr
  · obtain ⟨c,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨trivial,trivial⟩

/-- A public box prefix and an absolute bit base keep every stored row well
formed in the larger merged directory. -/
theorem Site.schema_placed (s : Site) (hs : s.Schema) (off base total : ℕ)
    (span : base+s.boxes.length ≤ total) (r : Record) (hr : r ∈ s.placedRows off base) :
    r.BoxRefFits total ∧ r.ProfileWidthOK := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hb,hw⟩ := hs t ht
  have h1 : (t.shift off).BoxRefFits s.boxes.length := by cases t <;> exact hb
  have h2 : (t.shift off).ProfileWidthOK := (t.profileWidthOK_shift off).mpr hw
  refine ⟨Record.rebaseBox_refFits _ h1 span,?_⟩
  cases t <;> exact h2

namespace PaidSite

/-- The born paid box points to its sole one-copy table. All its other rows are
physical wire ties, for every multiplicity, including zero. -/
theorem born_schema {n : ℕ} (w : Fin n → ℕ) (c input : ℕ) (starts : Fin n → ℕ) (f : Factor) :
    (born w c input starts f).Schema := by
  intro r hr
  change r ∈ (born w c input starts f).directory.records at hr
  rw [directory] at hr
  change r ∈ (Paid.rows w).map (RecordCode.read (PaidBinding.fields w c 0 0 (source w c starts))) at hr
  rw [Paid.read_rows,PaidBox.decode,List.map_append,List.mem_append] at hr
  rcases hr with hr | hr
  · rw [List.mem_append] at hr
    rcases hr with hr | hr
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hq
      exact ⟨trivial,trivial⟩
    · simp only [List.map_cons,List.map_nil,List.mem_singleton] at hr
      subst r
      exact ⟨by change 0 < 1; decide,trivial⟩
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact ⟨trivial,trivial⟩

end PaidSite

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
  {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
  (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
  (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
  (binName : S → ℕ) (position : e.Entry → ℕ)

private noncomputable abbrev L := (output e p bin perm positive first q).layout

variable {ns ne np : ℕ} (siteID : (L e p bin perm positive first q).Site ↪ Fin ns)
  (edgeID : (L e p bin perm positive first q).Edge ↪ Fin ne) (portID : P ↪ Fin np)
  (old : p.layout.Site → Site) (cuts : p.layout.Site → List Slice)

/-- The actual successor programs of every old or new site have valid box
ordinals and profile widths whenever the inherited programs do. -/
theorem roundSites_schema (ho : ∀ v, (old v).Schema) (v : (L e p bin perm positive first q).Site) :
    (roundSites e p bin perm positive first q binName position siteID edgeID portID old cuts v).Schema := by
  change SiteShape e p S at v
  rcases v with oldV | ⟨a,(_ | t | ⟨i,v⟩)⟩
  · exact (old oldV).schema_retain (ho _) _ _
  · let s := originSite e p bin perm positive first q a siteID edgeID portID
    let x := originWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID)
    have hr : s.rows = (origin m first).map (RecordCode.read x) := by
      simp [s,originSite,Site.rows,emitted,BankJoint.rows,x]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr] at h
    exact ⟨refs_of_empty [] _ (origin_blocks x first []) _ h,origin_read_widthOK m x first r h⟩
  · let s := terminalSite e p bin perm positive first q a siteID edgeID portID binName t
    let x := terminalWords e (InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID) t
    let tail := hookRows e p bin perm positive first q a siteID edgeID portID binName t
    have hr : s.rows = (terminal m).map (RecordCode.read x) ++ tail := by
      simp [s,terminalSite,Site.rows,emitted,BankJoint.rows,x,tail]; rfl
    intro r h
    change r ∈ s.rows at h
    rw [hr,List.mem_append] at h
    rcases h with h | h
    · exact ⟨refs_of_empty [] _ (terminal_blocks x []) _ h,terminal_read_widthOK m x r h⟩
    · obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
      exact ⟨trivial,trivial⟩
  · exact PaidSite.born_schema _ _ _ _ _

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerPhysical

/-! # Reading a retained site's actual clipped command from the two public directories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals Shortening.StaticRows Shortening.CombiningStep
open CellAddressCircuit CellAddressPhysical ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D m s old np seeds C C' d d' k k' w : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {σ : Type*} [Fintype σ]
variable (oldF : CellAddressCircuit.Fields s old np C d k w σ)
variable (newF : CellAddressCircuit.Fields (siteCapacity e s seeds) (edgeCapacity e old seeds) np C' d' k' w σ)
variable (cut : Frame σ ((Fin old × Band D) × CutCircuit.Result × Fin w))
variable (work extent : Fin s → Fin w → σ)
variable (occupied : Fin old → σ) (portUsed : Fin np → Bool) (successor : Fin (edgeCapacity e old seeds) → σ)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
variable (binName : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (siteID : p.layout.Site ↪ Fin s) (oldID : p.layout.Edge ↪ Fin old) (portID : P ↪ Fin np) (seed : A ↪ Fin seeds)
local notation3 "G" => (output e p bin perm positive first q).layout
local notation3 "nextSite" => siteRows e p siteID seed
local notation3 "nextID" => outputRows e p bin perm positive first q oldID seed
local notation3 "src" => inputs e oldF newF cut work extent occupied portUsed successor
local notation3 "F" => tableFields e oldF occupied portUsed successor
variable {x : σ → Bool} (oldData : Views.EndpointData p.layout oldF siteID oldID portID x)
variable (newData : Views.EndpointData (output e p bin perm positive first q).layout newF
  (siteRows e p siteID seed) (outputRows e p bin perm positive first q oldID seed) portID x)
variable (oldFits : ∀ v, incoming p.layout v < 2^w) (newFits : ∀ v, incoming (output e p bin perm positive first q).layout v < 2^w)
variable (states : p.layout.Site → Site)
variable (workRead : ∀ v, value (x ∘ work (siteID v)) = (states v).work)
variable (extentRead : ∀ v, value (x ∘ extent (siteID v)) = (states v).size)
variable (cuts : ∀ z b a, value (fun j => cut.eval x ((oldID z,b),a,j)) =
  a.read (priorDescriptor (m := m) p bin perm binName z b))
variable (success : ∀ i, x (successor i) = true ↔ i ∈ Set.range (outputRows e p bin perm positive first q oldID seed))

local notation3 "st" => (table e oldF newF cut work extent).eval x

omit [NeZero D] [Field K] [Fintype P] [Fintype σ] in
include oldData in
/-- The source-first name of a real local interval points to its actual owner. -/
theorem named_pointer (v : p.layout.Site) (r : LayerRow p v) :
    value (x ∘ oldF.ptr (endpoint (name p oldID portID v r))) = (oldF.sites (siteID v)).val := by
  rcases r with ⟨z,b⟩ | u
  · change value (x ∘ oldF.ptr (edgeEnd (oldID z.val) (decide (p.layout.src z.val = v)))) = _
    by_cases h : p.layout.src z.val = v
    · simpa [edgeEnd,h] using oldData.src z.val
    · have hd := z.property.resolve_left h
      simpa [edgeEnd,h,hd] using oldData.dst z.val
  · change value (x ∘ oldF.ptr (.inr (portID u.val))) = _
    simpa only [u.property] using oldData.attach u.val

/-- Numeric values emitted at a fixed rectangle slot by the assembled sparse reader. -/
noncomputable def readArgs (r : Row old D np) (a : Arg) := value (fun j => (src).eval x (r,.inr (.inr (a,j))))

omit [NeZero D] in
private theorem readArgs_eq (r : Row old D np) (a : Arg) :
    readArgs e oldF newF cut work extent occupied portUsed successor (x := x) r a = argValue e F st r a := by
  simp only [readArgs,inputs,Frame.subst_eval,source_value]

local notation3 "args" => readArgs e oldF newF cut work extent occupied portUsed successor (x := x)
local notation3 "sl" => layerSlice e p bin perm binName positive first q

omit [NeZero D] [Fintype P] in
include oldData workRead extentRead in
private theorem site_prefixes (v : p.layout.Site) (r : LayerRow p v) :
    args (name p oldID portID v r) .work = (states v).work ∧
    args (name p oldID portID v r) .extent = (states v).size := by
  let u := endpoint (name p oldID portID v r)
  have hu := named_pointer oldF p siteID oldID portID oldData v r
  have hw := prefix_value oldF work x (siteID v) u hu
  have ht := prefix_value oldF extent x (siteID v) u hu
  simp only [readArgs_eq,argValue,tableFields,Function.comp_def,table,Frame.withInput_eval_inr,parallelFrame_eval_inr,
    parallelFrame_eval_inl]
  exact ⟨hw.trans (workRead v),ht.trans (extentRead v)⟩

set_option maxHeartbeats 1800000 in
set_option backward.isDefEq.respectTransparency false in
include oldData newData oldFits newFits cuts success in
private theorem slice_args (v : p.layout.Site) (r : LayerRow p v) :
    let nr := name p oldID portID v r
    let slice := sl v oldID nextID portID r
    args nr .oldBase + args nr .clip = slice.oldStart ∧
      args nr .newBase = slice.newStart ∧ args nr .width = slice.width := by
  intro nr slice
  rcases r with ⟨z,b⟩ | u
  · let side := decide (p.layout.src z.val = v)
    let new := oldBandWire e p bin perm positive first q v z b
    let desc := priorDescriptor (m := m) p bin perm binName z.val b
    let sel := (z.val,b) ∈ (partition p.layout bin perm m).selected
    have hs : x (successor (bandCandidate e seeds 0 (oldID z.val) b)) = true ↔ sel :=
      (success _).trans (candidate_zero e p bin perm positive first q oldID seed z.val b)
    let address : End (edgeCapacity e old seeds) np :=
      if sel then edgeEnd (bandCandidate e seeds (if side then 0 else 1) (oldID z.val) b) true
      else edgeEnd (bandCandidate e seeds 2 (oldID z.val) b) side
    have addr : address = edgeEnd (nextID new.val) (decide ((G).src new.val = .inl v)) :=
      chosen_end e p bin perm positive first q oldID seed v z b
    have hn : value (fun j => (Views.frame newF).eval x (.inl address,j)) = wireStart G nextID portID (.inl v) new := by
      rw [addr]
      exact Views.incident_value G newF nextSite nextID portID newData newFits (.inl v) new
    have ho := Views.incident_value p.layout oldF siteID oldID portID oldData oldFits v z
    have hc : value (fun j => cut.eval x ((oldID z.val,b),.start,j)) = desc.localStart := cuts z.val b .start
    have hw : value (fun j => cut.eval x ((oldID z.val,b),.span,j)) = desc.span := cuts z.val b .span
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inl,hs]
    refine ⟨congrArg₂ (· + ·) ho hc,?_,hw⟩
    by_cases hsel : sel <;> simpa only [address,hsel,ite_true,ite_false,side,new] using hn
  · have ho := Views.attached_value p.layout oldF siteID oldID portID oldData oldFits v u
    have hn := Views.attached_value G newF nextSite nextID portID newData newFits (.inl v)
      (portOfOld e p bin perm positive first q v u)
    simp only [nr,slice,layerSlice,readArgs_eq,name,Function.Embedding.coeFn_mk,argValue,endpoint,tableFields,
      table,Function.comp_def,Frame.withInput_eval_inr,Frame.withInput_eval_inl,parallelFrame_eval_inr,parallelFrame_eval_inl,
      Sum.elim_inr,Nat.add_zero]
    exact ⟨ho,hn,oldData.port u.val⟩

include oldData newData oldFits newFits workRead extentRead cuts success in
/-- The emitted command is precisely the site's genuine retained clipped record, in
its immutable local coordinates. -/
theorem input_command (v : p.layout.Site) (r : LayerRow p v) :
    command (args (name p oldID portID v r)) =
    (sl v oldID nextID portID r).record (states v) := by
  have hh := site_prefixes e oldF newF cut work extent occupied portUsed successor p siteID oldID portID oldData states
    workRead extentRead v r
  have hv := slice_args e oldF newF cut work extent occupied portUsed successor p bin perm binName positive first q
    siteID oldID portID seed oldData newData oldFits newFits cuts success v r
  dsimp only at hv
  simp only [command,Slice.record,hh.1,hh.2,hv.1,hv.2.1,hv.2.2]

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerCuts

/-! # Genuine source of the old interval lengths and starts

The physical cut pass runs on the old sparse names and uses their dense order.
Its start and span columns are exactly those of the saved presentation consumed
by the subsequent combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open Crossing Shortening Shortening.SeedIntervals CutCircuit DirectoryCircuit ParseBatchSort VPVNP.VerifierNetwork
open scoped Classical

variable {D M m : ℕ} [NeZero D] {K P : Type*} {A : Type} {bits : P → ℕ} (pack : Pack D P bits K)
variable (slot : pack.layout.Edge ↪ Fin M) (bin : pack.layout.Edge → Option A)
variable (perm : Fin D → Equiv.Perm A)

/-- Renaming a bin changes neither the clipped start, the span, nor the selected ordinal. -/
theorem live_prior (sourceName name : A → ℕ) (z : pack.layout.Edge) (b : Band D) (r : CutCircuit.Result) :
    r.read (liveDescriptor pack.layout slot bin perm m sourceName z b) =
    r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name
      (Names.denseSlot pack.layout slot z) b) := by
  have label : denseBin pack.layout slot bin (Names.denseSlot pack.layout slot z) = bin z := by simp [denseBin]
  cases hz : bin z with
  | none =>
    rw [live_frozen _ _ _ _ _ _ z hz b]
    unfold priorDescriptor
    split
    · rfl
    · rename_i a h
      cases h.symm.trans (label.trans hz)
  | some a =>
    rw [live_charged _ _ _ _ _ _ z a hz b]
    unfold priorDescriptor
    split
    · rename_i h
      cases h.symm.trans (label.trans hz)
    · rename_i c h
      obtain rfl := Option.some.inj (h.symm.trans (label.trans hz))
      cases r <;> rfl

/-- The clipped public operand frame for all dense-save sites is fixed before the
old layout, private tables, placement and branch are supplied. -/
theorem exists_priorFrame (D m : ℕ) [NeZero D] (hm : 0 < m) :
    ∃ C E : ℕ, ∀ (M k w : ℕ) {A : Type} {σ : Type*} [Fintype A] [Fintype σ]
      (p : PublicPopulation.Pins (Fin M) σ k w) (code : A ↪ Fin (2^k)) (perm : Fin D → Equiv.Perm A),
      ∃ f : Frame σ ((Fin M × Band D) × CutCircuit.Result × Fin w),
        f.size ≤ (PublicPopulation.offsets p).size +
          PoolCircuit.scatterCost (Fintype.card A) M D C E k w +
          M*Fintype.card (Band D)*(48*w)+1+M*Fintype.card (Band D)*(3300*(w+1)^2) ∧
        ∀ {K P : Type*} {bits : P → ℕ} (pack : Pack D P bits K) (slot : pack.layout.Edge ↪ Fin M)
          (bin : pack.layout.Edge → Option A) (name : A → ℕ) (x : σ → Bool),
          PublicPopulation.Represents p pack.layout bin slot code x →
          (∀ a, count pack.layout bin a < 2^w) → (∀ z, value (x ∘ p.width (slot z)) = pack.layout.width z) →
          ∀ z b r, value (fun j => f.eval x ((denseRows pack.layout slot z,b),r,j)) =
            r.read (priorDescriptor (m := m) (densePack pack slot) (denseBin pack.layout slot bin) perm name z b) := by
  obtain ⟨C,E,frames⟩ := live_cut_frames D m hm
  refine ⟨C,E,?_⟩
  intro M k w A σ _ _ p code perm
  obtain ⟨f,hf,he⟩ := frames M k w p code perm
  refine ⟨f,hf,?_⟩
  intro K P bits pack slot bin name x rep cap widths z b r
  obtain ⟨u,rfl⟩ := (Names.denseSlot pack.layout slot).surjective z
  have h := (he pack.layout bin slot x rep cap widths u b r).trans
    (live_prior (m := m) pack slot bin perm (fun a => (code a).val) name u b r)
  simpa [denseRows] using h

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBankBirthScalarLimits

/-! # A numerical scalar bound uniform over fresh crossing-site templates -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing CellSparse Shortening Shortening.CombiningStep Shortening.SeedIntervals Shortening.StaticRows
  InheritedProfile BankSite BankJoint BankCharges BankPacket
open scoped Classical

variable {D m : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)

/-- Fixed maximum arithmetic coefficient of the frozen record tape, over every
first spoke and every physical site of the paid identity. -/
noncomputable def birthWordCoefficient :=
  Finset.univ.sup fun t : Fin D × Bool => Finset.univ.sup fun v : TemplateSite e => wordCoefficient e t v

/-- The two data-dependent arguments are the expanded tile load and the old
bin population. The latter covers the untrimmed ordinals of empty hook rows. -/
noncomputable def birthScalarLimit (M B : ℕ) :=
  3 + birthWordCoefficient e*(birthCapacity e M+1) + 2*birthCapacity e M + 2*B + 1

/-- All fixed-record fields are controlled by the same template constant. -/
theorem birthFrozen_le (t : Fin D × Bool) (v : TemplateSite e) (M B : ℕ) :
    wordCoefficient e t v * (birthCapacity e M+1) ≤ birthScalarLimit e M B := by
  have h : wordCoefficient e t v ≤ birthWordCoefficient e :=
    (Finset.le_sup (f := fun u : TemplateSite e => wordCoefficient e t u) (Finset.mem_univ v)).trans
      (Finset.le_sup (f := fun a : Fin D × Bool => Finset.univ.sup fun u : TemplateSite e => wordCoefficient e a u)
        (Finset.mem_univ t))
  have hc := Nat.mul_le_mul_right (birthCapacity e M+1) h
  unfold birthScalarLimit
  omega

/-- Numeric raw record bounds cover the marked integer tape, including the
fixed opcode of a profile command. -/
theorem birthScalar_of_records (M B : ℕ) (s : Site)
    (h : ∀ r ∈ s.rows, Packet.RecordFields r (birthScalarLimit e M B)) :
    s.ScalarBound (birthScalarLimit e M B) := by
  intro x hx
  apply (s.scalarBound_of_recordFields h x hx).trans
  unfold birthScalarLimit
  omega

variable [NeZero D] {P S : Type} [Fintype P] {bits : P → ℕ} [Fintype S] (p : Pack D P bits K)
    (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
    (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    {T : Type*} (tile : (output e p bin perm positive first q).layout.Site → T) (prior payload : p.layout.Site → ℕ)
    (M : ℕ) (cap : BirthTileCap e p bin perm positive first q tile prior payload M) (hm : 0 < m)
    (a : S) {ns ne np : ℕ} (siteID : (output e p bin perm positive first q).layout.Site ↪ Fin ns)
    (edgeID : (output e p bin perm positive first q).layout.Edge ↪ Fin ne) (portID : P ↪ Fin np)
local notation3 "raw₀" => InheritedProfile.raw e p bin perm positive first q a siteID edgeID portID

include cap hm in
/-- Every public field of the actual origin at birth fits the common scalar
bound, before placement and regardless of the size of a zero-width selector. -/
theorem origin_scalarBound (B : ℕ) :
    (originSite e p bin perm positive first q a siteID edgeID portID).ScalarBound (birthScalarLimit e M B) := by
  apply birthScalar_of_records
  intro r hr
  simp only [originSite,Site.rows,List.reverse_singleton,List.flatten_cons,List.flatten_nil,List.append_nil] at hr
  change r ∈ (format e first (.inl ())).2.map (RecordCode.read (originWords e raw₀)) at hr
  exact (emitted_recordFields e first (.inl ()) (originWords e raw₀) (birthCapacity e M)
    (fun i => birthPrepared_le e p bin perm positive first q tile prior payload M cap a siteID edgeID portID
      hm (pin e (.inl ()) i)) r hr).mono (birthFrozen_le e first (.inl ()) M B)

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSubdivisionGateSource

/-! # Boolean source operands for the actual sparse subdivision commands -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Subdivision.Gates

open CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0056 (eqWord eqWord_eval eqWord_size)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)

/-- Physical widths, endpoint pointers, live flags and retained work-prefix lookups. -/
structure Fields (m np extra d d' w : ℕ) (σ : Type*) where
  /-- Cable widths, with zero in every unoccupied slot. -/
  edgeWidth : Fin m → Fin w → σ
  /-- Exterior widths, with zero in every unoccupied slot. -/
  portWidth : Fin np → Fin w → σ
  /-- Old endpoint owners, used to suppress the second record of a loop. -/
  oldPtr : End m np → Fin d → σ
  /-- Successor endpoint owners in the new site directory. -/
  newPtr : End ((extra+1)*m) np → Fin d' → σ
  /-- Actual old incidence starts, including the loop prefix. -/
  oldView : End m np → Fin w → σ
  /-- Actual new incidence starts. -/
  newView : End ((extra+1)*m) np → Fin w → σ
  /-- Live successor cable rows, including zero-width cables. -/
  present : Fin ((extra+1)*m) → σ
  /-- Work prefix returned by batched lookup on the old endpoint's site. -/
  work : End m np → Fin w → σ
  /-- Full old site extent returned by the same lookup. -/
  extent : End m np → Fin w → σ

variable {m np extra d d' w : ℕ} {σ : Type*} [Fintype σ] (F : Fields m np extra d d' w σ)

/-- Width wires of the old argument supplied by one retained candidate. -/
def widthPins : Old m np → Fin w → σ := Sum.elim (F.edgeWidth ∘ Prod.fst) F.portWidth

private def positive (r : Old m np) : Expr σ :=
  .not (eqWord (fun j => .input (widthPins F r j)) (fun _ => .const false))

private def distinct (i : Fin m) : Expr σ := .not (eqWord
  (fun j => .input (F.oldPtr (Layer.edgeEnd i true) j))
  (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)))

private def enable : Row m np extra → Expr σ
  | .inl (.inl (i,false)) => .and (positive F (.inl (i,false))) (distinct F i)
  | .inl r => positive F r
  | .inr (e,j) => .input (F.present (hop e j.succ))

/-- The old cable's actual last reserved hop exists on a long route. -/
def long (x : σ → Bool) : Old m np → Bool
  | .inl (i,_) => x (F.present (hop i (Fin.last extra)))
  | .inr _ => false

private def fetch {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) : Expr σ :=
  match r with
  | .inl (i,false) => mux (.input (F.present (hop i (Fin.last extra))))
      (.input (pins (oldTarget (.inl (i,false)) true) j)) (.input (pins (oldTarget (.inl (i,false)) false) j))
  | _ => .input (pins (oldTarget r false) j)

omit [Fintype σ] in
private theorem fetch_eval {b : ℕ} (pins : End ((extra+1)*m) np → Fin b → σ)
    (r : Old m np) (j : Fin b) (x : σ → Bool) :
    (fetch F pins r j).eval x = x (pins (oldTarget r (long F x r)) j) := by
  rcases r with ⟨i,side⟩ | p
  · cases side <;> cases h : x (F.present (hop i (Fin.last extra))) <;>
      simp [fetch,long,oldTarget,mux_eval,StatementCircuit.Expr.eval,h]
  · rfl

private def args (row : Row m np extra) (j : Fin w) : Layer.Arg → Expr σ :=
  match row with
  | .inl r => fun
    | .work => .input (F.work (oldEnd r) j)
    | .extent => .input (F.extent (oldEnd r) j)
    | .clip => .const false
    | .oldBase => .input (F.oldView (oldEnd r) j)
    | .newBase => fetch F F.newView r j
    | .width => .input (widthPins F r j)
  | .inr (e,k) => fun
    | .work | .extent | .clip => .const false
    | .oldBase => .input (F.newView (relayLeft e k) j)
    | .newBase => .input (F.newView (relayRight e k) j)
    | .width => .input (F.edgeWidth e j)

private def expr : Row m np extra × Layer.Column d' w → Expr σ
  | (r,.inl ()) => enable F r
  | (.inl r,.inr (.inl j)) => fetch F F.newPtr r j
  | (.inr (e,k),.inr (.inl j)) => .input (F.newPtr (relayLeft e k) j)
  | (r,.inr (.inr (a,j))) => args F r j a

/-- One sparse endpoint/relay operand row for each public rectangle position. -/
noncomputable def source : Frame σ (Row m np extra × Layer.Column d' w) := (Frame.initial id).step (expr F)

/-- The fixed rowwise selectors and width tests have linear word cost per output pin. -/
theorem source_size : (source F).size ≤
    Fintype.card (Row m np extra)*(1+d'+6*w)*(30*(d+w)+18) := by
  have hp (r : Old m np) : (positive F r).size ≤ 30*w+4 := by
    have h := eqWord_size (fun j => StatementCircuit.Expr.input (widthPins F r j))
      (fun _ => .const false) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [positive,StatementCircuit.Expr.size]; omega
  have hd (i : Fin m) : (distinct F i).size ≤ 30*d+4 := by
    have h := eqWord_size (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd i true) j))
      (fun j => .input (F.oldPtr (Layer.edgeEnd i false) j)) (fun _ => le_rfl) (fun _ => le_rfl)
    simp only [distinct,StatementCircuit.Expr.size]; omega
  have bound (i : Row m np extra × Layer.Column d' w) : (expr F i).size ≤ 30*(d+w)+18 := by
    rcases i with ⟨(⟨e,side⟩ | p) | ⟨e,k⟩,c⟩
    all_goals rcases c with u | j | ⟨a,j⟩
    all_goals try cases u
    all_goals first | cases side <;> cases a | cases side | cases a | skip
    all_goals simp only [expr,enable,args,fetch,mux,StatementCircuit.Expr.size]
    all_goals try (have hf := hp (.inl (e,false)); have ht := hp (.inl (e,true)); have he := hd e; omega)
    all_goals try (have hh := hp (.inr p); omega)
  have h := Frame.step_size_le (Frame.initial (id : σ → σ)) (expr F) (30*(d+w)+18) bound
  have ha : Fintype.card Layer.Arg = 6 := by decide
  simpa only [source,Frame.initial_size,Nat.zero_add,Layer.Column,Fintype.card_prod,Fintype.card_sum,
    Fintype.card_unit,Fintype.card_fin,ha,Nat.add_assoc] using h

omit [Fintype σ] in
private theorem positive_eval (r : Old m np) (x : σ → Bool) :
    (positive F r).eval x = true ↔ 0 < value (x ∘ widthPins F r) := by
  have h := eqWord_eval (fun j => StatementCircuit.Expr.input (widthPins F r j)) (fun _ => .const false) x
  simp only [wordValue,StatementCircuit.Expr.eval,zero_value] at h
  simpa only [positive,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,Nat.pos_iff_ne_zero,Function.comp_def] using not_congr h

omit [Fintype σ] in
private theorem distinct_eval (e : Fin m) (x : σ → Bool) :
    (distinct F e).eval x = true ↔
      value (x ∘ F.oldPtr (Layer.edgeEnd e true)) ≠ value (x ∘ F.oldPtr (Layer.edgeEnd e false)) := by
  have h := eqWord_eval (fun j => StatementCircuit.Expr.input (F.oldPtr (Layer.edgeEnd e true) j))
    (fun j => .input (F.oldPtr (Layer.edgeEnd e false) j)) x
  simpa only [distinct,StatementCircuit.Expr.eval,Bool.not_eq_true',Bool.eq_false_iff,wordValue,
    Function.comp_def] using not_congr h

/-- Exact sparse row acceptance for any input bit assignment. -/
theorem source_enable (r : Row m np extra) (x : σ → Bool) :
    (source F).eval x (r,.inl ()) = true ↔ r.elim (fun z => 0 < value (x ∘ widthPins F z) ∧
      z.elim (fun p => p.2 = true ∨ value (x ∘ F.oldPtr (Layer.edgeEnd p.1 true)) ≠
        value (x ∘ F.oldPtr (Layer.edgeEnd p.1 false))) (fun _ => True))
      (fun p => x (F.present (hop p.1 p.2.succ)) = true) := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with (⟨e,side⟩ | p) | ⟨e,k⟩
  · cases side <;> simp [source,expr,ini,enable,StatementCircuit.Expr.eval,positive_eval,distinct_eval]
  · simp [source,expr,ini,enable,positive_eval]
  · simp [source,expr,enable,StatementCircuit.Expr.eval]

/-- Pointer of the newly selected endpoint, or the true predecessor's relay destination. -/
def owner (x : σ → Bool) (r : Row m np extra) : ℕ :=
  value (x ∘ F.newPtr (r.elim (fun a => oldTarget a (long F x a)) (fun p => relayLeft p.1 p.2)))

/-- The actual returned ownership field agrees with the successor endpoint table. -/
theorem source_owner (r : Row m np extra) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inl j))) = owner F x r := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  cases r with
  | inl r => simp [source,expr,ini,owner,fetch_eval,Function.comp_def]
  | inr z => rcases z with ⟨e,k⟩; simp [source,expr,owner,StatementCircuit.Expr.eval,Function.comp_def]

/-- The scalar operands of the actual equality command. Relays have zero work
and both words are already in their one-copy physical incidence array. -/
def values (x : σ → Bool) : Row m np extra → Layer.Arg → ℕ
  | .inl r,.work => value (x ∘ F.work (oldEnd r))
  | .inl r,.extent => value (x ∘ F.extent (oldEnd r))
  | .inl r,.oldBase => value (x ∘ F.oldView (oldEnd r))
  | .inl r,.newBase => value (x ∘ F.newView (oldTarget r (long F x r)))
  | .inl r,.width => value (x ∘ widthPins F r)
  | .inr (e,j),.oldBase => value (x ∘ F.newView (relayLeft e j))
  | .inr (e,j),.newBase => value (x ∘ F.newView (relayRight e j))
  | .inr (e,_),.width => value (x ∘ F.edgeWidth e)
  | _,_ => 0

/-- Every output operand bit belongs to its selected field, including the dynamic last hop. -/
theorem source_value (r : Row m np extra) (a : Layer.Arg) (x : σ → Bool) :
    value (fun j => (source F).eval x (r,.inr (.inr (a,j)))) = values F x r a := by
  have ini : (Frame.initial (id : σ → σ)).eval x = x := funext fun i => Frame.initial_eval _ _ _
  rcases r with r | ⟨e,k⟩ <;> cases a <;>
    simp [source,expr,ini,args,values,fetch_eval,StatementCircuit.Expr.eval,Function.comp_def,zero_value]

end Packing.Inherited.Subdivision.Gates

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryFixed

/-! # Executing a fixed geometry gate table against the branch's sparse directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E S Orig : Type} [Fintype σ] [Fintype E] {C N M p d k w u : ℕ}

/-- A fixed gate table can be validated directly against the typed directory on
each input. Only the static reference operands must agree between branches.
Owner labels and numeric operands are evaluated by the shared source circuit. -/
theorem execute_fixed (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (H : ℕ) (refs : Fin M → Reference N E) (up : Frame σ (Pins N M k w E))
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w)
    (f : BroadcastFrame) (a : Stripe) (L : RoutingISA.Pins.Layout) (P : RoutingISA.Pins.ProcessorFields L)
    (l : GeometryOutput.Layout) (base start : ℕ) (src : Fin u → ℕ)
    (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (frameFits : f.Fits w (pub 0).val) (stripeFits : a.Fits f w (pub 0).val)
    (keysFit : C < 2^k) (sourceFit : l.dest+2^p < 2^w) (hd : 2^d ≤ 2^w)
    (header : H < 2^w) (one : 1 < 2^w)
    (D : SiteWords.Directory S Orig C) (pin : Orig → E)
    (nEq : N = D.words.length) (mEq : M = (D.referenceRows pin).length)
    (same : ∀ i, (cast (congrArg (fun n => Reference n E) nEq) (refs i)) =
      ((D.referenceRows pin).get (i.cast mEq)).2) :
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let t := compile (joint (source C p d up) (expression C d fit l.dest H refs)) pins
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up.eval input (.inr (.inr (.inr ()))) = true →
    (∀ i : Fin N, (D.words[i.val]?).map (fun z => (z.1.val,z.2)) =
      some (value (fun j => up.eval input (.inl (i,.inl j))),value (fun j => up.eval input (.inl (i,.inr j))))) →
    (∀ i : Fin M, value (fun j => up.eval input (.inr (.inl (i,j)))) =
      ((D.referenceRows pin).get (i.cast mEq)).1.val) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧ traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Buffers D (nEq ▸ fit) (mEq ▸ space) l.dest H (fun i => ((D.referenceRows pin).get i).2)
        (fun i => ((D.referenceRows pin).get i).1)
        (fun e => value fun j => up.eval input (.inr (.inr (.inl (e,j))))) (readings mz) π ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  subst N
  subst M
  have refs_eq : refs = fun i => ((D.referenceRows pin).get i).2 := funext same
  subst refs
  intro input t layout physical valid words owners
  have both i := words i
  simp only [List.getElem?_eq_getElem (Fin.isLt _),Option.map_some,Option.some.injEq,Prod.mk.injEq] at both
  exact execute_buffers D fit space H _ _ up pub mac s m f a L P l base start src pins x frameFits
    stripeFits keysFit sourceFit hd header one layout physical valid (fun i => (both i).1.symm)
    (fun i => (both i).2.symm) owners

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryBoundaries

/-! # The exclusive end address and static report width of each sparse cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open CellSparse CellSparse.Packet
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0303 (selected_eq)

variable {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
variable {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
variable {fit : C+D.words.length+C ≤ 2^p} {space : C+(coords (D.referenceRows pin).length).length+C ≤ 2^d}
variable {π : Equiv.Perm (Fin (2^p))}

/-- The actual stop marker is strictly after the start, and it is the exclusive
end of the native three-word descriptor interval, even for a cell with no sites. -/
theorem Buffers.descriptor_end
    (h : Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let bank := descriptorBank dest p
    let lo := Markers.start space c
    let hi := Markers.stop space c
    let r := sectionRange mem bank lo hi
    mem (bank+(2^d+lo.val)) < mem (bank+(2^d+hi.val)) ∧
      r.1+r.2 = bank+mem (bank+(2^d+hi.val)) := by
  intro bank lo hi r
  have len := (h.chunks c).1
  rw [selected_eq] at len
  change mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1 = _ at len
  simp only [List.length_append,List.length_cons,List.length_nil] at len
  change _ ∧ bank+mem (bank+(2^d+lo.val))+1+(mem (bank+(2^d+hi.val))-mem (bank+(2^d+lo.val))-1) = _
  omega

end CellPacketGeometry.Schema

namespace CellPacketGeometry.LiveWords

open CellSparse CellSparse.Packet

variable {E I Orig : Type} {s C : ℕ}

/-- The numeric report addresses come from the branch. The local prepass reads
their width from a public length-only table generated from the template. -/
def Template.reportWordCount (T : Template E I Orig s C) (c : Fin C) : ℕ :=
  1+((T.reports c).map fun row => 1+row.length).sum

/-- The length-only control gives the exact word count of the real report section. -/
theorem Template.reportWordCount_eq (T : Template E I Orig s C) (owner : Fin s → Fin C)
    (args : E → ℕ) (fields : Fin s → I → ℕ) (c : Fin C) :
    T.reportWordCount c = (fieldList vector ((T.directory owner args fields).reports c)).length := by
  simp [Template.reportWordCount,Template.directory,fieldList,vector,List.length_flatMap,List.map_map,
    Function.comp_def,Nat.add_comm]

end CellPacketGeometry.LiveWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCompleteRoutes

/-! # Accounting for every cable that crosses a physical cell boundary -/

namespace OAI
namespace Computability
namespace BorderVNP

open Cover Crossing Epoch Shortening
open scoped Classical BigOperators

variable {D d : ℕ} {P I : Type} [Fintype I] {K : Type*} {bits : P → ℕ} {L : ℝ}

/-- Every cable with different reduced endpoint addresses is active on this route. -/
def Cover.SiteRoutes.CoversCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c)) → s.active c

/-- The active mask is precisely the set of cables between different reduced endpoint addresses. -/
def Cover.SiteRoutes.ExactCrossings {p : Pack D P bits K} (s : SiteRoutes p I d L) : Prop :=
  ∀ c, s.active c ↔ reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))

/-- All cables with distinct surface endpoints belong to the physical charge mask. -/
def Shortening.PlacedPack.CoversCrossings (p : PlacedPack D P bits K I d) : Prop :=
  ∀ c, p.site (p.pack.layout.src c) ≠ p.site (p.pack.layout.dst c) → p.charged c

/-- For an exact boundary the sum of all crossing cable widths is precisely the measured nonlocal width. -/
theorem Cover.SiteRoutes.intercellWidth_eq {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (mask : s.ExactCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) = s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_congr rfl
  intro c _
  by_cases h : s.active c
  · simp [h,(mask c).mp h]
  · simp [h,mt (mask c).mpr h]

/-- On a complete route the measured active width pays for all actual cables that cross its cells. -/
theorem Cover.SiteRoutes.intercellWidth_le {p : Pack D P bits K} (s : SiteRoutes p I d L)
    (complete : s.CoversCrossings) :
    (Diagonal.ExternalSew.intercellWidth p.layout (fun v => reduceMove d (s.origin v)) : ℝ) ≤ s.nonlocalWidth := by
  unfold Diagonal.ExternalSew.intercellWidth testedWidth SiteRoutes.nonlocalWidth
  push_cast
  apply Finset.sum_le_sum
  intro c _
  by_cases h : reduceMove d (s.origin (p.layout.src c)) ≠ reduceMove d (s.origin (p.layout.dst c))
  · simp [h,complete c h]
  · simp only [h,ite_false]
    split_ifs <;> positivity

end BorderVNP
end Computability
end OAI

end
