module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0303
public import OAI.Computability.BorderVNP.PlaneProof.S0365
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0347

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFinalTieActive

/-! # Active rows and real owners of the final incidence-binding table

Every present cable or port contributes a record even when its word width is zero.
Only the duplicated destination of a self-loop is suppressed. The physical owner
of each surviving record is its final site's pointer, before cell grouping.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalTies

open Crossing Shortening.PublicCapacity Subdivision CellAddressCircuit ParseBatchSort
open scoped Classical

variable {ns m np C d k w : ℕ} {σ : Type*} (F : CellAddressCircuit.Fields ns m np C d k w σ)
variable (occupied : Fin m → σ) (portUsed : Fin np → Bool)

/-- The final row enable test on the physical directory, independently of its width. -/
noncomputable def enabled (x : σ → Bool) : Subdivision.Gates.Old m np → Bool
  | .inl (e,side) => x (occupied e) && (side || decide
      (value (x ∘ F.ptr (Layer.edgeEnd e true)) ≠ value (x ∘ F.ptr (Layer.edgeEnd e false))))
  | .inr u => portUsed u

/-- The actual sparse site code that owns the final absolute binding record. -/
def owner (x : σ → Bool) (r : Subdivision.Gates.Old m np) : ℕ := value (x ∘ F.ptr (Subdivision.Gates.oldEnd r))

/-- Present, nonduplicated physical row with a particular final-site pointer. -/
noncomputable def atKey (x : σ → Bool) (key : ℕ) (r : Subdivision.Gates.Old m np) : Bool :=
  enabled F occupied portUsed x r && decide (owner F x r = key)

variable {D : ℕ} {P : Type*} {bits : P → ℕ} {N : Network D P bits}
variable (rows : Rows ⟨ns,m⟩ N) (portID : P ↪ Fin np)
variable {x : σ → Bool} (data : Views.EndpointData N F rows.site rows.edge portID x)
variable (used : ∀ i, x (occupied i) = true ↔ i ∈ Set.range rows.edge)
variable (ports : ∀ i, portUsed i = true ↔ i ∈ Set.range portID)

include data in
/-- Every genuine physical row's owner bits are the actual final-site pointer. -/
theorem incidence_owner (v : N.Site) (r : Placement.Row N v) :
    owner F x (Subdivision.Gates.nameOld rows portID v r) = (F.sites (rows.site v)).val := by
  rcases r with e | p
  · change value (x ∘ F.ptr (Layer.edgeEnd (rows.edge e.val) (decide (N.src e.val=v)))) = _
    by_cases h : N.src e.val = v
    · rw [decide_eq_true h]
      exact (data.src e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) h)
    · rw [decide_eq_false h]
      exact (data.dst e.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) (e.property.resolve_left h))
  · exact (data.attach p.val).trans (congrArg (fun u => (F.sites (rows.site u)).val) p.property)

include data used ports in
/-- True presence is exactly membership in the stable names of all real site incidences. -/
theorem enabled_iff (t : Subdivision.Gates.Old m np) :
    enabled F occupied portUsed x t = true ↔ ∃ v, ∃ r : Placement.Row N v, Subdivision.Gates.nameOld rows portID v r = t := by
  rcases t with ⟨i,side⟩ | i
  · simp only [enabled,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,used]
    constructor
    · rintro ⟨⟨e,rfl⟩,hs⟩
      cases side
      · have diff := hs.resolve_left (by decide)
        have ne : N.src e ≠ N.dst e := fun eqn =>
          diff ((data.src e).trans ((congrArg (fun v => (F.sites (rows.site v)).val) eqn).trans (data.dst e).symm))
        refine ⟨N.dst e,.inl ⟨e,.inr rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.dst e)) = _
        rw [decide_eq_false ne]
      · refine ⟨N.src e,.inl ⟨e,.inl rfl⟩,?_⟩
        change Sum.inl (rows.edge e,decide (N.src e=N.src e)) = _
        simp
    · rintro ⟨v,e | p,h⟩
      · change Sum.inl (rows.edge e.val,decide (N.src e.val=v)) = Sum.inl (i,side) at h
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inl.inj h)
        refine ⟨⟨e.val,rfl⟩,?_⟩
        by_cases src : N.src e.val=v
        · exact .inl (decide_eq_true src)
        · refine .inr (fun eqn => src ?_)
          have same := (data.src e.val).symm.trans (eqn.trans (data.dst e.val))
          exact (rows.site.injective (F.sites.injective (Fin.ext same))).trans (e.property.resolve_left src)
      · cases h
  · change portUsed i = true ↔ _
    rw [ports]
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨N.attach u,.inr ⟨u,rfl⟩,rfl⟩
    · rintro ⟨v,e | p,h⟩
      · cases h
      · exact ⟨p.val,Sum.inr.inj h⟩

include data used ports in
/-- The stable physical owner test selects exactly the names incident to that site. -/
theorem atKey_iff (v : N.Site) (t : Subdivision.Gates.Old m np) :
    atKey F occupied portUsed x (F.sites (rows.site v)).val t = true ↔
      ∃ a, Subdivision.Gates.nameOld rows portID v a = t := by
  rw [atKey,Bool.and_eq_true,decide_eq_true_eq,enabled_iff F occupied portUsed rows portID data used ports]
  constructor
  · rintro ⟨⟨u,r,rfl⟩,key⟩
    obtain rfl := rows.site.injective (F.sites.injective (Fin.ext ((incidence_owner F rows portID data u r).symm.trans key)))
    exact ⟨r,rfl⟩
  · rintro ⟨r,rfl⟩
    exact ⟨⟨v,r,rfl⟩,incidence_owner F rows portID data v r⟩

end Packing.Inherited.FinalTies

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBirthCases

/-! # The original or fixed-template source of every private birth box

Every saved output host is either a retained input host or was created by a
real subdivision or paid sewing step. A fresh relay, origin or terminal has
no factor box. A fresh paid host has precisely the singleton one-copy factor
of its designated site in the fixed paid identity.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited
open Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 1600000
set_option maxRecDepth 2200

variable {D m : ℕ} {K : Type} [Field K] (e : PaidIdentity K D m) (number : e.Entry → ℕ)

/-- The complete list of boxes permitted at a newly born host of a physical step. -/
def FreshBoxes (s : Site) : Prop :=
  s.boxes = [] ∨ ∃ a : Fin e.count, ∃ v : (e.net a).Site, s.boxes = [[PaidBox.tableFactor e number a v]]

/-- The intrinsic program at a new host reads only its own finite bank.
Its factor list records whether the host contributes a paid table. -/
def FreshBirth (s : Site) : Prop := s.Local ∧ FreshBoxes e number s

variable {k d d' : ℕ} [NeZero D] {P I B : Type} [Fintype P] [Fintype I] [Fintype B]
    {bits : P → ℕ} {child : Fin k → PlacedPack D P bits K I d}
    (s : Stage m B d' child) (q : s.Index e) (old : ∀ j, Site.Programs (child j).pack.layout)
    {ns ne np : ℕ} (siteID : (s.result e q).pack.layout.Site ↪ Fin ns)
    (edgeID : (s.result e q).pack.layout.Edge ↪ Fin ne) (portID : (Fin k × P) ↪ Fin np)
    (seed : ((I → Deck (d'+1)) × B) → ℕ)

namespace Stage

/-- Classify every output site of one selected normalized crossing, before the second
cable sort. The returned old host is the real child at the indicated parallel address. -/
theorem privateBirthCases (v : (s.result e q).pack.layout.Site) :
    (∃ u, (normalizedStage e s q).site u = v) ∨
      FreshBirth e number (s.privatePrograms e q old siteID edgeID portID seed number v).birth := by
  rcases v with u | ⟨b,(_ | _ | ⟨a,v⟩)⟩
  · exact .inl ⟨u,rfl⟩
  · exact .inr ⟨InheritedProfile.origin_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID,.inl rfl⟩
  · exact .inr ⟨InheritedProfile.terminal_local e s.input s.label s.perm s.orient (0,false) q b siteID edgeID portID seed _,.inl rfl⟩
  · exact .inr ⟨PaidSite.physical_local e s.input s.label s.perm s.orient (0,false) q b a v edgeID portID number,
      .inr ⟨a,v,rfl⟩⟩

end Stage

namespace Program

variable {rounds : ℕ} {A : ℕ → Type*} {Bin : Fin rounds → Type} [∀ i, Fintype (Bin i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e} (F : Program (B := Bin) e view) (store : F.SaveNames) (rows : F.SiteRows) (number : e.Entry → ℕ)

/-- The second dense cable save transports the same classification to the state's
actual stable host. Its fresh boxes are still those of the selected public step. -/
theorem savePrivateBirthCases (i : Fin rounds) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (view (i.val+1) (F.advance i c q)).pack.layout.Site) :
    (∃ u, (F.siteStorage store i c q).site ((normalizedStage e (F.stage i c) q).site u) = v) ∨
      FreshBirth e number (F.savePrivatePrograms store rows number i c q old v).birth := by
  let st := F.stage i c
  let next := st.privatePrograms e q old (rows.sites i c q) (store.number i c q) (rows.ports (i.val+1)) (rows.seeds i) number
  obtain ⟨w,rfl⟩ := (F.siteStorage store i c q).site.surjective v
  rcases st.privateBirthCases e number q old _ _ _ _ w with ⟨u,he⟩ | h
  · exact .inl ⟨u,congrArg (F.siteStorage store i c q).site he⟩
  · exact .inr ((congrArg (FreshBirth e number)
      (carryPrivatePrograms_birth _ _ _ _ next w)).mpr h)

/-- Every actual normalized histogram site outside its retained original-host map
has an empty or fixed paid box table. -/
theorem replayPrivateBirthCases (n : ℕ) (hn : n ≤ rounds) (a : Leaves k (A 0) n)
    (initial : Site.Programs (parallelLeaves (fun x => (view 0 x).pack) n a).layout)
    (q : (F.system.histories n hn a).Index) (v : (view n (RowTrace.state F.system n hn a q)).pack.layout.Site) :
    (∃ u, (normalizedAncestry F (F.siteStorage store) n hn a q).site u = v) ∨
      FreshBirth e number (F.replayPrivatePrograms store rows number n hn a initial q v).birth := by
  induction n with
  | zero => exact .inl ⟨v,rfl⟩
  | succ n ih =>
    let hl := Nat.lt_of_succ_le hn
    let i : Fin rounds := ⟨n,hl⟩
    let c := fun j : Fin k => RowTrace.state F.system n hl.le (a j) (q.1 j)
    let children := fun j : Fin k => (parallelLeaves (fun x => (view 0 x).pack) n (a j)).layout
    let src (j : Fin k) (w : (children j).Site) := (initial ⟨j,w⟩).castWidth
      ((incoming_instances _ _).trans (Inherited.Parallel.incoming_eq children j w))
    let old := fun j : Fin k => F.replayPrivatePrograms store rows number n hl.le (a j) (src j) (q.1 j)
    rcases F.savePrivateBirthCases store rows number i c q.2 old v with ⟨⟨j,w⟩,rfl⟩ | h
    · rcases ih hl.le (a j) (src j) (q.1 j) w with ⟨u,rfl⟩ | h
      · exact .inl ⟨⟨j,u⟩,rfl⟩
      · exact .inr ((congrArg (FreshBirth e number) (F.savePrivatePrograms_birth store rows number i c q.2 old ⟨j,w⟩)).mpr h)
    · exact .inr h

/-- For a whole inner epoch with row-major flat original leaf addresses. -/
theorem flatPrivateBirthCases (flat : Fin (k^rounds) → A 0)
    (initial : ∀ i, Site.Programs (view 0 (flat i)).pack.layout) (q : F.Hist flat)
    (v : (flattenPack rounds (F.terminal flat q).pack).layout.Site) :
    (∃ u, (normalizedHosts F (namesStorage F store) flat q).site u = v) ∨
      FreshBirth e number (F.flatPrivatePrograms store rows number flat initial q v).birth := by
  let leaf := fun z => (view 0 z).pack
  let src := nestedPrivatePrograms leaf rounds flat initial
  rcases F.replayPrivateBirthCases store rows number rounds le_rfl (leavesEquiv k _ rounds flat) src q v with ⟨u,rfl⟩ | h
  · refine .inl ⟨originalNames leaf rounds flat u,?_⟩
    exact congrArg (normalizedAncestry F (F.siteStorage store) rounds le_rfl (leavesEquiv k _ rounds flat) q).site
      ((originalNames leaf rounds flat).symm_apply_apply u)
  · exact .inr h

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOriginalDescriptionRows

/-! # Row-major original description entries and their final physical payload

A private description has one public row for every pair of a bottom bundle
and an original tile. Euclidean quotient and remainder identify that pair.
Its terminal vertex is the actual retained host of the named execution.
Consequently the full padded description length is paid at this very vertex.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity PhysicalEpochs
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

/-- The row-major description numbering of the original bundle/site array. -/
def descriptionOrder {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    (bundles sites entries : ℕ) (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site) :
    Fin entries ≃ (parallelPacks fun _ : Fin bundles => bottom).layout.Site :=
  (finCongr count).trans (finProdFinEquiv.symm.trans
    (((Equiv.refl (Fin bundles)).prodCongr order).trans (Equiv.sigmaEquivProd (Fin bundles) bottom.layout.Site).symm))

/-- Quotient selects the bottom bundle; remainder selects its actual public
site number. -/
theorem descriptionOrder_coordinates {D : ℕ} {P : Type} {bits : P → ℕ} {K : Type*} (bottom : Pack D P bits K)
    {bundles sites entries : ℕ} (count : entries = bundles*sites) (order : Fin sites ≃ bottom.layout.Site)
    (j : Fin entries) :
    let a := descriptionOrder bottom bundles sites entries count order j
    (a.1.val,(order.symm a.2).val) = (j.val/sites,j.val%sites) := by
  let a : Fin bundles × Fin sites := finProdFinEquiv.symm ((finCongr count) j)
  change (a.1.val,(order.symm (order a.2)).val) = _
  rw [order.symm_apply_apply]
  rfl

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{_,u} deep good V w) (bottom : Admissible good 0)
    (q : (packHistory bottom M.epoch T).Index)

/-- The physical receiving vertex of every real private description in the
native delivery directory. Distinct rows have distinct retained vertices. -/
noncomputable def originalDescriptionRows (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) :
    Fin dir.entries ↪ (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout.Site :=
  (descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order).toEmbedding.trans
    (enrichedOuterHosts M bottom q).site

/-- The description-size hypothesis needed by the physical incoming-lane
bound, for the real row-major directory on this selected named history. -/
theorem originalDescriptionRows_payload (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site) (base : RecordData bottom.val.pack.layout)
    (startBound : ∀ v, dir.description ≤ base.payload v) (j : Fin dir.entries) :
    dir.description ≤ (M.historyFields bottom base T q).payload
      (originalDescriptionRows M bottom q dir count order j) := by
  let a := descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
  have h := congrArg Prod.snd (enrichedOriginal_fields M bottom base q a.1 a.2)
  exact (startBound a.2).trans h.ge

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOriginalSlots

/-! # Injecting each per-cell original site occurrence into the global source directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.SiteWords

open CellSparse Packet
variable {s C : ℕ} {Orig : Type}

/-- Original entries in global stable site and local box order, retaining the
physical final-cell label of each entry. Public paid boxes contribute no entry. -/
def Directory.originalRows (D : Directory (Fin s) Orig C) : List (Fin C × Orig) :=
  D.sites.flatMap fun i => ((D.boxes i).filterMap Sum.getRight?).map (Prod.mk (D.owner i))

/-- Stable input ordinals of the private entries read by the indicated cell. -/
def Directory.originalOrdinals (D : Directory (Fin s) Orig C) (c : Fin C) :
    List (Fin D.originalRows.length) :=
  (List.finRange D.originalRows.length).filter fun j => decide (D.originalRows[j.val].1 = c)

private theorem filter_map {U V : Type} (p : U → Bool) (f : U → V) (xs : List U) :
    (xs.filter p).map f = xs.filterMap (fun x => if p x then some (f x) else none) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : p x <;> simp [h,ih]

/-- Selecting the real original ordinals recovers the opaque part of the
actual per-cell box table. This includes sites at arbitrary positions in a
mixed public/private geometry roster. -/
theorem Directory.original_select (D : Directory (Fin s) Orig C) (c : Fin C) :
    (D.originalOrdinals c).map (fun j => D.originalRows[j.val].2) =
      (D.cellBoxes c).filterMap Sum.getRight? := by
  let r := D.originalRows
  let extract (ls : List (Fin C × Orig)) := ls.filterMap fun z => if z.1=c then some z.2 else none
  have canon : (D.originalOrdinals c).map (fun j => r[j.val].2) = extract r := by
    have eqn := congrArg extract (List.map_get_finRange r)
    simp only [extract,List.filterMap_map,Function.comp_def,List.get_eq_getElem] at eqn
    change ((List.finRange r.length).filter (fun i => decide (r[i.val].1=c))).map (fun j => r[j.val].2) =
      r.filterMap (fun z => if z.1=c then some z.2 else none)
    simpa only [filter_map,decide_eq_true_eq] using eqn
  rw [canon]
  unfold r Directory.originalRows Directory.cellBoxes
  generalize D.sites=xs
  induction xs with
  | nil => simp [extract,owned]
  | cons i xs ih =>
    by_cases live : D.owner i=c <;> simp [extract,owned,live,List.filterMap_map] at ih ⊢ <;> exact ih

/-- The actual globally stable ordinal of the cell-local opaque box occurrence. -/
def Directory.originalIndex (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) : Fin D.originalRows.length :=
  let len : ((D.cellBoxes z.1).filterMap Sum.getRight?).length = (D.originalOrdinals z.1).length := by
    simpa only [List.length_map] using (congrArg List.length (D.original_select z.1)).symm
  (D.originalOrdinals z.1).get (z.2.cast len)

/-- A physically selected original source has both the requested cell owner
and the exact named one-copy box delivered by the private packet ABI. -/
theorem Directory.originalIndex_get (D : Directory (Fin s) Orig C)
    (z : Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) :
    D.originalRows[(D.originalIndex z).val] = (z.1,((D.cellBoxes z.1).filterMap Sum.getRight?).get z.2) := by
  have mem : D.originalIndex z ∈ D.originalOrdinals z.1 := List.get_mem ..
  have own := of_decide_eq_true (List.mem_filter.mp mem).2
  have sz : z.2.val < (D.originalOrdinals z.1).length := by
    have eqn := congrArg List.length (D.original_select z.1)
    simp only [List.length_map] at eqn
    omega
  have hit := List.getElem_of_eq (D.original_select z.1) (by simpa using sz)
  simp only [List.getElem_map] at hit
  exact Prod.ext own hit

/-- All actual cell-local original entries inject into the flat private roster,
without any assumption of distinct numerical payloads or opaque source words. -/
def Directory.originalEmbedding (D : Directory (Fin s) Orig C) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin D.originalRows.length where
  toFun := D.originalIndex
  inj' := by
    rintro ⟨c,i⟩ ⟨d,j⟩ eqn
    have a := D.originalIndex_get ⟨c,i⟩
    have b := D.originalIndex_get ⟨d,j⟩
    have cd : c=d := congrArg Prod.fst (a.symm.trans ((congrArg D.originalRows.get eqn).trans b))
    subst d
    have dup : (D.originalOrdinals c).Nodup := (List.nodup_finRange _).filter _
    have equal := dup.get_inj_iff.mp eqn
    have ij : i=j := Fin.ext (congrArg (fun t : Fin (D.originalOrdinals c).length => t.val) equal)
    subst j
    rfl

/-- Named entry injection into the *actual* input type, when the transmitted
original name roster is a permutation of the physical flat entry indices. -/
def Directory.deliveryEmbedding {entries : ℕ} (D : Directory (Fin s) (Fin entries) C)
    (once : (D.originalRows.map Prod.snd).Nodup) :
    (Σ c : Fin C, Fin ((D.cellBoxes c).filterMap Sum.getRight?).length) ↪ Fin entries where
  toFun z := D.originalRows[(D.originalIndex z).val].2
  inj' := by
    intro a b same
    apply D.originalEmbedding.injective
    let eqn := List.length_map (f := Prod.snd) («as» := D.originalRows)
    let i := (D.originalIndex a).cast eqn.symm
    let j := (D.originalIndex b).cast eqn.symm
    have ij : (D.originalRows.map Prod.snd).get i = (D.originalRows.map Prod.snd).get j := by
      simpa [i,j,List.get_eq_getElem] using same
    exact Fin.ext (congrArg (fun t : Fin (D.originalRows.map Prod.snd).length => t.val) (once.get_inj_iff.mp ij))

end CellPacketGeometry.SiteWords

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryFields

/-! # Numerical source operands for the cumulative history and final bindings -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse CellSparse.Packet Packing.Inherited Packing.BankPacket Packing.Word
open FrozenTape LiveWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0333 (portAt routeAt)

variable {a C cap d t : ℕ} {R B U V E Orig I J : Type}

private theorem code_congr (s : Stored.Shape) (f : ℕ → WidthExpr I) (g : ℕ → WidthExpr J) (x : I → ℕ) (y : J → ℕ)
    (eqn : ∀ n, (f n).eval x = (g n).eval y) :
    (s.code f).read x = (s.code g).read y := by
  cases s <;> simp [Stored.Shape.code,RecordCode.read,portAt,routeAt,PortCode.read,RouteCode.read,eqn,
    List.map_ofFn,Function.comp_def]

private def readScalar (S : Schema R B) (x : Pins R B d → Bool) (r : R) (j : ℕ) :=
  if h : j<(S.tags r).length then S.scalar x r ⟨j,h⟩ else 0

/-- The stored scalar field, or the shared final anchor offset. Final absolute
binding rows ignore the offset inputs. Inactive anchor operands can be zero. -/
def scalarArgs (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (row : Slot a R U) : Field cap → ℕ
  | .inl b => (siteOf x y row).elim 0 (if b then box else off)
  | .inr j => match row with
    | .inr (some (.inl r)) => readScalar S x r j.val
    | .inr (some (.inr u)) => readScalar L y u j.val
    | _ => 0

private theorem decoded (S : Schema R B) (x : Pins R B d → Bool) (r : R) (sh : (S.tags r).length≤cap)
    (v : Field cap → ℕ) (vals : ∀ i : Fin (S.tags r).length, v (pin _ sh i) = S.scalar x r i) :
    (Stored.fromTags (S.tags r) (pin _ sh)).read v = S.typed x r := by
  apply code_congr
  intro j
  by_cases h : j<(S.tags r).length <;> simp [Stored.fieldOf,h,WidthExpr.eval,vals]

/-- Direct numeric interpretation of every static slot in the true history
template. It is defined for inactive slots as well as live ones. -/
def rowRecords (S : Schema R B) (L : Schema U V) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) : Slot a R U → List Record
  | .inl _ | .inr none => []
  | .inr (some (.inl r)) => [((S.typed x r).shift ((name a x r).elim 0 off)).rebaseBox ((name a x r).elim 0 box)]
  | .inr (some (.inr u)) => [L.typed y u]

/-- Every native piece's geometry format has exactly its actual stored values.
All the old arithmetic intermediate operands were eliminated by freezing the row. -/
theorem format_read (S : Schema R B) (L : Schema U V) (sh : ∀ r, (S.tags r).length≤cap)
    (lh : ∀ u, (L.tags u).length≤cap) (x : Pins R B d → Bool) (y : Pins U V t → Bool)
    (off box : Fin a → ℕ) (r : Slot a R U) :
    (format S L sh lh r).map (RecordCode.read (scalarArgs S L x y off box r)) = rowRecords S L x y off box r := by
  rcases r with j | _ | r | u
  · rfl
  · rfl
  · have hr : (Stored.fromTags (S.tags r) (pin _ (sh r))).read
        (scalarArgs S L x y off box (.inr (some (.inl r)))) = S.typed x r :=
      decoded S x r _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,RecordCode.placed_read,hr,rowRecords,WidthExpr.eval,scalarArgs,siteOf,
      Bool.false_eq_true,ite_false,ite_true]
  · have hu : (Stored.fromTags (L.tags u) (pin _ (lh u))).read
        (scalarArgs S L x y off box (.inr (some (.inr u)))) = L.typed y u :=
      decoded L y u _ _ (fun i => by simp [scalarArgs,pin,readScalar,i.isLt])
    simp only [format,List.map_cons,List.map_nil,hu,rowRecords]

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalReportTemplate

/-! # Count and private-wire fields in the actual sorted public packet template -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.FinalReports

open Crossing CellAddresses CellAddressViews CellAddressPhysical CellAddressCircuit ParseBatchSort
open VPVNP.VerifierNetwork CellPacketGeometry.LiveWords CellPacketGeometry.SiteWords
open DiagonalTallyCellReports Inherited
open scoped Classical

variable {s m n C g digits w : ℕ} {E I Orig : Type}

/-- Install the fixed operand list in the native emitter template. Existing
site records and one-copy box references retain their physical row ordering. -/
def Template.installReports (T : Template E I Orig s C) (g digits : ℕ) :
    Template (Pin C g digits ⊕ E) I Orig s C where
  boxes := T.boxes
  format := T.format
  privateWires c := .inl (.inl c)
  reports c := (countPins c).map (List.map Sum.inl)

variable {σ : Type*} [Fintype σ] [Fintype E]

/-- Shared gate list exposing the computed report operands and the other
upstream public fields on the emitter's combined input alphabet. -/
noncomputable def joinFields (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    Frame σ ((Pin C g digits ⊕ E) × Fin w) :=
  (Crossing.parallelFrame (frame base) rest).select (fun z => z.1.elim (fun p => .inl (p,z.2)) (fun e => .inr (e,z.2)))

theorem joinFields_size (base : Frame σ (View s m n C × Fin w)) (rest : Frame σ (E × Fin w)) :
    (joinFields (g := g) (digits := digits) base rest).size ≤
      base.size+(C+C*g*digits)*w*(100*(w+1))+rest.size := by
  rw [joinFields,Frame.select_size,Crossing.parallelFrame_size]
  exact Nat.add_le_add_right (frame_size base) _

variable {D d k : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  (cell : N.Site → Fin C) (state : N.Site → Site)

/-- Passing from the physical finite cell IDs to their natural numerals
preserves all three measured bank widths. -/
theorem bank_sizes (c : Fin C) :
    guessedSize N (fun v => (cell v).val) c.val = guessedSize N cell c ∧
    siteSize N (fun v => (cell v).val) c.val (fun v => (state v).size) =
      siteSize N cell c (fun v => (state v).size) ∧
    suppliedSize N (fun v => (cell v).val) c.val = suppliedSize N cell c := by
  refine ⟨?_,?_,?_⟩
  · let a : N.InsideEdge (fun v => (cell v).val) c.val ≃ N.InsideEdge cell c :=
      Equiv.subtypeEquivRight fun i => by simp only [Fin.val_inj]
    unfold guessedSize
    convert! Fintype.sum_equiv a (fun e => N.width e.val) (fun e => N.width e.val) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : {v : N.Site // (cell v).val = c.val} ≃ {v : N.Site // cell v=c} :=
      Equiv.subtypeEquivRight fun _ => Fin.val_inj
    unfold siteSize
    convert! Fintype.sum_equiv a (fun v => (state v.val).size) (fun v => (state v.val).size) (fun _ => rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)
  · let a : Boundary N (fun v => (cell v).val) c.val ≃ Boundary N cell c :=
      { toFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (congrArg Fin.val he)⟩,
          e.property.imp (fun h => Fin.ext h) (fun h => Fin.ext h)⟩
        invFun := fun e => ⟨⟨e.val.val,fun he => e.val.property (Fin.ext he)⟩,
          e.property.imp (congrArg Fin.val) (congrArg Fin.val)⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let b := Equiv.subtypeEquivRight (p := fun u => (cell (N.attach u)).val = c.val)
      (q := fun u => cell (N.attach u)=c) (fun _ => Fin.val_inj)
    unfold suppliedSize
    convert! Fintype.sum_equiv (Equiv.sumCongr a b) (suppliedWidth N (fun v => (cell v).val) c.val)
      (suppliedWidth N cell c) (fun i => by cases i <;> rfl) using 1 <;>
      exact Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _)) (fun _ _ => rfl)

variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
  (F : Fields s m n C d k w σ) {x : σ → Bool}
  (h : Represents N cell (fun v => (state v).size) siteID edgeID portID F x)
  (fit : ∀ c, guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c < 2^w)
  (T : Template E I Orig s C) (rest : Frame σ (E × Fin w)) (owner : Fin s → Fin C)
  (localWords : Fin s → I → ℕ) (anchor : Fin s → Fin s)

include h fit

/-- Evaluation and owner sorting deliver the actual private-bank end and the
complete list of gadget count addresses to the cell. The field words come from
the physical marker frame. -/
theorem emitted (c : Fin C)
    (room : guessedSize N cell c+siteSize N cell c (fun v => (state v).size)+suppliedSize N cell c+g*digits ≤ 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  obtain ⟨hguess,hsite,hsupply⟩ := bank_sizes N cell state c
  have hp := private_value (g := g) (digits := digits) N cell (fun v => (state v).size) siteID edgeID portID F h fit c
  have hc := countPins_value N cell (fun v => (state v).size) siteID edgeID portID F h fit c room
  dsimp only [Directory.regroup,Template.directory,Template.installReports]
  simp only [joinFields,Frame.select_eval,Sum.elim_inl,Crossing.parallelFrame_eval_inl,
    Function.comp_def,List.map_ofFn,countPins] at hc ⊢
  simpa only [FinalCell.privateBits,FinalCell.countBase,hguess,hsite,hsupply] using And.intro hp hc

omit fit in
/-- The terminal tile load and the actual external report length give the
width conditions for every physical marker and for the selected count fields. -/
theorem emitted_of_load (c : Fin C) (M E₀ : ℕ)
    (hin : ∀ v, (state v).incoming = incoming N v)
    (hexp : ∀ u : Fin C, Shortening.localRecords N true (fun v => (state v).staticNodes)
      (fun v => (state v).expandedLoad) (fun v => cell v=u) ≤ M)
    (hext : suppliedSize N cell c + g*digits ≤ E₀) (width : 3*M+E₀ < 2^w) :
    let f := joinFields (g := g) (digits := digits) (CellAddressViews.frame F) rest
    let args := fun p => value fun j => f.eval x (p,j)
    let G := ((Template.installReports T g digits).directory owner args localWords).regroup anchor
    G.privateWires c = FinalCell.privateBits N (fun v => (cell v).val) state c.val ∧
      G.reports c = countFields (FinalCell.countBase N (fun v => (cell v).val) state c.val) g digits := by
  have cap (u : Fin C) := (merged_bank_capacity N state cell u hin).trans (Nat.mul_le_mul_left 3 (hexp u))
  apply emitted N cell state siteID edgeID portID F h (fun u => (cap u).trans_lt (by omega)) T rest owner localWords anchor c
  have hprivate := (Nat.le_add_right _ (suppliedSize N cell c)).trans (cap c)
  omega

end Packing.FinalReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowGeometrySpace

/-! # Native row workspace and arithmetic bounds from the actual geometric arena -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally CubeHeaderInstall

/-- Row setup fields after the secondary header installation and power-table boot. -/
def rowLayout (stat : Inputs) (b h power : ℕ) : OwnedRowSetup.Layout :=
  ⟨stat.d,stat.blocks,h*b,power,stat.header,stat.packetBase⟩

/-- All fixed scalar template words that must fit regardless of the length-dependent geometry. -/
def templateLimit (n b h K s : ℕ) : ℕ :=
  max (max (n+1) s) (max (bankWidth n b h K s) (max (Fintype.card (Selector n K h)) (Fintype.card (Edge (n+1)))))

private theorem payload_room (n b h K s : ℕ) : h*b ≤ bankWidth n b h K s ∧ h*s ≤ bankWidth n b h K s := by
  have ep : 0 < Fintype.card (Ends n) := Fintype.card_pos
  have eg : 0 < Fintype.card (Edge (n+1)) := Fintype.card_pos
  have eb := Nat.mul_le_mul_right (h*b) ep
  have es := Nat.mul_le_mul_right (h*s) eg
  change 1*(h*b) ≤ _ at eb
  change 1*(h*s) ≤ _ at es
  rw [one_mul] at eb es
  unfold bankWidth supplyBase
  omega

/-- The complete concrete bank reservation and its scratch sentinel dominate
the variable machine counters, the full label count, and the padded selector
tally. The only additional numeric bound concerns the fixed cube template. -/
theorem space_of_bankStop (stat : Inputs) (w n b h K s power frame : ℕ)
    (axes : stat.a = n+1) (alphabet : 0 < stat.d) (blocks : 0 < stat.blocks)
    (primary : frame+63 < stat.header) (powerEnd : power+n < 2^w)
    (endRoom : bankStop stat n (bankWidth n b h K s)+8+h < 2^w)
    (fixedFit : templateLimit n b h K s < 2^w) (positive : 0 < bankWidth n b h K s) :
    let l := rowLayout stat b h power
    Space l w n b h K s frame (stat.header+13) (stat.header+13+stat.entries) ∧
    stat.d^(n+1) < 2^w ∧ packetTrials n stat.d stat.blocks*(h*s) < 2^w := by
  intro l
  let stride := bankWidth n b h K s
  let radix := stat.d*stat.d
  let cells := radix^(n+1)
  let volume := cells*2*stat.blocks*stride
  have hp : 0 < radix := Nat.mul_pos alphabet alphabet
  have hp' : 0 < cells := pow_pos hp _
  have dims : n+1 < 2^w ∧ s < 2^w ∧ stride < 2^w ∧
      Fintype.card (Selector n K h) < 2^w ∧ Fintype.card (Edge (n+1)) < 2^w := by
    unfold templateLimit at fixedFit
    dsimp only [stride]
    omega
  have arena : stat.packetBase+volume+8+h < 2^w := endRoom
  have volumeFit : volume < 2^w := by omega
  have cellsBound : cells ≤ volume := by
    change cells ≤ cells*2*stat.blocks*stride
    calc cells ≤ cells*2 := by omega
         _ ≤ cells*2*stat.blocks := Nat.le_mul_of_pos_right _ blocks
         _ ≤ cells*2*stat.blocks*stride := Nat.le_mul_of_pos_right _ positive
  have radices : radix^n ≤ cells := Nat.pow_le_pow_right hp (Nat.le_succ _)
  have raw : packetTrials n stat.d stat.blocks ≤ cells*2*stat.blocks :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ radices)
  have allPackets : cells*2*stat.blocks ≤ volume := Nat.le_mul_of_pos_right _ positive
  have bCount : stat.blocks ≤ cells*2*stat.blocks := by
    have u : 1 ≤ cells*2 := by omega
    simpa only [one_mul] using Nat.mul_le_mul_right stat.blocks u
  have fitsB := (Nat.mul_le_mul bCount (payload_room n b h K s).1).trans_lt volumeFit
  have fitsS := (Nat.mul_le_mul raw (payload_room n b h K s).2).trans_lt volumeFit
  have square : radix ≤ cells := by simpa only [pow_one] using Nat.pow_le_pow_right hp (by omega : 1 ≤ n+1)
  have tail : stat.d^n*stat.d^n < 2^w := by
    rw [← mul_pow]
    exact radices.trans_lt (cellsBound.trans_lt volumeFit)
  have hd : stat.d ≤ radix := Nat.le_mul_of_pos_right _ alphabet
  have label : stat.d^(n+1) < 2^w :=
    (Nat.pow_le_pow_left hd (n+1)).trans_lt (cellsBound.trans_lt volumeFit)
  have countA : n+1 ≤ stat.entries := by
    have hh : 1*(n+1) ≤ radix*(n+1) := Nat.mul_le_mul_right (n+1) hp
    simpa only [Inputs.entries,axes,one_mul,radix] using hh
  have afterHead : stat.header+13 ≤ stat.packetBase := by unfold Inputs.packetBase; omega
  have low : stat.header+8 < 2^w := by omega
  have fits : l.Fits w n frame := ⟨by omega,low,powerEnd,square.trans_lt (cellsBound.trans_lt volumeFit),tail,fitsB⟩
  refine ⟨⟨fits,primary,by dsimp only [l,rowLayout]; omega,by omega,?_,?_,
    raw.trans_lt (allPackets.trans_lt volumeFit),(selector_room n b h K s).trans_lt dims.2.2.1,
    dims.2.2.2.1,dims.2.2.1,positive,dims.2.2.2.2,dims.1,dims.2.1⟩,label,fitsS⟩
  · change stat.header+13+stat.entries+stat.d*stat.d*(n+1) ≤ stat.packetBase
    have eq : stat.d*stat.d*(n+1) = stat.entries := by simp only [Inputs.entries,axes]
    rw [eq]
    unfold Inputs.packetBase
    omega
  · rw [head_eq]
    exact endRoom

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionAssigned

/-! # Reading an assigned cube payload back from the physical transmission

A prescribed strict-row word is scattered into the compact triangular
descriptor table. The chronological local guesses and the assigned exterior
supply complementary positions. Consequently the native pair-bank reads
recover that prescribed word on every row. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0352 (shared_info)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ}
variable {a q blocks K h : ℕ} {decl : LengthDeclaration a q}
variable {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Compact native table index of a strict physical symbol pair. -/
def sharedIndex (g : SharedRows.Layout) (p : Symbols q) := g.rowIndex p.val.1 p.val.2

private theorem sharedIndex_injective (g : SharedRows.Layout) : Function.Injective (sharedIndex (q := q) g) := by
  intro p v eq
  have h := g.rowIndex_inj p.property v.property eq
  exact Subtype.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

/-- The bit assignment for the compact shared records, extended by zero off the
actual rows and beyond the length of the provided word. -/
noncomputable def assignedShared (g : SharedRows.Layout) (raw : Symbols q → List Bool) : ℕ → ℕ → Bool :=
  Function.extend (sharedIndex g) (fun p j => ((raw p)[j]?).getD false) (fun _ _ => false)

/-- Each prescribed digit belongs to exactly one shared row of the native table. -/
theorem assignedShared_at (g : SharedRows.Layout) (raw : Symbols q → List Bool)
    (p : Symbols q) (j : ℕ) (inside : j < (raw p).length) :
    assignedShared g raw (sharedIndex g p) j = (raw p)[j] := by
  rw [assignedShared,(sharedIndex_injective g).extend_apply,List.getElem?_eq_getElem inside]
  rfl

private theorem receivedWord_at (m : Memory w) (base width j : ℕ) (hj : j < (receivedWord m base width).length) :
    (receivedWord m base width)[j] = decide ((m (base+j)).val = 1) := by
  simp only [receivedWord,List.getElem_ofFn]

/-- Replaying a prescribed complete chronological stream determines each
co-located bit at its actual table position. -/
private theorem TeamHistory.local_bit_of_choices (h : TeamHistory w) (bit : ℕ → ℕ → Bool)
    (stream : h.history.val.1.flatMap TeamRAM.Event.choices = tableChoiceBits h.rows h.team bit h.count)
    {i j : ℕ} (hi : i < h.count) (mode : (h.rows i).selected h.team = some (some .sharedHere))
    (hj : j < (h.rows i).width.val) : h.bits i j = bit i j := by
  have round : tableChoiceBits h.rows h.team h.bits h.count = List.ofFn h.word.val :=
    tableChoiceBits_decodeChoices h.rows h.team (List.ofFn h.word.val) (by simp)
  exact (tableChoiceBits_eq_iff_slot_eq h.rows h.team h.bits bit h.count).mp
    (round.trans (h.stream.symm.trans stream)) i hi mode j hj

/-- On the exterior assigned to these very data and shared words, the actual
forward pair-bank readback recovers all prescribed words. Co-located pairs use
the true native event stream, and remote pairs use the routed physical hop.
The criterion applies before any private scatter reads these buffers. -/
theorem SharedWriters.received_assigned (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (raw : Symbols q → List Bool) (lengths : ∀ p, (raw p).length = SharedRows.reserved blocks K h decl p)
    (dataCount : (D.directory pp lp).length = g.dataCount)
    (guess : Fin (R+1) → ℕ → Bool) {fixed : Block (R+1)} {header : Fin L.header → Bool}
    {high : Fin (R+1) → Fin (R+1) → ℕ → Bool}
    (checks : Checks L.three L.width fixed header high (f.table.recordPayload f.row
      (G.assignedRows guess D pp lp (fun i => assignedShared g raw i.val))) (L.exteriorEquiv ext))
    (streams : ∀ u, (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g raw) (H u).count) :
    f.receivedRows g group = raw := by
  funext p
  let u := group p.val.1
  let z := group p.val.2
  let a := p.val.1.val
  let b := p.val.2.val
  let i := sharedIndex g p
  have ab : a < b := p.property
  have bg : b < g.groups := frame.groups ▸ p.val.2.isLt
  have idx : i < f.table.count := writer.count ▸ g.index_lt ab bg
  obtain ⟨first,second,len,_,_⟩ := writer.declaredRows frame p
  apply List.ext_getElem (len.trans (lengths p).symm)
  intro j hj hraw
  have inside : j < (f.row i).width := by simpa only [ReturnedDelivery.receivedRows,receivedWord_length,i,sharedIndex] using hj
  apply (receivedWord_at (H u).history.val.2.2 (g.view a b) (f.row i).width j hj).trans
  have chosen := assignedShared_at g raw p j hraw
  by_cases eq : u = z
  · have ends : (f.row i).second = u.val := second.trans (congrArg Fin.val eq.symm)
    have digit := writer.local_digit u ab bg first ends inside
    obtain ⟨tag,ha,hb,hw,_,_⟩ := shared_info f g u (writer.emitted u) (writer.fitted u) writer.records writer.count ab bg
    let row := (H u).rows i
    have team : (H u).team = row.teamA := Fin.ext ((f.bank u).team.trans (ha.trans first).symm)
    have same : row.teamA = row.teamB := Fin.ext ((ha.trans first).trans (hb.trans ends).symm)
    have mode : row.selected (H u).team = some (some .sharedHere) := by
      change row.kind = 0 at tag
      rw [team]
      simp [Range.selected,Range.bank,decision,Decision.role,tag,same]
    exact digit.trans ((TeamHistory.local_bit_of_choices (H u) _ (streams u) ((f.fullCount u).symm ▸ idx) mode
      (hw.symm ▸ inside)).trans chosen)
  · obtain ⟨p',other,ordinal,digit⟩ := writer.remote_digit u z eq ab bg first second inside
    let pay := f.table.recordPayload (N := R+1) f.row
      (G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val))
    have rowVal := (congrArg (fun k => pay (min u p'.1) (max u p'.1) k) ordinal).trans
      ((congrArg (fun peer => pay (min u peer) (max u peer) (f.table.ordinal f.row i+j)) other).trans
        (f.table.recordPayload_eq f.row _ u z eq ⟨i,idx⟩ first second j inside))
    have assigned := (checks.hop_payload u _ p').trans rowVal
    have shared : ¬i < (D.directory pp lp).length := by
      rw [dataCount]
      dsimp only [i,sharedIndex,SharedRows.Layout.rowIndex]
      omega
    change _ = G.assignedRows guess D pp lp (fun k => assignedShared g raw k.val) ⟨i,idx⟩ j at assigned
    rw [Wiring.assignedRows,dite_eq_right shared] at assigned
    exact digit.trans (assigned.trans chosen)

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterDeliveredStart

/-! # Carrying the returned transmission words through the actual cube installation

The signed input stage installs the fixed cube tables before scanning its owned
groups. Both directed endpoint views survive those writes when the table arena
starts after the last pair buffer. The conclusion holds for the memory of every
returning native execution, so it can be used when reading a passing history.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter DiagonalTallyPacketEmit

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}

/-- The actual return of the table installer leaves the input words below the
fresh pointer unchanged, including every ordered pair buffer and the extended frame. -/
theorem TeamHistory.install_before (hist : TeamHistory w) (frame : Frame)
    (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2))
    {es out mem} (run : Runs hist.pub hist.macros (CubeConstants.install id)
      hist.history.val.2.1 hist.history.val.2.2 es out mem) (j : ℕ) (below : j < frame.zeroAddr) :
    mem j = hist.history.val.2.2 j := by
  have ht := CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields
  have hit := (ht.asTest (detOfUnsigned _ (CubeConstants.install_unsigned id).1)).sound run
  have eq := congrFun hit.2 j
  exact Fin.ext (eq.trans (CubeConstants.image_before frame idBase id _ fit j below))

/-- The actual signed input installer returns, for the same registers and RAM as
the completed transmission. Its exact slot bound carries through to all protected reads. -/
theorem TeamHistory.install_for_scan (hist : TeamHistory w) (frame : Frame) (idBase : ℕ)
    (id : TableEntry a b h K s → ℕ)
    (fit : CubeConstants.Fits frame w (readings hist.pub 0) idBase id)
    (fields : CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2)) :
    BoundedRun hist.pub hist.macros (CubeConstants.install id) hist.history.val.2.1 hist.history.val.2.2
      (CubeConstants.install id).slots (fun z => z.mem = CubeConstants.image frame idBase id (readings hist.history.val.2.2) ∧
        ∀ j < frame.zeroAddr, z.mem j = readings hist.history.val.2.2 j) :=
  (CubeConstants.install_run hist.pub hist.macros hist.history.val.2.1 hist.history.val.2.2 frame idBase id fit fields).mono
    le_rfl (fun _ eq => ⟨eq,fun j hj => (congrFun eq j).trans (CubeConstants.image_before frame idBase id _ fit j hj)⟩)

variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
  {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- For any owned strict row, the scanner starts with the real decoded selector and
crossing words at the two correct pointers in the returned memory of the fixed-table installer. -/
theorem SharedWriters.scanner_streams (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) blocks K h decl group)
    (select : Packet a q blocks → Selector a K h) (pass : passesLengths b s select decl)
    (supply : (p : Packet a q blocks) → (e : Cube.Edge (a+1)) → Fin (payload (onEdge s) (select p).2 e) → Bool)
    (single : SingleSlot a q blocks (h*b) → Bool)
    (emits : sharedWords decl ⟨⟨select,pass⟩,fun _ => rowCrossValue supply single⟩ = f.receivedRows g group)
    (p : Symbols q) (high : Bool) (frame : Frame) (idBase : ℕ) (id : TableEntry a b h K s → ℕ)
    (arena : g.banks+g.stride*g.groups^2 ≤ frame.zeroAddr) :
    let team := if high then group p.val.2 else group p.val.1
    let base := if high then g.view p.val.2 p.val.1 else g.view p.val.1 p.val.2
    let hist := H team
    let sel := commonSelectors select decl.1 p
    CubeConstants.Fits frame w (readings hist.pub 0) idBase id →
      CubeConstants.Fields frame (readings hist.pub 0) idBase (readings hist.history.val.2.2) →
      ∀ {es out mem}, Runs hist.pub hist.macros (CubeConstants.install id)
        hist.history.val.2.1 hist.history.val.2.2 es out mem →
        Resident (pairRegion g) mem base sel ∧
        Resident (pairRegion g) mem (base+sel.length) (commonCrossings b decl.1 p select supply single) := by
  intro team base hist sel fit fields es out mem run
  obtain ⟨prefixWords,suffixWords⟩ := writer.physical_streams symbols select pass supply single emits p high
  have preserved (j : ℕ) (hj : j ∈ pairRegion g) : mem j = hist.history.val.2.2 j :=
    TeamHistory.install_before hist frame idBase id fit fields run j (hj.2.trans_le arena)
  exact ⟨prefixWords.congr preserved,suffixWords.congr preserved⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterScheduledDeclaration

/-! # Reading the physical shared writer's declaration after the native owner schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase RoutingISA RoutingISA.CubeLengths BorderVNP.Cube BorderVNP.Cube.Physical

variable {n blocks b h K s : ℕ} {g : SharedRows.Layout} {l : GroupWeights.Layout} {teams : TeamNative.Layout}
variable {before mem : ℕ → ℕ} {decl : LengthDeclaration n l.groups}

/-- The native weight/owner schedule preserves every word of the earlier declared
row table. Its stored group-owner words and the physical selector width give the
input frame read by the common shared-interval writer. -/
theorem SymbolFrame.of_nativeDeclaration (result : GroupWeights.ScheduleResult l teams before mem)
    (rows : StoredRows before g.lengths decl.2) (groups : g.groups = l.groups)
    (axes : g.axes = n+1) (axis : g.axis = decl.1.val)
    (selectors : g.selectors = 2*blocks*(l.groups.choose 2)^n *
      VPVNP.MotifWidths.selectorBits K (Fintype.card (Cube.Edge (n+1))) h)
    (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (fun x => TeamNative.owner teams.r (l.weight before) x.val) := by
  apply SymbolFrame.of_schedule result _ aligned
  refine ⟨groups,axes,axis,?_,selectors⟩
  intro x y j
  let k := (entryOrder l.groups (n+1) ((x,y),j)).val
  have bound : k < l.groups*l.groups*(n+1) := (entryOrder l.groups (n+1) ((x,y),j)).isLt
  have fresh : g.lengths+k < min l.weights (min teams.totals teams.owners) := (Nat.add_lt_add_left bound _).trans_le room
  have ht : g.lengths+k < min teams.totals teams.owners := fresh.trans_le (min_le_right ..)
  have lw := fresh.trans_le (min_le_left ..)
  have tw := ht.trans_le (min_le_left ..)
  have ow := ht.trans_le (min_le_right ..)
  exact (result.other (g.lengths+k) (fun _ _ => by omega) (fun _ => by omega) (fun _ _ => by omega)).trans (rows x y j)

/-- On a genuine passing declaration the frame for these same physical shared
writers uses the tuple-dependent greedy owners of the manuscript's weighted groups. -/
theorem SymbolFrame.of_nativeGroupImage {A : Type*} [Fintype A]
    (result : GroupWeights.ScheduleResult l teams before mem)
    (select : Packet n l.groups blocks → Selector n K h) (pass : passesLengths b s select decl)
    (label : Fin l.cells → Label (n+1) l.groups) (recv : A → Fin l.cells) (dataWidth : A → ℕ)
    (image : GroupWeights.PhysicalImage l before blocks b K h decl label recv dataWidth)
    (groups : g.groups = l.groups) (axes : g.axes = l.axes) (axis : g.axis = l.axis)
    (selectors : g.selectors = l.selectors) (lengths : g.lengths = l.rows) (aligned : g.owners = teams.owners)
    (room : g.lengths+l.groups*l.groups*(n+1) ≤ min l.weights (min teams.totals teams.owners)) :
    SymbolFrame g mem blocks K h decl (greedyOwner teams.r b s label recv dataWidth select) := by
  have fields := SymbolFrame.of_nativeDeclaration result (lengths ▸ image.rows) groups
    (axes.trans image.axes) (axis.trans image.axis) (selectors.trans image.selectors) aligned room
  exact SymbolFrame.of_greedy result select pass label recv dataWidth image fields.toDeclarationFields aligned

end TeamContraction

end BorderVNP
end Computability
end OAI

end
