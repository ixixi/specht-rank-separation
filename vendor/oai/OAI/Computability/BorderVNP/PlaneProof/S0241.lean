module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0154
public import OAI.Computability.BorderVNP.PlaneProof.S0196
public import OAI.Computability.BorderVNP.PlaneProof.S0234
public import OAI.Computability.BorderVNP.PlaneProof.S0235
public import OAI.Computability.BorderVNP.PlaneProof.S0195
public import OAI.Computability.BorderVNP.PlaneProof.S0137
public import OAI.Computability.BorderVNP.PlaneProof.S0098
public import OAI.Computability.BorderVNP.PlaneProof.S0179
public import OAI.Computability.BorderVNP.PlaneProof.S0176
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0133
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0111

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedState

/-! # Persistent site-local sparse histories

A site keeps its one-copy tables and earlier row blocks once. Every new layer
contributes only its interval ties. Local addresses start at zero. Each round
reserves the previous incident word area directly after the previous private
area, so a retained row continues to use exactly the same site-local integers.
A final cell gives the whole site one offset and its one-copy list one box
prefix.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open CellSparse
open scoped Classical

/-- A site-local private area, current incident area and persistent public row blocks.
The newest block is consed onto a shared list; older blocks are stored only once. -/
structure Site where
  /-- Size of the private and previously staged portion. -/
  work : ℕ
  /-- Number of bits in the current canonical incidence words of this site. -/
  incoming : ℕ
  /-- Opaque one-copy local tables, independent of movement and subsequent histograms. -/
  boxes : List (List Factor)
  /-- Newest-first history of concrete, site-local sparse record blocks. -/
  layers : List (List Record)

/-- Physical rows in chronological order, as expected by the factor sweep. -/
def Site.rows (s : Site) : List Record := s.layers.reverse.flatten

/-- Whole size of the intrinsic site-local bank, before final placement in a cell. -/
def Site.size (s : Site) : ℕ := s.work + s.incoming

/-- The actual unmerged site directory. Count reports are aggregated at the final cell. -/
def Site.directory (s : Site) : Directory := ⟨s.boxes,s.rows,[]⟩

/-- A compressed equality interval between two adjacent generations of the site's inputs. -/
structure Slice where
  /-- Start within the previous generation's concatenated incidence words. -/
  oldStart : ℕ
  /-- Start within the next generation's concatenated incidence words. -/
  newStart : ℕ
  /-- Number of consecutive bits tied by this single public record. -/
  width : ℕ
  deriving DecidableEq

/-- One equality row on two actual ranges in the persistent site-local bank. -/
def Slice.record (s : Site) (p : Slice) : Record :=
  .equal 1 p.width ⟨s.work+p.oldStart,0,1⟩ ⟨s.size+p.newStart,0,1⟩

/-- A retained site acquires exactly its old incidence words as private staging, and
shares all prior table and row data. -/
def Site.retain (s : Site) (newInput : ℕ) (cuts : List Slice) : Site :=
  ⟨s.size,newInput,s.boxes,(cuts.map (Slice.record s)) :: s.layers⟩

/-- Every prior row is retained once, followed by exactly one command per incoming interval. -/
theorem Site.retain_rows (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows = s.rows ++ cuts.map (Slice.record s) := by
  simp [Site.retain,Site.rows,List.flatten_append]

/-- New rows never create a one-copy factor visit. Earlier visits, including their
relative address, copy ordinal, sign and selected table position, retain their order. -/
theorem Site.retain_occurrences (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).directory.occurrences = s.directory.occurrences := by
  have hn : (cuts.flatMap (fun _ => ([] : List Occurrence))) = [] := by induction cuts <;> simp_all
  simp only [Site.directory,Directory.occurrences,Site.retain_rows,List.flatMap_append,List.flatMap_map,
    Slice.record,hn,List.append_nil]
  rfl

/-- The result seen by a local signed/tally table before aggregation of cell-wide
count reports. Absence denotes rejection; every successful factor observation is
retained, even a zero-valued gadget position. -/
noncomputable def Site.observe (s : Site) (bank : ℕ → Bool) : Option (List (Bool × Option ℕ)) :=
  if ∀ r ∈ s.rows, r.Valid s.boxes bank then s.directory.observations bank else none

/-- The new layer restricts only its interval equalities. All other checks and
all actual one-copy observations belong to the retained program. -/
theorem Site.observe_retain (s : Site) (n : ℕ) (cuts : List Slice) (bank : ℕ → Bool) :
    (s.retain n cuts).observe bank =
      if ∀ p ∈ cuts, (p.record s).Valid s.boxes bank then s.observe bank else none := by
  have obs : (s.retain n cuts).directory.observations bank = s.directory.observations bank := by
    unfold Directory.observations
    rw [s.retain_occurrences]
  simp only [Site.observe,Site.retain_rows,List.forall_mem_append,List.forall_mem_map,obs]
  change (if (∀ r ∈ s.rows, r.Valid s.boxes bank) ∧ (∀ p ∈ cuts, (p.record s).Valid s.boxes bank) then
      s.directory.observations bank else none) = _
  split_ifs <;> simp_all

/-- Row count grows additively along a retained history. -/
theorem Site.retain_count (s : Site) (n : ℕ) (cuts : List Slice) :
    (s.retain n cuts).rows.length = s.rows.length + cuts.length := by
  rw [s.retain_rows,List.length_append,List.length_map]

/-- Final absolute records use the owning cell's bit prefix and merged one-copy box ordinal. -/
def Site.placedRows (s : Site) (offset boxOffset : ℕ) : List Record :=
  s.rows.map (fun r => (r.shift offset).rebaseBox boxOffset)

/-- A retained layer compiles by one reference to its predecessor's row block plus
the current translated slice commands. No table literal is duplicated. -/
theorem Site.placedRows_retain (s : Site) (n : ℕ) (cuts : List Slice) (offset boxOffset : ℕ) :
    (s.retain n cuts).placedRows offset boxOffset = s.placedRows offset boxOffset ++
      cuts.map (fun p => (p.record s).shift offset) := by
  simp only [Site.placedRows,Site.retain_rows,List.map_append,List.map_map]
  rfl

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicRelativeCharged

/-! # The physical site, pointer and charge banks on the next classifier's input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open Epoch Catalog Crossing CombiningStep Cover Cover.AddressCircuit StaticRows PublicEndpoints
open PublicEndpoints.Successor PublicSegments
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {D m q lev V E w : ℕ} {P : Type*} {bits : P → ℕ} {B : Type*} [Fintype B]

/-- Exact row contract for the next geometric classifier. Holes have false
charge, width zero, and a duplicate endpoint pointing at their reserved site. -/
structure SegmentReady (S : Finset (HyperbolicHost (Cube D))) (N : Network D P bits)
    (sites : N.Site ↪ Fin V) (rows : N.Edge ↪ Fin E) (dummy : Fin E → N.Site)
    (pos : N.Site → SurfaceHost (Cube D) (lev+1)) (field : FieldBit (↥S) (Cube D) (lev+1) → B)
    (mask : N.Edge → Bool) (x : Raw B V E w w → Bool) : Prop where
  /-- Every site belongs to the successor catalog. -/
  valid : ∀ v, relative lev (pos v) ∈ S
  /-- The real stable pointer and width fields, including padding. -/
  names : PublicEndpoints.Represents N sites rows dummy (x ∘ Sum.inr)
  /-- The queried site payload is in the classifier's exact factor order. -/
  payload : ∀ v j, x (.inr (.inl (sites v,field j))) = siteBits (pos v) (valid v) j
  /-- The real post-mask is forwarded on every occupied cable. -/
  charge : ∀ z, x (.inl (rows z)) = mask z
  /-- Empty reserved cable numbers have a false charge. -/
  hole : ∀ i, i ∉ Set.range rows → x (.inl i) = false

/-- The actual charge-bearing frame yields both physical endpoints for a
live cable and the same reserved endpoint twice for a hole. -/
theorem SegmentReady.join_rows {S : Finset (HyperbolicHost (Cube D))} {N : Network D P bits}
    {sites : N.Site ↪ Fin V} {rows : N.Edge ↪ Fin E} {dummy : Fin E → N.Site}
    {pos : N.Site → SurfaceHost (Cube D) (lev+1)} {field : FieldBit (↥S) (Cube D) (lev+1) → B}
    {mask : N.Edge → Bool} {x : Raw B V E w w → Bool}
    (g : SegmentReady S N sites rows dummy pos field mask x) (fit : V ≤ 2^w) :
    let joined := (expand B w fit).eval x
    (∀ e, joined ∘ pairAt field (rows e) =
      endpointBits (pos (N.src e)) (pos (N.dst e)) (g.valid _) (g.valid _)) ∧
    ∀ i, i ∉ Set.range rows → let v := dummy (Packing.Names.rowSlot i)
      joined ∘ pairAt field i = endpointBits (pos v) (pos v) (g.valid v) (g.valid v) := by
  intro out
  exact ⟨expanded_occupied N sites rows dummy pos g.valid field x fit g.names g.payload,
    expanded_unused N sites rows dummy pos g.valid field x fit g.names g.payload⟩

variable {K : Type*} [Field K] [NeZero D] {A : Type} [Fintype A]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem uniformOccupiedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ {A : Type} [Fintype A] {P : Type*} {bits : P → ℕ} (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,frames⟩ := batchRow_frames enum pat e S
  refine ⟨C,k,?_⟩
  intro A instA P bits d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,hbatch,hsize⟩ := frames d hd copies sites seeds home
  obtain ⟨wire,hw,hout⟩ := Successor.exists_frame e B sites edges w seed hs he
  let read := occupiedSegmentInput e B sites edges w seed wire
  let f := read.subst (preparedSource e sf)
  refine ⟨sf,f,hbatch,?_,?_⟩
  · rw [show f.size = sf.size + read.size by simp [f,preparedSource_size]]
    rw [show read.size = (segmentInput e B sites edges w seed wire).size from occupiedSegmentInput_size ..]
    exact Nat.add_le_add hsize ((segmentInput_size e B sites edges w seed wire).trans (Nat.add_le_add_right hw _))
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  let z := Sum.elim (sf.eval geo) c
  have result := hout N bin perm positive old rows dummy first hist z src
  have geom := placement_geometry_of_reads N bin perm enum pat e S home hbatch lev hl g a old rows seed dummy geo reads
    positive first hist c (wire.eval z) result
  have heval : f.eval (Sum.elim geo c) = read.eval z := by
    funext j
    simp only [f,Frame.subst_eval,preparedSource_eval,z]
  rw [heval]
  refine ⟨?_,occupiedSegmentInput_occupied e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  rw [show read.eval z ∘ Sum.inr = (segmentInput e B sites edges w seed wire).eval z from occupiedSegmentInput_raw ..]
  refine ⟨geom.valid,segmentInput_rows e B sites edges w seed wire z N bin perm positive old rows dummy first hist result,
    ?_,segmentInput_charge e B sites edges w seed wire z N bin perm positive old rows dummy first hist src result,
    segmentInput_hole e B sites edges w seed wire z N bin perm positive old rows dummy first hist result⟩
  intro v j
  exact (segmentInput_table e B sites edges w seed wire z _).trans (geom.payload v j)

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem occupiedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Fin (edgeCapacity e edges seeds) ⊕ Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) ((f.eval (Sum.elim geo c)) ∘ Sum.inr) ∧
            ∀ i, f.eval (Sum.elim geo c) (.inl i) = true ↔
              i ∈ Set.range (outputRows e N bin perm positive first hist rows seed.toEmbedding) := by
  obtain ⟨C,k,make⟩ := uniformOccupiedGeometry_frames enum pat e S
  exact ⟨C,k,make (A := A) (P := P) (bits := bits)⟩

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames_of_reads (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (geo : BatchPorts q pat S d copies sites seeds → Bool),
          PlacementReads N bin perm enum pat S home g a old seed.toEmbedding geo →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := occupiedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f.select Sum.inr,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy geo reads positive first hist c src
  have out := (hr N bin perm lev hl g a old rows dummy geo reads positive first hist c src).1
  have eq : (f.select Sum.inr).eval (Sum.elim geo c) = f.eval (Sum.elim geo c) ∘ Sum.inr :=
    funext fun _ => Frame.select_eval ..
  rwa [eq]

set_option maxHeartbeats 1600000 in
/-- Uniform compiled transition from the copy, old-site, seed, interval and
histogram wires to the complete next-classifier input. The geometric batch is
charged once, the serializer once, and three additional gates per cable suffice. -/
theorem chargedGeometry_frames (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D)
    (e : PaidIdentity K D m) (S : Finset (HyperbolicHost (Cube D))) :
    ∃ C k : ℕ, ∀ (d : ℕ), 1 ≤ d → ∀ (copies sites edges seeds w : ℕ)
      (home : Fin sites → Fin copies) (seed : A ≃ Fin seeds),
      siteCapacity e sites seeds ≤ 2^w → edgeCapacity e edges seeds ≤ 2^w →
      let B := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∃ (sf : Frame (BatchPorts q pat S d copies sites seeds) (Fin (siteCapacity e sites seeds) × B))
        (f : Frame (BatchPorts q pat S d copies sites seeds ⊕ CableFields e A edges w)
          (Raw B (siteCapacity e sites seeds) (edgeCapacity e edges seeds) w w)),
        BatchRows enum pat e S d home sf ∧ f.size ≤ (1+siteCapacity e sites seeds)*C*(d+1)^k +
          (cost e edges seeds w + 3*edgeCapacity e edges seeds) ∧
        ∀ (N : Pack D P bits K) (bin : N.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
          (lev : ℕ) (hl : lev+1=d+2*pat.depth) (g : Placement (m := m) N bin perm (Cube D) (SurfaceHost (Cube D) (lev+1)))
          (a : PublicPlacement pat S N bin perm lev g) (old : N.layout.Site ↪ Fin sites) (rows : N.layout.Edge ↪ Fin edges)
          (dummy : Fin (edgeCapacity e edges seeds) → SiteShape e N A)
          (pick : Fin copies → Fin pat.moves) (shift : Fin copies → Cube D → gamma 1),
          (∀ v, pick (home (old v)) = a.copyMotion v) → (∀ v, shift (home (old v)) = a.oldDeck v) →
          ∀ (positive : N.layout.Edge → Bool) (first : Fin D × Bool) (hist : Counts e N bin perm)
            (c : CableFields e A edges w → Bool),
            let geo := placementInput N bin perm enum pat S d lev g a old seed.toEmbedding pick shift
            SourceData e N bin perm positive old rows seed dummy first hist (Sum.elim (sf.eval geo) c) →
            SegmentReady (pat.nextSites e S) (output e N bin perm positive first hist).layout
              (siteRows e N old seed.toEmbedding) (outputRows e N bin perm positive first hist rows seed.toEmbedding)
              dummy (g.postSites N bin perm e positive hist) (segmentField enum (pat.nextSites e S) hl)
              (postMask N bin perm e positive hist) (f.eval (Sum.elim geo c)) := by
  obtain ⟨C,k,frames⟩ := chargedGeometry_frames_of_reads (P := P) (bits := bits) (A := A) enum pat e S
  refine ⟨C,k,?_⟩
  intro d hd copies sites edges seeds w home seed hs he B
  obtain ⟨sf,f,hbatch,hsize,hr⟩ := frames d hd copies sites edges seeds w home seed hs he
  refine ⟨sf,f,hbatch,hsize,?_⟩
  intro N bin perm lev hl g a old rows dummy pick shift hp hshift positive first hist c geo src
  exact hr N bin perm lev hl g a old rows dummy geo
    (placementInput_reads N bin perm enum pat S d lev g a old seed.toEmbedding pick shift home hp hshift)
    positive first hist c src

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPacketFrame

/-! # Public scalar fields of the three-stage literal packet startup -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins

/-- The ordinary public parameter at the specified zero-based frame field. -/
def operand {w : ℕ} (pub : Arg → Word w) (i : ℕ) : ℕ := readings pub (Fin.ofNat 32 (i+1))

/-- The joint startup needs only broadcast geometry, pin geometry and the three scalar
fields of each gather/decoder. The same field can occur in two of the shared layouts. -/
structure PacketFrame (L : Layout) (f : BroadcastFrame) (A : AdviceLayout)
    (words w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) : Prop where
  /-- Physical input and broadcast directory. -/
  broadcast : f.At pub mem
  /-- Physical pin and scratch arrays. -/
  pins : Frame L pub mem
  /-- One bit per processor, with its designated literal position. -/
  advice : A.At pub mem
  /-- Packet base, packed entry-prefix length and word width. -/
  extension : ExtendedFrame.Loaded pub mem A.dst words w

/-- The entire joint startup frame is preserved by agreement on its first 31 cells. -/
theorem PacketFrame.congr {L : Layout} {f : BroadcastFrame} {A : AdviceLayout} {words w : ℕ}
    {pub pub' : Arg → ℕ} {mem mem' : ℕ → ℕ}
    (h : PacketFrame L f A words w pub mem)
    (eq : ∀ i < 31, frameField pub' mem' i = frameField pub mem i) :
    PacketFrame L f A words w pub' mem' := by
  constructor
  · simpa only [BroadcastFrame.At, eq _ (by decide : 0 < 31), eq _ (by decide : 1 < 31),
      eq _ (by decide : 2 < 31), eq _ (by decide : 3 < 31), eq _ (by decide : 4 < 31),
      eq _ (by decide : 5 < 31), eq _ (by decide : 25 < 31)] using h.broadcast
  · obtain ⟨t,ts,p,l,k,ib,hb,width,star⟩ := h.pins
    constructor <;> rw [eq _ (by decide)] <;> assumption
  · simpa only [AdviceLayout.At,eq _ (by decide : 26 < 31),eq _ (by decide : 27 < 31),
      eq _ (by decide : 28 < 31)] using h.advice
  · simpa only [ExtendedFrame.Loaded,eq _ (by decide : 28 < 31),eq _ (by decide : 29 < 31),
      eq _ (by decide : 30 < 31)] using h.extension

/-- Each installed ordinary field is the actual next public scalar operand. -/
theorem boot_field {w : ℕ} (pub : Arg → Word w) (mem : Memory w) (i : ℕ) (hi : i < 31) :
    frameField (readings pub) (readings (bootMemory pub mem 31)) i =
      frameField (fun _ => 0) (operand pub) i := by
  have word : bootMemory pub mem 31 ((pub 0).val+i) = pub (Fin.ofNat 32 (i+1)) := by
    unfold bootMemory
    split
    · apply congrArg pub
      apply Fin.ext
      simp only [Fin.val_ofNat, Nat.add_sub_cancel_left, Nat.mod_eq_of_lt (by omega : i+1 < 32)]
    · rename_i h
      exact False.elim (h (by omega))
  simpa only [frameField, Nat.zero_add, operand, readings] using congrArg Fin.val word

/-- The shared stride and number of input sites agree in the broadcast and pin layouts. -/
theorem PacketFrame.input_extent {L : Layout} {f : BroadcastFrame} {A : AdviceLayout}
    {words w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (h : PacketFrame L f A words w pub mem) :
    L.processors * L.stride = f.processors * f.stride := by
  obtain ⟨_,ts,p,l,k,_,_⟩ := h.broadcast
  rw [← h.pins.processors,p,Layout.stride,Layout.offset,← h.pins.literal,l,←h.pins.teams,ts,←h.pins.link,k,
    BroadcastFrame.stride]
  congr 1
  omega

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledSizes

/-! # Physical sizes of the fixed diagonal processor program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter TeamScales TeamContraction
open scoped Classical

/-- The actual §7 RAM address logarithm is controlled by the branch advice
scale even when the batch size is stretched exponential. -/
theorem logWidth_le_adviceScale (σ ρ : ℝ) (n : ℕ) :
    logWidth (stretch ρ n) n ≤ adviceScale σ ρ n + 1 := by
  let r := stretch ρ n
  have hlog : logWidth r n = Nat.clog 2 (2*n*r) := by
    unfold logWidth
    rw [← Real.natCeil_logb_natCast]
    norm_cast
  change logWidth r n ≤ _
  rw [hlog]
  refine (Nat.clog_le_of_le_pow (show 2*n*r ≤ 2^(1+n+Nat.clog 2 (r+1)) from ?_)).trans ?_
  · rw [pow_add,pow_add,pow_one]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le)
      ((Nat.le_succ r).trans (Nat.le_pow_clog (by decide) _))
  · unfold adviceScale
    dsimp [r]
    omega

/-- A concrete schedule uses the source team count and exterior width,
logarithmic-power counter words, and the actual sorter and state-frame
wire names. Register count and all powers are fixed by the program. -/
noncomputable def physicalSchedule {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ) : StretchSchedule where
  σ := σ
  ρ := ρ
  positive := hσ
  separated := hσρ
  teamsPred n := teams α τ K n - 1
  link n := TeamScales.link (τ/5) (teams α τ K n) n
  word n := logWidth (stretch ρ n) n ^ wordDegree
  tally n := logWidth (stretch ρ n) n ^ tallyDegree
  multBits n := logWidth (stretch ρ n) n ^ multDegree
  Edge n := let r := stretch ρ n
            let w := logWidth r n ^ wordDegree
            Wires.Edge r reg w (Wires.sortExponent (block (τ/5) n)) (w+1)
  resources := by
    let d := max 1 (max wordDegree (max tallyDegree multDegree))
    refine ⟨4,d,?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    let M := adviceScale σ ρ n + 1
    have hM : 0 < M := Nat.succ_pos _
    have hlength : n < M := by dsimp [M,adviceScale]; omega
    have hnreal : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have htReal : (teams α τ K n : ℝ) ≤ n := (teams_le hK hn hτ hg).trans
      ((Real.rpow_le_rpow_of_exponent_le hnreal hα).trans_eq (Real.rpow_one _))
    have ht : teams α τ K n ≤ n := by exact_mod_cast htReal
    have hp (j : ℕ) (hj : j ≤ d) : logWidth (stretch ρ n) n ^ j ≤ M ^ d :=
      (Nat.pow_le_pow_left (logWidth_le_adviceScale σ ρ n) _).trans (Nat.pow_le_pow_right hM hj)
    have hw := hp wordDegree (by dsimp [d]; omega)
    have hcount := hp multDegree (by dsimp [d]; omega)
    have htot := hp tallyDegree (by dsimp [d]; omega)
    have hMp : M ≤ M^d := Nat.le_self_pow (by dsimp [d]; omega) _
    change teams α τ K n - 1 + 1 + _ + _ + _ ≤ 4*M^d
    omega

/-- On every positive length, the public schedule has exactly the stated
number of teams, including the floor in the initial copy multiplicity. -/
theorem physicalSchedule_teams {σ ρ α τ : ℝ} (hσ : 0 < σ) (hσρ : σ < ρ)
    (K : ℕ) (hK : 1 ≤ K) (hτ : 0 ≤ τ) (hg : τ * Real.logb 2 K ≤ α)
    (ha : 0 ≤ α) (hα : 2*α ≤ 1) (reg wordDegree tallyDegree multDegree : ℕ)
    {n : ℕ} (hn : 1 ≤ n) :
    (physicalSchedule hσ hσρ K hK hτ hg hα reg wordDegree tallyDegree multDegree).teamsPred n + 1 =
      teams α τ K n := by
  apply Nat.sub_add_cancel
  apply Nat.one_le_iff_ne_zero.mpr
  unfold teams
  have hw : 1 ≤ width n α := by
    apply Nat.le_floor
    simpa using Real.one_le_rpow (by exact_mod_cast hn : (1:ℝ) ≤ n) ha
  exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by omega))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryPhysical

/-! # Reading sorted packet sections from the physical geometry return

A fixed Boolean frame combines public-word sorting and its validity wire, and the
shared RAM evaluates it from the actual literal stripes. Section base and word count
are obtained from two positions in the return's own memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryFrameEncoding GeometryAdvice RoutingISA.CellPacket

variable {σ : Type*} [Fintype σ] {b k w u : ℕ}

/-- Join the runtime key/payload pin rows and upstream validity flag with one sort.
The dense output is the sorted payload bank followed by the inverse-address bank. -/
noncomputable def geometry (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    Frame σ (Outputs (2^b+2^b) w) :=
  let sorted := (sortedFrame b k w).subst (Frame.initial (Sum.inl : Stable.Input b k w → _ ⊕ Unit))
  (sorted.withInput.select (fun i : Outputs (2^b+2^b) w => i.elim
    (fun p => .inr (finSumFinEquiv.symm p.1,p.2)) (fun _ => .inl (.inr ())))).subst source

/-- No extra logic is needed to retain the validity flag or to number the two banks. -/
theorem geometry_size (source : Frame σ (Stable.Input b k w ⊕ Unit)) :
    (geometry source).size = source.size + (sortedFrame b k w).size := by
  simp [geometry,Frame.subst_size]

/-- The geometry stage preserves the source's own profile validity check. -/
theorem geometry_valid (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool) :
    (geometry source).eval x (.inr ()) = source.eval x (.inr ()) := by simp [geometry]

private theorem geometry_word (source : Frame σ (Stable.Input b k w ⊕ Unit)) (x : σ → Bool)
    (p : Bank b) (j : Fin w) :
    (geometry source).eval x (.inl (finSumFinEquiv p,j)) =
      (sortedFrame b k w).eval (fun i => source.eval x (.inl i)) (p,j) := by
  simp only [geometry, Frame.subst_eval, Frame.select_eval, Sum.elim_inl, Equiv.symm_apply_apply, Frame.withInput_eval_inr]
  congr 1
  funext i
  exact Frame.initial_eval _ _ _

/-- The two scalar loads required to address one section of the geometry output. -/
def sectionRange (mem : ℕ → ℕ) (dest : ℕ) (lo hi : Fin (2^b)) : ℕ × ℕ :=
  let l := mem (dest + (2^b+lo.val))
  let r := mem (dest + (2^b+hi.val))
  (dest+l+1,r-l-1)

/-- Reading a selected cell section from any two physical sort-result banks. -/
theorem range_read (key payload : Fin (2^b) → ℕ) (mem : ℕ → ℕ) (dest : ℕ)
    (π : Equiv.Perm (Fin (2^b))) (rank : Monotone fun i => 2*key (π i)*2^b+(π i).val)
    (words : ∀ i, mem (dest+i.val) = payload (π i))
    (locations : ∀ i, mem (dest+(2^b+i.val)) = (π.symm i).val)
    (lo hi : Fin (2^b)) (same : key lo = key hi) :
    (sectionRange mem dest lo hi).2 = (inside (key) lo hi).length ∧
    WordsAt mem (sectionRange mem dest lo hi).1 ((inside (key) lo hi).map (payload)) := by
  simp only [sectionRange,locations]
  refine ⟨interval_count _ π rank lo hi same,?_⟩
  rw [← inside_sorted _ π rank lo hi same,List.map_ofFn]
  intro j
  let i : Fin ((π.symm hi).val-(π.symm lo).val-1) := ⟨j.val,by simpa using j.isLt⟩
  have hw := words (innerIndex (π.symm lo) (π.symm hi) i)
  simpa [innerIndex,i,Nat.add_assoc] using hw

set_option maxRecDepth 4000 in
/-- Actual accepted RAM execution places every compact public packet interval at the
addresses read from its original marker rows. The assumptions are the striped literal
input, profile validity, and allocation bounds of the existing physical evaluator. -/
theorem execute_sections (source : Frame σ (Stable.Input b k w ⊕ Unit)) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (positionsFit : 2^b ≤ 2^w) :
    let g := geometry source
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let raw := fun i => source.eval input (.inl i)
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    source.eval input (.inr ()) = true →
    ∃ es z mz, Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (2^b+2^b) w w ∧
      (∀ lo hi : Fin (2^b), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input raw layout physical valid
  have accept : g.eval input (.inr ()) = true := (geometry_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accept
  obtain ⟨π,rank,payload,position⟩ := sortedFrame_values raw positionsFit
  have read (p : Bank b) : readings mz (l.dest+(finSumFinEquiv p).val) =
      value (fun j => (sortedFrame b k w).eval raw (p,j)) := by
    rw [readings,output]
    simp only [g,geometry_word,word,Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (value_lt _)
  refine ⟨es,z,mz,run,ticks,fun lo hi same => range_read (Stable.key raw) (Stable.weight raw) (readings mz) l.dest π rank
    (fun i => (read (.inl i)).trans (payload i)) (fun i => (read (.inr i)).trans (position i)) lo hi same,unique⟩

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketSiteTail

/-! # Disjoint one-copy box and tally regions of the original private string

The tally row list starts at a fixed public offset after the entire box reservation.
The native opaque packet copier and the weighted-unary scan never share a source
bit, even as the true body length varies.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellSparse.Packet.Source

/-- The padded literal holds the box at the front and the separate unary-position
description at a fixed publicly known offset. -/
def siteWithTally {description : ℕ} (width capacity : ℕ) (fs : List Factor)
    (tally : List Bool) (b : Fin description) : Bool :=
  if b.val < width+capacity then siteString width fs b else (tally[b.val-(width+capacity)]?).getD false

/-- Receiving a site string with a tally section supplies the opaque chunk's exact
input precondition, as well as the real bit words for the separate tally reader. -/
theorem siteWithTally_read {description : ℕ} (mem : ℕ → ℕ) (slot width capacity : ℕ)
    (fs : List Factor) (tally : List Bool) (room : (boxBody fs).length ≤ capacity)
    (fits : width+capacity+tally.length ≤ description)
    (received : ∀ b : Fin description, mem (slot+b.val) = (siteWithTally width capacity fs tally b).toNat) :
    Delivered (description := description) mem slot width fs ∧
      ∀ i : Fin tally.length, mem (slot+(width+capacity)+i.val) = tally[i.val].toNat := by
  constructor
  · intro b hb
    have before : b.val < width+capacity := by simp only [siteData,List.length_append,List.length_ofFn] at hb; omega
    simpa [siteWithTally,before] using received b
  · intro i
    have h := received ⟨width+capacity+i.val,by have := i.isLt; omega⟩
    simp only [siteWithTally, Nat.not_lt.mpr (Nat.le_add_right _ _), ite_false,
      Nat.add_sub_cancel_left,List.getElem?_eq_getElem i.isLt,Option.getD_some] at h
    simpa only [Nat.add_assoc] using h

end CellSparse.Packet.Source

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeHostScatterIncidence

/-! # The native host bit clock is controlled by the physical team's raw group load

Every real copied endpoint belongs to its team's coordinate group. The two
endpoints of a cable can belong to the same group, which accounts for the
factor two when passing from endpoint incidences to the manuscript's raw load.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open Physical Finset

private def twoEnds {n d : ℕ} (i : Fin (n+1)) (u : Fin d) (p : Label (n+1) d × Label (n+1) d) : ℕ :=
  (if p.1 i = u then 1 else 0) + (if p.2 i = u then 1 else 0)

private theorem sum_by_bin {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (bin : α → β) (w : α → ℕ) (cost : β → ℕ) :
    (∑ a, w a*cost (bin a)) = ∑ p, (∑ a, if bin a = p then w a else 0)*cost p := by
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  simp [ite_mul]

private theorem ends_le_raw {n d r : ℕ} (i : Fin (n+1)) (u : Fin d)
    (bin : Fin r → Label (n+1) d × Label (n+1) d) (w : Fin r → ℕ) (S : ℕ)
    (cap : ∀ p, Physical.load bin w p ≤ S) :
    (∑ e, w e*twoEnds i u (bin e)) ≤ 2*groupRaw S i u := by
  rw [sum_by_bin,Fintype.sum_prod_type]
  simp only [groupRaw,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro s _
  apply Finset.sum_le_sum
  intro t _
  have h : (∑ e, if bin e = (s,t) then w e else 0) ≤ S := cap (s,t)
  by_cases hs : s i = u <;> by_cases ht : t i = u <;>
    simp [twoEnds,hs,ht] <;> omega

/-- Width of a row that actually crosses cells; padding and already absorbed rows
can be retained in the public numbering without consuming any group capacity. -/
def Layout.liveWidth (l : Layout) (before : ℕ → ℕ) (j : Fin l.count) :=
  if l.cell before j false = l.cell before j true then 0 else l.width before j

/-- Compute the native endpoint count from the physical group owners and padded capacity.
The owner agreement is required only on live crossing cables with positive width. -/
theorem Layout.incident_le_raw {n d S : ℕ} (l : Layout) (before : ℕ → ℕ) (i : Fin (n+1))
    (pair : Fin l.count → Label (n+1) d × Label (n+1) d) (owner : Fin d → ℕ)
    (cap : ∀ p, Physical.load pair (l.liveWidth before) p ≤ S)
    (owners : ∀ j : Fin l.count, l.width before j ≠ 0 → l.cell before j false ≠ l.cell before j true →
      l.owner before j false = owner ((pair j).1 i) ∧ l.owner before j true = owner ((pair j).2 i)) :
    l.incident before ≤ 2 * ∑ u : Fin d, if owner u = l.team then groupRaw S i u else 0 := by
  have bit (j : Fin l.count) (s : Bool) :
      l.bits before j s = if owner ((if s then (pair j).2 else (pair j).1) i) = l.team then
          l.liveWidth before j else 0 := by
    by_cases zero : l.width before j = 0
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero]
    by_cases same : l.cell before j false = l.cell before j true
    · simp [Layout.bits,Layout.Owned,Layout.liveWidth,same]
    · obtain ⟨hs,ht⟩ := owners j zero same
      cases s <;> simp [Layout.bits,Layout.Owned,Layout.liveWidth,zero,same,hs,ht]
  have per (j : Fin l.count) :
      l.bits before j false+l.bits before j true =
        ∑ u : Fin d, if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := by
    simp_rw [twoEnds,mul_add,ite_add_zero]
    rw [Finset.sum_add_distrib,bit j false,bit j true]
    have once (x : Fin d) : (∑ u : Fin d, if owner u = l.team then
        if x = u then l.liveWidth before j else 0 else 0) = if owner x = l.team then l.liveWidth before j else 0 := by
      rw [Finset.sum_eq_single x]
      · simp
      · intro u _ h
        simp [Ne.symm h]
      · simp
    simp [mul_ite,once]
  rw [Layout.incident,← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ j : Fin l.count, ∑ u : Fin d,
        if owner u = l.team then l.liveWidth before j*twoEnds i u (pair j) else 0 := Finset.sum_congr rfl fun j _ => per j
    _ = ∑ u : Fin d, if owner u = l.team then (∑ j, l.liveWidth before j*twoEnds i u (pair j)) else 0 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro u _
      split <;> simp_all
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro u _
      split_ifs
      · exact ends_le_raw i u pair _ S cap
      · simp

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketTypedInitializer

/-! # The placed cell's physical packet and original site tables -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket

open VPVNP.BurstRAM CellSparse CellSparse.Packet.Source

/-- Numerical source addresses and typed placed records of one private macro call. -/
structure Placed (Site : Type) where
  /-- Number of local private wires. -/
  privateWires : ℕ
  /-- Original and public box descriptions in ordinal order. -/
  boxes : List (Box Site)
  /-- Compact repetition and wiring records. -/
  rows : List Record
  /-- Address vectors for reported multiplicities. -/
  reports : List (List ℕ)
  /-- Physical address of the received one-copy description for each original site. -/
  slot : Site → ℕ
  /-- Public width of the private length header. -/
  headerWidth : ℕ
  /-- Original private factors and relative wire positions at a site. -/
  factors : Site → List Factor
  /-- First public geometry word consumed by this cell. -/
  publicBase : ℕ
  /-- First three-word source descriptor for this cell. -/
  descriptorBase : ℕ
  /-- First external input word. -/
  externalBase : ℕ
  /-- First unpacked scratch word. -/
  scratchBase : ℕ
  /-- First output burst word. -/
  burstBase : ℕ
  /-- External input bits in private stack order. -/
  external : List Bool

/-- The typed private directory determined by the one-copy descriptions and public schedule. -/
def Placed.directory {Site : Type} (p : Placed Site) : CellSparse.Directory :=
  ⟨p.boxes.map (CellSparse.Packet.Source.factors p.factors),p.rows,p.reports⟩

/-- Compact parts of the placed cell in generator order. -/
def Placed.parts {Site : Type} (p : Placed Site) : List (CellSparse.Packet.Source.Part Site) :=
  plan p.privateWires p.boxes p.rows p.reports

/-- The physical initializer reads public words contiguously and original boxes at
their delivery slot, independently of the copy counts in the private directory. -/
def Placed.task {Site : Type} (p : Placed Site) : Task where
  descriptorBase := p.descriptorBase
  externalBase := p.externalBase
  scratchBase := p.scratchBase
  burstBase := p.burstBase
  chunks := chunks p.slot p.headerWidth p.factors p.publicBase p.parts
  external := p.external

/-- The payload emitted for this placed cell is its actual sparse private generator input. -/
theorem Placed.payload {Site : Type} (p : Placed Site) :
    p.task.payload = CellSparse.Packet.input p.directory p.privateWires p.external := by
  have eq := packet_bits p.slot p.headerWidth p.factors p.privateWires p.boxes p.rows p.reports p.publicBase
  change RationalHitting.StackLanguage.codeWord _ ++ p.external = RationalHitting.StackLanguage.codeWord _ ++ _
  exact congrArg (fun xs => RationalHitting.StackLanguage.codeWord xs ++ p.external) eq

/-- Instantiate the actual initializer from its public memory image, private source
deliveries and local external assignment. The private generator data is produced by
the RAM program and is not part of the input memory conditions. -/
theorem Placed.initialize {Site : Type} {w : ℕ} (p : Placed Site)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (regs : p.task.Registers s) (room : p.task.Room w) (description : ℕ)
    (rows : WordsAt (readings m) p.descriptorBase (descriptors p.task.chunks))
    (words : WordsAt (readings m) p.publicBase (p.parts.flatMap Part.publicBuffer))
    (sent : ∀ j, Part.original j ∈ p.parts → Delivered (description := description) (readings m)
      (p.slot j) p.headerWidth (p.factors j))
    (bodyRoom : ∀ j, p.headerWidth+(boxBody (p.factors j)).length ≤ description)
    (bodyFits : ∀ j, (boxBody (p.factors j)).length < 2^p.headerWidth)
    (external : CompactWrite.Source m p.externalBase p.external) :
    BoundedRun pub macros initializer s m (p.task.cost w) (fun z =>
      z.reg 5 = p.burstBase ∧
      z.reg 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length ∧
      z.mem = readings (p.task.image m)) := by
  have input : p.task.Stored m :=
    ⟨rows,chunks_stored (readings m) p.slot p.headerWidth p.factors p.parts p.publicBase sent bodyRoom bodyFits words,
      external⟩
  apply (initializer_run pub macros p.task s m regs input room).mono le_rfl
  rintro z ⟨base,count,mem⟩
  exact ⟨base,by simpa only [Task.burst,p.payload] using count,mem⟩

/-- At the returned address and count, the original opaque tables occur in the exact
private-program packet read by the finite-width native call instruction. -/
theorem Placed.previous {Site : Type} {w : ℕ} (p : Placed Site) {s : Bank w} {m m' : Memory w}
    (base : readings s 5 = p.burstBase)
    (count : readings s 15 = (CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external)).length)
    (mem : readings m' = readings (p.task.image m)) :
    TeamRAM.previous m' (.burst (s 5).val (s 15).val) =
      CompactFrame.pack w (CellSparse.Packet.input p.directory p.privateWires p.external) := by
  have eq : p.task.burst w = _ := congrArg (CompactFrame.pack w) p.payload
  rw [←eq]
  exact initializer_burst p.task base (count.trans (congrArg List.length eq.symm)) mem

end RoutingISA.CellPacket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATypedBatchModel

/-!
# A public task directory for preparing privately typed cell arguments

Each row names the chunk range, the live boundary range, the temporary bit region,
the compact output and the owner word of the final three-word call row. The caller
stores the *returned* pointer and word count into the two argument columns.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.TypedBatch

open VPVNP.BurstRAM Packing.Directory.ISA
open RationalHitting.StackLanguage

/-- Addresses and decoded contents of one task of the current team. -/
structure Task where
  /-- The actual public/private chunk initializer and its live memory interpretation. -/
  cell : CellPacket.Task
  /-- Address of the owner column in the outer call directory. -/
  callRow : ℕ

/-- Publish the returned start and word count to the directory read by the dispatch loop. -/
def Task.publish {w : ℕ} (t : Task) (m : Memory w) : Memory w :=
  Function.update (Function.update m (t.callRow+1) (DiagonalResidueRAM.word w t.cell.burstBase))
    (t.callRow+2) (DiagonalResidueRAM.word w (t.cell.burst w).length)

/-- Cumulative stores after the first tasks of this team. -/
def written {w : ℕ} (original : Memory w) (tasks : ℕ → Task) : ℕ → Memory w
  | 0 => original
  | j+1 => (tasks j).publish ((tasks j).cell.image (written original tasks j))

/-- Exact contents of the seven words consumed by a row of the task scan. -/
def Task.Stored {w : ℕ} (t : Task) (m : Memory w) (base i : ℕ) : Prop :=
  let a := base+7*i
  (m a).val=t.cell.descriptorBase ∧ (m (a+1)).val=(t.cell.descriptorBase+3*t.cell.chunks.length) ∧ (m (a+2)).val=t.cell.externalBase ∧
    (m (a+3)).val=t.cell.external.length ∧ (m (a+4)).val=t.cell.scratchBase ∧ (m (a+5)).val=t.cell.burstBase ∧
    (m (a+6)).val=t.callRow

/-- Set the independent outer cursor and constants for scanning seven-word tasks. -/
def setup : Code := .block [.constant 43 0, .constant 44 7, .constant 47 1]

/-- Fetch the seven actual parameters, then install the one-cell initializer's constants. -/
def fetch : Code := .block [
  .binary .mul 45 43 44, .binary .add 45 41 45, .load 2 45,
  .binary .add 45 45 47, .load 3 45,
  .binary .add 45 45 47, .load 4 45,
  .binary .add 45 45 47, .load 5 45,
  .binary .add 45 45 47, .load 6 45,
  .binary .add 45 45 47, .load 7 45,
  .binary .add 45 45 47, .load 46 45,
  .constant 0 0, .constant 1 1, .constant 18 2, .copy 8 40, .copy 20 6]

/-- Store the actual initializer outputs and advance the task cursor. -/
def publish : Code := .block [.binary .add 45 46 47, .store 45 5, .binary .add 45 45 47,
  .store 45 15, .binary .add 43 43 47]

/-- One physical task; the initializer is a fixed subprogram independent of the row. -/
def body : Code := .seq fetch (.seq CellPacket.initializer publish)

/-- The complete fixed scan of the current team's preparation tasks. -/
def scan : Code := .seq setup (.whileLt 43 42 body)

/-- High registers that survive each cell initializer and remain live between tasks. -/
def Ready {w : ℕ} (base count i : ℕ) (s : Bank w) : Prop :=
  (s 40).val=w ∧ (s 41).val=base ∧ (s 42).val=count ∧ (s 43).val=i ∧
    (s 44).val=7 ∧ (s 47).val=1

end RoutingISA.TypedBatch

end BorderVNP
end Computability
end OAI

end
