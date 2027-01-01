module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0248
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0166
public import OAI.Computability.BorderVNP.PlaneProof.S0209
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0188
public import OAI.Computability.BorderVNP.PlaneProof.S0138
public import OAI.Computability.BorderVNP.PlaneProof.S0094
public import OAI.Computability.BorderVNP.PlaneProof.S0082
public import OAI.Computability.BorderVNP.PlaneProof.S0040

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedCovers

/-! # Exact coverage by the inherited sparse layer

The real interval starts stay inside both generations of incidence words,
every emitted lane reads its specified physical successor, and every old
input bit belongs to a row. This discharges the coverage premise of the
unique-staging calculation for the concrete combining operation.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.SeedIntervals Shortening.CombiningStep
open scoped Classical

variable {D m : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
variable {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
variable {S : Type} [Fintype S] (bin : p.layout.Edge → Option S) (perm : Fin D → Equiv.Perm S)
variable (binName : S → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
variable (v : p.layout.Site)
private noncomputable abbrev G := (output e p bin perm positive first q).layout
variable {old next np : ℕ} (oldID : p.layout.Edge ↪ Fin old) (nextID : (G e p bin perm positive first q).Edge ↪ Fin next) (portID : P ↪ Fin np)
local notation3 "G₀" => G e p bin perm positive first q
local notation3 "rows₀" => layerSlice e p bin perm binName positive first q v oldID nextID portID
local notation3 "cuts₀" => layerCuts e p bin perm binName positive first q v oldID nextID portID
local notation3 "read₀" => layerRead e p bin perm positive first q v oldID nextID portID
local notation3 "old₀" => sourceOrder p.layout oldID portID v
local notation3 "new₀" => sourceOrder G₀ nextID portID (.inl v)
local notation3 "d₀" => priorDescriptor (m := m) p bin perm binName

private theorem row_limits (r : LayerRow p v) :
    (rows₀ r).oldStart + (rows₀ r).width ≤ incoming p.layout v ∧
      (rows₀ r).newStart + (rows₀ r).width ≤ incoming G₀ (.inl v) := by
  rcases r with ⟨z,b⟩ | u
  · let z' := oldBandWire e p bin perm positive first q v z b
    have h := priorEnd (m := m) p bin perm binName v z b
    have ho := wireEnd_le p.layout oldID portID v z
    have hn := wireEnd_le G₀ nextID portID (.inl v) z'
    have hw : (G₀).width z'.val = (d₀ z.val b).span :=
      (oldBandWire_width e p bin perm positive first q v z b).trans (priorSpan (m := m) p bin perm binName v z b)
    change wireStart p.layout oldID portID v z + (d₀ z.val b).localStart + (d₀ z.val b).span ≤ _ ∧
      wireStart G₀ nextID portID (.inl v) z' + (d₀ z.val b).span ≤ _
    refine ⟨?_, hw ▸ hn⟩
    exact (Nat.add_assoc _ _ _).le.trans ((Nat.add_le_add_left h _).trans ho)
  · exact ⟨portEnd_le p.layout oldID portID v u,portEnd_le G₀ nextID portID (.inl v)
      (portOfOld e p bin perm positive first q v u)⟩

private theorem band_ordinal (z : Incident p.layout v) (b : Band D)
    (k : Fin ((layout p.layout bin perm m).width (z.val,b))) :
    let kOld := old₀ (.inl ⟨z,(p.layout.bandOrder (label p.layout bin perm m) z.val b k).val⟩)
    kOld.val = (rows₀ (.inl (z,b))).oldStart+k.val ∧
      (read₀ kOld).val = (rows₀ (.inl (z,b))).newStart+k.val := by
  intro kOld
  constructor
  · rw [show kOld.val = _ from wireOrdinal p.layout oldID portID v z _,priorOrdinal (m := m) p bin perm binName]
    exact (Nat.add_assoc _ _ _).symm
  · change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ _)))).val = _
    rw [Equiv.symm_apply_apply,lane_band]
    exact wireOrdinal G₀ nextID portID (.inl v) (oldBandWire e p bin perm positive first q v z b)
      (Fin.cast (oldBandWire_width e p bin perm positive first q v z b).symm k)

private theorem row_lane (r : LayerRow p v) (i : Fin ((rows₀ r).width)) :
    ∃ k : Fin (incoming p.layout v), k.val = (rows₀ r).oldStart+i.val ∧
      (read₀ k).val = (rows₀ r).newStart+i.val := by
  rcases r with ⟨z,b⟩ | u
  · let j := Fin.cast (priorSpan (m := m) p bin perm binName v z b).symm i
    exact ⟨_,band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j⟩
  · let k := old₀ (.inr ⟨u,i⟩)
    refine ⟨k,portOrdinal p.layout oldID portID v u i,?_⟩
    change (new₀ (laneOfOld e p bin perm positive first q v ((old₀).symm (old₀ (.inr ⟨u,i⟩))))).val = _
    rw [Equiv.symm_apply_apply]
    exact portOrdinal G₀ nextID portID (.inl v) (portOfOld e p bin perm positive first q v u) i

/-- The genuine sparse intervals of this retained site cover exactly its named old
incidence lanes in the two virtual address arrays, for every histogram branch. -/
theorem layer_covers : Covers (incoming p.layout v) (incoming G₀ (.inl v)) cuts₀ read₀ := by
  have hm {x : Slice} : x ∈ cuts₀ ↔ ∃ r, x = rows₀ r :=
    mem_layerCuts e p bin perm binName positive first q v oldID nextID portID
  have lim := row_limits e p bin perm binName positive first q v oldID nextID portID
  have hold : ∀ s ∈ cuts₀, s.oldStart+s.width ≤ incoming p.layout v := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).1
  have hnew : ∀ s ∈ cuts₀, s.newStart+s.width ≤ incoming G₀ (.inl v) := by
    intro s hs
    obtain ⟨r,rfl⟩ := hm.mp hs
    exact (lim r).2
  refine ⟨hold,hnew,?_,?_⟩
  · intro s hs i
    obtain ⟨r,rfl⟩ := (hm.mp hs)
    obtain ⟨k,hk,hn⟩ := row_lane e p bin perm binName positive first q v oldID nextID portID r i
    exact (congrArg (fun x => (read₀ x).val) (Fin.ext hk).symm).trans hn
  · intro k
    obtain ⟨(⟨z,i⟩ | ⟨u,i⟩),rfl⟩ := (old₀).surjective k
    · obtain ⟨⟨b,j⟩,rfl⟩ := (p.layout.bandIndex (label p.layout bin perm m) z.val).surjective i
      let r : LayerRow p v := .inl (z,b)
      refine ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,Fin.cast (priorSpan (m := m) p bin perm binName v z b) j,?_⟩
      exact (band_ordinal e p bin perm binName positive first q v oldID nextID portID z b j).1.symm
    · let r : LayerRow p v := .inr u
      exact ⟨rows₀ r,hm.mpr ⟨r,rfl⟩,i,(portOrdinal p.layout oldID portID v u i).symm⟩

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicParallelNames

/-!
# Stable geometry and cable names across the disjoint union of packs

The public rectangles use the product ordering of copy and row. A hole in
the union belongs to exactly one child's rectangle and points at the very
same child dummy site. This remains true when the allocator internally
permutes its padded slots.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicParallel

open Cover PublicSegments PublicEndpoints PublicRelative Crossing Packing Packing.Names Epoch Catalog ParseBatchSort
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

variable {copies V E w D lev : ℕ} {B : Type*} [Fintype B] {P : Type} {bits : P → ℕ} {R : Type*}

/-- Stable names for a sigma family of site or cable records. -/
def parallelName {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V) :
    (Σ i, X i) ↪ Fin (copies*V) where
  toFun z := flat z.1 (names z.1 z.2)
  inj' := by
    rintro ⟨i,x⟩ ⟨j,y⟩ eq
    have h := finProdFinEquiv.injective eq
    obtain rfl : i=j := congrArg Prod.fst h
    obtain rfl : x=y := (names i).injective (congrArg Prod.snd h)
    rfl

/-- Occupancy of a global rectangle entry is exactly occupancy of the local row. -/
theorem parallelName_mem {X : Fin copies → Type*} (names : ∀ i, X i ↪ Fin V)
    (i : Fin copies) (r : Fin V) :
    flat i r ∈ Set.range (parallelName names) ↔ r ∈ Set.range (names i) := by
  constructor
  · rintro ⟨⟨j,v⟩,h⟩
    have hh := finProdFinEquiv.injective h
    obtain rfl : j=i := congrArg Prod.fst hh
    exact ⟨v,congrArg Prod.snd hh⟩
  · rintro ⟨v,rfl⟩
    exact ⟨⟨i,v⟩,rfl⟩

private noncomputable def slotNumber (n : ℕ) : Fin n ≃ Fin n :=
  (Fintype.equivFin (Fin n)).trans (finCongr (Fintype.card_fin n))

/-- Reserved site of the global padded slot. Undo the global slot permutation
before reading the child, then apply the local slot permutation. -/
noncomputable def parallelDummy {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (r : Fin (copies*E)) : Σ i, X i :=
  let z := finProdFinEquiv.symm (slotNumber _ r)
  ⟨z.1,dummy z.1 (rowSlot z.2)⟩

/-- The site behind a global hole is precisely the reserved site in its child. -/
theorem parallelDummy_slot {X : Fin copies → Type*} (dummy : ∀ i, Fin E → X i)
    (i : Fin copies) (r : Fin E) :
    parallelDummy dummy (rowSlot (flat i r)) = ⟨i,dummy i (rowSlot r)⟩ := by
  have h : slotNumber _ (rowSlot (flat i r)) = flat i r := (slotNumber _).apply_symm_apply _
  exact congrArg (fun z : Fin copies × Fin E => (⟨z.1,dummy z.1 (rowSlot z.2)⟩ : Σ i, X i))
    ((congrArg finProdFinEquiv.symm h).trans (unflat_flat i r))

variable (input : Fin copies → Pack D P bits R)
variable (sites : ∀ i, (input i).layout.Site ↪ Fin V) (rows : ∀ i, (input i).layout.Edge ↪ Fin E)
variable (dummy : ∀ i, Fin E → (input i).layout.Site)

private theorem stored_occupied {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (e : N.Edge) (side : Bool) : storedSite N s r pad (r e) side = s (if side then N.src e else N.dst e) := by
  cases side
  · exact congrArg s (dst_slot N r pad e)
  · exact congrArg s (src_slot N r pad e)

private theorem stored_unused {P' : Type*} {b' : P' → ℕ} (N : Network D P' b')
    (s : N.Site ↪ Fin V) (r : N.Edge ↪ Fin E) (pad : Fin E → N.Site)
    (i : Fin E) (hi : i ∉ Set.range r) (side : Bool) : storedSite N s r pad i side = s (pad (rowSlot i)) := by
  cases side
  · exact congrArg s (unused_row N r pad i hi).2.1
  · exact congrArg s (unused_row N r pad i hi).1

/-- The parallel padded source or destination site is the child padded site at the exact global offset. -/
theorem storedSite_parallel (i : Fin copies) (r : Fin E) (side : Bool) :
    storedSite (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) (flat i r) side =
      flat i (storedSite (input i).layout (sites i) (rows i) (dummy i) r side) := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    change storedSite _ _ _ _ (parallelName rows ⟨i,u⟩) side = _
    refine (stored_occupied (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy) ⟨i,u⟩ side).trans ?_
    refine Eq.trans ?_ (congrArg (flat i) (stored_occupied (input i).layout (sites i) (rows i) (dummy i) u side)).symm
    cases side <;> rfl
  · rw [stored_unused (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (flat i r) (fun hh => h ((parallelName_mem rows i r).mp hh)) side,
      stored_unused (input i).layout (sites i) (rows i) (dummy i) r h side,
      parallelDummy_slot]
    rfl

/-- Width at every global row, including a hole, is exactly the child row's width. -/
theorem storedWidth_parallel (i : Fin copies) (r : Fin E) :
    storedWidth (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r) =
      storedWidth (input i).layout (rows i) (dummy i) r := by
  by_cases h : r ∈ Set.range (rows i)
  · obtain ⟨u,rfl⟩ := h
    exact (width_slot (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) ⟨i,u⟩).trans
      (width_slot (input i).layout (rows i) (dummy i) u).symm
  · exact (unused_row (parallelPacks input).layout (parallelName rows) (parallelDummy dummy) (flat i r)
      (fun hh => h ((parallelName_mem rows i r).mp hh))).2.2.trans ((unused_row (input i).layout (rows i) (dummy i) r h).2.2.symm)

/-- The global public arrays preserve the complete actual parallel layout,
all opaque payload fields, live masks, false hole masks and local geometric
catalogs. The only width condition concerns the size of the combined site IDs. -/
theorem merge_ready {S : Finset (HyperbolicHost (Cube D))}
    (pos : ∀ i, (input i).layout.Site → SurfaceHost (Cube D) (lev+1))
    (field : FieldBit (↥S) (Cube D) (lev+1) → B) (mask : ∀ i, (input i).layout.Edge → Bool)
    (x : Fin copies → Raw B V E w w → Bool)
    (hchild : ∀ i, SegmentReady S (input i).layout (sites i) (rows i) (dummy i) (pos i) field (mask i) (x i))
    (fit : copies*V ≤ 2^w) {f : Frame (Fin copies × Raw B V E w w) (Raw B (copies*V) (copies*E) w w)}
    (merge : MergeRows f) :
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => pos v.1 v.2) field (fun c => mask c.1 c.2) (f.eval fun z => x z.1 z.2) := by
  let z : Fin copies × Raw B V E w w → Bool := fun t => x t.1 t.2
  refine ⟨fun v => (hchild v.1).valid v.2,⟨?_,?_⟩,?_,?_,?_⟩
  · intro j side
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change address ((f.eval z) ∘ Sum.inr) (flat i r) side = _
    let v := storedSite (input i).layout (sites i) (rows i) (dummy i) r side
    have hloc : address (fun b => z (i,.inr b)) r side = v.val := (hchild i).names.addresses r side
    have hbound : v.val + V*i.val < 2^w := (flat i v).isLt.trans_le fit
    refine (merge.address z i r side (hloc ▸ hbound)).trans ?_
    rw [hloc]
    exact (congrArg Fin.val (storedSite_parallel input sites rows dummy i r side)).symm
  · intro j
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    change value (fun b => f.eval z (.inr (.inr (flat i r,.inl b)))) = _
    simp only [merge.width,z]
    exact ((hchild i).names.widths r).trans (storedWidth_parallel input rows dummy i r).symm
  · rintro ⟨i,v⟩ j
    exact (merge.site z i (sites i v) (field j)).trans ((hchild i).payload v j)
  · rintro ⟨i,e⟩
    exact (merge.mask z i (rows i e)).trans ((hchild i).charge e)
  · intro j hj
    obtain ⟨⟨i,r⟩,rfl⟩ := finProdFinEquiv.surjective j
    exact (merge.mask z i r).trans ((hchild i).hole r (fun hh => hj ((parallelName_mem rows i r).mpr hh)))

end Shortening.PublicParallel

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAEvalCoreTicks

/-! # Combined physical clock for startup, pins, and actual transmissions

These passes run on every signed evaluation path. Their sum includes the
original register-frame stores, all true advice and pin reads, the physical
branch, the native route tables, both validators and the per-team payload
scans. Only the group-local data and the public geometry remain to be charged
when applying equation (8.3).
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Finset Filter
open TeamContraction.ProcessorSlots

/-- The concrete clock allowances of the linked startup, branch, pin and
transmission instructions on one evaluating team. -/
def coreTicks {w : ℕ} (count : ℕ) (f : BroadcastFrame) (l : TableLayout) (row : ℕ → TableRow)
    (actual : ℕ → Transmission.Range w) (self : Word w) : ℕ :=
  jointBudget count w + 2 + (pinSetup.slots+17*(f.processors*f.literal)+1) +
  routingCheckTicks f l row +
  (Transmission.setup.slots + (20+Transmission.decision.depth)*l.count +
    (∑ i ∈ range l.count, (actual i).teamCost self) + 1)

/-- At the paper's scales the physical instruction allowances use at most a
fixed multiple of the exterior budget, the public cubic table, the number of
records and processors. This includes every co-located copy or guess. -/
theorem eventually_coreTicks {α ξ : ℝ} (gap : ξ < α/3) :
    ∀ᶠ n : ℕ in atTop, ∀ (w base count : ℕ) (f : BroadcastFrame) (l : TableLayout)
      (row : ℕ → TableRow) (actual : ℕ → Transmission.Range w) (self : Word w) (u : Fin l.teams)
      (src dst : Fin l.count → Fin l.teams) (data : Fin l.count → Bool),
      f.Fits w base → f.teams = l.teams → f.link = TeamScales.link ξ f.teams n →
      f.literal ≤ TeamScales.literal α n → w ≤ count → count ≤ f.processors →
      (∀ v, ∑ j, Routing.demand (l.widthMatrix row) v j ≤ TeamScales.exterior ξ f.processors n/64) →
      (∀ i : Fin l.count, (self = (actual i).teamA ↔ src i = u) ∧ (self = (actual i).teamB ↔ dst i = u)) →
      256*(Routing.teamBits src (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) (!data ·) u +
        Routing.teamBits dst (fun i ↦ (actual i).width.val) data u) ≤ TeamScales.exterior ξ f.processors n →
      Routing.teamBits src (fun i ↦ (actual i).width.val) data u ≤ 3*f.processors*TeamScales.literal α n →
      coreTicks count f l row actual self ≤
        2048*(TeamScales.exterior ξ f.processors n+(l.teams+1)^3+l.count+f.processors+1) := by
  filter_upwards [TeamScales.eventually_literals_le gap 17] with n hl
  intro w base count f l row actual self u src dst data fit same link lit wc cr traffic ends assigned outgoing
  let X := TeamScales.exterior ξ f.processors n
  have router := routingCheckTicks_le f l row fit same ξ n link traffic
  have bits := Transmission.sum_teamCost_le actual self u src dst data ends
  have ho : 17*(f.processors*f.literal) ≤ X := by
    have hh := (Nat.mul_le_mul_left (17*f.processors) lit).trans (hl f.processors)
    rwa [Nat.mul_assoc] at hh
  have out := Nat.mul_le_mul_left 17 outgoing
  have litOut := hl f.processors
  have factor : 17*(3*f.processors*TeamScales.literal α n) =
      3*(17*f.processors*TeamScales.literal α n) := by ring
  rw [factor] at out
  unfold coreTicks jointBudget
  change 126+(41+count*10+1)+(19+8*81*(w+1)+8)+2+(44+17*(f.processors*f.literal)+1)+
    routingCheckTicks f l row+(19+24*l.count+(∑ i ∈ range l.count, (actual i).teamCost self)+1) ≤ _
  change 17*f.processors*TeamScales.literal α n ≤ X at litOut
  change routingCheckTicks f l row ≤ 768*(X+(l.teams+1)^3+l.count+1) at router
  change _ ≤ X at assigned
  change _ ≤ 2048*(X+(l.teams+1)^3+l.count+f.processors+1)
  omega

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryDescriptors

/-! # Three addressed fields for each sparse cell chunk

Public chunks use the returned positions of the first and last words of their
own section. Original boxes use the independently computed site delivery pointer.
Filtering these descriptors by cell gives the exact native chunk table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open Packing.Word RoutingISA.CellPacket CellSparse CellSparse.Packet.Source

/-- Source-word references of a public block, or the upstream absolute received-slot
operand of an original box. Neither alternative contains private factor bytes. -/
inductive Reference (N : ℕ) (E : Type*) where
  | words (first last : Fin N)
  | site (slot : E)
  | blank

variable {C N p d k w : ℕ} {E S : Type*}

-- Only the finite source ordinal is used in the public chunk expressions.
/-- A reference generates exactly three output words for the native dispatcher. -/
def Reference.fields (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    Reference N E → Fin 3 → WidthExpr (E ⊕ Fin (2^p))
  | .words first last => publicDescriptor dest (Markers.dataRow fit first) (Markers.dataRow fit last)
  | .site slot => privateDescriptor slot H
  | .blank => fun _ => .const 0

/-- Concrete three words read by a cell, obtained by evaluating the public
expressions. -/
def Reference.values (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ)
    (ref : Reference N E) : List ℕ := List.ofFn fun j => ((ref.fields fit dest H) j).eval oper

private theorem values_words (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (a b : Fin N) :
    (Reference.words a b).values fit dest H oper =
      [0,dest+oper (.inr (Markers.dataRow fit a)),
       oper (.inr (Markers.dataRow fit b))-oper (.inr (Markers.dataRow fit a))+1] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,publicDescriptor,addressExpr,extentExpr,
    WidthExpr.eval,Op.apply]

private theorem values_site (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (slot : E) :
    (Reference.site slot).values fit dest H oper = [1,oper (.inl slot),H] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,privateDescriptor,WidthExpr.eval]

/-- An unused reserved descriptor is a triple of zeros before the local tally scan. -/
theorem Reference.values_blank (fit : C+N+C ≤ 2^p) (dest H : ℕ) (oper : E ⊕ Fin (2^p) → ℕ) :
    (Reference.blank : Reference N E).values fit dest H oper = [0,0,0] := by
  simp [Reference.values,List.ofFn_succ,Reference.fields,WidthExpr.eval]

/-- Word-size checks for every descriptor field and each of its intermediates.
The same check works before selecting any private values or actual permutation. -/
theorem Reference.fits (fit : C+N+C ≤ 2^p) (dest H : ℕ) (up : Columns p d k w E → Bool)
    (π : Equiv.Perm (Fin (2^p))) (ref : Reference N E) (i : Fin 3)
    (endFit : dest+2^p < 2^w) (headerFit : H < 2^w) (one : 1 < 2^w) :
    (ref.fields fit dest H i).Fits w (operands up π) := by
  have hw : w ≠ 0 := by rintro rfl; simp at one
  cases ref with
  | words a b =>
    have ha := (π.symm (Markers.dataRow fit a)).isLt
    have hb := (π.symm (Markers.dataRow fit b)).isLt
    fin_cases i <;> simp [Reference.fields,publicDescriptor,addressExpr,extentExpr,
      WidthExpr.Fits,WidthExpr.eval,Op.apply,operands,hw] <;> omega
  | site s =>
    have hs := ParseBatchSort.value_lt (fun j : Fin w => up (.inr (.inr (.inl (s,j)))))
    fin_cases i <;> simp [Reference.fields,privateDescriptor,WidthExpr.Fits,operands,hw,hs,headerFit]
  | blank => exact Nat.two_pow_pos _

/-- Source references certify the first/last *raw* word at each public prefix.
The site clause checks an individual geometry slot operand. The private body
remains wholly absent from the reference and from all its address arithmetic. -/
inductive Links {Site : Type} (owner : Fin N → Fin C) (c : Fin C) (arg : E → ℕ)
    (slot : Site → ℕ) : ℕ → List (CellSparse.Packet.Source.Part Site) → List (Reference N E) → Prop
  | nil (pos) : Links owner c arg slot pos [] []
  | words {pos : ℕ} {xs : List ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
      (a b : Fin N) (nonempty : 0 < xs.length)
      (firstOwner : owner a = c) (lastOwner : owner b = c)
      (first : (((List.finRange N).take a.val).filter fun t => decide (owner t = c)).length = pos)
      (last : (((List.finRange N).take b.val).filter fun t => decide (owner t = c)).length = pos+xs.length-1)
      (rest : Links owner c arg slot (pos+xs.length) ps refs) :
      Links owner c arg slot pos (.publicWords xs :: ps) (.words a b :: refs)
  | site {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)} (j : Site) (s : E)
      (pointer : arg s = slot j) (rest : Links owner c arg slot pos ps refs) :
      Links owner c arg slot pos (.original j :: ps) (.site s :: refs)

/-- All addresses and lengths in the three-word array coincide with the native
typed source plan, including the variable cell-wide record tail. -/
theorem Links.descriptors {Site : Type} {owner : Fin N → Fin C} {c : Fin C} {arg : E → ℕ}
    {slot : Site → ℕ} {pos : ℕ} {ps : List (CellSparse.Packet.Source.Part Site)} {refs : List (Reference N E)}
    (h : Links owner c arg slot pos ps refs) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (fs : Site → List Factor) (π : Equiv.Perm (Fin (2^p)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^p+(π i).val) :
    refs.flatMap (Reference.values fit dest H (Sum.elim arg (fun i => (π.symm i).val))) =
      RoutingISA.CellPacket.descriptors
        (chunks slot H fs (dest+(π.symm (Markers.start fit c)).val+1+pos) ps) := by
  induction h with
  | nil => rfl
  | @words pos xs ps refs a b nonempty firstOwner lastOwner first last rest ih =>
    have ha := (Markers.rank_prefix fit owner c π sorted a firstOwner).trans (congrArg (_ + ·) first)
    have hb := (Markers.rank_prefix fit owner c π sorted b lastOwner).trans (congrArg (_ + ·) last)
    simp only [List.flatMap_cons,values_words,Sum.elim_inr,chunks,RoutingISA.CellPacket.descriptors,
      List.cons_append,List.nil_append,Chunk.descriptor,ha,hb] at ih ⊢
    rw [ih]
    have length_eq (r : ℕ) : r+1+(pos+xs.length-1)-(r+1+pos)+1 = xs.length := by omega
    rw [length_eq]
    simp only [Nat.add_assoc]
  | site j s pointer rest ih =>
    simp only [List.flatMap_cons,values_site,Sum.elim_inl,pointer,chunks,
      RoutingISA.CellPacket.descriptors,List.cons_append,List.nil_append,Chunk.descriptor] at ih ⊢
    rw [ih]

/-- Global sparse descriptor source rows. Triples are adjacent in raw order and
receive the common runtime owner of their part. -/
def descriptorRows (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    List (Fin C × WidthExpr (E ⊕ Fin (2^p))) :=
  parts.flatMap fun z => (List.ofFn (z.2.fields fit dest H)).map (fun e => (z.1,e))

/-- The padded sort reserves exactly three live input words per source part. -/
theorem descriptorRows_length (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ) :
    (descriptorRows parts fit dest H).length = 3*parts.length := by
  induction parts with
  | nil => rfl
  | cons hd tl ih => simp [descriptorRows] at ih ⊢; omega

/-- Stable selection keeps all three words of each part and no field from other
cells, even if several parts reference the same static payload. -/
theorem select_descriptors (parts : List (Fin C × Reference N E)) (fit : C+N+C ≤ 2^p) (dest H : ℕ)
    (oper : E ⊕ Fin (2^p) → ℕ) (c : Fin C) :
    ((descriptorRows parts fit dest H).filter (fun v => decide (v.1 = c))).map
      (fun v => v.2.eval oper) =
      ((parts.filter (fun v => decide (v.1 = c))).map Prod.snd).flatMap (Reference.values fit dest H oper) := by
  induction parts with
  | nil => rfl
  | cons z ps ih =>
    by_cases eqn : z.1 = c <;>
      simp [descriptorRows,List.ofFn_succ,Reference.values,eqn] at ih ⊢ <;> exact ih

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryExecute

/-! # Simultaneous physical public-word and descriptor arrays

Executing the one advised geometry gate table writes the original-word and chunk
directory intervals. The first sort's returned ranks are the real inputs to address
arithmetic in the second sort. Both kinds of section can be empty.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry

open PackedHistogram ParseBatchSort VPVNP.VerifierNetwork GeometryFrameEncoding Packing.Word
open VPVNP VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM
open GeometryAdvice RoutingISA.CellPacket

variable {σ E : Type*} [Fintype σ] [Fintype E] {p d k w u : ℕ}

/-- The descriptor sort's dense region directly follows the public words and ranks. -/
def descriptorBank (dest p : ℕ) : ℕ := dest+(2^p+2^p)

set_option maxRecDepth 4500 in
/-- Native execution from the actual geometry stripes returns both compact arrays at
their computed addresses, together with the unique trace and full serialization charge. -/
theorem execute_directory (source : Frame σ (Columns p d k w E))
    (expr : Fin (2^d) → WidthExpr (E ⊕ Fin (2^p))) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : RoutingISA.Bank w) (m : Memory w) (f : BroadcastFrame)
    (a : Stripe) (L : Pins.Layout) (P : Pins.ProcessorFields L) (l : GeometryOutput.Layout)
    (base start : ℕ) (src : Fin u → ℕ) (pins : σ → (Fin u ⊕ Fin 0) ⊕ Bool) (x : Fin u → Bool)
    (fit : f.Fits w (pub 0).val) (space : a.Fits f w (pub 0).val) (hp : 2^p ≤ 2^w) (hd : 2^d ≤ 2^w) :
    let g := joint source expr
    let t := compile g pins
    let input := fun i => (pins i).elim (Sum.elim x Fin.elim0) id
    let up := source.eval input
    let raw := fun i => up (.inl i)
    let key := fun (i : Fin (2^d)) => value fun j => up (.inr (.inl (i,j)))
    GeometryOutput.Placement pub l base start a.dense src t →
    PhysicalInput pub m f a L P l base start src t x →
    up (.inr (.inr (.inr ()))) = true →
    (∀ (π : Equiv.Perm (Fin (2^p))) i, (expr i).Fits w (operands up π)) →
    ∃ es z mz, ∃ π : Equiv.Perm (Fin (2^p)),
      Runs pub mac reconstruct s m es z mz ∧
      traceCost es ≤ GeometryAdviceRate.ticks t.size u (Total p d) w w ∧
      Monotone (fun i => 2*Stable.key raw (π i)*2^p+(π i).val) ∧
      (∀ i, readings mz (l.dest+(2^p+i.val)) = (π.symm i).val) ∧
      (∀ lo hi : Fin (2^p), Stable.key raw lo = Stable.key raw hi →
        (sectionRange (readings mz) l.dest lo hi).2 = (inside (Stable.key raw) lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) l.dest lo hi).1
          ((inside (Stable.key raw) lo hi).map (Stable.weight raw))) ∧
      (∀ lo hi : Fin (2^d), key lo = key hi →
        (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).2 = (inside key lo hi).length ∧
        WordsAt (readings mz) (sectionRange (readings mz) (descriptorBank l.dest p) lo hi).1
          ((inside key lo hi).map fun i => (expr i).eval (operands up π))) ∧
      ∀ bits fs, TeamRAM.execute (reconstruct.program.fetch pub mac) ⟨0,s⟩ m bits = some fs ↔
        fs = es ∧ bits = es.map TeamRAM.Event.choices := by
  intro g t input up raw key layout physical valid safe
  have accepted : g.eval input (.inr ()) = true := (joint_valid ..).trans valid
  obtain ⟨es,z,mz,run,ticks,output,unique⟩ :=
    (frame_execute pub mac s m f a L P l base start src g pins x fit space layout physical).2 accepted
  obtain ⟨π,rk,wp,rp,hdesc⟩ := joint_values source expr input hp hd
  obtain ⟨τ,rd,wd,rt⟩ := hdesc (safe π)
  have mem (r : Bank p ⊕ Bank d) : readings mz (l.dest+(outputIndex r).val) =
      value (fun j => g.eval input (.inl (outputIndex r,j))) := by
    rw [readings,output]
    exact Nat.mod_eq_of_lt (value_lt _)
  have pos (i : Fin (2^p)) : readings mz (l.dest+(2^p+i.val)) = (π.symm i).val :=
    (mem (.inl (.inr i))).trans (rp i)
  refine ⟨es,z,mz,π,run,ticks,rk,pos,fun lo hi same => range_read _ _ _ l.dest π rk
    (fun i => (mem (.inl (.inl i))).trans (wp i)) pos lo hi same,fun lo hi same => ?_,unique⟩
  apply range_read key _ _ (descriptorBank l.dest p) τ rd _ _ lo hi same
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,Sum.map_inl,
      finSumFinEquiv_apply_right,finSumFinEquiv_apply_left,Fin.val_natAdd,Fin.val_castAdd] using
      (mem (.inr (.inl i))).trans (wd i)
  · intro i
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,
      Fin.val_natAdd] using (mem (.inr (.inr i))).trans (rt i)

end CellPacketGeometry

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomReports

/-! # Staging the use reports of weighted unary sources

An original cell stores its factors once for a whole bottom bundle. Weighted
sources get consecutive private lanes at the end of each copy. A two-input
truth table compares each such lane to the selected wire. A compact list of
strided equalities connects precisely these lanes to the externally guessed
use bits in source-major, copy-minor order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open CellSparse

/-- Number of entries with a weighted unary source. -/
def count : List Factor → ℕ
  | [] => 0
  | .unary _ _ :: fs => count fs + 1
  | _ :: fs => count fs

/-- The private equality table checking a selected wire against its staged use. -/
def compareUse (wire staged : ℕ) : Factor := .truth [wire, staged] [true,false,false,true]

/-- The little-endian two-wire row passes exactly when the two bits agree. -/
theorem compareUse_observe (wire staged off copy : ℕ) (bank : ℕ → Bool) :
    (compareUse wire staged).observe bank off copy =
      if bank (off+wire) = bank (off+staged) then some (false,none) else none := by
  cases hw : bank (off+wire) <;> cases hs : bank (off+staged) <;>
    simp [compareUse,Factor.observe,word,hw,hs]

/-- Stored factors with all weighted checks made relative to the current box copy. -/
def stage : ℕ → List Factor → List Factor
  | _, [] => []
  | next, .unary wire _ :: fs => compareUse wire next :: stage (next+1) fs
  | next, f :: fs => f :: stage next fs

/-- The sparse sidecar records the source label and its relative staging address.
The label is the original unary tag and is never used as a bank address here. -/
def sidecar : ℕ → List Factor → List (Port × ℕ)
  | _, [] => []
  | next, .unary _ tag :: fs => (tag,next) :: sidecar (next+1) fs
  | next, _ :: fs => sidecar next fs

/-- The bottom metadata has the same number of factors after staging. -/
@[simp] theorem stage_length (next : ℕ) (fs : List Factor) :
    (stage next fs).length = fs.length := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage,ih]

/-- Only the designated weighted entries appear on the sidecar. -/
@[simp] theorem sidecar_length (next : ℕ) (fs : List Factor) :
    (sidecar next fs).length = count fs := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih]

/-- The staged relative lanes occupy exactly one consecutive prefix of the padding. -/
theorem sidecar_ranks (next : ℕ) (fs : List Factor) :
    (sidecar next fs).map Prod.snd = List.range' next (count fs) := by
  induction fs generalizing next with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [sidecar,count,ih,List.range'_succ]

/-- The physical stride includes the reserved report region in every copy. -/
def bottomStride (originalStride publicCap : ℕ) := originalStride + publicCap

/-- Relative staged bit of the original box, translated to this cell's local bank. -/
def stagedPort (base stride rel : ℕ) : Port := ⟨base+rel,stride,1⟩

/-- Consecutive compact report bits for the copies of one listed original source. -/
def usePort (cursor : ℕ) : Port := ⟨cursor,1,1⟩

/-- Bind one actual sparse equality record per listed position; advance by copies. -/
def links (base stride copies : ℕ) : ℕ → List (Port × ℕ) → List Record
  | _, [] => []
  | cursor, (_,rel) :: ps =>
      .equal copies 1 (stagedPort base stride rel) (usePort cursor) ::
        links base stride copies (cursor+copies) ps

/-- Pin the entire unused suffix to zero, including in cells with no sources. -/
def padding (base originalStride publicCap copies used : ℕ) : Record :=
  .zero copies (publicCap-used)
    (stagedPort base (bottomStride originalStride publicCap) (originalStride+used))

/-- Binding and zero records for one bottom bundle. -/
def reportRows (base originalStride publicCap copies cursor : ℕ) (fs : List Factor) : List Record :=
  links base (bottomStride originalStride publicCap) copies cursor (sidecar originalStride fs) ++
    [padding base originalStride publicCap copies (count fs)]

/-- Reading a compact use port advances one bit per copy. -/
@[simp] theorem usePort_atBit (cursor copy : ℕ) : (usePort cursor).atBit copy 0 = cursor+copy := by
  simp [usePort,Port.atBit]

/-- The staged port reads the relative lane in the physical copy of its box. -/
@[simp] theorem stagedPort_atBit (base stride rel copy lane : ℕ) :
    (stagedPort base stride rel).atBit copy lane = base+copy*stride+rel+lane := by
  simp [stagedPort,Port.atBit,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

/-- The original private factors with use guesses supplied in compact rank order. -/
def compactReads (bank : ℕ → Bool) (offset copy copies : ℕ) :
    ℕ → List Factor → List (Option (Bool × Option ℕ))
  | _, [] => []
  | cursor, .unary wire _ :: fs =>
      (if bank (offset+wire) = bank (cursor+copy) then some (false,none) else none) ::
        compactReads bank offset copy copies (cursor+copies) fs
  | cursor, f :: fs => f.observe bank offset copy :: compactReads bank offset copy copies cursor fs

/-- After the actual compact equality rows pass, every staged private read is the
original read with the guessed use bit of precisely that source and copy. -/
theorem stage_observe (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies copy : ℕ)
    (hi : copy < copies) (next cursor : ℕ) (fs : List Factor)
    (h : ∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) :
    (stage next fs).map (fun f => f.observe bank (base+copy*stride) copy) =
      compactReads bank (base+copy*stride) copy copies cursor fs := by
  induction fs generalizing next cursor with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simp [stage,compactReads,ih next cursor (by simpa [sidecar] using h)]
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp] at h
      have hb := h.1 copy hi 0 (by decide)
      simp only [stagedPort_atBit,usePort_atBit,Nat.add_zero] at hb
      simp [stage,compactReads,compareUse_observe,hb,ih _ _ h.2]

/-- Zero padding and equality links force the assignment of every added bit. -/
def stageValue (use : ℕ → ℕ → Bool) (used copy rank : ℕ) : Bool :=
  if rank < used then use rank copy else false

private theorem links_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base stride copies : ℕ)
    (next cursor : ℕ) (fs : List Factor) :
    (∀ r ∈ links base stride copies cursor (sidecar next fs), r.Valid boxes bank) ↔
      ∀ t < count fs, ∀ i < copies, bank (base+i*stride+next+t) = bank (cursor+t*copies+i) := by
  induction fs generalizing next cursor with
  | nil => simp [sidecar,links,count]
  | cons f fs ih =>
    cases f with
    | truth | sign | gadget => simpa only [sidecar,count] using ih next cursor
    | unary wire tag =>
      simp only [sidecar,links,List.mem_cons,forall_eq_or_imp,count]
      rw [ih]
      simp only [Record.Valid,equalValid]
      constructor
      · rintro ⟨hhead,htail⟩ t ht i hi
        cases t with
        | zero => simpa using hhead i hi 0 (by decide)
        | succ t =>
          have hh := htail t (by omega) i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using hh
      · intro h
        constructor
        · intro i hi k hk
          have : k = 0 := by omega
          subst k
          simpa using h 0 (by omega) i hi
        · intro t ht i hi
          simpa only [Nat.succ_mul,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]
            using h (t+1) (by omega) i hi

/-- All the staged lanes of every copy have their unique required values exactly
when the emitted sparse records pass, for arbitrary surrounding bank data. -/
theorem reportRows_valid (bank : ℕ → Bool) (boxes : List (List Factor)) (base orig cap copies cursor : ℕ)
    (fs : List Factor) (hcap : count fs ≤ cap) :
    (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      ∀ i < copies, ∀ t < cap, bank (base+i*bottomStride orig cap+orig+t) =
        stageValue (fun u j => bank (cursor+u*copies+j)) (count fs) i t := by
  have splitRows : (∀ r ∈ reportRows base orig cap copies cursor fs, r.Valid boxes bank) ↔
      (∀ r ∈ links base (bottomStride orig cap) copies cursor (sidecar orig fs), r.Valid boxes bank) ∧
      (padding base orig cap copies (count fs)).Valid boxes bank := by
    constructor
    · intro h
      exact ⟨fun r hr => h r (List.mem_append_left _ hr), h _ (List.mem_append_right _ (by simp))⟩
    · intro h r hr
      rcases List.mem_append.mp hr with hl | hr
      · exact h.1 r hl
      · simpa only [List.mem_singleton.mp hr] using h.2
  rw [splitRows,links_valid]
  simp only [padding,Record.Valid,zeroValid,stagedPort_atBit]
  constructor
  · rintro ⟨hused,hzero⟩ i hi t ht
    by_cases h : t < count fs
    · simpa [stageValue,h] using hused t h i hi
    · have hz := hzero i hi (t-count fs) (by omega)
      rw [stageValue,ite_eq_right h]
      convert hz using 2
      omega
  · intro h
    constructor
    · intro t ht i hi
      simpa [stageValue,ht] using h i hi t (lt_of_lt_of_le ht hcap)
    · intro i hi k hk
      have hn : ¬ count fs+k < count fs := by omega
      simpa [stageValue,hn,Nat.add_assoc] using h i hi (count fs+k) (by omega)

/-- Given the compact use bits, the private padding has exactly one possible
extension; false reports and all unused lanes are included in this statement. -/
theorem unique_staged (copies cap used : ℕ) (use : ℕ → ℕ → Bool) :
    ∃! b : Fin copies → Fin cap → Bool,
      (∀ i (t : Fin cap), t.val < used → b i t = use t.val i.val) ∧
      (∀ i (t : Fin cap), used ≤ t.val → b i t = false) := by
  refine ⟨fun i t => stageValue use used i t, ⟨?_,?_⟩,?_⟩
  · intro i t ht
    simp [stageValue,ht]
  · intro i t ht
    simp [stageValue,Nat.not_lt.mpr ht]
  · intro b h
    funext i t
    by_cases ht : t.val < used
    · simpa [stageValue,ht] using h.1 i t ht
    · simpa [stageValue,ht] using h.2 i t (Nat.le_of_not_lt ht)

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySidecarDecode

/-! # Native decoding of the delivered weighted-site directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TallySidecar

open VPVNP.BurstRAM VPVNP.TapeWord RoutingISA DiagonalResidueRAM DiagonalTallyBits

/-- The first field is the number of marked positions. The raw start, width, and
packed destination are passed by the bundle traversal in registers 16, 17 and 20. -/
def headerSetup : Code := .block [.copy 50 16,.constant 51 1,.copy 52 17,.copy 53 20,.constant 63 1]

/-- Compute the number of subsequent fields by reading the actual packed count. -/
def rowsSetup : Code := .block [.load 51 20,.constant 58 3,.binary .mul 51 51 58]

/-- Decode the count, then the indicated number of three-field rows. -/
def decode : Code := .block [headerSetup,pack,rowsSetup,pack]

/-- Decoding the literal string writes exactly the packed count and metadata fields.
Every other register below 40 is available to the surrounding bundle traversal. -/
theorem decode_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (p d H : ℕ) (ps : List Position)
    (hp : (s 16).val=p) (hh : (s 17).val=H) (hd : (s 20).val=d)
    (hw : H ≤ w) (room : 3<2^w)
    (hfit : p+(1+3*ps.length)*H<2^w) (hdest : d+(1+3*ps.length)<2^w)
    (sep : p+(1+3*ps.length)*H ≤ d ∨ d+(1+3*ps.length) ≤ p)
    (valid : Fits H ps) (raw : WordsAt m p (words H ps)) :
    ∃ es t, Runs pub mac decode s m es t (outputMemory m d (words H ps)) ∧
      traceCost es ≤ headerSetup.slots + DiagonalTallyBits.ticks 1 H + rowsSetup.slots + DiagonalTallyBits.ticks (3*ps.length) H ∧
      (∀ j : Reg, j.val<40 → t j=s j) ∧ (t 53).val=d+1+3*ps.length := by
  let head := wordBits (word H ps.length)
  let rest := (ps.flatMap Position.fields).map (fun k => wordBits (word H k))
  have hwords : words H ps=head::rest := rfl
  have hlen : rest.length=3*ps.length := by
    have e := fields_length ps
    simp only [fields,List.length_cons] at e
    simp only [rest,List.length_map]
    omega
  have headLen : head.length=H := by simp [head]
  have allLen : ∀ b∈rest,b.length=H := by
    intro b hb
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hb
    simp
  have headVal : value head=ps.length := by
    simp [head,value_wordBits,word_val H ps.length (valid ps.length (by simp [fields]))]
  rw [hwords] at raw ⊢
  have raw₁ : WordsAt m p [head] := ⟨raw.1,trivial⟩
  have raw₂ : WordsAt m (p+H) rest := headLen ▸ raw.2
  have space₁ : p+H<2^w := by simp only [Nat.add_mul,Nat.one_mul] at hfit; omega
  have hwpos : w≠0 := by rintro rfl; simp at room
  have lowScratch (j : Reg) (hj : j.val<40) : j∉scratch := by
    intro hin
    have lb : ∀ x∈scratch, 40 ≤ x.val := by decide
    have := lb j hin
    omega
  have safe : headerSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp [headerSetup,Code.block,Code.safeReadOnly,hwpos]
  obtain ⟨a,s₁,r₁,c₁,e₁⟩ := headerSetup.runReadOnly pub mac m s safe
  have state₁ : (s₁ 50).val=p ∧ (s₁ 53).val=d ∧ (s₁ 51).val=1 ∧
      (s₁ 52).val=H ∧ (s₁ 63).val=1 := by
    change readings s₁ 50=p ∧ readings s₁ 53=d ∧ readings s₁ 51=1 ∧
      readings s₁ 52=H ∧ readings s₁ 63=1
    rw [e₁]
    simp [headerSetup,Code.block,Code.evalNat,readings,Function.update,hp,hh,hd]
  obtain ⟨sp,sd,sc,sw,sone⟩ := state₁
  have sep₁ : p+H ≤ d ∨ d+1 ≤ p := by simp only [Nat.add_mul,Nat.one_mul] at sep; omega
  obtain ⟨b,s₂,r₂,cb,pr₂,sp₂,sd₂⟩ := pack_runs pub mac s₁ m [head] sp sd sc sw sone hw
    (by simpa using headLen) (by simpa using space₁) (by simp; omega) (by simpa using sep₁) raw₁
  let m₂ := outputMemory m d [head]
  have val₂ : (m₂ d).val=ps.length := by
    have e := outputMemory_word_val m d [head] 0 (by simp) (by simpa using headLen.trans_le hw)
    simpa [headVal] using e
  have below₁ (j : Reg) (hj : j.val<40) : s₁ j=s j := Fin.ext ((congrFun e₁ j).trans
    (headerSetup.evalNat_protected _ _ _ (show headerSetup.protects 40 = true by decide) _ hj))
  have below₂ (j : Reg) (hj : j.val<40) : s₂ j=s j := (pr₂ j (lowScratch j hj)).trans (below₁ j hj)
  have d₂ : (s₂ 20).val=d := (congrArg Fin.val (below₂ 20 (by decide))).trans hd
  have safe₂ : rowsSetup.safeReadOnly w (readings pub) (readings m₂) (readings s₂) := by
    simp [rowsSetup,Code.block,Code.safeReadOnly,Code.evalNat,Function.update,readings,
      addressOpFits,d₂,val₂]
    omega
  obtain ⟨c,s₃,r₃,c₃,e₃⟩ := rowsSetup.runReadOnly pub mac m₂ s₂ safe₂
  have state₃ : (s₃ 50).val=p+H ∧ (s₃ 53).val=d+1 ∧ (s₃ 51).val=rest.length ∧
      (s₃ 52).val=H ∧ (s₃ 63).val=1 := by
    have sw₂ := (congrArg Fin.val (pr₂ 52 (by decide))).trans sw
    have one₂ := (congrArg Fin.val (pr₂ 63 (by decide))).trans sone
    change readings s₃ 50=p+H ∧ readings s₃ 53=d+1 ∧ readings s₃ 51=rest.length ∧
      readings s₃ 52=H ∧ readings s₃ 63=1
    rw [e₃]
    simp [rowsSetup,Code.block,Code.evalNat,Function.update,readings,addressOp,d₂,val₂,hlen,
      sw₂,one₂, Nat.mul_comm] at ⊢
    simpa using And.intro sp₂ sd₂
  have sep₂ : p+H+rest.length*H ≤ d+1 ∨ d+1+rest.length ≤ p+H := by
    rw [hlen]
    simp only [Nat.add_mul,Nat.one_mul] at sep
    omega
  have raw' : WordsAt m₂ (p+H) rest := words_congr m m₂ (p+H) H rest raw₂ allLen (by
    intro j hj hlo
    apply outputMemory_outside
    rw [hlen] at hlo
    simp only [Nat.add_mul,Nat.one_mul] at sep
    simp; omega)
  obtain ⟨sp₃,sd₃,sc₃,sw₃,one₃⟩ := state₃
  obtain ⟨e,t,r₄,ce,pr₄,_,dt⟩ := pack_runs pub mac s₃ m₂ rest sp₃ sd₃ sc₃ sw₃ one₃ hw allLen
    (by rw [hlen]; simpa [Nat.add_mul,Nat.add_assoc] using hfit)
    (by rw [hlen]; omega) sep₂ raw'
  have run := r₁.seq (r₂.seq (r₃.seq r₄))
  refine ⟨_,t,run,?_,?_,by simpa only [hlen] using dt⟩
  · have cb' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₂).trans cb.1
    have ce' := (DiagonalTallyRAM.ordinary_cost (show DiagonalTallyRAM.ordinary pack=true by decide) r₄).trans ce.1
    simp only [List.length_singleton,hlen] at cb' ce'
    unfold traceCost
    simp only [VPVNP.RAMBuckets.cost_append]
    change traceCost a+(traceCost b+(traceCost c+traceCost e)) ≤ _
    omega
  · intro j hj
    have outside := lowScratch j hj
    exact (pr₄ j outside).trans ((Fin.ext ((congrFun e₃ j).trans
      (rowsSetup.evalNat_protected _ _ _ (show rowsSetup.protects 40=true by decide) _ hj))).trans (below₂ j hj))

end TallySidecar

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamIncomingCharge

/-! # Charging true cell inputs to the checked group schedule

The exterior bank of an owned cell consists of its original attached port
words and the incident ends of surviving crossing cables. Port deliveries and
one-copy opaque site descriptions charge the actual received intervals. Both
ends of a real cable may belong to the same processor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open Physical Crossing Packing.CellAddresses
open scoped Classical

/-- Sum a quantity only over members assigned to the running team. -/
def assignedSum {I : Type*} [Fintype I] (owner : I → ℕ) (team : ℕ) (size : I → ℕ) :=
  ∑ i, if owner i = team then size i else 0

/-- Grouping a family of delivered or attached items by its actual receiving cell
preserves the selected total with its complete multiplicities. -/
theorem assignedSum_fibers {I C : Type*} [Fintype I] [Fintype C] (cell : I → C)
    (owner : C → ℕ) (team : ℕ) (size : I → ℕ) :
    assignedSum owner team (fun c => ∑ i : {i // cell i=c}, size i.val) =
      assignedSum (owner ∘ cell) team size := by
  classical
  rw [assignedSum,assignedSum,← Fintype.sum_fiberwise cell (fun i => if (owner ∘ cell) i=team then size i else 0)]
  apply Finset.sum_congr rfl
  intro c _
  have eq (i : {i // cell i=c}) : cell i.val=c := i.property
  by_cases own : owner c=team <;> simp [Function.comp_apply,eq,own]

/-- Charge a subset of the genuinely delivered fields at their true receiver.
Injectivity prevents a paid private site string from being reused as multiple
independently transported boxes. -/
theorem assignedSum_subitems {I A C : Type*} [Fintype I] [Fintype A] (select : I ↪ A)
    (cell : I → C) (recv : A → C) (owner : C → ℕ) (team : ℕ) (size : I → ℕ) (incoming : A → ℕ)
    (route : ∀ i, recv (select i)=cell i) (span : ∀ i, size i ≤ incoming (select i)) :
    assignedSum (owner ∘ cell) team size ≤ assignedSum (owner ∘ recv) team incoming := by
  classical
  let load (a : A) := if owner (recv a)=team then incoming a else 0
  calc
    _ ≤ ∑ i : I, load (select i) := by
      apply Finset.sum_le_sum
      intro i _
      dsimp only [Function.comp_apply,load]
      rw [route]
      split <;> first | exact span i | rfl
    _ = ∑ a ∈ Finset.univ.map select, load a := (Finset.sum_map ..).symm
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)

variable {g : GroupWeights.Layout} {teams : TeamNative.Layout} {orig mem : ℕ → ℕ}
variable {n blocks b K h : ℕ} {D : LengthDeclaration n g.groups}
variable {A : Type*} [Fintype A] {label : Fin g.cells → Label (n+1) g.groups}
variable {recv : A → Fin g.cells} {incoming : A → ℕ}

/-- Incoming width counts the actual words in the stored group weight at its
full scale. Thus the true checked native team total bounds every received bit. -/
theorem assignedIncoming_le_stored (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1)) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) := by
  classical
  intro owner
  let group (a : A) := label (recv a) D.1
  have byGroup : assignedSum (fun a => owner (group a)) team.val incoming =
      assignedSum owner team.val (incomingWidth label recv incoming D.1) := by
    change assignedSum (owner ∘ group) team.val incoming = _
    rw [← assignedSum_fibers group owner team.val incoming]
    apply Finset.sum_congr rfl
    intro s _
    by_cases yes : owner s = team.val
    · simp only [yes,ite_true,incomingWidth]
      rw [← Finset.sum_filter]
      exact (Finset.sum_subtype _ (fun _ => by simp [group]) _).symm
    · simp [yes]
  rw [byGroup,assignedSum,Finset.mul_sum,stored_team_eq result team]
  apply Finset.sum_le_sum
  intro s _
  by_cases owns : owner s = team.val
  · simp only [← show mem (teams.owners+s.val) = owner s from rfl] at owns
    simp only [show owner s = mem (teams.owners+s.val) from rfl,owns,ite_true,result.weights _ s.isLt,
      image.weight_eq s,TeamNative.scaledWeight,Nat.mul_add]
    omega
  · change 1000000*(if owner s=team.val then _ else _) ≤ (if owner s=team.val then _ else _)
    simp [owns]

/-- Exact physical delivery words and raw padded incidence charged to one successful
native capacity check, in the unscaled bit units used by the cell preparer. -/
theorem assigned_input_bounds (result : GroupWeights.ScheduleResult g teams orig mem)
    (image : GroupWeights.PhysicalImage g orig blocks b K h D label recv incoming) (team : Fin (teams.r+1))
    (X : ℕ) (pass : TeamNative.unscale (mem (teams.totals+team.val)) ≤ (X : ℚ)/256) :
    let owner := fun s : Fin g.groups => mem (teams.owners+s.val)
    assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ X ∧
      ownedRaw owner team.val (blocks*(h*b)) D.1 ≤ 1000000*X/256 := by
  intro owner
  have limit := (TeamBudget.Layout.le_teamLimit ⟨teams.r+1,X,teams.totals⟩ _).2 pass
  change mem (teams.totals+team.val) ≤ 1000000*X/256 at limit
  have h := assignedIncoming_le_stored result image team
  have d := Nat.div_le_self (1000000*X) 256
  change 1000000*assignedSum (fun a => owner (label (recv a) D.1)) team.val incoming ≤ mem (teams.totals+team.val) at h
  exact ⟨by omega,(ownedRaw_le_stored result image team).trans limit⟩

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end
