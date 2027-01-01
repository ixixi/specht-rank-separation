module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0302
public import OAI.Computability.BorderVNP.PlaneProof.S0305
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0321
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0323
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0243
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0259
public import OAI.Computability.BorderVNP.PlaneProof.S0319

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileSemantic

/-! # Scalar meaning of the emitted reconstruction row of a real terminal tile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open Fragment.Tile CellAddressCircuit ParseBatchSort
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000
set_option quotPrecheck false

variable {D R r t pins link inner n V groups copies old : ℕ} {E : Type}
    (G : Wiring R r t pins link inner n E) (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V) (small : blockWidth (r*n) V ≤ link)
local notation "g" => blockWidth (r*n) V
local notation "w₀" => G.program.length+t
local notation "lane" => groupedLane G V hV groups copies count
include hV in
private theorem tile_room : r*(2*w₀+R*link) ≤ V*g := gridRoom G hV
local notation "room" => tile_room G hV
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) (BlockHosts.groupOwner (N := FineView.layout N lane) (V := V) h)
local notation "tm" => teamBlocks groups copies count
local notation "params" => (⟨R,r,w₀,link,g,V⟩ : FieldExport.Params)
variable (oldEdge : N.Edge ↪ Fin old) (oldPort : (Fin groups × Fin V) ↪ Fin (groups*V))
local notation "edge" => FieldExport.mergedEdges params (⟨hg,small,room⟩ : (params).Valid) oldEdge
local notation "port" => (finProdFinEquiv : FreeBlock R V ≃ Fin ((R+1)*V)).toEmbedding

/-- The appended physical row ID is the sparse exterior slot selected by the fixed four-slot naming. -/
theorem tile_piece_id (c : Cables R r w₀ link g) :
    (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl

variable {σ : Type*} {W : ℕ} (f : Inputs σ (groups*V) (old+4*(R+1)*V) ((R+1)*V) W)
    (x : σ → Bool) (owner : N.Site → ℕ)

/-- Values of the physical endpoint columns consumed by the tile fragment frame. -/
structure TileColumns : Prop where
  /-- The name of the site that originally hosts the grouped input port. -/
  site : ∀ p, value (x ∘ f.owner (finProdFinEquiv p)) = owner (N.attach p)
  /-- The old site-local input offset of the entire grouped port. -/
  original : ∀ v (a : Attached N v), value (x ∘ f.oldStart (finProdFinEquiv a.val)) =
    portStart N oldEdge oldPort v a
  /-- The new site-local offset of each remaining port. -/
  live : ∀ v (a : Attached out v), value (x ∘ f.newStart (.inr (port a.val))) =
    portStart out edge port v a
  /-- The new site-local offset of the low endpoint, including a shared loop. -/
  source : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) true)) =
    wireStart out edge port ((out).src (.inr c)) ⟨.inr c,Or.inl rfl⟩
  /-- The new site-local offset of the high endpoint, including a shared loop. -/
  dest : ∀ c : Cables R r w₀ link g, value (x ∘ f.newStart (Layer.edgeEnd (edge (.inr c)) false)) =
    wireStart out edge port ((out).dst (.inr c)) ⟨.inr c,Or.inr rfl⟩

variable (v : N.Site) (a : Attached N v) (i : Fin copies)
local notation "u" => (tm).symm (a.val.1,i)
local notation "runspec" => TileRuns.Run R r w₀ link g u a.val.2.val
local notation "readAt" => copyRead G hV count N h hg oldEdge oldPort edge port v a i
local notation "fr" => fragment G hV count N h hg oldEdge oldPort edge port v a i
local notation "itemAt" => item count u a.val.2 old hg small room

include hg in
private theorem endpoint_at (s : Bool) (c : Cables R r w₀ link g) (j : Fin (cableWidth c)) (k : Fin g)
    (hk : TileRuns.lookup u a.val.2.val k = some (.inr (s,⟨c,j⟩))) :
    (if s then (out).dst (.inr c) else (out).src (.inr c)) = v := by
  have eq := (lookup_grouped_iff G hV count hg a.val i k (.inr (s,⟨c,j⟩))).mp hk
  have ht := (congrArg (fun p : Σ _ : Fin groups × Fin V, Fin (copies*g) => N.attach p.1) eq).trans a.property
  have endSite := (h.bundle.atEnd c s j).symm.trans ht
  cases s <;> exact endSite

/-- The live endpoint operand in a positive physical range is the source of the real affine `Grid.fragment`. -/
theorem tile_source (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    (itemAt q).endpoint.map (fun e => value (x ∘ f.newStart e)+(itemAt q).displacement) = (fr q).source := by
  have fit := q.fit
  have low : q.first < g := by omega
  let k : Fin g := ⟨q.first,low⟩
  have live := q.read 0 pos k (Nat.add_zero _).symm
  simp only [fragment,dite_eq_left low]
  change _ = (readAt k).map Fin.val
  cases kind : q.kind with
  | zero =>
    rw [kind] at live
    rw [copyRead_zero G hV count N h hg oldEdge oldPort edge port v a i k live]
    simp [item,kind]
  | «free» =>
    rw [kind] at live
    obtain ⟨z,hz⟩ := live
    obtain ⟨p,eq,rd⟩ := copyRead_free G hV count N h hg oldEdge oldPort edge port v a i k z hz
    have dest := cols.live v p
    change value (x ∘ f.newStart (.inr (finProdFinEquiv p.val))) = _ at dest
    rw [eq] at dest
    simp only [item,kind,Option.map_some,rd,dest,k]
    rfl
  | cable side c =>
    rw [kind] at live
    obtain ⟨j,hj,hj'⟩ := live
    obtain ⟨e,eq,rd⟩ := copyRead_cable G hV count N h hg oldEdge oldPort edge port v a i k side c j hj'
    simp only [hj,Nat.add_zero] at rd
    rw [rd]
    have vt := endpoint_at G hV count N h hg v a i side c j k hj'
    obtain ⟨z,inc⟩ := e
    change z = Sum.inr c at eq
    subst z
    have named : (edge) (.inr c) = FourSlot.pieceOrdinal old V hg small (by omega) room c := rfl
    cases side
    · change (out).src (.inr c) = v at vt
      subst v
      have hs := cols.source c
      rw [named] at hs
      simp only [item,kind,Bool.not_false,Option.map_some,Nat.add_zero]
      exact congrArg some hs
    · change (out).dst (.inr c) = v at vt
      subst v
      have hs := cols.dest c
      rw [named] at hs
      simp only [item,kind,Bool.not_true,Option.map_some,Nat.add_zero]
      exact congrArg some hs

/-- A parsed public tile item is the scalar-valued site name and the true old-port fragment after its two old offsets are added. -/
theorem tileItem_parsed (cols : TileColumns G hV count N h hg small oldEdge oldPort f x owner)
    (q : runspec) (pos : 0 < q.width) :
    f.parsed x (itemAt q) = ⟨owner v,⟨portStart N oldEdge oldPort v a+(i.val*g+q.first),q.width,(fr q).source⟩⟩ := by
  have team := (tm).apply_symm_apply (a.val.1,i)
  have previous := cols.original v a
  have site := (cols.site a.val).trans (congrArg owner a.property)
  have target := tile_source G hV count N h hg small oldEdge oldPort f x owner v a i cols q pos
  change Fragment.Parsed.mk _ (Interval.mk _ _ _) = _
  congr 1
  · simpa only [item,team,Prod.mk.eta] using site
  · congr 1
    · simpa only [item,team,Prod.mk.eta] using congrArg (·+(i.val*g+q.first)) previous

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnTileEnumeration

/-! # Grouping the physical six-slot tile directory by attached port and copy -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Fragment.Tile

open Crossing Inherited Diagonal.ExternalSew.GridHosts
open scoped Classical

/-- Grouping the physical row directory by original grouped port and copy permutes
the rows. Each of the six slots keeps the ordinal of its actual team and tile. -/
theorem ordinal_grouped_perm {R groups copies : ℕ} (V : ℕ) (count : groups*copies = R+1) :
    (List.finRange (6*(R+1)*V)).Perm
      ((Finset.univ.toList : List (Fin groups × Fin V)).flatMap fun p =>
        (Finset.univ.toList : List (Fin copies)).flatMap fun i =>
          (List.finRange 6).map fun j => ordinal R V ((teamBlocks groups copies count).symm (p.1,i),p.2,j)) := by
  apply List.Subperm.perm_of_length_le
  · apply (List.nodup_finRange _).subperm
    intro q _
    obtain ⟨⟨u,v,j⟩,rfl⟩ := (ordinal R V).surjective q
    let z := teamBlocks groups copies count u
    apply List.mem_flatMap.mpr
    refine ⟨(z.1,v),by simp,List.mem_flatMap.mpr ⟨z.2,by simp,?_⟩⟩
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,by simp [z]⟩
  · simp [List.length_flatMap,List.map_const']
    rw [← count]
    exact le_of_eq (by ring)

/-- Filtering a global port directory by the original host gives precisely that
host's attached-port directory, with each port retaining its original name. -/
theorem attached_port_perm {D : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) :
    ((Finset.univ.toList : List P).filter fun p => decide (N.attach p = v)).Perm
      ((Finset.univ.toList : List (Attached N v)).map Subtype.val) := by
  apply (List.perm_ext_iff_of_nodup ((Finset.nodup_toList _).filter _)
    ((Finset.nodup_toList _).map Subtype.val_injective)).mpr
  intro p
  simp [Attached]

/-- Reindex a guarded pass over all original ports by the attached-port subtype.
The emitted rows may depend on the proof that a port belongs to the chosen host. -/
theorem grouped_attached_flatMap_perm {D : ℕ} {P α : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (v : N.Site) (emit : Attached N v → List α) :
    ((Finset.univ.toList : List P).flatMap fun p =>
      if h : N.attach p = v then emit ⟨p,h⟩ else []).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap emit) := by
  let f (p : P) := if h : N.attach p = v then emit ⟨p,h⟩ else []
  have skip (l : List P) : l.flatMap f = (l.filter fun p => decide (N.attach p = v)).flatMap f := by
    induction l with
    | nil => rfl
    | cons a «as» ih => by_cases h : N.attach a = v <;> simp [f,h,ih]
  change (Finset.univ.toList.flatMap f).Perm _
  rw [skip]
  have reindex := (attached_port_perm N v).flatMap_right f
  rw [List.flatMap_map] at reindex
  have onPort (a : Attached N v) : f a.val = emit a := by simp only [f,dite_eq_left a.property]
  simpa only [Function.comp_apply,onPort] using reindex

/-- Reading the physical six-slot rows through an owner-selecting partial decoder gives
the complete attached-port and copy roster, including all multiplicities. -/
theorem selected_slot_image {D R V groups copies : ℕ} {α : Type*} {bits : Fin groups × Fin V → ℕ}
    (count : groups*copies = R+1) (N : Network D (Fin groups × Fin V) bits) (v : N.Site)
    (read : Fin (6*(R+1)*V) → Option α) (emit : Attached N v → Fin copies → List α)
    (each : ∀ (p : Fin groups × Fin V) (i : Fin copies),
      (List.finRange 6).filterMap (fun j => read (ordinal R V ((teamBlocks groups copies count).symm
        (p.1,i),p.2,j))) = if h : N.attach p = v then emit ⟨p,h⟩ i else []) :
    ((List.finRange (6*(R+1)*V)).filterMap read).Perm
      ((Finset.univ.toList : List (Attached N v)).flatMap fun a =>
        (Finset.univ.toList : List (Fin copies)).flatMap (emit a)) := by
  have perm := (ordinal_grouped_perm V count).filterMap read
  simp only [List.filterMap_flatMap,List.filterMap_map,Function.comp_def,each] at perm
  apply perm.trans
  let chunks (a : Attached N v) := (Finset.univ.toList : List (Fin copies)).flatMap (emit a)
  have guard (p : Fin groups × Fin V) :
      ((Finset.univ.toList : List (Fin copies)).flatMap fun i =>
        if h : N.attach p = v then emit ⟨p,h⟩ i else []) =
        if h : N.attach p = v then chunks ⟨p,h⟩ else [] := by
    by_cases h : N.attach p = v <;> simp [h,chunks]
  simp only [guard]
  exact grouped_attached_flatMap_perm N v chunks

end Packing.SewnField.Fragment.Tile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnWireRoster

/-! # The true old-wire incidence roster in the exterior sewing fragment rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.WireFragments

open Crossing Inherited CellAddressCircuit CellAddressPhysical ParseBatchSort
open Diagonal.ExternalSew Diagonal.ExternalSew.FieldExport
open scoped Classical

variable {D : ℕ} {A : Type} {bits : A → ℕ} (L : Network D A bits)

/-- One live source interval for each positive-width old cable at a physical site. -/
abbrev Incidences := Σ v : L.Site, {z : Incident L v // 0 < L.width z.val}

variable {m : ℕ} (edgeID : L.Edge ↪ Fin m)

/-- The source owns a loop's unique row. Every other cable has two distinct physical ends. -/
noncomputable def index (a : Incidences L) : Fin (2*m) :=
  ordinal (edgeID a.2.val.val,decide (L.src a.2.val.val = a.1))

/-- Different positive physical incidences get different source slots. -/
theorem index_injective : Function.Injective (index L edgeID) := by
  rintro ⟨v,⟨⟨e,he⟩,we⟩⟩ ⟨u,⟨⟨f,hf⟩,wf⟩⟩ eq
  have pair := ordinal.injective eq
  have ef : e=f := edgeID.injective (congrArg Prod.fst pair)
  subst f
  have side : decide (L.src e=v) = decide (L.src e=u) := congrArg Prod.snd pair
  have loc : v=u := by
    by_cases h : L.src e=v
    · have h' : L.src e=u := of_decide_eq_true (side.symm.trans (decide_eq_true h))
      exact h.symm.trans h'
    · have h' : L.src e≠u := of_decide_eq_false (side.symm.trans (decide_eq_false h))
      exact (he.resolve_left h).symm.trans (hf.resolve_left h')
  subst u
  rfl

variable {s n M N C k w : ℕ} {σ τ : Type} [Fintype σ] [Fintype τ]
variable (F : Fields s m n C w k w σ) (B : Fields s M N C w k w τ)
variable (old : σ → τ) (present : Fin m → σ) (retained : Fin m → Fin M)
variable (siteID : L.Site ↪ Fin s) (portID : A ↪ Fin n) (x : τ → Bool)
variable (beforeOK : Views.EndpointData L F siteID edgeID portID (x ∘ old))
variable (occupied : ∀ i, x (old (present i)) = true ↔ i ∈ Set.range edgeID)

include beforeOK occupied in
/-- The active set of the actual sparse gate frame is precisely the image of the
positive physical incidences, including on padded directories with empty slots. -/
theorem active_range (i : Fin (2*m)) :
    Fragment.active ((frame F B old present retained).eval x) i = true ↔ i ∈ Set.range (index L edgeID) := by
  obtain ⟨⟨a,src⟩,rfl⟩ := ordinal.surjective i
  rw [frame_active]
  constructor
  · rintro ⟨occ,pos,side⟩
    obtain ⟨e,rfl⟩ := (occupied a).mp occ
    have hp : 0<L.width e := (beforeOK.edge e) ▸ pos
    cases src with
    | true => exact ⟨⟨L.src e,⟨⟨e,Or.inl rfl⟩,hp⟩⟩,by simp [index]⟩
    | false =>
      have unequal := side.resolve_left (by decide)
      have diff : L.src e ≠ L.dst e := by
        intro h
        apply unequal
        change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) =
          value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
        rw [beforeOK.src,beforeOK.dst,h]
      exact ⟨⟨L.dst e,⟨⟨e,Or.inr rfl⟩,hp⟩⟩,by simp [index,diff]⟩
  · rintro ⟨⟨v,⟨⟨e,hv⟩,hp⟩⟩,eq⟩
    have same := ordinal.injective eq
    have ea : edgeID e=a := congrArg Prod.fst same
    have sa : decide (L.src e=v)=src := congrArg Prod.snd same
    subst a
    subst src
    refine ⟨(occupied _).mpr ⟨e,rfl⟩,(beforeOK.edge e).symm ▸ hp,?_⟩
    by_cases hs : L.src e=v
    · exact Or.inl (decide_eq_true hs)
    · right
      have hd := hv.resolve_left hs
      change value ((x ∘ old) ∘ F.ptr (.inl (.inl (edgeID e)))) ≠ value ((x ∘ old) ∘ F.ptr (.inl (.inr (edgeID e))))
      rw [beforeOK.src,beforeOK.dst]
      exact fun h => hs ((siteID.injective (F.sites.injective (Fin.ext h))).trans hd)

end Packing.SewnField.WireFragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOpaqueDelivery

/-! # The physical read address of an opaque cell-packet box

The private placement pass writes a relative offset for each original row.
Frame 72 supplies its owning cell's receive-bank base, while frame 64
supplies the native row. The received literal occupies that absolute address.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Packing Packing.Directory RoutingISA

/-- Absolute pointer read by the cell geometry for original description row `j`. -/
def opaquePointer (bank supply owners : ℕ → ℕ) (gap description j : ℕ) : ℕ :=
  bank (owners j) + supply (owners j) + gap + PrivatePlacement.prefixCounts owners description j (owners j)

/-- Read the current destination cell and relative placement from frame 64 and
its two-word receive-bank directory from frame 72. -/
def opaqueFrameSlot (mem : ℕ → ℕ) (frame j : ℕ) : ℕ :=
  let p := ISA.placement mem (mem (frame+64)) j
  mem (mem (frame+72)+2*p.1+1) + p.2

/-- The completed native pass writes both coordinates of each real description
row. Its relative offset is the supplied count, report gap, and preceding widths. -/
theorem opaquePlacement (l : PrivatePlacement.Layout) {w : ℕ} {before placed : ℕ → ℕ}
    (image : l.Image before l.entries placed) (fit : l.Fits w before) (j : Fin l.entries) :
    ISA.placement placed l.raw j =
      (l.owner before j, before (l.supplied+l.owner before j)+l.gap+
        PrivatePlacement.prefixCounts (l.owner before) l.desc j (l.owner before j)) := by
  exact Prod.ext (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.owner_eq fit j.isLt)
    (by simpa only [ISA.placement,Nat.mul_comm j.val 2] using image.slots j.val j.isLt)

/-- Reading both physical frame pointers agrees with the address computed from
the bank layout and prefix of original rows. Only the two words of this real
placement row and the indicated receive-bank word are used. -/
theorem opaqueFrameSlot_eq (l : PrivatePlacement.Layout) {w : ℕ} (before placed mem : ℕ → ℕ)
    (image : l.Image before l.entries placed) (fit : l.Fits w before)
    (bank supply : ℕ → ℕ) (j : Fin l.entries) (ptr : mem (l.frame+64) = l.raw)
    (row : ISA.placement mem l.raw j = ISA.placement placed l.raw j)
    (recv : mem (mem (l.frame+72)+2*(l.owner before j)+1) = bank (l.owner before j))
    (sup : before (l.supplied+l.owner before j) = supply (l.owner before j)) :
    opaqueFrameSlot mem l.frame j = opaquePointer bank supply (l.owner before) l.gap l.desc j := by
  simp only [opaqueFrameSlot,ptr,row,opaquePlacement l image fit j,recv,sup,opaquePointer]
  ac_rfl

open Crossing Packing.CellAddresses

/-- The same pointer in the compact mathematical cell bank. The ordered
reservation consists of supplied network words, the report gap, and originals. -/
theorem opaquePointer_eq_bank {D C m n entries : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
    (origin : Fin entries → N.Site) (bank supply owners : ℕ → ℕ) (gap desc : ℕ)
    (names : ∀ j : Fin entries, owners j.val = (cell (origin j)).val)
    (count : ∀ c : Fin C, supply c.val = suppliedSize N cell c) (j : Fin entries) :
    let sc := Sum.elim (fun a : PrivateBank.SuppliedWord N cell => a.1) (id : Fin C → Fin C)
    let sw := Sum.elim (PrivateBank.supplyWidth N cell) (fun _ : Fin C => gap)
    let si := PrivateBank.reserveID (C := C) (PrivateBank.suppliedID N cell edgeID portID)
    opaquePointer bank supply owners gap desc j =
      bank (cell (origin j)).val + DataSlabs.base (Sum.elim sc (cell ∘ origin))
        (PrivateBank.numbered si) (Sum.elim sw (fun _ => desc)) (.inr j) := by
  intro sc sw si
  rw [PrivateBank.base_private sc (cell ∘ origin) si sw desc owners names j]
  rw [PrivateBank.reservedSize,PrivateBank.dataSlabs_size]
  simp only [opaquePointer,names,count,Function.comp_apply,Nat.add_assoc]

end CellPacketGeometry.History

namespace Packing.RoutingOutputs

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA CellPacketGeometry.History

variable {D s m n C d k w J A : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
    (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n) (F : Fields s m n C d k w σ) {x : σ → Bool}
    (net : Represents N cell aux siteID edgeID portID F x) (code : ∀ c, (F.cells c).val = c.val)
    (fit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^w)
    (original : Fin J → N.Site) (live : Fin A → P) (frame origin desc gap : ℕ)
    (before placed mem : ℕ → ℕ)
local notation3 "l" => privateLayout frame origin m C J desc gap

include net code fit in
/-- Readback of the absolute opaque address using the physical network image.
The true owner and the supplied-word count come from the exported address
frame. The only post-placement words used are the row pair and bank pointer. -/
theorem Image.opaqueFrameSlot (geo : Image F (siteID ∘ original) (portID ∘ live) x origin before)
    (image : (l).Image before J placed) (room : (l).Fits w before)
    (bank : Fin C → ℕ) (j : Fin J) (ptr : mem (frame+64)=(l).raw)
    (row : Directory.ISA.placement mem (l).raw j = Directory.ISA.placement placed (l).raw j)
    (recv : mem (mem (frame+72)+2*(cell (original j)).val+1) = bank (cell (original j))) :
    CellPacketGeometry.History.opaqueFrameSlot mem frame j =
      bank (cell (original j)) + suppliedSize N cell (cell (original j)) + gap +
        PrivatePlacement.prefixCounts ((l).owner before) desc j (cell (original j)).val := by
  have facts := geo.placed N cell aux siteID edgeID portID F net code fit original live origin before
  have owns : (l).owner before j.val = (cell (original j)).val := by
    simpa only [privateLayout,PrivatePlacement.Layout.owner,Directory.ISA.placement,Nat.mul_comm j.val 2]
      using congrArg Prod.fst (facts.1 j)
  have count : before ((l).supplied+(cell (original j)).val) = suppliedSize N cell (cell (original j)) := by
    simpa only [privateLayout,PrivatePlacement.Layout.supplied,bases,Nat.mul_comm 2 m]
      using facts.2.1 (cell (original j))
  simp only [CellPacketGeometry.History.opaqueFrameSlot,ptr,row,opaquePlacement (l) image room j,owns,count,recv]
  change bank _ + (suppliedSize N cell _ + gap + _) = _
  ac_rfl

end Packing.RoutingOutputs

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Pins
open CellSparse Packet CellPacketGeometry.History

variable {pc reg k routines m g R r w a d link n e : ℕ} {Q Γ : Type} [Fintype Q]
variable (P : TeamOpcode.Program pc reg k routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData R r reg k w a) (D : Packing.Directory.Layout) (pack : Fin (R+1) → ReferencePacket w d)
variable (boot geom : GeometryAdvice.Stripe) (bootBits geomBits : Fin (R+1) → List Bool)
variable (header cap : ℕ) (fs : Fin D.entries → List Factor) (tally : Fin D.entries → List Bool)
variable (fit : Fits P lib r w a R link n e) (pin : Fin d → Bool) (ext : Exterior R r link → Bool)
variable (wire : Routing.WireLayout (R+1) r link) (lp : ℕ → ℕ × ℕ) (team : ℕ → Fin (R+1))
variable (origin stride : ℕ) (H : Fin (R+1) → TeamHistory w) (ib hb sb : Fin (R+1) → ℕ)

local notation3 "strings" => fun j : Fin D.entries => Source.siteWithTally (description := D.description) header cap (fs j) (tally j)
local notation3 "start" => freeStart P lib r w n
local notation3 "wired" => wiring P lib (S.joint D start pack boot geom bootBits geomBits strings) d link n e fit
local notation3 "PL" => fun u => Wiring.pinLayout (wired) u (ib u) (hb u) (sb u)

variable (l : PrivatePlacement.Layout) (before placed : ℕ → ℕ)
local notation3 "pp" => Packing.Directory.ISA.placement placed l.raw

/-- The true joint processor literal, including its separate tally suffix, is
received at exactly the pointer computed by the history geometry. The readback
follows the protected local copy or checked remote relay of the native directory. -/
theorem joint_opaquePointer_delivered (image : l.Image before l.entries placed) (placedFit : l.Fits w before)
    (entries : l.entries = D.entries) (desc : l.desc = D.description)
    (delivery : ReturnedDelivery (wired) pin ext wire D (pp) lp team origin stride H PL)
    (room : JointRoom D start a boot geom) (teams : D.teams = R+1)
    (tail : 0 < D.literal/2) (short : D.description ≤ D.literal/2)
    (volume : D.entries*D.description ≤ D.teams*D.processors*(D.literal/2))
    (j : Fin D.entries) (bodyRoom : (Source.boxBody (fs j)).length ≤ cap)
    (tallyRoom : header+cap+(tally j).length ≤ D.description) :
    Source.Delivered (description := D.description) (readings (H (team (l.owner before j))).history.val.2.2)
      (opaquePointer (fun c => origin+c*stride) (fun c => before (l.supplied+c)) (l.owner before)
        l.gap D.description j) header (fs j) := by
  have coords := opaquePlacement l image placedFit (Fin.cast entries.symm j)
  change (pp) j = _ at coords
  apply (Source.siteWithTally_read _ _ header cap (fs j) (tally j) bodyRoom tallyRoom ?_).1
  intro b
  have bit := joint_private_received P lib S D pack boot geom bootBits geomBits strings fit pin ext wire
    (pp) lp team origin stride H ib hb sb delivery room teams tail short volume j b
  have ownerEq : ((pp) j).1 = l.owner before j := congrArg Prod.fst coords
  rw [ownerEq] at bit
  have word := congrArg Fin.val bit
  simp only [Fin.val_ofNat,Nat.mod_eq_of_lt ((Bool.toNat_lt _).trans_le
    (Nat.one_lt_pow delivery.word.ne' (by decide : 1 < 2)))] at word
  simpa only [coords,Fin.val_cast,desc,opaquePointer,readings,Nat.add_assoc] using word

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRanks

/-! # Separation of consecutive descriptor sections in the actual sorted bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.Schema

open PackedHistogram ParseBatchSort Packing.Word VPVNP.VerifierNetwork GeometryFrameEncoding

/-- A stable sort places the stop marker of a smaller cell before the start
marker of a larger cell, regardless of their original input ordinals. -/
theorem marker_rank_lt {C N d : ℕ} (space : C+N+C ≤ 2^d) (owner : Fin N → Fin C)
    (π : Equiv.Perm (Fin (2^d)))
    (sorted : Monotone fun i => 2*Markers.key owner (Markers.row C N (π i).val)*2^d+(π i).val)
    {c c' : Fin C} (h : c<c') : (π.symm (Markers.stop space c)).val < (π.symm (Markers.start space c')).val := by
  by_contra! rev
  have rank := sorted (show π.symm (Markers.start space c') ≤ π.symm (Markers.stop space c) from rev)
  simp only [Equiv.apply_symm_apply,Markers.row_start,Markers.row_stop,Markers.key] at rank
  have gap := Nat.mul_le_mul_right (2^d) (show 2*c.val+1 ≤ 2*c'.val by change c.val<c'.val at h; omega)
  rw [Nat.add_mul,one_mul] at gap
  have stop := (Markers.stop space c).isLt
  omega

/-- The descriptor sort writes its actual inverse permutation into the second
half of the descriptor bank. Reading those two words gives disjoint sections
for any two different cells in their native order. -/
theorem descriptor_ranks_of_output {σ E : Type} [Fintype σ] [Fintype E] {C N M p d k w : ℕ}
    (fit : C+N+C ≤ 2^p) (space : C+(coords M).length+C ≤ 2^d)
    (dest H : ℕ) (refs : Fin M → Reference N E) (upstream : Frame σ (Pins N M k w E)) (x : σ → Bool)
    (wordOwner : Fin N → Fin C) (partOwner : Fin M → Fin C)
    (keysFit : C<2^k) (sourceFit : dest+2^p<2^w) (hd : 2^d≤2^w) (header : H<2^w) (one : 1<2^w)
    (pw : ∀ i, value (fun j => upstream.eval x (.inl (i,.inl j)))=(wordOwner i).val)
    (pr : ∀ i, value (fun j => upstream.eval x (.inr (.inl (i,j))))=(partOwner i).val)
    (mem : ℕ → ℕ) (output : ∀ i : Fin (Total p d), mem (dest+i.val)=
      value (fun j => (joint (source C p d upstream) (expression C d fit dest H refs)).eval x (.inl (i,j)))) :
    ∀ c c' : Fin C, c<c' →
      mem (descriptorBank dest p+2^d+(C+(coords M).length+c.val)) <
      mem (descriptorBank dest p+2^d+c'.val) := by
  let sf := source C p d upstream
  let expr := expression C d fit dest H refs
  let up := sf.eval x
  let down := fun i : Fin (coords M).length => partOwner ((coords M)[i.val]).1
  have dk := (source_values (p:=p) (d:=d) upstream x wordOwner partOwner keysFit pw pr).2.2.1
  obtain ⟨π,_,_,_,second⟩ := joint_values sf expr x (by omega) hd
  obtain ⟨τ,order,_,ranks⟩ := second (fun i => expression_fits fit dest H refs up π i sourceFit header one)
  have sorted : Monotone fun i => 2*Markers.key down (Markers.row C (coords M).length (τ i).val)*2^d+(τ i).val := by
    simpa only [sf,dk] using order
  have pos (i : Fin (2^d)) : mem (descriptorBank dest p+2^d+i.val)=(τ.symm i).val := by
    simpa only [descriptorBank,Nat.add_assoc,outputIndex,Sum.map_inr,finSumFinEquiv_apply_right,Fin.val_natAdd] using
      (output (outputIndex (.inr (.inr i)))).trans (ranks i)
  intro c c' h
  change mem (descriptorBank dest p+2^d+(Markers.stop space c).val) < mem (descriptorBank dest p+2^d+(Markers.start space c').val)
  rw [pos,pos]
  exact marker_rank_lt space down τ sorted h

end CellPacketGeometry.Schema

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomScalarWiring

/-! # Canonical work assignments for original sites with field-valued factors

For scalar source boxes no weighted report region is needed. The same private
fine-to-public ties and padding factors still describe exactly the original
hidden wires and the true public grid padding predicate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomGridBank

open Crossing CellSparse CellAddresses GridBoxes BottomReports Inherited
open scoped Classical

variable {D H : ℕ} {P C Q A : Type} [Fintype P] [Fintype C] [Fintype Q] [Fintype A]
variable (N : Network D P (fun _ => 1)) (cell : N.Site → C)
variable (position : C → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {src dst : Q → C}
variable (pack : (N.cellNetwork cell position).ChannelPacking src dst H)
variable (width : A → ℕ) (owner : A → C) (lane : P ↪ (a : A) × Fin (width a))
variable (aligned : ∀ p, owner (lane p).1 = cell (N.attach p))
variable {ne np qe qa : ℕ} (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
variable (channelID : Q ↪ Fin qe) (groupID : A ↪ Fin qa) (v : C)

local notation "G" => grouped (src := src) (dst := dst) (H := H) N cell position width owner
local notation "ord" => sourceOrder G channelID groupID v
local notation "W" => wiring N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "ft" => fineTies N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "fineIndex" => publicIndex N cell position pack width owner lane aligned edgeID portID channelID groupID v
local notation "slice₀" => copyInput (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v

/-- Public original-box capacity in the scalar specialization. -/
noncomputable def scalarSlab (capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine) : Slab :=
  ⟨guessedSize N cell v,suppliedSize N cell v,capFine,incoming G v,0,0,fit,le_rfl⟩

local notation "s₀" => scalarSlab (src := src) (dst := dst) (H := H) N cell position width owner v

private theorem pairValue {m n : ℕ} (i : Fin m) (k : Fin n) :
    (finProdFinEquiv (i,k)).val = i.val*n+k.val := by change k.val+n*i.val = _; ac_rfl

omit [Fintype P] in
/-- The public repeated interval records pass exactly when the staged full-grid
incidence array equals every copy slice of the current grouped input. -/
theorem public_ties_iff (copies capFine stride : ℕ) (boxes : List (List Factor)) (bank : ℕ → Bool) :
    (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine stride, r.Valid boxes bank) ↔
      ∀ i : Fin copies, ∀ j : Fin (incoming G v),
        bank (i.val*stride+capFine+j.val) = slice₀ copies stride bank i j := by
  constructor
  · intro hh i j
    have h := BottomRepeat.tie_reads G channelID groupID v copies capFine stride boxes bank hh i ((ord).symm j)
    rw [(ord).apply_symm_apply] at h
    exact h
  · intro h
    apply (BottomRepeat.ties_valid G channelID groupID v copies capFine stride boxes bank).mpr
    intro row i k
    rcases row with e | p
    · change Fin ((G).width e.val) at k
      have hh := h i (ord (.inl ⟨e,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,wireOrdinal G channelID groupID v e k,
        wireOrdinal (BottomRepeat.wide G copies) channelID groupID v e (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inl,Nat.add_assoc]
        using hh
    · change Fin (width p.val) at k
      have hh := h i (ord (.inr ⟨p,k⟩))
      simp only [copyInput,Equiv.symm_apply_apply,BottomRepeat.repeatInput,portOrdinal G channelID groupID v p k,
        portOrdinal (BottomRepeat.wide G copies) channelID groupID v p (finProdFinEquiv (i,k)),pairValue i k] at hh
      simpa only [BottomRepeat.oneStart,BottomRepeat.wideStart,BottomRepeat.rowWidth,Sum.elim_inr,Nat.add_assoc]
        using hh

/-- The exact public cable padding condition on a compact one-copy grouped input. -/
def publicPad (input : Fin (incoming G v) → Bool) : Prop :=
  ∀ q : {q : Q // src q = v ∨ dst q = v}, pack.ZeroPad q.val (fun k => input (ord (.inl ⟨q,k⟩)))

/-- The complete physical wiring and padding checks, with no report lanes, are
exactly the canonical hidden-wire extension and the channel padding test. -/
theorem nonreport_wiring_iff (copies capFine : ℕ) (fit : GridBoxes.stride N cell v ≤ capFine)
    (bank : ℕ → Bool) (boxes : List (List Factor)) :
    let s := s₀ capFine fit
    let input := slice₀ copies s.stride bank
    ( (∀ r ∈ BottomRepeat.ties G channelID groupID v copies capFine s.stride, r.Valid boxes bank) ∧
      ∀ i : Fin copies, ∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
    ( (∀ i : Fin copies, s.Checks (fun j => bank (i.val*s.stride+j)) (fun k => input i (fineIndex k))
          (input i) Fin.elim0) ∧
      ∀ i : Fin copies, publicPad N cell position pack width owner channelID groupID v (input i)) := by
  intro s input
  let qAddr := channelAddress (src := src) (dst := dst) (H := H) N cell position width owner channelID groupID v capFine
  let Pad := GridPadding.factors pack v qAddr
  let Zero := fineZeros (GridBoxes.stride N cell v) capFine
  have pub := public_ties_iff (H := H) (src := src) (dst := dst) N cell position width owner channelID groupID
    v copies capFine s.stride boxes bank
  have sub (i : Fin copies) :
      (∀ f ∈ W capFine, (f.observe bank (i.val*s.stride) i.val).isSome = true) ↔
        ((ft capFine).all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true ∧
         Zero.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true) ∧
         Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome) = true := by
    simp only [wiring,List.forall_mem_append,List.all_eq_true,Zero,Pad,qAddr]
  have pd (i : Fin copies)
      (hpub : ∀ j : Fin (incoming G v), bank (i.val*s.stride+capFine+j.val) = input i j) :
      (Pad.all (fun f => (f.observe bank (i.val*s.stride) i.val).isSome)) = true ↔
        publicPad N cell position pack width owner channelID groupID v (input i) :=
    GridPadding.factors_pass pack v qAddr (fun q k => input i (ord (.inl ⟨q,k⟩))) bank (i.val*s.stride)
      i.val (fun l => by simpa only [qAddr,channelAddress,Nat.add_assoc] using hpub (ord (.inl ⟨l.1,l.2⟩)))
  rw [pub]
  constructor
  · rintro ⟨hp,hw⟩
    refine ⟨?_,fun i => (pd i (hp i)).mp ((sub i).mp (hw i)).2⟩
    intro i
    obtain ⟨⟨hu,hz⟩,_⟩ := (sub i).mp (hw i)
    have ft' := (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mp hu
    have hz' := (fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mp hz
    refine ⟨fun k => (ft' k).trans (by simpa only [Nat.add_assoc] using hp i (fineIndex k)),hz',?_,
      fun j => Fin.elim0 j,fun k hk => (Nat.not_lt_zero k hk).elim⟩
    intro j
    change bank (i.val*s.stride+(capFine+j.val)) = input i j
    simpa only [Nat.add_assoc] using hp i j
  · rintro ⟨hc,hpad⟩
    have hp (i : Fin copies) (j : Fin (incoming G v)) : bank (i.val*s.stride+capFine+j.val) = input i j := by
      have hh := (hc i).2.2.1 j
      change bank (i.val*s.stride+(capFine+j.val)) = input i j at hh
      simpa only [Nat.add_assoc] using hh
    refine ⟨hp,?_⟩
    intro i
    apply (sub i).mpr
    refine ⟨⟨?_,(fineZeros_pass _ capFine (i.val*s.stride) i.val bank).mpr (hc i).2.1⟩,
      (pd i (hp i)).mpr (hpad i)⟩
    apply (fineTies_pass N cell position pack width owner lane aligned edgeID portID channelID groupID
      v capFine (i.val*s.stride) i.val bank).mpr
    intro j
    exact ((hc i).1 j).trans (by simpa only [Nat.add_assoc] using (hp i (fineIndex j)).symm)

end Packing.BottomGridBank

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNativeDemandLabels

/-! # The label placement fixed by a history's actual delivery directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Shortening CellAddresses CellAddressCircuit CellAddressPhysical RoutingISA Finset
open BorderVNP.Cube Cube.Physical Cube.Balancing TeamScales Filter
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0325 (live_volume data_volume)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0303 (sum_lanes)

/-- Construct the balancing budget for the semantic seven-word array before
installing any guessed shared or private bits. The cell and width of each
incoming item are read directly from its occupied delivery row. -/
theorem eventually_rows_budget {α ξ : ℝ} (hα : 0 < α) (a : ℕ) (hξ : ξ < α/3)
    (hgap : 24*α*a+1/4 < 1-ξ) :
    ∀ᶠ n : ℕ in atTop, ∀ {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
      (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
      (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
      (gap : ℕ) (bounds : dir.DestinationBounds) (prior payload : N.Site → ℕ),
      let list := rows N cell edge port dir old live gap
      let recv := receiver N cell edge port dir old live gap bounds
      let X := exterior ξ dir.processors n
      0 < dir.teams → 0 < dir.fields → dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) →
      dir.literal = literal α n → (∀ j, dir.description ≤ payload (old j)) →
      (∀ p, bits (live p) = dir.block) → Diagonal.ExternalSew.intercellWidth N cell ≤ 2*dir.teams*X →
      (∀ c, localRecords N true prior payload (fun v => cell v=c) ≤ TeamScales.width n (1/5)) →
      PackedLabelBudget N cell recv (fun i : Fin list.length => list[i.val].width) (dir.teams*X : ℕ)
        (TeamScales.width n (1/4)) (labelCount α a n) := by
  have he : 0 < 1-ξ := by nlinarith [Nat.cast_nonneg (α := ℝ) a]
  filter_upwards [eventually_balancing_slack hα a hgap,eventually_exterior_volume_lower he,
    eventually_literals_le hξ 3,eventually_ge_atTop 1] with n variance volume outgoing hn
  intro D C ne np P _ bits N cell edge port dir old live gap bounds prior payload list recv X teams fields tails
    literalEq desc block wires cap
  let pp := privatePair N cell edge port dir old live gap
  let lp := livePair N cell edge port dir old live gap
  have priv (j : Fin dir.entries) : (pp j.val).1 = (cell (old j)).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inl j))
  have liveCell (p : Fin dir.teams × Fin dir.sites) :
      (lp (p.1.val*dir.sites+p.2.val)).1 = (cell (N.attach (live p))).val :=
    congrArg Prod.fst (keyPair N cell edge port dir old live gap (.inr p))
  have hw := volume dir.processors dir.teams bounds.processors teams
  rw [Nat.mul_comm] at hw
  have hm := Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg n) (1/4 : ℝ))
  have var := variance (dir.teams*X : ℕ) (TeamScales.width n (1/4)) hw (Nat.cast_nonneg _) hm
  have room : TeamScales.width n (1/5) ≤ TeamScales.width n (1/4) :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by norm_num))
  refine ⟨?_,?_,fun c => (cable_incidence_le_records N cell prior payload c).trans ((cap c).trans room),?_,var⟩
  · rw [live_volume]
    exact_mod_cast wires.trans_eq (by ring : 2*dir.teams*X = 2*(dir.teams*X))
  · have h := dir.populated_width pp lp bounds.processors fields bounds.block tails
    rw [literalEq] at h
    have nf : dir.fields+1 ≤ 3 := by have := bounds.fields; omega
    have data : (list.map Directory.Row.width).sum ≤ dir.teams*X :=
      h.trans ((Nat.mul_le_mul_left dir.teams (Nat.mul_le_mul_right _ nf)).trans
        (Nat.mul_le_mul_left _ (by simpa only [←Nat.mul_assoc] using outgoing dir.processors)))
    rw [data_volume]
    exact_mod_cast data
  · intro c
    have h := dir.incoming_le_records N cell pp lp bounds old live prior payload desc block priv liveCell c
    apply le_trans _ (h.trans ((cap c).trans room))
    rw [card_filter,sum_lanes (fun i : Fin list.length => list[i.val].width) (fun i => c = recv i)]
    apply le_of_eq
    congr 1
    funext i
    exact propext (Fin.ext_iff.trans (eq_comm.trans (by rw [receiver_val]; rfl)))

/-- Order occupied directed edges by the actual sparse physical RAM slot. -/
noncomputable def cableOrder {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)) :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose

/-- The monotone addresses of those ordered cables are exactly their stored row slots. -/
theorem cableOrder_stored {D C ne : ℕ} {P : Type} {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) :
    ∃ row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin ne,
      ∀ e : N.CrossingEdge cell, row (cableOrder N cell edge e) = edge e.val :=
  (NativeIntervals.exists_ordered_rows ((Function.Embedding.subtype _).trans edge)).choose_spec

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterHopRecord

/-! # Inverting a physical relay hop to its nonlocal source record -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Routing

private theorem pairKey_eq_ends (tab : TableLayout) {a b c d : ℕ}
    (ha : a < tab.teams) (hb : b < tab.teams) (hc : c < tab.teams) (hd : d < tab.teams)
    (key : tab.pairKey a b = tab.pairKey c d) : (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  let x : Fin tab.teams × Fin tab.teams := (⟨min a b,(min_le_left ..).trans_lt ha⟩,⟨max a b,max_lt ha hb⟩)
  let y : Fin tab.teams × Fin tab.teams := (⟨min c d,(min_le_left ..).trans_lt hc⟩,⟨max c d,max_lt hc hd⟩)
  have eqn : finProdFinEquiv x = finProdFinEquiv y := by
    apply Fin.ext
    change max a b+tab.teams*min a b = max c d+tab.teams*min c d
    simpa only [TableLayout.pairKey,Nat.add_comm,Nat.mul_comm] using key
  have same := finProdFinEquiv.injective eqn
  have lo : min a b = min c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.1.val) same
  have hi : max a b = max c d := congrArg (fun z : Fin tab.teams × Fin tab.teams => z.2.val) same
  omega

/-- Every hop recovers its actual descriptor, its interior bit offset, both endpoints
up to orientation and its assigned data bit from the packed unordered list. -/
theorem TableLayout.hop_record {w N : ℕ} {hR : 2 < N} {width : Fin N → Fin N → ℕ} {u v : Fin N}
    (tab : TableLayout) (row : ℕ → TableRow) (fit : tab.RowsFit w row) (teams : N = tab.teams)
    (widthEq : width = Transmission.tableWidth tab row teams) (value : Fin tab.count → ℕ → Bool)
    (p : Hop hR width u v) :
    ∃ (i : Fin tab.count) (j : ℕ), j < (row i).width ∧ tab.ordinal row i+j = p.2.val ∧
      (((row i).first = u.val ∧ (row i).second = p.1.val) ∨
        ((row i).first = p.1.val ∧ (row i).second = u.val)) ∧
      tab.recordPayload row value (min u p.1) (max u p.1) p.2.val = value i j := by
  have hp : p.2.val ∈ pairBits hR u p.1 v (demand width u p.1) := p.2.property
  have ne : u ≠ p.1 := by
    rintro he
    simp only [pairBits,dite_eq_right (not_ne_iff.mpr he),Finset.notMem_empty] at hp
  simp only [pairBits,dite_eq_left ne] at hp
  have bound : p.2.val < demand width u p.1 := Finset.mem_range.mp (Finset.mem_filter.mp hp).1
  simp only [demand,ite_eq_right ne,widthEq] at bound
  let key := tab.pairKey u.val p.1.val
  have hq : p.2.val < tab.pairWidth row tab.count key := bound
  let e := tab.recordBitsEquiv row key
  let x := e.symm ⟨p.2.val,hq⟩
  obtain ⟨_,hk,inside⟩ := x.property
  have ordinal : tab.ordinal row x.val.1+x.val.2 = p.2.val := congrArg Fin.val (e.apply_symm_apply _)
  obtain ⟨_,first,second⟩ := fit.labels x.val.1 x.val.1.isLt
  have ends := pairKey_eq_ends tab first second (teams ▸ u.isLt) (teams ▸ p.1.isLt) hk
  refine ⟨x.val.1,x.val.2,inside,ordinal,ends,?_⟩
  rw [← ordinal]
  rcases ends with h | h
  · exact tab.recordPayload_eq row value u p.1 ne _ h.1 h.2 _ inside
  · simpa only [min_comm p.1 u,max_comm p.1 u] using
      tab.recordPayload_eq row value p.1 u ne.symm _ h.1 h.2 _ inside

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTypedRows

/-! # Live typed source rows for the positive private cell calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube

variable {w n : ℕ}

/-- Actual source at a typed task entry. The physical packet bits and logical cell inputs
are separate, so a private routine can restore the omitted zero exterior lanes. -/
structure TypedRowsAt (gen : Fragment IO) (n : ℕ) (pub : Arg → Word w) (m : Memory w) where
  /-- First word of the seven-word compact owned-task table. -/
  table : ℕ
  /-- Number of occupied rows written for this team. -/
  count : ℕ
  /-- Native source descriptor, destination and call pointer of each owned task. -/
  tasks : ℕ → TypedBatch.Task
  /-- Logical sparse cell statement addressed by each global directory row. -/
  cells : ℕ → CellInput
  /-- Physical argument bits staged for each global directory row. -/
  payload : ℕ → List Bool
  /-- Representable live frame and exact seven-word directory fields. -/
  frame : (pub 0).val+90 < 2^w
  width : (m ((pub 0).val+30)).val=w
  base : (m ((pub 0).val+89)).val=table
  len : (m ((pub 0).val+90)).val=count
  space : table+7*count ≤ 2^w
  /-- Disjoint task and payload regions, with all live words present on the true memory. -/
  allocated : TypedBatch.Allocated w table count tasks
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  taskRoom : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  control : TypedBatch.ControlLayout pub m tasks count
  directory : let f := Frame.ofMemory pub m
    f.base+3*f.count ≤ 2^w
  /-- The actual compact words and their verified private execution after publication. -/
  packed : PackedRows (Frame.ofMemory pub m) (TypedBatch.written m tasks count) gen n payload
    (fun i => (cells i).stmt.expand [])

variable {gen : Fragment IO} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}

/-- Replay the final real entry to identify its exact output, and transfer the packed rows,
owners, frame, and directory extent to that output. -/
theorem TypedRowsAt.returned (rows : TypedRowsAt gen n pub m) (r : Returns TypedBatch.entry pub mac s m) :
    ∃ C : GeneratedCells gen n pub r.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
      let f := Frame.ofMemory pub r.val.2.2
      f.base+3*f.count ≤ 2^w := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  have output := (r.property.unique_of_deterministic (by decide) run).2.2
  rw [output]
  refine ⟨⟨rows.cells,rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [rows.control.survives.1]
    exact rows.packed
  · rw [rows.control.survives.1]
    exact rows.directory

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalUnitTraceSplit

/-! # Partition of the field-weighted native tuples by their common physical tag -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open VPVNP BurstRAM TeamContraction RoutingISA RoutingISA.Pins RoutingISA.Evaluator
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
  {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {eval : Code}

/-- A successful ordinary or wide dispatch cannot halt early if its startup
and evaluation branch fall through. -/
theorem dispatchTable_withoutAccept {boot : Code} (hb : boot.withoutAccept = true)
    (he : eval.withoutAccept = true) : (dispatchTable boot eval).withoutAccept = true := by
  simp only [dispatchTable,Code.withoutAccept,hb,select,he,
    show unit.withoutAccept = true by decide,show readBroadcast.withoutAccept = true by decide,
    Bool.and_self]

/-- A common bit partitions the nonzero-weight original tuples, without changing the
underlying tuple or any of its private chronological events. -/
noncomputable def splitOnTag {X : Type*} (tag : Fin (R+1) → ℕ)
    (common : X → ∃ v : Bool, ∀ u, tag u = v.toNat) :
    X ≃ ({_x : X // ∀ u, tag u = 0} ⊕ {_x : X // ∀ u, tag u = 1}) := by
  classical
  refine (Equiv.sumCompl (fun _ : X => ∀ u, tag u = 0)).symm.trans
    (Equiv.sumCongr (Equiv.refl _) (Equiv.subtypeEquivRight fun x => ?_))
  constructor
  · intro h
    obtain ⟨v,hv⟩ := common x
    cases v with
    | false => exact (h hv).elim
    | true => exact hv
  · intro h h'
    have a := h 0
    have b := h' 0
    omega

/-- The actual finite-field evaluator's nonzero trace tuples split into its unit
and evaluation fibers. A mixed zero/one reference input has no successful tuple. -/
noncomputable def wideTupleTagEquiv {K : Type*} [Field K]
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (bank : Fin (R+1) → Bank w)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (mac u) (bank u)) (he : eval.withoutAccept = true) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let tag (u) := readings (snap u).mem ((f u).addr (f u).partner 0)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (mac u) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ (bnd : ∀ u, Bounds r (M u).inputSize) (weight : NativeTuple M bnd → K),
      let Paths := {p : NativeTuple M bnd // weight p ≠ 0}
      Paths ≃ ({_p : Paths // ∀ u, tag u = 0} ⊕ {_p : Paths // ∀ u, tag u = 1}) := by
  intro f tag M bnd weight Paths
  apply splitOnTag tag
  intro x
  exact acceptedTuple_commonTag ibase hbase starbase header dst pub mac bank snap (by decide)
    (dispatchTable_withoutAccept (by decide) he) bnd x.val

/-- The actual wide-boot tuple on the zero tag reindexes onto the one unit summand.
The startup snapshots may come from any field-machine prefix and batch size. -/
theorem wide_unitTuple {K ι : Type*} [Field K] {Q Γ : Type} {m g : ℕ}
    (ibase hbase starbase header dst : Fin (R+1) → ℕ) (pub : Fin (R+1) → Arg → Word w)
    (bank : Fin (R+1) → Bank w) (lib : Fin 8 → TeamSite.Macro Q Γ m g)
    (ret : FieldProcessor.Returns Q Γ K m 8) (fuel : ℕ)
    (snap : ∀ u, BootSnapshot G u pin ext (ibase u) (hbase u) (starbase u) (header u) (dst u)
      wideStartup (pub u) (TeamSiteEvents.macros lib fuel) (bank u)) (he : eval.withoutAccept = true)
    (ref : Fin (R+1) → Fin d → Bool) :
    let f (u) := G.transferFrame u (header u) (dst u)
    let L (u) := G.pinLayout u (ibase u) (hbase u) (starbase u)
    let M (u) := processorMachine (dispatchTable wideStartup eval) (pub u) (TeamSiteEvents.macros lib fuel) (bank u)
      (G.processorFields u pin ext (ibase u) (hbase u) (starbase u))
    ∀ bnd : ∀ u, Bounds r (M u).inputSize,
      (∀ u, (∀ i : Fin d, (snap u).mem (starbase u+i.val) = TeamTapeInputEmit.word w (ref u i).toNat) ∧
        readings (snap u).mem ((f u).addr (f u).partner 0) = 0 ∧
        Frame (L u) (readings (pub u)) (readings (snap u).mem) ∧
        (L u).stride < 2^w ∧ (L u).count < 2^w ∧ (L u).width ≤ (L u).count ∧
        ((L u).starbase+(L u).width ≤ (f u).dst ∨ (f u).dst+(f u).header ≤ (L u).starbase) ∧
        ((L u).team = 0 → IdentityFits (L u) w) ∧
        traceCost (snap u).events + ((f u).readTicks+(2+unitBudget (f u) (L u))) ≤ (bnd u).ticks) →
      let weight (u) (p : NativePath (M u) (bnd u).ticks (bnd u).burst (bnd u).privateClock) :=
        FieldProcessor.pathProduct (dispatchTable wideStartup eval).program (pub u) lib ret fuel ⟨0,bank u⟩ p.val
      ∃ E : {p : NativeTuple M bnd // tuplePathWeight (M := M) (b := bnd) weight p ≠ 0} ≃
        {tag : Option ι // tag = none ∧ ext = (fun _ => false) ∧ pin = ref 0},
        ∀ p, (E p).val = none ∧ tuplePathWeight (M := M) (b := bnd) weight p.val = 1 := by
  intro f L M bnd h weight
  apply unitTuple_decode M bnd weight pin ref ext
  intro u
  obtain ⟨href,hzero,hframe,hs,hc,hr,ha,hi,ht⟩ := h u
  exact (snap u).unitTrace (ref u) lib ret fuel eval (dispatchTable_withoutAccept (by decide) he)
    (bnd u).ticks (bnd u).burst (bnd u).privateClock href hzero hframe hs hc hr ha hi ht

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
