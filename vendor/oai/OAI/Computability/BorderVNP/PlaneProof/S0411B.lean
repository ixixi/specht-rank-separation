module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0404
public import OAI.Computability.BorderVNP.PlaneProof.S0402
public import OAI.Computability.BorderVNP.PlaneProof.S0326
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0262

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSavedBirthInputs

/-! # The original input word after the real second cable sort -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs Site.Lineage
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- Equality of actual complete input lanes after the public state has sorted
its cables and carried the inherited bank to the saved state. -/
theorem carryPrivatePrograms_birthInput {D d ne nf np : ℕ} {K Q I : Type} [Fintype I]
    {fin fin' : Fintype Q} {bits : Q → ℕ} (p saved : PlacedPack D Q bits K I d)
    (edge : p.pack.layout.Edge ↪ Fin ne) (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout) (dest : saved.pack.layout.Edge ↪ Fin nf)
    (cap : nf = ne) (names : HEq dest (CutCircuit.denseRows p.pack.layout edge))
    (v : p.pack.layout.Site) (x : PowerInput saved.pack.layout) :
    let storage := privateStorage p saved edge stored
    let next := carryPrivatePrograms p saved edge stored (fin' := fin') old
    @birthInput D nf np Q fin' bits saved.pack.layout dest port (storage.site v) (next (storage.site v)) x =
      @birthInput D ne np Q fin bits p.pack.layout edge port v (old v) (storage.powerInput x) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  exact birthInput_dense p.pack.layout edge port v (old v) x

namespace Program

variable {D m k b : ℕ} [NeZero D] {K I P : Type} [Field K] [Fintype I] [Fintype P]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (number : e.Entry → ℕ)

/-- The actual old host's immutable birth input agrees before and after a whole
normalized stage, on the physically reassembled cable/hook/port words. -/
theorem savePrivatePrograms_birthInput (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (v : (raw (fun j => view i.val (c j))).layout.Site)
    (x : PowerInput (view (i.val+1) (F.advance i c q)).pack.layout) :
    let s := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    let host := ((normalizedStage e s q).trans (Retains.store (save i c q))).site v
    birthInput (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      host (F.savePrivatePrograms store rows number i c q old host) x =
    birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
      (DenseReplay.childPowerInput s e q v ((save i c q).powerInput x)) := by
  intro s state save host
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := s.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) number
  let oldInput := (save i c q).powerInput x
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      birthInput (s.result e q).pack.layout edge dest (.inl v)
          (s.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) number (.inl v)) oldInput =
      birthInput (view i.val (c v.1)).pack.layout (layout.edges i.val (c v.1)) (rows.ports i.val) v.2 (old v.1 v.2)
        (DenseReplay.childPowerInput s e q v oldInput) := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_birthInput s e q old (rows.sites i c q) edge (rows.ports i.val) (rows.seeds i) number
      (fun j => layout.edges i.val (c j)) (layout.inputCap i c) (layout.inputRows i c) v oldInput
  have saved := carryPrivatePrograms_birthInput (fin' := portFintype (k := k) (P := P) (b := i.val+1))
    (s.result e q) (view (i.val+1) state) edge outPort (store.stored i c q) fresh (layout.edges _ state)
    (layout.savedCap i c q) (layout.savedRows i c q) (.inl v) x
  exact saved.trans (ports outPort (layout.portCap i) (layout.portRows i))

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSparseReportDelivery

/-! # Paying for the actual opaque and report-bundle rows in the signed input clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.Layout

/-- The original ordinal and the attained receiver of every opaque box in a real
cell of the published geometry. -/
structure OriginalBoxRows {C : ℕ} (d : Packing.Directory.Layout) (pp : ℕ → ℕ × ℕ)
    (places : Fin C → RoutingISA.CellPacket.Placed (Fin d.entries)) where
  /-- Distinct placed boxes are distinct originally transmitted inputs. -/
  entry : ((c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length) ↪ Fin d.entries
  /-- The original directory entry was sent to this box's actual cell. -/
  received : ∀ z, (pp (entry z).val).1=z.1.val

end Packing.Directory.Layout

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited FrozenTape SiteWords LiveWords Packing.Directory Cube.TeamRowClock RoutingISA
open scoped Classical

variable {a C cap d t : ℕ} {R B U V E A : Type} (dir : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (recv : A → Fin (C+1)) (width : A → ℕ)
    (located : RowLocations (dir.directory pp lp) Fin.val recv width)
    (tail : 0<dir.literal/2) (short : dir.description≤dir.literal/2)
    (S : Schema R B) (L : Schema U V) (entry : Fin dir.entries ↪ Fin a) (known : Fin a → List (List Factor))
    (sh : ∀ i, (S.tags i).length≤cap) (lh : ∀ i, (L.tags i).length≤cap)
    (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (arg : E → ℕ)
    (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)

local notation3 (prettyPrint := false) "G" => directory S L (originalBoxes entry known) sh lh priv rep arg x y cells off box

set_option maxHeartbeats 900000 in
/-- Each opaque source occurrence on the complete physical cell array uses
its unique transmitted entry. Surjectivity of the real-cell enumeration
ensures that the spare cell cannot introduce an additional opaque source. -/
noncomputable def placedBoxBitDelivery (places : Fin (C+1) → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c) (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin (C+1)) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) recv width := by
  let occ := (G).deliveryEmbedding (original_once S L entry known sh lh priv rep arg x y cells off box)
  let ordinal (c : Fin (C+1)) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  apply dir.privateBitDelivery pp lp _ (convert.toEmbedding.trans occ) Fin.valEmbedding recv width located _ tail short
  intro z
  obtain ⟨j,hj⟩ := originalDelivery_surjective S L entry known sh lh priv rep arg x y cells off box (occ (convert z))
  have same : (⟨j.1.castSucc,j.2⟩ : (c : Fin (C+1)) × Fin (((G).cellBoxes c).filterMap Sum.getRight?).length) =
      convert z := occ.injective hj
  have cell : j.1.val=z.1.val := congrArg (fun q => q.1.val) same
  have answer := originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box j
  exact (whereSent _).trans ((congrArg (fun u => (cells (entry u)).val) hj.symm).trans ((congrArg Fin.val answer).trans cell))

/-- Recover the precise original transmission ordinal and its attained receiver
for every placed opaque site visited by the real-cell scanner. -/
noncomputable def originalPlacedRows (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) : dir.OriginalBoxRows pp places := by
  let ordinal (c : Fin C) : Fin ((places c).boxes.filterMap Sum.getRight?).length ≃
      Fin (((G).cellBoxes c.castSucc).filterMap Sum.getRight?).length := finCongr (by rw [shape c])
  let convert := Equiv.sigmaCongrRight ordinal
  let original := originalDelivery S L entry known sh lh priv rep arg x y cells off box
  refine ⟨convert.toEmbedding.trans original,fun z => ?_⟩
  exact (whereSent _).trans (congrArg Fin.val (originalDelivery_receiver S L entry known sh lh priv rep arg x y cells off box (convert z)))

/-- Each hidden box of a real cell occupies the corresponding installed native
private row. The terminal sorter's spare cell has no processor visit. -/
noncomputable def realPlacedBoxBitDelivery (realRecv : A → Fin C)
    (locations : RowLocations (dir.directory pp lp) Fin.val realRecv width)
    (places : Fin C → CellPacket.Placed (Fin dir.entries))
    (shape : ∀ c, (places c).boxes=(G).cellBoxes c.castSucc)
    (whereSent : ∀ j, (pp j.val).1=(cells (entry j)).val) :
    BitDelivery (fun z : (c : Fin C) × Fin ((places c).boxes.filterMap Sum.getRight?).length => z.1)
      (fun _ => dir.description) realRecv width := by
  let r := originalPlacedRows dir pp S L entry known sh lh priv rep arg x y cells off box places shape whereSent
  exact dir.privateBitDelivery pp lp _ r.entry Fin.valEmbedding realRecv width locations r.received tail short

end CellPacketGeometry.History

namespace Packing.Directory

open Cube.TeamRowClock Packing.BundleDirectory

/-- Each guessed report row preserves the source-bundle count of its cell.
Its sampled digits can vary while the actual original-entry and byte map
continue to give the delivery charge. -/
noncomputable def Layout.reportBitDelivery {C N : ℕ} {A : Type} (d : Layout) (pp lp : ℕ → ℕ × ℕ)
    (home : Fin N → Fin C) (count : Fin C → ℕ)
    (grouped : ∀ c, count c=(sourceRows home c.val).length)
    (entry : Fin N ↪ Fin d.entries) (placed : ∀ j, (pp (entry j)).1=(home j).val)
    (recv : A → Fin C) (width : A → ℕ) (rows : RowLocations (d.directory pp lp) Fin.val recv width)
    (tail : 0<d.literal/2) (short : d.description≤d.literal/2) :
    BitDelivery (fun j : (c : Fin C) × Fin (count c) => j.1) (fun _ => d.description) recv width := by
  let ungroup := (Equiv.sigmaCongrRight fun c => finCongr (grouped c)).trans (sourceEquiv home)
  apply d.privateBitDelivery pp lp _ (ungroup.toEmbedding.trans entry) Fin.valEmbedding recv width rows _ tail short
  intro j
  change (pp (entry (ungroup j))).1=j.1.val
  rw [placed]
  exact mem_sourceRows.mp (List.get_mem (sourceRows home j.1.val) (finCongr (grouped j.1) j.2))

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentPublishedReads

/-! # All sparse source reads of the actual native fragment emitter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.SparseExterior Cube.Physical

variable {D R r w link V g m n C entries desc W : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin n)
    (head base : ℕ) (old : Memory W) (geo : ℕ → ℕ) (actual : Fin C → Memory W)
    (hg : 0<g) (room : r*(2*w+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (place : LivePlacement N cell edgeID portID lp)
    (input : FreePort R r w → Bool) (ends : Bool → LiveBit N cell → Bool)

local notation "f" => FragmentRows.Layout.fromFrame head geo
local notation "bank" => fillFree hg room input (fun _ => false)
local notation "data" => endData N cell edgeID portID bank ends
local notation "dir" => freeDirectory R r w link V g entries desc
local notation "published" => readings (Directory.ISA.publish old head base (Layout.directory dir pp lp))

include place in
/-- The canonical per-cell source operand proof for the exact stream read
by the actual native emitter from the published seven-word delivery directory. -/
theorem published_span_reads (c : Fin C)
    (rows : CableRows N cell edgeID portID (f).host geo)
    (counts : ∀ v : Fin C, geo ((f).supplied+v.val) = suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, geo ((f).supplied+(pp j.val).1) ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, geo ((f).host.cells+2*v.val+1) = origin+v.val*stride)
    (read : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9 < base)
    (rowRoom : ((dir).directory pp lp).length < 2^W)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x ∈ ((dir).directory pp lp)[i.val].words, x<2^W)
    (ptr : geo (head+8)=published (head+8)) (num : geo (head+9)=published (head+9))
    (kept : ∀ addr, base ≤ addr → addr < base+7*((dir).directory pp lp).length → geo addr=published addr) :
    ∀ s ∈ spans ((f).stream geo) data c.val, s.Reads (actual c) := by
  rw [FragmentRows.stream_from_published old head base dir pp lp geo original apart rowRoom words ptr num kept]
  exact spans_source_reads N cell edgeID portID hg room lp origin stride input ends pp
    (fun v => geo ((f).supplied+v)) place counts privateAfter rows bases read c

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
