module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0315
public import OAI.Computability.BorderVNP.PlaneProof.S0378
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0247
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0353
public import OAI.Computability.BorderVNP.PlaneProof.S0273
public import OAI.Computability.BorderVNP.PlaneProof.S0366
public import OAI.Computability.BorderVNP.PlaneProof.S0376
public import OAI.Computability.BorderVNP.PlaneProof.S0377

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnTileCount

/-! # Public row charge of the real finite candidate's sewn programs

For each site, the final incidence stage uses at most one interval for
each retained incident edge and six for each copy of an attached original
grouped word. Free and linked words are read at the true new row ordinals.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
open scoped Classical
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

variable {D R r t pins link inner n V groups copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (hV : 0 < V) (count : groups*copies = R+1)
    (N : Network D (Fin groups × Fin V) (fun _ => copies*blockWidth (r*n) V))
    (h : BlockHosts (FineView.layout N (groupedLane G V hV groups copies count))
      (Equiv.refl (PublicPort R r (G.program.length+t) link)) (blockWidth (r*n) V))
    (hg : 0 < blockWidth (r*n) V)

local notation "g" => blockWidth (r*n) V
local notation "literalWidth" => G.program.length+t
local notation "groupLane" => groupedLane G V hV groups copies count
local notation "room" => gridRoom G hV
local notation "free" => freeLane hg room
local notation "owner" => BlockHosts.groupOwner (N := FineView.layout N groupLane) (V := V) h
local notation "out" => Network.packExternal (Bundle.layout (BlockHosts.bundle h)) (fun _ : FreeBlock R V => g) owner
local notation "tm" => teamBlocks groups copies count

variable {ae ap be bp : ℕ} (oldEdge : N.Edge ↪ Fin ae) (oldPort : (Fin groups × Fin V) ↪ Fin ap)
    (edge : (N.Edge ⊕ Cables R r (G.program.length+t) link (blockWidth (r*n) V)) ↪ Fin be)
    (port : FreeBlock R V ↪ Fin bp) (v : N.Site)

local notation "ord" => sourceOrder N oldEdge oldPort v
local notation "read₀" => sewnRead N groupLane (BlockHosts.bundle h) (fun _ : FreeBlock R V => g) free
  owner (BlockHosts.groupAligned h hg room) oldEdge oldPort edge port v
local notation "piece₀" => fragment G hV count N h hg oldEdge oldPort edge port v

/-- The real candidate's exterior sewing supplies a complete public
interval cover with the explicit per-site row bound. -/
theorem sewn_intervals_le (small : g ≤ link) :
    (intervals read₀).length ≤ Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v) := by
  let who (a : Attached N v) (i : Fin copies) := (tm).symm (a.val.1,i)
  let perCopy (a : Attached N v) (i : Fin copies) :=
    (TileRuns.runs (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small).map (piece₀ a i)
  let chunks (a : Attached N v) := copyIntervals copies g (perCopy a)
  have covers (a : Attached N v) : Covers (chunks a)
      (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (perCopy a) fun i => tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have bounded (a : Attached N v) : (chunks a).length ≤ 6*copies := by
    rw [show (chunks a).length = ∑ i, (perCopy a i).length from copyIntervals_length _]
    calc
      _ ≤ ∑ _ : Fin copies, 6 := Finset.sum_le_sum fun i _ => by
        simpa only [perCopy,List.length_map] using (TileRuns.runs_length (r:=r) (w:=literalWidth) (who a i) a.val.2.val hg small)
      _ = 6*copies := by simp [Nat.mul_comm]
  calc
    _ ≤ Fintype.card (Incident N v) + ∑ a, (chunks a).length :=
      port_words_count N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
        oldEdge oldPort edge port v chunks covers
    _ ≤ Fintype.card (Incident N v) + ∑ _ : Attached N v, 6*copies := Nat.add_le_add_left
      (Finset.sum_le_sum fun a _ => bounded a) _
    _ = _ := by simp [Nat.mul_comm]

private theorem intervals_cast {a b c : ℕ} (h : a=b) (read : Fin b → Option (Fin c)) :
    intervals (fun k : Fin a => read (Fin.cast h k)) = intervals read := by
  subst b
  rfl

/-- The sparse physical program adds only these new descriptors to its
previous public rows, with no changes to its old ordered box visits. -/
theorem sewnSite_rows_le {F : Type*} [Field F] {T : N.Tables F} (S : FiniteDiagonal.FieldSiteDirectory N T)
    (small : g ≤ link) :
    (sewnSite N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
      edge port S v).rows.length ≤ (S.site v).rows.length +
      (Fintype.card (Incident N v) + 6*copies*Fintype.card (Attached N v)) := by
  change (stage (S.site v) (incoming out v) (intervals (programRead N groupLane h.bundle (fun _ : FreeBlock R V => g)
    free owner (h.groupAligned hg room) edge port S v))).rows.length ≤ _
  rw [stage_rows,List.length_append,List.length_map]
  apply Nat.add_le_add_left
  change (intervals (fun k => sewnRead N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner
    (h.groupAligned hg room) S.edgeID S.portID edge port v (Fin.cast (S.incoming v) k))).length ≤ _
  rw [intervals_cast]
  exact sewn_intervals_le G hV count N h hg S.edgeID S.portID edge port v small

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSewnRecordImage

/-! # Exterior-sewn site directories from physically compiled unordered fragments

Correctness uses the actual physical rows' unique cover of the old incidence
word. The chronological order, maximal ranges, looked-up site prefixes and
numeric equality or clamp records are then all determined by the compiler.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FrozenTape.Sewn

open SewnField Crossing ParseBatchSort VPVNP.VerifierNetwork Diagonal.ExternalSew FiniteDiagonal
open scoped Classical
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

variable {σ V : Type*} [Fintype σ] {s n w : ℕ}
    (code : Fin s ↪ Fin (2^w)) (raw : Frame σ (Fragment.Pin n w)) (col : Amounts s w → σ)
    (x : σ → Bool) (site : V ↪ Fin s) (prior : V → Site) (size : V → ℕ)
    (source : ∀ v : V, Fin (prior v).incoming → Option (Fin (size v)))
local notation "key" => (site.trans code).trans Fin.valEmbedding
local notation "xs" => Fragment.list (raw.eval x)

variable (owned : ∀ a ∈ (Fragment.list (raw.eval x)), ∃ v : V, a.site = (code (site v)).val)
    (cover : ∀ v : V, SewnField.Covers (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))) (source v))
    (unique : ∀ v : V, Fragment.UniqueCover (prior v).incoming (Fragment.siteRuns ((code (site v)).val) (Fragment.list (raw.eval x))))
    (widths : ∀ (v : V) (b : Bool), value (fun j => x (col (site v,b,j))) = if b then (prior v).size else (prior v).work)
    (fit : ∀ v : V, (prior v).size + size v < 2^w) (one : 1 < 2^w)

include owned cover unique widths fit one in
/-- Every emitted byte and relocation tag agrees with the true site's canonical
sewing intervals, although the authentic input may list pieces in any order. -/
theorem tape_section : (schema n w).Section ((tape code raw col).eval x) key
    (fun v => (intervals (source v)).map (SewnField.Interval.record (prior v))) := by
  let g := sourceFrame code raw col
  let y := g.eval x
  let old := fun v => (prior v).incoming
  have oldRoom (v) : old v < 2^w := by
    have h := fit v
    change (prior v).work+old v+size v < 2^w at h
    omega
  have newRoom (v) : size v < 2^w := (Nat.le_add_left _ _).trans_lt (fit v)
  have rawFit := Fragment.raw_fits key old size source owned cover oldRoom newRoom
  have merged := source_fragment code raw col x
  have ev : (tape code raw col).eval x = (frame n w).eval y := funext fun z => Frame.subst_eval _ _ _ z
  rw [ev]
  apply frame_section y key prior size source _ _ _ fit one
  · intro i live
    change Fragment.active ((sourceFrame code raw col).eval x ∘ Sum.inl) i = true at live
    rw [merged] at live
    change ∃ v, (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v
    rw [merged]
    exact (Fragment.maximal_active_owner_fits key old size source (raw.eval x) owned cover oldRoom newRoom i live).1
  · intro v
    change Fragment.siteRuns (key v) (Fragment.list ((sourceFrame code raw col).eval x ∘ Sum.inl)) = _
    rw [merged]
    exact Fragment.maximal_siteRuns_of_cover _ (fun a ha _ => rawFit a ha) (key v) (source v) (cover v) (unique v)
  · intro i v owner b
    change (Fragment.parse ((sourceFrame code raw col).eval x ∘ Sum.inl) i).site = key v at owner
    rw [merged] at owner
    exact (source_base code raw col x i (site v) b owner).trans (widths v b)

variable {R B : Type*} [Fintype R] [Fintype B] (S : Schema R B) (hist : Frame σ (Pins R B w))

/-- Preserve the entire accumulated selected history and append the real sewing operands. -/
noncomputable def complete := appendFrame hist (tape code raw col)

include owned cover unique widths fit one in
/-- The jointly emitted public image agrees with the actual staged private programs. -/
theorem complete_image (before : S.Image (hist.eval x) key prior) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) key
      (fun v => stage (prior v) (size v) (intervals (source v))) := by
  have added := tape_section code raw col x site prior size source owned cover unique widths fit one
  have full := appendFrame_section S (schema n w) hist (tape code raw col) x key _ _ (before.toSection S) added
  exact full.image _ _ (fun v => (stage_rows ..).symm)

/-- The predecessor is computed once and its immutable fields are wired directly to the append. -/
theorem complete_size : (complete code raw col hist).size = hist.size + (tape code raw col).size :=
  appendFrame_size _ _

private theorem cast_cover {a b next : ℕ} (h : a=b) (read : Fin b → Option (Fin next)) (runs : List SewnField.Interval)
    (cov : SewnField.Covers runs read) : SewnField.Covers runs (fun k : Fin a => read (Fin.cast h k)) := by subst b; exact cov

private theorem cast_unique {a b : ℕ} (h : a=b) (runs : List SewnField.Interval)
    (u : Fragment.UniqueCover b runs) : Fragment.UniqueCover a runs := h.symm ▸ u

section Directory
variable {D : ℕ} {A P U Free Cable : Type} [Fintype A] [Fintype P] [Fintype U] [Fintype Cable]
    {oldWidth : A → ℕ} (N : Network D A oldWidth) (lane : P ↪ Σ a, Fin (oldWidth a))
    {cw : Cable → ℕ} (bundle : Bundle (FineView.layout N lane) Free Cable cw)
    (gw : U → ℕ) (freeLane : Free ↪ Σ u, Fin (gw u)) (owner : U → N.Site)
    (aligned : ∀ f, owner (freeLane f).1 = bundle.layout.attach f)
    {ne np : ℕ} (edge : (N.Edge ⊕ Cable) ↪ Fin ne) (port : U ↪ Fin np)
    {K : Type*} [Field K] {T : N.Tables K} (dir : FieldSiteDirectory N T) (loc : ∀ v, (dir.site v).Local)
    (names : N.Site ↪ Fin s)

local notation "sewn" => Network.packExternal bundle.layout gw owner
local notation "realKey" => (names.trans code).trans Fin.valEmbedding
local notation "readLane" => sewnRead N lane bundle gw freeLane owner aligned dir.edgeID dir.portID edge port
local notation "finalDir" => sewnDirectory N lane bundle gw freeLane owner aligned edge port dir loc

/-- The actual finite or signed field directory at the sewn terminal has the physically
emitted immutable row image, with the exact predecessor and successor incidence orderings. -/
theorem directory_image (before : S.Image (hist.eval x) realKey dir.site)
    (owns : ∀ a ∈ xs, ∃ v : N.Site, a.site=realKey v)
    (covers : ∀ v : N.Site, SewnField.Covers (Fragment.siteRuns (realKey v) xs) (readLane v))
    (once : ∀ v : N.Site, Fragment.UniqueCover (incoming N v) (Fragment.siteRuns (realKey v) xs))
    (reads : ∀ v b, value (fun j => x (col (names v,b,j))) = if b then (dir.site v).size else (dir.site v).work)
    (fits : ∀ v, (dir.site v).size + incoming sewn v < 2^w) (one : 1 < 2^w) :
    (S.append (schema n w)).Image ((complete code raw col hist).eval x) realKey (finalDir).site :=
  complete_image code raw col x names dir.site (incoming sewn)
    (programRead N lane bundle gw freeLane owner aligned edge port dir) owns
    (fun v => cast_cover (dir.incoming v) (readLane v) _ (covers v))
    (fun v => cast_unique (dir.incoming v) _ (once v)) reads fits one S hist before

end Directory

end Packing.Inherited.FrozenTape.Sewn

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalSewnGrid

/-! # The scalar contraction on the actually sewn enriched terminal history

The stored partner-field intervals are real cables of each terminal.
The only supplied lanes of the final tensor are the literal and pin fields.
This sums the original exterior variables exactly once and then opens all
ordinary cube packet and private work indices on that sewn network.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch FiniteDiagonal
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (volume : ℕ)
    (installed : bottom.val.pack.layout = (FinitePrewire.fieldGrid G axes gridDepth order position volume).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

/-- Literal, pin, and shared exterior bits supplied to every bottom-grid
lane of the flattened pack, before connecting the original exterior intervals. -/
noncomputable def fieldGridInputs (pin : Fin pins → Bool) (ext : Exterior R r link → Bool) :=
  FineView.extend (GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count) (fun p _ => Prewire.publicBits G p.1 pin ext p.2)

/-- The scalar table at an actual terminal with all original exterior
intervals made into internal cables and the free leaves grouped at their
retained physical grid hosts. -/
noncomputable def sewnFieldTable (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).Tables K :=
  let H := packHistory bottom M.epoch T
  let N := flattenPack T (H.term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  hosts.bundle.layout.externalTables (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables (FineView.tables N.layout lane N.table))

/-- One true sewn terminal accounts for all original physical exterior wires
on its actual flattened pack, on the delivered original literal fields. -/
theorem sewnField_value (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (q : (packHistory bottom M.epoch T).Index) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank =
      ∑ ext : Exterior R r link → Bool,
        (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).tensor
          (fieldGridInputs G axes gridDepth count pin ext) := by
  let hosts := fieldBlockHosts G axes gridDepth order position count M bottom volume installed q
  let room := GridHosts.gridRoom G (show 0 < GridHosts.tileCount axes gridDepth from Fintype.card_pos)
  let N := flattenPack T ((packHistory bottom M.epoch T).term q).val.pack
  let lane := GridHosts.groupedLane G (GridHosts.tileCount axes gridDepth) Fintype.card_pos
    ((fan S)^T) copies count
  let t₁ := FineView.tables N.layout lane N.table
  have read : Network.readExternal _ (freeLane hg room) bank = fun p _ => freeBits G pin p :=
    funext fun p => funext fun _ => delivered p
  have group := hosts.bundle.layout.value_packExternal (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
    GridHosts.inputBlockWidth r n axes gridDepth) (freeLane hg room) hosts.groupOwner
    (hosts.groupAligned hg room) (hosts.bundle.tables t₁) bank
  rw [read] at group
  refine (group.trans (physical_value G hosts t₁ pin)).trans ?_
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact FineView.value N.layout lane N.table _

/-- The actual adaptive machine's selected scalar tensors after exterior sewing
sum to the proposed prewired batch on every exterior assignment. -/
theorem sum_field_sewn (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth) (pin : Fin pins → Bool)
    (bank : Ports (fun _ : FreeBlock R (GridHosts.tileCount axes gridDepth) =>
      GridHosts.inputBlockWidth r n axes gridDepth))
    (delivered : ∀ p, let a := freeLane hg (GridHosts.gridRoom G Fintype.card_pos) p
      bank a.1 a.2 = freeBits G pin p) :
    (∑ ext : Exterior R r link → Bool,
      (parallelPacks (fun _ : Fin ((fan S)^T) => bottom.val.pack)).tensor
        (fieldGridInputs G axes gridDepth count pin ext)) =
    ∑ q : (packHistory bottom M.epoch T).Index,
      (fieldSewnLayout G axes gridDepth order position count M bottom volume installed q).value
        (sewnFieldTable G axes gridDepth order position count M bottom volume installed hg q) bank := by
  simp_rw [sewnField_value G axes gridDepth order position count M bottom volume installed hg _ pin bank delivered]
  rw [Finset.sum_comm]
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro ext _
  exact M.repeated_tensor bottom T le_rfl (fieldGridInputs G axes gridDepth count pin ext)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomWiredSite

/-! # The real weighted query seed's pass condition on the padded work slab

This joins the sparse original box interpreter to the prewired verifier's
tagged seed tables. The chosen internal fine wires are the free variables.
Every padding, cable and use slot satisfies the complete reconstruction
equations. The named uses in the physical bit stream are the ones decoded
by the original source sidecar.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2000000

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse CellAddresses BottomGridBank BottomReports Inherited GridBoxes
open GridPlacement Cover TeamContraction ParseBatch ParseBatchVerifier Prewire
open VPVNP VPVNP.ParseGrammar Diagonal.CellEntries Diagonal.ExternalSew
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)

local notation "Tile₀" => (Fin q → Deck (depth+2))
local notation "cardV" => GridHosts.tileCount q depth
local notation "net₀" => W.routedFine position
local notation "owner₀" => GridPlacement.cell position W.route
local notation "packing₀" => routedPacking position W.route (fun _ => le_rfl)
local notation "liveLane" => GridHosts.wiredLane G cardV Fintype.card_pos
local notation "width₀" => (fun _ : Fin cardV => GridHosts.inputBlockWidth r n q depth)
local notation "cap₀" => seedSiteCapacity n r q depth
local notation "h₀" => seedChannelWidth n r q depth
local notation "rule₀" => W.routedRules position (sidecarReport code)
local notation "pack₀" => W.seedGrouped position
local notation "at₀" => W.seedLane_aligned position

/-- Equality used in the true conditioned prewire tables at each public tile. -/
noncomputable local instance checkedSeedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- The actual fine guesses, grouped incidence bits and weighted slots of the
prewired verifier at this cell, with the certified common public capacities. -/
noncomputable def seedSlab : Slab :=
  BottomGridBank.slab (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a) (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a))
    net₀ owner₀ position width₀ order siteID edgeID portID c (fun u => W.routedRules position (sidecarReport code) u.val)
    (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)

local notation "s₀" => W.seedSlab position code siteID edgeID portID c
local notation "fs" => W.nativeFactors position code siteID edgeID portID c
local notation "pr" => W.seedBorn position code siteID edgeID portID channels groups c
local notation "index₀" => publicIndex net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
local notation "slice₀" => copyInput (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "wire₀" => channelRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order channels groups c
local notation "port₀" => argumentRead (H := h₀) (src := fun a : Tile₀ × Direction q => Prod.fst a)
  (dst := fun a => Prod.fst a*step q (depth+2) (Prod.snd a)) net₀ owner₀ position width₀ order liveLane at₀ channels groups c

/-- In the native supplemented box every non-free lane is forced and every copy
has a nonzero tagged seed entry at its true fine assignment. Conversely these
conditions make all original private and public checks pass. -/
theorem seed_checked_iff {Gadget : Type} (copies cursor : ℕ) (bank : ℕ → Bool) (boxes : List (List Factor))
    (z : Fin copies → W.Hidden position) :
    let input := slice₀ copies (s₀).stride bank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let uses := fun i => trueReports rule₀ owner₀ position (z i) packing₀ c (wires i) (args i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => bank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => bank (cursor+k.val*copies+i.val))
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), bank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (∀ i : Fin copies, NamedAt bank (uses i) copies i.val cursor (sidecar (s₀).orig fs)) →
    (((pr copies).observe bank).isSome = true ∧
      (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes bank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro input wires args uses forced guess names
  have ok := complete_acceptance net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID
    channels groups c (fun v => W.routedRules position (sidecarReport code) v.val) copies (3*cap₀) cap₀ cursor
    (W.seed_stride_le position c) (W.seed_sites_le position c) bank boxes uses names
  apply ok.trans
  apply and_congr_right
  intro hforced
  have physical (i : Fin copies) : ∀ k : Fin (GridBoxes.stride net₀ owner₀ c),
      bank (i.val*(s₀).stride+k.val) = physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
    prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) bank (i.val*(s₀).stride) (guess i) (hforced i).1
  have guardRead (i : Fin copies) (v : {w : (W.routedFine position).Site // owner₀ w = c}) :
      (rule₀ v.val).passes (fun l => bank (i.val*(s₀).stride+(GridBoxes.lane net₀ owner₀ c edgeID portID v l).val)) (uses i) =
        cellRead owner₀ position (z i) packing₀ (guard rule₀ (uses i)) c v (wires i) (args i) :=
    named_guard_read net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      rule₀ (uses i) v (input i) (z i) bank (i.val*(s₀).stride) (physical i)
  have alive (i : Fin copies) := W.seed_alive_trueReports (Gadget := Gadget) position (sidecarReport code)
    (sidecarReport_injective code) (z i) c (wires i) (args i)
  constructor
  · rintro ⟨pad,guards⟩ i
    exact (alive i).mpr ⟨pad i,fun v => (guardRead i v).symm.trans (guards i v)⟩
  · intro h
    exact ⟨fun i => ((alive i).mp (h i)).1,fun i v => (guardRead i v).trans (((alive i).mp (h i)).2 v)⟩

open DiagonalTallyCellReports

/-- The true native report tape closes the named-report premise. The birth
view reads its own incidence suffix, while the retained private prefix and
the final count-following report suffix are read at their physical addresses. -/
theorem seed_physical_iff {Gadget : Type} (slot base copies cursor : ℕ)
    (birthBank physicalBank : ℕ → Bool) (boxes : List (List Factor))
    {l : ReportLayout} (out : ReportCell l) (before after : List ReportBundle)
    (z : Fin copies → W.Hidden position) :
    let realCursor := out.privateWires+out.supplied+l.gadgets*l.countWidth+(before.map ReportBundle.useCount).sum
    let bundle := W.seedUseBundle position code siteID edgeID portID channels groups c slot base copies physicalBank
    let input := slice₀ copies (s₀).stride birthBank
    let wires := fun i => wire₀ (input i)
    let args := fun i => port₀ (input i)
    let forced := ∀ i : Fin copies, (s₀).Checks (fun k => birthBank (i.val*(s₀).stride+k))
      (fun k => input i (index₀ k)) (input i) (fun k => birthBank (cursor+k.val*copies+i.val))
    out.bundles = before++bundle::after →
    (∀ k < out.bits.length, physicalBank (out.privateWires+out.supplied+k) = (out.bits[k]?).getD false) →
    (∀ (i : Fin copies) (k : Fin (s₀).stride), physicalBank (base+i.val*(s₀).stride+k.val) =
      birthBank (i.val*(s₀).stride+k.val)) →
    (∀ (i : Fin copies) (rank : Fin (count fs)), birthBank (cursor+rank.val*copies+i.val) =
      physicalBank (realCursor+rank.val*copies+i.val)) →
    (∀ (i : Fin copies) (k : Fin (s₀).guessed), birthBank (i.val*(s₀).stride+k.val) =
      ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k) →
    (((pr copies).observe birthBank).isSome = true ∧
      (∀ row ∈ reportRows base (s₀).orig cap₀ copies realCursor fs, row.Valid boxes physicalBank) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0) := by
  intro realCursor bundle input wires args forced sequence tape workAt use guess
  have rows := reportRows_rebase_iff birthBank physicalBank boxes base (s₀).orig cap₀ copies cursor
    realCursor fs (s₀).reportFits workAt use
  rw [← rows]
  have iffOf (checked : forced) : (((pr copies).observe birthBank).isSome = true ∧
        (∀ row ∈ reportRows 0 (s₀).orig cap₀ copies cursor fs, row.Valid boxes birthBank)) ↔
      forced ∧ ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (wires i) (args i) ≠ 0 := by
    apply W.seed_checked_iff (Gadget := Gadget) position code siteID edgeID portID channels groups c copies cursor
      birthBank boxes z guess
    intro i
    have small : GridBoxes.stride net₀ owner₀ c ≤ (s₀).stride :=
      (W.seed_stride_le position c).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    have physical := prefix_physical net₀ owner₀ position packing₀ width₀ order liveLane at₀ edgeID portID channels groups c
      (input i) (z i) birthBank (i.val*(s₀).stride) (guess i) (checked i).1
    have aligned (k : Fin (GridBoxes.stride net₀ owner₀ c)) :
        physicalBank (base+i.val*(s₀).stride+k.val) =
          physicalBits owner₀ position (z i) packing₀ edgeID portID c (wires i) (args i) k :=
      (workAt i ⟨k.val,k.isLt.trans_le small⟩).trans (physical k)
    have names := W.seedUseBundle_namedAt position code siteID edgeID portID channels groups c slot base copies
      (z i) (wires i) (args i) physicalBank i aligned out before after sequence tape
    apply (namedAt_iff ..).mpr
    intro j
    exact (use i ⟨j.val,by simpa using j.isLt⟩).trans ((namedAt_iff ..).mp names j)
  constructor
  · intro hp
    have checked (i : Fin copies) := accepted_checks net₀ owner₀ position packing₀ width₀ order liveLane at₀
      siteID edgeID portID channels groups c (fun v => W.routedRules position (sidecarReport code) v.val)
      copies (3*cap₀) cap₀ cursor (W.seed_stride_le position c) (W.seed_sites_le position c) birthBank boxes i hp.1 hp.2
    exact (iffOf checked).mp hp
  · intro hp
    exact (iffOf hp.1).mpr hp

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedCoreChoices

/-! # The original physical weighted-choice bundle at each actual prewired seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes GridPlacement BottomGridBank BottomReports Inherited Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (channelID : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

/-- Equality on physical deck coordinates for the routed source and box headers. -/
noncomputable local instance seedCoreDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation3 "cap₀" => seedSiteCapacity n r q depth
local notation3 "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation3 "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation3 "pack₀" => routedPacking position W.route (fun _ => le_rfl)

/-- The actual native six-field header and original unstaged fine factors.
Its use choices are later read in the chronological native tape order. -/
noncomputable abbrev seedCoreBundle (slot base copies : ℕ) : BottomReports.Bundle :=
  ⟨W.seedUseHeader position c slot base copies,W.nativeFactors position code siteID edgeID portID c⟩

set_option maxHeartbeats 2000000 in
/-- The public birth record, complete private box including zero suffix, and
work/capacity metadata of the true prewired seed discharge the birth witness. -/
theorem seedCoreBundle_birth (slot base copies : ℕ) :
    (W.seedCoreBundle position code siteID edgeID portID c slot base copies).Birth
      (W.seedBorn position code siteID edgeID portID channelID groupID c copies) := by
  refine ⟨⟨wiring (W.routedFine position) (cell position W.route) position pack₀ width₀ order lane₀
    (W.seedLane_aligned position) edgeID portID channelID groupID c (3*cap₀),rfl⟩,?_,rfl,rfl,?_⟩
  · simp [seedBorn,BottomGridBank.born,Site.rows,seedUseHeader]
    exact Or.inl rfl
  · have hc := W.seedPositions_length position code siteID edgeID portID c
    rw [seedPositions,sidecarPositions,positions_length] at hc
    exact hc

/-- The canonical use block of this fixed prewire is exactly the list seen
by the native scanner of its full true stored box. -/
theorem seedCoreBundle_native (slot base copies : ℕ) (pre : List Bool) :
    List.ofFn ((W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice pre) =
    List.ofFn (W.seedUseBundle position code siteID edgeID portID channelID groupID c slot base copies (lookup pre)).uses :=
  (W.seedCoreBundle position code siteID edgeID portID c slot base copies).useChoice_native pre
    (W.seedStored position code siteID edgeID portID channelID groupID c)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewSeedBounds

/-!
# Exterior sewing with the true verifier birth metadata

The complete enriched history carries the initialized public or expanded
fields of the wired witness. Its physical exterior records are charged at
their actual final grid tiles.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch
open BorderVNP.Epoch.Round Packing.PhysicalEpochs
open scoped BigOperators Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u

variable {D m start T : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)


variable {grammarStates : ℕ} {parseRoot : Fin n} {parseState : Fin grammarStates}
    (witness : WiredWitness G parseRoot D axes gridDepth order parseState)
    (code : VPVNP.GrammarLabel (Fin n × Bool) (Fin grammarStates) n ↪ ℕ)
    {ns ne np qe qa : ℕ} (siteID : (witness.routedFine position).Site ↪ Fin ns)
    (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (Prewire.publicWidth G)) ↪ Fin np)
    (channelID : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe)
    (groupID : Fin (GridHosts.tileCount axes gridDepth) ↪ Fin qa)
    (dB : ℕ)
    (coord : (Fin axes → Deck (gridDepth+2)) ≃ (Epoch.Cube D → Deck (depth S start 0+1)))
    (origins : ∀ v, reduceMove (depth S start 0) (bottom.val.route.origin v) =
      coord (cast (congrArg Network.Site installed) v))

local notation "seedData" => witness.installedSeedFields position code siteID edgeID portID channelID groupID copies dB installed
local notation "degree₀" => Fintype.card (Direction axes)
local notation "expanded₀" => baseMass degree₀ (seedBoxCapacity n r axes gridDepth degree₀)
  (seedChannelWidth n r axes gridDepth) copies dB

include origins in
set_option maxHeartbeats 1600000 in
/-- Exact bounds for every reachable enriched output histogram after adding
all physical exterior wires. Both modes track fields of the same real
birth boxes and of the same chosen sequence of shortening terms. -/
theorem enrichedSewn_seedBounds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link) (i : (packHistory bottom M.epoch T).Index)
    (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ∧
      load true ≤ 7*(S.recordFactor^T*expanded₀) := by
  intro state records cost
  obtain ⟨hpub,hex⟩ := witness.installedSeed_cap position code siteID edgeID portID channelID groupID copies dB
    installed bottom.val.route coord origins
  let original := Fin (GridHosts.tileCount axes gridDepth)
  let localCap (ex : Bool) (B : ℕ) (f : Fintype original) :=
    @SiteCap D K original (Epoch.Cube D) f _ _ _ _ bottom.val.pack bottom.val.route (seedData ex) ex B
  have transfer (ex : Bool) (B : ℕ) (h : localCap ex B (Fin.fintype _)) :
      localCap ex B (portFintype (P := original) (k := fan S) (b := 0)) :=
    (congrArg (localCap ex B) (Subsingleton.elim _ _)).mpr h
  exact ⟨enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData false) false
    (seedPublicBase degree₀) (transfer _ _ hpub) hg small i tile,
    enrichedSewn_historyRecords G axes gridDepth order position count M bottom installed (seedData true) true
      expanded₀ (transfer _ _ hex) hg small i tile⟩

include origins in
/-- The integral per-cell thresholds of Proposition 7.2 on this very same
sewn pack. The two numerical premises are supplied simultaneously by
`DeckGrid.eventually_seed_actual_caps` at the schedule's selected depth. -/
theorem enrichedSewn_seedThresholds (hg : 0 < GridHosts.inputBlockWidth r n axes gridDepth)
    (small : GridHosts.inputBlockWidth r n axes gridDepth ≤ link)
    (sparse : 5*copies*(S.recordFactor^T*seedPublicBase degree₀) ≤ TeamScales.width n (1/100))
    (expanded : 7*(S.recordFactor^T*expanded₀) ≤ TeamScales.width n (1/5))
    (i : (packHistory bottom M.epoch T).Index) (tile : Epoch.Cube D → Deck (depth S start T+1)) :
    let state := ((packHistory bottom M.epoch T).term i).val
    let records := fun ex => M.historyFields bottom (seedData ex) T i
    let load :=  fun ex => localRecords (enrichedSewnLayout G axes gridDepth order position count M bottom installed i)
      ex (records ex).prior (records ex).payload (fun v => reduceMove (depth S start T) (state.route.origin v) = tile)
    load false ≤ TeamScales.width n (1/100) ∧ load true ≤ TeamScales.width n (1/5) := by
  intro state records cost
  obtain ⟨hp,hm⟩ := enrichedSewn_seedBounds G axes gridDepth order position count M bottom installed witness
    code siteID edgeID portID channelID groupID dB coord origins hg small i tile
  exact ⟨hp.trans sparse,hm.trans expanded⟩

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionReverse

/-! # The prescribed value of every shared or data hop on a returning route -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0183 (hop_relay)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (index_covered)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0377 (receivedWord_at)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem hop_ext {N : ℕ} {three : 2 < N} {width : Fin N → Fin N → ℕ}
    {u v : Fin N} {p p' : Hop three width u v} (peer : p.1 = p'.1) (ordinal : p.2.val = p'.2.val) :
    p = p' := by
  obtain ⟨z,k,hk⟩ := p
  obtain ⟨z',k',hk'⟩ := p'
  change z = z' at peer
  change k = k' at ordinal
  subst z'; subst k'; rfl

/-- The outgoing hop of any strict row contains the digit of that same row's
reconstructed ordered bank. No agreement with a preassigned expansion is assumed. -/
theorem SharedWriters.remote_shared_hop (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (sym : Symbols q)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (j : ℕ) (inside : j < (f.row (sharedIndex g sym)).width)
    (first : (f.row (sharedIndex g sym)).first = u.val) (second : (f.row (sharedIndex g sym)).second = p.1.val)
    (ord : p.2.val = f.table.ordinal f.row (sharedIndex g sym)+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) (sharedIndex g sym) j := by
  obtain ⟨z,k,hk⟩ := p
  let hop : Hop L.three L.width u v := ⟨z,⟨k,hk⟩⟩
  obtain ⟨diff,hv⟩ := hop_relay hop
  change u ≠ z at diff
  change Routing.relay L.three diff k = v at hv
  clear hop
  subst v
  change k = f.table.ordinal f.row (sharedIndex g sym)+j at ord
  subst k
  let y := sym.val.2
  have bg : y.val < g.groups := frame.groups ▸ y.isLt
  obtain ⟨p',peer,ordinal,digit⟩ := writer.remote_digit u z diff sym.property bg first second inside
  have he : p' = ⟨z,⟨f.table.ordinal f.row (sharedIndex g sym)+j,hk⟩⟩ := hop_ext peer ordinal
  rw [he] at digit
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view sym.val.1 y)
    (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view sym.val.1 y+j)).val=1)) ueq.symm).trans read.symm)

/-- The same reconstructed digit occurs on either leg of an arbitrary shared
table bit, including every position of the compact triangular suffix. -/
theorem SharedWriters.shared_pair_value (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) {u v : Fin (R+1)} (p : Hop L.three L.width u v)
    (i : Fin f.table.count) (shared : g.dataCount ≤ i.val) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p = assignedShared g (f.receivedRows g group) i j := by
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ i.isLt)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  have idx : i.val = sharedIndex g sym := index
  rw [idx] at inside ends ord ⊢
  rcases ends with ⟨first,second⟩ | ⟨first,second⟩
  · exact writer.remote_shared_hop frame sym p j inside first second ord
  · exact (((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p)).trans
      (writer.remote_shared_hop frame sym (otherHop L.three L.width p) j inside first second ord)

variable {ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)

/-- For every actually scheduled nonlocal bit, the returned exterior gives
exactly the recovered shared bit or the literal/substitution forced by its data
record. The value is the one used by the forward transmission constructor. -/
theorem SharedWriters.returned_record_value {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    {u v : Fin (R+1)} (p : Hop L.three L.width u v) (i : Fin f.table.count) (j : ℕ) (inside : j < (f.row i).width)
    (ends : (f.row i).first = u.val ∧ (f.row i).second = p.1.val ∨
      (f.row i).first = p.1.val ∧ (f.row i).second = u.val)
    (ord : p.2.val = f.table.ordinal f.row i+j) :
    (L.exteriorEquiv ext).hop u v p =
      G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val) i j := by
  by_cases data : i.val < (D.directory pp lp).length
  · let k : Fin (D.directory pp lp).length := ⟨i.val,data⟩
    obtain ⟨_,_,_,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) i.isLt
    rw [← f.ranges u] at width
    have fit : j < (D.directory pp lp)[k.val].width :=
      inside.trans_eq (width.symm.trans ((f.placed u).columns.width k))
    rw [Wiring.assignedRows,dite_eq_left data]
    exact f.data_pair_value guess sub p k ⟨j,fit⟩ ends ord
  · rw [Wiring.assignedRows,dite_eq_right data]
    exact writer.shared_pair_value frame p i (dataCount ▸ Nat.le_of_not_gt data) j inside ends ord

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionLocalTape

/-! # Reconstructing the entire actual local transmission tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0224 (index_covered)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0377 (receivedWord_at)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

private theorem sharedHere_fields {r : Range w} {self : Word w} (mode : r.selected self = some (some .sharedHere)) :
    r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  by_cases tag : r.kind = 0 <;> by_cases data : r.kind = 1 <;>
    by_cases left : self = r.teamA <;> by_cases same : r.teamA = r.teamB <;> by_cases right : self = r.teamB <;>
    simp_all [Range.selected,Range.bank,decision,Decision.role]

/-- All actual local transmission choices are exactly the co-owned slots of
the returned row words. Neither a remote bit nor any literal or substituted
data bit can insert an additional chronological guess. -/
theorem SharedWriters.recovered_local_tape (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) (dataCount : (D.directory pp lp).length = g.dataCount)
    (u : Fin (R+1)) :
    (H u).history.val.1.flatMap TeamRAM.Event.choices =
      tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  have round : tableChoiceBits (H u).rows (H u).team (H u).bits (H u).count = List.ofFn (H u).word.val :=
    tableChoiceBits_decodeChoices (H u).rows (H u).team (List.ofFn (H u).word.val) (by simp)
  apply ((H u).stream.trans round.symm).trans
  apply (tableChoiceBits_eq_iff_slot_eq ..).mpr
  intro i hi mode j hj
  obtain ⟨tag,self,same⟩ := sharedHere_fields mode
  have shared : g.dataCount ≤ i := by
    by_contra! data
    have one := (f.placed u).columns.kind ⟨i,dataCount.symm ▸ data⟩
    have eq := congrArg Fin.val (one.symm.trans tag)
    simp only [Fin.val_one',Fin.val_zero,Nat.mod_eq_of_lt (Nat.one_lt_pow f.word.ne' (by decide : 1<2))] at eq
    omega
  have reach : i < f.table.count := (f.fullCount u) ▸ hi
  obtain ⟨y,hy,x,hxy,index⟩ := index_covered g shared (writer.count ▸ reach)
  let sym : Symbols q := ⟨(⟨x,frame.groups ▸ hxy.trans hy⟩,⟨y,frame.groups ▸ hy⟩),hxy⟩
  obtain ⟨_,ha,hb,width,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) reach
  rw [← f.ranges u] at ha hb width
  have first : (f.row i).first = u.val := ha.symm.trans ((congrArg Fin.val self).symm.trans (f.bank u).team)
  have second : (f.row i).second = u.val := hb.symm.trans ((congrArg Fin.val same).symm.trans (ha.trans first))
  have inside : j < (f.row i).width := hj.trans_eq width
  have idx : i = sharedIndex g sym := index
  rw [idx] at first second inside ⊢
  have digit := writer.local_digit u hxy hy first second inside
  have ueq : group sym.val.1 = u := Fin.ext ((writer.declaredRows frame sym).1.symm.trans first)
  have len : j < (f.receivedRows g group sym).length := by
    simpa only [ReturnedDelivery.receivedRows,receivedWord_length,sharedIndex] using inside
  rw [assignedShared_at _ _ _ _ len]
  have read := receivedWord_at (H (group sym.val.1)).history.val.2.2 (g.view x y) (f.row (sharedIndex g sym)).width j len
  exact digit.symm.trans ((congrArg (fun t => decide (((H t).history.val.2.2 (g.view x y+j)).val=1)) ueq.symm).trans read.symm)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
