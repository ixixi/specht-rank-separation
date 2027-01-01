module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0324
public import OAI.Computability.BorderVNP.PlaneProof.S0344
public import OAI.Computability.BorderVNP.PlaneProof.S0386
public import OAI.Computability.BorderVNP.PlaneProof.S0232
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0388
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0384
public import OAI.Computability.BorderVNP.PlaneProof.S0095
public import OAI.Computability.BorderVNP.PlaneProof.S0360
public import OAI.Computability.BorderVNP.PlaneProof.S0340
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0379

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteSewnTileSourcePartition

/-! # The exact old-input partition of every grouped physical exterior-sewn host -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.SewnField.Grid

open Crossing Inherited TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.GridHosts
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0324 (disjoint_run)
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

/-- The affine descriptors of one retained tile in one original copy, with the actual
post-sewing source pointer for its free, linked, or clamped lanes. -/
noncomputable def copyRoster (small : g ≤ link) (a : Attached N v) (i : Fin copies) : List Interval :=
  (TileRuns.runs (r:=r) (w:=literalWidth) ((tm).symm (a.val.1,i)) a.val.2.val hg small).map (piece₀ a i)

local notation "copyList" => copyRoster G hV count N h hg oldEdge oldPort edge port v

/-- Distinct physical source kinds inside a single copy never claim the same old lane. -/
theorem copyRoster_separate (small : g ≤ link) (a : Attached N v) (i : Fin copies) :
    (copyList small a i).Pairwise Interval.Separate := by
  let u := (tm).symm (a.val.1,i)
  let tile := a.val.2
  apply List.pairwise_map.mpr
  have nodup := (TileRuns.runs_nodup_kind (r:=r) (w:=literalWidth) u tile.val hg small).of_map TileRuns.Run.kind
  apply nodup.imp_of_mem
  intro a b ha hb ne k ka kb
  change a.first ≤ k ∧ k < a.first+a.width at ka
  change b.first ≤ k ∧ k < b.first+b.width at kb
  have sep := disjoint_run u tile hg small ha hb ne (by omega) (by omega)
  omega

/-- The complete per-site raw roster before suppression of zero-width reservations. Each
old cable appears once at this host, and each attached original tile contributes its
true per-copy descriptors with their old and new physical ordinals. -/
noncomputable def siteRoster (small : g ≤ link) : List Interval :=
  (Finset.univ.toList.map (wireInterval N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v)) ++
    (Finset.univ.toList.flatMap fun a : Attached N v =>
      (copyIntervals copies g (copyList small a)).map (atOffset (portStart N oldEdge oldPort v a)))

local notation "roster" => siteRoster G hV count N h hg oldEdge oldPort edge port v

/-- The old incidence offsets of this site's entire physical descriptor roster give a
complete source map, and no two physical occurrences use the same old lane. -/
theorem siteRoster_partition (small : g ≤ link) :
    Covers (roster small) read₀ ∧ (roster small).Pairwise Interval.Separate := by
  let chunks (a : Attached N v) := copyIntervals copies g (copyList small a)
  have localCover (a : Attached N v) (i : Fin copies) := tile_cover G hV count N h hg oldEdge oldPort edge port v a i small
  have words (a : Attached N v) : Covers (chunks a) (fun k : Fin (copies*g) => read₀ (ord (.inr ⟨a,k⟩))) :=
    copies_cover _ (copyList small a) (localCover a)
  refine ⟨covers_port_words N groupLane h.bundle (fun _ : FreeBlock R V => g) free owner (h.groupAligned hg room)
    oldEdge oldPort edge port v chunks words,?_⟩
  apply port_words_separate N groupLane h.bundle (fun _ : FreeBlock R V => g) owner oldEdge oldPort edge port v chunks
    (fun a => (words a).oldFit)
  intro a
  exact copyIntervals_separate _ (fun i => (localCover a i).oldFit)
    (fun i => copyRoster_separate G hV count N h hg oldEdge oldPort edge port v small a i)

end Packing.SewnField.Grid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenBundleShape

/-! # Six scalar sort fields for an original verifier slab -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing Cover Packing BottomReports Inherited CellSparse Diagonal.ExternalSew
open ParseBatch ParseBatchVerifier Prewire TeamContraction VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})

/-- Static copy count, padded fine width, incoming width and reserved report
lanes used by the source site's concrete six-word header emitter. -/
noncomputable def seedBundleShape (c : Fin q → Deck (depth+2)) (copies : ℕ) : BundleSort.Shape :=
  ⟨copies,3*seedSiteCapacity n r q depth,incoming (W.seedGrouped position) c,seedSiteCapacity n r q depth⟩

/-- The source shape produces the same six words as the actual typed report. -/
theorem seedBundleShape_header (c : Fin q → Deck (depth+2)) (slots base copies : ℕ) :
    (W.seedBundleShape position c copies).header slots base = W.seedUseHeader position c slots base copies := rfl

/-- The physical sort's dimensions come from exactly the same one-copy
private slab whose individual fine and reported bits the runtime interprets. -/
theorem seedBundleShape_slab (c : Fin q → Deck (depth+2)) (copies : ℕ)
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {s m p : ℕ}
    (sid : (W.routedFine position).Site ↪ Fin s) (eid : (W.routedFine position).Edge ↪ Fin m)
    (pid : Fin r × Fin (publicWidth G) ↪ Fin p) :
    let layout := W.seedBundleShape position c copies
    let slab := W.seedSlab position code sid eid pid c
    layout.copies=copies ∧ layout.fine=slab.capFine ∧ layout.incoming=slab.incoming ∧
      layout.cap=slab.capReport ∧ bottomStride (layout.fine+layout.incoming) layout.cap=slab.stride := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

/-- Actual total header stride for a single copy fits the padded source-site
capacity including the private box and copied cable spans. -/
theorem seedBundleShape_stride (c : Fin q → Deck (depth+2)) (copies : ℕ) :
    let sh := W.seedBundleShape position c copies
    bottomStride (sh.fine+sh.incoming) sh.cap ≤ seedBoxCapacity n r q depth (Fintype.card (Direction q)) :=
  (Nat.le_add_left _ _).trans (W.seedBorn_room position c)

/-- Row-major source of one bundle per original tile in every public leaf. -/
noncomputable def frozenBundleShapes (leaves copies : ℕ)
    (j : Fin (leaves*GridHosts.tileCount q depth)) : BundleSort.Shape :=
  W.seedBundleShape position (order (finProdFinEquiv.symm j).2) copies

/-- The scanner's original report header, including its offset and absolute
description pointer, is produced at the original row-major address. -/
theorem frozenBundleShapes_header (leaves copies : ℕ) (j : Fin (leaves*GridHosts.tileCount q depth)) (slot base : ℕ) :
    (W.frozenBundleShapes position leaves copies j).header slot base =
      W.seedUseHeader position (order (finProdFinEquiv.symm j).2) slot base copies := rfl

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionRecovery

/-! # Recovering the whole exterior and every local route tape

The returned data and shared words identify every physical hop, including
the opposite leg through its native relay. The startup header copies and
routing padding checks account for every other bit of every exterior block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {dst ib hb sb : Fin (R+1) → ℕ}
local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {a q blocks K h : ℕ}
variable {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- Every exterior hop, with arbitrary block, orientation and ordinal, is the
bit of the appropriate recovered shared row or its genuine data source. -/
theorem SharedWriters.returned_hops {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL}
    (writer : SharedWriters f g src) (frame : SymbolFrame g (src anchor) blocks K h decl group)
    (dataCount : (D.directory pp lp).length = g.dataCount) (guess : Fin (R+1) → ℕ → Bool)
    (sub : ∀ u, Pins.SubstitutionAt (PL u) (guess u) (H u).initial)
    (u v : Fin (R+1)) (p : Hop L.three L.width u v) :
    let value := G.assignedRows guess D pp lp (fun k : Fin f.table.count => assignedShared g (f.receivedRows g group) k.val)
    (L.exteriorEquiv ext).hop u v p = f.table.recordPayload f.row value (min u p.1) (max u p.1) p.2.val := by
  intro value
  obtain ⟨i,j,inside,ord,ends,code⟩ := f.table.hop_record f.row f.rowsFit f.teams f.widths value p
  exact (writer.returned_record_value frame dataCount guess sub p i j inside ends ord.symm).trans code.symm

/-- The genuine state at the start of the common header copies, and the actual
copy returns. This stage executes before the scheduler is populated. -/
structure ReturnedHeaders (G : Wiring R r t d link inner n Edge) (pin : Fin d → Bool)
    (ext : Exterior R r link → Bool) (L : WireLayout (R+1) r link) (w : ℕ) where
  /-- Base of the prepared substitution array at startup. -/
  ibase : Fin (R+1) → ℕ
  /-- Base of the installed signed header fields. -/
  hbase : Fin (R+1) → ℕ
  /-- Base of the packed reference input. -/
  starbase : Fin (R+1) → ℕ
  /-- Destination of the physical common-header copy. -/
  dest : Fin (R+1) → ℕ
  /-- Actual argument bank passed to each native header reader. -/
  args : Fin (R+1) → Arg → Word w
  /-- Team opcode macros available to the executing machine. -/
  macros : Fin (R+1) → TeamOpcode.Macros w 8
  /-- Registers on entry to the native header-copy routine. -/
  regs : Fin (R+1) → Bank w
  /-- RAM immediately before the native copy. -/
  input : Fin (R+1) → Memory w
  physical : ∀ u, (G.processorFields u pin ext (ibase u) (hbase u) (starbase u)).ContainsInput (input u)
  resident : ∀ u, (G.transferFrame u L.header (dest u)).At (readings (args u)) (readings (input u))
  room : ∀ u, (G.transferFrame u L.header (dest u)).Fits w (args u 0).val
  /-- The actual returning event trace and final registers and RAM. -/
  returned : ∀ u, Returns readBroadcast (args u) (macros u) (regs u) (input u)

variable {tab : TableLayout} {row : ℕ → TableRow} {pub : Fin (R+1) → Arg → Word w}
variable {before : Fin (R+1) → Memory w} {guess : Fin (R+1) → ℕ → Bool}

/-- From any actual family of returning native routes and header checks,
recover the unique exterior assigned to its shared words and forced deliveries.
The statement also recovers every full chronological local transmission tape
and the actual common header in every startup destination bank. -/
theorem SharedRoutePrepared.recover
    (input : SharedRoutePrepared G pin ext L D pp lp owner origin stride tab row pub before dst ib hb sb guess)
    (header : ReturnedHeaders G pin ext L w) (fixed : Block (R+1))
    (mac : Fin (R+1) → TeamOpcode.Macros w 8) (regs : Fin (R+1) → Bank w)
    (z : ∀ u, Returns route (pub u) (mac u) (regs u) (before u))
    (emitted : ∀ u, g.Emitted (src u) (readings (before u))) (fitted : ∀ u, g.Fits w (src u))
    (records : tab.records = g.records) (count : tab.count = g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length = g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : SymbolFrame g (src anchor) blocks K h decl group) :
    ∃ (H : Fin (R+1) → TeamHistory w) (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H PL),
      f.table = tab ∧ f.row = row ∧ SharedWriters f g src ∧
      ext = JointHeader.exterior L (JointHeader.observed L ext fixed) (JointHeader.observed_length ..)
        (f.table.recordPayload f.row (G.assignedRows guess D pp lp
          (fun k => assignedShared g (f.receivedRows g group) k.val))) ∧
      ∀ u, (H u).history.val.2 = (z u).val.2 ∧
        JointHeader.FlatAt (header.returned u).val.2.2 (header.dest u) (JointHeader.observed L ext fixed) ∧
        (z u).val.1.flatMap TeamRAM.Event.choices =
          tableChoiceBits (H u).rows (H u).team (assignedShared g (f.receivedRows g group)) (H u).count := by
  obtain ⟨H,f,ft,fr,fb,real⟩ := exists_delivery_of_routes tab row pub mac regs before _ z input.allocated input.ordered
    input.rowFit input.teams input.widths input.base input.fields input.records dst ib hb sb input.frame input.fit
    input.capacity input.physical input.inputBefore input.written
  let writer : SharedWriters f g src := ⟨fun u => fb ▸ emitted u,fitted,ft ▸ records,ft ▸ count,room⟩
  have sub (u : Fin (R+1)) : Pins.SubstitutionAt (PL u) (guess u) (H u).initial := by
    intro j hj
    have image := (real u).2.2.1
    change j < (G.pinLayout u (ib u) (hb u) (sb u)).count at hj
    have bound := input.subBefore u
    have eq := image.before_records input.ordered (by omega : ib u+j < tab.records)
    exact (Fin.ext eq).trans (input.substituted u j hj)
  let A u := TransferBank.ofScheduled (pub u) u (ib u) (hb u) (sb u) (dst u) input.teams input.widths
    (real u).2.2.1 input.allocated input.ordered (input.base u) (input.fields u) (input.frame u) (input.fit u)
    (input.capacity u) (input.physical u) (input.inputBefore u)
  have padding : ∀ k, (L.exteriorEquiv ext).padding k = false := by
    apply (transfer_padding_iff f.word A).mp
    intro u v diff
    have zero := (real u).2.2.2.2.2.2.2.1 v (fun eq => diff (Fin.ext eq.symm))
    change (G.transferFrame u L.header (dst u)).ZeroFrom (readings (H u).initial)
      ((G.transferFrame u L.header (dst u)).usedPrefix (input.fit u) L.width v) v
    rw [input.widths]
    exact zero
  obtain ⟨common,copied⟩ := JointHeader.observed_of_returns fixed header.ibase header.hbase header.starbase header.dest
    header.args header.macros header.regs header.input f.word header.physical header.resident header.room header.returned
  let pay := f.table.recordPayload (N := R+1) f.row (G.assignedRows guess D pp lp (fun k => assignedShared g (f.receivedRows g group) k.val))
  have check : Checks L.three L.width fixed (JointHeader.headerBits (JointHeader.observed L ext fixed)
      (JointHeader.observed_length ..)) (fun _ _ _ => false) pay (L.exteriorEquiv ext) :=
    ⟨common,(JointHeader.observed_bits ..).symm,fun u v p _ => writer.returned_hops frame dataCount guess sub u v p,
      fun u v p => ((f.relay v).relay_hop_iff f.word p).mp (f.checked u v p),padding⟩
  refine ⟨H,f,ft,fr,writer,(JointHeader.exterior_unique L fixed _ _ _ pay ext).mp check,?_⟩
  intro u
  exact ⟨(real u).1,copied u,(real u).2.1.symm.trans (writer.recovered_local_tape frame dataCount u)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterCoownedTape

/-! # The local transmission tape determined by the four public descriptor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0387 (sharedHere_fields)

/-- List the assigned bits of each shared row whose two endpoints are the current team,
in native row order and then in increasing offset order. -/
def coownedStream {N : ℕ} (tab : TableLayout) (row : ℕ → TableRow) (u : Fin N)
    (bits : ℕ → ℕ → Bool) : List Bool :=
  (List.range tab.count).flatMap fun i =>
    if (row i).kind=0 ∧ (row i).first=u.val ∧ (row i).second=u.val then
      List.ofFn (fun j : Fin (row i).width => bits i j.val)
    else []

private theorem sharedHere_iff {w : ℕ} (r : Range w) (self : Word w) :
    r.selected self = some (some .sharedHere) ↔ r.kind = 0 ∧ self = r.teamA ∧ r.teamA = r.teamB := by
  refine ⟨sharedHere_fields,?_⟩
  rintro ⟨tag,localTeam,same⟩
  simp [Range.selected,Range.bank,decision,Decision.role,tag,localTeam,same]

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}

/-- In any returned delivery, the complete local word for an assignment agrees with the
layout-defined stream. It depends only on the public record columns and the assigned bits. -/
theorem ReturnedDelivery.tableChoiceBits_eq_coownedStream
    (f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins)
    (u : Fin (R+1)) (bits : ℕ → ℕ → Bool) :
    tableChoiceBits (H u).rows (H u).team bits (H u).count = coownedStream f.table f.row u bits := by
  let take (i : ℕ) := if (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val then
      List.ofFn (fun j : Fin (f.row i).width => bits i j.val) else []
  have atRow (i : ℕ) (hi : i < f.table.count) : ((H u).rows i).choiceBits (H u).team (bits i) = take i := by
    obtain ⟨tag,first,second,len,_⟩ := tableRange_fields (f.image u) f.allocated (f.records u) hi
    rw [← f.ranges u] at tag first second len
    have here := (f.bank u).team
    have sel : ((H u).rows i).selected (H u).team = some (some .sharedHere) ↔
        (f.row i).kind = 0 ∧ (f.row i).first = u.val ∧ (f.row i).second = u.val := by
      rw [sharedHere_iff]
      simp only [Fin.ext_iff,Fin.val_zero,tag,here,first,second]
      omega
    by_cases localPair : (f.row i).kind=0 ∧ (f.row i).first=u.val ∧ (f.row i).second=u.val
    · simp only [Range.choiceBits,sel.mpr localPair,ite_true,take,localPair]
      exact congrArg (fun z => List.ofFn (fun j : Fin z => bits i j.val)) len
    · simp only [Range.choiceBits,sel.not.mpr localPair,ite_false,take,localPair]
  have earlier (k : ℕ) (hk : k ≤ f.table.count) :
      tableChoiceBits (H u).rows (H u).team bits k = (List.range k).flatMap take := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [tableChoiceBits,List.range_succ,List.flatMap_append,ih (by omega),atRow k hk]
      simp
  rw [f.fullCount]
  exact earlier _ le_rfl

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionRoutedDispatch

/-! # Reading the complete routed transmission in the native callback order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
variable (code : Team ↪ ℕ) (layouts : Team → TeamRowPrepare.Layout) (packetBase singleBase : Team → ℕ)

/-- Chronological private word consumed by the native row dispatcher for this team. -/
def dispatchWord (q : NativeAssignments.Routed (b := b) (s := s) owners) (t : Team) : List Bool :=
  TeamRows.choices (layouts t) (TeamRows.wordOwner (code ∘ owners q.1))
    ((bankData q.2 (packetBase t) (singleBase t)).privateTapeAt (layouts t))

/-- The raw private part of the complete encoding equals the literal physical callback tape. -/
theorem encode_tapes (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).tapes = dispatchWord owners code layouts packetBase singleBase q := by
  funext t
  exact nativeWordsEquiv_teamRows code q.2 t (layouts t) (dims t) (ids t) (packetBase t) (singleBase t)

/-- Literal observation of an execution at the common transmission and all private callback tapes. -/
def Realizes (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) : Prop :=
  trueDeclaration b s q.1 = z.declaration ∧
    sharedWords (trueDeclaration b s q.1) (physicalShared owners q) = z.shared ∧
    dispatchWord owners code layouts packetBase singleBase q = z.tapes

/-- Replacing the semantic coordinates by the exact row streams gives the same observable record. -/
theorem realizes_iff (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (q : NativeAssignments.Routed (b := b) (s := s) owners) (z : Words n d Team) :
    Realizes owners code layouts packetBase singleBase q z ↔ encode owners q = z := by
  rw [Realizes,← encode_shared owners q,← encode_tapes owners code layouts packetBase singleBase dims ids q]
  change ((encode owners q).declaration = z.declaration ∧ _) ↔ _
  exact (Words.ext_iff (x := encode owners q) (y := z)).symm

/-- There is exactly one full routed assignment realizing the native shared
transmissions and actual private callbacks of a valid collection of tapes. -/
theorem accepts_iff_unique_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) :
    Accepts b s owners z ↔ ∃! q, Realizes (b := b) (s := s) owners code layouts packetBase singleBase q z := by
  simp_rw [realizes_iff owners code layouts packetBase singleBase dims ids]
  exact accepts_iff_existsUnique owners z

/-- The inverse of the complete tape bijection gives the actual physical streams
and private callbacks and uniquely determines the routed evaluator input. -/
theorem recovered_dispatch (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : {z : Words n d Team // Accepts b s owners z}) :
    let q := (wordsEquiv owners b s).symm z
    Realizes owners code layouts packetBase singleBase q z.val ∧
      ∀ q', Realizes owners code layouts packetBase singleBase q' z.val → q' = q := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have ok := (realizes_iff owners code layouts packetBase singleBase dims ids q z.val).mpr eq
  exact ⟨ok,fun q' hq' => ((accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z.val).mp
    z.property).unique hq' ok⟩

/-- A raw broadcast whose decoded coordinate and dense rows supply a valid
transmission is the canonical binary broadcast of the recovered selectors. -/
theorem recovered_broadcast (z : {z : Words n d Team // Accepts b s owners z})
    (raw : Broadcast n d (declarationCap n d blocks b h s))
    (axis : readCode _ raw.1 = z.val.declaration.1.val)
    (rows : ∀ pair j, readCode _ (raw.2 pair j) = z.val.declaration.2 pair j) :
    let q := (wordsEquiv owners b s).symm z
    raw = broadcast b s q.1 := by
  intro q
  have eq : encode owners q = z.val := congrArg Subtype.val ((wordsEquiv owners b s).apply_symm_apply z)
  have decl : trueDeclaration b s q.1 = z.val.declaration := congrArg Words.declaration eq
  apply (passesBroadcast_iff ..).mp
  refine ⟨z.val.declaration.1,axis,?_⟩
  apply (passesLengths_iff ..).mpr
  change (z.val.declaration.1,fun pair j => readCode _ (raw.2 pair j)) = trueDeclaration b s q.1
  rw [decl]
  exact Prod.ext rfl (funext fun pair => funext (rows pair))

/-- A single decoded shared payload suffices to check the lengths of arbitrary
private tapes. Uniqueness of the common decoder transfers those lengths to
every possible witness in the definition of acceptance. -/
theorem accepts_of_decoded (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) : Accepts b s owners z := by
  have pass := emits ▸ sharedWords_accept z.declaration a
  refine ⟨pass,?_⟩
  intro a' emits' t
  have same := ((sharedWords_iff z.declaration z.shared).mp pass).unique emits' emits
  exact same ▸ sizes t

private theorem decoded_selector (q : NativeAssignments.Routed (b := b) (s := s) owners) {decl : LengthDeclaration n d}
    (a : DeclaredShared blocks b h K s decl) (declaration : decl = trueDeclaration b s q.1)
    (emits : sharedWords decl a = (encode owners q).shared) : a.1.val = q.1 := by
  subst decl
  have ok := sharedWords_accept _ (physicalShared owners q)
  have same := ((sharedWords_iff _ _).mp ok).unique (emits.trans (encode_shared owners q)) rfl
  exact congrArg (fun x => x.1.val) same

/-- An actual common decoder result and arbitrary proper-length private words
force exactly one complete routed assignment. Its selector tuple is precisely
the one decoded from the returned common RAM lists. -/
theorem unique_dispatch_of_decoded (dims : ∀ t, (layouts t).d = d) (ids : ∀ t, (layouts t).teamID = code t)
    (z : Words n d Team) (a : DeclaredShared blocks b h K s z.declaration)
    (emits : sharedWords z.declaration a = z.shared)
    (sizes : ∀ t, (z.tapes t).length =
      (teamPrivateKeys b s a.1.val z.declaration.1 (owners a.1.val) t).length) :
    ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, q.1 = a.1.val ∧
      Realizes owners code layouts packetBase singleBase q z := by
  have ok := accepts_of_decoded owners z a emits sizes
  obtain ⟨q,real,unique⟩ := (accepts_iff_unique_dispatch owners code layouts packetBase singleBase dims ids z).mp ok
  have eq := (realizes_iff owners code layouts packetBase singleBase dims ids q z).mp real
  have sel := decoded_selector owners q a real.1.symm (emits.trans (congrArg Words.shared eq).symm)
  exact ⟨q,⟨sel.symm,real⟩,fun q' hq' => unique q' hq'.2⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedLiteralMatrix

/-! # Original private descriptions on the row-major signed directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace ParseTable

open VPVNP

/-- The label printed on a real private sidecar is its coordinate in the
numbered coefficient table of the live reader. -/
noncomputable def signedLiteralCode {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) :
    GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1) ↪ ℕ :=
  (numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding

theorem signedLiteralCode_bound {k s : ℕ} (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (p : GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) :
    signedLiteralCode ord p < Fintype.card (GrammarLabel (Fin (k+1) × Bool) (State (Fin (k+1) × Bool) s) (k+1)) := by
  rw [Fintype.card_congr (numberedLabelEquiv ord k s),Fintype.card_fin]
  exact (numberedLabelEquiv ord k s p).isLt

end ParseTable

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse Cover TeamContraction Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open Shortening.PublicCapacity
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar TeamScales
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {D axes d : ℕ} {ord : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    {state : Fin g} (W : WiredWitness G len D axes d ord state)
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np) (copies : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "cap" => seedBoxCapacity n r axes d (Fintype.card (Direction axes))
local notation "body" => BottomGridBank.bodyBudget cap
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d ord pos copies).edge
local notation3 (prettyPrint := false) "groups" => (Equiv.refl (Fin tiles)).toEmbedding

/-- A private entry is indexed by the original outer batch and tile, each of
which contains a bundle of copies of the same immutable factor description. -/
noncomputable def seedLiteralMatrix (bundles H : ℕ) :
    Fin (bundles*tiles) → Fin (seedDescriptionWidth n r axes d H body) → Bool :=
  fun j => W.seedTape pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2) H

/-- The live private factor list addressed by each original directory entry. -/
noncomputable def seedLiteralFactors (bundles : ℕ) (j : Fin (bundles*tiles)) :=
  W.seedStored pos code sites edges ports channels groups (ord (finProdFinEquiv.symm j).2)

variable {bundles factor hw : ℕ} (j : Fin (bundles*GridHosts.tileCount axes d)) (mem : BurstRAM.Memory hw) (slot : ℕ)

/-- Reading the reserved slot of this matrix returns the true factor body
and the exact ordered report labels, bit places and local addresses of the
original tile. The proof applies to every copy of the tile and every reader. -/
theorem seedLiteralMatrix_decoded (hr : 1 ≤ r) (hg : g ≤ r) (hf : 8 ≤ factor) (small : cap ≤ n)
    (lengthRoom : seedDescriptionWidth n r axes d (factor*logWidth r n) body ≤ n)
    (bounded : ∀ z, code z < Fintype.card (GrammarLabel (Fin n × Bool) (Fin g) n))
    (received : ∀ u : Fin (seedDescriptionWidth n r axes d (factor*logWidth r n) body),
      (mem (slot+u.val)).val = (W.seedLiteralMatrix pos code sites edges ports copies bundles (factor*logWidth r n) j u).toNat) :
    let H := factor*logWidth r n
    let c := ord (finProdFinEquiv.symm j).2
    let fs := W.seedLiteralFactors pos code sites edges ports copies bundles j
    let ps := W.seedPositions pos code sites edges ports c
    (RoutingISA.CellPacket.Chunk.box slot H (Packet.Source.boxBody fs)).Stored (fun a => (mem a).val) ∧
      DiagonalTallyBits.WordsAt mem (slot+H+body) (TallySidecar.words H ps) ∧
      (TallySidecar.words H ps).map TapeWord.value = TallySidecar.fields ps :=
  W.seedTape_decoded pos code sites edges ports channels groups _ mem slot hr hg hf small lengthRoom bounded received

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedRaw

/-! # Field reports restore the original host tensor at its two routed endpoints -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0294 (privateWires_append privateStaging_append)
open scoped BigOperators Classical

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D ns teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} (S : FieldSiteDirectory N T) (L : FieldPacketPlan N F)
  (siteID : N.Site ↪ Fin ns)
  (owners : (Packet L.dimension L.alphabet L.blocks → Selector L.dimension L.alternatives L.copies) →
    Fin L.alphabet → Fin teams)
  (bank : Ports bits) (q : Routed (b := L.bitWidth) (s := L.supply) owners) (c : L.Cell)

private noncomputable abbrev incomingBits := Placement.endSupply N L.cell c S.edgeID S.portID bank (routedEnds L owners q)

/-- Original work assignments at each site vary independently after fixing
the genuine internal wires. They realize exactly the cell's true field table. -/
theorem raw_factors :
    (∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool,
      S.rawCell L siteID owners bank q c g) =
    ∑ g, CellAddresses.factor N L.cell c S.edgeID S.portID T g (incomingBits S L owners bank q c) := by
  let score := S.rawCell L siteID owners bank q c
  let incoming := incomingBits S L owners bank q c
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N L.cell c) (siteSize N L.cell c S.workWidth)).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  let value := fun (v : {v : N.Site // L.cell v = c}) (z : Fin (S.site v.val).work → Bool) =>
    ((S.site v.val).observe (Inherited.bits z
      (Placement.canonical N L.cell c S.edgeID S.portID v g incoming ∘ Fin.cast (S.incoming v.val)))).elim 0
        (fieldWeight S.values)
  let total := fun (z : ∀ v : {v : N.Site // L.cell v = c}, Fin (S.site v.val).work → Bool) =>
    ∏ v, value v (z v)
  calc
    _ = ∑ a, total (siteWords N L.cell c siteID S.workWidth a) := by
      apply Finset.sum_congr rfl
      intro a _
      change S.rawCell L siteID owners bank q c (Fin.append g a) = _
      simp only [rawCell,privateWires_append,privateStaging_append]
      rfl
    _ = ∑ z, total z := (siteWords N L.cell c siteID S.workWidth).sum_comp total
    _ = ∏ v, ∑ z, value v z := (Fintype.prod_sum value).symm
    _ = _ := by
      unfold CellAddresses.factor
      apply Finset.prod_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro v _
      exact S.models v.val (fun e j => (wire N L.cell c S.edgeID S.portID v e j).elim g incoming)
        (fun p j => incoming (port N L.cell c S.edgeID S.portID v p j))

/-- Eliminating the forced incidence slots of the true merged packet yields
precisely the original private-work sum at the actual independent cable ends. -/
theorem value_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes) :
    (site N L.cell c siteID S.edgeID S.portID S.site).value (fieldWeight S.values) (incomingBits S L owners bank q c) =
      ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g :=
  (value_factors N L.cell c siteID S.edgeID S.portID S.site S.incoming loc schema relative S.values T S.models _).trans
    (raw_factors S L siteID owners bank q c).symm

section
variable [Fintype F] (digits : ℕ)

/-- Summing exactly the native signed compact-validator output times its
actual bit-major field return over reports recovers the owned-cell
summand on this history, including true zero scalar entries. -/
theorem validator_raw (loc : ∀ v, (S.site v).Local) (schema : ∀ v, (S.site v).Schema)
    (relative : ∀ v, (S.site v).RelativeBoxes)
    (codes : S.values = FieldPowers.entry (Fintype.equivFin F).symm)
    (locality : (site N L.cell c siteID S.edgeID S.portID S.site).Local)
    (range : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        ∀ j ∈ obs.filterMap Prod.snd, j < Fintype.card F)
    (fit : let s := site N L.cell c siteID S.edgeID S.portID S.site
      ∀ (g : Fin s.work → Bool) obs, s.observe (Inherited.bits g (incomingBits S L owners bank q c))=some obs →
        (obs.filterMap Prod.snd).length < 2^digits) :
    let s := site N L.cell c siteID S.edgeID S.portID S.site
    (∑ report : Fin (Fintype.card F) → Fin digits → Bool,
      ((validator s digits (incomingBits S L owners bank q c) report).weight : F) * reportScalar digits report) =
    ∑ g : Fin (externalBase N L.cell c S.workWidth) → Bool, S.rawCell L siteID owners bank q c g := by
  intro s
  rw [sum_validator s digits locality _ range fit,←codes]
  exact value_raw S L siteID owners bank q c loc schema relative

end
end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCodecWitness

/-! # Report-dependent field descriptions for a single fixed physical decoder

The private report choices change the bytes described at the source. Every
sparse description nevertheless drives the same physical table and field
return. This permits one fixed machine before any report choices are made.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA

/-- Use the attained logical sparse fields in the proof of a fixed decoder. -/
def Cells.Codec.withFields (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) : Cells.Codec :=
  match codec with
  | .dense => .dense
  | .sparse _ => .sparse fields

/-- For every trace budget the proof's fields yield exactly the same native
field weighted sum on the actual instruction table. -/
theorem Cells.Codec.bounded_withFields {F : Type*} [Field F] [Fintype F] {w : ℕ}
    (codec : Cells.Codec) (fields : ℕ → SparseExterior.Field) (pub : Arg → Word w)
    (fuel : ℕ) (c : Code) (s : Bank w) (m : Memory w) (ticks burst clock : ℕ) :
    boundedWeight pub (Cells.library F (codec.withFields fields)) (Cells.terminals F (codec.withFields fields))
      fuel c s m ticks burst clock =
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) fuel c s m ticks burst clock := by
  cases codec <;> rfl

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePhysicalGridReportSlots

/-! # Charging every emitted unary report to its true original signed-grid power slot -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse BottomReports GridBoxes Diagonal.CellEntries GridPlacement Cover TeamContraction TallySidecar
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar DiagonalTallyCellReports
open scoped Classical
set_option maxHeartbeats 1600000

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {N leaves : ℕ} (origin : Fin N ≃ Fin leaves × (Fin q → Deck (depth+2)))

/-- Actual original bundle row containing a one-copy source mark of a specified leaf. -/
noncomputable def weightRow (u : Fin leaves × WeightSites n g r d) : Fin N :=
  origin.symm (u.1,cell position W.route (W.routedPowerSite position u.2))

private theorem weightRow_iff (u : Fin leaves × WeightSites n g r d) (src : Fin N) :
    W.weightRow position origin u = src ↔ u.1 = (origin src).1 ∧
      cell position W.route (W.routedPowerSite position u.2) = (origin src).2 := by
  exact origin.symm_apply_eq.trans Prod.ext_iff

/-- The actual owner-cell subset of the original grid's source marks is precisely the
fiber of the original bundle table at this source ordinal. -/
noncomputable def weightFiber (src : Fin N) :
    W.OwnedSlot position (origin src).2 ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = src} where
  toFun j := ⟨((origin src).1,j.val),(W.weightRow_iff position origin _ _).mpr ⟨rfl,j.property⟩⟩
  invFun u := ⟨u.val.2,((W.weightRow_iff position origin _ _).mp u.property).2⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (Prod.ext (((W.weightRow_iff position origin _ _).mp u.property).1.symm) rfl)

variable (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p : ℕ} (siteID : (W.routedFine position).Site ↪ Fin s) (edgeID : (W.routedFine position).Edge ↪ Fin m)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin p) (next : Fin N → ℕ)
    (bundle : Fin N → ReportBundle)
    (sourceRead : ∀ j, (bundle j).positions = W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j))

/-- Read one actual emitted source position and invert its physical one-copy sidecar. -/
noncomputable def reportMark (j : Fin N) :
    Fin (bundle j).positions.length ≃ {u : Fin leaves × WeightSites n g r d // W.weightRow position origin u = j} :=
  ((finCongr (congrArg List.length (sourceRead j))).trans (W.sidecarEquiv position code siteID edgeID portID (origin j).2 (next j))).trans
    (W.weightFiber position origin j)

/-- The one-copy report read from the source ordinal has the actual parameter, place
and relative staging address of the formal grid slot recovered at that ordinal. -/
theorem reportMark_fields (j : Fin N) (i : Fin (bundle j).positions.length) :
    let u := W.reportMark position origin code siteID edgeID portID next bundle sourceRead j i
    let p := (bundle j).positions[i]
    p.parameter = code u.val.2.1 ∧ p.place = u.val.2.2.val ∧ p.stagedReportRel = next j+i.val := by
  let ps := W.sidecarPositions position code siteID edgeID portID (origin j).2 (next j)
  let k := Fin.cast (congrArg List.length (sourceRead j)) i
  have h := W.sidecarEquiv_fields position code siteID edgeID portID (origin j).2 (next j) k
  have atIndex : (bundle j).positions[i] = ps[k] := by
    have eq := congrArg (fun z : List Position => z[i.val]?) (sourceRead j)
    change (bundle j).positions[i.val]? = ps[k.val]? at eq
    rw [List.getElem?_eq_getElem i.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change _ = _ ∧ _ = _ ∧ _ = _
  rw [atIndex]
  exact h

variable {C copies T H : ℕ} (owner : Fin N → Fin C) (team : Fin C → ℕ) (current : ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) (cells : Fin cs.length ≃ {c : Fin C // team c = current})
    (grouped : ∀ i : Fin cs.length, cs[i].bundles = (BundleDirectory.sourceRows owner (cells i).val.val).map bundle)
    (clone : ∀ j, (bundle j).header.copies = copies)

/-- Exact chronological reports of one routed processor correspond to an original copy,
leaf, grammar parameter and exponent bit on its own actual chosen owner row. -/
noncomputable def reportUseEquiv :
    UseOccurrence cs ≃ Fin copies × {v : Fin leaves × WeightSites n g r d // team (owner (W.weightRow position origin v)) = current} :=
  ownedUseEquiv cs owner team current cells bundle grouped (W.weightRow position origin) clone
    (W.reportMark position origin code siteID edgeID portID next bundle sourceRead)

set_option maxHeartbeats 1600000 in
/-- The compact scanner uses the recovered original parameter and exponent place on
this precise clone. The site-local prefix remains part of the physical address. -/
theorem reportUse_fields (u : UseOccurrence cs) :
    let a := W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead
      owner team current cs cells grouped clone u
    let p := cs[u.1].bundles[u.2.1].source u.2.2
    p.parameter = code a.2.val.2.1 ∧ p.place = a.2.val.2.2.val := by
  let b := cs[u.1].bundles[u.2.1]
  let j := (ownedBundleEquiv cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩).val
  have hb : b = bundle j := ownedBundleEquiv_read cs owner team current cells bundle grouped ⟨u.1,u.2.1⟩
  let ix : Fin b.positions.length := (finProdFinEquiv.symm u.2.2).1
  let k := Fin.cast (congrArg (fun z : ReportBundle => z.positions.length) hb) ix
  have h := W.reportMark_fields position origin code siteID edgeID portID next bundle sourceRead j k
  have atIndex : b.positions[ix] = (bundle j).positions[k] := by
    have eq := congrArg (fun z : ReportBundle => z.positions[ix.val]?) hb
    change b.positions[ix.val]? = (bundle j).positions[k.val]? at eq
    rw [List.getElem?_eq_getElem ix.isLt,List.getElem?_eq_getElem k.isLt] at eq
    exact Option.some.inj eq
  change b.positions[ix].parameter = _ ∧ b.positions[ix].place = _
  rw [atIndex]
  exact ⟨h.1,h.2.1⟩

variable (teams : Fin leaves × Fin copies ↪ Fin T) (params : GrammarLabel (Fin n × Bool) (Fin g) n ↪ Fin H)

/-- Genuine global power slot for every chronological reported copy. Its team coordinate
is the original leaf/copy, independently of the current processing team. -/
noncomputable def reportPowerEmbedding :
    UseOccurrence cs ↪ PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) :=
  (W.reportUseEquiv position origin code siteID edgeID portID next bundle sourceRead owner team current cs
    cells grouped clone).toEmbedding.trans
    { toFun := fun u => (teams (u.2.val.1,u.1),params u.2.val.2.1,u.2.val.2.2)
      inj' := by
        intro a b h
        have he := teams.injective (congrArg Prod.fst h)
        have hl := params.injective (congrArg (fun z => z.2.1) h)
        have leafEq := congrArg (fun z : Fin leaves × Fin copies => z.1) he
        exact Prod.ext (congrArg Prod.snd he) (Subtype.ext
          (Prod.ext leafEq (Prod.ext hl (congrArg (fun z => z.2.2) h)))) }

/-- The exact injection used by the native clock on an owning-cell dependent tuple.
The only change of coordinates here is the processor's actual cell enumeration. -/
noncomputable def ownedPowerEmbedding (reports : Fin C → List ReportBundle)
    (ordered : ∀ i : Fin cs.length, cs[i].bundles = reports (cells i).val) :
    ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) ↪
      PowerSlot (Fin T) (Fin H) (Nat.clog 2 (r*(2*d.val+1)+1)) := by
  let byCell : UseOccurrence cs ≃ ((c : {c : Fin C // team c = current}) × UsePositions (reports c.val)) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (ordered i))).trans (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // team c = current} => UsePositions (reports c.val)) cells)
  exact byCell.symm.toEmbedding.trans (W.reportPowerEmbedding position origin code siteID edgeID portID next bundle
    sourceRead owner team current cs cells grouped clone teams params)

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridSeedTagRead

/-! # Pointwise read of the actual tagged seed program at its original inputs

Every original copy may prescribe its own hidden fine assignment. Its grouped
tile then has a unique compatible successful work bank exactly when the tagged
tile term survives. Its observations record no replacement-gadget occurrences.
-/

namespace OAI
namespace Computability
namespace BorderVNP

set_option maxHeartbeats 2200000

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
noncomputable local instance tagReadDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

variable {ns ne np qe qa : ℕ} (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (c : Fin q → Deck (depth+2))

variable {copies : ℕ} {Gadget : Type} (number : Gadget ↪ ℕ)

local notation3 "sl" => W.seedSlab position code siteID edgeID portID c
local notation3 "birth" => W.seedBorn position code siteID edgeID portID channels groups c copies

/-- The original guessed digits at this host lie at the start of each
one-copy work slab, whose physical extent is paid separately for every copy. -/
theorem seedBorn_work : (birth).work = copies*(sl).stride := rfl

/-- Fix precisely the independent internal fine wires of each original copy;
supplied lanes, staged use bits and the zero tail are checked by the actual program. -/
noncomputable def seedBirthPredicate (z : Fin copies → W.Hidden position) (work : ℕ → Bool) : Prop :=
  ∀ (i : Fin copies) (k : Fin (sl).guessed), work (i.val*(sl).stride+k.val) =
    ((guessedWords net₀ owner₀ c edgeID).symm (z i c)) k

/-- The complete tagged fiber of the routed grouped seed at arbitrary original
cable and port words and every tuple of original hidden assignments. -/
noncomputable def seedTagRead (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide pack₀ copies) c → Fin (copies*h₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide pack₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    Site.TagRead birth (inputWords (BottomRepeat.wide pack₀ copies) channels groups c a x)
      (fun work => W.seedBirthPredicate position code siteID edgeID portID c z (Site.Programs.extendWork work))
      ((W.bundle (Gadget := Gadget) position copies z).tags c a x) number := by
  apply weightedTagRead net₀ owner₀ position packing₀ width₀ order liveLane at₀ siteID edgeID portID channels groups
    c (fun v => rule₀ v.val) copies (3*cap₀) cap₀ (W.seed_stride_le position c) (W.seed_sites_le position c)
  · rw [W.bundle_alive_compact position c z a x]
    have hc (i : Fin copies) := W.seed_alive_compact (Gadget := Gadget) position (sidecarReport code) edgeID portID
      channels groups c copies (z i) i a x
    exact ⟨fun h => ⟨fun i => ((hc i).mp (h i)).1,fun i => ((hc i).mp (h i)).2⟩,
      fun h i => (hc i).mpr ⟨h.1 i,h.2 i⟩⟩
  · exact W.bundle_no_gadgets position z c a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
