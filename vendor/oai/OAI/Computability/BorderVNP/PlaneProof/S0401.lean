module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0359
public import OAI.Computability.BorderVNP.PlaneProof.S0392
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0393
public import OAI.Computability.BorderVNP.PlaneProof.S0377
public import OAI.Computability.BorderVNP.PlaneProof.S0369
public import OAI.Computability.BorderVNP.PlaneProof.S0332
public import OAI.Computability.BorderVNP.PlaneProof.S0390

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedCompiledInputBoxRoster

/-! # Box rosters at the named inputs of a compiled outer epoch

The first inner histogram sees the extended child roster in the exact site
directory returned by the physical subdivision frame.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive
open Packing Packing.Inherited Shortening.PublicCapacity CellSparse
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem subdivision_at_names {D d j V E np : ℕ} {P K : Type} [Field K]
    {bits : P → ℕ} (fin outFin : Fintype P) {L δ : ℝ} {hδ : 0 < δ} {s : Shape}
    (z : PlacedPack D P bits K (Cube D) j) (init : InitialSites z L hδ)
    (p : Pack D P bits K) (r : SiteRoutes p (Cube D) d L) (hl : j = d)
    (hp : init.pack = p) (hr : HEq init.routes r) (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    (dir : Directory z V E) (hv : V = (s.subdivide ⌈L/δ⌉₊).sites) (he : E = (s.subdivide ⌈L/δ⌉₊).edges)
    (hd : HEq dir (RouteRows.initialDirectory p r row dummy hδ))
    (old : @Site.Programs D P fin bits p.layout) (port : P ↪ Fin np)
    (known : Fin s.sites → List (List Factor))
    (hprev : BoxRoster.Realizes row.site (fun v => (old v).program.boxes) known) :
    let orig := congrArg Pack.layout hp.symm
    let saved := congrArg (fun q => q.pack.layout) init.realizes.symm
    let raw := RowTrace.sameRows orig row
    let new := raw.siteRoutes init.routes δ
    let prior := @samePrivatePrograms D P fin bits _ _ orig old
    let sub := @Subdivision.subdividePrivatePrograms D _ _ np P outFin bits init.pack.layout
      (init.routes.routes δ) raw.edge new.edge port (changePrivateInstance _ prior)
    let actual := @samePrivatePrograms D P outFin bits _ _ saved sub
    BoxRoster.Realizes dir.sites (fun v => (actual v).program.boxes)
      (BoxRoster.subdivided ⌈L/δ⌉₊ known ∘ finCongr hv) := by
  obtain rfl : outFin = fin := Subsingleton.elim _ _
  subst d; subst p; subst V; subst E
  obtain rfl := eq_of_heq hr
  rcases init with ⟨p,r,rfl⟩
  obtain rfl := eq_of_heq hd
  exact @BoxRoster.subdividePrivatePrograms_roster D np P outFin bits p.layout s row (r.routes δ)
    ⌈L/δ⌉₊ (Rows.route_interior_le r δ) port (changePrivateInstance p.layout old) known hprev

variable {D m start T t w : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : SiteSchedule e} {shape : ℕ → Shape}
    {deep : S.floor+1+S.drop*T ≤ start} {ht : t<T} {budget V E cap : ℕ → ℕ}
    {endShape : shape (t+1) = ⟨V S.rounds,E S.rounds⟩}
    {nodes : ∀ i : Fin S.rounds, S.source.Node S.last (S.high (offset S start t)) V E w S.fanIn i}
    (A : Compilation (bits := bits) deep ht budget V E cap w endShape nodes)

/-- At the actual named input the child's padded roster is extended with empty
relay slots and reindexed by the input frame's recorded site capacity. -/
theorem installedBoxRoster (rows : A.epoch.F.SiteRows)
    (c : Fin (fan S) → Admissible (Good (S := S) (start := start) (bits := bits) (shape := shape) (w := w) budget) t)
    (old : ∀ i, Site.Programs (c i).val.pack.layout) (i : Fin (fan S))
    (known : Fin (shape t).sites → List (List Factor))
    (hprev : BoxRoster.Realizes (c i).val.rows.site (fun v => (old i v).program.boxes) known) :
    BoxRoster.Realizes (((A.epoch.run c).flat i).val.names.sites)
      (fun v => (A.epoch.installedPrivatePrograms rows c old i v).program.boxes)
      (BoxRoster.subdivided ⌈S.budget/S.radius⌉₊ known ∘ finCongr (A.input c).siteWidth) := by
  let run := (A.returned c).run
  let dir := (run.flat i).val.names
  let raw := RouteRows.initialDirectory (c i).val.pack (routes deep ht c i) (c i).val.rows
    (c i).val.dummy S.radius_pos
  have names : HEq dir raw := by
    dsimp only [dir,run]
    rw [(A.returned c).leaves]
    exact (A.input c).names i
  exact subdivision_at_names (portFintype (P := P) (k := fan S) (b := t))
    (portFintype (P := Port (fan S) P t) (k := S.fanIn) (b := 0)) (run.flat i).val.placed
    (run.initialSites i) (c i).val.pack (routes deep ht c i) (S.start_level (offset S start t))
    (run.originalPack i) (run.originalRoutes i) (c i).val.rows (c i).val.dummy dir (A.input c).siteWidth
    (A.input c).edgeWidth names (old i) (rows.ports 0) known hprev

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary.Compilation

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedNamedBoxRoster

/-! # The fixed table roster at the actual saved named rows

A public rectangle carries the same site ordinals across a dense cable save.
The next fixed roster repeats the child rectangle and appends every seed's
immutable factor table. This construction is independent of the histogram.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SourcePath.NamedRun

open Crossing Shortening Shortening.Adaptive Shortening.StaticRows Shortening.PublicParallel Epoch Epoch.Round
open Cover Packing Packing.Inherited Packing.Inherited.BoxRoster CellSparse Diagonal.ExternalSew Diagonal.CellEntries
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false

private theorem savedRoster {D d ns ne : ℕ} {K P : Type}
    {fin fin' : Fintype P} {bits : P → ℕ} (p saved : PlacedPack D P bits K (Cube D) d)
    (dir : Directory p ns ne) (dst : Directory saved ns ne) (stored : saved = p.dense dir.cables)
    (ids : HEq dst dir.dense) (old : @Site.Programs D P fin bits p.pack.layout)
    (known : Fin ns → List (List Factor))
    (h : Realizes dir.sites (fun v => (old v).program.boxes) known) :
    Realizes dst.sites (fun v => (carryPrivatePrograms p saved dir.cables stored (fin := fin) (fin' := fin') old v).program.boxes) known := by
  subst saved
  obtain rfl := eq_of_heq ids
  exact h

universe u
variable {D m b k : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {h H ν : ℝ} {src : SourcePath b e h H ν} {last high : ℕ}
    {V E cap : ℕ → ℕ} {w : ℕ} {Extra : ℕ → Type u}
    {keep : ∀ j, src.NamedAt last high V E w P bits k Extra j → Prop} {hk : 0<k}
    {nodes : ∀ i : Fin b, src.Node last high V E w k i}
    (r : src.NamedRun last high V E w cap keep hk nodes)
/-- Exact number of complete public template populations at each inner level. -/
noncomputable def rosterSeeds (src : SourcePath b e h H ν) (last high : ℕ) (i : Fin b) : ℕ :=
  Fintype.card (Shortening.PublicDenseReceipt.Seed (src.pattern i).bins (src.asPath.depth last high (i.val+1)))

local notation3 "States" => NamedState.Admissible (src.NamedGood last high V E w cap keep)

variable (rows : r.program.SiteRows) (number : e.Entry → ℕ)
variable (rect : ∀ i : Fin b, V (i.val+1) = siteCapacity e (k*V i.val) (rosterSeeds src last high i))
variable (base : Fin (V 0) → List (List Factor))

/-- Publicly fixed factor arrays on the consecutive named rectangles. The
initial array may contain the supplied opaque original factors. -/
noncomputable abbrev boxRoster : (j : ℕ) → Fin (V j) → List (List Factor) := BoxRoster.steps (b := b) (k := k) (V := V) e number (rosterSeeds src last high) rect base

/-- Exact all-slot table roster after the actual named program's second
stable save, under its attained histogram. -/
theorem savePrivatePrograms_roster (i : Fin b) (c : Fin k → States i.val) (q : (r.program.stage i c).Index e)
    (old : ∀ j, Site.Programs (c j).val.placed.pack.layout)
    (good : ∀ j, Realizes (c j).val.names.sites (fun v => (old j v).program.boxes) (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val)) :
    Realizes (r.program.advance i c q).val.names.sites
      (fun v => (r.program.savePrivatePrograms r.saveNames rows number i c q old v).program.boxes)
      (boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base (i.val+1)) := by
  let st := r.program.stage i c
  let srcID := parallelName (fun j => (c j).val.names.sites)
  let dir := r.directory i c q
  let slots := siteRows e st.input srcID (r.directorySeed i).toEmbedding
  let pr := st.privatePrograms e q old (rows.sites i c q) dir.cables (rows.ports (i.val+1)) (rows.seeds i) number
  let cuts := fun v => Layer.orderedCuts st.input (CutCircuit.denseRows (raw (fun j => (c j).val.placed)).layout st.slot)
    (rows.ports (i.val+1)) v e st.label st.perm (rows.seeds i) st.orient (0,false) q dir.cables
  let known := BoxRoster.parallel (k := k) fun _ => boxRoster (src := src) (last := last) (high := high) (k := k) (V := V) number rect base i.val
  have hold : Realizes srcID (fun v => (old v.1 v.2).program.boxes) known := Realizes.parallel good
  have ha := sewn_realizes e number st.input st.label st.perm st.orient (0,false) q (rows.seeds i)
    srcID (r.directorySeed i) (rows.sites i c q) dir.cables (rows.ports (i.val+1))
    (fun v => (old v.1 v.2).program) cuts known hold
  have he (v) : (pr v).program = roundSites e st.input st.label st.perm st.orient (0,false) q
      (rows.seeds i) number (rows.sites i c q) dir.cables (rows.ports (i.val+1))
      (fun v => (old v.1 v.2).program) cuts v :=
    st.privatePrograms_program e q old _ _ _ _ _ v
  have ht : Realizes slots (fun v => (pr v).program.boxes) (BoxRoster.sewn e number known) := by
    simpa only [he] using ha
  have hn := ht.reindex dir.sites (finCongr (rect i)) (fun v => Fin.ext ((r.directorySeed_spec i c q).1 v))
  have hs := savedRoster (fin' := portFintype) (st.result e q) (r.program.advance i c q).val.placed dir
    (r.program.advance i c q).val.names (r.stored i c q) (r.saved_names i c q) pr _ hn
  simp only [boxRoster,BoxRoster.steps,dite_eq_left i.isLt]
  convert! hs using 2

end PackedHistoryCircuit.Normalized.SourcePath.NamedRun

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOriginalBoxResolution

/-! # Resolving opaque original boxes at their retained terminal sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open CellSparse Packet Packing.Inherited

/-- Resolving the original transmission at each retained site and keeping the public
table elsewhere gives the exact padded site array, including empty slots. -/
theorem originalBoxes_resolved {X : Type} {s n : ℕ} (old : Fin n ↪ X) (siteID : X ↪ Fin s)
    (known full : Fin s → List (List Factor)) (body : X → List (List Factor))
    (fs : Fin n → List Factor) (realizes : BoxRoster.Realizes siteID body full)
    (outside : ∀ i, i ∉ Set.range (old.trans siteID) → known i = full i)
    (singleton : ∀ j, body (old j) = [fs j]) (i : Fin s) :
    (originalBoxes (old.trans siteID) known i).map (Source.factors fs) =
      FinalCell.slots siteID body i := by
  rw [realizes.slots_eq]
  cases hi : Function.partialInv (old.trans siteID) i with
  | none =>
    have absent : i ∉ Set.range (old.trans siteID) := by
      rintro ⟨j,rfl⟩
      rw [Function.partialInv_left (old.trans siteID).injective] at hi
      contradiction
    rw [originalBoxes,hi,Option.elim_none,List.map_map]
    change (known i).map id = full i
    simpa only [List.map_id_fun,id_eq] using outside i absent
  | some j =>
    obtain rfl := ((old.trans siteID).injective.isPartialInv j i).mp hi
    rw [originalBoxes_at,show (old.trans siteID) j = siteID (old j) from rfl,realizes.live,singleton]
    rfl

end CellPacketGeometry.History

namespace Diagonal.ExternalSew

open Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Cover Shortening Packing Adaptive PublicCapacity
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open CellSparse Packet CellPacketGeometry.History Inherited
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P] {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {V : ℕ → ℕ → Type} [∀ t i, Fintype (V t i)]
    {w : ℕ → ℕ → ℕ} {good : ∀ t, EnrichedOuter.State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} (M : EnrichedOuter.Machine.{0,u} deep good V w)
    (rows : ∀ t ht, (M t ht).F.SiteRows) (number : e.Entry → ℕ) (bottom : Admissible good 0)
    (base : Site.Programs bottom.val.pack.layout) (q : (packHistory bottom M.epoch T).Index)
    (dir : Directory.Layout) (count : dir.entries = (fan S)^T*dir.sites)
    (order : Fin dir.sites ≃ bottom.val.pack.layout.Site)

local notation3 "leaf(" j ")" => descriptionOrder bottom.val.pack ((fan S)^T) dir.sites dir.entries count order j
local notation "old" => originalDescriptionRows M bottom q dir count order
local notation3 "siteID" => ((packHistory bottom M.epoch T).term q).val.rows.site
local notation "program" => M.terminalPrivatePrograms rows number bottom base q

/-- A terminal site's original transmission row contains exactly the one-copy
factor tables of the corresponding bottom program. -/
theorem originalDescription_boxes (j : Fin dir.entries) :
    ((program) ((old) j)).program.boxes = (base (leaf(j)).2).program.boxes := by
  rw [Site.Lineage.boxes_eq_birth,Site.Lineage.boxes_eq_birth]
  exact congrArg Site.boxes (M.terminalPrivatePrograms_birth rows number bottom base q (leaf(j)).1 (leaf(j)).2)

/-- In a selected outer history the opaque entries resolve to their original bottom
boxes. The remaining physical rows contain the public factor tables of that history. -/
theorem originalDescription_resolved
    (known full : Fin (shape T).sites → List (List Factor)) (fs : Fin dir.entries → List Factor)
    (realizes : BoxRoster.Realizes (siteID) (fun v => ((program) v).program.boxes) full)
    (outside : ∀ i, i ∉ Set.range ((old).trans (siteID)) → known i = full i)
    (single : ∀ j, (base (leaf(j)).2).program.boxes = [fs j]) (i : Fin (shape T).sites) :
    (originalBoxes ((old).trans (siteID)) known i).map (Source.factors fs) =
      FinalCell.slots (siteID) (fun v => ((program) v).program.boxes) i :=
  originalBoxes_resolved (old) (siteID) known full _ fs realizes outside
    (fun j => (originalDescription_boxes M rows number bottom base q dir count order j).trans (single j)) i

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryHistoryFinal

/-! # The real cell's stored history and final incidence rows identify its complete directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

open Crossing Shortening CellSparse Packet Packing Packing.Inherited FrozenTape LiveWords SiteWords
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0369 (actual_table)

variable {a C cap d t : ℕ} {R B U V E Orig A : Type}

private theorem inactive (S : Schema R B) (x : Pins R B d → Bool) (siteID : A ↪ Fin a)
    (allOwners : ∀ r ∈ S.rows, x (.inl (r,.inl ())) = true → ∃ v, owner x r = (siteID v).val)
    (j : Fin a) (absent : j ∉ Set.range siteID) : S.selected x j.val = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro r hr active
  obtain ⟨live,key⟩ := Bool.and_eq_true_iff.mp active
  obtain ⟨v,hit⟩ := allOwners r hr live
  exact absent ⟨v,Fin.ext (hit.symm.trans (of_decide_eq_true key))⟩

variable (S : Schema R B) (L : Schema U V) (boxes : Fin a → List (Source.Box Orig))
variable (sh : ∀ r, (S.tags r).length≤cap) (lh : ∀ r, (L.tags r).length≤cap)
variable (priv : Fin (C+1) → E) (rep : Fin (C+1) → List (List E)) (args : E → ℕ)
variable (x : Pins R B d → Bool) (y : Pins U V t → Bool) (cells : Fin a → Fin C) (off box : Fin a → ℕ)
local notation3 "G₀" => directory S L boxes sh lh priv rep args x y cells off box

variable {D n p : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin a) (edgeID : N.Edge ↪ Fin n) (portID : P ↪ Fin p)
variable (state : N.Site → Site)

/-- The native sparse initializer's site-major directory is exactly the
mathematical network directory on every genuine cell. The two actual frozen
tapes provide all records, including empty blocks on unused sparse IDs. -/
theorem placed_directory (c : Fin C) (H : ℕ) (slot : Orig → ℕ) (fs : Orig → List Factor)
    (pub desc ext scratch burst : ℕ) (external : List Bool)
    (historical : S.Image x (siteID.trans Fin.valEmbedding) state)
    (final : L.Section y (siteID.trans Fin.valEmbedding) (FinalCell.binding N cell siteID edgeID portID state))
    (table : ∀ i, (boxes i).map (Source.factors fs) = FinalCell.slots siteID (fun v => (state v).boxes) i)
    (bitBase : ∀ v, off (siteID v)=CellAddresses.siteBase N cell (cell v) siteID (fun z => (state z).size) ⟨v,rfl⟩)
    (boxBase : ∀ v, box (siteID v)=FinalCell.firstBox siteID (fun j => (cells j).val) state v) :
    ((G₀).placed c.castSucc H slot fs pub desc ext scratch burst external).directory =
      FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val ((G₀).reports c.castSucc) := by
  let G := G₀
  let target := FinalCell.directory (fun i => (cells i).val) N cell siteID edgeID portID state c.val (G.reports c.castSucc)
  have bx : (G.cellBoxes c.castSucc).map (Source.factors fs) = target.boxes := by
    rw [FinalCell.directory_boxes,cell_boxes,List.map_flatMap]
    exact actual_table cells c _ _ fun i _ => table i
  have rs : G.cellRecords c.castSucc = target.records := by
    rw [FinalCell.directory_rows,cell_rows]
    apply actual_table
    intro i _
    cases key : Function.partialInv siteID i with
    | none =>
      have absent : i ∉ Set.range siteID := by
        rintro ⟨v,rfl⟩
        rw [Function.partialInv_left siteID.injective] at key
        contradiction
      rw [rows_at_anchor,inactive S x siteID historical.owners i absent,inactive L y siteID final.owners i absent]
      simp [FinalCell.slots,key]
    | some v =>
      have eqn : siteID v=i := (siteID.injective.isPartialInv v i).mp key
      subst i
      rw [rows_at_image S L boxes sh lh priv rep args x y cells off box siteID state _ historical final.atSite v]
      simp [FinalCell.slots,key,bitBase,boxBase]
  change CellSparse.Directory.mk ((G.cellBoxes c.castSucc).map (Source.factors fs)) (G.cellRecords c.castSucc)
    (G.reports c.castSucc) = target
  rw [bx,rs]
  rfl

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingPublishedStages

/-! # Transporting the real boot, dynamic header, and powers images to the padding scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA RoutingISA.CubeHeaderInstall VPVNP.BurstRAM Tally
open TeamContraction.JointHeader TeamContraction.ProcessorSlots

variable {w n d blocks b h K s : ℕ}

/-- The actual boot state and the two native installation results give the published
frame at the verifier. Only primary words, three secondary header cells, and the
one selected divisor must survive the subsequent native stages. -/
theorem Published.of_native_fields {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k, k=0 ∨ k ∈ fixedFields → final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s := by
  constructor
  · have boot := booted.core (0 : Fin 31)
    have same := primaryKept 0 (Or.inl rfl)
    change final (readings pub 0 + 0) = afterBoot (readings pub 0 + 0) at same
    change afterBoot (readings pub 0+0) = pub 1 at boot
    exact (congrArg Fin.val ((by simpa only [Nat.add_zero] using same.trans boot : final (readings pub 0) = pub 1))).trans publicTeam
  · intro j hj
    have retain := primaryKept (31+j.val) (Or.inr hj)
    exact (by simpa only [Nat.add_assoc,readings] using retain : final ((pub 0).val+31+j.val) = afterBoot ((pub 0).val+31+j.val)).trans
      ((booted.extension j).trans (congrFun pins j))
  · exact literal
  · exact (congrArg Fin.val (headerKept 5 (by simp))).trans returnedAxis
  · refine ⟨broadcast.dst,prior,?_⟩
    intro j hj
    exact (congrArg Fin.val (headerKept j (by simp_all))).trans (congrFun returnedHeader _)
  · exact ⟨powerInput,(congrArg Fin.val powerKept).trans (congrFun returnedPowers _)⟩

/-- A complete unchanged primary frame supplies the fixed fields as a special case. -/
theorem Published.of_native {D : ℕ} {L : Pins.Layout} {F : Pins.ProcessorFields L}
    {broadcast : BroadcastFrame} {advice : AdviceLayout} {ref : ReferencePacket w D}
    {pub : Arg → Word w} {bits : List Bool} {registers : Bank w} {afterBoot : Memory w}
    (booted : BootHeaderState F broadcast advice ref pub bits registers afterBoot)
    (P : Pointers) (B : Bootstrap w) (team : ℕ) (axis : Fin (n+1))
    (pins : ref.extension = B.extension d n blocks b h s)
    (literal : ∀ j : Fin 81, ∀ v, P.operand n d b h K s (31+j.val) = some v → (B.old j).val = v)
    (publicTeam : readings pub 1 = team)
    (prior : ℕ → ℕ) (dynamic powers final : Memory w) (powerInput : ℕ → ℕ)
    (returnedHeader : readings dynamic = ((B.stat d n blocks b h s).decoder broadcast.dst).finalImage
      ((B.stat d n blocks b h s).image n (selectorWidth n K h) prior))
    (returnedAxis : readings dynamic ((B.stat d n blocks b h s).header+5) = axis.val)
    (returnedPowers : readings powers = CubePowers.image d P.powers (n+1) powerInput)
    (primaryKept : ∀ k < 112, final (readings pub 0+k) = afterBoot (readings pub 0+k))
    (headerKept : ∀ j ∈ [5,7,8], final ((B.stat d n blocks b h s).header+j) =
      dynamic ((B.stat d n blocks b h s).header+j))
    (powerKept : final (P.powers+axis.val) = powers (P.powers+axis.val)) :
    Published P B pub final team axis d blocks b h K s :=
  of_native_fields booted P B team axis pins literal publicTeam prior dynamic powers final powerInput
    returnedHeader returnedAxis returnedPowers (fun k hk => primaryKept k (by
      rcases hk with rfl | h
      · decide
      · simp [fixedFields] at h
        omega)) headerKept powerKept

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
