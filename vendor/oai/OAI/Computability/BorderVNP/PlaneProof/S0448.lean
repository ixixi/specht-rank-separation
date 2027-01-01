module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0438
public import OAI.Computability.BorderVNP.PlaneProof.S0343
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import OAI.Computability.BorderVNP.PlaneProof.S0440B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSparseProtection

/-! # Physical separation for the sparse serializer's patched task and source rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open VPVNP.BurstRAM CellDispatch
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0441 (batch_regions)

variable (a : SignedTaskArena.Layout) (frame ctl count : ℕ) (owned : ℕ → Owned)
local notation "l" => batchLayout a frame ctl count

private theorem output_windows
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride) (i : ℕ) (hi : i < count) :
    a.fragments.external ≤ (owned i).dest l ∧ (owned i).dest l+(owned i).field.bytes.length ≤ a.fragments.counts ∧
    a.fragments.counts+(owned i).global < a.fragments.limit ∧ a.fragments.limit ≤ (l).tasks := by
  have pos := global i hi
  have size := width i hi
  have last := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt pos)
  rw [Nat.succ_mul] at last
  obtain ⟨low,high⟩ := batch_regions a
  change a.fragments.external ≤ a.fragments.external+(owned i).global*a.fragments.stride ∧ _ ≤ a.fragments.counts ∧ _ < a.fragments.limit ∧ a.fragments.limit ≤ (a.tasks 0 0 0 0).tasks
  change _ ∧ a.fragments.external+(owned i).global*a.fragments.stride+(owned i).field.bytes.length ≤ a.fragments.counts ∧ _ ∧ _
  simp only [FragmentArena.Layout.counts,FragmentArena.Layout.limit] at low ⊢
  omega

/-- Immutable physical input addresses lie below the compact streams, between their
count bank and the typed task table, or beyond all patched task rows. -/
def inputRegion (a : SignedTaskArena.Layout) (count addr : ℕ) : Prop :=
  addr < a.fragments.external ∨
  (a.fragments.limit ≤ addr ∧ addr < (a.tasks 0 0 0 0).tasks) ∨
  (a.tasks 0 0 0 0).tasks+7*count ≤ addr

/-- Every sparse store avoids the complete designated input regions. -/
theorem inputRegion_outside
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    {i addr : ℕ} (hi : i < count) (region : inputRegion a count addr) :
    (owned i).Outside l i addr := by
  obtain ⟨lo,hi',top,tasks⟩ := output_windows a frame ctl count owned global width i hi
  have fc : a.fragments.external ≤ a.fragments.counts := by rw [FragmentArena.Layout.counts]; omega
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  change (_ ∨ _) ∧ addr≠(l).tasks+7*i+2 ∧ addr≠(l).tasks+7*i+3 ∧ addr≠a.fragments.counts+(owned i).global
  change addr < a.fragments.external ∨ (a.fragments.limit ≤ addr ∧ addr < (l).tasks) ∨ (l).tasks+7*count ≤ addr at region
  rcases region with lower | middle | upper <;> omega

/-- Distinct owned global ordinals place every compact byte in its own physical stride.
The two patched external words are the only stores in each real seven-word task row. -/
theorem protected_from_arena (original : ℕ → TypedBatch.Task)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (distinct : Function.Injective (fun i : Fin count => (owned i.val).global))
    (sources : ∀ i < count, ∀ addr, TypedSources (original i) addr → inputRegion a count addr) :
    Protected l owned original := by
  have W := output_windows a frame ctl count owned global width
  have cl : a.fragments.counts < a.fragments.limit := by rw [FragmentArena.Layout.limit]; omega
  have separate (i j : ℕ) (hi : i<count) (hj : j<count) (ne : j≠i) :
      (owned i).dest l+(owned i).field.bytes.length ≤ (owned j).dest l ∨
      (owned j).dest l+(owned j).field.bytes.length ≤ (owned i).dest l := by
    have different : (owned j).global ≠ (owned i).global := fun eq =>
      ne (congrArg Fin.val (distinct (show (fun z : Fin count => (owned z.val).global) ⟨j,hj⟩ =
        (fun z : Fin count => (owned z.val).global) ⟨i,hi⟩ from eq)))
    have earlier (x y : ℕ) (hx : x<count) (less : (owned x).global < (owned y).global) :
        (owned x).dest l+(owned x).field.bytes.length ≤ (owned y).dest l := by
      have hxw := width x hx
      have step := Nat.mul_le_mul_right a.fragments.stride (Nat.succ_le_of_lt less)
      rw [Nat.succ_mul] at step
      change a.fragments.external+(owned x).global*a.fragments.stride+(owned x).field.bytes.length ≤ a.fragments.external+(owned y).global*a.fragments.stride
      omega
    rcases lt_or_gt_of_ne different with first | second
    · exact Or.inr (earlier j i hj first)
    · exact Or.inl (earlier i j hi second)
  constructor
  case scalar =>
    intro i hi j hj k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl | rfl <;> omega
  case bytes =>
    intro i hi k hk j hj ne
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    have disjoint := separate i j hi hj ne
    change (_ ∨ _) ∧ _ ≠ (l).tasks+7*j+2 ∧ _ ≠ (l).tasks+7*j+3 ∧ _ ≠ a.fragments.counts+(owned j).global
    rcases disjoint with less | less <;> omega
  case self =>
    intro i hi k hk
    obtain ⟨_,upper,_,tasks⟩ := W i hi
    change _ ≠ (l).tasks+7*i+2 ∧ _ ≠ (l).tasks+7*i+3 ∧ _ ≠ a.fragments.counts+(owned i).global
    omega
  case counter =>
    intro i hi
    obtain ⟨_,_,top,tasks⟩ := W i hi
    change a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+2 ∧ a.fragments.counts+(owned i).global ≠ (l).tasks+7*i+3
    omega
  case row =>
    intro i hi j hj ne k hk
    obtain ⟨_,upper,top,tasks⟩ := W j hj
    change (_ ∨ _) ∧ (l).tasks+7*i+k≠(l).tasks+7*j+2 ∧ (l).tasks+7*i+k≠(l).tasks+7*j+3 ∧ (l).tasks+7*i+k≠a.fragments.counts+(owned j).global
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hk
    rcases hk with rfl | rfl <;> omega
  case original =>
    intro i hi addr source j hj
    exact inputRegion_outside a frame ctl count owned global width hj (sources i hi addr source)

/-- Both the actual scalar frame and each three-word global call owner are outside all
sparse stores. The owner bank lies between the fragment arena and the seven-word tasks. -/
theorem frame_owners_outside (f : CellDispatch.Frame)
    (global : ∀ i < count, (owned i).global < a.fragments.cells)
    (width : ∀ i < count, (owned i).field.bytes.length ≤ a.fragments.stride)
    (early : frame+112 ≤ a.fragments.external) (calls : f.base=a.before.limit) (cells : f.count ≤ a.cube.cells) :
    (∀ i < count, ∀ j < 112, (owned i).Outside l i (frame+j)) ∧
    (∀ i < count, ∀ j < f.count, (owned i).Outside l i (f.address j)) := by
  have lower : a.fragments.limit ≤ a.before.limit := by
    rw [a.before.footprint]; change a.before.start ≤ _; omega
  refine ⟨fun i hi j hj => inputRegion_outside a frame ctl count owned global width hi (.inl (by omega)),?_⟩
  intro i hi j hj
  apply inputRegion_outside a frame ctl count owned global width hi
  apply Or.inr ∘ Or.inl
  change a.fragments.limit ≤ j*3+f.base ∧ j*3+f.base < a.before.limit+3*a.cube.cells
  omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPublicPhase

/-! # Shared geometry and scalar packet preparation of the finite-field evaluator

The positive branch resolves the original pins and public adaptive profile,
chooses the packet grouping, and performs real two-hop transmission. Each
team then installs the finite scalar words, checks its own selected packet
and singleton rows, and scatters the delivered ends into the owned host cells.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0433 (header_returns)

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- Resolve the checked profile and pins, schedule the selected groups, and
perform actual shared, padded, and relayed bit transfers. -/
def publicPhase (n K h : ℕ) : Code := .block [
  preparePins, Evaluator.epochPlacement, Packing.Directory.ISA.program,
  Evaluator.scheduleGroups n (selectorWidth n K h), Evaluator.route]

/-- Real instructions from the completed transfers to the physical task
directory, with one fixed scalar lookup word per cube table position. -/
noncomputable def openCells (table : TableEntry n b h K s → F) : Code := .block [
  CubeConstants.install (fun e => CubeWord.encode (table e)), TeamRows.ownedGroups n b h K s,
  Padding.verify, HostScatter.program, Packing.BundleDirectory.program, CellControlRows.program]

/-- The public stages return to the next instruction in the enclosing finite evaluator. -/
theorem publicPhase_returns (n K h : ℕ) : (publicPhase n K h).withoutAccept = true := by
  simp only [publicPhase,Evaluator.epochPlacement,Evaluator.scheduleGroups,Evaluator.route,Code.block,Code.withoutAccept,
    header_returns,
    show preparePins.withoutAccept=true by decide,show GeometryAdvice.reconstruct.withoutAccept=true by decide,
    show PrivatePlacement.program.withoutAccept=true by decide,show Packing.Directory.ISA.program.withoutAccept=true by decide,
    show LabelIndex.directoryProgram.withoutAccept=true by decide,show NativeIntervals.prepare.withoutAccept=true by decide,
    show CubePowers.install.withoutAccept=true by decide,show HeaderDecode.program.withoutAccept=true by decide,
    show CubeLengths.minimum.withoutAccept=true by decide,show GroupWeights.checkedSchedule.withoutAccept=true by decide,
    show CellBanks.install.withoutAccept=true by decide,show PairDirectory.directory.withoutAccept=true by decide,
    show Transmission.DataWriter.program.withoutAccept=true by decide,show SharedRows.program.withoutAccept=true by decide,
    show scheduleTable.withoutAccept=true by decide,show checkPadding.withoutAccept=true by decide,
    show checkRelays.withoutAccept=true by decide,show transmitRanges.withoutAccept=true by decide,Bool.and_self]

/-- The cell-input producer reaches its continuation even for a zero-valued
scalar at an otherwise valid cube table position. -/
theorem openCells_returns (table : TableEntry n b h K s → F) : (openCells table).withoutAccept = true := by
  simp only [openCells,Code.block,Code.withoutAccept,(CubeConstants.install_unsigned _).2,TeamRows.ownedGroups_returns,
    show Padding.verify.withoutAccept=true by decide,show HostScatter.program.withoutAccept=true by decide,
    show Packing.BundleDirectory.program.withoutAccept=true by decide,show CellControlRows.program.withoutAccept=true by decide,
    Bool.and_self]

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEnrichedSewnTagModels

/-! # The actual signed private programs at the exterior-sewn grid

The old edge names occupy the first directory segment. Each new partner
interval uses its four-slot ordinal, and each grouped literal or pin lane
uses the team-major free-port order. The complete signed tags at each
retained host are read from its birth program on the restored old input.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew

open Crossing Shortening Cover Adaptive Packing Packing.DeckGrid
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter
open PublicCapacity CellEntries TeamContraction ParseBatch Inherited
open scoped BigOperators Classical BorderVNP.Epoch.Cube

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

universe u

variable {D m start T : ℕ} [NeZero D] {K E : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {W : ℕ → Type} [∀ t, Fintype (W t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r t pins link inner n copies : ℕ} {Edge : Type} (G : Wiring R r t pins link inner n Edge)
    (axes gridDepth : ℕ) (order : Fin (GridHosts.tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2)))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {deep : S.floor+1+S.drop*T ≤ start} (count : (fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (GridHosts.tileCount axes gridDepth))
      (fun _ => copies*GridHosts.inputBlockWidth r n axes gridDepth) shape W j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid G axes gridDepth order position).groupedRepeat
      (fun _ : Fin (GridHosts.tileCount axes gridDepth) => GridHosts.inputBlockWidth r n axes gridDepth)
      order copies)

local notation "tiles" => GridHosts.tileCount axes gridDepth
local notation "block" => GridHosts.inputBlockWidth r n axes gridDepth
local notation "params" => fieldSewParams G axes gridDepth
local notation "state" q => Subtype.val (ProfileSum.term (packHistory bottom (Machine.epoch M) T) q)
local notation "network" q => Pack.layout (flattenPack T (EnrichedOuter.State.pack (state q)))
local notation "hosts" q => enrichedBlockHosts G axes gridDepth order position count M bottom installed q
local notation "sewn" q => enrichedSewnLayout G axes gridDepth order position count M bottom installed q

variable {np : ℕ} (oldPort : (Fin ((fan S)^T) × Fin (GridHosts.tileCount axes gridDepth)) ↪ Fin np)
variable (hp : (fieldSewParams G axes gridDepth).Valid) (q : (packHistory bottom M.epoch T).Index)
variable (progs : Site.Programs (flattenPack T ((packHistory bottom M.epoch T).term q).val.pack).layout)

/-- The retained program on each actual sewn host. Its last stage uses the
native old-edge, new-wire and grouped free-port directories. -/
noncomputable def enrichedSewnPrograms : Site.Programs (sewn q) :=
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  SewnField.sewnPrograms (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs

variable {Team Param Gadget Hidden : Type} [Fintype Team] [Fintype Param] {exp : ℕ}
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (base : Hidden → Tracked Team Param Gadget exp bottom.val.pack.layout)

/-- Enumerate the nested original team owners of the tagged terminal. -/
noncomputable local instance teamFinite {j : ℕ} : Fintype (Port (fan S) Team j) := Replay.batchFinite (fan S) Team j

/-- For every local assignment of a sewn site, including assignments on cut
cables, the tagged entry has its true ordered observation fiber and scalar
counts at that site's unchanged birth predicate. -/
theorem enrichedSewnTagModels (z : Fin ((fan S)^T) → Hidden) (number : Gadget ↪ ℕ)
    (pred : (network q).Site → (ℕ → Bool) → Prop)
    (model : Site.Programs.TagModels (network q) (state q).rows.edge oldPort progs
      (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat.tags number pred) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed oldPort hp q progs)
      (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z).tags
      number pred := by
  let h := hosts q
  let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
  let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
  exact SewnField.sewnTagModels (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    (FieldExport.mergedEdges params hp (state q).rows.edge) finProdFinEquiv.toEmbedding progs _ number pred model

/-- Each unary power position keeps its owner. At every independent local
assignment the old and sewn host read the same full entry and the same
selected powers, on the incidence vector reconstructed in native row order. -/
theorem enrichedSewn_hostReads (z : Fin ((fan S)^T) → Hidden) :
    let old := (EnrichedOuterReplay.terminal M y hy pos bottom base q z).flat
    let final := enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z
    let h := hosts q
    let room := GridHosts.gridRoom G (show 0 < tiles from Fintype.card_pos)
    let lane := GridHosts.groupedLane G tiles Fintype.card_pos ((fan S)^T) copies count
    let edge := FieldExport.mergedEdges params hp (state q).rows.edge
    let read := SewnField.sewnRead (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
      (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
      edge finProdFinEquiv.toEmbedding
    final.words.site = old.words.site ∧ ∀ v wire port, ∃ oldWire oldInput,
      (∀ k, (read v k).elim false (inputWords (sewn q) edge finProdFinEquiv.toEmbedding v wire port) =
        inputWords (network q) (state q).rows.edge oldPort v oldWire oldInput k) ∧
      final.tags v wire port = old.tags v oldWire oldInput ∧
      final.words.selected v wire port = old.words.selected v oldWire oldInput := by
  intro old final h room lane edge read
  refine ⟨rfl,fun v wire port => ?_⟩
  obtain ⟨inputs,tags⟩ := SewnField.sewnRead_table (network q) lane h.bundle (fun _ : FreeBlock R tiles => block)
    (freeLane hp.block room) h.groupOwner (h.groupAligned hp.block room) (state q).rows.edge oldPort
    edge finProdFinEquiv.toEmbedding old.tags v wire port
  exact ⟨_,_,inputs,tags,rfl⟩

attribute [-instance] teamFinite
attribute [local instance] BorderVNP.Epoch.Round.portFintype

/-- From the birth programs on the original grid, the entire attained
history and the exterior sewing preserve their independently chosen work
at the real physical host of each leaf. -/
theorem terminalSewnTagModels (rows : ∀ j hj, (M j hj).F.SiteRows) {capacity : ℕ → ℕ}
    (ports : ∀ j, Port (fan S) (Fin tiles) j ↪ Fin (capacity j))
    (layout : ∀ j hj, (M j hj).FieldRows (rows j hj) (ports j) (ports (j+1)))
    (number : Gadget ↪ ℕ) (seedPrograms : Site.Programs bottom.val.pack.layout)
    (condition : Hidden → bottom.val.pack.layout.Site → (ℕ → Bool) → Prop)
    (seed : ∀ h, Site.Programs.TagModels bottom.val.pack.layout bottom.val.rows.edge (ports 0)
      seedPrograms (base h).tags number (condition h)) (z : Fin ((fan S)^T) → Hidden) :
    Site.Programs.TagModels (sewn q) (FieldExport.mergedEdges params hp (state q).rows.edge)
      finProdFinEquiv.toEmbedding
      (enrichedSewnPrograms G axes gridDepth order position count M bottom installed (Flat.portRows T (ports T)) hp q
        (M.terminalPrivatePrograms rows (number ∘ pos) bottom seedPrograms q))
      (@Tracked.tags _ _ _ (Port (fan S) Team T) Param Gadget (Replay.batchFinite (fan S) Team T) inferInstance exp _
        (enrichedSewnTerm G axes gridDepth order position count M bottom installed y hy pos base hp.block q z))
      number (Site.Programs.carryPred (enrichedOuterHosts M bottom q).site (fun v => condition (z v.1) v.2)) := by
  apply enrichedSewnTagModels
  exact M.terminalPrivatePrograms_tagModels rows ports layout y hy pos number bottom seedPrograms base condition seed q z

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCoreDirectory

/-! # Shared physical coordinates for a signed column on a fixed public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.Inherited
open scoped Classical

/-- The private sites, rows, live slots, and team scheduler shared by the
public preparation and the path decoder. A concrete signed history computes
all fields from its retained rows and its physical packet. -/
structure CoreDirectory {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (n d blocks b h K r : ℕ) where
  /-- Public reduced cells, including empty cells. -/
  cells : ℕ
  /-- Padded row directories of the terminal machine. -/
  siteRows : ℕ
  /-- Padded number of cable directory entries. -/
  edgeRows : ℕ
  /-- Padded number of external word identifiers. -/
  portRows : ℕ
  /-- Cell ordinal of each present site. -/
  cell : N.Site → Fin cells
  /-- Public sparse names of each present site, cable and external word. -/
  siteID : N.Site ↪ Fin siteRows
  /-- Address of a retained cable. -/
  edgeID : N.Edge ↪ Fin edgeRows
  /-- Address of a placed external word. -/
  portID : P ↪ Fin portRows
  /-- Actual private program, including retained original work ranges. -/
  programs : Site.Programs N
  /-- Team charged for each group on the chosen selectors. -/
  owners : (Packet n d blocks → Selector n K h) → Fin d → Fin (r+1)
  /-- Occupied live slots in the publicly allocated padded block rectangle. -/
  slot : LiveBit N cell ↪ Slot n d blocks (h*b)

namespace CoreDirectory

variable {D n d blocks b h K r : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
    (B : CoreDirectory N n d blocks b h K r)

/-- The routed cube bits after the two actual endpoint padding tests. -/
abbrev Route (symbols : ℕ) := {u : Routed (b:=b) (s:=symbols) B.owners // RoutedPins N B.cell B.owners B.slot u}

/-- Arbitrary guessed original wires and proposed retained work bits before the cell checks. -/
abbrev Bank := (c : Fin B.cells) → Fin (externalBase N B.cell c (placedSize N B.programs)) → Bool

/-- Read owners on occupied sparse rows. Empty row addresses have no private cells. -/
noncomputable def owner (i : Fin B.siteRows) : ℕ := ((Function.partialInv B.siteID i).map (fun v => (B.cell v).val)).getD 0

@[simp] theorem owner_site (v : N.Site) : B.owner (B.siteID v) = (B.cell v).val := by
  simp [owner,Function.partialInv_left B.siteID.injective]

/-- At a fixed raw pin the guard tests the routed endpoint bits and each
original ordered factor check on the same local bank. The report count
addresses enter when a returning report is checked against its observations. -/
def Guard {symbols : ℕ} (pin : Ports bits) (x : B.Route symbols × B.Bank) : Prop :=
  GuardedCores N B.cell B.siteID B.edgeID B.portID B.programs B.owners B.slot pin B.owner (fun _ => []) x.1.val x.2

end CoreDirectory
end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
