module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0483
public import OAI.Computability.BorderVNP.PlaneProof.S0508
public import OAI.Computability.BorderVNP.PlaneProof.S0488B
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0509
public import OAI.Computability.BorderVNP.PlaneProof.S0506

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsSparseReadback

/-! # Physical sparse inputs through the fragment, task and supplemental stores

The native bucket provides each row's true starting triple and span count.
The typed task and supplemental writers preserve these arrays, the compact
six-word headers, and the original cell bits and report suffix. All uses of
the bucketed memory below refer to this same emitted stream.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena
open DiagonalTallyAllocation TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0508 (ordered_stop)

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
local notation "B" => a.fragments.bucket (List.length (f.stream (readings orig)))
local notation "tag" => f.bucketTag fit B rfl cells
local notation "quad" => f.bucketRow (readings orig) B rfl

/-- The two real consecutive fragment program outputs in the signed allocation. -/
structure SparseEmission (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (fit : f.Fits w (readings orig)) (cells : a.fragments.cells=f.cells) where
  /-- State immediately after the fragment emitter. -/
  middle : NatState
  /-- Registers returned by the stable bucket program. -/
  bank : Bank w
  /-- Word RAM returned by the same stable bucket program. -/
  output : Memory w
  image : middle.mem=f.image (readings orig)
  result : FragmentBucket.Result (a.fragments.bucket (f.stream (readings orig)).length)
    (f.bucketTag fit (a.fragments.bucket (f.stream (readings orig)).length) rfl cells)
    (fun i => fieldValue (f.bucketRow (readings orig) (a.fragments.bucket (f.stream (readings orig)).length) rfl i))
    middle (.ofWords bank output)
  quads : f.quads=a.fragments.quads
  cables : f.host.count=a.cube.cables
  raw : f.count≤a.cube.maxRows

variable (e : SparseEmission a f orig fit cells)
include e

/-- The two genuine cable passes and the raw directory fit the single reserved capacity. -/
theorem SparseEmission.capacity : (f.stream (readings orig)).length≤a.fragments.capacity := by
  have size := stream_length f.host (readings orig) (fun c => readings orig (f.supplied+c))
    ((List.range f.count).map (f.row (readings orig)))
  simp only [List.length_map,List.length_range] at size
  change (f.stream (readings orig)).length≤2*f.host.count+f.count at size
  rw [e.cables] at size
  change _ ≤ 2*a.cube.cables+a.cube.maxRows+1
  have := e.raw; omega

/-- A word outside the fragment reservation, except for control 29, is unchanged
by both native programs. This includes previously published six-word rows above it. -/
theorem SparseEmission.original (addr : ℕ) (clear : addr≠f.control+29)
    (outside : addr<a.fragments.start ∨ a.fragments.limit≤addr) : readings e.output addr=readings orig addr := by
  let l := a.fragments
  have ordered : l.start ≤ l.pairs ∧ l.pairs+2*l.cells ≤ l.triples ∧ l.triples+3*l.capacity ≤ l.cursors ∧
      l.cursors+l.cells ≤ l.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]
    omega
  have size := e.capacity
  change (f.stream (readings orig)).length≤l.capacity at size
  have old : readings e.output addr=e.middle.mem addr := by
    apply e.result.other addr
    · change addr<l.pairs ∨ l.pairs+2*l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.triples ∨ l.triples+3*(f.stream (readings orig)).length ≤ addr
      change addr<l.start ∨ l.limit≤addr at outside; omega
    · change addr<l.cursors ∨ l.cursors+l.cells ≤ addr; change addr<l.start ∨ l.limit≤addr at outside; omega
  rw [old,e.image,Layout.image,Function.update_of_ne clear]
  apply Packing.BottomReports.Writer.write_outside
  rw [quadWords_length,e.quads]
  change addr<l.start ∨ l.start+4*(f.stream (readings orig)).length≤addr
  rcases outside with h|h
  · exact .inl h
  · apply Or.inr
    have pair : l.start+4*l.capacity=l.pairs := rfl
    change l.limit ≤ addr at h; omega

/-- The true occupied triple subarray of a chosen cell lies inside the allocated table. -/
theorem SparseEmission.triples_bound (data : ℕ → ℕ → Bool) (c : Fin a.fragments.cells) :
    FragmentBucket.start tag c.val + (spans (f.stream (readings orig)) data c.val).length ≤ a.fragments.capacity := by
  have h := (Layout.bucket_header fit B rfl cells data c e.result).2
  have len := (e.result.counts c).symm.trans h
  rw [←len]
  change FragmentBucket.start tag c.val+FragmentBucket.count tag c ≤ a.fragments.capacity
  rw [←FragmentBucket.start_step tag c]
  exact (FragmentBucket.start_le_rows tag (Nat.succ_le_of_lt c.isLt)).trans e.capacity

variable {team frame offsets ctl live ports : ℕ} {Site : Type}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)
include x place

/-- Controller operands surviving the native emitter and stable bucketer are
read in the chronological supplemental output, including the newly emitted count. -/
theorem SparseEmission.loaded (control : f.control=ctl) (fields : (R).toLayout.Fields (src))
    (controls : ∀ j : Fin 37, (O) (ctl+j.val)=a.controls j.val) :
    (batchLayout a frame ctl ((R).before (src) (R).cells)).Loaded (readings x.memory) := by
  apply x.loaded_in_arena a place fields
  intro k hk
  have order := a.sparse_order place.cells
  have before := place.beforeBank
  have small := k.isLt
  exact (e.original _ (by rw [control]; omega) (.inl (by omega))).trans (controls k)

/-- Both writers preserve the populated native fragment arrays and each actual
receiving bank, irrespective of the shapes of the other teams' sparse arguments. -/
theorem SparseEmission.patch_region (addr : ℕ) (lo : a.cube.cellBank≤addr) (hi : addr<a.fragments.limit) :
    readings x.memory addr=(src) addr := by
  have order := a.sparse_order place.cells
  have merged : addr < (R).merged := hi.trans_le order.2.2.1
  apply x.original _ (.inr (place.sortedBank.trans lo)) (.inl merged)
  have call : (R).merged ≤ (R).calls := (a.task_bounds team frame offsets ctl).1
  have tasks : (R).merged ≤ (R).tasks := (a.task_bounds team frame offsets ctl).2.1
  have before := place.beforeBank
  have head := place.beforeControl
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

/-- All six native words at a valid compact ordinal survive the subsequent
fragment, task, and supplemental passes. -/
theorem SparseEmission.six_word (control : f.control=ctl) {i k : ℕ} (hi : i<a.cube.cells) (hk : k<6) :
    readings x.memory (a.before.six+6*i+k)=(O) (a.before.six+6*i+k) := by
  let addr := a.before.six+6*i+k
  have order := a.sparse_order place.cells
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have above : a.fragments.limit≤addr := by dsimp only [addr]; omega
  have bank : a.cube.cellBank≤addr := by omega
  have ctlLo := place.beforeBank
  have frameLo := place.beforeControl
  have srcWord := e.original addr (by rw [control]; omega) (.inr above)
  apply Eq.trans _ srcWord
  have full : (R).merged+(R).cells≤addr := by change a.before.merged+a.cube.cells≤addr; dsimp only [addr]; omega
  apply x.original addr (.inr (place.sortedBank.trans bank)) (.inr full)
  have last : addr < a.before.limit := by dsimp only [addr]; omega
  have calls : (R).calls=a.before.limit := rfl
  have tasks : a.before.limit ≤ (R).tasks := Nat.le_add_right ..
  change ¬(((R).tasks≤addr ∧ _) ∨ (∃ c<(R).cells,addr=(R).calls+3*c) ∨ addr=frame+90)
  rintro (⟨_,_⟩|⟨c,_,_⟩|_) <;> omega

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOwnedOpen

/-! # Opening inputs on a genuine returned host memory

The host reads the initial geometry and the two physical directory columns
through the observed native history. These true words and the actual padded
source embedding suffice for the fixed host program and its concrete output
intervals. Together with the earlier geometry's marked bundle certificate
and signed controls this gives the full four-stage opening precondition.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube BorderVNP.Crossing Physical NativeIntervals HostAddress
open RoutingISA RoutingISA.Evaluator Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs VPVNP.MotifBase

variable (a : CubeArena.Layout) (frame : ℕ) (mem : ℕ → ℕ) (w : ℕ)
local notation "H" => HostScatter.Layout.fromFrame frame mem

/-- Verified numerical state of the host program and the genuine receiving-cell bounds. -/
structure HostReady : Prop where
  fits : (H).Fits w mem
  pointer : mem (frame+72)=a.hostDirectory
  banks : ∀ c<a.cells, mem (a.hostDirectory+2*c+1)=a.cellBank+c*a.cellStride
  ends : ∀ i < (H).count, ∀ side, (H).Owned mem i side →
    (H).cell mem i side < a.cells ∧ mem ((H).relative+2*i+side.toNat)+(H).width mem i ≤ a.cellStride

variable {D v n d k geometryBits J A origin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network D P bits) (cell : N.Site → Fin a.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin v) (edgeID : N.Edge ↪ Fin a.cables) (portID : P ↪ Fin n)
variable (F : Fields v a.cables n a.cells d k geometryBits σ) {x : σ → Bool} {old : Fin J → Fin v} {ports : Fin A → Fin n}
variable {il : NativeIntervals.Layout} {previous dir : ℕ → ℕ} {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin a.cells → Label (a.n+1) a.header.d} {hz : a.header.d^(a.n+1)=il.alphabet}
variable (data : HostScatter.ResidentRows (HostScatter.Layout.fromFrame frame mem) il previous dir mem a.n a.header.d a.header.blocks a.b a.h a.K a.s)
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode a.n a.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ a.header.blocks*(a.h*a.b))

include data rows interval cap in
/-- On the genuine distributed return, the geometry certificate is used at the
preceding profile's memory. The host-bank words are obtained from the observed
cell writer, and the real routing table's source and ordinal bounds come from
the packed slot embedding of the original crossing edge. -/
theorem host_ready_of_retention {initial written : ℕ → ℕ} (keep : HostRetention a frame initial written mem)
    (rep : Represents N cell aux siteID edgeID portID F x) (codes : ∀ c, (F.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ a.cellStride) {geometry : ℕ → ℕ}
    (header : Header frame origin a.cables a.cells J initial) (image : Image F old ports x origin geometry)
    (previousGeo : ∀ z, origin ≤ z → z < origin+5*a.cables → initial z=geometry z)
    (start : frame+112 ≤ origin) (before : origin+5*a.cables ≤ a.header.header)
    (words : HostWords a frame mem) (packet : (H).packets=a.header.packetBase) (single : (H).singles=a.singleBank)
    (radix : 0<a.header.d) (width : 0<a.h*a.b) (room : a.stop < 2^w)
    {controls teams : ℕ} (axis : Fin (a.n+1)) {profile : ℕ → ℕ}
    (entry : NativeEntry a frame controls axis teams profile initial written) : HostReady a frame mem w := by
  obtain ⟨scheduled,_,directory⟩ := entry.image
  have readGeo (z : ℕ) (lo : origin ≤ z) (hi : z < origin+5*a.cables) : mem z=geometry z :=
    (keep.geometry start z lo (hi.trans_le before)).trans (previousGeo z lo hi)
  have hdr := keep.header header
  have ends := host_ends_geometry a frame mem N cell aux siteID edgeID portID F rep codes fieldRoom supplyRoom hdr image readGeo
  have fit := host_fits_of_publication a frame mem N cell aux siteID edgeID portID F data rows interval cap rep codes
    fieldRoom supplyRoom hdr image readGeo before words packet single radix width room axis directory keep.banks
  exact ⟨fit,words.cells,fun c hc => by rw [Nat.mul_comm 2 c,keep.banks c hc]; exact (directory.hostRows c hc).2,ends⟩

end FiniteEvaluator.CubeAllocation

namespace RoutingISA.SignedTaskArena

open Packing BottomReports BorderVNP.Cube FiniteEvaluator

variable (t : Layout) {team frame offsets control live ports bundles b w : ℕ}
variable (owner : Fin bundles → Fin t.cube.cells) (header : Fin bundles → BottomReports.BundleHeader)
local notation "H" => t.openInputs team frame offsets control live ports bundles b owner header

/-- The host's actual readback and the signed profile's input fields yield the
two complete preconditions for both directions of the physical opening suffix. -/
theorem Layout.owned_open_ready {initial written mem : ℕ → ℕ}
    (keep : CubeAllocation.HostRetention t.cube frame initial written mem)
    (host : CubeAllocation.HostReady t.cube frame mem w)
    (fields : t.OpenFields team frame offsets control live ports bundles initial)
    (controls : ∀ i : Fin 37, initial (control+i.val)=t.controls i.val)
    (room : t.OpenRoom frame offsets control live ports bundles (2^b) w)
    (bank : t.p.bundleInverse=t.p.bundlePayload+2^b)
    (sort : BundleSort.SectionSpec room.markers owner header initial t.p.bundlePayload)
    (first : frame+112 ≤ control) (payload : control ≤ t.p.bundlePayload)
    (padding : Padding.HeaderFits w frame mem) (padFit : (Padding.Layout.fromFrame frame mem).Fits w mem) :
    OpenSuffix.Ready (H) frame mem w ∧ OpenSuffix.Placement (H) t.cube t.before frame mem := by
  have dest := CubeAllocation.host_dest t.cube frame mem host.pointer host.banks host.ends
  exact ⟨t.ready_of_resident owner header fields controls room bank sort keep.open_frame (keep.geometry first)
    payload padding padFit host.fits (fun i hi side own => (dest i hi side own).1),
    host.pointer,host.banks,host.ends,rfl,rfl,rfl,rfl⟩

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalProducedRoster

/-! # Occupied task rows on the physical signed sparse argument source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CellPacket CellPacket.Supplement.Batch TypedTaskBuilder

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    {Site : Type}

/-- The occupied rows and disjoint memory intervals of a native task source.
All equalities specify physical data produced by the builder and sparse writer. -/
structure ProducedRoster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (src : SparseCallInput pub m) : Prop where
  fields : l.toLayout.Fields raw
  room : l.toLayout.Room raw w
  span : ∀ c < l.cells, raw (l.sorted+l.padded+(l.stops+c))-raw (l.sorted+l.padded+c)-1=3*((p c).parts.length+3)
  frameLow : l.frame+16≤l.sorted ∧ l.frame+16≤l.merged
  callsHigh : l.sorted+l.padded≤l.calls ∧ l.merged+l.cells≤l.calls
  merge : src.merge=(fun i => (produced l raw p geom extra i).cell)
  count : src.count=l.before raw l.cells
  layout : src.layout=SparseExterior.batchLayout a l.frame l.control src.count
  globals : ∀ i < src.count, (src.owned i).global<a.fragments.cells
  widths : ∀ i < src.count, (src.owned i).field.bytes.length≤a.fragments.stride
  early : l.frame+112≤a.fragments.external
  /-- Physical starts of the compressed tasks' call, scratch and burst arrays. -/
  taskArena : l.toLayout.Arenas raw w src.tasks

/-- Every source obtained by the native supplemental and compressed-row constructor
has the roster it actually encoded. Compact ordinals are decoded in the original
global order by the task producer. -/
theorem SparseCallInput.ofOwned_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  refine ⟨fields,room,span,⟨by omega,by omega⟩,callsHigh,rfl,rfl,rfl,?_,?_,early,arenas⟩
  · intro i hi
    have h := (global_spec l.toLayout raw hi).1
    change (cells (globalCell l.toLayout raw i)).global<a.cube.cells
    rw [global _ h (global_spec l.toLayout raw hi).2.1,←cellCount]
    exact h
  · intro i hi
    exact extent _ (global_spec l.toLayout raw hi).1 (global_spec l.toLayout raw hi).2.1

/-- The same compact global ordinals for a fully populated source array. -/
theorem SparseCallInput.ofProduced_roster (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record) (cells : ℕ → SparseExterior.Owned)
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    ProducedRoster a l raw p geom extra (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields
      room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo
      controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwned_roster a l raw p geom extra cells

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSeedRead

/-! # Exact signed terminal readback from the augmented public seed -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds

/-- Every real choice of the nested processor history returns the terminal
geometry and both site widths, and every saved site has its exact ordered
immutable records in the same numbered terminal packet. -/
theorem frozen_terminal_read (room : 2*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory seed₀ (compiled).machine.epoch T).Index) :
    let a := ((packHistory seed₀ (compiled).machine.epoch T).term q).val
    let y := output steps T le_rfl (repeatLeaf (fan S) source T) x ((compiled).machine.packBits seed₀ T le_rfl q)
    let p := (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
    (y ∘ Sum.inl) ∘ Sum.inl = a.words ∧
      (∀ b, Covers a.rows.flatten.site (fun v => if b then (p v).program.size else (p v).program.work)
        (assignedColumn b) (y ∘ Sum.inl)) ∧
      (ProgramSchemas.epoch S (d+1) w fmt T).schema.Image (y ∘ Sum.inr)
        (a.rows.flatten.site.trans Fin.valEmbedding) (fun v => (p v).program) := by
  have widths := plan.frozenLeaf_ports G order position table x
  have b := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have pos : 0 < S.publicProgramFactor^T := Nat.pow_pos (by unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor epochRecordFactor; positivity)
  have small := (Nat.le_mul_of_pos_left mass pos).trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))
  have read := (plan.frozenStart_reads G order position σ (small.trans_lt room) W tag sites edges ports table x).2
  exact (compiled).terminal_tape_read fmt header key wr hm seeds number mass source x seed₀ old₀ widths.1 room hook
    widths.2 b ⟨read.1,read.2⟩ q

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenDirectoryExtent

/-! # Extent of the five directory fields in the signed geometry output -/

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open CellPacketGeometry LiveWords Packing.RoutingOutputs Retained

/-- The descriptor-bank base, its two size fields, and both appended bundle
bank bases fit within the output extent of the frozen packet. -/
theorem frozenPacketDirectories_extent {E I Orig : Type} {slots cells : ℕ}
    (tpl : Template E I Orig slots (cells+1)) (origin cables originals live bundleBits : ℕ) :
    let dirs := frozenPacketDirectories tpl origin cables originals live bundleBits
    let outputs := TerminalCells.signedGridOutputCount cables cells originals live 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^bundleBits+2^bundleBits)
    dirs.sorted ≤ origin+outputs ∧ dirs.padded ≤ origin+outputs ∧
      dirs.stops ≤ origin+outputs ∧ dirs.bundlePayload ≤ origin+outputs ∧ dirs.bundleInverse ≤ origin+outputs := by
  dsimp only
  obtain ⟨sorted,padded,stops,payload,inverse⟩ := frozenPacketDirectories_locations tpl origin cables originals live bundleBits
  have packet : packetBase origin cables cells originals live 37+Total tpl.publicDepth tpl.chunkDepth =
      origin+TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth) := payload
  have marker : cells+1+3*tpl.chunkLabels.length ≤ 2^tpl.chunkDepth :=
    (Nat.le_add_right _ (cells+1)).trans (Nat.le_pow_clog (by decide : 1 < 2) _)
  rw [sorted,padded,stops,payload,inverse]
  let ordinary := TerminalCells.signedGridOutputCount cables cells originals live 37 (Total tpl.publicDepth tpl.chunkDepth)
  have extend : origin+ordinary ≤ origin+(ordinary+(2^bundleBits+2^bundleBits)) :=
    Nat.add_le_add_left (Nat.le_add_right _ _) _
  have prim : descriptorBank (packetBase origin cables cells originals live 37) tpl.publicDepth ≤ origin+ordinary := by
    rw [←packet]
    exact Nat.add_le_add_left (Nat.le_add_right _ _) _
  have pad : 2^tpl.chunkDepth ≤ origin+ordinary := by
    rw [←packet]
    exact (Nat.le_add_right _ _).trans ((Nat.le_add_left _ _).trans (Nat.le_add_left _ _))
  refine ⟨prim.trans extend,pad.trans extend,(marker.trans pad).trans extend,extend,?_⟩
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.add_le_add_left (Nat.le_add_right _ _) _) _

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
