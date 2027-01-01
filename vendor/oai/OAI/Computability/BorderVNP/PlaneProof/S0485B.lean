module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0475
public import OAI.Computability.BorderVNP.PlaneProof.S0427B
public import OAI.Computability.BorderVNP.PlaneProof.S0282
public import OAI.Computability.BorderVNP.PlaneProof.S0478
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0250
public import OAI.Computability.BorderVNP.PlaneProof.S0351

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenRoutingNames

/-! # The actual original and grouped source addresses of the signed profile return

The static slot ownership uses the row numbers of the selected seed before
the profile is known. The single protected box at each such original slot
is exactly the ordered factor list printed in that seed's private tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar EnrichedOuter TeamScales
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies header Q : ℕ} (plan : SeedPlan S n r d T copies header Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {key : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G order position W tag sites edges ports table x
local notation3 (prettyPrint := false) "geometry" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "seed" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geometry
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "original" v => W.seedStored position tag sites edges ports channels groups v

variable (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)
    (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := (fan S)^T*tiles}
local notation3 (prettyPrint := false) "state" => ((packHistory leaf plan.compiled.machine.epoch T).term q).val
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation3 (prettyPrint := false) "hosts" => originalDescriptionRows plan.compiled.machine leaf q publicDir rfl order

/-- The static old-row table used by the emitter is exactly the array of
physical rows of the original sites retained by this attained history. -/
theorem frozen_original_pins :
    (@TerminalCells.originalPins ((fan S)^T) tiles (boundaryShape S (d+1) T).sites sitePos offs) =
      (state).rows.site ∘ hosts := by
  funext j
  exact TerminalCells.originalDescription_selector publicDir plan.compiled leaf rfl order (fun _ => rfl)
    ((Boundary.seedState_rows S G d order position copies table geometry).1) q sitePos j

variable {R m₂ C d₂ k₂ w₂ : ℕ} {Z : Type} [Fintype Z] (F : Packing.CellAddressCircuit.Fields (boundaryShape S (d+1) T).sites m₂
    ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) C d₂ k₂ w₂ Z)
    (z : Z → Bool) (origin : ℕ) (mem : ℕ → ℕ)

local notation "port" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding

/-- The runtime writer receives the real old sites and all actual grouped
ports from the same native output; coordinates of the live source are the
row-major pair of the team and its original grid tile. -/
theorem frozen_routing_image
    (source : RoutingOutputs.Image F (@TerminalCells.originalPins ((fan S)^T) tiles _ sitePos offs) id z origin mem) :
    let live := Function.Embedding.refl (Fin (R+1) × Fin tiles)
    RoutingOutputs.Image F ((state).rows.site ∘ hosts) (port ∘ live ∘ finProdFinEquiv.symm) z origin mem := by
  intro live
  rw [←plan.frozen_original_pins G order position W tag sites edges ports table x q dir sitePos]
  have same : (port ∘ live ∘ finProdFinEquiv.symm) = id := by funext a; exact finProdFinEquiv.apply_symm_apply a
  rwa [same]

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedCanonicalInput

/-! # Accepted group capacities on each real return from label selection -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube CubeHeaderInstall

/-- Inputs used by the signed writer schedule on an honest, already published
physical table. The budget refers to the memory reached by the native prefix. -/
structure CanonicalInput {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (f : BroadcastFrame) (a : CubeArena.Layout) (ext : Fin 81 → Word w) (raw : List Bool)
    (R X index : ℕ) (reg : Bank w) (m : Memory w) : Prop where
  /-- The copied public broadcast and reference operands. -/
  boot : BootPins pub f ext raw m
  /-- Sparse endpoints, arithmetic and scratch room for label selection. -/
  fit : LabelPrefixFits (pub 0).val w (readings m)
  /-- Number of physical cells in the published frame. -/
  cells : readings m ((pub 0).val+11) = a.cells
  /-- The physical budget holds on every returned selected memory. -/
  guard : ∀ {tr mid selected}, Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
    reg m tr mid selected →
    let input := powerHeaderImage a f.dst (readings selected)
    let wl := weightLayout a (pub 0).val index
    (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input

/-- The two public selection passes have unique returned memory, so a capacity
proof on one reached state covers every native return. -/
theorem canonicalInput_of_selected {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {f : BroadcastFrame} {a : CubeArena.Layout} {ext : Fin 81 → Word w} {raw : List Bool}
    {R X index : ℕ} {reg : Bank w} {m selected : Memory w} {tr mid}
    (boot : BootPins pub f ext raw m) (fit : LabelPrefixFits (pub 0).val w (readings m))
    (cells : readings m ((pub 0).val+11) = a.cells)
    (run : Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg m tr mid selected)
    (bounds : let input := powerHeaderImage a f.dst (readings selected)
              let wl := weightLayout a (pub 0).val index
              (∑ j ∈ Finset.range a.header.d, wl.weight input j) < 2^w ∧ capacities wl (teamLayout a R) X input) :
    CanonicalInput pub mac f a ext raw R X index reg m := by
  refine ⟨boot,fit,cells,?_⟩
  intro es t mt other
  obtain ⟨_,_,rfl⟩ := other.unique_of_deterministic (by decide) run
  exact bounds

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCoreMeanPairCapacity

/-! # The capacity of the original native rows on a selected signed history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP
open VPVNP.ParseGrammar EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pins link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "C" => plan.compiled
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "budget" => boundaryBudget S mass
local notation3 (prettyPrint := false) "word₀" => 60*logWidth r (k+1)
local notation3 (prettyPrint := false) "seedBlock" => GridHosts.inputBlockWidth r (k+1) axes d
local notation3 (prettyPrint := false) "seedCap" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation3 (prettyPrint := false) "desc" => seedDescriptionWidth (k+1) r axes d (header*logWidth r (k+1)) (BottomGridBank.bodyBudget seedCap)

variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
    (y : e.Entry → E) (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "baseProg" => Boundary.wiredSeedStatePrograms S W position code sites edges ports copies table words
local notation3 (prettyPrint := false) "source" => EnrichedTape.base (Gadget := Gadget) p fit W position leaf rfl
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "rows" => (C).privateSiteRows key seeds
local notation3 (prettyPrint := false) "oldPorts" => privatePorts S key
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "host" => ((Equiv.sigmaEquivProd (Fin ((fan S)^T)) (Fin axes → Deck (d+2))).symm.toEmbedding.trans
  (enrichedOuterHosts M leaf q).site)
local notation3 (prettyPrint := false) "lastProgs" => (C).machine.terminalPrivatePrograms rows (num ∘ pos) leaf baseProg q
local notation3 (prettyPrint := false) "programs" => enrichedSewnPrograms G₁ axes d order position count M leaf rfl (Flat.portRows T (oldPorts T))
  hp q lastProgs
local notation3 (prettyPrint := false) "slabs" => fun j : Fin ((fan S)^T) × (Fin axes → Deck (d+2)) => W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slabs (fun _ => rfl)

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "allRows" => calibrated G₀ lit order position W code sites edges ports table words good
local notation3 (prettyPrint := false) "rowBudget" => (allRows).choose_spec q number edge port gap
local notation3 (prettyPrint := false) "demandRows" => RoutingOutputs.NativeDemands.rows net cell edge port deliveries original live gap
local notation3 (prettyPrint := false) "recv" => RoutingOutputs.NativeDemands.receiver net cell edge port deliveries original live gap (allRows).choose
local notation3 (prettyPrint := false) "weight" => fun z : Fin (demandRows).length => (demandRows)[z.val].width

local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

open BorderVNP.Cube.Physical in
/-- Any enumeration of the crossings charges the same native edge widths.
The word emitter may supply its actual cable order directly. -/
theorem signedCore_meanPairCapacityForOrder :
    let label := meanPackedLabel net cell recv weight (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd
    ∀ (order₀ : (net).CrossingEdge cell ≃ Fin (Fintype.card ((net).CrossingEdge cell))) pair, load (cablePair order₀ (crossSrc net cell) (crossDst net cell) label)
      (crossWidth net cell ∘ order₀.symm) pair ≤ (packed).blocks*(cube.h*cube.b) := by
  intro label order₀ pair
  exact load_le_blocks order₀ (crossSrc net cell) (crossDst net cell) (crossWidth net cell)
    label (fun e => e.property) (Nat.cast_nonneg _) cube.block_pos (pow_pos hd _)
    (meanPackedLoads net cell recv weight (List.finRange cells) (List.nodup_finRange cells) (by ext; simp)
      cube.pred _ hd (rowBudget)).1 pair

open BorderVNP.Cube.Physical in
/-- Charge crossing bits on the actual native receiving list before projecting
through the semantic core directory. This is the same checked packet order. -/
theorem signedCore_meanPairCapacity :
    let label := meanPackedLabel net cell recv weight (List.finRange cells) cube.pred (BorderVNP.Cube.alphabet α (k+1)) hd
    let order₀ := cableOrder net cell edge
    ∀ pair, load (cablePair order₀ (crossSrc net cell) (crossDst net cell) label)
      (crossWidth net cell ∘ order₀.symm) pair ≤ (packed).blocks*(cube.h*cube.b) := by
  intro label order₀ pair
  exact plan.signedCore_meanPairCapacityForOrder p fit W position code sites edges ports table words good free count hp
    q cube α ξ calibrated lit hd number gap order₀ pair

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeOriginalDirectory

/-! # Retained original-description pairs at the entered signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM _root_.OAI.Computability.BorderVNP.Cube Packing RoutingOutputs

/-- After grouping and host installation, each compact private pair retains
both original words, and every host entry gives its complete cell bank. -/
theorem NativeEntry.original_directory {w frame ctl R next origin : ℕ} {ar : CubeArena.Layout}
    {axis : Fin (ar.n+1)} {input after : ℕ → ℕ} (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ) (mid : Memory w)
    (entry : NativeEntry ar frame ctl axis R input (readings (Directory.ISA.publish mid frame next (D.directory pp lp))) after)
    (start : frame+112≤next) (scratch : next+7*D.candidates≤origin)
    (low : controlsBase origin ar.cables ar.cells D.entries (D.teams*D.sites)≤ar.header.header) :
    (∀ j : Fin D.entries, let raw := (bases origin ar.cables ar.cells D.entries).privatePairs
      after (raw+2*j.val)=readings mid (raw+2*j.val) ∧ after (raw+2*j.val+1)=readings mid (raw+2*j.val+1)) ∧
    ∀ c : Fin ar.cells, after (ar.hostDirectory+2*c.val+1)=ar.cellBank+c.val*ar.cellStride := by
  have preserved (z : ℕ) (lo : origin≤z) (hi : z<ar.header.header) : after z=readings mid z := by
    have length := Nat.mul_le_mul_left 7 (D.directory_length_le pp lp)
    exact (entry.low z hi).trans (congrArg Fin.val (CableTriples.published_outside mid frame next (D.directory pp lp) z
      (by omega) (.inr (by omega))))
  constructor
  · intro j raw
    dsimp only [controlsBase,bases] at raw low
    have hj := j.isLt
    dsimp only [raw,bases]
    exact ⟨preserved _ (by omega) (by omega),preserved _ (by omega) (by omega)⟩
  · intro c
    obtain ⟨_,_,directory⟩ := entry.image
    simpa only [Nat.mul_comm 2 c.val] using (directory.hostRows c.val c.isLt).2

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
