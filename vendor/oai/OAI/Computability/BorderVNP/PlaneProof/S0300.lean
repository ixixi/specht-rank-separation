module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0289
public import OAI.Computability.BorderVNP.PlaneProof.S0269
public import OAI.Computability.BorderVNP.PlaneProof.S0241
public import OAI.Computability.BorderVNP.PlaneProof.S0290
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0291
public import OAI.Computability.BorderVNP.PlaneProof.S0288
public import OAI.Computability.BorderVNP.PlaneProof.S0280
public import OAI.Computability.BorderVNP.PlaneProof.S0271
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedBundleSort

/-! # Stable sorting of the six public fields of each bottom-bundle header

Start and stop markers bracket each cell's section. Within the section all six words
of each original bundle appear together, in the same order as the original site rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports.BundleSort

open VPVNP.VerifierNetwork CellPacketGeometry PackedHistogram ParseBatchSort ParseBatchCounts
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0269 (keyPin valuePin keyPin_value valuePin_value)

/-- Site-major, field-minor word ordinals before grouping by final cell. -/
def coords (N : ℕ) : List (Fin N × Fin 6) :=
  (List.finRange N).flatMap fun i => [(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)]

/-- The source contributes six scalar lanes per bundle. -/
theorem coords_length (N : ℕ) : (coords N).length = 6*N := by
  unfold coords
  have h (xs : List (Fin N)) :
      (xs.flatMap fun i => ([(i,0),(i,1),(i,2),(i,3),(i,4),(i,5)] : List (Fin N × Fin 6))).length =
        6*xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [ih]; omega
  simpa using h (List.finRange N)

/-- Coordinates of one live scalar lane in the padded rectangle. -/
def coord {N : ℕ} (i : Fin (6*N)) : Fin N × Fin 6 :=
  (coords N)[i.val]'(by rw [coords_length]; exact i.isLt)

/-- Numerical field in the exact order consumed by the native writer. -/
def scalar (h : BundleHeader) (f : Fin 6) : ℕ := h.words[f.val]'(by simp [BundleHeader.words])

/-- The compact cell section, in original site order. -/
def selected {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) : List ℕ :=
  ((List.finRange N).filter (fun i => decide (owner i=c))).flatMap (fun i => (header i).words)

/-- The number of scalar words in a cell is six times its number of assigned bundles. -/
theorem selected_length {C N : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    (selected owner header c).length = 6*((List.finRange N).filter (fun i => decide (owner i=c))).length := by
  unfold selected
  generalize (List.finRange N).filter _ = xs
  induction xs with
  | nil => rfl
  | cons a xs ih => simp [BundleHeader.words]; omega

private theorem coords_words {N C : ℕ} (owner : Fin N → Fin C) (header : Fin N → BundleHeader) (c : Fin C) :
    ((coords N).filter (fun r => decide (owner r.1=c))).map (fun r => scalar (header r.1) r.2) =
      selected owner header c := by
  unfold coords selected
  generalize List.finRange N = xs
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : owner a = c <;> simp [h,scalar,BundleHeader.words] <;> exact ih

private theorem filter_get {α β : Type*} (xs : List α) (n : ℕ) (hlen : xs.length = n)
    (keep : α → Bool) (v : α → β) :
    (((List.finRange n).filter (fun i => keep (xs[i.val]'(hlen.symm ▸ i.isLt)))).map
      (fun i => v (xs[i.val]'(hlen.symm ▸ i.isLt)))) = (xs.filter keep).map v := by
  subst n
  have h := congrArg (fun ys => (ys.filter keep).map v) (List.map_get_finRange xs)
  simpa only [List.filter_map,List.map_map,Function.comp_def,List.get_eq_getElem] using h

/-- The marker theorem for scalar rows produces whole headers for the indicated cell. -/
theorem inside_words {C N b : ℕ} (fit : C+6*N+C ≤ 2^b) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (c : Fin C) :
    let owners := fun i : Fin (6*N) => owner (coord i).1
    let words := fun i : Fin (6*N) => scalar (header (coord i).1) (coord i).2
    (inside (fun i => Markers.key owners (Markers.row C (6*N) i.val)) (Markers.start fit c) (Markers.stop fit c)).map
      (fun i => Markers.word words (Markers.row C (6*N) i.val)) = selected owner header c := by
  intro owners words
  rw [Markers.inside_words]
  exact (filter_get (coords N) (6*N) (coords_length N) (fun r => decide (owner r.1=c))
    (fun r => scalar (header r.1) r.2)).trans (coords_words owner header c)

/-- Dynamic key bits, six words at each original site row, and the geometry validity bit. -/
abbrev Pins (N k w : ℕ) := (Fin N × (Fin k ⊕ Fin 6 × Fin w)) ⊕ Unit

variable {σ : Type*} [Fintype σ] {C N b k w : ℕ}

private noncomputable def field (C N b k w : ℕ) : Stable.Input b k w ⊕ Unit → Expr (Pins N k w)
  | .inl (i,.inl j) => keyPin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q))
      (Markers.row C (6*N) i.val) j
  | .inl (i,.inr j) => valuePin (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inr ((coord a).2,q)))
      (Markers.row C (6*N) i.val) j
  | .inr _ => .input (.inr ())

/-- Insert the markers and padding before executing the public stable sort. -/
noncomputable def source (C b : ℕ) (up : Frame σ (Pins N k w)) : Frame σ (Stable.Input b k w ⊕ Unit) :=
  up.step (field C N b k w)

/-- Emitting the raw sort input uses at most one gate per bit. -/
theorem source_size (C b : ℕ) (up : Frame σ (Pins N k w)) :
    (source C b up).size ≤ up.size + 2^b*(k+w) + 1 := by
  have h (i : Stable.Input b k w ⊕ Unit) : (field C N b k w i).size ≤ 1 := by
    rcases i with ⟨i,j|j⟩ | u
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,keyPin,hr,StatementCircuit.Expr.size]
    · cases hr : Markers.row C (6*N) i.val <;> simp [field,valuePin,hr,StatementCircuit.Expr.size]
    · rfl
  simpa only [source,Stable.Input,Fintype.card_sum,Fintype.card_prod,Fintype.card_fin,Fintype.card_unit,mul_one,
    Nat.add_assoc] using Frame.step_size_le up (field C N b k w) 1 h

/-- Semantics of the concrete physical pins for every padded input lane. -/
theorem source_values (up : Frame σ (Pins N k w)) (x : σ → Bool) (owner : Fin N → Fin C)
    (header : Fin N → BundleHeader) (fit : C < 2^k)
    (keys : ∀ i, value (fun j => up.eval x (.inl (i,.inl j))) = (owner i).val)
    (values : ∀ i f, value (fun j => up.eval x (.inl (i,.inr (f,j)))) = scalar (header i) f) :
    let raw := fun i => (source C b up).eval x (.inl i)
    Stable.key raw = (fun i => Markers.key (fun z => owner (coord z).1) (Markers.row C (6*N) i.val)) ∧
    Stable.weight raw = (fun i => Markers.word (fun z => scalar (header (coord z).1) (coord z).2)
        (Markers.row C (6*N) i.val)) ∧ (source C b up).eval x (.inr ()) = up.eval x (.inr ()) := by
  intro raw
  refine ⟨funext fun i => ?_, funext fun i => ?_,?_⟩
  · simpa only [Stable.key,raw,source,Frame.step_eval,field,wordValue] using
      keyPin_value (fun (a : Fin (6*N)) q => .inl ((coord a).1,.inl q)) (up.eval x)
        (fun z => owner (coord z).1) (fun z => keys _) (Markers.row C (6*N) i.val) fit
  · let wire := fun (a : Fin (6*N)) (q : Fin w) => (Sum.inl ((coord a).1,Sum.inr ((coord a).2,q)) : Pins N k w)
    have h (a) : value (up.eval x ∘ wire a) = scalar (header (coord a).1) (coord a).2 := values _ _
    simpa only [Stable.weight,raw,source,Frame.step_eval,field,wordValue,funext h,wire] using
      valuePin_value wire (up.eval x) (Markers.row C (6*N) i.val)
  · simp [source,field,StatementCircuit.Expr.eval]

end Packing.BottomReports.BundleSort

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionChosenArena

/-! # Allocating the complete chosen-reader startup from the physical team dimensions -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots
open RoutingISA RoutingISA.Pins
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc reg routines m g a link n e : ℕ} {Q Γ : Type} [Fintype Q]

local notation "h" => pairedTableParameters (k+1) s
local notation "indexWidth" => (h+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (P : TeamOpcode.Program pc reg 32 routines) (lib : Fin routines → TeamSite.Macro Q Γ m g)
variable (S : SiteData teams r reg 32 W a) (fit : Fits P lib r W a teams link n e)

/-- The number of physical processors carrying a non-padding packet bit is determined
before allocating any base address or choosing the contents of the extended frame. -/
noncomputable def ChosenReader.packetBitCount : ℕ :=
  W*(6+3*reader.gates+Fintype.card (Board.Physical h pinWidth tally (paid.Entry ⊕ ι))+81)+indexWidth

/-- Serializing a chosen reader at arbitrary addresses always has the same exact length. -/
theorem ChosenReader.packetAt_length (loc : ReaderPlacement W) :
    (reader.packetAt loc).bits.length = reader.packetBitCount := by
  unfold ChosenReader.packetAt ChosenReader.nativePacket ChosenReader.packetBitCount
  exact ReferencePacket.certificate_charge _ _ _ _ _ _

/-- The literal size includes the program prefix, all initialization parameters,
the distributed advice bit and the entire free region. -/
noncomputable def ChosenReader.startupArena (free peers header : ℕ) : StartupArena :=
  ⟨teams+1,r,entryLiteral (TeamSite.Processor.machine P lib) (W+1) n (prefixCapacity r 32 reg W n+1+free),
    peers,header,reader.packetBitCount⟩

/-- Reader base addresses within the team arena. Valuations, decoded entry and summed
totals can be allocated beyond the startup arena by the subsequent pipeline. -/
def ReaderPlacement.inArena (A : StartupArena) (valuation entry totals : ℕ) (extension : Fin 81 → Word W) :
    ReaderPlacement W :=
  ⟨valuation,entry,A.ibase,A.hbase,totals,A.frame,A.dense,A.broadcastBase,extension⟩

variable (valuation entry totals : Fin (teams+1) → ℕ) (extension : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)

local notation "arena" => reader.startupArena (n := n) P lib a link L.header
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "off" => adviceOffset P lib r W n
local notation "operands" => reader.siteOperands P lib S place fit L.header

/-- The allocator's tuple is the ordinary operand bank actually encoded on each processor. -/
theorem ChosenReader.siteOperands_arena (u : Fin (teams+1)) :
    operands u = (arena).operands u off (reader.packetAt (place u)) := by
  let A := arena
  let G := wiring P lib S indexWidth link n e fit
  let p := reader.packetAt (place u)
  change operandsAtSite G u A.ibase A.hbase (A.dense+p.offset) A.frame L.header A.broadcastBase
    ⟨off,p.bits.length,A.dense⟩ p = A.operands u off p
  rw [show p.bits.length = A.copied from reader.packetAt_length (place u)]
  rfl

/-- The nonempty broadcast fits into an actual unordered block and the chosen packet
fits on its physical processors. The single allocation ceiling now bounds all addresses
used by the broadcast, advice decoder, pin substitution, and identity checker. -/
theorem ChosenReader.arena_fits (u : Fin (teams+1)) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let B := operands u
    let p := reader.packetAt (place u)
    B.Fits W ∧ B.broadcast.Fits W B.frameBase ∧ B.advice.Fits B.broadcast W B.frameBase ∧
      ExtendedFrame.Fits W B.frameBase B.advice.dst p.entry.length ∧
      LoopFits W B.layout ∧ IdentityFits B.layout W ∧ B.layout.width ≤ B.layout.count := by
  have three := L.three
  let edge : Routing.Block (teams+1) := ⟨(⟨0,by omega⟩,⟨1,by omega⟩),Nat.zero_lt_one⟩
  have block : L.header ≤ link*r := by
    have load := L.fits edge
    rw [Nat.mul_comm]; omega
  have procs : 0 < r := Nat.pos_of_mul_pos_left (hdr.trans_le block)
  have peers : 0 < link := Nat.pos_of_mul_pos_right (hdr.trans_le block)
  have slot : off < (arena).literal := by
    change _ < entryLiteral _ (W+1) n (prefixCapacity r 32 reg W n+1+a)
    unfold adviceOffset entryLiteral
    omega
  intro B p
  have all := (arena).fits u off p three procs (Nat.zero_le _ |>.trans_lt slot) peers hdr block slot
    (reader.packetAt_length (place u)).le copies ceiling
  dsimp only [B]
  rw [reader.siteOperands_arena P lib S fit valuation entry totals extension L u]
  exact all

variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
variable (bootBits geomBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)

local notation "start" => freeStart P lib r W n
local notation "sites" => reader.startupSites P lib S place fit D boot geom bootBits geomBits strings L.header

set_option maxRecDepth 3500 in
/-- The real signed processor executes the jointly allocated chosen-reader and broadcast
startup on every team. All machine fit and copy disjointness obligations follow from the
physical packet count, a nonempty broadcast and the contiguous arena ceiling. -/
theorem ChosenReader.arena_header_startup (bits : List Bool) (length : bits.length = L.header)
    (payload : Fin (teams+1) → Fin (teams+1) → ℕ → Bool) (u : Fin (teams+1))
    (pin : Fin indexWidth → Bool) (mac : TeamOpcode.Macros W 8) (bank : Bank W)
    (regions : JointRoom D start a boot geom) (hdr : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^W) :
    let T := sites
    let B := operands u
    let p := reader.packetAt (place u)
    let pub := T.publicWords u
    let G := wiring P lib T indexWidth link n e fit
    let ext := JointHeader.exterior L bits length payload
    let F := G.processorFields u pin ext B.layout.ibase B.layout.hbase B.layout.starbase
    let f := G.transferFrame u L.header B.broadcastBase
    let initial := RAMMemory.initialMemory F.header.length (TeamTapeInputEmit.headerWord W F.header)
    ∃ es z mz, Runs pub mac JointHeader.bootHeader bank initial es z mz ∧
      traceCost es ≤ jointBudget p.bits.length W+f.readTicks ∧
      (∀ event ∈ es, event.choices = [] ∧ event.sign = .plus) ∧
      JointHeader.BootHeaderState F f B.advice p pub bits z mz ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  have bounds := reader.arena_fits P lib S fit valuation entry totals extension L u hdr copies ceiling
  apply reader.joint_header_startup P lib S place fit D boot geom bootBits geomBits strings
    L bits length payload u pin mac bank regions bounds.1 bounds.2.1 bounds.2.2.1 bounds.2.2.2.1
  · exact Nat.le_add_right _ _
  · left
    change (arena).dense + (reader.packetAt (place u)).bits.length ≤ (arena).dense + reader.packetBitCount
    rw [reader.packetAt_length]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedGridWitnessIDs

/-! # Original seed verifier terms carry no replacement gadget identifiers -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries

open Crossing Packing ParseBatch VPVNP.BooleanTranscript
open scoped BigOperators Classical
variable {Param Gadget : Type}

/-- A finite product of entries with empty gadget vectors still has an empty
gadget vector, also when the product rejects. -/
theorem product_no_gadgets {I : Type} [Fintype I] (f : I → Entry Param Gadget)
    (h : ∀ i, (counters (f i)).2 = 0) : (counters (∏ i, f i)).2 = 0 := by
  by_cases hp : ∏ i, f i = 0
  · rw [hp]; rfl
  · rw [counters_prod f (fun i => Finset.prod_ne_zero_iff.mp hp i (Finset.mem_univ _)),counters_passed]
    simp [h]

/-- Every old site of the Boolean verifier is an ordinary check or a parameter
unary. Both have zero replacement gadget count. -/
theorem powerTags_no_gadgets {X W : Type} [Fintype X] [Fintype W] [Fintype Param] {s b : ℕ}
    (c : Circuit (X ⊕ W) s) (weighted : Param × Fin b → W) (v a x) :
    (counters (BooleanLayout.powerTags (Gadget := Gadget) c weighted v a x)).2 = 0 := by
  unfold BooleanLayout.powerTags
  split
  · unfold unary
    dsimp only
    split <;> rfl
  · split <;> rfl

variable {D : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    {tags : N.Tables (Entry Param Gadget)}

/-- Subdivision preserves empty gadget counts at every original site and creates
only ordinary equality checks at the inserted vertices. -/
theorem subdivide_no_gadgets (routes : N.WireRoutes) (h : ∀ v a x, (counters (tags v a x)).2 = 0)
    (v a x) : (counters (N.subdivideTables routes tags v a x)).2 = 0 := by
  rcases v with old | eq
  · exact h old _ _
  · dsimp only [Network.subdivideTables]
    split <;> rfl

variable {Cell Q : Type} [Fintype Cell] [DecidableEq Cell] [Fintype Q]
    (cell : N.Site → Cell) (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (hidden : ∀ i, N.InsideAssignment cell i) {src dst : Q → Cell} {H : ℕ}
    (packing : (N.cellNetwork cell position).ChannelPacking src dst H)

/-- Hidden-word conditioning, site multiplication, unpacking and zero padding
preserve the empty gadget vector for every seed cell entry. -/
theorem conditioned_no_gadgets (h : ∀ v a x, (counters (tags v a x)).2 = 0) (v a x) :
    (counters (conditionedGridTags cell position packing tags hidden v a x)).2 = 0 := by
  unfold conditionedGridTags paddedFactor
  split
  · apply product_no_gadgets
    intro fine
    exact h fine.val _ _
  · rfl

/-- Each copy of the initial checker has the same empty gadget-ID list.
Concatenating the physical lanes of the bottom bundle preserves that fact. -/
theorem repeat_no_gadgets {copies : ℕ} (terms : Fin copies → N.Tables (Entry Param Gadget))
    (h : ∀ i v a x, (counters (terms i v a x)).2 = 0) (v a x) :
    (counters (repeatedTags terms v a x)).2 = 0 :=
  product_no_gadgets _ (fun i => h i v _ _)

end Diagonal.CellEntries

namespace Packing.DeckGrid.WiredWitness

open Crossing Diagonal.CellEntries GridPlacement Cover TeamContraction
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type}

/-- Use the same equality instance as the actual conditioned deck-grid table. -/
noncomputable local instance witnessIDsDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _

/-- Concrete base case of gadget accounting for the actual fixed seed grid. -/
theorem seed_no_gadgets (z : W.Hidden position) (v a x) :
    (counters (W.seedTags (Gadget := Gadget) position z v a x)).2 = 0 :=
  conditioned_no_gadgets (cell position W.route) position z (routedPacking position W.route (fun _ => le_rfl))
    (subdivide_no_gadgets (wireRoutes position W.route)
      (powerTags_no_gadgets (wiredCircuit G d W.trees) (wiredWeight (Edge := Edge) d))) v a x

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenEnrichedStages

/-!
# Installing selected physical stages on enriched public states

An admissible state may retain its full public words and sparse directories.
The geometric view of those states suffices to install the prescribed
selection. A receipt from a particular Boolean kernel supplies the same
properties for that kernel's own stage, without selecting the placement again.
Every attained histogram remains in the next source catalog after dense saving.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Crossing Cover Cover.Frame Epoch Hecke Shortening Shortening.Adaptive Shortening.Framed Packing Catalog Physical
open scoped Classical BorderVNP.Epoch.Cube

variable {D m b k d old : ℕ} [NeZero D] {K : Type*} [Field K] {P : Type} {bits : P → ℕ}
    {e : PaidIdentity K D m} {S : Finset (HyperbolicHost (Cube D))} {h H ν : ℝ}

namespace SourceTemplate

/-- Quantitative and geometric consequences of the very receipt returned by
the node. Eliminating the scheduled depth equality preserves the input rows,
the particular stage and all of its successor histograms. -/
theorem receiptAt_spec (src : SourceTemplate e h H ν S) {he : old = d+2*src.word}
    {child : Fin k → PlacedPack D P bits K (Cube D) old} {hk : 0 < k}
    {sel : src.SelectionAt he child hk} {dir : CableSlots (raw child)} {s : Stage m src.bins.Bin d child}
    (receipt : src.ReceiptAt he child hk sel dir s) :
    s.rowCount = dir.rows ∧ (∀ x, (s.slot x).val = (dir.number x).val) ∧
    Nonempty (Stage.Measurements s hk H ν src.mean src.motion) ∧ s.RecordFactor e src.record ∧
    ∀ q : s.Index e, PlacedAt (src.bins.successorSites src.word e) h (s.result e q) := by
  subst old
  obtain ⟨r⟩ := receipt
  exact ⟨by rw [r.trace.realizes]; rfl,fun x => by rw [r.trace.realizes]; rfl,
    ⟨r.measure⟩,r.records,r.closure⟩

end SourceTemplate

namespace SourcePath

variable (p : SourcePath b e h H ν) (last high : ℕ) {A : ℕ → Type*}
    (view : ∀ j, A j → PlacedPack D (Port k P j) (width bits k j) K (Cube D) (p.asPath.depth last high j))
    (hk : 0 < k)

/-- Consequences for the same stage computed on an enriched child tuple.
The destination names may be those chosen by the serializer on each branch. -/
structure InstalledStage (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j))) : Prop where
  /-- Literal selection, input cable names, placement and estimates. -/
  receipt : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s
  /-- The public input rectangle has the prescribed size. -/
  capacity : s.rowCount = dir.rows
  /-- The input row of every occupied cable is preserved. -/
  slots : ∀ x, (s.slot x).val = (dir.number x).val
  /-- Measured shortening on the actual selected step. -/
  measure : Nonempty (Stage.Measurements s hk H ν (p.pattern i).mean (p.pattern i).motion)
  /-- Local record growth on each attainable histogram. -/
  records : s.RecordFactor e (p.pattern i).record
  /-- The actual dense cable order stays in the successor catalog. -/
  saved : ∀ (q : s.Index e) (rows : ℕ) (slot : (s.result e q).pack.layout.Edge ↪ Fin rows),
    PlacedAt (p.catalog (i.val+1)) h ((s.result e q).dense slot)

/-- Recover every geometric stage property directly from a supplied physical
receipt. The stage can be the particular one produced by the named kernel. -/
theorem installed_of_receipt (i : Fin b) (c : Fin k → A i.val)
    (sel : (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : CableSlots (raw fun j => view i.val (c j)))
    (s : Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)))
    (r : (p.pattern i).ReceiptAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk sel dir s) :
    p.InstalledStage last high view hk i c sel dir s := by
  obtain ⟨capacity,slots,measure,records,closed⟩ := (p.pattern i).receiptAt_spec r
  refine ⟨r,capacity,slots,measure,records,?_⟩
  intro q rows slot
  rw [p.next i]
  exact placedAt_dense _ (closed q) slot

/-- Install prescribed circuit selections and original cable slots for every
tuple of enriched admissible states of the finite source schedule. -/
theorem enrichedStages
    (floors : ∀ i : Fin b, (p.pattern i).floor ≤ p.asPath.depth last high (i.val+1))
    (ready : ∀ (i : Fin b) (c : A i.val), PlacedAt (p.catalog i.val) h (view i.val c))
    (sel : ∀ (i : Fin b) (c : Fin k → A i.val),
      (p.pattern i).SelectionAt (p.stepDepth last high i) (fun j => view i.val (c j)) hk)
    (dir : ∀ (i : Fin b) (c : Fin k → A i.val), CableSlots (raw fun j => view i.val (c j))) :
    ∃ stage : ∀ (i : Fin b) (c : Fin k → A i.val),
        Stage m (p.pattern i).bins.Bin (p.asPath.depth last high (i.val+1)) (fun j => view i.val (c j)),
      ∀ i c, p.InstalledStage last high view hk i c (sel i c) (dir i c) (stage i c) := by
  have run (i : Fin b) (c : Fin k → A i.val) : ∃ s, p.InstalledStage last high view hk i c (sel i c) (dir i c) s := by
    obtain ⟨s,_,_,_,⟨r,_⟩,_⟩ := (p.pattern i).installAt (p.stepDepth last high i) (floors i) hk
      (fun j => view i.val (c j)) (fun j => ready i (c j)) (sel i c) (dir i c)
    exact ⟨s,p.installed_of_receipt last high view hk i c (sel i c) (dir i c) s r⟩
  choose stage receipt using run
  exact ⟨stage,receipt⟩

end SourcePath

namespace NamedState

variable {lev V E w : ℕ → ℕ} {W : ℕ → Type} [∀ j, Fintype (W j)] {Extra : ℕ → Type*}
    {B : Fin b → Type} [∀ i, Fintype (B i)]
    {good : ∀ j, At (D := D) (K := K) (lev := lev) (V := V) (E := E) (W := W)
      (Extra := Extra) (k := k) (bits := bits) j → Prop}
    (stage : ∀ (i : Fin b) (c : Fin k → Admissible good i.val), Stage m (B i) (lev (i.val+1))
      (fun j => (c j).val.placed))
    (room : ∀ i c a, (stage i c).matched a < 2^w i.val)
    (kernel : Steps k b W (Pin (Cube D) B lev e.count w))
    (names : ∀ i c (q : (stage i c).Index e), Directory ((stage i c).result e q) (V (i.val+1)) (E (i.val+1)))
    (extra : ∀ i c, (stage i c).Index e → Extra (i.val+1))
    (closed : ∀ i c q, good (i.val+1) (save e stage room kernel names extra i c q))

/-- The sparse destination cables used by the actual named save satisfy the
full directory contract for enriched execution and physical record replay. -/
noncomputable def savedDirectory : (program e stage room kernel names extra closed).SaveNames where
  capacity := fun i _ _ => E (i.val+1)
  number := fun i c q => (names i c q).cables
  stored := fun _ _ _ => rfl

end NamedState
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicDenseReceiptKernel

/-! # One physical cut, guarded by the guessed count words

The actual computed numeric directory and site mover share a single prefix.
The separate input block contains exactly the profile count bits. All
successor fields, the presence column and the validity bit are produced on
the saved physical ordering of the selected dense crossing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicDenseReceipt

open Cover Cover.Frame Cover.AddressCircuit Crossing Epoch Catalog StaticRows CombiningStep
open PreparedBins PublicSegments PublicRelative Packing DirectoryCircuit PublicDirectory
open BankCircuit VPVNP.VerifierNetwork ParseBatchSort BorderVNP.PackedHistoryCircuit.Normalized
open scoped Classical BorderVNP.Epoch.Cube

/-- Reindex the physical numeric directory operand wires. -/
def mapPins {U σ τ : Type*} {k w : ℕ} (f : σ → τ) (p : PublicPopulation.Pins U σ k w) :
    PublicPopulation.Pins U τ k w where
  active := f ∘ p.active
  key u := f ∘ p.key u
  width u := f ∘ p.width u

/-- Reindex the old cable directory operand wires. -/
def mapColumns {σ τ : Type*} {M D w : ℕ} (f : σ → τ) (c : Columns σ M D w) : Columns τ M D w where
  occupied := f ∘ c.occupied
  positive := f ∘ c.positive
  endpoint u s := f ∘ c.endpoint u s
  padding r := f ∘ c.padding r

/-- Reindexing the physical operands along a wire inclusion preserves every
numeric, presence and padding assertion. -/
theorem ready_map {D m M V seeds k w : ℕ} {K : Type*} [Field K] (e : PaidIdentity K D m)
    {σ τ : Type*} {A : Type} {P : Type*} {bits : P → ℕ}
    (f : σ → τ) (p : PublicPopulation.Pins (Fin M) σ k w) (c : Columns σ M D w)
    (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (N : Pack D P bits K)
    (bin : N.layout.Edge → Option A) (orient : N.layout.Edge → Bool)
    (old : N.layout.Site ↪ Fin V) (slot : N.layout.Edge ↪ Fin M)
    (dummy : Fin (edgeCapacity e M seeds) → SiteShape e (densePack N slot) A)
    (x : τ → Bool) (h : Ready e p c code seed N bin orient old slot dummy (x ∘ f)) :
    Ready e (mapPins f p) (mapColumns f c) code seed N bin orient old slot dummy x :=
  ⟨⟨h.population.active,h.population.absent,h.population.address,h.population.width⟩,
    h.room,h.widths,h.occupied,h.orientation,h.endpoints,h.padding⟩

/-- Source-independent tuple of guessed profile words. -/
abbrev Words (A : Type*) (terms w : ℕ) := A × Fin terms × Fin w

/-- Pair the common computed directory with the raw guess wires. Each
computed prefix gate appears just once. -/
noncomputable def withWords {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : Frame (X ⊕ W) ((Table ⊕ Geo) ⊕ W) :=
  parallelFrame (f.subst (Frame.initial Sum.inl)) (Frame.initial Sum.inr)

/-- Appending the guesses uses the very same gates. -/
theorem withWords_size {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) : (withWords (W := W) f).size = f.size := by simp [withWords]

/-- Exact input interpretation of the checked dense successor. -/
theorem withWords_eval {X Table Geo W : Type*} [Fintype X] [Fintype Table] [Fintype Geo] [Fintype W]
    (f : Frame X (Table ⊕ Geo)) (x : X → Bool) (word : W → Bool) :
    (withWords f).eval (Sum.elim x word) = Sum.elim (f.eval x) word := by
  funext j
  rcases j with j | j
  · simp only [withWords,parallelFrame_eval_inl,Frame.subst_eval,Sum.elim_inl]
    congr 1
    funext i
    simp
  · simp [withWords]

variable {D m q : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    (enum : Fin q ≃ Cube D) (pat : Pattern (Cube D) D) (S : Finset (HyperbolicHost (Cube D)))

set_option maxHeartbeats 2000000 in
/-- The shared numeric and geometric preparation is used exactly once before
checking the count guesses and saving the occupied successor rows. -/
theorem prepared_frames (hm : 0 < m) :
    ∃ C E C' E' G H : ℕ, ∀ {B P : Type} [Fintype B] {bits : P → ℕ}
      (d lev prior copies V M seeds k w : ℕ), 1 ≤ d → (hl : lev+1=d+2*pat.depth) →
      let A := (Cube D → Deck (lev+1)) × B
      let Geo := BatchPorts q pat S d copies V seeds
      let Data := ProductSlots q (d+2*pat.depth) ⊕ ↥(pat.nextSites e S)
      ∀ {X Table : Type} [Fintype X] [Fintype Table] (pre : Frame X (Table ⊕ Geo))
        (p : PublicPopulation.Pins (Fin M) Table k w) (col : Columns Table M D w)
        (code : A ↪ Fin (2^k)) (seed : A ≃ Fin seeds) (perm : Fin D → Equiv.Perm A)
        (home : Fin V → Fin copies),
        seeds ≤ 2^w → siteCapacity e V seeds ≤ 2^w → edgeCapacity e M seeds ≤ 2^w →
        let route : Table → (Table ⊕ Geo) ⊕ Words A e.count w := Sum.inl ∘ Sum.inl
        ∃ f : Frame (X ⊕ Words A e.count w) ((Fin (edgeCapacity e M seeds) ⊕
            Raw Data (siteCapacity e V seeds) (edgeCapacity e M seeds) w w) ⊕ Unit),
          f.size ≤ pre.size + roundSourceCost (Fintype.card A) D M k w C E C' E' e.count
            (PublicPopulation.offsets (mapPins route p)).size (PublicPopulation.frame (mapPins route p) code).size +
            ((1+siteCapacity e V seeds)*G*(d+1)^H + (PublicEndpoints.Successor.cost e M seeds w+3*edgeCapacity e M seeds)) ∧
          ∀ (child : Fin copies → PlacedPack D P bits K (Cube D) prior)
            (slot : (raw child).layout.Edge ↪ Fin M) (bin : (raw child).layout.Edge → Option A)
            (pos : (raw child).layout.Edge → Bool)
            (g : Placement (m := m) (densePack (raw child) slot) (CutCircuit.denseBin (raw child).layout slot bin)
              perm (Cube D) (SurfaceHost (Cube D) (lev+1))),
            let s : Stage m B lev child := ⟨M,slot,bin,perm,pos,g⟩
            ∀ (old : (raw child).layout.Site ↪ Fin V) (dummy : Fin (edgeCapacity e M seeds) → SiteShape e s.input A)
              (x : X → Bool) (z : Words A e.count w → Bool),
              Ready e p col code seed (raw child) bin pos old slot dummy (pre.eval x ∘ Sum.inl) →
              let y := f.eval (Sum.elim x z)
              (y (.inr ()) = true ↔ Accepted e s.matched (fun a t j => z (a,t,j))) ∧
              ∀ (pub : PublicPlacement pat S s.input s.label s.perm lev s.placed),
                PlacementReads s.input s.label s.perm enum pat S home s.placed pub old seed.toEmbedding (pre.eval x ∘ Sum.inr) →
                ∀ (hist : s.Index e), (∀ a t, (hist a).val t = value (fun j => z (a,t,j))) →
                  (s.directory e old seed.toEmbedding dummy hist).dense.Reads (pat.nextSites e S)
                    (segmentField enum (pat.nextSites e S) hl) (y ∘ Sum.inl) := by
  obtain ⟨C,E,C',E',G,H,make⟩ := reconstruct_saved enum pat e S hm
  refine ⟨C,E,C',E',G,H,?_⟩
  intro B P instB bits d lev prior copies V M seeds k w hd hl A Geo Data X Table instX instTable pre
    p col code seed perm home hn hv he route
  let full := (Table ⊕ Geo) ⊕ Words A e.count w
  let geo : Frame full Geo := Frame.initial (Sum.inl ∘ Sum.inr)
  let word := fun (a : A) (t : Fin e.count) (j : Fin w) => (Sum.inr (a,t,j) : full)
  obtain ⟨check,hs,out⟩ := make d lev prior copies V M seeds k w hd hl (mapPins route p) (mapColumns route col)
    code seed perm word home geo hn hv he
  let f := check.subst (withWords pre)
  refine ⟨f,?_,?_⟩
  · simp only [f,Frame.subst_size,withWords_size]
    simp only [geo,Frame.initial_size,zero_add] at hs
    simpa only [Nat.add_assoc] using Nat.add_le_add_left hs pre.size
  intro child slot bin pos g s old dummy x z ready y
  let b : full → Bool := Sum.elim (pre.eval x) z
  have right : geo.eval b = pre.eval x ∘ Sum.inr := by funext j; simp [geo,b]
  have yread : y = check.eval b := by funext j; rw [show y j=f.eval (Sum.elim x z) j from rfl,Frame.subst_eval,withWords_eval]
  have rr := ready_map e route p col code seed (raw child) bin pos old slot dummy b ready
  obtain ⟨flag,next⟩ := out child slot bin pos g old dummy b rr
  rw [yread]
  refine ⟨flag,?_⟩
  intro pub hgeo hist vals
  rw [← right] at hgeo
  exact next pub hgeo hist vals

end Shortening.PublicDenseReceipt

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ShortenPublicSelectedFront

/-!
# Selecting one complete geometric pack motion from the predecessor records

Occupied child tables enter separately. The circuit merges their pointers,
classifies the physical rows, evaluates all exact candidate histograms and
decodes the selected forward translations. It retains the merged table and
the classification for the site mover and the cut-directory serializer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Shortening.PublicRelative

open PublicSegments PublicParallel Cover Cover.Frame Cover.AddressCircuit Epoch PreparedBins Crossing Packing
open Hecke PackMotions Framed PublicDirectory
open VPVNP.VerifierNetwork (Frame)
open scoped Classical BorderVNP.Epoch.Cube

universe u
variable {D n N : ℕ} {S : Finset (HyperbolicHost (Cube D))} {h η : ℝ} (B : PreparedBins D S h η)

/-- Uniform coefficients for row reconstruction, candidate histograms,
exact selection and the forward quaternion correction. -/
structure FrontCosts where
  /-- Shared per-row reconstruction coefficient. -/
  reader : ℕ
  /-- Degree of the reconstruction depth bound. -/
  readerDegree : ℕ
  /-- Coefficient for the candidate histogram circuits. -/
  histogram : ℕ
  /-- Degree of the histogram word-size bound. -/
  histogramDegree : ℕ
  /-- Coefficient for the complete pack selector. -/
  selector : ℕ
  /-- Degree of the selector depth and word-size bound. -/
  selectorDegree : ℕ
  /-- Coefficient for the pullback-to-forward motion correction. -/
  inverse : ℕ
  /-- Degree of the inverse address calculation. -/
  inverseDegree : ℕ

/-- Gate budget on one node with original and merged tables. The two physical
volumes below count sites/cables in the merged layout and product-cover tiles. -/
def FrontCosts.bound (a : FrontCosts) (k V E w data kinds q l n vol T : ℕ) :=
  let rows := k*E
  let sites := k*V
  let merge := 1+rows*600*(w+1)^2
  let reader := 300*(sites+2*rows+1)*(Nat.clog 2 (sites+2*rows)+w+data+1)^3 +
    (1+rows*(a.reader*(l+2*n+1)^a.readerDegree+2*kinds+3))
  let hist := 1+(rows+k*(vol+1))*a.histogram*(Nat.clog 2 (T+vol+2)+1)^a.histogramDegree
  let select := 1+k*(vol*a.selector*(l+w+1)^a.selectorDegree)
  let inverse := 1+k*(1+q*a.inverse*(l+1)^a.inverseDegree)
  merge+(reader+((hist+select)+inverse))

/-- Wires used to identify the selector's exact finite pre-motion candidate. -/
noncomputable abbrev FrontCandidate (D n : ℕ) :=
  Fin (Fintype.card (PackedDeckMean.MotionCandidate (lattice 1) elliptic (Cube D) n))

private def forwardAt {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : Frame X (Motion M q b k) := level ▸ f

private theorem forwardAt_size {X M : Type*} [Fintype X] [Fintype M] {q a b k : ℕ} (level : a=b)
    (f : Frame X (Motion M q a k)) : (forwardAt level f).size = f.size := by cases level; rfl

private theorem forwardAt_eval {X M : Type*} [Fintype X] [Fintype M] [DecidableEq M]
    {q a b k : ℕ} (enum : Fin q ≃ Cube D) (level : a=b) (f : Frame X (Motion M q a k)) (x : X → Bool)
    (pick : Fin k → M) (shift : Fin k → Cube D → Deck a) (he : f.eval x = motionWires enum pick shift) :
    (forwardAt level f).eval x = motionWires enum pick (fun i j => deckCast level (shift i j)) := by
  cases level
  exact he

/-- The actual saved public rows, common recovered labels, and decoded
geometric sample witnessed by a front-end circuit's outputs. -/
def SelectedFrontReads {d r k V E w : ℕ} (level : d+1=r+2*n) (hk : 0<k)
    {Data : Type*} (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data)
    {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
    (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
    (dummy : ∀ i, Fin E → (child i).pack.layout.Site)
    (y : Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w → Bool) (N : ℕ) : Prop :=
  let input := fun i => (child i).pack
  ∃ (occ : Fin (k*E) → Bool) (raw : Raw Data (k*V) (k*E) w w → Bool)
    (cls : Classified Data (↥B.types) (k*V) (k*E) w w → Bool)
    (L : Labels B input (fun i => (child i).active) (childSites child))
    (ω : Fin k → PackSample (lattice 1) elliptic (Cube D) (d+1) n),
    (∀ j, occ j = true ↔ j ∈ Set.range (parallelName rows)) ∧
    SegmentReady S (parallelPacks input).layout (parallelName sites) (parallelName rows) (parallelDummy dummy)
      (fun v => (child v.1).site v.2) field (fun a => (child a.1).charged a.2) raw ∧
    PhysicalReads B (factorEnum D) (by omega) (fieldAtLevel (Nat.add_right_comm d (2*n) 1) field)
      input (fun i => (child i).active) (childSites child) L (parallelName rows) cls ∧
    B.SampleDeviation child L ω hk N ∧
    y = Sum.elim (Sum.elim occ raw) (Sum.elim (motionWires (factorEnum D) (fun i => sampledChoice (candidateEnum D n) (ω i))
      (fun i j => deckCast level ((ω i).2.2 j))) cls)

/-- A complete selected physical front end for a node of the public combining
tree. All cutoffs and cost coefficients precede the depth, fan-in, table shape
and valuation. Every real cable and the same selected geometric motion feed
both the successor site table and the cut-directory stage. -/
theorem selectedFront_frames (compiled : CompiledAt.{u} B n N) :
    ∃ P cut : ℕ, ∃ cost : FrontCosts, 0 < P ∧ ∀ (d r k : ℕ) (_ : 0<d) (_ : 1≤r) (level : d+1=r+2*n)
      (hk : 0<k) (_ : cut ≤ d+1+2*n) {Data : Type*} [Fintype Data] (V E H w : ℕ)
      (field : FieldBit (↥S) (Cube D) (d+2*n+1) → Data),
      let vol := Fintype.card (Cube D → Deck (d+1))
      P < 2^w → H < 2^w → packRunWidth vol P k H ≤ w → k*V ≤ 2^w →
      ∃ f : Frame (Fin k × (Fin E ⊕ Raw Data V E w w))
        (Source Data (↥B.types) (FrontCandidate D n) (Fintype.card (Cube D)) (r+2*n) k (k*V) (k*E) w),
        (∀ T, k*E ≤ T → w ≤ Nat.clog 2 (T+1) →
          f.size ≤ cost.bound k V E w (Fintype.card Data) (Fintype.card B.types) (Fintype.card (Cube D)) (d+1) n vol T) ∧
        ∀ {Port : Type} {bits : Port → ℕ} {K : Type u} (child : Fin k → PlacedPack D Port bits K (Cube D) (d+2*n))
          (sites : ∀ i, (child i).pack.layout.Site ↪ Fin V) (rows : ∀ i, (child i).pack.layout.Edge ↪ Fin E)
          (dummy : ∀ i, Fin E → (child i).pack.layout.Site) (x : Fin k × (Fin E ⊕ Raw Data V E w w) → Bool),
          (∀ i j, x (i,.inl j) = true ↔ j ∈ Set.range (rows i)) →
          (∀ i, SegmentReady S (child i).pack.layout (sites i) (rows i) (dummy i) (child i).site field
            (child i).charged (fun j => x (i,.inr j))) →
          (∀ i a, (child i).charged a = true →
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a)) ≤ 2*h) →
          (∀ i a, (child i).active a = true → dist ((child i).midpoint a) ((child i).site ((child i).pack.layout.src a)) ≤
            dist ((child i).site ((child i).pack.layout.src a)) ((child i).site ((child i).pack.layout.dst a))/2) →
          (∀ i, (∑ a, (child i).pack.layout.width a) ≤ H) →
          SelectedFrontReads B level hk field child sites rows dummy (f.eval x) N := by
  obtain ⟨cut,R,t,reconstruct⟩ := reconstruct_frames B (factorEnum D)
  obtain ⟨P,A,p,C,e,hP,select⟩ := classifiedTraceAtWidth_frames B compiled
  obtain ⟨F,b,forward⟩ := traceMotion_frames
  let cost : FrontCosts := ⟨R,t,A,p,C,e,F,b⟩
  refine ⟨P,cut,cost,hP,?_⟩
  intro d r k hd hr level hk hc Data instData V E H w field vol den room fits hV
  let deep := fieldAtLevel (Nat.add_right_comm d (2*n) 1) field
  let home := fun j : Fin (k*E) => (finProdFinEquiv.symm j).1
  obtain ⟨merge,hm,hmerge⟩ := merge_frames Data k V E w
  obtain ⟨reader,hrd,read⟩ := reconstruct (d+1+2*n) (by omega) hc Data (k*V) (k*E) w w hV deep
  obtain ⟨table,selector,hsel,run⟩ := select d r k hd hr level hk (k*V) (k*E) w H w home deep den room fits
  obtain ⟨inverse,hinv,inv⟩ := forward (factorEnum D) B.Bin (d+1) _ w k
  let choose := selector.subst table
  let move := forwardAt level (inverse.subst choose)
  let f := frontWires (occupiedMerge merge) reader move
  refine ⟨f,?_,?_⟩
  · intro T he hw
    simp only [f,frontWires_size,occupiedMerge_size,move,forwardAt_size,Frame.subst_size]
    exact Nat.add_le_add hm (Nat.add_le_add hrd (Nat.add_le_add (hsel T he hw) hinv))
  · intro Port bits K child sites rows dummy x occupied children short midpoint cap
    let saved := (occupiedMerge merge).eval x
    let occ := saved ∘ Sum.inl
    let raw := saved ∘ Sum.inr
    have hraw : raw = merge.eval (fun z => x (z.1,.inr z.2)) := occupiedMerge_raw merge x
    have ready := merge_ready (fun i => (child i).pack) sites rows dummy (fun i => (child i).site)
      field (fun i => (child i).charged) (fun i j => x (i,.inr j)) children hV hmerge
    rw [← hraw] at ready
    obtain ⟨L,physical⟩ := frontChildRead B child sites rows dummy field raw ready short reader read
    let cls := reader.eval raw
    obtain ⟨⟨pick,pull,flags,keys,_,dev⟩,wire⟩ := run child L midpoint (parallelName rows)
      (parallelName_owner rows) cls physical cap
    let ω := fun i => deckSample (factorEnum D) (candidateEnum D n) (pick i,pull i)
    have output : (inverse.subst choose).eval cls =
        motionWires (factorEnum D) pick (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) := by
      rw [funext (Frame.subst_eval inverse choose cls),wire]
      exact inv _ pick pull flags keys
    have moved := forwardAt_eval (factorEnum D) level (inverse.subst choose) cls pick
      (fun i => (pull i ∘ (factorEnum D).symm)⁻¹) output
    rw [← deckSample_motionWires (factorEnum D) (candidateEnum D n) level pick pull] at moved
    refine ⟨occ,raw,cls,L,ω,occupiedMerge_occupied merge x rows occupied,ready,physical,dev,?_⟩
    have savedBits : saved = Sum.elim occ raw := funext fun j => by cases j <;> rfl
    apply (frontWires_eval (occupiedMerge merge) reader move x).trans
    rw [← savedBits]
    exact congrArg (fun z => Sum.elim saved (Sum.elim z cls)) moved

end Shortening.PublicRelative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryRectangleRange

/-! # Address and level range for every actual epoch rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Shortening.PublicCapacity Shortening.PublicPopulation Cover Packing TeamScales Filter
open scoped Classical

/-- At a physical cover of depth z the true level and the sort addresses fit the
same logarithmic bound at both ends of each epoch. The fixed offset accounts
for a bounded number of extra congruence levels in a relative motion table. -/
theorem boundary_width (I : Type*) [Fintype I] [Nonempty I] {r n z d w : ℕ}
    (s : Shape) (extra factor : ℕ) (hr : 1≤r) (hn : 1≤n)
    (hvol : s.volume (Fintype.card (I → Deck z)) ≤ r*n) (hd : d ≤ z+extra)
    (hw : w ≤ factor*logWidth r n) :
    d+w+Nat.clog 2 (s.sites+2*s.edges+1)+3 ≤ (factor+extra+7)*logWidth r n := by
  let L := logWidth r n
  have hl : 1≤L := by
    change 1 ≤ logWidth r n
    rw [public_logWidth]
    exact (Nat.clog_mono_right 2 (by nlinarith [Nat.mul_le_mul hn hr] : 2≤2*n*r)).trans' (by decide)
  change s.sites+s.edges+Fintype.card (I → Deck z)+1 ≤ r*n at hvol
  have hsort : Nat.clog 2 (s.sites+2*s.edges+1) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have htile : Nat.clog 2 (Fintype.card (I → Deck z)) ≤ L := by
    rw [show L = Nat.clog 2 (2*n*r) from public_logWidth n r]
    exact Nat.clog_mono_right 2 (by nlinarith only [hvol])
  have hz := depth_le_clog_tiles I z
  have he := Nat.le_mul_of_pos_right extra hl
  change w ≤ factor*L at hw
  change _ ≤ (factor+extra+7)*L
  rw [Nat.add_mul,Nat.add_mul]
  omega

/-- The true maximal rectangle volume (including the final rounded boundary)
lies within the processor address range uniformly in r. -/
theorem eventually_rectangle_range {α τ : ℝ} {g : ℕ} (hα : α<1/1000) (hτ : 0≤τ)
    (hg : 1≤g) (hsmall : τ*Real.logb 2 g ≤ α/10) (A : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ (r initial : ℕ), (initial:ℝ) ≤ A*(r*(n:ℝ)^(9/10:ℝ)) →
      g^(epochs τ n)*initial ≤ r*n := by
  filter_upwards [eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (by norm_num : 0<(1/20:ℝ))).comp (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop A]
    with n hn hA
  intro r initial hi
  change A ≤ (n:ℝ)^(1/20:ℝ) at hA
  have hn' : 1≤(n:ℝ) := by exact_mod_cast hn
  have h := epoch_growth_le (by exact_mod_cast hg : 1≤(g:ℝ)) hn hτ hsmall
  have hpow := h.trans (Real.rpow_le_rpow_of_exponent_le hn' (show α/10≤1/20 by linarith))
  have hc : ((g:ℝ)^epochs τ n)*(initial:ℝ) ≤ (r:ℝ)*n := by
    calc
      _ ≤ (n:ℝ)^(1/20:ℝ)*(A*(r*(n:ℝ)^(9/10:ℝ))) := mul_le_mul hpow hi (by positivity) (by positivity)
      _ ≤ (n:ℝ)^(1/20:ℝ)*((n:ℝ)^(1/20:ℝ)*(r*(n:ℝ)^(9/10:ℝ))) := by gcongr
      _ = r*((n:ℝ)^(1/20:ℝ)*(n:ℝ)^(1/20:ℝ)*(n:ℝ)^(9/10:ℝ)) := by ring
      _ = _ := by
        rw [← Real.rpow_add (zero_lt_one.trans_le hn'),← Real.rpow_add (zero_lt_one.trans_le hn')]
        norm_num
  exact_mod_cast hc

/-- The original repeated-width grid uses one physical site per cover tile.
The number of children appears in the tree; widening the repeated bottom
channels does not allocate extra grid sites or extra grid cables. -/
theorem eventually_grid_volume (I : Type*) [Fintype I] [Nonempty I] (dirs : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1≤r →
      let V := Fintype.card (I → Deck (CoverScale.initialDepth I r n+1))
      ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*(r*(n:ℝ)^(9/10:ℝ)) := by
  have large := ((tendsto_rpow_atTop (show 0<(9/10:ℝ) by norm_num)).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).eventually_ge_atTop (CoverScale.sites I 1 : ℝ)
  filter_upwards [large] with n hbase
  intro r hr V
  change (CoverScale.sites I 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ) at hbase
  have hr' : 1≤(r:ℝ) := by exact_mod_cast hr
  have scale := (CoverScale.initial_sites I (r := r) (n := n)
    (hbase.trans (le_mul_of_one_le_left (by positivity) hr'))).2
  have hV : (V:ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by simpa [CoverScale.sites,V,Fintype.card_fun] using scale
  have hn : 1 ≤ V := Fintype.card_pos
  have hshape : ((gridShape V dirs).volume V : ℝ) ≤ ((dirs:ℝ)+3)*V := by exact_mod_cast grid_volume hn dirs
  exact hshape.trans (mul_le_mul_of_nonneg_left hV (by positivity))

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedHistorySubdivisionSiteInput

/-! # The input of each geodesic subdivision site in the sparse rectangle -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.RouteRows

open Shortening Shortening.PublicCapacity Crossing Cover Cover.AddressCircuit Epoch
open BinPackingGames.Foundations.Complexity.CookLevin.StatementCircuit
open VPVNP.VerifierNetwork (Frame)
open scoped Classical

/-- Row-major numbering of the old sites and the reserved equality sites. -/
def siteIndex (V E extra : ℕ) : Fin V ⊕ (Fin E × Fin extra) ≃ Fin (V+extra*E) :=
  ((Equiv.refl (Fin V)).sumCongr (finProdFinEquiv.trans (finCongr (Nat.mul_comm E extra)))).trans finSumFinEquiv

/-- Input pins after the single endpoint lookup has been shared. -/
abbrev Joined (Move : Type*) (q l V E w : ℕ) :=
  Pins Move q l V E w ⊕ ((Fin E × Bool) × ProductSlots q l)

variable {I : Type*} [Fintype I] {L h : ℝ} {q V E d w : ℕ}

/-- Select the source origin and the fixed hop slot from a row's finite move
field. Retained vertices use the origin template and their own site address. -/
private noncomputable def originBit (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Option (Hop I L h) ⊕ ProductSlots q (d+1) → Expr (Joined (allowedMoves I L) q (d+1) V E w) :=
  match site with
  | .inl v => Sum.elim (fun t => .const (decide (t=none))) (fun j => .input (.inl (.inr (.inr (.inl (v,j))))))
  | .inr (e,j) => Sum.elim (fun t => match t with
      | none => .const false
      | some (m,i) => if i.val=j.val then .input (.inl (.inl (e,.inr m))) else .const false)
    (fun bit => .input (.inr ((e,true),bit)))

/-- Public input selection for one reserved row of the next site's catalog table. -/
noncomputable def originFrame (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    Frame (Joined (allowedMoves I L) q (d+1) V E w) (Option (Hop I L h) ⊕ ProductSlots q (d+1)) :=
  (Frame.initial id).step (originBit site)

theorem originFrame_size (site : Fin V ⊕ (Fin E × Fin ⌈L/h⌉₊)) :
    (originFrame (I := I) (q := q) (d := d) (w := w) site).size ≤
      Fintype.card (Option (Hop I L h) ⊕ ProductSlots q (d+1)) := by
  apply (Frame.step_size_le _ _ 1 ?_).trans (by simp)
  intro i
  rcases site with v | ⟨e,j⟩ <;> cases i with
  | inr i => rfl
  | inl t =>
    cases t with
    | none => rfl
    | some z =>
      cases z with
      | mk m i =>
        simp only [originBit,Sum.elim_inl]
        first | rfl | split <;> rfl

variable {D : ℕ} {P : Type*} {K : Type*} {bits : P → ℕ}
    (enum : Fin q ≃ I) (p : Pack D P bits K) (r : SiteRoutes p I d L) {s : Shape}
    (row : Rows s p.layout) (dummy : Fin s.edges → p.layout.Site)
    {x : Pins (allowedMoves I L) q (d+1) s.sites s.edges w → Bool}
    (ready : Ready enum p r row dummy x) (fit : s.sites ≤ 2^w)

include ready

/-- Every retained site reads its own original integral tile, even if its name has holes before it. -/
theorem originFrame_old (v : p.layout.Site) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    (originFrame (h := h) (.inl (row.site v))).eval z = Sum.elim (fun t => @decide (t=none) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin v (enum i) : Deck (d+1)))) := by
  intro z
  funext j
  cases j with
  | inl j => simp [originFrame,originBit,Expr.eval]
  | inr j => simpa [originFrame,originBit,Expr.eval,z,endpoints] using ready.origins v j

/-- An inserted equality site reads the precise preceding hop and the common source origin
of that physical wire. No representative or deck rank is searched for. -/
theorem originFrame_inner {e : p.layout.Edge} (he : r.active e) (j : Fin ⌈L/h⌉₊) :
    let z := (endpoints q (d+1) s.sites s.edges w (allowedMoves I L) fit).eval x
    let t : Hop I L h := (r.step e he,⟨j.val, Nat.lt_succ_of_lt j.isLt⟩)
    (originFrame (.inr (row.edge e,j))).eval z = Sum.elim (fun u => @decide (u=some t) (Classical.propDecidable _))
      (productWires (d+1) (fun i => (r.origin (p.layout.src e) (enum i) : Deck (d+1)))) := by
  intro z t
  funext u
  cases u with
  | inr bit =>
    simpa [originFrame,originBit,Expr.eval,z] using endpoints_origin enum p r row dummy ready fit e true bit
  | inl v =>
    cases v with
    | none => simp [originFrame,originBit,Expr.eval]
    | some v =>
      rcases v with ⟨m,i⟩
      by_cases hi : i.val=j.val
      · have hj : i=t.2 := Fin.ext hi
        simpa [originFrame,originBit,Expr.eval,hi,z,endpoints,t,hj] using ready.move e he m
      · have hj : i≠t.2 := fun eq => hi (congrArg Fin.val eq)
        simp [originFrame,originBit,Expr.eval,hi,t,Prod.ext_iff,hj]

end PackedHistoryCircuit.RouteRows

end BorderVNP
end Computability
end OAI

end
