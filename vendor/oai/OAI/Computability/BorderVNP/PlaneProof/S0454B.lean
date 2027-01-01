module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0445B
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0430
public import OAI.Computability.BorderVNP.PlaneProof.S0446
public import OAI.Computability.BorderVNP.PlaneProof.S0410
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0395
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0420B
public import OAI.Computability.BorderVNP.PlaneProof.S0345

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorProgram

/-! # The closed word-RAM evaluator for the finite-field diagonal

The positive branch reconstructs the packed field network and checks the
physical cube declaration, routed bits and host work. Its owned-cell calls
return the signed validator factors and finite-field count products. Each
owned cube vertex contributes the scalar encoded by its selected entry.
The unit branch and the finite 81-word initialization use the same program.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA BorderVNP.Cube BorderVNP.Cube.Tally

variable {n b h K s : ℕ} {F : Type*} [Fintype F]

/-- The real task builder and supplemental typed-geometry writer follow
the finite bit-major report guesser. Empty supplement rows carry the
original stored field-ID count operands. -/
def prepareTasks : Code := .block [
  prepareReports, TypedTaskBuilder.program, CellPacket.Supplement.Batch.entry]

/-- The chronological private field output phase at the supplied prepared memory. -/
def privateReturns : Code := .seq Cells.code CubePacket.code

/-- The continuation at the end of the decoded profile and private-site placement. -/
noncomputable def afterPlacement (table : TableEntry n b h K s → F) : Code := .seq
  (.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route])
  (.seq (openCells table) (.seq prepareTasks privateReturns))

/-- The positive field branch with its real pin, epoch, route, owned table
and cube calls. The true cube table is the only input to this fixed code. -/
noncomputable def positive (table : TableEntry n b h K s → F) : Code :=
  .seq preparePins (.seq Evaluator.epochPlacement (afterPlacement table))

/-- Install the finite literal and extended frame, check the copied
physical broadcast, then dispatch to the actual unit or field evaluator. -/
noncomputable def program (table : TableEntry n b h K s → F) : Code :=
  FiniteDiagonal.dispatchTable FiniteDiagonal.wideStartup (positive table)

/-- The wide-startup profile correspondence applies at the true assembled
positive branch, with exactly its physical suffix. -/
theorem positive_eq_placed (table : TableEntry n b h K s → F) :
    positive table = FiniteDiagonal.placedBody PrivatePlacement.program (afterPlacement table) := rfl

private theorem routing_returns (n K h : ℕ) :
    (Code.block [Packing.Directory.ISA.program,Evaluator.scheduleGroups n (selectorWidth n K h),Evaluator.route]).withoutAccept = true := by
  have ok := publicPhase_returns n K h
  simpa only [publicPhase,Code.block,Code.withoutAccept,show preparePins.withoutAccept=true by decide,
    show Evaluator.epochPlacement.withoutAccept=true by decide,Bool.true_and] using ok

/-- All positive instructions fall through to the unique final accept. -/
theorem positive_returns (table : TableEntry n b h K s → F) : (positive table).withoutAccept = true := by
  have rt := routing_returns n K h
  simp only [positive,afterPlacement,Code.withoutAccept,rt,openCells_returns,
    show preparePins.withoutAccept=true by decide,show Evaluator.epochPlacement.withoutAccept=true by decide,
    show prepareTasks.withoutAccept=true by decide,show privateReturns.withoutAccept=true by decide,Bool.and_self]

/-- At the fetched native table, acceptance is exactly a genuine execution
of the complete concrete evaluator with its precise consumed choice tape. -/
theorem program_execute_iff (table : TableEntry n b h K s → F) {w : ℕ}
    {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {bank : Bank w} {m bits es} :
    TeamRAM.execute ((program table).program.fetch pub macros) ⟨0,bank⟩ m bits = some es ↔
      (∃ t mt, Runs pub macros (program table) bank m es t mt) ∧ es.map TeamRAM.Event.choices = bits :=
  Code.execute_iff_runs (FiniteDiagonal.dispatchTable_withoutAccept
    (by decide : FiniteDiagonal.wideStartup.withoutAccept = true) (positive_returns table))

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeJointChoices

/-! # Unique physical assignment recovered from actual owned-group returns

With the shared selector and crossing streams fixed, all teams' genuine
chronological private words determine one assignment. Re-executing that
assignment gives precisely the observed histories, final register banks and
memories, hence the physical lookup inputs for its private demand and supply
bits. A team owning both ends of a cut still executes both directed rows.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CubeTriple

open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open BorderVNP.Cube.Padding.Banks BorderVNP.Cube.Scatter
open VPVNP.BurstRAM RoutingISA RoutingISA.Owned DiagonalResidueRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0444 (owned_native)
open scoped Classical

variable {w n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable {axis : Fin (n+1)} {select : Packet n d blocks → Selector n K h} {owner : Fin d → Team}

/-- Changing private words keeps the returned public setup valid, including all
routed crossing suffixes and both incident views, provided the common rows agree. -/
theorem setup_assignment {l : TeamRowPrepare.Layout} {select : Packet n l.d blocks → Selector n K h}
    {owner : Fin l.d → Team} {f₀ f : Assignment.Choices b s select axis owner} (code : Team ↪ ℕ)
    (packet single power base stop actual claimed : ℕ) (rows : Sym2 (Fin l.d) → Fin (n+1) → ℕ)
    (pub : Arg → Word w) (initial : Memory w)
    (P : PhysicalSetup (l := l) (Assignment.bankData f₀ packet single) (code ∘ owner) power base stop actual claimed rows pub initial)
    (shared : ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) f₀).1) :
    PhysicalSetup (l := l) (Assignment.bankData f packet single) (code ∘ owner) power base stop actual claimed rows pub initial := by
  let A := Assignment.bankData f packet single
  have cross (a : Assignment.Choices b s select axis owner) (p : Symbols l.d) :
      (((nativeWordsEquiv b s select axis owner) a).1 p).val =
        commonCrossings b axis p select (Assignment.supplies a) (fun z => (Assignment.bankData a packet single).value z.1.val z.2) := by
    rw [nativeWordsEquiv_shared a p]
    exact congrArg (commonCrossings b axis p select (Assignment.supplies a))
      (funext (fun z => (SingleRowData.extendSlots_apply (fun k => Assignment.lookup a (.inl k)) z).symm))
  have seed : Seed A l power pub initial := ⟨P.seed.frame,P.seed.alphabet,P.seed.axis,P.seed.selectorCount,P.seed.loaded,P.seed.labels,P.seed.singles⟩
  have alloc : Allocation A l power base stop w := ⟨P.allocation.packets,P.allocation.singles,P.allocation.orderPackets,
    P.allocation.orderSingles,P.allocation.endFit,P.allocation.frame,P.allocation.header,P.allocation.declaration,
    P.allocation.owners,P.allocation.powers,P.allocation.views⟩
  refine ⟨seed,alloc,P.fits,P.fields,P.directory,P.owners,P.capacity,P.image,P.authentic,P.checker,P.labelsFit,
    P.packetFit,P.capFit,P.afterScratch,P.checkSafe,P.selectorWords,?_⟩
  intro p high own
  have equal := (cross f p).symm.trans ((congrArg (fun words : StrictCrossWords b s select axis => (words p).val) shared).trans (cross f₀ p))
  exact equal.symm ▸ P.crossingWords p high own

/-- Use all other public layout fields supplied by the team while fixing the
two shared dimensions required by its ownership enumeration. -/
def teamLayout (layout : Team → TeamRowPrepare.Layout) (code : Team ↪ ℕ) (d : ℕ) (t : Team) :=
  {layout t with d := d, teamID := code t}

variable (code : Team ↪ ℕ) (layout : Team → TeamRowPrepare.Layout)
variable (packet single power base stop actual claimed : Team → ℕ)
variable (rows : Sym2 (Fin d) → Fin (n+1) → ℕ) (pub : Team → Arg → Word w)
variable (mac : Team → TeamOpcode.Macros w 8) (initialRegs : Team → Bank w) (initial : Team → Memory w)
variable (events : Team → List (TeamRAM.Event w)) (lastRegs : Team → Bank w) (lastMem : Team → Memory w)

/-- For fixed observed shared words, every tuple of actual returning owned-group
histories realizes exactly one distributed private assignment. All of its lookup
operands and private endpoint words occur in the actually returned memories. -/
theorem unique_assignment (observed : Assignment.Choices b s select axis owner)
    (setup : ∀ t, PhysicalSetup (l := teamLayout layout code d t) (Assignment.bankData observed (packet t) (single t))
      (code ∘ owner) (power t) (base t) (stop t) (actual t) (claimed t) rows (pub t) (initial t))
    (runs : ∀ t, Runs (pub t) (mac t) (ownedGroups n b h K s) (initialRegs t) (initial t) (events t) (lastRegs t) (lastMem t)) :
    ∃! f : Assignment.Choices b s select axis owner,
      ((nativeWordsEquiv b s select axis owner) f).1 = ((nativeWordsEquiv b s select axis owner) observed).1 ∧
        ∀ t, ((((nativeWordsEquiv b s select axis owner) f).2 t).val = (events t).flatMap TeamRAM.Event.choices) ∧
          Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t))
            (code ∘ owner) (power t) (base t) (stop t) (initial t) (lastMem t) := by
  let e := nativeWordsEquiv b s select axis owner
  let script (t : Team) := (events t).flatMap TeamRAM.Event.choices
  let length (t : Team) := (teamPrivateKeys b s select axis owner t).length
  let choices : TeamPrivateWords b s select axis owner := fun t =>
    ⟨ChoiceTape.segment (ChoiceTape.extend (script t)) 0 (length t),by simp [ChoiceTape.segment,length]⟩
  let f := e.symm ((e observed).1,choices)
  have ef : e f=((e observed).1,choices) := e.apply_symm_apply _
  have common := congrArg Prod.fst ef
  have each (t : Team) : ((e f).2 t).val=script t ∧
      Readback (l := teamLayout layout code d t) (Assignment.bankData f (packet t) (single t)) (code ∘ owner)
        (power t) (base t) (stop t) (initial t) (lastMem t) := by
    let L := teamLayout layout code d t
    let A := Assignment.bankData f (packet t) (single t)
    have geometry := setup_assignment (l := L) code (packet t) (single t) (power t) (base t) (stop t) (actual t) (claimed t)
      rows (pub t) (initial t) (setup t) common
    obtain ⟨xs,u,mu,canon,bits,_,read⟩ := native_run geometry (mac t) (initialRegs t)
    have tape := nativeWordsEquiv_teamRows code f t L rfl rfl (packet t) (single t)
    have hit := congrArg (fun z : StrictCrossWords b s select axis × TeamPrivateWords b s select axis owner => (z.2 t).val) ef
    have spelled : xs.flatMap TeamRAM.Event.choices = (choices t).val := bits.2.1.trans (tape.symm.trans hit)
    obtain ⟨rest,extra,agree⟩ := ChoiceTape.compatible (script t) (length t)
    have same := (congrArg (· ++ rest) spelled).trans agree
    obtain ⟨equal,_,terminal⟩ := unique_returns ((ownedGroups n b h K s).program_tag_native (owned_native ..)) canon (runs t) same
    exact ⟨tape.trans (bits.2.1.symm.trans (congrArg (List.flatMap TeamRAM.Event.choices) equal)),terminal ▸ read⟩
  refine ⟨f,⟨common,each⟩,?_⟩
  intro other yes
  exact e.injective (Prod.ext (yes.1.trans common.symm) (funext fun t => Subtype.ext ((yes.2 t).1.trans (each t).1.symm)))

end FiniteEvaluator.CubeTriple

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedBirthTagModels

/-! # The physical original-digit predicate on the actual initial seed state

The slot/copy/tile choices extracted from raw physical banks are the very
same independent digits that the original tagged seed reads. After the
private choices are transposed into leaf tuples the predicate has no extra
passing, staging or global wire consistency hypothesis.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open Diagonal.CellEntries Inherited.Site.Programs
open scoped Classical
set_option maxHeartbeats 2200000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the deck-site equality of the routed fine assignments. -/
noncomputable local instance birthChoicesDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))

variable {Gadget : Type} (number : Gadget ↪ ℕ)

open BorderVNP.Cube.Physical.NativeAssignments
open BorderVNP.Epoch.Round
attribute [local instance] portFintype

variable {leaves : ℕ}
local notation3 "slabs" => fun j : Fin leaves × (Fin axes → Deck (d+2)) =>
  W.seedSlab position tag siteID edgeID portID j.2
local notation3 "hidden" z => W.bottomChoicesEquiv position edgeID slabs (fun _ => rfl) z

omit [NeZero D] in
/-- At each original host the named fine-wire predicate equals the physical
offset-zero work predicate extracted before any row or guard was evaluated. -/
theorem seedBirthPredicate_bottomChoices (z : BottomChoices slabs (fun _ => copies))
    (leaf : Fin leaves) (c : Fin axes → Deck (d+2)) (work : ℕ → Bool) :
    W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf) work ↔
      birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
  unfold DeckGrid.WiredWitness.seedBirthPredicate birthPredicate
  apply forall_congr' fun i => forall_congr' fun k => ?_
  rw [W.bottomChoicesEquiv_read position edgeID slabs (fun _ => rfl) z leaf i c, Equiv.symm_apply_apply]
  rfl

variable (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K)
    (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) (60*TeamScales.logWidth r n) 0 → Bool)

local notation3 (prettyPrint := false) "a₀" => seedState S G d order position copies table words

/-- On the actual measured initial program and the true returned incidence
directory, every original leaf models its genuine extracted work choices. -/
theorem seedBirthPrograms_tagModels (z : BottomChoices slabs (fun _ => copies)) (leaf : Fin leaves) :
    TagModels (a₀).pack.layout (a₀).rows.edge groups
      (seedBirthPrograms S order position W tag siteID edgeID portID table words)
      ((W.bundle (Gadget := Gadget) position copies ((hidden z) leaf)).tags) number
      (fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work) := by
  have model := wiredSeedStatePrograms_tagModels S W position tag siteID edgeID portID copies number
    ((hidden z) leaf) table words
  have pred : (fun c => W.seedBirthPredicate position tag siteID edgeID portID c ((hidden z) leaf)) =
      fun c work => birthPredicate slabs (fun _ => copies) z (leaf,c) work := by
    funext c work
    exact propext (seedBirthPredicate_bottomChoices W position tag siteID edgeID portID copies z leaf c work)
  exact pred ▸ model

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedSewnGuards

/-! # Private guard invariants on the physically initialized signed grid -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

open Cover Crossing BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Packing Packing.DeckGrid Packing.PhysicalEpochs
open Diagonal.ExternalSew Diagonal.ExternalSew.RowTrace TeamContraction GridPlacement Shortening.PreparedBins
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar Inherited BottomGridBank BottomReports DeckGrid.WiredWitness
open scoped Classical
attribute [local instance] portFintype
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} (S : SiteSchedule e)
    {R r t pins link inner n g d : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : (Fin r × Fin (publicWidth G)) ↪ Fin np) (copies : ℕ)

/-- Use the routed grid's equality instance in the signed seed incidence directory. -/
noncomputable local instance guardFieldDeckEq {q l : ℕ} : DecidableEq (Fin q → Deck (l+2)) := Classical.decEq _

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount (Fintype.card (Cube D)) d
local notation "degree" => Fintype.card (Direction axes)
local notation "K₀" => seedBoxCapacity n r axes d degree
local notation "channels" => Shortening.PublicCapacity.Rows.edge (groupedGridRows G axes d order position copies)
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation "L₀" => seedBundle G axes d order position copies

variable {w : ℕ} (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (words : Pins S (d+1) (SelectedSchedule.boundary S (d+1)) w 0 → Bool)
local notation "state₀" => seedState S G d order position copies table words

/-- The actual private verifier banks meet the guard hypotheses at every bottom
site in the selected machine's finite enumeration. -/
theorem wiredSeedStatePrograms_guards (U : ℕ) (v : (state₀).pack.layout.Site) :
    let src := wiredSeedStatePrograms S W position tag siteID edgeID portID copies table words v
    src.birth.Local ∧ src.birth.RelativeBoxes ∧
      src.program.CompilerFields e (max (tableLimit e) (max 8 K₀)) U ∧ src.program.SignFree := by
  intro src
  have bottom := W.seedBorn_guard position tag siteID edgeID portID channels groups v copies
  exact ⟨bottom.1,bottom.2,
    W.seedBorn_compilerFields position tag siteID edgeID portID channels groups v e copies _ U
      ((le_max_left ..).trans (le_max_right ..)) ((le_max_right ..).trans (le_max_right ..)),
    W.seedBorn_signFree position tag siteID edgeID portID channels groups v copies⟩

end PackedHistoryCircuit.Normalized.EnrichedOuter.Boundary

namespace PackedHistoryCircuit.Normalized.SelectedSchedule

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.ExternalSew
open TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter Boundary GridHosts
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2200000
set_option maxRecDepth 5500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r t pins link inner n g d copies T w : ℕ} {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner n Edge}
    {len : Fin n} {key : Fin g}
    {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order key)
    (pos : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order pos copies).Tables K)
    {budget : ℕ → ℕ} {cap : ℕ → ℕ → ℕ} {deep : S.floor+1+S.drop*T ≤ d+1}
    (C : Compiled (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) =>
      copies*inputBlockWidth r n (Fintype.card (Cube D)) d) deep budget cap w)
    (words : Pins S (d+1) (boundary S (d+1)) w 0 → Bool)
    (good : Good budget 0 (seedState S G d order pos copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    {nc : ℕ} (ids : Fin (tileCount (Fintype.card (Cube D)) d) ↪ Fin nc)
    (number : e.Entry → ℕ)
    (real : Wiring R r t pins link inner n Edge)
    (count : (fan S)^T*copies = R+1)
    (hp : (fieldSewParams real (Fintype.card (Cube D)) d).Valid)
local notation "axes" => Fintype.card (Cube D)
local notation "adm" => Good (S := S) (start := d+1) (P := Fin (tileCount axes d))
  (bits := fun _ => copies*inputBlockWidth r n axes d) (shape := boundary S (d+1)) (w := w) budget
local notation "leaf" => (Subtype.mk (seedState S G d order pos copies table words) good : Admissible adm 0)
local notation "src" => wiredSeedStatePrograms S W pos tag sites edges ports copies table words
local notation "dir" => C.privateSiteRows ids seeds
local notation "lastPorts" => Flat.portRows T (privatePorts S ids T)

variable (placed : (seedState S G d order pos copies table words).pack.layout =
      (wiredGrid real (Fintype.card (Cube D)) d order pos).groupedRepeat
        (fun _ : Fin (tileCount (Fintype.card (Cube D)) d) => inputBlockWidth r n (Fintype.card (Cube D)) d) order copies)

/-- Every field of the true stored-program compiler has its original relative
address and global scalar bounds after exterior sewing. The same scalar bound
can be used for all teams and all vertices of the public execution. -/
theorem signedSewn_compilerFields (U : ℕ) (fits : ∀ z, number z ≤ U)
    (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index) (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.program.CompilerFields e
      (max (tableLimit e) (max 8 (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))) U := by
  have initial := wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U
  have bound := C.machine.historyPrivatePrograms_compilerFields dir number leaf src (le_max_left ..) fits
    (fun u => (initial u).2.2.1) T le_rfl q v
  exact SewnField.stage_compilerFields e _ _ _ _ _ bound

/-- At each genuine sewn vertex the native guard reads its finite bank with
the original relative box addresses. Copy/zero wiring preserves the positive
sign and the stored private width and row format. -/
theorem signedSewn_wellFormed (q : (packHistory (Subtype.mk (seedState S G d order pos copies table words) good) C.machine.epoch T).Index)
    (v : (enrichedSewnLayout real axes d order pos count C.machine leaf placed q).Site) :
    let L := enrichedSewnPrograms real axes d order pos count C.machine leaf placed lastPorts hp q
      (C.machine.terminalPrivatePrograms dir number leaf src q) v
    L.birth.Local ∧ L.program.Schema ∧ L.program.RelativeBoxes ∧ L.program.SignFree := by
  let U := Finset.univ.sup number
  have fits (z) : number z ≤ U := Finset.le_sup (Finset.mem_univ z)
  let site := C.machine.terminal_sewn_guard dir number leaf src q (le_max_left ..) fits
    (wiredSeedStatePrograms_guards S W pos tag sites edges ports copies table words U) v
  exact site _ _

end PackedHistoryCircuit.Normalized.SelectedSchedule

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeDemandCore

/-! # Private coordinates selected by the same directory as the signed packet -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- All private call indices on the native packet. The prefix scan of the
actual delivery rows determines both the padded slots and greedy owners. -/
noncomputable def checkedDirectory
    (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1))) :
    CoreDirectory N cube.pred d (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) cube.b cube.h cube.copies r where
  cells := C
  siteRows := sv
  edgeRows := ne
  portRows := np
  cell := cell
  siteID := site
  edgeID := edge
  portID := port
  programs := state
  owners := greedyOwner r cube.b cube.width (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd) recv cost
  slot := meanPackedEmbedding N cell recv cost (cableOrder N cell edge) (List.finRange C)
    (List.nodup_finRange C) (by ext; simp) cube.pred d hd cube.block_pos budget

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
