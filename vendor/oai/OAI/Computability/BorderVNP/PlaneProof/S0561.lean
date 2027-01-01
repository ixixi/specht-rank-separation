module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0520B
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0496B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedTermTotals

/-! # Original polynomial columns of the canonical frozen term -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.Inherited Packing.DeckGrid Packing.PhysicalEpochs Diagonal Diagonal.CellEntries
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales BorderVNP.Cube.Physical.NativeAssignments BorderVNP.Cube
open Branch ResidueBox ResidueIndex ResiduePins
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option Elab.async false
set_option maxHeartbeats 2400000
set_option maxRecDepth 7000
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K F : Type} [Field K] [Field F] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r pin link k d a regs rw ec width s copies T header work : ℕ}
    (plan : SeedPlan S (k+1) r d T copies header work) (cube : FixedCube F) (φ : F →+* K)
    (ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))) {qchar : ℕ}
    {common : CommonField e (φ ∘ cube.table) qchar k s ord} (chart : AdvisedBranch common)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
local notation3 (prettyPrint := false) "pins" => (pairedTableParameters (k+1) s+2)*pin
local notation3 (prettyPrint := false) "scalarIDs" => e.Entry ⊕ TableEntry cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "code" => (ParseTable.numberedLabelEquiv ord k s).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "num" => (Fintype.equivFin (scalarIDs)).toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "axes" => Fintype.card (Cube D)
local notation3 (prettyPrint := false) "tiles" => GridHosts.tileCount axes d
local notation3 (prettyPrint := false) "G₀" => tapeTemplate p fit pins
variable {order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d order position copies).Tables K)
local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "mass" => initialMass (D:=D) (k+1) r d copies header
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := 60*logWidth r (k+1)) (boundaryBudget S mass)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin)) d order position copies table words))
    (seeds : ∀ h, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) h) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies = R+1)
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
local notation3 (prettyPrint := false) "Y" => chart.gadgets ∘ Sum.inl
local notation3 (prettyPrint := false) "Hist" => (packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).Index
variable (hp : (fieldSewParams (SewnTape.wiring p fit free ((pairedTableParameters (k+1) s+2)*pin)) (Fintype.card (Cube D)) d).Valid)
    (α ξ : ℝ) (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells) (gap : ℕ)

attribute [local instance] selectedBatchFinite

local notation3 (prettyPrint := false) "packets" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap
local notation3 (prettyPrint := false) "banks" => canonicalBank (G := G₁) hp.block (GridHosts.gridRoom G₁ Fintype.card_pos)
local notation3 (prettyPrint := false) "tags" => EnrichedTape.tags (Gadget := scalarIDs) p fit W position free count M leaf rfl
  Y chart.preserves_paid Sum.inl hp.block
local notation3 (prettyPrint := false) "dir" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count Sum.inl num hp
local notation3 (prettyPrint := false) "rawWidth" => Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool
local notation3 (prettyPrint := false) "put" => (Sum.inr : TableEntry cube.pred cube.b cube.h cube.copies cube.width → scalarIDs)

local notation3 (prettyPrint := false) "Term" => selectedSignedTerms plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

local notation3 (prettyPrint := false) "nativeAssigned" => selectedSignedAssigned plan cube φ ord chart p fit W position
  sites edges ports table words good free count hp α ξ calibrated lit hd number gap

/-- The original numbered polynomial exponent at one scalar or parameter
column, summed in original batch order. -/
noncomputable def signedTermTotals (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) :
    Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs)) → ℕ :=
  let t : Tally (Fin (R+1)) (Fin (pairedTableParameters (k+1) s)) scalarIDs (Nat.clog 2 (r*(2*k+1)+1)) := nativeAssigned raw path
  let t' := Tally.numberScalars t (Fintype.equivFin (scalarIDs))
  fun c => ∑ u : Fin (R+1),DiagonalTallyRAM.tallyRow (R:=R+1) (h:=pairedTableParameters (k+1) s)
    (u:=Fintype.card (scalarIDs)) (b:=Nat.clog 2 (r*(2*k+1)+1)) t' u c

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedWriterReportFrame

/-! # Compacted row count of the same returned writer and report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator ScheduleClock SignedTaskArena TeamContraction.ProcessorSlots
open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {w teams : ℕ} {task : SignedTaskArena.Layout} {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {original reported later : Memory w}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "f" => Layout.fromFrame ((pub 0).val) (readings reported)

set_option maxHeartbeats 900000 in
/-- A report and its retained writer agree on the number of populated raw
rows in their common frame, including reports with arbitrary guessed bits. -/
theorem SparseEmission.issuedWriterFrame
    {fit : (Layout.fromFrame ((pub 0).val) (readings reported)).Fits w (readings reported)}
    {cells : task.fragments.cells=(Layout.fromFrame ((pub 0).val) (readings reported)).cells}
    (e : SparseEmission task f reported fit cells)
    (A : StartupArena) {ctl offsets reserve axes groups cap width query guesses gates : ℕ}
    (addresses : task.FinishAddresses A ctl reserve axes groups cap width w query guesses gates)
    (atFrame : head=A.frame)
    (geometry : SparseGeometry task f offsets ctl)
    (controls : ∀ i : Fin 37, readings reported (ctl+i.val)=task.controls i.val)
    {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {owner : ℕ → Fin (teams+1)} {decl : LengthDeclaration task.cube.n task.cube.header.d}
    {group : Fin task.cube.header.d → Fin (teams+1)} {pinLayout : Pins.Layout}
    {r s : Bank w} {events : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub mac r original events s later)
    (done : ReturnedWriters task.cube dir pp lp owner decl group pinLayout W)
    {before : ℕ → ℕ} (words : ReportWords task head (readings original) before (readings reported) true) :
    IssuedReportFrame task pub reported offsets ctl (dir.directory pp lp).length := by
  apply e.issuedFrame A addresses atFrame geometry controls
  have field := words.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  have same := done.low (head+9) (by have := words.primary; omega)
  exact field.trans ((congrArg Fin.val same).symm.trans done.emission.demand.count.symm)

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedLaunchedCells

/-! # The signed argument source on the attained sparse emission and task return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type} {pub : Arg → Word w} (mac : TeamOpcode.Macros w 8) (s : Bank w)

set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

set_option maxHeartbeats 1400000 in
/-- The canonical sparse argument input and its submitted logical cells are
chosen on the actual post-report RAM. Every consumed row is the one assigned
to this team's compact ordinal. The same sampled report bits, immutable
geometry, private clock and physical packed words feed the native evaluator. -/
theorem SparseEmission.signed_call_input {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (ownerOrder : ∀ i, (row i).number.val=idx i.val)
    (rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val))
    (publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted)
    (geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length)
    (description : ℕ)
    (originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description)
    (sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride)
    (stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built)
    (sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride)
    (paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25) :
    ∃ arg : SparseCallInput pub patch.built, ∃ decoded : SparseArgumentCells n arg,
      decoded.rows.cells=logical ∧
      decoded.rows.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra arg ∧
      arg.count=num ∧ arg.owned=os ∧ arg.tasks=task ∧ (∀ i : Fin num, arg.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      ∀ r : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac s patch.built,
        ∃ result : GeneratedCells SparseExterior.driver n pub r.val.2.2,
          result.cell=logical ∧ result.payload=decoded.rows.payload ∧
          let f := CellDispatch.Frame.ofMemory pub r.val.2.2
          f.base+3*f.count≤2^w := by
  let p := patch.placed
  let gs := patch.geometry
  let extra := patch.extra
  have bounds := e.globalCells_bounds row ownerOrder
  have receipt := e.globalCells_initial row ownerOrder patch place geo limit
  have span := patch.span
  have order := a.sparse_order place.cells
  have part : a.fragments.start ≤ a.fragments.external ∧ a.fragments.external ≤ a.fragments.limit := by
    dsimp only [FragmentArena.Layout.external,FragmentArena.Layout.cursors,FragmentArena.Layout.triples,
      FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.limit,FragmentArena.Layout.counts]
    omega
  have addresses : (R).sorted+(R).padded ≤ a.before.merged ∧ ctl+37 ≤ a.before.merged ∧
      ctl+37 ≤ a.fragments.start ∧ frame+112 ≤ a.fragments.start := by
    have bankStart := order.1.trans order.2.1
    have bankMerged := bankStart.trans (part.1.trans (part.2.trans order.2.2.1))
    exact ⟨place.sortedBank.trans bankMerged,place.beforeBank.trans bankMerged,
      place.beforeBank.trans bankStart,place.beforeControl.trans ((Nat.le_add_right ..).trans (place.beforeBank.trans bankStart))⟩
  have high₀ : a.before.merged+a.cube.cells ≤ a.before.limit := order.2.2.2.1.trans
    ((Nat.le_add_right ..).trans order.2.2.2.2.1)
  have calls := patch.room.calls
  change a.before.limit+3*a.cube.cells<2^w at calls
  have four : a.before.four+4*a.cube.cells≤a.before.limit := by
    have cap := Nat.mul_le_mul_left 4 place.cells
    change 4*a.cube.cells ≤ 4*a.before.bound.cells at cap
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six]
    omega
  have width : raw (frame+30)=w := by
    rw [e.original _ (by rw [geo.control]; have := place.beforeControl; omega) (.inl (by omega))]
    exact word
  have loaded (j : ℕ) (hj : j ∈ [11,17,31,32,34,35,36]) : raw (ctl+j)=a.controls j := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
    rw [e.original _ (by rw [geo.control]; omega) (.inl (by omega))]
    exact controls ⟨j,by omega⟩
  have hiSupp : a.fragments.external ≤ (R).supplemental := part.2.trans (Nat.le_add_right ..)
  have sections := MergeSections.of_public_private R p gs extra description publicEnd geometry (fun c hc j hj => by
    obtain ⟨lo,hi,body⟩ := originals c hc j hj
    exact ⟨lo,hi.trans hiSupp,body⟩) sup
  have zones (i : ℕ) (hi : i < num) := a.produced_signed_sections team frame offsets ctl live ports raw p gs extra place patch.room span
    publicEnd geometry (fun c hc j hj => by
      obtain ⟨_,hi,body⟩ := originals c hc j hj
      dsimp only [p]
      omega) sup (fun j hj => (stored j hj).prefixEnd) hi
  obtain ⟨ranges,regions,arenas⟩ := a.produced_sparse_safety team frame offsets ctl live ports raw p gs extra
    patch.built field place patch.room patch.image span rank sections stored zones (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) sizes
  have cap := produced_call_cap (w:=w) (n:=n) a R raw p gs extra field (fun c hc own => (paid c hc own).1)
  have mergedLimit : a.before.merged ≤ a.before.limit := (Nat.le_add_right _ _).trans high₀
  have frameMerged := addresses.2.2.2.trans (part.1.trans (part.2.trans order.2.2.1))
  have controlCalls := addresses.2.1.trans mergedLimit
  have controlTasks : ctl+37 ≤ (R).tasks := controlCalls.trans (Nat.le_add_right ..)
  let input := SparseCallInput.ofOwned (n:=n) pub mac s patch.built a R raw p gs extra field fp taskFields patch.room
    patch.image width (show ctl+36<2^w by omega) (four.trans (by omega)) rfl rfl rfl rfl place.cells loaded span
    ⟨place.primary,frameMerged⟩ ⟨addresses.1.trans mergedLimit,high₀⟩ place.beforeControl ⟨controlCalls,controlTasks⟩ place.controller
    (.inl addresses.2.1) (addresses.2.2.2.trans part.1) stored ranges (fun c hc own => (bounds c hc own).1)
    (fun c hc own => (bounds c hc own).2.1) (fun c hc own => (bounds c hc own).2.2.1)
    (fun c hc own => (bounds c hc own).2.2.2.1) (fun c hc own => (bounds c hc own).2.2.2.2)
    receipt regions arenas cap
  let actual : SparseArgumentCells n input :=
    SparseCallInput.ofOwnedCells pub mac s patch.built a R raw p gs extra field (fun c hc own => (paid c hc own).2)
  have roster : ProducedRoster a R raw p gs extra input := SparseCallInput.ofOwned_roster a R raw p gs extra field
  refine ⟨input,actual,rfl,rfl,roster,rfl,rfl,rfl,fun i => e.globalCells_at row i,?_⟩
  intro r
  rw [input.return_memory r]
  have packed := actual.rows.packed
  have frameKept := input.typed.control.survives.1
  refine ⟨⟨actual.rows.cells,actual.rows.payload,?_⟩,rfl,rfl,?_⟩
  · rw [frameKept]
    exact packed
  · rw [frameKept]
    exact actual.extent

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
