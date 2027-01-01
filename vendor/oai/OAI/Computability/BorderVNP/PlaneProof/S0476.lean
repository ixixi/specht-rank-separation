module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0469
public import OAI.Computability.BorderVNP.PlaneProof.S0469B
public import OAI.Computability.BorderVNP.PlaneProof.S0465
public import OAI.Computability.BorderVNP.PlaneProof.S0455
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0387
public import OAI.Computability.BorderVNP.PlaneProof.S0435B
public import OAI.Computability.BorderVNP.PlaneProof.S0446B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTaskOutput

/-! # The exact intermediate RAM of every returned finite report history

Each actual task return came from a published seven-word task table on its
own observed scalar-report bits. The supplemental splice writes the final
RAM from that specific table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA CellPacket.Supplement
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429B (rebit_inputs bits_rebit)

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
  (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (Y : CubePacket.Inputs n b h K s F)
  (report : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
  (supp : ℕ → Batch.Cell) (count controls : ℕ) (bank : Bank w) (mem : Memory w)
  (start : Setup pub mem report rows tasks supp count controls)
  {packet cell deck stop : ℕ} (placed : Placement pub Y report rows tasks supp count packet cell deck stop)
  (original : CubePacket.Prepared Y pub mem)

include start placed original in
/-- Reconstruction from any native return of the report, task writer and splice.
The recovered prefix and its published data are at the real cutoff immediately
before that splice. -/
theorem return_image (x : Evaluator.Returns prepareTasks pub mac bank mem) :
    let stream := x.val.1.flatMap TeamRAM.Event.choices
    ∃ middle : Memory w, readings middle=tasks.published (Reports.image report (Reports.rebit rows stream) (readings mem)) ∧
      x.val.2.2=Batch.written middle supp count := by
  let tape : ReportTape rows := ⟨_,choices_length pub mac report rows tasks supp count controls bank mem start x⟩
  obtain ⟨fields,room,launch⟩ := start.typed tape
  have inputs := rebit_inputs report report.headers rows (readings mem) tape.val tape.property.symm.le start.headers start.rooms start.apart
  obtain ⟨_,_,_,_,_,_,_,⟨middle,image,writes⟩,unique⟩ := run_image pub mac Y report (Reports.rebit rows tape.val)
    tasks supp count controls (placed.rebit pub Y report rows tasks supp count tape) bank mem original start.ptr
    ((Reports.rebit_length rows tape.val) ▸ start.seed) start.frame start.control
    ((Reports.rebit_length rows tape.val) ▸ start.endHeaders) inputs fields room launch
  have same : x.val.1.flatMap TeamRAM.Event.choices=(Reports.rebit rows tape.val).flatMap Reports.Row.bits := by
    rw [bits_rebit,List.take_of_length_le tape.property.le]
  exact ⟨middle,image,(unique _ _ _ x.property same).2.2.trans writes⟩

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveOwnedReports

/-! # The real positive private weight on all physically received report assignments -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.JoinedCells

open VPVNP.BurstRAM TeamContraction CompactMachine CellMacro.Generator DiagonalTallyCellReports CellSparse
open scoped Classical BigOperators

variable {T w n : ℕ} {gen : Fragment IO} {Prefix : Fin T → Type}
    {pub : Fin T → Arg → Word w} {mem : ∀ u, Prefix u → Memory w}
    {rows : ∀ u a, GeneratedCells gen n (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem rows pre) (z : J.Private)
    {layout : Fin T → ReportLayout} (ss : ∀ u, List (AssignedCell (layout u)))
    (r : ∀ u, ReportAssignments ((ss u).map AssignedCell.report))

/-- A physical bijection from all actual received owned rows to the joined
cell names, together with the contents supplied at each address. This is
only a comparison of typed directories and literal bits. -/
structure ReportImage where
  /-- Enumerate the cells in each physical report batch. -/
  number : (Σ u : Fin T, Fin (ss u).length) ≃ J.Cell
  directory : ∀ u i, (J.cells (number ⟨u,i⟩)).directory=((ss u).get i).augmented
  privateBits : ∀ u i, List.ofFn (z (number ⟨u,i⟩))=List.ofFn ((ss u).get i).assignment
  external : ∀ u i, (J.cells (number ⟨u,i⟩)).external=((ss u).get i).boundary++
    ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)).bits

/-- Exact correspondence on an arbitrary received report, before the
shared subtotal check or the lead entry is evaluated. A malformed report
removes the term at its private native cell. -/
theorem privateWeight_reports (I : J.ReportImage z ss r) (ok : ∀ u s, s ∈ ss u → s.Passing w n) :
    J.privateWeight z ≠ 0 ↔ ∀ u, ∃ ts, BatchReturns w n (ss u) (r u).val ts := by
  have weight (u : Fin T) (i : Fin (ss u).length) :
      (J.cells (I.number ⟨u,i⟩)).directory.weight (lookup (List.ofFn (z (I.number ⟨u,i⟩))++
        (J.cells (I.number ⟨u,i⟩)).external))=
      ((ss u).get i).reportWeight ((r u).val.get (Fin.cast (assignedRows_length (r u)).symm i)) := by
    rw [I.directory,I.privateBits,I.external,← List.append_assoc]
    rfl
  unfold privateWeight
  rw [Finset.prod_ne_zero_iff]
  simp only [Finset.mem_univ,forall_const]
  constructor
  · intro h u
    apply (assignedRows_iff (ss u) (ok u) (r u)).mp
    intro i
    rw [← weight u i]
    exact h (I.number ⟨u,i⟩)
  · intro h c
    obtain ⟨⟨u,i⟩,rfl⟩ := I.number.surjective c
    rw [weight]
    exact (assignedRows_iff (ss u) (ok u) (r u)).mpr (h u) i

end RoutingISA.Evaluator.JoinedCells

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCompiledGuardedHistory

/-! # The concrete positive-core fiber of the selected signed evaluator

The public seed plan fixes the original rows, the compiler, the physical
program and the packet. A pin fills the already placed free words. A
complete guarded choice then reconstructs its original verifier witnesses
and one passing path of that very packet. -/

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
local notation3 (prettyPrint := false) "terms" => EnrichedTape.tags p fit W position free count M leaf rfl y hy pos hp.block q
local notation3 (prettyPrint := false) "guards" => signedSewn_wellFormed W position code sites edges ports table C words good seeds key
  (num ∘ pos) G₁ count hp rfl q

/-- The monomial words use the independent, row-major original batch indices. -/
noncomputable local instance signedCoreBatchFinite {fan copies T : ℕ} : Fintype (Port fan (Fin copies × Unit) T) :=
  Replay.batchFinite fan (Fin copies × Unit) T

/-- The same selected data are observed on the native sparse address space
used by the routed core. -/
theorem signedCore_model (z : BottomChoices slabs (fun _ => copies)) :
    Site.Programs.TagModels net (B).edgeID (B).portID (B).programs (terms (hidden z)).tags num
      (Site.Programs.carryPred host (birthPredicate slabs (fun _ => copies) z)) :=
  frozenSigned_tagModels p fit W position code sites edges ports table C words good seeds free count y hy pos num hp q z

/-- Each original work slab has the retained copy width on this addressed array. -/
theorem signedCore_widths (j : Fin ((fan S)^T) × (Fin axes → Deck (d+2))) :
    ((B).programs (host j)).birth.work = copies*(slabs j).stride :=
  frozenSigned_birthWidth p fit W position code sites edges ports table C words good seeds free count pos num hp q j

/-- The packet in the monomial expansion and the private checker have one
identical passing predicate, including on a selected entry of value zero. -/
theorem signedCore_passing (z : Fin ((fan S)^T) → Fin copies → W.Hidden position)
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d)) :
    (B).Passing (terms z).tags pin cubePos = (packed).Passing (terms z) pin cubePos := rfl

/-- Both directions of the actual selected public-history fiber. The bank
and routed assignments use the current owned cells, and the output indices
are the independently guessed original verifier witnesses and the physical
cube path on the fixed packet of this public history. -/
noncomputable def signedPinnedPaths
    (cubePos : TableEntry cube.pred cube.b cube.h cube.copies cube.width → Gadget)
    (pin : Ports (fun _ : FreeBlock R tiles => GridHosts.inputBlockWidth r (k+1) axes d)) :
    {v : (B).Route cube.width × (B).Bank // (B).Guard pin v} ≃
      (Σ z : Fin ((fan S)^T) → Fin copies → W.Hidden position, (packed).Passing (terms z) pin cubePos) :=
  let widthAt := signedCore_widths plan p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number gap
  let modelAt := signedCore_model plan p fit W position code sites edges ports table words good seeds free count y hy pos num hp q
    cube α ξ calibrated lit hd number gap
  let legal := signedCore_wellFormed plan p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number gap
  let decode := (B).guardedPathEquiv host slabs (fun _ => copies) widthAt num hidden (fun z => (terms z).tags)
    modelAt (fun v => ⟨(legal v).1,(legal v).2.1,(legal v).2.2.1⟩) pin cubePos
  decode.trans (Equiv.sigmaCongrRight fun z => Equiv.cast (signedCore_passing plan p fit W position code sites edges ports
    table words good seeds free count y hy pos num hp q cube α ξ calibrated lit hd number gap z cubePos pin))

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReportBindings

/-! # The native binding scan on arbitrary reports for the original retained sites

The scalar writer walks the immutable marked positions in stable source order. Its
private-use cursor starts after the supplied bank and the count digits and advances
by the actual expanded multiplicity of each source. Thus the native record stream
is the same ordered supplemental directory even on unsuccessful report guesses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open CellSparse Packing.BottomReports

/-- The native writer at a single immutable source emits its original stage ties and
zero padding, using the public stride and the current private-use cursor. -/
theorem physicalBundle_rows (b : Bundle) (body : List Factor) (bank : ℕ → Bool) (q : LocalReportCursor)
    (stride : b.header.stride = bottomStride b.header.orig b.header.cap) :
    (physicalBundle b.header body b.factors bank).rows q =
      reportRows b.header.boxBase b.header.orig b.header.cap b.header.copies q.privateUse b.factors := by
  let f := b.header.writer q.packed q.privateUse q.supplement q.previousRows
  let native := physicalBundle b.header body b.factors bank
  change f.rows native.relative (positions b.header.orig b.factors).length ++
    [f.zeroRow (positions b.header.orig b.factors).length] = _
  rw [positions_length]
  apply writer_reportRows f b.factors native.relative stride
  intro i
  have hi : i.val < (positions b.header.orig b.factors).length := i.isLt
  simp only [ReportBundle.relative,native,physicalBundle,List.getElem?_eq_getElem hi,
    Option.map_some,Option.getD_some]
  rfl


/-- The native cell traversal uses exactly the cumulative marked-copy offsets of
the mathematical supplement for the listed sources, in their given order. -/
theorem bindingRows_physical {J : Type*} (origins : List J) (b : J → Bundle)
    (body : J → List Factor) (bank : J → ℕ → Bool) (q : LocalReportCursor)
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    bindingRows (origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j)) q =
      supplements q.privateUse (origins.map b) := by
  induction origins generalizing q with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,bindingRows,supplements]
    rw [physicalBundle_rows _ _ _ q (stride j List.mem_cons_self),
      ih _ (fun u hu => stride u (.tail _ hu))]
    simp only [LocalReportCursor.advance,ReportBundle.useCount,physicalBundle,positions_length,Bundle.useBits]

/-- Count and use choices do not occur in the native strided binding records or
in the updates of the binding cursor. -/
theorem bindingRows_tapeBundles (a : ℕ → Bool) (p : ℕ) (bs : List ReportBundle) (q : LocalReportCursor) :
    bindingRows (tapeBundles a p bs) q = bindingRows bs q := by
  induction bs generalizing p q with
  | nil => rfl
  | cons b bs ih =>
    simp only [tapeBundles,bindingRows,ih]
    rfl

/-- The individual assigned cell is the original owned cell with a slice of the
single finite native tape. Its slice starts after precisely the preceding cells. -/
private theorem tapeCells_get {l : ReportLayout} (a : ℕ → Bool) (p : ℕ) (cs : List (ReportCell l))
    (i : Fin cs.length) :
    (tapeCells a p cs)[i.val]'(by simp) =
      cs[i.val].withTape a (p+((cs.take i.val).map ReportCell.tailWidth).sum) := by
  induction cs generalizing p with
  | nil => exact i.elim0
  | cons c cs ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [tapeCells]
    · simpa only [Fin.val_succ,tapeCells,List.getElem_cons_succ,List.take_succ_cons,
        List.map_cons,List.sum_cons,Nat.add_assoc] using ih (p+c.tailWidth) j

theorem ReportAssignments.length {l : ReportLayout} {cs : List (ReportCell l)} (rows : ReportAssignments cs) :
    rows.val.length = cs.length := by
  simpa only [eraseReportBits,tapeCells_length] using congrArg List.length rows.property

/-- The assigned row keeps every geometric field of the original. The reconstructed
tape contains its actual guessed bits, regardless of whether any checker accepts. -/
theorem ReportAssignments.row_eq {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) :
    let tape := (reportAssignmentEquiv cs).symm rows
    let a (k : ℕ) := if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false
    rows.val[i.val]'(i.isLt.trans_eq rows.length.symm) =
      cs[i.val].withTape a ((cs.take i.val).map ReportCell.tailWidth).sum := by
  intro tape a
  have eq : cellsOfTape cs tape = rows.val :=
    congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  have spec := tapeCells_get a 0 cs i
  simp only [Nat.zero_add] at spec
  change (cellsOfTape cs tape)[i.val]'_ = _ at spec
  simpa only [eq] using spec

/-- Arbitrary sampled counts and use bits on a genuine ordered input leave its
native binding stream at this row unchanged. -/
theorem assigned_bindingRows {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) = bindingRows cs[i.val].bundles (cs[i.val].localStart q) := by
  dsimp only
  rw [rows.row_eq i]
  apply bindingRows_tapeBundles

/-- The actual rows of any assigned cell are the original mathematical
supplement starting after its complete private bank, supply and gadget counts. -/
theorem assigned_physical_supplements {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : Fin cs.length) (q : ReportCursor)
    {J : Type*} (origins : List J) (b : J → Bundle) (body : J → List Factor) (bank : J → ℕ → Bool)
    (ordered : cs[i.val].bundles = origins.map fun j => physicalBundle (b j).header (body j) (b j).factors (bank j))
    (stride : ∀ j ∈ origins, (b j).header.stride = bottomStride (b j).header.orig (b j).header.cap) :
    let r := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r.bundles (r.localStart q) =
      supplements (cs[i.val].privateWires + cs[i.val].supplied + l.gadgets*l.countWidth) (origins.map b) := by
  intro r
  rw [assigned_bindingRows,ordered]
  exact bindingRows_physical origins b body bank _ stride

end DiagonalTallyCellReports

namespace Packing.DeckGrid.WiredWitness

open Crossing CellSparse GridBoxes BottomReports Cover TeamContraction GridPlacement
open Diagonal.CellEntries Diagonal.ExternalSew DiagonalTallyCellReports RoutingISA
open ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open scoped Classical

variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (layout : BundleDirectory.Layout) (control : CellControlRows.Layout) (l : ReportLayout)
    {leaves copies : ℕ} (wits : Fin leaves → WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (origin : Fin layout.bundles ≃ Fin leaves × (Fin q → Deck (depth+2)))
    (code : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ)
    {s m p qe qa : ℕ} (sites : ∀ i, ((wits i).routedFine position).Site ↪ Fin s)
    (edges : ∀ i, ((wits i).routedFine position).Edge ↪ Fin m)
    (ports : (Fin r × Fin (publicWidth G)) ↪ Fin p)
    (channels : ((Fin q → Deck (depth+2)) × Direction q) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount q depth) ↪ Fin qa) (slot base : Fin layout.bundles → ℕ)
    (bank : Fin layout.bundles → ℕ → Bool) (owner : Fin layout.bundles → Fin layout.cells)
    (mem : ℕ → ℕ) (counts : ℕ → Fin l.gadgets → Fin l.countWidth → Bool)

local notation "source" => physicalReportRow (copies := copies) wits position origin code sites edges
  ports channels groups slot base bank
local notation "cs" => ReportDirectory.directoryCells layout control l owner source mem counts
local notation3 "original" => fun (j : Fin layout.bundles) => seedCoreBundle (wits (origin j).1) position code (sites _) (edges _)
  ports (origin j).2 (slot j) (base j) copies

/-- At an owned directory ordinal the native scan produces exactly the supplemental
records of the routed seed factors in that cell's stable source order. The private
and supplied widths come from the same live geometry columns as the received row.
This statement applies to the complete report-assignment fiber. -/
theorem assigned_seed_supplements (rows : ReportAssignments cs) (i : Fin (cs).length) (q₀ : ReportCursor) :
    let c := TypedTaskBuilder.globalCell control.toLayout mem i.val
    let r₀ := rows.val[i.val]'(i.isLt.trans_eq rows.length.symm)
    bindingRows r₀.bundles (r₀.localStart q₀) =
      supplements (mem (control.live+2*control.ports+c) + mem (control.offsets+2*control.cables+c) +
        l.gadgets*l.countWidth) ((BundleDirectory.sourceRows owner c).map original) := by
  intro c r₀
  let body (j : Fin layout.bundles) := (wits (origin j).1).seedStored position code (sites _) (edges _)
    ports channels groups (origin j).2
  have atCell : cs[i.val] = ReportDirectory.directoryCell layout control l owner source mem counts c := by
    simp only [ReportDirectory.directoryCells,List.getElem_ofFn,c]
  have native := assigned_physical_supplements rows i q₀ (BundleDirectory.sourceRows owner c) original body bank
    (by rw [atCell]; rfl) (fun _ _ => rfl)
  simpa only [atCell,ReportDirectory.directoryCell] using native

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end
