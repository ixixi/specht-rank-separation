module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0551B
public import OAI.Computability.BorderVNP.PlaneProof.S0560B
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0560
public import OAI.Computability.BorderVNP.PlaneProof.S0561
public import OAI.Computability.BorderVNP.PlaneProof.S0491
public import OAI.Computability.BorderVNP.PlaneProof.S0551

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRecoveredTermReaders

/-! # The complete operand ledger on a decoded, supported physical core -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.EnrichedTape

open Crossing Shortening Adaptive Packing Packing.DeckGrid Cover TeamContraction ExternalSew GridHosts
open PackedHistoryCircuit PackedHistoryCircuit.Normalized PublicCapacity VPVNP BorderVNP.Cube MvPolynomial
open scoped BigOperators Classical BorderVNP.Epoch.Cube

universe u

variable {D m start T : ℕ} [NeZero D] {K E Gadget : Type} [Field K] [Field E] {e : PaidIdentity K D m}
    {S : Normalized.SiteSchedule e} {shape : ℕ → Shape} {Word : ℕ → Type} [∀ t, Fintype (Word t)]
    {V : ℕ → ℕ → Type} [∀ t j, Fintype (V t j)] {w : ℕ → ℕ → ℕ}
    {R r pins link k axes gridDepth a regs rw ec width s copies : ℕ}
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs rw ec width ≤ k+1)
    {order : Fin (tileCount axes gridDepth) ≃ (Fin axes → Deck (gridDepth+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D axes gridDepth order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin axes → Deck (gridDepth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (free : Fin (R+1) → Fin r → Fin a → Bool)
    {deep : S.floor+1+S.drop*T ≤ start} (count : (EnrichedOuter.fan S)^T*copies = R+1)
    {good : ∀ j, EnrichedOuter.State S start (Fin (tileCount axes gridDepth))
      (fun _ => copies*inputBlockWidth r (k+1) axes gridDepth) shape Word j → Prop}
    (M : EnrichedOuter.Machine.{0,u} deep good V w) (bottom : EnrichedOuter.Admissible good 0)
    (installed : bottom.val.pack.layout = (wiredGrid (tapeTemplate p fit pins) axes gridDepth order position).groupedRepeat
      (fun _ : Fin (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth) order copies)
    (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0)
    (pos : e.Entry → Gadget) (hg : 0 < inputBlockWidth r (k+1) axes gridDepth)

set_option synthInstance.maxSize 4000

/-- Enumerate the true original batch numbers in the nested public history. -/
noncomputable local instance recoveredReadTeams {j : ℕ} : Fintype (Port (EnrichedOuter.fan S) (Fin copies × Unit) j) :=
  Replay.batchFinite (EnrichedOuter.fan S) (Fin copies × Unit) j


open Inherited BorderVNP.Cube.Physical DiagonalTallyCellReports ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open GridPlacement CellSparse GridBoxes BottomReports
set_option maxHeartbeats 2000000
set_option maxRecDepth 7000


open NativeLedger NativeAssignments
variable (hist : (packHistory bottom M.epoch T).Index) {cn cd blocks cb ch ck symbols : ℕ}
    (B : CoreDirectory (network p fit position free count M bottom installed hist) cn cd blocks cb ch ck R)
    (label : Fin B.cells → Label (cn+1) cd)
    (route : B.Route symbols) (work : B.Bank)
    (bank : Ports (fun _ : FreeBlock R (tileCount axes gridDepth) => inputBlockWidth r (k+1) axes gridDepth))
    {l : ReportLayout} (rc : ReceivedRows (fun _ : Fin (R+1) => l) B.cells)
    (param : PairedParameters k s ≃ Fin l.parameters) (scalar : Gadget ≃ Fin l.gadgets)
    {nn : ℕ} (origin : Fin nn ≃ Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)))
    {ns ne np qe qa : ℕ} (sites : (W.routedFine position).Site ↪ Fin ns)
    (edges : (W.routedFine position).Edge ↪ Fin ne) (ports : (Fin r × Fin (publicWidth (tapeTemplate p fit pins))) ↪ Fin np)
    (channels : ((Fin axes → Deck (gridDepth+2)) × Direction axes) ↪ Fin qe) (groups : Fin (tileCount axes gridDepth) ↪ Fin qa)
    (boxSlot offset : Fin nn → ℕ) (prior : Fin nn → ℕ → Bool)
local notation3 (prettyPrint := false) "net" => network p fit position free count M bottom installed hist
local notation3 (prettyPrint := false) "code" => param.toEmbedding.trans Fin.valEmbedding
local notation3 (prettyPrint := false) "slab" => fun j : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) =>
  W.seedSlab position code sites edges ports j.2
local notation3 (prettyPrint := false) "copiesAt" => fun _ : Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2)) => copies
local notation3 (prettyPrint := false) "hidden" => W.bottomChoicesEquiv position edges slab (fun _ => rfl)
local notation3 (prettyPrint := false) "home" => originalReportCell (cell:=B.cell) p fit position free count M bottom installed hist origin
local notation3 (prettyPrint := false) "coreBundle" => fun j => W.seedCoreBundle position code sites edges ports (origin j).2
  (boxSlot j) (offset j) copies
local notation3 (prettyPrint := false) "sources" => fun c : Fin B.cells => (BundleDirectory.sourceRows home c.val).map coreBundle
local notation3 (prettyPrint := false) "wire" => rawPath net B.cell B.edgeID B.programs B.owners route.val work
local notation3 (prettyPrint := false) "team" => B.owners route.val.1
local notation3 (prettyPrint := false) "teamNumber" => SewnTape.teamNumber (EnrichedOuter.fan S) T copies R count
local notation3 (prettyPrint := false) "entry" z => tags p fit W position free count M bottom installed y hy pos hg hist (hidden z)

variable (anchor : (Fin ((EnrichedOuter.fan S)^T) × (Fin axes → Deck (gridDepth+2))) ↪
      (network p fit position free count M bottom installed hist).Site)
    (wide : ∀ j,(B.programs (anchor j)).birth.work = copies * (W.seedSlab position
      (param.toEmbedding.trans Fin.valEmbedding) sites edges ports j.2).stride)
    (birthLocal : ∀ v,(B.programs v).birth.Local) (schema : ∀ v,(B.programs v).program.Schema)
    (relative : ∀ v,(B.programs v).program.RelativeBoxes)
    (tape : Fin (R+1) → ℕ → Bool) (start : Fin (R+1) → ℕ) (cursor : Fin (R+1) → ReportCursor)
local notation3 (prettyPrint := false) "z₀" => extractBottom net B.cell B.siteID (placedSize net B.programs) B.owners slab copiesAt
  (fun _ j => retainedLocation net B.programs anchor slab copiesAt wide j) route.val work
local notation3 (prettyPrint := false) "tagtable" => numberTables param scalar (entry z₀).tags
local notation3 (prettyPrint := false) "useWords" => (entry z₀).words.number teamNumber param scalar
local notation3 (prettyPrint := false) "visits" => (t : Fin (R+1)) × Fin (rc.cells t).length
local notation3 (prettyPrint := false) "src" => fun j : visits => rc.assignedAt net B.cell B.siteID B.edgeID B.portID B.programs
  B.owners B.slot bank B.owner sources route.val work j.1 j.2
local notation3 (prettyPrint := false) "rawBank" => rc.reportSourceBank src home
local notation3 (prettyPrint := false) "rows" => rc.reportedWithTape tape start

include birthLocal schema relative in
/-- Every read of the actual assigned report is identified at once: the
ordered named unary source, each independently checked site ID count, and
the report writer's relative bit addresses on the same decoded full path. -/
noncomputable def recoveredTermReaders {w₀ order₀ : ℕ}
    (model : ∀ z,Site.Programs.TagModels net B.edgeID B.portID B.programs (entry z).tags
      (scalar.toEmbedding.trans Fin.valEmbedding) (Site.Programs.carryPred anchor (birthPredicate slab copiesAt z)))
    (passed : ∀ j : visits,(src j).Passing w₀ order₀)
    (ret : ∀ j : visits,∃ t,(src j).Returns w₀ order₀ (rows (rc.order j)) t)
    (extent : ∀ j : visits,((rc.cells j.1).get j.2).privateWires+((rc.cells j.1).get j.2).supplied =
      (src j).privateWires+(src j).boundary.length)
    (stored : ∀ j : visits, ((rc.cells j.1).get j.2).bundles = (BundleDirectory.sourceRows home (rc.order j).val).map
      (W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups boxSlot offset prior))
    (hosted : ∀ j : visits, pathCellOwner label team wire (rc.order j)=j.1)
    (readBank : Fin nn → ℕ → Bool)
    (sameReport : ∀ j : Fin nn, W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset readBank j = W.retainedBundle (copies:=copies) position origin code sites edges ports channels groups
      boxSlot offset rawBank j)
    (observed : SeedReportObserved p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
      B.slot wire bank origin param sites edges ports channels groups boxSlot offset readBank) (t : Fin (R+1)) :
    rc.pathReportReaders (N := net) (cell := B.cell) (B := Nat.clog 2 (r*(2*k+1)+1))
      B.slot tagtable bank useWords label team wire hosted tape start t := by
  have grouped := W.returned_seed_rows position origin code sites edges ports channels groups boxSlot offset rc tape start
    src (fun _ => rfl) passed ret home prior (fun _ => rfl) stored
  have aligned (c : Fin B.cells) := (grouped c).trans (List.map_congr_left fun j _ => (sameReport j).symm)
  have scalarInput := rc.scalarReaders net B.cell B.siteID B.edgeID B.portID B.programs anchor slab copiesAt wide
    B.owners B.slot bank (fun z => (entry z).tags) B.owner B.owner_site birthLocal schema relative sources route.val work
    param scalar model tape start cursor passed ret extent
  exact numberedReportReaders p fit W position free count M bottom installed y hy pos hg hist (hidden z₀)
    B.slot wire bank origin label team param scalar sites edges ports channels groups boxSlot offset readBank
    rc tape start cursor hosted aligned observed scalarInput t

end Diagonal.CellEntries.EnrichedTape

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedCoreReportReadback

/-! # Reading the original prepared inverse of a native subtotal proposal -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.CoreDirectory

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.CellDispatch DiagonalTallyCellReports CellMacro.Generator
open scoped Classical

variable {D cn cd cb ch cK sym R : ℕ} {P X Raw Hist : Type} [Fintype P] {bits : P → ℕ}
    {N : Hist → Network D P bits} {blocks : Hist → ℕ} (B : ∀ q, CoreDirectory (N q) cn cd (blocks q) cb ch cK R)
    (pin : Raw → Ports bits) (reported : ∀ q,Fin (B q).siteRows → ℕ)
    (bundles : ∀ q, Fin (B q).cells → List Bundle)
    (shape : Raw → (q : Hist) → (B q).Route sym → Fin (R+1) → ReportLayout)
    (received : ∀ i q v, ReceivedRows (shape i q v) (B q).cells)

local notation3 (prettyPrint := false) "src(" i "," q "," v "," z ")" =>
  (received i q v).assigned (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z
local notation3 (prettyPrint := false) "order(" i "," q "," v "," z ")" =>
  (received i q v).physicalReportEquiv (N q) (B q).cell (B q).siteID (B q).edgeID (B q).portID (B q).programs (B q).owners
    (B q).slot (pin i) (reported q) (bundles q) (Subtype.val v) z (received i q v).cells (fun _ => rfl)

variable {dims digits k w : ℕ} {id : TableEntry cn cb ch cK sym → ℕ}
    (S : X → Fin (R+1) → PositiveTeam id SparseExterior.driver k w)
    (prep : JointBeforeCells S ≃ PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received))
    (team : (q : Hist) → (B q).Route sym → Fin (B q).cells → Fin (R+1))
    (owned : ∀ i q v u (j : Fin ((received i q v).cells u).length), team q v ((received i q v).order ⟨u,j⟩)=u)

local notation3 (prettyPrint := false) "Fields" => PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
  (fun q => (B q).Route sym) (Proposals B shape received)

variable (base : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
    (fun q => (B q).Route sym) (Proposals B shape received) → Fin (R+1) → ℕ)
    (table : ∀ (f : PreparedFields Raw Hist (Fin ((R+1)*dims*digits) → Bool)
      (fun q => (B q).Route sym) (Proposals B shape received)) u,
      let p := prep.symm f
      OwnerTable (S p.1 u).pub ((S p.1 u).postMemory (p.2 u))
        ⟨u.val,base f u,(B f.2.1).cells⟩ (PositiveTeam.ownerWord (team f.2.1 f.2.2.1)))

variable (issued : ∀ f, Issued B pin reported bundles shape received S prep f)


variable (i : Raw) (q : Hist) (v : (B q).Route sym × (B q).Bank)
local notation3 (prettyPrint := false) "A" =>
  preparedRoutedRows B pin reported bundles shape received S prep team owned base table issued i q v
local notation3 (prettyPrint := false) "back" r =>
  (order(i,q,v.1,v.2)).symm r
local notation3 (prettyPrint := false) "field(" r "," c ")" => prep.symm ⟨i,q,v.1,c,back r⟩

/-- The inverse report rows used by the native candidate are the ones
decoded by the original received-directory equivalence. -/
theorem preparedRoutedRows_proposal (r : NativeReports (A).candidate.assigned) :
    (A).order.symm r = back r := rfl

/-- Rewriting the layout proof supplied by the issued-row theorem preserves
the exact inverse physical proposal on which the original preparation ran. -/
theorem preparedRoutedRows_castProposal (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2))) (r : NativeReports (A).candidate.assigned) :
    (order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)=(A).order.symm r := by
  exact congrArg (order(i,q,v.1,v.2)).symm (reportsOfSameRows_self layout rows r)

/-- Transport a source certificate to the actual candidate. The first
proposal specifies the native execution through the original prepared inverse.
The second supplies the retained tape. At the genuine source they coincide. -/
theorem preparedRoutedRows_runs (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Proposals B shape received i q v.1 → Proposals B shape received i q v.1 →
      (Fin ((R+1)*dims*digits) → Bool) → Fin (R+1) → Prop)
    (source : ∀ r c t,work r r c t) (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work ((A).order.symm r) ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c t :=
  Eq.mpr (congrArg (fun tape => work ((A).order.symm r) tape c t)
    (preparedRoutedRows_castProposal B pin reported bundles shape received S prep team owned base table
      issued i q v layout rows r)) (source ((A).order.symm r) c t)

/-- A returned physical run on each source prefix applies to the very
team and argument return selected by the candidate. Its tape is rewritten
by the same physical report inverse that determined that prefix. -/
theorem preparedRoutedRows_originalRuns (layout : (A).candidate.layout=shape i q v.1)
    (rows : HEq (A).candidate.assigned (src(i,q,v.1,v.2)))
    (work : Fin (R+1) → (u : PositiveTeam id SparseExterior.driver k w) →
      u.Prefix → Proposals B shape received i q v.1 → (Fin ((R+1)*dims*digits) → Bool) → Prop)
    (source : ∀ (r : Proposals B shape received i q v.1) (c : Fin ((R+1)*dims*digits) → Bool) t,
      let path := prep.symm ⟨i,q,v.1,c,r⟩
      work t (S path.1 t) (path.2 t) r c)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (t : Fin (R+1)) :
    work t ((A).candidate.team r c t) (((A).candidate.candidate r c).1 t)
      ((order(i,q,v.1,v.2)).symm (reportsOfSameRows layout rows r)) c :=
  preparedRoutedRows_runs B pin reported bundles shape received S prep team owned base table issued i q v layout rows
    (fun exec tape cc u => let path := prep.symm ⟨i,q,v.1,cc,exec⟩; work u (S path.1 u) (path.2 u) tape cc)
    source r c t

/-- A candidate reads its public operands at the original exterior and its
per-team private argument return at the same prepared inverse. -/
theorem preparedRoutedRows_prefix (r : NativeReports (A).candidate.assigned)
    (c : Fin ((R+1)*dims*digits) → Bool) :
    (A).candidate.team r c = S (field(r,c)).1 ∧
      HEq ((A).candidate.candidate r c).1 (field(r,c)).2 := ⟨rfl,HEq.rfl⟩

/-- The fixed public control frame is read from the same returned prefix for
every proposed report and every subtotal. -/
theorem preparedRoutedRows_frame (frame : ℕ) (original : ∀ x u,((S x u).pub 0).val=frame)
    (r : NativeReports (A).candidate.assigned) (c : Fin ((R+1)*dims*digits) → Bool) (u : Fin (R+1)) :
    frame=(((A).candidate.team r c u).pub 0).val := (original (field(r,c)).1 u).symm

end Cube.Physical.NativeAssignments.CoreDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedTermCountBounds

/-! # Native word bounds and exact original columns of a selected term -/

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

local notation3 (prettyPrint := false) "decode" => selectedSignedDecode plan cube φ ord chart p fit W position sites edges ports table
  words good seeds free count hp α ξ calibrated lit hd number gap

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Epoch.Round

variable {extra phase deg Q scaleA scaleB scaleJ : ℕ} (scales : EpochScales S (cube.pred+1) extra)
    (b : JointSchedule.{0} scales (phase+1) deg Q scaleA scaleB scaleJ)
    (room : ReaderTallyInputsAt cube b (k+1)) (batchEq : r=stretch b.ρ (k+1)) (stateEq : s=stretch b.σ (k+1))
    (teamsEq : R=b.physical.teamsPred (k+1)) (alpha : α=scales.α) (fraction : ξ=(scales.τ:ℝ)/5)
    (fields : RecordData (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).pack.layout) {startCap : ℕ}
    (cover : (CoverScale.sites (Cube D) (d+1):ℝ) ≤ r*((k+1:ℕ):ℝ)^(9/10:ℝ))
    (small : 1+startCap ≤ TeamScales.width (k+1) (1/2:ℝ))
    (bound : PhysicalEpochs.SiteCap (Boundary.seedState S (tapeTemplate p fit ((pairedTableParameters (k+1) s+2)*pin))
      d order position copies table words).route fields true startCap) (time : T≤epochs scales.τ (k+1))
local notation3 (prettyPrint := false) "counts" => signedTermCounts plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap
local notation3 (prettyPrint := false) "totals" => signedTermTotals plan cube φ ord chart p fit W position sites edges ports table
  words good free count hp α ξ calibrated lit hd number gap

/-- Even when different processing teams receive a parameter's digits, their
sum is the exact original exponent on this same numbered polynomial term. -/
theorem signedTermCounts_total (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) (c : Fin (pairedTableParameters (k+1) s + Fintype.card (scalarIDs))) :
    (∑ t,counts raw path t c)=totals raw path c := by
  have eq := EnrichedTape.sum_nativeRow (D:=D) (m:=m) (k:=k) (s:=s) (r:=r) (R:=R)
    («axes»:=Fintype.card (Cube D)) (gridDepth:=d) (start:=d+1) (copies:=copies) (T:=T)
    (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (a:=a) (order:=order) («pins»:=(pairedTableParameters (k+1) s+2)*pin)
    (link:=link) (Gadget:=scalarIDs) (cn:=cube.pred) (cd:=BorderVNP.Cube.alphabet α (k+1))
    (cb:=cube.b) (ch:=cube.h) (cK:=cube.copies) (cs:=cube.width)
    p fit W position free count M leaf rfl Y chart.preserves_paid Sum.inl hp.block packets put banks ord
    (Fintype.equivFin (scalarIDs)) raw path c
  dsimp only [signedTermCounts,signedTermTotals,selectedSignedAssigned]
  exact eq

include room batchEq stateEq teamsEq alpha fraction fields cover small bound time in
/-- The actually received subtotal on each team and its full column sum both
fit the native selected tally word on the original signed scheduling length. -/
theorem signedTermCounts_word (raw : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (path : Σ h : Hist, Term raw h) :
    (∀ t c,counts raw path t c < 2^b.physical.tally (k+1)) ∧
      (∀ c,(∑ t,counts raw path t c) < 2^b.physical.tally (k+1)) := by
  have alph := congrArg (fun a => BorderVNP.Cube.alphabet a (k+1)) alpha
  have stop : (((R+1)*exterior ξ r (k+1):ℕ):ℝ) ≤ (((R+1)*exterior ((scales.τ:ℝ)/5) r (k+1):ℕ):ℝ) := by rw [fraction]
  have size := EnrichedTape.native_reader_bounds (D:=D) (m:=m) (k:=k) (s:=s) (r:=r) (R:=R)
    («axes»:=Fintype.card (Cube D)) (gridDepth:=d) (start:=d+1) (copies:=copies) (T:=T)
    (regs:=regs) (rw:=rw) (ec:=ec) (width:=width) (a:=a) (order:=order) («pins»:=(pairedTableParameters (k+1) s+2)*pin)
    (link:=link) (Gadget:=scalarIDs) (cn:=cube.pred) (cd:=BorderVNP.Cube.alphabet α (k+1))
    (cb:=cube.b) (ch:=cube.h) (cK:=cube.copies) (cs:=cube.width)
    p fit W position free count M leaf rfl Y chart.preserves_paid Sum.inl hp.block packets put banks
    cube scales b room batchEq stateEq teamsEq rfl alph fields cover small bound time ord raw path
    ((R+1)*exterior ξ r (k+1):ℕ) stop (plan.signedPackets_blocks count G₀ order position W code sites edges ports table
      words good cube α ξ calibrated lit hd hp number gap path.1) (Fintype.equivFin (scalarIDs)) 0
  dsimp only [signedTermCounts]
  exact ⟨size.2.1,size.2.2.1⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
