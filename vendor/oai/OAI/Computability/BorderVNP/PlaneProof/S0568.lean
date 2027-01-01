module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0553
public import OAI.Computability.BorderVNP.PlaneProof.S0561
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0489
public import OAI.Computability.BorderVNP.PlaneProof.S0499B
public import OAI.Computability.BorderVNP.PlaneProof.S0545B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReachedReportCells

/-! # Native sparse argument inputs before the report continuation

The fitted cells on the reached task producer supply the sparse input
for the inverse private-report construction. Their rank, descriptor and
bound conditions describe physical rows on the genuine emitted memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {w n : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    {Site : Type}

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

/-- Native row numbering, packed records, word extents and private call budgets
on one actual sparse task image. -/
structure ReachedReportCells (description : ℕ) : Prop where
  ownerOrder : ∀ i, (row i).number.val=idx i.val
  rank : ∀ c c' : Fin (R).cells, c<c' → raw ((R).sorted+(R).padded+((R).stops+c.val)) <
      raw ((R).sorted+(R).padded+c'.val)
  publicEnd : ∀ c < (R).cells, (patch.placed c).publicBase+((patch.placed c).parts.flatMap Part.publicBuffer).length ≤ (R).sorted
  geometry : ∀ c < (R).cells, patch.geometry c=(patch.placed c).publicBase+
      ((prefixParts (patch.placed c)).flatMap Part.publicBuffer).length
  originals : ∀ c < (R).cells, ∀ j, Sum.inr j ∈ (patch.placed c).boxes →
      (R).sorted+(R).padded≤(patch.placed c).slot j ∧ (patch.placed c).slot j+description≤a.fragments.external ∧
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤description
  sup : ∀ c < (R).cells, ((patch.extra c).flatMap record).length ≤ (R).stride
  stored : ∀ i < num, MergeFields (src i) (R).tasks (R).four i patch.built
  sizes : ∀ i < num, ((task) i).cell.payload.length≤a.p.scratchStride ∧ (((task) i).cell.burst w).length≤a.p.burstStride
  paid : ∀ c < (R).cells, (R).owner raw c=(R).team →
      (CompactFrame.pack w (Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes)).length ≤ TeamScales.width n (1/2) ∧
      ((logical) c).directory.ProfileWidths ∧ SparseExterior.clock w ((logical) c).directory ((logical) c).privateWires (field c).field ≤ n^25

/-- Build the sparse source on this reached typed image before running the
last three argument programs. -/
theorem ReachedReportCells.sparseInput {description u v k : ℕ}
    (facts : ReachedReportCells (n:=n) e patch row description) {pub : Arg → Word w}
    (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w) (fp : (pub 0).val=frame)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (fields : (R).toLayout.Fields raw) : Nonempty (SparseCallInput pub patch.built) := by
  obtain ⟨arg,_⟩ := e.signed_call_input mac s patch row place geo limit fp word controls fields facts.ownerOrder
    facts.rank facts.publicEnd facts.geometry description facts.originals facts.sup facts.stored facts.sizes facts.paid
  exact ⟨arg⟩

end RoutingISA.FragmentRows


namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM ScheduleClock FragmentRows SignedTaskArena

variable {w n u v k ctl team offsets live ports : ℕ} {Site : Type} (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout)

local notation "head" => readings pub 0
local notation "mem" => readings m
local notation "f" => FragmentRows.Layout.fromFrame head mem
local notation "R" => a.controlRows team head offsets ctl live ports

/-- Construct the post-report argument input from the field rows, packet
descriptors and numerical bounds on the physically reached compact task table.
These conditions can be read before the supplemental, sparse and typed passes. -/
theorem ArgumentInput.ofOwnedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem (some team)) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  apply ArgumentInput.ofOwnedTask pub mac s m a fit ptr words place cables raw cellCount high outer calls tasks geometry
  intro first e bank output next image
  obtain ⟨patch,built,data,rows,atRows⟩ := reached first e bank output next image
  rw [←built]
  exact atRows.sparseInput e patch rows mac next.val.2.1 place geo high rfl word words
    (e.task_fields ptr place outer calls tasks words)

/-- Use a fitted geometry on every cell as the geometry of the current owner. -/
theorem ArgumentInput.ofReachedCells (fit : (f).Fits w mem) (ptr : mem (head+92)=ctl)
    (words : ∀ i : Fin 37, mem (ctl+i.val)=a.controls i.val)
    (place : a.SparsePlacement head ctl) (geo : SparseGeometry a f offsets ctl)
    (cables : (f).host.count=a.cube.cables) (raw : mem (head+9)≤a.cube.maxRows)
    (cellCount : mem (head+11)=a.cube.cells) (high : a.endAddress w u v k<2^w)
    (outer : (R).Fields mem) (word : mem (head+30)=w)
    (calls : mem (head+14)=a.before.limit) (tasks : mem (head+89)=(a.tasks team head offsets ctl).tasks)
    (geometry : TaskSourceGeometry a head offsets ctl mem) (description : ℕ)
    (reached : ∀ (first : Returns emitBucket pub mac s m) (e : SparseEmission a f m fit cellCount.symm),
      e.bank=first.val.2.1 → e.output=first.val.2.2 →
      ∀ next : Returns TypedTaskBuilder.program pub mac e.bank e.output,
        readings next.val.2.2=(R).toLayout.published (readings e.output) →
        ∃ (patch : SparsePatch (w:=w) Site (R) (readings e.output)), patch.built=next.val.2.2 ∧
          ∃ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before (readings e.output) (R).cells)) →
            SparseCell a f m data i.val), ReachedReportCells (n:=n) e patch rows description) :
    Nonempty (ArgumentInput pub mac s m) := by
  exact ArgumentInput.ofOwnedCells (Site:=Site) (n:=n) pub mac s m a fit ptr words place geo cables raw cellCount
    high outer word calls tasks (geometry.atTeam team) description reached

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalScheduledEmissionOwners

/-! # Owners on the actual sparse emitter after the public greedy schedule -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
open BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment RoutingISA.LocalRow

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports


variable {r : ℕ} {A : Type} [Fintype A]
    {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {group : Fin a.cube.header.d → Fin (r+1)}
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
local notation3 (prettyPrint := false) "choiceOwners" => greedyOwner r a.cube.b a.cube.s label recv incoming

/-- Pass directly from the actual public schedule and the observed returned
ownership to the original global rows of this particular sparse emitter.
The two scheduler memories enter only through their certified owner words. -/
theorem Visits.scheduledOwners_at_emission
    {family : TeamRows.Returns (Fin (r+1)) a.cube w} {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) choiceOwners}
    (observed : ObservedOwned a.cube decl group family choiceOwners rowBits assignment)
    {prof assigned : ℕ → ℕ}
    (schedule : GroupWeights.ScheduleResult (weightLayout a.cube head decl.1.val) (teamLayout a.cube r) prof assigned)
    (image : GroupWeights.PhysicalImage (weightLayout a.cube head decl.1.val) prof a.cube.header.blocks
      a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl decl.1) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(group (label c decl.1)).val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=ScheduleClock.scheduledCellOwner a.cube decl label assigned c := by
  let who (i : ℕ) := if h : i<a.cube.cells then (group (label ⟨i,h⟩ decl.1)).val else 0
  have real := V.owners_at_emission a owner header decl.1 room position ready seed alloc e ptr who
    (fun c => (source c).trans (by simp only [who,dite_eq_left c.isLt]))
  have legal : passesLengths a.cube.b a.cube.s assignment.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  intro c
  have selected := (greedyOwner_stored schedule assignment.1 legal label recv incoming image (label c decl.1)).trans
    (congrArg (fun h => (h (label c decl.1)).val) observed.allocation)
  have localOwner := real c
  simp only [who,dite_eq_left c.isLt] at localOwner
  exact localOwner.trans selected.symm

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedSparseReportClock

/-! # Transport the actually returned report source to the native post-scan roster -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory TypedTaskBuilder

variable {Site E I P A : Type} [Fintype P] {w : ℕ} {a : CubeArena.Layout}
    {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {assigned : ℕ → ℕ}
    {r description p d R H B : ℕ} {team : Fin (r+1)} {pub : Arg → Word w} {m : Memory w}
    {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ} {l : CellControlRows.Layout} {mem : ℕ → ℕ}

variable {inputs : A → ℕ}
    (S : SparseReportSources Site E I P a D label recv inputs assigned team.val description p d R H B src f bank l mem)

local notation "owner" => scheduledCellOwner a D label assigned

/-- Recover an original native roster on the very same fields used in the
report charge, and identify its compact array with the private report return. -/
theorem SparseReportSources.LocalReadback.returnedRoster {arena : SignedTaskArena.Layout}
    (p : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (submitted : ℕ → SparseExterior.Owned) {L : ReportLayout} (atCell : ℕ → ReportCell L)
    {cs : List (ReportCell L)} {q : ReportCursor} {buf : Memory w} {mac : TeamOpcode.Macros w 8} {reg : Bank w}
    (rawSeed : PreparedReportInput pub buf cs q description) (ret : Returns prepareCellReports pub mac reg buf)
    (ordered : cs=visitedReportRows l mem atCell)
    (roster : ProducedRoster arena l mem p geom extra src)
    (seed : PreparedReportInput pub buf (S.reportRows (team:=team)) q description) :
    let selected := fun c : ℕ => (atCell c).withTape (rawSeed.returnedTape ret) (returnedTapePosition l mem cs c)
    S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        (((List.range l.cells).filter (fun c => decide (l.owner mem c=l.team))).map selected) →
      ProducedRoster arena l mem S.places S.geometry S.extra src ∧
      PreparedReportInput pub buf (S.reportRows (team:=team)) q description ∧
      S.LocalReadback (team:=team) geom p extra submitted (fun c => selected c.val) cs
        ((assignedReportReturnEquiv rawSeed mac reg).symm ret).val := by
  intro selected source
  have actual := (visitedReportRows_scan l mem selected).symm.trans (rawSeed.returnedVisitedRows l mem atCell ordered ret)
  refine ⟨?_,seed,?_⟩
  · rw [source.placedEq,source.geometryEq,source.extraEq]
    exact roster
  · rw [←actual]
    exact source

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
