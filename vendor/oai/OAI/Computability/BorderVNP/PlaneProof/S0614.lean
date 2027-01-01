module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0576B
public import OAI.Computability.BorderVNP.PlaneProof.S0603
public import OAI.Computability.BorderVNP.PlaneProof.S0553
public import OAI.Computability.BorderVNP.PlaneProof.S0577
public import OAI.Computability.BorderVNP.PlaneProof.S0602B
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0555B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenIssuedReportReadback

/-! # The two actual source inputs of the issued sparse report data -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing Cover Packing Packing.DeckGrid PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open Diagonal.ExternalSew Diagonal.CellEntries BorderVNP.Epoch
open TeamScales TeamContraction ParseBatch ParseBatchVerifier Prewire RoutingISA RoutingISA.SignedTaskArena
open DiagonalTallyAllocation DiagonalTallyCellReports VPVNP
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxRecDepth 6000
set_option maxHeartbeats 1600000

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {sc : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} sc (E+1) dlog Q A B j)
    {k size R r t pins link inner depth J leaves copies : ℕ}
    {Edge : Type} [Fintype Edge] {G : Wiring R r t pins link inner (k+1) Edge}
    {order : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ≃ (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) size}
    (W : WiredWitness G (Fin.last k) D (Fintype.card (Epoch.Cube D)) depth order state)
variable (position : (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖≤1})
    (origin : Fin J ≃ Fin leaves × (Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)))
    (code : PairedParameters k size ↪ ℕ) {ns ne np qe qa : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (channels : ((Fin (Fintype.card (Epoch.Cube D)) → Deck (depth+2)) × Direction (Fintype.card (Epoch.Cube D))) ↪ Fin qe)
    (groups : Fin (GridHosts.tileCount (Fintype.card (Epoch.Cube D)) depth) ↪ Fin qa)
    (slot base : Fin J → ℕ) (bank : Fin J → ℕ → Bool)
    (initial : TeamContraction.ProcessorSlots.StartupArena) (dir : Directory.Layout)
    (headerFactor profile ceiling outputs field : ℕ) (dirs : GeometryDirectories)
local notation3 (prettyPrint := false) "source" => fun j : Fin J =>
  W.seedUseBundle position code sites edges ports channels groups (origin j).2 (slot j) (base j) copies (bank j)
local notation3 (prettyPrint := false) "task" =>
  b.frozenSignedTask cube (k+1) k size headerFactor initial dir profile ceiling outputs field dirs

open FiniteEvaluator ReportDirectory
variable {frame ctl team offsets live nports bitWidth : ℕ}
local notation "w" => b.physical.word (k+1)
local notation "digits" => Nat.clog 2 (r*(2*k+1)+1)
local notation "axes" => Fintype.card (Epoch.Cube D)


open RoutingOutputs VPVNP.BurstRAM Evaluator TeamContraction TeamContraction.JointHeader
open BorderVNP.Cube.Physical BorderVNP.Cube.Padding.Banks

open Evaluator.ScheduleClock

/-- Read the actual compact native report and the recovered source candidates on the same team. Both the packet issuer and the consuming argument clock receive their own prepared input, allocation and exact supplemental stream. -/
theorem JointSchedule.frozenIssuedReportReadback
    (length : r=stretch b.ρ (k+1)) (chart : CoverScale.initialDepth (Epoch.Cube D) r (k+1)=depth+1)
    (history : leaves=(epochCopies S)^epochs sc.τ (k+1)) (copiesAt : copies=TeamScales.width (k+1) sc.α)
    (u : Fin (R+1)) (address frame nports bitWidth : ℕ) :
    let ar := task
    let wordLen := b.physical.word (k+1)
    let saved := source
    let tables := bases address ar.cube.cables ar.cube.cells J
    let ctrl := controlsBase address ar.cube.cables ar.cube.cells J nports
    let directory := ar.bundleLayout frame ctrl J
    let rows := ar.controlRows u.val frame tables.ends ctrl tables.livePairs nports
    let rep := reportLayout ar.before ar.after frame ctrl ar.p.parameters ar.p.siteWidth ar.p.bodyCap ar.cube.stop
    ∀ (cell : Fin J → Fin ar.cube.cells),
    let prog := ar.openInputs u.val frame tables.ends ctrl tables.livePairs nports J bitWidth cell (ReportBundle.header ∘ saved)
    ∀ (counts : ℕ → Fin ar.p.report.gadgets → Fin ar.p.report.countWidth → Bool) {pub : Arg → Word wordLen}
        {mac : TeamOpcode.Macros wordLen 8} {owned : Memory wordLen} {regs : Bank wordLen},
    let middle := grouped directory cell saved (OpenSuffix.hostImage frame (readings owned))
    let orig := directoryCells directory rows rep cell saved middle counts
    ∀ (coord : Fin (ar.cube.n+1)) (description : ℕ) (ret : Returns SignedPrep.controls pub mac regs owned)
        (prof initialMem written after : ℕ → ℕ) (supplied : Fin ar.cube.cells → ℕ),
      NativeEntry ar.cube frame ctrl coord R prof initialMem written →
      FrozenControlEntry ar prog frame (pub 0).val ctrl tables.ends wordLen supplied written (readings owned) →
      ar.OpenRoom frame tables.ends ctrl tables.livePairs nports J (2^bitWidth) wordLen →
      (∀ c : Fin ar.cube.cells,rows.owner after c.val=(ar.cube.receivingOwner frame coord R prof c.val).val) →
      (∀ c, supplied c ≤ TeamScales.width (k+1) (1/5)) →
      ∀ {wp wd X P L ticks : ℕ}, ar.FinishWindows r wordLen wp wd digits X P L ticks →
      ∀ {reserve nAxis syms cap sub raw : ℕ} {fields₀ : PositiveFields reserve nAxis syms cap ar.cube.teams ar.dim sub},
      HeaderSeed ar fields₀ pub raw u.val owned →
      ∀ (owner : Fin ar.cube.header.d → ℕ) (demand : ℕ)
        (data : Data ar.cube.n ar.cube.header.d ar.cube.header.blocks ar.cube.b ar.cube.h ar.cube.K ar.cube.s),
      CubePacket.WordPrepared (gadgetLookup ar pub owner u.val demand data) ar.id pub owned →
      (∀ j,(∃ c∈orig,(cell j).val=c.number) →
        (saved j).delivered rep description (OpenSuffix.hostImage frame (readings owned)) ∧ (saved j).SiteRoom rep wordLen description) →
      SiteIntervals orig description ar.cube.cellStride →
      (∀ c∈orig,c.privateWires+c.supplied+c.tailWidth<2^wordLen) →
      (ar.p.siteWidth≤wordLen ∧ ar.p.siteWidth+ar.p.bodyCap<2^wordLen) →
      ∀ {inputs guesses gates : ℕ}, ar.endAddress wordLen inputs guesses gates<2^wordLen →
      let selected := sourceCells rep cell saved u.val (rows.owner after) (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      ∀ (canonical : List (ReportCell rep)), SignedPrep.SameReportCells orig canonical →
      let atCell := sourceCell rep cell saved (fun c => ar.cube.cellBank+c*ar.cube.cellStride)
        (fun c => initialMem (tables.ends+2*ar.cube.cables+c)) (fun c => initialMem (tables.livePairs+2*nports+c)) counts
      let submitted := visitedReportRows rows after atCell
      PreparedReportInput pub ret.val.2.2 selected ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep selected ar.after.reportCursor ∧
        PreparedReportInput pub ret.val.2.2 canonical ar.after.reportCursor description ∧
        ReportAllocation ar.before ar.after (ar.cube.cellWriter frame ctrl coord) rep canonical ar.after.reportCursor ∧
        ar.before.tailWidths=rep.tailWidths ∧ seedExtras canonical ar.after.reportCursor=seedExtras submitted ar.after.reportCursor := by
  intro ar wordLen saved tables ctrl directory rows rep cell prog counts pub mac owned regs middle orig coord description
    ret prof initialMem written after supplied entry frames room who sewn wp wd X P L ticks windows reserve nAxis syms cap sub
    raw fields₀ seed owner demand data deck literals intervals privateFit scanner inputs guesses gates endFit selected
    canonical same atCell submitted
  have actual := b.frozenPreparedSourceCells cube W position origin code sites edges ports channels groups slot
    base bank initial dir headerFactor profile ceiling outputs field dirs length chart history copiesAt u address frame nports bitWidth
    cell counts coord description ret prof initialMem written after supplied entry frames room who sewn windows seed owner demand
    data deck literals intervals privateFit scanner endFit
  have kept : CubeAllocation.HostRetention ar.cube frame initialMem written (readings owned) :=
    ⟨frames.retained.primary,fun i hi lo₁ lo₂ => (frames.retained.lower i hi lo₁ lo₂).trans (entry.low i hi),
      frames.retained.tables⟩
  have spelling : orig=selected := ar.localDirectory_sourceCells u coord cell saved prof initialMem written
    (readings owned) entry kept frames.placement room after who counts
  have sourceSame : SignedPrep.SameReportCells selected canonical := spelling ▸ same
  have ordered : submitted=selected := visitedReportRows_scan rows after atCell
  exact ⟨actual.1,actual.2,sourceSame.source_seed actual.1,sourceSame.source_allocation actual.2,rfl,
    ordered.symm ▸ (sourceSame.seedExtras_eq actual.2).symm⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPrefixReceipt

/-! # Acquire the selected sparse input and its owner table from the same patch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open CellDispatch FiniteEvaluator DiagonalTallyCellReports SignedPrep TeamContraction
open VPVNP.BurstRAM BorderVNP.Cube ScheduleClock SignedTaskArena FragmentRows CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

variable {T n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (T+1) → PinStart SparseExterior.driver n w) {u : Fin (T+1)} (p : (U u).Prefix id)
    {qin qgu qg team offsets ctl live ports bundles bound : ℕ} {Site : Type}
    (home : Fin bundles → Fin a.cube.cells) (headers : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {cursor : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "V" => visits id U p
local notation3 (prettyPrint := false) "s" => (V).reports.val.2.1
local notation3 (prettyPrint := false) "m" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "mem" => readings m
local notation3 (prettyPrint := false) "head" => readings pub 0
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head mem
local notation3 (prettyPrint := false) "R" => a.controlRows team head offsets ctl live ports
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac s m).symm (V).arguments


open CellMacro.Generator CompactMachine

/-- Acquire one native sparse input with its true owner column and the returned
logical values. The packet and its retained placement have exactly the same
compiler witness in the result as on the original native prefix. -/
theorem issuedPrefixReceipt {who : Fin a.cube.cells → Fin (T+1)} (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^bound) w)
    (position : OpenSuffix.Placement (a.openInputs team head offsets ctl live ports bundles bound home headers)
      a.cube a.before head (readings (V).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs team head offsets ctl live ports bundles bound home headers) head
      (readings (V).owned.val.2.2) w)
    {description : ℕ} (seed : PreparedReportInput pub (V).controls.val.2.2 cs cursor description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs cursor)
    {fit : (f).Fits w mem} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f m fit cells) (ptr : mem (head+92)=ctl) (banked : e.output=(parts).1.val.2.2)

    {data : ℕ → ℕ → Bool}
    (rows : (i : Fin ((R).toLayout.before (readings e.output) a.cube.cells)) → SparseCell a f m data i.val)
    (source : ∀ c : Fin a.cube.cells, readings (V).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=(who c).val)
    {I : Type} (index : I → ℕ) (want : I → CellInput)
    (saved : (patch : SparsePatch (w:=w) Site (R) (readings e.output)) →
      SparseEmission.NativeInputAt id U p e patch rows description → Prop)
    (packet : ∃ patch, ∃ launch : SparseEmission.NativeInputAt id U p e patch rows description,
      saved patch launch ∧ ∀ i, launch.native.logicalAt (index i)=want i) :
    ∃ native : SparseSource id U p,
      OwnerTable pub p.2.val.2.2 ⟨team,a.before.limit,a.cube.cells⟩ (PositiveTeam.ownerWord who) ∧
      (∀ i, native.logicalAt (index i)=want i) ∧
      Nonempty {evidence : (patch : SparsePatch (w:=w) Site (R) (readings e.output)) ×
        SparseEmission.NativeInputAt id U p e patch rows description //
        evidence.2.native=native ∧ saved evidence.1 evidence.2} := by
  obtain ⟨patch,launch,geometry,exactCell⟩ := packet
  refine ⟨launch.native,?_,exactCell,⟨⟨⟨patch,launch⟩,rfl,geometry⟩⟩⟩
  exact ownerTable_at_prefix a id U p home headers axis room position ready seed alloc e ptr banked
    patch.placed patch.geometry patch.extra launch.native launch.roster source

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedSparseSeen

/-! # The exact private call of the selected signed seed and real received proposal -/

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

variable {D m : ℕ} [NeZero D] {K Gadget : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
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
    (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S := S) (start := d+1) (P := Fin tiles)
  (bits := fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape := boundary S (d+1)) (w := word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words) good : Admissible goodState 0)
local notation3 (prettyPrint := false) "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "M" => (C).machine
local notation3 (prettyPrint := false) "G₁" => SewnTape.wiring p fit free pins
variable (hp : (fieldSewParams (SewnTape.wiring p fit free pins) (Fintype.card (Cube D)) d).Valid)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
local notation3 (prettyPrint := false) "lastState" => ((packHistory (Pack := Admissible goodState) (K := fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins := pins) p fit position free count M leaf rfl q

open BorderVNP.Cube (TableEntry)
open BorderVNP.Cube.Physical Packing.CellAddresses Packing.BottomReports
open BorderVNP.Packing.RoutingOutputs.NativeDemands
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory

variable {F : Type} [Field F] (cube : FixedCube F) (α ξ : ℝ)
    (calibrated : plan.SignedLabelRows count link (cube.pred+1) α ξ)
    (lit : (UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a) = literal α (k+1))
    (hd : 0 < BorderVNP.Cube.alphabet α (k+1)) {cells : ℕ}
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin cells)

variable (parameters : RoutingISA.SignedTaskArena.Parameters)
local notation3 (prettyPrint := false) "gap" => parameters.privateGap
local notation3 (prettyPrint := false) "deliveries" => freeDirectory R r ((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))
  link tiles seedBlock ((fan S)^T*tiles) desc
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((lastState).route.origin v))
local notation3 (prettyPrint := false) "edge" => FieldExport.mergedEdges (fieldSewParams G₁ axes d) hp (lastState).rows.edge
local notation3 (prettyPrint := false) "port" => (finProdFinEquiv.toEmbedding : FreeBlock R tiles ↪ Fin ((R+1)*tiles))
local notation3 (prettyPrint := false) "original" => originalDescriptionRows M leaf q deliveries rfl order
local notation3 (prettyPrint := false) "live" => (Equiv.refl (FreeBlock R tiles)).toEmbedding
local notation3 (prettyPrint := false) "packed" => plan.signedPackets count G₀ order position W code sites edges ports table
  words good cube α ξ calibrated lit hd hp number gap q
local notation3 (prettyPrint := false) "B" => signedCoreDirectory plan p fit W position code sites edges ports table words
  good seeds free count pos num hp q cube α ξ calibrated lit hd number gap

variable (arenaBase profileBits : ℕ)
local notation3 (prettyPrint := false) "arena" =>
  (CubeArena.selectedSizes arenaBase (BorderVNP.Cube.alphabet α (k+1)) ((R+1)*exterior ξ r (k+1))
    cells ((boundary S (d+1) T).edges+4*((R+1)*CoverScale.sites (Cube D) (d+1))) (deliveries).candidates
    (R+1) r (k+1) profileBits).selected cube.pred cube.b cube.h cube.copies cube.width
local notation3 (prettyPrint := false) "task" => (SignedTaskArena.Layout.mk arena (cube.cubeID e) parameters)
variable (frame origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "charts" => fun u : Fin (R+1) =>
  reportLayout (task).before (task).after (frame u)
    (RoutingOutputs.controlsBase (origin u) (arena).cables cells (deliveries).entries ((R+1)*tiles))
    parameters.parameters parameters.siteWidth parameters.bodyCap (arena).stop
local notation3 (prettyPrint := false) "home" => fun j : Fin (deliveries).entries => (B).cell (original j)
local notation3 (prettyPrint := false) "charges" => placedSize net (B).programs
local notation3 (prettyPrint := false) "supply" =>
  fun c : ℕ => suppliedSize net (fun v => ((B).cell v).val) c
local notation3 (prettyPrint := false) "wire" => fun c : ℕ =>
  guessedSize net (fun v => ((B).cell v).val) c+siteSize net (fun v => ((B).cell v).val) c charges
local notation3 (prettyPrint := false) "sourceSlot" => fun j : Fin (deliveries).entries =>
  (arena).cellBank+(home j).val*(arena).cellStride+
    (RoutingOutputs.NativeDemands.destination net cell edge port deliveries original live gap (.inl j)).2
local notation3 (prettyPrint := false) "boxStart" => fun j : Fin (deliveries).entries =>
  siteBase net (B).cell (home j) (B).siteID charges (Subtype.mk (original j) rfl)
local notation3 (prettyPrint := false) "bundleIdx" => descriptionOrder (leaf).val.pack ((fan S)^T) tiles (deliveries).entries rfl order
local notation3 (prettyPrint := false) "ch" => (groupedGridRows G₀ axes d order position copies).edge
local notation3 (prettyPrint := false) "gp" => (Equiv.refl (Fin tiles)).toEmbedding
local notation3 (prettyPrint := false) "bundle" => fun j : Fin (deliveries).entries =>
  W.seedUseBundle position code sites edges ports ch gp ((bundleIdx j).2) (sourceSlot j) (boxStart j) copies (fun _ => false)


local notation3 (prettyPrint := false) "received" =>
  plan.signedReceivedRows p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits frame origin
local notation3 (prettyPrint := false) "bottom" =>
  plan.signedCellBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "coreBundle" =>
  plan.signedReportCoreBundles p fit W position code sites edges ports table words good seeds free count pos num hp q cube α ξ
    calibrated lit hd number parameters arenaBase profileBits
local notation3 (prettyPrint := false) "body" => fun j : Fin (deliveries).entries =>
  W.seedStored position code sites edges ports ch gp (bundleIdx j).2

open BurstRAM CellDispatch CompactMachine SparseExterior CellMacro.Generator
open Site.Programs
local notation3 (prettyPrint := false) "keyN" => fun v => ((B).cell v).val
local notation3 (prettyPrint := false) "progs" => fun v => ((B).programs v).program


/-- The complete checked cell input on the real selected witness, including
the original binding stream supplied by the typed native task. Only the frozen
publication at this physical placement and the scanner's actual allocation are
needed once the received directory is fixed. -/
theorem signedReport_seen (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (i : Fin ((received v).cells u).length) (owners : Fin (B).siteRows → ℕ) {q₀ : ReportCursor}
    {banks : CellBanks.Layout} (allocation : ReportAllocation (task).before (task).after banks (charts u)
      ((received v).cells u) q₀) {Origin : Type} (placed : CellPacket.Placed Origin) (field : SparseExterior.Field) :
    let c := (received v).order ⟨u,i⟩
    let base := FinalCell.countBase net keyN progs c.val
    placed.directory=FinalCell.directory owners net keyN (B).siteID (B).edgeID (B).portID progs c.val
      (countFields base (charts u).gadgets (charts u).countWidth) ∧
        placed.privateWires=FinalCell.privateBits net keyN progs c.val →
    SparseExterior.logicalCell placed (seedExtras ((received v).cells u) q₀ c.val) field=
      FinalCell.withWiring (FinalCell.cellInput net keyN (B).siteID (B).edgeID (B).portID owners progs c.val
        (charts u).gadgets (charts u).countWidth field.values)
        (supplements (base+(charts u).gadgets*(charts u).countWidth) (bottom c)) := by
  intro c base publication
  have size := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
  have sources := plan.signedReceivedRows_bundles p fit W position code sites edges ports table words good seeds free
    count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
  apply (received v).sparse_seen net (B).cell (B).siteID (B).edgeID (B).portID owners (B).programs coreBundle body
    (fun _ _ => false) (fun x : Fin cells => BundleDirectory.sourceRows home x.val) u i allocation sources
    (fun _ _ => rfl) _ placed field publication
  exact congrArg₂ (·+·) size.2 size.1

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
