module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0637
public import OAI.Computability.BorderVNP.PlaneProof.S0632
public import OAI.Computability.BorderVNP.PlaneProof.S0602B
public import OAI.Computability.BorderVNP.PlaneProof.S0614B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedReachedPacket

/-! # The signed pre-call packet on an attained selected typed return -/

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




open CellPacketGeometry CellPacketGeometry.SiteWords CellPacketGeometry.History CellPacketGeometry.History.Native


open FragmentRows TypedTaskBuilder Evaluator.ScheduleClock SignedTaskArena
open CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket CellPacket.Supplement

set_option maxHeartbeats 8500000 in
/-- A signed typed return at the chosen frozen history carries its full physical
source shape and the candidate value at every received ordinal, simultaneously. -/
theorem issuedReachedPacket (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {pub : Arg → Word rw} {mac : TeamOpcode.Macros rw 8} {bank : RoutingISA.Bank rw} {initial : Memory rw}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ i, args (ptr i)=(sourceSlot) i) (alloc : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) cursor)
    (seed : PreparedReportInput pub initial ((received v).cells u) cursor ((deliveries).description))
    (fragmentFit : ((FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2))).Fits rw (readings report.val.2.2)) (pointer : (readings report.val.2.2) ((readings pub 0)+92)=ctl)
    (place : (task).SparsePlacement (readings pub 0) ctl) (sparseGeometry : SparseGeometry (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) offsets ctl)
    (cc : (readings report.val.2.2) ((readings pub 0)+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (geometry : TaskSourceGeometry (task) (readings pub 0) offsets ctl (readings report.val.2.2) (some u.val))
    (fromControls : ∀ z, ctl+37≤z → z<(task).cube.header.header → readings initial z=base z)
    (physical : banks.bankStart=(task).cube.cellBank) (frameEq : ((charts u)).frame=(readings pub 0))
    (sorted : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).sorted=(descriptorBank (ctl+37) depth₀)) (padded : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).padded=2^depth₁)
    (stops : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (tableRoom : (descriptorBank (ctl+37) depth₀)+2*(2^depth₁)≤(task).cube.header.header)
    (ranks : ∀ j : Fin (2^depth₁), base ((descriptorBank (ctl+37) depth₀)+(2^depth₁+j.val))<2^depth₁)
    (ordered : DescriptorRanks ((task).cube.cells+1) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).stops depth₁ (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).sorted base)
    {source : ℕ → ℕ} (controls : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).Room rw) (image : readings initial=(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).published source)
    (fitBefore : (task).before.limit<2^rw)
    (numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+((deliveries).description)≤(task).cube.stop)
    (boxRoom : ∀ i, hdr+(boxBody (body i)).length≤((deliveries).description)) (widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (hw : 0<rw) (hW : rw≤(k+1))
    (scratch : scratchWindow ((k+1))≤(task).p.scratchStride) (burst : burstWindow ((k+1))≤(task).p.burstStride)

    (emission : SparseEmission (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) report.val.2.2 fragmentFit cc.symm)
    (size : (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).before (readings emission.output) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells=(((received v).cells u)).length)
    (ordinal : ∀ j : Fin (((received v).cells u)).length, (((received v).cells u))[j].number=globalCell (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout (readings emission.output) j.val)
    (bodiesAt : ∀ c : Fin (task).cube.cells, (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).owner (readings emission.output) c.val=(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).team →
      ∀ i, Sum.inr i∈directory.cellBoxes c.castSucc → Delivered (description:=((deliveries).description)) (readings report.val.2.2) ((sourceSlot) i) hdr (body i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).before (readings emission.output) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells)) →
      SparseCell (task) (FragmentRows.Layout.fromFrame (readings pub 0) (readings report.val.2.2)) report.val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout (readings emission.output) i.val)
    (paid : ∀ (hf : (cells+1+directory.words.length+(cells+1)≤2^depth₀)) (hs : (cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1)≤2^depth₁)),
      let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)) (readings emission.output) hf hs)
      let fields := SparseEmission.globalCells (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
        («live»:=liveBase) (ports:=portCount) emission rows
      ∀ c < (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).cells, (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).owner (readings emission.output) c=(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras ((received v).cells u) cursor c) (fields c).field
        (CompactFrame.pack rw (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤
          TeamScales.width ((k+1)) (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock rw logical.directory
            logical.privateWires (fields c).field≤((k+1))^25)
    (next : Returns TypedTaskBuilder.program pub mac emission.bank emission.output)
    (built : readings next.val.2.2=(((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)).toLayout.published (readings emission.output))
    (returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)) :
    let rr := received v
    let signal := pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v
    let originalReports := rr.physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
      (B).owners (B).slot pin owners bottom v (fun _ _ => false) rr.cells (fun _ => rfl) src
    let field := SparseEmission.globalCells (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
      («live»:=liveBase) (ports:=portCount) emission rows
    (∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      (field c.val).field.values=List.ofFn (signal c)++((src u).val.get (Fin.cast (src u).length.symm i)).bits) →
    ∃ patch : SparsePatch (w:=rw) (Fin (deliveries).entries) (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)) (readings emission.output),
      patch.built=next.val.2.2 ∧ ReachedReportCells (n:=k+1) emission patch rows ((deliveries).description) ∧
      (∃ (hf : (cells+1+directory.words.length+(cells+1)≤2^depth₀)) (hs : (cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1)≤2^depth₁)),
        let pl := signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (((task).controlRows u.val (readings pub 0) offsets ctl liveBase portCount)) (readings emission.output) hf hs
        patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras ((received v).cells u) cursor ∧ TypedBatch.SourceShape pl directory) ∧
      (∃ pl, TypedBatch.SourceShape pl directory ∧ patch.placed=Terminal.placeAt pl) ∧
      ∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
        SparseExterior.logicalCell (patch.placed c.val) (patch.extra c.val) (field c.val).field=
          rr.sourceCall net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin owners bottom v
            (fun _ _ => false) originalReports u i := by
  intro rr signal originalReports field restored
  have reportShape (c : Fin cells) : ∃ b, directory.reports c.castSucc=countFields b (task).before.bound.gadgets (task).before.bound.countWidth :=
    ⟨_,(returned c).1.2⟩
  obtain ⟨hf,hs,shaped,patch,built,moved,extras,nativeRows⟩ := out.reached_report_fields (a:=task) (team:=u.val) («live»:=liveBase) (ports:=portCount) directory ptr base
    sourceSlot body report addresses alloc seed fragmentFit pointer place sparseGeometry cc limit geometry fromControls physical frameEq sorted padded
    stops tableRoom ranks ordered controls image fitBefore numeric boxRoom widths reportShape (by omega) hw hW scratch burst
    emission size ordinal bodiesAt rows rowOrder paid next built
  have hit := plan.issuedSavedAt p fit W position code sites edges ports table words good seeds free count pos num hp q cube
    α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published agree src directory
    _ shaped (fun _ => rfl) patch.placed moved patch.extra (fun c => (field c).field) alloc extras returned restored
  exact ⟨patch,built,nativeRows,⟨hf,hs,moved,extras,shaped⟩,hit⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedReportDataFromHistory

/-! # Constructing the concrete signed report frame from the issued packet and its original history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w : ℕ} (a : SignedTaskArena.Layout)
    (id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
      (PinStart.visits id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits id U p).reports.val.2.2))
        (PinStart.visits id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] [Fintype A] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor}
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput ((U agent).pub) (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).owner
      (readings e.output)) eb supply privateWidth digits) q dir.description)
local notation "tape" => seed.returnedTape (v).reports
local notation "position" => returnedTapePosition R raw baseReports
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "actualReports" => ((assignedReportReturnEquiv seed mac (v).controls.val.2.1).symm (v).reports).val
local notation "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming


open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited FrozenTape

variable {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Z : Type}
variable (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (input : Fin dir.entries ↪ Fin nr) (known : Fin nr → List (List Factor))
    (oldCap : ∀ j, (oldSchema.tags j).length≤cap) (tieCap : ∀ j, (tieSchema.tags j).length≤cap)
    (privateArgs : Fin (a.cube.cells+1) → E) (reportArgs : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin a.cube.cells) (off box : Fin nr → ℕ) (pointer : Fin dir.entries → Z)
    (base : ℕ → ℕ) (slot : Fin dir.entries → ℕ) (factors : Fin dir.entries → List Factor)
local notation3 (prettyPrint := false) "G" => History.directory oldSchema tieSchema (originalBoxes input known) oldCap tieCap
  privateArgs reportArgs arg oldPins tiePins originCell off box
local notation3 (prettyPrint := false) "T₀" => History.template oldSchema tieSchema (originalBoxes input known) oldCap tieCap privateArgs reportArgs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6000 in
/-- Assemble the source record on the already obtained typed call. Header
and geometry bounds are derived from the original live sorted packet, and
report fields are taken from the actually prepared owned-cell scanner. -/
noncomputable def SparseEmission.IssuedReportData.fromHistory {hdr : ℕ}
    (source : SparseEmission.NativeInputAt id U p e patch row dir.description)
    (hf : a.cube.cells+1+(G).words.length+(a.cube.cells+1)≤2^wp)
    (hs : a.cube.cells+1+(Schema.coords ((G).referenceRows pointer).length).length+(a.cube.cells+1)≤2^wd)
    (moved : patch.placed=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctl) (H:=hdr) G pointer base slot factors R raw hf hs))
    (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=DiagonalTallyCellReports.countFields b L.gadgets L.countWidth)
    (bodies : ∀ j, hdr+(boxBody (factors j)).length≤dir.description)
    {group : Fin a.cube.header.d → Fin (teams+1)} {family : TeamRows.Returns (Fin (teams+1)) a.cube w}
    {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    {headerBits : ℕ} (header : Fin J → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports J (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports J headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {z ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port (f).host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range (f).count).map ((f).row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (originalSent : ∀ j, (pp j.val).1=(originCell (input j)).val)
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q)
    (sourceMarks : ((c : {c : Fin a.cube.cells // (group (label c D.1)).val=agent.val}) × UsePositions (((sample) c.val).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B) :
    SparseEmission.IssuedReportData (E:=E) (I:=History.Field cap) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies) (H:=H) (B:=B)
      a id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed := by
  let table : LiveWords.Template E (History.Field cap) (Fin dir.entries) (History.roster nr oldSchema tieSchema).length (a.cube.cells+1) := T₀
  let owner := cellOf oldSchema tieSchema oldPins tiePins originCell
  let fields := fun i => scalarArgs (cap:=cap) oldSchema tieSchema oldPins tiePins off box ((History.roster nr oldSchema tieSchema).get i)
  have geometry : Nonempty (dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val)) ∧
      TypedBatch.SourceFootprint (fun c : Fin (a.cube.cells+1) => patch.placed c.val) (table.directory owner arg fields) ∧
      (a.cube.cells+1)+table.atoms.length+(a.cube.cells+1)≤2^wp ∧
      (a.cube.cells+1)+(Schema.coords table.chunkLabels.length).length+(a.cube.cells+1)≤2^wd ∧
      (∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets) ∧
      (∀ c : Fin a.cube.cells, ∀ ds ∈ (patch.placed c.val).reports, ds.length=L.countWidth) ∧
      (∀ c : ℕ, ∀ j, (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length≤dir.description) :=
    issuedSourceGeometry (a:=a) (wp:=wp) (wd:=wd) (ctrl:=ctl) (hdr:=hdr) dir oldSchema tieSchema
      input known oldCap tieCap privateArgs reportArgs arg oldPins tiePins originCell off box pointer base slot factors R raw
      hf hs patch.placed moved pp originalSent L count bodies
  clear_value table owner fields
  let boxes := geometry.1.some
  have shape := geometry.2.1
  have pubCap := geometry.2.2.1
  have descCap := geometry.2.2.2.1
  have counts := geometry.2.2.2.2.1
  have width := geometry.2.2.2.2.2.1
  have extent := geometry.2.2.2.2.2.2
  exact ⟨source.native,source.roster,source.owned,source.tasks,source.facts,source.address,
    group,family,rowBits,assignment,observed,headerBits,header,room,place,ready,ptr,ownerWord,
    z,(History.roster nr oldSchema tieSchema).length,ne,np,nc,bits,N,host,edge,port,ord,cables,pp,lp,
    physicalRows,located,boxes,bundleEntry,sentTo,literal,descriptionFits,pairBound,
    table,owner,arg,fields,shape,pubCap,descCap,counts,width,(fun c _ _ j => extent c j),tailTable,alloc,emitExtras,sourceMarks⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
