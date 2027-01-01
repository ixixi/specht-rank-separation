module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0648
public import OAI.Computability.BorderVNP.PlaneProof.S0602B
public import OAI.Computability.BorderVNP.PlaneProof.S0577
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0463B
public import OAI.Computability.BorderVNP.PlaneProof.S0646
public import OAI.Computability.BorderVNP.PlaneProof.S0614B
public import OAI.Computability.BorderVNP.PlaneProof.S0524B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedPrefix

/-! # The selected returned packet and genuine private argument share one source -/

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
set_option maxHeartbeats 8500000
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

set_option quotPrecheck false
set_option maxHeartbeats 9200000 in
/-- Compile one actual returning all-team prefix into its retained opaque
source and native cell calls, with the globally routed input at every owned
ordinal. The private dispatcher is still on its original memory. -/
theorem issuedPrefixPacket (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners published : Fin (B).siteRows → ℕ)
    (agree : ∀ o, owners ((B).siteID o)=published ((B).siteID o))
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {tags hdr depth₀ depth₁ ctl offsets liveBase portCount : ℕ}
    (directory : SiteWords.Directory (Fin tags) (Fin (deliveries).entries) (cells+1))
    {Key : Type} (ptr : Fin (deliveries).entries → Key) (base : ℕ → ℕ)
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (U : Fin (R+1) → PinStart SparseExterior.driver (k+1) rw)
    (active : PinStart.JointPrefix (cube.cubeID e) U) :
    let pub := (U u).pub
    let mac := CompactMachine.install SparseExterior.driver (k+1) (U u).routines
    let visit := PinStart.visits (cube.cubeID e) U (active u)
    let initial := visit.controls.val.2.2
    let report := visit.reports
    let parts := (Evaluator.ScheduleClock.argumentVisitsEquiv pub mac report.val.2.1 report.val.2.2).symm visit.arguments
    let head := readings pub 0
    let mem := readings report.val.2.2
    let f := FragmentRows.Layout.fromFrame head mem
    let scan := (task).controlRows u.val head offsets ctl liveBase portCount
    let top := descriptorBank (ctl+37) depth₀
    let span := (deliveries).description
    let inputSize := k+1
    let rl := charts u
    let reports := (received v).cells u
    let pubRoom := cells+1+directory.words.length+(cells+1) ≤ 2^depth₀
    let descRoom := cells+1+(Schema.coords (directory.referenceRows ptr).length).length+(cells+1) ≤ 2^depth₁
    ∀ {args : Key → ℕ} (out : Published directory depth₀ depth₁ (ctl+37) hdr ptr args base)
    (addresses : ∀ i, args (ptr i)=(sourceSlot) i) (alloc : ReportAllocation (task).before (task).after banks rl reports cursor)
    (seed : PreparedReportInput pub initial reports cursor span)
    (fragmentFit : (f).Fits rw mem) (pointer : mem (head+92)=ctl)
    (place : (task).SparsePlacement head ctl) (sparseGeometry : SparseGeometry (task) f offsets ctl)
    (cc : mem (head+11)=(task).cube.cells) {readerIn readerGuess readerGates : ℕ} (limit : (task).endAddress rw readerIn readerGuess readerGates<2^rw)
    (geometry : TaskSourceGeometry (task) head offsets ctl mem (some u.val))
    (fromControls : ∀ z, ctl+37 ≤ z → z<(task).cube.header.header → readings initial z=base z)
    (physical : banks.bankStart=(task).cube.cellBank) (frameEq : (rl).frame=head)
    (sorted : (scan).sorted=top) (padded : (scan).padded=2^depth₁)
    (stops : (scan).stops=(task).cube.cells+1+(Schema.coords (directory.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^depth₁) ≤ (task).cube.header.header)
    (ranks : ∀ j : Fin (2^depth₁), base (top+(2^depth₁+j.val))<2^depth₁)
    (ordered : DescriptorRanks ((task).cube.cells+1) (scan).stops depth₁ (scan).sorted base)
    {source : ℕ → ℕ} (controls : (scan).Room rw) (image : readings initial=(scan).published source)
    (numeric : ∀ i, (task).cube.cellBank ≤ (sourceSlot) i ∧ (sourceSlot) i+span ≤ (task).cube.stop)
    (boxRoom : ∀ i, hdr+(boxBody (body i)).length ≤ span) (widths : ∀ i, (boxBody (body i)).length<2^hdr)
    (hw : 0<rw) (hW : rw ≤ inputSize)
    (scratch : scratchWindow (inputSize) ≤ (task).p.scratchStride) (burst : burstWindow (inputSize) ≤ (task).p.burstStride)

    (emission : SparseEmission (task) f (report).val.2.2 fragmentFit cc.symm)
    (size : (scan).before (readings emission.output) (scan).cells=(reports).length)
    (ordinal : ∀ j : Fin (reports).length, (reports)[j].number=globalCell (scan).toLayout (readings emission.output) j.val)
    (bodiesAt : ∀ c : Fin (task).cube.cells, (scan).owner (readings emission.output) c.val=(scan).team →
      ∀ i, Sum.inr i∈directory.cellBoxes c.castSucc → Delivered (description:=span) mem ((sourceSlot) i) hdr (body i))
    {data : ℕ → ℕ → Bool} (rows : (i : Fin ((scan).before (readings emission.output) (scan).cells)) →
      SparseCell (task) f (report).val.2.2 data i.val)
    (rowOrder : ∀ i, (rows i).number.val=globalCell (scan).toLayout (readings emission.output) i.val)
    (_paid : ∀ (hf : pubRoom) (hs : descRoom),
      let places := Terminal.placeAt (signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (scan) (readings emission.output) hf hs)
      let fields := SparseEmission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl)
        («live»:=liveBase) (ports:=portCount) emission rows
      ∀ c < (scan).cells, (scan).owner (readings emission.output) c=(scan).team →
        let logical := SparseExterior.logicalCell (places c) (seedExtras reports cursor c) (fields c).field
        (CompactFrame.pack rw (Packet.input logical.directory logical.privateWires (fields c).field.bytes)).length ≤ TeamScales.width (inputSize) (1/2) ∧ logical.directory.ProfileWidths ∧ SparseExterior.clock rw logical.directory
            logical.privateWires (fields c).field ≤ (inputSize)^25)
    (_atBank : emission.bank=(parts).1.val.2.1) (_atMemory : emission.output=(parts).1.val.2.2)
    (_outer : (scan).Fields mem) (_word : mem (head+30)=rw)
    (_callLimit : mem (head+14)=(task).before.limit) (_taskAt : mem (head+89)=((task).tasks u.val head offsets ctl).tasks)
    (_controlWords : ∀ i : Fin 37, mem (ctl+i.val)=(task).controls i.val)
    (_returned : ∀ c : Fin cells,
      (directory.privateWires c.castSucc=FinalCell.privateBits net keyN progs c.val ∧
        directory.reports c.castSucc=countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets
          (charts u).countWidth) ∧
      ∀ addr pb db eb scratch burst bytes, (directory.placed c.castSucc hdr addr body pb db eb scratch burst bytes).directory=
        FinalCell.directory published net keyN (B).siteID (B).edgeID (B).portID progs c.val (directory.reports c.castSucc)),
    let rr := received v
    let signal := pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v
    let originalReports := rr.physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
      (B).owners (B).slot pin owners bottom v (fun _ _ => false) rr.cells (fun _ => rfl) src
    let field := SparseEmission.globalCells (team:=u.val) (frame:=head) (offsets:=offsets) (ctl:=ctl)
      («live»:=liveBase) (ports:=portCount) emission rows
    (∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      (field c.val).field.values=List.ofFn (signal c)++((src u).val.get (Fin.cast (src u).length.symm i)).bits) →
    ∃ patch : SparsePatch (w:=rw) (Fin (deliveries).entries) (scan) (readings emission.output),
      ∃ launch : SparseEmission.NativeInputAt (a:=task) (team:=u.val) (frame:=head) (offsets:=offsets)
        (ctl:=ctl) («live»:=liveBase) (ports:=portCount) (cube.cubeID e) U (agent:=u) (active u) emission patch rows span,
      let raw := readings emission.output
      (∃ (hf : pubRoom) (hs : descRoom),
        let pl := signedPlaces (a:=task) (p:=depth₀) (d:=depth₁) (ctl:=ctl) (H:=hdr) directory ptr base sourceSlot body (scan) raw hf hs
        patch.placed=Terminal.placeAt pl ∧ patch.extra=seedExtras reports cursor ∧ TypedBatch.SourceShape pl directory) ∧
      (∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
        launch.native.logicalAt c.val=rr.sourceCall net (B).cell (B).siteID (B).edgeID (B).portID (B).programs
          (B).owners (B).slot pin owners bottom v (fun _ _ => false) originalReports u i) := by
  intro pub mac visit initial report parts head mem f scan top span inputSize rl reports pubRoom descRoom
    args out addresses alloc seed fragmentFit pointer place sparseGeometry cc readerIn readerGuess readerGates
    limit geometry fromControls physical frameEq sorted padded stops tableRoom ranks ordered source controls image numeric
    boxRoom widths hw hW scratch burst emission size ordinal bodiesAt data rows rowOrder paid atBank atMemory outer
    word callLimit taskAt controlWords returned rr signal originalReports field restored
  let next : Returns TypedTaskBuilder.program pub mac emission.bank emission.output :=
    ⟨(parts).2.1.val,by simpa only [atBank,atMemory] using (parts).2.1.property⟩
  have fields := emission.task_fields pointer place outer callLimit taskAt controlWords
  have room := emission.task_room_owned (team:=u.val) pointer place geometry limit
  obtain ⟨_,_,_,typed,_,imageAt⟩ := TypedTaskBuilder.program_run pub mac emission.bank emission.output (scan).toLayout rfl fields room
  have built := (congrArg readings (next.property.unique_of_deterministic (by decide) typed).2.2).trans imageAt
  obtain ⟨patch,address,facts,shaped,_,hit⟩ := plan.issuedReachedPacket p fit W position code sites edges ports table words good seeds
    free count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u pin owners published
    agree src directory ptr base (report) out addresses alloc seed fragmentFit pointer place sparseGeometry cc limit geometry
    fromControls physical frameEq sorted padded stops tableRoom ranks ordered controls image
    (((task).before_limit_le_endAddress rw readerIn readerGuess readerGates).trans_lt limit) numeric boxRoom widths hw hW
    scratch burst emission size ordinal bodiesAt rows rowOrder paid next built returned restored
  let launch := emission.nativeInputAt (cube.cubeID e) U (active u) patch rows place sparseGeometry limit rfl
    word controlWords fields facts address
  refine ⟨patch,launch,shaped,?_⟩
  intro i
  exact (congrFun launch.logicalAt _).trans (hit i)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedReportDataFromWriter

/-! # The complete sparse report input from one physical writer and the frozen VNP seed -/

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
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix a.id)

local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "frame" => ((U agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

variable {fit : (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).Fits w
      (readings (PinStart.visits a.id U p).reports.val.2.2)}
    {cells : a.fragments.cells=(FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2)).cells}
    (e : SparseEmission a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
      (PinStart.visits a.id U p).reports.val.2.2 fit cells)
    {offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool} (dir : Packing.Directory.Layout)
set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val ((U agent).pub 0).val offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a (FragmentRows.Layout.fromFrame ((U agent).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (PinStart.visits a.id U p).reports.val.2.2 data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) («frame»:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

open CellPacketGeometry.History CellPacketGeometry.History.Native Packing.Inherited FrozenTape
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open TeamContraction.ProcessorSlots TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open Packing.DeckGrid Cover Packing.BottomReports Diagonal.ExternalSew

variable {netDim siteCount portCount axes keyBits digits₀ : ℕ} {P σ E : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (net : Network netDim P bits) (host : net.Site → Fin a.cube.cells) (aux : net.Site → ℕ)
    (siteID : net.Site ↪ Fin siteCount) (edgeID : net.Edge ↪ Fin a.cube.cables) (portID : P ↪ Fin portCount)
    (fieldData : Fields siteCount a.cube.cables portCount a.cube.cells axes keyBits digits₀ σ) (x : σ → Bool)
    (original : Fin dir.entries ↪ net.Site) (livePorts : (Fin dir.teams × Fin dir.sites) ↪ P)
    (bounds : dir.DestinationBounds) (origin loadBase gap : ℕ) (profile placed : Memory w)
local notation3 (prettyPrint := false) "nativeRows" => NativeDemands.rows net host edgeID portID dir original livePorts gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver net host edgeID portID dir original livePorts gap bounds
local notation3 (prettyPrint := false) "incoming" => fun i : Fin (nativeRows).length => (nativeRows)[i.val].width
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings placed)
  (bases origin a.cube.cables a.cube.cells dir.entries).privatePairs
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings placed)
  (bases origin a.cube.cables a.cube.cells dir.entries).livePairs
local notation3 (prettyPrint := false) "published" => readings (Directory.ISA.publish placed frame loadBase (dir.directory pp lp))
local notation3 (prettyPrint := false) "ord" => NativeDemands.cableOrder net host edgeID
local notation3 (prettyPrint := false) "home" => fun j : Fin dir.entries => host (original j)

variable {r t pinCount link inner k states seedDim seedAxes depth leaves copies : ℕ} {Edge : Type} [Fintype Edge]
    {wiring : Wiring teams r t pinCount link inner (k+1) Edge}
    {gridOrder : Fin (Fintype.card (Fin seedAxes → Deck (depth+2))) ≃ (Fin seedAxes → Deck (depth+2))}
    {state : ParseTable.State (Fin (k+1) × Bool) states} (W : WiredWitness wiring (Fin.last k) seedDim seedAxes depth gridOrder state)
    (pos : (Fin seedAxes → Deck (depth+2)) → {dv : EuclideanSpace ℝ (Fin seedDim) // ‖dv‖≤1})
    (sourceOrder : Fin dir.entries ≃ Fin leaves × (Fin seedAxes → Deck (depth+2)))
    (code : GrammarLabel (Fin (k+1) × Bool) (ParseTable.State (Fin (k+1) × Bool) states) (k+1) ↪ ℕ)
    {ss se sp sc sg : ℕ} (sites₀ : (W.routedFine pos).Site ↪ Fin ss) (edges₀ : (W.routedFine pos).Edge ↪ Fin se)
    (ports₀ : Fin r × Fin (publicWidth wiring) ↪ Fin sp)
    (channels : ((Fin seedAxes → Deck (depth+2)) × Direction seedAxes) ↪ Fin sc)
    (groups : Fin (GridHosts.tileCount seedAxes depth) ↪ Fin sg)
    (slot boxBase : Fin dir.entries → ℕ) (bank : Fin dir.entries → ℕ → Bool)
    (L : ReportLayout) (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    {q : ReportCursor} {wp wd : ℕ}
local notation3 (prettyPrint := false) "payload" => W.retainedBundle (copies:=copies) pos sourceOrder code sites₀ edges₀
  ports₀ channels groups slot boxBase bank
local notation3 (prettyPrint := false) "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation3 (prettyPrint := false) "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
local notation3 (prettyPrint := false) "physOwner" => greedyOwner teams a.cube.b a.cube.s label recv incoming
variable {nr cap oldWidth tieWidth : ℕ} {OldAT OldBT TieAT TieBT Z : Type}
variable (oldSchema : FrozenTape.Schema OldAT OldBT) (tieSchema : FrozenTape.Schema TieAT TieBT)
    (input : Fin dir.entries ↪ Fin nr) (known : Fin nr → List (List Factor))
    (oldCap : ∀ j, (oldSchema.tags j).length≤cap) (tieCap : ∀ j, (tieSchema.tags j).length≤cap)
    (privateArgs : Fin (a.cube.cells+1) → E) (reportArgs : Fin (a.cube.cells+1) → List (List E)) (arg : E → ℕ)
    (oldPins : Pins OldAT OldBT oldWidth → Bool) (tiePins : Pins TieAT TieBT tieWidth → Bool)
    (originCell : Fin nr → Fin a.cube.cells) (off box : Fin nr → ℕ) (pointer : Fin dir.entries → Z)
    (base : ℕ → ℕ) (factors : Fin dir.entries → List Factor)
local notation3 (prettyPrint := false) "G" => History.directory oldSchema tieSchema (originalBoxes input known) oldCap tieCap
  privateArgs reportArgs arg oldPins tiePins originCell off box
local notation3 (prettyPrint := false) "T₀" => History.template oldSchema tieSchema (originalBoxes input known) oldCap tieCap privateArgs reportArgs

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 6500 in
/-- Construct the complete issued report input on the actual returned word
arrays and the original labelled seed. Every loaded bundle is the one named
by the original leaf/copy and grammar numbering. -/
noncomputable def SparseEmission.IssuedReportData.fromPinnedSeed {hdr : ℕ}
    (seed : PreparedReportInput pub buf baseReports q dir.description)
    (teamCount : leaves*copies=teams+1) (grammarOrder : Fin (k+1) × Bool ≃ Fin (2*(k+1)))
    (source : SparseEmission.NativeInputAt a.id U p e patch row dir.description)
    (hf : a.cube.cells+1+(G).words.length+(a.cube.cells+1)≤2^wp)
    (hs : a.cube.cells+1+(Schema.coords ((G).referenceRows pointer).length).length+(a.cube.cells+1)≤2^wd)
    (moved : patch.placed=Terminal.placeAt (signedPlaces (a:=a) (ctl:=ctl) (H:=hdr) G pointer base slot factors R raw hf hs))
    (count : ∀ c : Fin a.cube.cells, ∃ b, (G).reports c.castSucc=DiagonalTallyCellReports.countFields b L.gadgets L.countWidth)
    (bodies : ∀ j, hdr+(boxBody (factors j)).length≤dir.description)
    {group : Fin a.cube.header.d → Fin (teams+1)} {family : TeamRows.Returns (Fin (teams+1)) a.cube w}
    {rowBits : Symbols a.cube.header.d → List Bool}
    {assignment : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) physOwner}
    (observed : ObservedOwned a.cube D group family physOwner rowBits assignment)
    {headerBits : ℕ} (header : Fin dir.entries → Packing.BottomReports.BundleHeader)
    (room : a.OpenRoom frame offsets ctl live ports dir.entries (2^headerBits) w)
    (place : OpenSuffix.Placement (a.openInputs agent.val frame offsets ctl live ports dir.entries headerBits home header)
      a.cube a.before frame (readings (v).owned.val.2.2))
    (ready : OpenSuffix.Ready (a.openInputs agent.val frame offsets ctl live ports dir.entries headerBits home header)
      frame (readings (v).owned.val.2.2) w)
    (ptr : readings orig (frame+92)=ctl)
    (ownerWord : ∀ c : Fin a.cube.cells, readings (v).owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      ((physOwner) assignment.1 (label c (chosen a.cube.b a.cube.s assignment.1))).val)
    {I : Type*} [Fintype I] {atSite : I → Fin a.cube.cells} {key : I ↪ ℕ} {widths : I → ℕ} {pins}
    (writer : SlottedWriter a.cube dir pp lp pins pub placed loadBase atSite key widths)
    (wordTeams : dir.teams ≤ 2^w) (wordProcs : dir.processors ≤ 2^w) (wordFields : dir.fields ≤ 2^w)
    (wordLiteral : dir.literal < 2^w) (wordCells : a.cube.cells ≤ 2^w) (wordStride : a.cube.cellStride ≤ 2^w)
    (portWidth : ∀ i, bits (livePorts i)=dir.block)
    (rep : Represents net host aux siteID edgeID portID fieldData x) (ids : ∀ c, (fieldData.cells c).val=c.val)
    (fieldFit : ∀ c, guessedSize net host c+siteSize net host c aux+suppliedSize net host c<2^digits₀)
    (image : Image fieldData (siteID ∘ original) (portID ∘ livePorts ∘ finProdFinEquiv.symm) x origin (readings profile))
    (slots : (privateLayout frame origin a.cube.cables a.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (privateFits : (privateLayout frame origin a.cube.cables a.cube.cells dir.entries dir.description gap).Fits w (readings profile))
    (hdrAt : Header frame origin a.cube.cables a.cube.cells dir.entries (readings profile))
    (reserved : loadBase+7*dir.candidates ≤ origin) (low : origin+5*a.cube.cables ≤ a.cube.header.header)
    (originFit : origin<2^w)
    {before : ℕ → ℕ} (keep : CubeAllocation.HostRetention a.cube frame published before (readings (v).owned.val.2.2))
    (hostMatch : ∀ j, originCell (input j)=host (original j))
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc net host) (crossDst net host) label)
      (crossWidth net host ∘ (ord).symm) pair≤a.cube.header.blocks*(a.cube.h*a.cube.b))
    (tailTable : a.before.tailWidths=L.tailWidths)
    (allocation : ReportAllocation a.before a.after (a.cube.cellWriter frame ctl D.1) L baseReports q)
    (extras : patch.extra=seedExtras (visitedReportRows R raw baseRow) q) :
    SparseEmission.IssuedReportData (E:=E) (I:=History.Field cap) (P:=P) (wp:=wp) (wd:=wd)
      (copies:=teams+1) (H:=Branch.pairedTableParameters (k+1) states) (B:=Nat.clog 2 (r*(2*k+1)+1))
      a a.id U p e dir patch row D label recv incoming L home payload eb supply privateWidth digits seed := by
  let delivery := PinStart.returned_issued_delivery a U agent p net host aux siteID edgeID portID
    fieldData x dir origin loadBase gap profile placed writer wordTeams wordProcs wordFields wordLiteral wordCells wordStride
    original livePorts bounds portWidth rep ids fieldFit image slots privateFits hdrAt reserved low originFit keep home header
    ready place D.1 seed allocation (Function.Embedding.refl _) home (fun _ => rfl)
  let locations := Classical.choose delivery.2.2
  have sent := Classical.choose_spec delivery.2.2
  let teams₀ : Fin leaves × Fin copies ↪ Fin (teams+1) := finProdFinEquiv.toEmbedding.trans (finCongr teamCount).toEmbedding
  let marks := W.localSourcePowerSlots (N:=dir.entries) (leaves:=leaves) (copies:=copies) (C:=a.cube.cells)
    (T:=teams+1) (H:=Branch.pairedTableParameters (k+1) states) (l:=L) pos sourceOrder code sites₀ edges₀ ports₀ channels
    groups slot boxBase bank home (fun c => (group (label c D.1)).val) agent.val teams₀
    (ParseTable.numberedLabelEquiv grammarOrder k states).toEmbedding eb supply privateWidth digits
    (fun _ => seed.returnedTape (v).reports) (returnedTapePosition R raw baseReports)
  exact SparseEmission.IssuedReportData.fromHistory a a.id U p e dir patch row D label recv incoming
    L home payload eb supply privateWidth digits seed oldSchema tieSchema input known oldCap tieCap privateArgs reportArgs arg
    oldPins tiePins originCell off box pointer base slot factors source hf hs moved count bodies observed header room place
    ready ptr ownerWord net host edgeID portID ord delivery.1 pp lp delivery.2.1 locations
    (fun j => (sent j).trans (congrArg Fin.val (hostMatch j).symm)) (Function.Embedding.refl _) sent literal
    descriptionFits pairBound tailTable allocation extras marks

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedEmittedReport

/-! # Carrying the selected original call and its geometric receipt together -/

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
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) (u : Fin (teams+1)) (p : (U u).Prefix a.id)
    (dir : Packing.Directory.Layout) (offsets ctl live ports : ℕ) (E I P A : Type)
    [Fintype P] [Fintype A] (wp wd B J : ℕ)

set_option quotPrecheck false
local notation3 (prettyPrint := false) "vis" => PinStart.visits a.id U p
local notation3 (prettyPrint := false) "orig" => (vis).reports.val.2.2
local notation3 (prettyPrint := false) "fr" => FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings orig)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val ((U u).pub 0).val offsets ctl live ports
local notation3 (prettyPrint := false) "stages" =>
  (argumentVisitsEquiv (U u).pub (CompactMachine.install SparseExterior.driver n (U u).routines)
    (vis).reports.val.2.1 orig).symm (vis).arguments


open CompactMachine CellMacro.Generator

set_option maxHeartbeats 1600000 in
set_option maxRecDepth 6500 in
/-- Package the same selected launch, issued input and two native return
banks. The geometric data and the original source reads remain attached to
the packet before the whole task is reindexed onto the physical arena. -/
noncomputable def EmittedReport.fromFundedSite
    {fit : (fr).Fits w (readings orig)} {cells : a.fragments.cells=(fr).cells}
    (emission : SparseEmission a fr orig fit cells)
    {data : ℕ → ℕ → Bool} (patch : SparsePatch (w:=w) (Fin dir.entries) scan (readings emission.output))
    (row : (i : Fin ((scan).toLayout.before (readings emission.output) a.cube.cells)) → SparseCell a fr orig data i.val)
    (declaration : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d) (recv : A → Fin a.cube.cells) (incoming : A → ℕ)
    (layout : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (external supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin layout.gadgets → Fin layout.countWidth → Bool)
    (cursor : ReportCursor)
    (seed : PreparedReportInput (U u).pub (vis).controls.val.2.2
      (sourceCells layout home payload u.val ((scan).owner (readings emission.output)) external supply privateWidth digits)
      cursor dir.description)
    (launch : SparseEmission.NativeInputAt (a:=a) (team:=u.val) (frame:=((U u).pub 0).val) (offsets:=offsets)
      (ctl:=ctl) (live:=live) (ports:=ports) a.id U p emission patch row dir.description)
    {copies parameters : ℕ}
    (issued : SparseEmission.IssuedReportData (E:=E) (I:=I) (P:=P) (wp:=wp) (wd:=wd) (copies:=copies)
      (H:=parameters) (B:=B) a a.id U p emission dir patch row declaration label recv incoming layout home payload
      external supply privateWidth digits seed)
    (same : issued.native=launch.native) (banked : emission.bank=(stages).1.val.2.1)
    (emitted : emission.output=(stages).1.val.2.2) (copyCount : copies=a.cube.teams) (parameterCount : parameters=a.p.parameters)
    {tags rows₀ : ℕ} (originalDirectory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows₀+1))
    (shape : ∃ pl, TypedBatch.SourceShape pl originalDirectory ∧ patch.placed=History.Native.Terminal.placeAt pl)
    (owner : ℕ → ℕ) (owned : OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner)
    {Index : Type*} (index : Index → ℕ) (want : Index → CellInput)
    (atCell : ∀ i, launch.native.logicalAt (index i)=want i) :
    {report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J //
      report.declaration=declaration ∧ report.label=label ∧ report.recv=recv ∧ report.incoming=incoming ∧
      report.emission=emission ∧ report.home=home ∧ report.layout=layout ∧ report.payload=payload ∧
      HEq report.seed seed ∧ report.launch.native=launch.native ∧
      OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
      (∀ i,report.launch.native.logicalAt (index i)=want i) ∧
      Nonempty (SavedSparsePlacement originalDirectory report.launch.native.logicalAt)} := by
  subst copies
  subst parameters
  let report : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J :=
    ⟨fit,cells,emission,data,patch,row,declaration,label,recv,incoming,layout,home,payload,external,supply,privateWidth,
      digits,cursor,seed,launch,issued,same,banked,emitted⟩
  refine ⟨report,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,HEq.rfl,rfl,owned,atCell,⟨⟨?_⟩⟩⟩
  exact SparseEmission.NativeInputAt.savedPlacement a.id U p emission patch row launch shape

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
