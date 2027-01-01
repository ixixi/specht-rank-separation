module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0565B
public import OAI.Computability.BorderVNP.PlaneProof.S0556B
public import OAI.Computability.BorderVNP.PlaneProof.S0463B
public import OAI.Computability.BorderVNP.PlaneProof.S0564B
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0570
public import OAI.Computability.BorderVNP.PlaneProof.S0570B
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0568B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedReportIntervals

/-! # Physical descriptor intervals and complete word bounds of the frozen source -/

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

open DiagonalTallyCellReports ReportDirectory
open BorderVNP.Cube.Physical.NativeAssignments
open CellMacro.Generator

/-- The selected task's typed original descriptor interval and the private-word
bound for every one of this team's true report candidates. The available bank
capacity can be supplied in the owner-quantified form of the joint calibration. -/
theorem signedReportIntervals (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    {J : Type} [Fintype J] (ix : J ↪ (net).Site) (boxes : J → Packing.BottomReports.Bundle) (ids : Fin cells → List J)
    (owner : Fin (B).siteRows → ℕ) {privateMax exteriorMax z high boundTable boundRows digits w : ℕ}
    (bound : ReceivedBounds (received v) net (B).cell (B).siteID owner (B).programs ix boxes ids
       privateMax exteriorMax z high boundTable boundRows digits)
    (hr : 1≤r) (hm : privateMax ≤ TeamScales.width (k+1) (1/5)) (he : exteriorMax ≤ TeamScales.width (k+1) (1/4))
    (word : 60*logWidth r (k+1) ≤ w) (reportGap : parameters.privateGap=(k+1)^2)
    (capacity : ℕ) (supplyLimit : ∀ c : Fin cells,suppliedSize net (B).cell c≤capacity)
    (storage : ∀ (f : Fin (deliveries).entries → Fin cells) (c : Fin cells) (g x : ℕ), g≤(k+1)^2 → x≤capacity →
      x+g+(∑ j, if f j=c then (deliveries).description else 0)≤3*(r*(k+1))^2+1) :
    SiteIntervals ((received v).cells u) (deliveries).description (arena).cellStride ∧
      ∀ c∈(received v).cells u, c.privateWires+c.supplied+c.tailWidth<2^w := by
  let rr := received v
  have wordAt (i : Fin (rr.cells u).length) :
      ((rr.cells u).get i).tailWidth ≤ parameters.privateGap ∧
      ((rr.cells u).get i).privateWires+((rr.cells u).get i).supplied+((rr.cells u).get i).tailWidth<2^w := by
    have sizes := plan.signedReceivedRows_widths p fit W position code sites edges ports table words good seeds free
      count pos num hp q cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i
    rw [reportGap]
    exact bound.reportGap_word rr net (B).cell (B).siteID owner (B).programs ix boxes ids u i (Nat.succ_pos _) hr
      hm he word sizes.1 sizes.2
  have tail (c : ReportCell (charts u)) (h : c∈rr.cells u) : c.tailWidth≤parameters.privateGap := by
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
    exact (wordAt i).1
  constructor
  · apply source_description_intervals net (B).cell edge port deliveries original live parameters.privateGap (arena).cellBank
      (arena).cellStride (charts u) bundle (fun v => ((B).programs v).program) u.val
      (routedOwnerWord arena (B).owners (packed).label v) wire (fun _ _ _ => false) (fun _ => rfl) _ tail
    intro c
    have room := storage (fun _ => c) c parameters.privateGap (suppliedSize net (B).cell c) reportGap.le (supplyLimit c)
    change suppliedSize net (B).cell c+parameters.privateGap+(deliveries).entries*(deliveries).description ≤ 3*(r*(k+1))^2+1
    refine le_trans (Nat.add_le_add_left ?_ _) room
    apply le_of_eq
    calc
      _ = ∑ _j : Fin (deliveries).entries, (deliveries).description := by simp
      _ = _ := Finset.sum_congr rfl (fun _ _ => (ite_eq_left rfl).symm)
  · intro c hc
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hc
    exact (wordAt i).2

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedSparseProposalFields

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Sparse rows of an actual routed proposal before the argument computation -/

namespace Diagonal.ExternalSew

open VPVNP BurstRAM Crossing Packing Packing.CellAddresses Packing.CellAddressPhysical
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FragmentRows TypedTaskBuilder SignedTaskArena
open BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyAllocation DiagonalTallyCellReports ReportDirectory
open CompactMachine SparseExterior CellMacro.Generator CellSparse
open scoped Classical
set_option maxHeartbeats 1400000
set_option maxRecDepth 7200

variable {D R r literalW link V g edges entries desc pred w J : ℕ}
    (a : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin a.cube.cells) (edgeID : N.Edge ↪ Fin edges)
    (owners : (Cube.Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (slot : LiveBit N cell ↪ Slot a.cube.n a.cube.header.d a.cube.header.blocks (a.cube.h*a.cube.b))
    (labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bundle : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (pp lp : ℕ → ℕ × ℕ)

local notation3 (prettyPrint := false) "portEmbedding" =>
  (finProdFinEquiv.toEmbedding : FreeBlock R V ↪ Fin ((R+1)*V))
local notation3 (prettyPrint := false) "received" =>
  routedReceivedRows a.cube owners labels charts home bundle supply wire
local notation3 (prettyPrint := false) "fragmentOf(" p ", " r ")" =>
  FragmentRows.Layout.fromFrame (readings p 0) (readings (r).val.2.2)
local notation3 (prettyPrint := false) "controlScan(" u ", " p ", " o ", " c ", " l ", " n ")" =>
  a.controlRows (u).val (readings p 0) o c l n
local notation3 (prettyPrint := false) "endDataAt(" g ", " room ", " bits ", " v ")" =>
  Fragments.endData N cell edgeID portEmbedding (fillFree g room bits (fun _ => false))
    (routedEnds N cell owners slot v)

/-- The selected signed source fields are determined by the physical report and fragment emission alone.
The paid bound can use the ordering of the actual spans already returned by the raw publication. -/
theorem routedSparseFieldsBeforeArguments (place : LivePlacement N cell edgeID portEmbedding lp)
    (privateAfter : ∀ (out : ℕ → ℕ) (supplied : ℕ),
       (∀ c : Fin a.cube.cells,out (supplied+c.val)=suppliedSize N cell c) →
       ∀ j : Fin entries,out (supplied+(pp j.val).1)≤(pp j.val).2)
    (widthEq : ∀ c : Fin a.cube.cells, supply c.val=suppliedSize N cell c)
    (v : Routed (b:=a.cube.b) (s:=a.cube.s) owners) (u : Fin (R+1))
    (src : ∀ t, ReportAssignments (((received v)).cells t))
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {bank : RoutingISA.Bank w} {initial : Memory w}
    {banks : CellBanks.Layout} {cursor : ReportCursor}
    (report : Evaluator.Returns prepareCellReports pub mac bank initial)
    {ctl offsets liveBase portCount : ℕ}
    (hg : 0<g) (freeRoom : r*(2*literalW+R*link)≤V*g) (input : FreePort R r literalW → Bool)
    (seed : PreparedReportInput (l:=charts u) pub initial (((received v)).cells u) cursor ((freeDirectory R r literalW link
      V g entries desc)).description)
    (allocation : ReportAllocation a.before a.after banks (charts u) ((received v).cells u) cursor)
    (headers : CellPacket.WordsAt (readings initial) (charts u).headers (((received v).cells u).flatMap
      ReportCell.headerWords))
    (choice : (assignedReportReturnEquiv (w:=w) (l:=charts u) (cs:=(((received v)).cells u)) (q:=cursor)
      (description:=((freeDirectory R r literalW link V g entries desc)).description) (pub:=pub) (m:=initial) seed mac
        bank).symm report=src u)
    (fits : (fragmentOf(pub,report)).Fits w (readings report.val.2.2)) (cellsAt :
      a.fragments.cells=(fragmentOf(pub,report)).cells)
    (emission : SparseEmission a (fragmentOf(pub,report)) report.val.2.2 fits cellsAt)
    (ownerAfter : ∀ c : Fin a.cube.cells, (controlScan(u,pub,offsets,ctl,liveBase,portCount)).owner (readings
      emission.output) c.val=(((fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b
      a.cube.s v.1)))) c).val)
    (bankStart : banks.bankStart=(a.cube).cellBank) (stride : banks.stride=(a.cube).cellStride)
    (wiring : Fragments.CableRows N cell edgeID portEmbedding (fragmentOf(pub,report)).host (readings report.val.2.2))
    (counts : ∀ c : Fin a.cube.cells, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+c.val)=suppliedSize N
      cell c)
    (bases : ∀ c : Fin a.cube.cells, (readings report.val.2.2)
      ((fragmentOf(pub,report)).host.cells+2*c.val+1)=(a.cube).cellBank+c.val*(a.cube).cellStride)
    (memories : Fin (R+1) → Memory w) (atTeam : memories u=report.val.2.2)
    (source : Fragments.SourceWords N cell edgeID portEmbedding hg freeRoom lp (a.cube).cellBank (a.cube).cellStride
      input (routedEnds N cell owners slot v) (fun c => readings (memories (((fun c : Fin a.cube.cells => owners v.1 (labels
        c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c))))
    {rawBase : ℕ} {placed : Memory w} {written : ℕ → ℕ} {I : Type*} [Fintype I]
    {host : I → Fin a.cube.cells} {index : I ↪ ℕ} {width : I → ℕ} {pinRegion : RoutingISA.Pins.Layout}
    (slotted : Evaluator.SlottedWriter a.cube (freeDirectory R r literalW link V g entries desc) pp lp pinRegion pub placed
      rawBase host index width)
    (retained : ReportWords a (readings pub 0) (readings (Directory.ISA.publish placed (readings pub 0) rawBase
      (((freeDirectory R r literalW link V g entries desc)).directory pp lp))) written (readings report.val.2.2) true)
    (arenaFit : (a.cube).stop<2^w)
    (packet : Fin ((received v).cells u).length → CellSparse.Directory) (pw : Fin ((received v).cells u).length → ℕ)
    (wordPos : 0<w) (wordFit : w≤pred+1) (scratch : a.p.scratchStride=SignedTaskArena.scratchWindow (pred+1))
    (pay : (∀ i : Fin ((received v).cells u).length, SparseExterior.Ordered ((readings report.val.2.2)
      ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)) 0
          (Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2)) (endDataAt(hg,freeRoom,input,v))
            ((received v).order ⟨u,i⟩).val)) →
      (∀ i : Fin ((received v).cells u).length, (readings report.val.2.2) ((fragmentOf(pub,report)).supplied+((received
        v).order ⟨u,i⟩).val)=suppliedSize N cell ((received v).order ⟨u,i⟩)) →
      ∀ i, (CompactFrame.pack w (Packet.input (packet i) (pw i) ((⟨((src u).val.get (Fin.cast (src u).length.symm
        (i))).supplied,Fragments.spans ((fragmentOf(pub,report)).stream (readings report.val.2.2))
        (endDataAt(hg,freeRoom,input,v)) ((received v).order ⟨u,i⟩).val,((src u).val.get (Fin.cast (src u).length.symm
        (i))).bits⟩ : SparseExterior.Field)).bytes)).length≤TeamScales.width (pred+1) (1/2)) :
    let emitted := readings emission.output
    ∃ size : (controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
      (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells=((received v).cells u).length,
      ∃ rows : (i : Fin ((controlScan(u,pub,offsets,ctl,liveBase,portCount)).before emitted
        (controlScan(u,pub,offsets,ctl,liveBase,portCount)).cells)) → SparseCell a (fragmentOf(pub,report)) report.val.2.2
        (endDataAt(hg,freeRoom,input,v)) i.val,
        (∀ i,(rows i).number.val=globalCell (controlScan(u,pub,offsets,ctl,liveBase,portCount)).toLayout emitted i.val) ∧
        (∀ i,(rows i).number=((received v).order ⟨u,Fin.cast size i⟩) ∧ (rows i).tail=(((src u).val.get (Fin.cast (src
          u).length.symm (Fin.cast size i)))).bits) ∧
        (∀ i,(readings report.val.2.2) ((fragmentOf(pub,report)).supplied+(rows i).number.val)=supply (rows i).number.val) ∧
        ∀ i : Fin ((received v).cells u).length, let c := ((received v).order ⟨u,i⟩)
          ((emission.globalCells (a:=a) (team:=u.val) (frame:=(readings pub 0)) (offsets:=offsets) (ctl:=ctl)
            («live»:=liveBase)
            (ports:=portCount) rows c.val).field).values=List.ofFn ((pathSupply N cell edgeID portEmbedding owners slot
              (fillFree hg freeRoom input (fun _ => false)) v) c)++(((src u).val.get (Fin.cast (src u).length.symm
              (i)))).bits := by
  intro emitted
  obtain ⟨start,apart,len,wordsFit,ptr,counted,kept⟩ := retained.slottedPublication (a:=a) (freeDirectory R r literalW link
    V g entries desc) pp lp slotted rfl arenaFit
  have after := privateAfter (readings report.val.2.2) (fragmentOf(pub,report)).supplied counts
  let observed := fun c : Fin a.cube.cells => memories (((fun c : Fin a.cube.cells => owners v.1 (labels c
    (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))) c)
  have ord := routed_emitted_ordinals a.cube owners labels charts home bundle supply wire v u
    (controlScan(u,pub,offsets,ctl,liveBase,portCount)) emitted ((received v).cells u)
    ⟨rfl,rfl⟩ rfl rfl ownerAfter
  obtain ⟨roster,eqLen,ordinal⟩ := ord
  have owns (i : Fin ((received v).cells u).length) :
      ((received v).order ⟨u,i⟩).val=(((src u).val.get (Fin.cast (src u).length.symm (i)))).number ∧ observed ((received
        v).order ⟨u,i⟩)=report.val.2.2 ∧
      (readings report.val.2.2) ((fragmentOf(pub,report)).host.cells+2*((received v).order ⟨u,i⟩).val+1)=(((src u).val.get
        (Fin.cast (src u).length.symm (i)))).external ∧ (readings report.val.2.2)
        ((fragmentOf(pub,report)).supplied+((received v).order ⟨u,i⟩).val)=(((src u).val.get (Fin.cast (src u).length.symm
        (i)))).supplied := by
    obtain ⟨number',external',supplied'⟩ := routedProposedCoordinates a.cube owners labels charts home bundle
      supply wire v u (src u) i
    have atOwner : (fun c : Fin a.cube.cells => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s
      v.1))) ((received v).order ⟨u,i⟩)=u := receivedSourceRows_owner charts home bundle
      (fun c => owners v.1 (labels c (BorderVNP.Cube.Physical.chosen a.cube.b a.cube.s v.1)))
      (routedOwnerWord a.cube owners labels v) (routedOwnerWord_at a.cube owners labels v)
      (fun c => a.cube.cellBank+c*a.cube.cellStride) supply wire (fun _ _ _ _ => false) u i
    have key : observed ((received v).order ⟨u,i⟩)=report.val.2.2 := (congrArg memories atOwner).trans atTeam
    have naturalWidth := widthEq ((received v).order ⟨u,i⟩)
    exact ⟨number'.symm,key,(bases _).trans external'.symm,(counts _).trans (naturalWidth.symm.trans supplied'.symm)⟩
  obtain ⟨rows,indices,values⟩ := Fragments.paid_returned_sparse_fields (entries:=entries) («desc»:=desc)
    a N cell edgeID (readings pub 0) rawBase placed observed hg freeRoom pp lp place input (routedEnds N cell owners slot v)
      banks allocation seed headers
    report fits cellsAt emission (src u) choice (fun i => ((received v).order ⟨u,i⟩)) bankStart stride wiring counts after
      bases source start apart len
    wordsFit ptr counted kept packet pw (Nat.succ_pos pred) wordPos wordFit scratch roster ordinal owns
    (fun sorted => pay sorted (fun i => counts ((received v).order ⟨u,i⟩)))
  refine ⟨roster,rows,fun i => (congrArg Fin.val (indices i).1).trans (ordinal i),indices,?_,values⟩
  intro i
  exact (counts _).trans (widthEq (rows i).number).symm

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportOwnerWords

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Owner words of a returned report on the actual frozen writer -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {m : Memory w}
    (V : ReportsThrough pub mac reg m) (a : SignedTaskArena.Layout)
    {R team base offsets ctl live ports bundles bits description : ℕ}
    (owner : Fin bundles → Fin a.cube.cells) (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)} {banks : CellBanks.Layout}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team base offsets ctl live ports bundles bits owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- On this team's actual proposed report, the control pointer still addresses the frozen control vector
and every emitted owner word is the one written by the original native directory program. -/
theorem ReportsThrough.frozenNativeOwners {axis : Fin (a.cube.n+1)} {nativeControl : ℕ}
    {input original written : ℕ → ℕ} {supply : Fin a.cube.cells → ℕ}
    (native : NativeEntry a.cube base nativeControl axis R input original written)
    (who : ℕ → ℕ) (selected : ∀ c : Fin a.cube.cells,
      (a.cube.receivingOwner base axis R input c.val).val=who c.val)
    (frozen : FrozenControlEntry a H base head ctl offsets w supply written (readings m))
    (room : a.OpenRoom base offsets ctl live ports bundles (2^bits) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after banks l cs q) (bankStart : banks.bankStart=a.cube.cellBank)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) :
    readings V.reports.val.2.2 (head+92)=ctl ∧
      ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  have same := frozen.frame
  subst base
  obtain ⟨_,_,image⟩ := native.image
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have low := a.open_table_order
  have primary := room.primary
  have endCtl := room.controlEnd
  have afterFrame := frozen.frameEnd
  have opened := ((OpenSuffix.run _ frozen.ready).sound V.controls.property).2
  have keep (x : ℕ) (inBanks : x<a.cube.cellBank) (n35 : x≠head+35) (n90 : x≠head+90) :
      readings V.reports.val.2.2 x=readings m x := by
    have chart := seed.framePointer
    have saved := ScheduleClock.report_return_before_cells seed alloc V.reports
      (x:=x) (bankStart ▸ inBanks) (chart ▸ n35)
    exact (congrArg Fin.val saved).trans ((congrFun opened x).trans
      (a.open_image_low owner header frozen.placement x inBanks n90))
  have ptr := (keep (head+92) (by omega) (by omega) (by omega)).trans frozen.controlWord
  refine ⟨ptr,fun c => ?_⟩
  let x := a.cube.hostDirectory+2*c.val
  have hc := c.isLt
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have control : (f).control=ctl := ptr
  have emitted := e.original x (by rw [control]; dsimp only [x]; omega)
    (.inl (inside.trans_le (order.1.trans order.2.1)))
  have keepOwner := keep x inside (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  have originalOwner := (image.hostRows c.val hc).1
  rw [Nat.mul_comm c.val 2] at originalOwner
  have table := frozen.retained.tables x (by dsimp only [x]; omega) (by dsimp only [x]; omega)
  exact emitted.trans (keepOwner.trans (table.trans (originalOwner.trans (selected c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalReportDelivery

/-! # Complete received original reports on the actual owned control entry -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM Crossing Packing CellAddresses DiagonalTallyCellReports RoutingISA

/-- All marked words in the routed receiving cell, their physical bank bounds, and the
room for interpreting the header, original factors and native tally sidecar. -/
structure OriginalReportDelivery {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (t : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin C) (hosts : Fin dir.entries → N.Site) (owner : ℕ → Fin teams)
    (issued : Fin teams → Memory w) (report : ReportLayout) (packets : Fin dir.entries → ReportBundle) : Prop where
  cells : C=t.cube.cells
  words : ∀ j, (packets j).delivered report dir.description (readings (issued (owner (cell (hosts j)).val)))
  supplied : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride
  lower : ∀ j, t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+suppliedSize N cell (cell (hosts j)) ≤
    (packets j).header.siteSlot
  upper : ∀ j, (packets j).header.siteSlot+dir.description ≤
    t.cube.cellBank+(cell (hosts j)).val*t.cube.cellStride+t.cube.cellStride
  site : ∀ j, (packets j).SiteRoom report w dir.description

/-- Transport the public enumeration to the cube parameter's definitionally indexed cell
type. This preserves the exact numeric addresses and works with controls indexed by the
allocator even when equality of the two rounded cover counts uses a depth equation. -/
theorem OriginalReportDelivery.onCube {D C w teams : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {t : SignedTaskArena.Layout} {dir : Directory.Layout} {N : Network D P bits} {cell : N.Site → Fin C}
    {hosts : Fin dir.entries → N.Site} {owner : ℕ → Fin teams} {issued : Fin teams → Memory w}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner issued report packets) :
    OriginalReportDelivery t dir N (Fin.cast original.cells ∘ cell) hosts owner issued report packets := by
  have h := original.cells
  subst C
  exact original

open VPVNP Diagonal.Layout RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator CellAddressCircuit CellAddressPhysical RoutingOutputs
open DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r time pins link inner n w : ℕ} {Edge : Type} {G : Wiring R r time pins link inner n Edge}
variable {pin : Fin pins → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {dir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
variable {H : Fin (R+1) → TeamHistory w} {layout : Fin (R+1) → Pins.Layout}
variable {t : SignedTaskArena.Layout}
variable {issuedDir : Packing.Directory.Layout} {issuedPP issuedLP : ℕ → ℕ × ℕ} {start stride : ℕ}
variable {f : ReturnedDelivery G pin ext L issuedDir issuedPP issuedLP owner start stride H layout}
variable {g : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {decl : LengthDeclaration t.cube.n t.cube.header.d}
variable {group : Fin t.cube.header.d → Fin (R+1)} {result : TeamRows.Returns (Fin (R+1)) t.cube w}
variable {owners : (Packet t.cube.n t.cube.header.d t.cube.header.blocks → Selector t.cube.n t.cube.K t.cube.h) →
  Fin t.cube.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → ℕ} {count : ℕ}

/-- The marked-report premise of the actual returned report builder. A visited row's
receiving team is determined by the checked source directory, and the host scatter on
that execution changes only the supplied data before the indicated original report. -/
theorem OriginalReportDelivery.hostImage {D C : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    {N : Network D P bits} {cell : N.Site → Fin C} {hosts : Fin dir.entries → N.Site}
    {report : ReportLayout} {packets : Fin dir.entries → ReportBundle}
    (original : OriginalReportDelivery t dir N cell hosts owner (fun u => (H u).history.val.2.2) report packets)
    (u : Fin (R+1)) (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) t.cube.header.blocks t.cube.K t.cube.h decl group)
    (handoff : OwnedHandoff f g src t.cube decl group template id count result)
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owners}
    (observed : ObservedOwned t.cube decl group result owners (f.receivedRows g group) q)
    {l' : ReportLayout} {rows : List (ReportCell report)} {source : Fin dir.entries → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' (cell ∘ hosts) source u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin C, who c.val=(owner c.val).val)
    {prog : OpenSuffix.Inputs} {frame current control offsets raw gap origin : ℕ}
    {axis : Fin (t.cube.n+1)} {input written : ℕ → ℕ} {profile placed : Memory w}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {sz np levels keyWidth field portsN : ℕ} {σ : Type} [Fintype σ]
    (aux : N.Site → ℕ) (sites : N.Site ↪ Fin sz) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin np)
    (F : Fields sz t.cube.cables np C levels keyWidth field σ) {x : σ → Bool} {live : Fin portsN → Fin np}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w
      (fun c => suppliedSize N cell (Fin.cast original.cells.symm c)) written (readings (result.output u)))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c,(F.cells c).val=c.val)
    (room : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^field)
    (hdr : Header frame origin t.cube.cables C dir.entries (readings profile))
    (image : Image F (sites ∘ hosts) live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables C dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112≤raw) (reserve : raw+7*dir.candidates≤origin) (geoEnd : origin+5*t.cube.cables≤t.cube.header.header) :
    ∀ j, (∃ c ∈ rows, (cell (hosts j)).val=c.number) →
      (packets j).delivered report dir.description (OpenSuffix.hostImage frame (readings (result.output u))) ∧
      (packets j).SiteRoom report w dir.description := by
  have equality := original.cells
  subst C
  have begins j : t.cube.cellBank ≤ (packets j).header.siteSlot := by have bound := original.lower j; omega
  have ends j : (packets j).header.siteSlot+dir.description ≤ t.cube.stop := by
    have bound := original.upper j
    have top := Nat.mul_le_mul_right t.cube.cellStride (cell (hosts j)).isLt
    rw [Nat.succ_mul] at top
    change _ ≤ t.cube.cellBank+t.cube.cells*t.cube.cellStride
    omega
  have held := writer.owned_report_deliveries symbols handoff observed u dir.description (cell ∘ hosts) packets
    same ownerAt begins ends original.words
  intro j visited
  refine ⟨?_,original.site j⟩
  exact controlEntry.published_bundle_at entry N cell aux sites edges ports F rep ids room original.supplied hdr image
    placement first reserve geoEnd report (packets j) (cell (hosts j)) (original.lower j) (original.upper j) (held j visited)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
