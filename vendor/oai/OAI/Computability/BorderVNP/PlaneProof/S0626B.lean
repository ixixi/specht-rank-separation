module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0614
public import OAI.Computability.BorderVNP.PlaneProof.S0550
public import OAI.Computability.BorderVNP.PlaneProof.S0512B
public import OAI.Computability.BorderVNP.PlaneProof.S0614B
public import OAI.Computability.BorderVNP.PlaneProof.S0568
public import OAI.Computability.BorderVNP.PlaneProof.S0527B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedIssuedSource

/-! # A retained original sparse input on the issued source's true report ordinal -/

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



/-- Read a reached native publication at every source row of this frozen history.
The real placement and argument field may differ across scans and report proposals.
All original bundle and port coordinates come from the selected W. This is a
predicate on the physical emission, before a native continuation is chosen. -/
theorem issuedSparseSource (v : Routed (b:=cube.b) (s:=cube.width) (B).owners) (u : Fin (R+1))
    (pin : Ports (fun _ : FreeBlock R tiles => seedBlock)) (owners : Fin (B).siteRows → ℕ)
    (src : ∀ t,ReportAssignments ((received v).cells t))
    {Origin : Type} (placed : ℕ → CellPacket.Placed Origin) (extra : ℕ → List CellSparse.Record)
    (field : ℕ → SparseExterior.Field) {q₀ : ReportCursor} {banks : CellBanks.Layout}
    (allocation : ReportAllocation (task).before (task).after banks (charts u) ((received v).cells u) q₀)
    (supp : extra=seedExtras ((received v).cells u) q₀)
    (shape : ∀ c : Fin cells, (placed c.val).directory =
      FinalCell.directory owners net keyN (B).siteID (B).edgeID (B).portID progs c.val
        (countFields (FinalCell.countBase net keyN progs c.val) (charts u).gadgets (charts u).countWidth) ∧
      (placed c.val).privateWires=FinalCell.privateBits net keyN progs c.val) :
    let rr := received v
    let endSignal := pathSupply net (B).cell (B).edgeID (B).portID (B).owners (B).slot pin v
    let native := rr.physicalReportEquiv net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners
      (B).slot pin owners bottom v (fun _ _ => false) rr.cells (fun _ => rfl) src
    (∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      (field c.val).values=List.ofFn (endSignal c)++((src u).val.get (Fin.cast (src u).length.symm i)).bits) →
    ∀ i : Fin (rr.cells u).length, let c := rr.order ⟨u,i⟩
      SparseExterior.logicalCell (placed c.val) (extra c.val) (field c.val)=rr.sourceCall net (B).cell (B).siteID (B).edgeID
        (B).portID (B).programs (B).owners (B).slot pin owners bottom v (fun _ _ => false) native u i := by
  intro rr endSignal native bits i c
  subst extra
  apply rr.sourceCall_of_seen net (B).cell (B).siteID (B).edgeID (B).portID (B).programs (B).owners (B).slot pin
    owners bottom v (fun _ _ => false) native u i (placed c.val) _ (field c.val) (bits i)
  exact plan.signedReport_seen p fit W position code sites edges ports table words good seeds free count pos num hp q
    cube α ξ calibrated lit hd number parameters arenaBase profileBits frame origin v u i owners allocation
    (placed c.val) (field c.val) (shape c)

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPhysicalReachedCells

/-! # Actual reached signed cells from the selected geometric row table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History.Native

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock
open CellSparse CellSparse.Packet CellSparse.Packet.Source SiteWords CellPacket CellPacket.Supplement
open CellPacket.Supplement.Batch TypedTaskBuilder FragmentRows SignedTaskArena DiagonalTallyCellReports DiagonalTallyAllocation

variable {w n p d H description frame ctl offsets : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout}
    {O E : Type} (G : SiteWords.Directory (Fin n) O (a.cube.cells+1)) (ptr : O → E)
    (base : ℕ → ℕ) (slot : O → ℕ) (fs : O → List Factor)
set_option quotPrecheck false
local notation "top" => descriptorBank (ctl+37) p
local notation "pubRoom" => a.cube.cells+1+G.words.length+(a.cube.cells+1)≤2^p
local notation "descRoom" => a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length+(a.cube.cells+1)≤2^d

variable {team live ports : ℕ} {source : ℕ → ℕ}
local notation "R" => a.controlRows team frame offsets ctl live ports

variable {pub : Arg → Word w} {m : Memory w} {s : RoutingISA.Bank w} {mac : TeamOpcode.Macros w 8}
    {banks : CellBanks.Layout} {rl : ReportLayout} {reports : List (ReportCell rl)} {q : ReportCursor}

open BorderVNP.RoutingISA.SparseExterior

set_option maxHeartbeats 1400000 in
/-- Construct the sparse patch on the precise task image supplied by the native
builder. The verified placement, original bodies, actual record stream and the
scheduled private quota then describe the same compact row in both directions
of the signed report correspondence. -/
theorem Published.signed_reached_cells {args : E → ℕ} (out : Published G p d (ctl+37) H ptr args base)
    (addresses : ∀ i, args (ptr i)=slot i) (alloc : ReportAllocation a.before a.after banks rl reports q)
    (seed : PreparedReportInput pub m reports q description) (r : Returns prepareCellReports pub mac s m)
    {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells} (e : SparseEmission a f r.val.2.2 fit cells)
    (place : a.SparsePlacement frame ctl) (gp : SparseGeometry a f offsets ctl)
    (fromControls : ∀ z, ctl+37≤z → z<a.cube.header.header → readings m z=base z)
    (physical : banks.bankStart=a.cube.cellBank) (frameEq : rl.frame=frame)
    (sorted : (R).sorted=top) (padded : (R).padded=2^d)
    (stops : (R).stops=a.cube.cells+1+(Schema.coords (G.referenceRows ptr).length).length)
    (tableRoom : top+2*(2^d)≤a.cube.header.header)
    (ranks : ∀ i : Fin (2^d), base (top+(2^d+i.val))<2^d)
    (controls : (R).Room w) (image : readings m=(R).published source) (fitBefore : a.before.limit<2^w)
    (order : (R).before (readings e.output) (R).cells=reports.length)
    (ordinal : ∀ j : Fin reports.length, reports[j].number=globalCell (R).toLayout (readings e.output) j.val)
    (numeric : ∀ u, a.cube.cellBank≤ slot u ∧ slot u+description≤a.cube.stop)
    (body : ∀ u, H+(boxBody (fs u)).length≤description) (widths : ∀ u, (boxBody (fs u)).length<2^H)
    (reportsAt : ∀ c : Fin a.cube.cells, ∃ b, G.reports c.castSucc=countFields b a.before.bound.gadgets a.before.bound.countWidth)
    (bodiesAt : ∀ c : Fin a.cube.cells, (R).owner (readings e.output) c.val=(R).team →
      ∀ u, Sum.inr u∈G.cellBoxes c.castSucc →
      Delivered (description:=description) (readings r.val.2.2) (slot u) H (fs u))
    {length : ℕ} (hn : 1≤length) (hw : 0<w) (hW : w≤length)
    (scratch : SignedTaskArena.scratchWindow length≤a.p.scratchStride)
    (burst : SignedTaskArena.burstWindow length≤a.p.burstStride)
    (rank : ∀ c c' : Fin a.cube.cells, c<c' →
      readings e.output ((R).sorted+(R).padded+((R).stops+c.val)) < readings e.output ((R).sorted+(R).padded+c'.val)) :
    ∃ hf : pubRoom, ∃ hs : descRoom,
    let raw := readings e.output
    let pl := signedPlaces (ctl:=ctl) (H:=H) G ptr base slot fs (R) raw hf hs
    let p := Terminal.placeAt pl
    let geometry := fun c => (p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length
    let extra := seedExtras reports q
    TypedBatch.SourceShape pl G ∧
    ∀ (next : Memory w), readings next=(R).toLayout.published raw → (R).toLayout.Room raw w →
      ∃ patch : SparsePatch (w:=w) O (R) raw, patch.built=next ∧ patch.placed=p ∧
        patch.geometry=geometry ∧ patch.extra=extra ∧
      ∀ (data : ℕ → ℕ → Bool) (rows : (i : Fin ((R).before raw (R).cells)) → SparseCell a f r.val.2.2 data i.val),
      (∀ i, (rows i).number.val=globalCell (R).toLayout raw i.val) →
      let field := fun c => (SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
        (live:=live) (ports:=ports) e rows c).field
      (∀ c < (R).cells, (R).owner raw c=(R).team →
        let logical := SparseExterior.logicalCell (p c) (extra c) (field c)
        (CompactFrame.pack w (Packet.input logical.directory logical.privateWires (field c).bytes)).length≤TeamScales.width length (1/2) ∧
        logical.directory.ProfileWidths ∧ SparseExterior.clock w logical.directory logical.privateWires (field c)≤length^25) →
      ReachedReportCells (n:=length) e patch rows description := by
  obtain ⟨hf,hs,shape,span,pubEnd,orig,supp,merged⟩ := out.signed_merge_table G ptr base slot fs addresses alloc seed r e
    place gp fromControls physical frameEq sorted padded stops tableRoom ranks controls image fitBefore order ordinal
    numeric body widths reportsAt bodiesAt
  refine ⟨hf,hs,?_⟩
  intro raw pl p geometry extra
  refine ⟨shape,?_⟩
  intro next built taskRoom
  let patch : SparsePatch (w:=w) O (R) raw := ⟨next,p,geometry,extra,taskRoom,built,span⟩
  refine ⟨patch,rfl,rfl,rfl,rfl,?_⟩
  intro data rows rowOrder field paid
  let os := SparseEmission.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl)
    (live:=live) (ports:=ports) e rows
  have budget := produced_call_windows a (R) raw patch.placed patch.geometry patch.extra os hn hw hW scratch burst
    (fun c hc owned => (paid c hc owned).1)
  exact ⟨rowOrder,rank,pubEnd,fun _ _ => rfl,orig,supp,merged patch rfl rfl rfl,budget,paid⟩

end CellPacketGeometry.History.Native

end BorderVNP
end Computability
end OAI

end
