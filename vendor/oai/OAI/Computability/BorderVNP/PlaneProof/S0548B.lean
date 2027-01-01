module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0541B
public import OAI.Computability.BorderVNP.PlaneProof.S0526
public import OAI.Computability.BorderVNP.PlaneProof.S0527B
public import OAI.Computability.BorderVNP.PlaneProof.S0541
public import OAI.Computability.BorderVNP.PlaneProof.S0538B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalAssignedEmissionFields

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Original sparse cell values and their report ordinals -/

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM DiagonalTallyCellReports Cube.Physical.NativeAssignments Evaluator TypedTaskBuilder

variable {w T : ℕ} {a : SignedTaskArena.Layout} {f : Layout} {m : Memory w}
    {fit : f.Fits w (readings m)} {cc : a.fragments.cells=f.cells} (e : SparseEmission a f m fit cc)
    {charts : Fin T → ReportLayout} (R : ReceivedRows charts a.cube.cells) (u : Fin T)
    (payload : ReportAssignments (R.cells u)) (frame offsets ctl live ports : ℕ)
    (data : ℕ → ℕ → Bool) (width : ℕ → ℕ) (inputs : Fin a.cube.cells → List Bool)
local notation3 (prettyPrint := false) "scan" => a.controlRows u.val frame offsets ctl live ports
local notation3 (prettyPrint := false) "out" => readings e.output
local notation3 (prettyPrint := false) "number" => (scan).before out (scan).cells
local notation3 (prettyPrint := false) "globals" r => e.globalCells (a:=a) (team:=u.val) (frame:=frame)
  (offsets:=offsets) (ctl:=ctl) («live»:=live) (ports:=ports) r

/-- Every physical compact cell refers to the right original row, beginning with its true
incoming bits and continuing with its chronological count and use choices. -/
def SparseEmission.AssignedFields : Prop :=
  ∃ size : number=(R.cells u).length, ∃ rows : (i : Fin number) → SparseCell a f m data i.val,
    (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
    (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
      (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
    (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
    ∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
      (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits

variable {e R u payload frame offsets ctl live ports data width inputs}

/-- Expose the data of the emitted report and its original row number from the same witnesses. -/
theorem SparseEmission.AssignedFields.withOrdinals
    (h : e.AssignedFields R u payload frame offsets ctl live ports data width inputs) :
    ∃ size : number=(R.cells u).length, ∃ bytes : ℕ → ℕ → Bool,
      ∃ rows : (i : Fin number) → SparseCell a f m bytes i.val,
      (∀ j, (rows j).number.val=globalCell (scan).toLayout out j.val) ∧
      (∀ j, (rows j).number=R.order ⟨u,Fin.cast size j⟩ ∧
        (rows j).tail=(payload.val.get (Fin.cast payload.length.symm (Fin.cast size j))).bits) ∧
      (∀ j, (readings m) (f.supplied+(rows j).number.val)=width (rows j).number.val) ∧
      (∀ i : Fin (R.cells u).length, let c := R.order ⟨u,i⟩
        (((globals rows) c.val).field).values=inputs c++(payload.val.get (Fin.cast payload.length.symm i)).bits) ∧
      ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=globalCell (scan).toLayout out i.val := by
  obtain ⟨size,rows,ord,ids,wires,field⟩ := h
  exact ⟨size,data,rows,ord,ids,wires,field,R.emittedNumber u size (fun j => (rows j).number)
    (globalCell (scan).toLayout out) ord (fun j => (ids j).1)⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedCanonicalHost

/-! # The occupied placement keys and canonical writer on a returned calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator TeamContraction ProcessorSlots
open Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank LocalRow BorderVNP.Cube Cube.Physical Cube.MeanChoice Cube.LabelIndex
open Packing.RoutingOutputs.NativeDemands
open scoped Classical

open CellMacro.Generator RoutingISA.CompactMachine PackedHistoryCircuit

variable {D p w d g : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (task : SignedTaskArena.Layout) (dir : Directory.Layout) (N : Network D P bits)
    (cell : N.Site → Fin task.cube.cells) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (origin gap : ℕ)
    (f : BroadcastFrame) (hdr : List Bool) (fields : Pins.ProcessorFields (a.operands u slot packet).layout)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (v : Fin g → Bool)
    (postPin : Bank w) (pinMem : Memory w) (preRegs : Bank w) (prePlace : Memory w) (usedPin profCost : ℕ)

local notation "loc" => privateLayout a.frame origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation "tabs" => bases origin task.cube.cables task.cube.cells dir.entries
set_option maxHeartbeats 1450000

local notation3 (prettyPrint := false) "canonP" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "canonL" => NativeDemands.livePair N cell edgeID portID dir original live gap

/-- The actual pin geometry and the chosen epoch/directory returns give the
semantic placement keys, the native writer using those keys, and the precise
published memory. Only occupied keys are compared. -/
theorem PublishedPin.canonicalSlottedReturn
    (pin : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f hdr fields pub mac
      v postPin pinMem preRegs prePlace usedPin profCost)
    (epoch : Returns epochPlacement pub mac postPin pinMem)
    (published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2)
    {ns cb lb wb : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ) (ids : N.Site ↪ Fin ns)
    (geom : Fields ns task.cube.cables p task.cube.cells cb lb wb σ) (x : σ → Bool)
    (rep : Packing.CellAddressPhysical.Represents N cell aux ids edgeID portID geom x) (cells : ∀ c,(geom.cells c).val=c.val)
    (width : ∀ j,bits (live j)=dir.block)
    (small : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^wb)
    (image : Image geom (ids ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings prePlace))
    (bounds : dir.DestinationBounds) :
    let mid := epoch.val.2.2
    let old := Directory.ISA.placement (readings mid) (loc).raw
    let resident := Directory.ISA.placement (readings mid) (tabs).livePairs
    (∀ j,dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j) ∧
      published.val.2.2=Directory.ISA.publish mid a.frame a.next (dir.directory canonP canonL) ∧
      Nonempty (SlottedWriter task.cube dir canonP canonL (a.operands u slot packet).layout pub mid a.next
        (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells))
          (cell ∘ original))
        (numbered (reserveID (C:=task.cube.cells) (suppliedID N cell edgeID portID)))
        (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)) (fun _ => dir.description))) := by
  intro mid old resident
  obtain ⟨actual,fit,placed,⟨writer⟩⟩ := PublishedPin.actual_slotted task dir N cell edgeID portID original live a u slot
    packet origin gap f hdr fields pub mac v postPin pinMem preRegs prePlace usedPin profCost pin epoch published
  have keys := NativeDemands.returned_key_placements N cell edgeID portID dir original live gap width aux ids geom x
    rep cells small a.frame origin (readings prePlace) (readings mid) image placed fit
  have same (j : dir.DestinationKey) : dir.keyPlacement old resident j=dir.keyPlacement canonP canonL j := (keys j).symm
  exact ⟨same,actual.trans (congrArg (Directory.ISA.publish mid a.frame a.next)
    (dir.directory_congr_keys old resident canonP canonL bounds same)),⟨writer.withKeyPlacements same⟩⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedLocatedBundleAddresses

/-! # Address the two original-bundle arrays in a located signed table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork TerminalCells GridHosts
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.LiveWords CellSparse.Packet
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator GeometryAdvice GeometryFrameEncoding GeometryAdviceRate
open RoutingISA.Transmission TeamContraction.ProcessorSlots
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {e : PaidIdentity F D m}
    {S : SiteSchedule e} {n r d T copies head Q : ℕ} (plan : SeedPlan S n r d T copies head Q)
    {R time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring R r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {g : ℕ} {len : Fin n} {state : Fin g} (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (cube : FixedCube K) {extra E degree qa aa bb jj : ℕ} {scale : EpochScales S (cube.pred+1) extra}
    (b : JointSchedule.{0} scale (E+1) degree qa aa bb jj) (initial : StartupArena) (l size A : ℕ)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "J" => (fan S)^T*tiles
local notation "live" => (R+1)*tiles
local notation "short" => 60*logWidth r n
local notation "w" => b.physical.word n
local notation "cells" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T)
local notation3 (prettyPrint := false) "sh" => boundaryShape S (d+1) T
local notation3 (prettyPrint := false) "cables" => (sh).edges+4*(R+1)*tiles
local notation "desc" => seedDescriptionWidth n r axes d (head*logWidth r n)
  (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
local notation3 (prettyPrint := false) "dir" => freeDirectory R r (G.program.length+time) link tiles
  (GridHosts.inputBlockWidth r n axes d) J desc
local notation "profileCap" => profileReserve r n
local notation "ceiling" => geometryGateCeiling (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) r n
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
local notation3 (prettyPrint := false) "epochFmt" => ProgramSchemas.epoch S (d+1) short fmt T
local notation3 (prettyPrint := false) "prep" => (epochFmt).schema.append (Sewn.schema (2*(sh).edges+6*(R+1)*tiles) short)
local notation3 (prettyPrint := false) "lastTape" => FinalTies.tieSchema cables live w

variable (count : (fan S)^T*copies=R+1)
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (inputs : SignedPacketInputBounds S (d+1) T (CoverScale.sites (Cube D) (EnrichedOuter.depth S (d+1) T))
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n) (b.physical.word n) (logWidth r n) E A
      (Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width))
      (Boundary.seedFormat G order position copies)
      {freeDirectory R r (G.program.length+time) link (GridHosts.tileCount (Fintype.card (Cube D)) d)
        (GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d) ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d)
        (seedDescriptionWidth n r (Fintype.card (Cube D)) d (head*logWidth r n)
        (BottomGridBank.bodyBudget (seedBoxCapacity n r (Fintype.card (Cube D)) d
          (Fintype.card (Direction (Fintype.card (Cube D))))))) with
        sites := GridHosts.tileCount (Fintype.card (Cube D)) d, entries := (fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d}
      rfl (fun z : e.Entry => cube.scalarNumber e (.inl z)))


local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

set_option maxHeartbeats 8500000 in
/-- The dense signed packet starts at the true output destination. Both
original-bundle banks immediately follow it in the task's own directory,
with one full marked row for each padded sorter slot. -/
theorem locatedFrozenEmission_bundle_columns {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    let z := emission late
    let ordinary := signedGridOutputCount cables cells J live 37 z.packetWords
    let depth := BottomReports.BundleSort.markedDepth cells J
    z.outputs=ordinary+(2^depth+2^depth) ∧ z.directories.bundlePayload=z.destination+ordinary ∧
      z.directories.bundleInverse=z.destination+ordinary+2^depth := by
  intro z ordinary depth
  obtain ⟨vf,cf,extend,hs,hf,sitesFit,sw,pad,core,indexBits,full,dirs,_⟩ :=
    locatedFrozenEmission_operands G order position W cube b initial l size A count hg shortLink sitePos inputs late
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  have room := (frozenPacketDirectories_locations tpl z.destination cables J live depth).2.2.2
  change z.packetWords=Total tpl.publicDepth tpl.chunkDepth at core
  change z.directories=frozenPacketDirectories tpl z.destination cables J live depth at dirs
  dsimp only [ordinary]
  rw [core,dirs]
  exact ⟨full,room.1,room.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
