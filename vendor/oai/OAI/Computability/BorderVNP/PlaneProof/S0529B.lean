module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0523
public import OAI.Computability.BorderVNP.PlaneProof.S0507B
public import OAI.Computability.BorderVNP.PlaneProof.S0524
public import OAI.Computability.BorderVNP.PlaneProof.S0518B
public import OAI.Computability.BorderVNP.PlaneProof.S0512

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedLocatedFrozenEmission

/-! # The actual signed emitter and addresses of the located public gate table -/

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

/-- The native source of the measured static table, including the two original
bundle banks and the physical task that supplies the 37 control words. -/
structure LocatedFrozenEmission (reserve word : ℕ) (state : Type) [Fintype state] where
  /-- Number of words in the emitted cell-packet payload. -/
  packetWords : ℕ
  /-- Number of index bits used by each stable sort bank. -/
  indexBits : ℕ
  /-- Total output arity of the augmented emitter. -/
  outputs : ℕ
  /-- First destination of the native result. -/
  destination : ℕ
  /-- Physical pointers to the marker and payload arrays. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- The signed receiver and its controls for the specified output addresses. -/
  task : SignedTaskArena.Layout
  /-- The terminal Boolean program whose bits form the emitted words. -/
  emitter : Frame ((Unit ⊕ Fin reserve) ⊕ state) (Fin outputs × Fin word)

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

/-- Form the complete packet source on the chosen static tape. The late literal is
an explicit argument so its program can be identified with the original tape. -/
noncomputable def locatedFrozenEmission {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) :
    LocatedFrozenEmission profileCap w (ProgramSchemas.outerPins S (d+1) short fmt T) := by
  classical
  let shape := inputs sitePos
  dsimp only at shape
  rw [←Nat.mul_assoc 6 (R+1) tiles,←Nat.mul_assoc 4 (R+1) tiles] at shape
  let hs := shape.2.2.2.2.choose
  let hf := shape.2.2.2.2.choose_spec.choose
  let dims := shape.2.2.2.2.choose_spec.choose_spec
  let room := shape.2.1
  let boxes := scheduledBoxes (dir) rfl (num) sitePos
  let tpl := template (prep) (lastTape) boxes hs hf
    (FinalReports.Spare.priv (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
    (FinalReports.Spare.reports (C:=cells) (g:=hooks) (digits:=w) (E:=Fin J))
  let marked := BottomReports.BundleSort.markedDepth cells J
  let o := signedGridOutputCount cables cells J live 37 (Total tpl.publicDepth tpl.chunkDepth)+(2^marked+2^marked)
  let origin := Allocation.dest (initial.next+7*(dir).candidates) profileCap ceiling o w
  let dirs := frozenPacketDirectories tpl origin cables J live marked
  let task := b.frozenSignedTask cube n l size head initial (dir) profileCap ceiling o w dirs
  let ctrl : Fin 37 → Fin (2^w) := fun i => Fin.ofNat _ (task.controls i.val)
  let banks := task.cube.cellWriter initial.frame (RoutingOutputs.controlsBase origin cables cells J live) 0
  let owners := Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1))
  let emit := frozenPacketWithBundles (reserve:=profileCap) S G order position Unit late count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks marked (W.frozenBundleShapes position ((fan S)^T) copies)
  exact ⟨Total tpl.publicDepth tpl.chunkDepth,marked,o,origin,dirs,task,emit⟩

local notation3 (prettyPrint := false) "emission" late => locatedFrozenEmission G order position W cube b initial l size A
  count hg shortLink sitePos inputs late

/-- Late source and target gates coincide on arbitrary literal and interior data
for the same template program, including both sorted banks. -/
theorem locatedFrozenEmission_program {latePins lateInner : ℕ} {Late : Type}
    (late : Wiring R r time latePins link lateInner n Late) (same : late.program=G.program) :
    (emission late).emitter=(emission G).emitter := by
  unfold locatedFrozenEmission
  dsimp only
  apply frozenPacketWithBundles_congr_program
  exact same

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenFinishReceipt

/-! # Reading the actual signed finish on supported paths -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PositiveTeam

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots JointHeader.PositiveFields

variable {axes b h K s n w : ℕ} {id : TableEntry axes b h K s → ℕ} {gen : Fragment IO}
    (S : PositiveTeam id gen n w) (prep : S.Prefix) (ok : S.tallyReturns prep)
    (l : SignedTaskArena.Layout) (A : StartupArena)
    {T dim width : ℕ} {team : Fin T} {rows : Fin T → Fin dim → ℕ} {xs : List (List Bool)}
local notation "mac" => install gen n S.routines
local notation3 (prettyPrint := false) "before" => prep.2.val.2.2
local notation3 (prettyPrint := false) "regs" => cellBank S.pub mac prep.2.val.2.1 before

/-- On any locally successful suffix, the selected operands and aligned
allocation suffice to preserve the physical reader bank. The transmitted
subtotal bits may be arbitrary at every other team. -/
theorem readerKeptOfReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    {entries pins : ℕ} (frame : (S.pub 0).val=A.frame) (packet : entries*w ≤ A.copied)
    (index : pins ≤ A.count) (placement : A.next ≤ l.cube.header.header)
    (kept : ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 before) :
    ReaderKept A entries pins S.memory (S.pins prep.1).val.2.2 (S.finish prep ok).val.2.2 := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  exact ReaderKept.after_finish A entries pins l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    S.memory (S.pins prep.1).val.2.2 before receipt.selected receipt.earlier receipt.operands xs
    receipt.prepare selected alloc (S.finish prep ok).property frame packet index placement room kept

/-- The final branch instruction consults the same team number as the
checked private-call directory. Other teams require no pin or reader
certificate for this test. -/
theorem teamOfFinishReceipt (receipt : FinishInput team rows width S.pub mac regs before xs)
    (post : receipt.post=l.after)
    (selected : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=before k)
    (frame : (S.pub 0).val=A.frame) (placement : A.next ≤ l.cube.header.header)
    (teamAt : (CellDispatch.Frame.ofMemory S.pub before).team=team.val) :
    ((S.finish prep ok).val.2.2 (S.pub 0).val).val=team.val := by
  have alloc := receipt.allocation
  have room := receipt.capacity
  rw [post] at alloc room
  have reflKeep : ReaderKept A 0 0 before before before := ⟨fun _ _ => rfl,fun _ _ => rfl,
    fun _ _ => rfl,fun _ _ => rfl⟩
  have keep := ReaderKept.after_finish A 0 0 l receipt.raw dim T team.val width S.pub mac regs receipt.bank
    before before before receipt.selected receipt.earlier receipt.operands xs receipt.prepare selected alloc
    (S.finish prep ok).property frame (by simp) (Nat.zero_le _) placement room reflKeep
  have same := keep.control 0 (by decide)
  rw [Nat.add_zero,←frame] at same
  exact (congrArg Fin.val same).trans teamAt

end RoutingISA.Evaluator.PositiveTeam

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- The lead reader receives the signed mathematical path's operands and
counts from the actual completed physical ledger and the copied chart packet.
The decoders address the bank written by this very suffix. -/
noncomputable def readerImageOfReceipt {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    {reserve axes groups cap subt : ℕ} (fields : PositiveFields reserve axes groups cap (T+1) (par+Fintype.card J) subt)
    (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (receipt : PositiveFields.FinishInput (0 : Fin (T+1)) rows subt S.pub (install gen n S.routines)
      (cellBank S.pub (install gen n S.routines) p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 fields.tallyWords)
    (post : receipt.post=l.after)
    (saved : ∀ k<l.after.start, k≠(S.pub 0).val+35 → receipt.selected k=p.2.val.2.2 k)
    (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    fields.subtotals=PositiveFields.canonicalSubtotals subt rows →
    (∀ i c, rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1), tally.counts a x) := by
  intro u v start packet pins boot tape op frame stride extent total fit sep placed index advice endFit keep canonical small sumFit columns
  have claims : fields.tallyWords = DiagonalTallyRAM.broadcast subt rows := by
    change splitFields subt ((T+1)*(par+Fintype.card J)) (List.ofFn fields.subtotals)=_
    rw [canonical,PositiveFields.ofFn_canonicalSubtotals,splitFields_broadcast]
  have alloc := receipt.allocation
  have counts := receipt.counts
  have capacity := receipt.capacity
  rw [post] at alloc
  have aligned := (congrArg (fun fields₀ : List (List Bool) =>
    DiagonalTallyRAM.AlignedAllocationInput (l.after.arenaFor receipt.operands.length receipt.raw
      (par+Fintype.card J) (T+1) 0 subt) S.pub receipt.selected receipt.operands fields₀ l.after.descriptors) claims).mp alloc
  rw [post] at counts capacity
  exact readerImageOfPacketFinish reader S p ok l A pdim gdim teams receipt.raw subt extension W star ext row col f off copied
    hdr receipt.operands rows receipt.bank receipt.selected receipt.earlier tally boot tape op frame stride extent total fit sep
    placed index advice endFit capacity keep receipt.prepare saved aligned counts small sumFit columns

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenPrivateFunding

/-! # Admissible private report funding before selection of an execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}


/-- Simultaneous funding for each frozen task and each original sewn grid at length `n`. -/
def FrozenPrivateFundingAt (b : JointSchedule.{0} s (E+1) dlog Q A B j) (header n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let d := CoverScale.initialDepth (Cube D) r n-1
  let T := epochs s.τ n
  let copies := TeamScales.width n s.α
  let w := b.physical.word n
  let link := b.physical.link n
  (∀ work (plan : SeedPlan S n r d T copies header work)
    (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
    ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
      (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
      let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
      FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
        (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
        (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
          cube.cubeID e z ≤ task.p.report.gadgets-1)

/-- The private report budget holds uniformly before choosing the original grid, reader or pin. -/
theorem JointSchedule.eventually_frozen_private_funding (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) : ∀ᶠ n : ℕ in atTop, FrozenPrivateFundingAt cube b header n :=
  b.eventually_frozen_interval_budget cube header large

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedLocatedFrozenRoutingShape

/-! # The output shape of the located signed gate table -/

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
local notation "hooks" => Fintype.card (e.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num" => fun z : e.Entry => cube.scalarNumber e (.inl z)
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G order position copies
/-- The installed gate table publishes the full routing prefix, all 37 controls,
the term-dependent packet capacity and both padded original-bundle arrays. -/
theorem locatedFrozenTable_output_shape
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) (paid : plan.TapeWithin S wr hm)
    (count : (fan S)^T*copies=R+1) (qpos : 1 ≤ Q) (hpos : 1 ≤ logWidth r n)
    (wordEq : b.physical.word n = (logWidth r n)^(E+2))
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (sh).sites)
    (inputs : SignedPacketInputBounds S (d+1) T cells live short w (logWidth r n) E A hooks fmt
      {dir with sites := tiles,entries := J} rfl num)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r w (R+1) tiles J
      (routingRows sh cells J live))
    (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ) (batch : r = stretch b.ρ n)
    (install : SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b (cube.signedSiteProgram e)
      adv c k factor (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n) :
    let t := plan.locatedFrozenTable G order position W cube b initial l size A wr hm paid count qpos hpos
      wordEq hg shortLink sitePos inputs window φ q adv c k factor batch install
    let depth := BottomReports.BundleSort.markedDepth cells J
    ∃ pack, t.outputs = signedGridOutputCount cables cells J live 37 pack+(2^depth+2^depth) := by
  exact ⟨_,rfl⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalLocatedTableFront

/-! # A located frozen packet pays its own pre-call route windows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Packing PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator ScheduleClock _root_.OAI.Computability.BorderVNP.Cube
open TeamScales GeometryAdvice GeometryAdviceRate Filter
open scoped Classical BorderVNP.Epoch.Cube

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {G : PaidIdentity F D m}
    {S : SiteSchedule G} {extra E dlog Q A B j : ℕ} (cube : FixedCube K)
    {s : EpochScales S (cube.pred+1) extra} (b : JointSchedule.{0} s (E+1) dlog Q A B j)

/-- The before-and-route estimate on the chosen gate table at one admitted
length, before selecting its rows, declaration, chart or physical memory. -/
def LocatedTableFrontAt (degree fixed emitted H n : ℕ) : Prop :=
  let r := stretch b.ρ n
  let teams := b.physical.teamsPred n
  let w := b.physical.word n
  let start := CoverScale.initialDepth (Epoch.Cube D) r n
  let cells := CoverScale.sites (Epoch.Cube D) (EnrichedOuter.depth S start (epochs s.τ n))
  let reserve := SeedPlan.profileReserve r n
  let windows := s.signedWindows degree (512*((cube.pred+1)+Tally.selectorWidth cube.pred cube.copies cube.h+1)) fixed emitted H n r
  ∀ (initial : StartupArena) (desc ceiling l size headerFactor tiles origins : ℕ)
    {install : ℕ → ℕ → Prop} (t : SeedPlan.LocatedFrozenTable reserve w ceiling n r (teams+1) tiles origins install),
    let dir := b.signedStartupDirectory n desc
    let task := b.frozenSignedTask cube n l size headerFactor initial dir reserve ceiling t.outputs w t.directories
    cells≤t.outputs → dir.entries≤t.outputs →
    ∀ pp lp, ∀ axis : ℕ, ∀ after : ℕ → ℕ, let rows := dir.directory pp lp
      let ar := task.cube
      let table := ar.table initial.frame (rows.length+ar.header.d.choose 2)
      let labels := LabelIndex.layout initial.frame after
      ar.stop<2^w → labels.cells=ar.cells → labels.cableCount=ar.cables → labels.deliveryCount=rows.length → labels.labels=ar.alphabet →
      2048*(exterior ((s.τ:ℝ)/5) r n+(teams+1+1)^3+table.count+r+1)≤windows.core ∧
        GeometryAdviceRate.ticks ceiling reserve t.outputs w w+beforeDirectory (teams+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis teams rows.length after ≤ windows.before

set_option maxRecDepth 7000 in
set_option maxHeartbeats 1400000 in
/-- The actual serialized and interpreted full gate packet bounds both its
arity and interpreter on this schedule, including appended projection banks. -/
theorem JointSchedule.eventually_located_table_front (degree fixed emitted H : ℕ) (phase : E+2≤degree) :
    ∀ᶠ n : ℕ in atTop, LocatedTableFrontAt cube b degree fixed emitted H n := by
  filter_upwards [b.eventually_published_front_windows cube degree fixed emitted H phase,
    b.eventually_word_capacity 1 1,eventually_ge_atTop 1] with n cost bits pos
  unfold LocatedTableFrontAt
  intro r teams w start cells reserve windows initial desc ceiling l size headerFactor tiles origins installer t dir task
    cellsOut entriesOut pp lp axis after rows ar table labels room hc he hr hl
  let P := RoutingISA.Evaluator.publicWork (cube.pred+1) s.α r n (teams+1)
  have wordPos : 1≤w := (GeometryAdviceRate.indexWidths (stretch_one b.ρ n) pos).1.trans bits.1
  have out : t.outputs ≤ packetWords ceiling reserve t.outputs w*w := by
    have h : t.outputs≤t.outputs*w := Nat.le_mul_of_pos_right _ wordPos
    have h' : t.outputs*w ≤ packetWords ceiling reserve t.outputs w := by unfold packetWords; omega
    exact (h.trans h').trans (Nat.le_mul_of_pos_right _ wordPos)
  have cap : ((r*width n (95/100:ℝ):ℕ):ℝ) ≤ P := by
    rw [Nat.cast_mul]
    have col : (width n (95/100:ℝ):ℝ) ≤ (n:ℝ)^(19/20:ℝ) := by
      rw [show (95/100:ℝ)=19/20 by norm_num]
      exact Nat.floor_le (by positivity)
    exact (mul_le_mul_of_nonneg_left col (Nat.cast_nonneg _)).trans (le_add_of_nonneg_right (by positivity))
  have geo : (GeometryAdviceRate.ticks ceiling reserve t.outputs w w:ℝ) ≤ P :=
    (Nat.cast_le.mpr ((Nat.le_add_right _ _).trans t.packet_bound)).trans cap
  have outCap : t.outputs≤⌈P⌉₊ := by
    have h := (Nat.cast_le.mpr (out.trans ((Nat.le_add_left _ _).trans t.packet_bound))).trans cap
    exact_mod_cast h.trans (Nat.le_ceil P)
  let base := Allocation.stop (initial.next+7*dir.candidates) reserve ceiling t.outputs w w
  exact cost desc base reserve ceiling t.outputs w pp lp initial.frame initial.broadcastBase axis after room
    hc he hr hl outCap geo cellsOut entriesOut

end Diagonal

end BorderVNP
end Computability
end OAI

end
