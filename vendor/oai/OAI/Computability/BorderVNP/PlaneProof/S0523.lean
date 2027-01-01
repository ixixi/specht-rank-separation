module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0517
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0394
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0517B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0339
public import OAI.Computability.BorderVNP.PlaneProof.S0460B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedLocatedFrozenTable

/-! # The signed gate table at its own absolute task and directory addresses -/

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

/-- A public table and its real startup receipt. The task can be recovered
from the directory and output arity before filling any original assignment. -/
structure LocatedFrozenTable (reserve word ceiling n r teams tiles origins : ℕ)
    (installation : ℕ → ℕ → Prop) where
  /-- Total native words in the 37-control packet and its two appended sort banks. -/
  outputs : ℕ
  /-- Absolute addresses of the descriptor rows and the two original-bundle banks. -/
  directories : SignedTaskArena.GeometryDirectories
  /-- Lowered gate table before padding to the selected gate ceiling. -/
  raw : Table (Fin reserve ⊕ Fin 0) outputs word
  /-- The reader can install precisely this gate count and emitted word count. -/
  startup : installation raw.size outputs
  /-- The measured lowering fits its reserved gate block. -/
  raw_bound : raw.size ≤ ceiling
  /-- Padding the original lowering consumes exactly the reserved block. -/
  reserved_size : (raw.reserve ceiling).size = ceiling
  /-- Geometry evaluation, packet movement and the directory scan fit their common clock. -/
  timed : (GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word+reserve+deliveryScanTicks origins teams tiles : ℕ) <
    (r:ℝ)*(n:ℝ)^(93/100:ℝ)
  /-- Both geometry evaluation and the serialized packet fit the batch budget. -/
  packet_bound : GeometryAdviceRate.ticks ceiling reserve outputs word word+
    packetWords ceiling reserve outputs word*word ≤ r*TeamScales.width n (95/100:ℝ)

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

/-- Lower the actual augmented public history and its full terminal emitter.
The output arity fixes the destination before the public gate instructions
are generated. Thus the task's control words and sorted-bank pointers can
be used as gate constants without referring to a later public history. -/
noncomputable def locatedFrozenTable
    (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m) (paid : plan.TapeWithin S wr hm)
    (count : (fan S)^T*copies=R+1) (qpos : 1 ≤ Q) (hpos : 1 ≤ logWidth r n)
    (wordEq : b.physical.word n = (logWidth r n)^(E+2))
    (hg : 0 < GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d)
    (shortLink : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link)
    (sitePos : 0 < (sh).sites)
    (inputs : SignedPacketInputBounds S (d+1) T cells live short w (logWidth r n) E A hooks fmt
      {dir with sites := tiles,entries := J} rfl num)
    (window : NativeGeometryWindow (8*(11920000+1500000+16008100*A+37)) (4*(E+2)) n r w (R+1) tiles J
      (routingRows sh cells J live)) :
    let runSite := cube.signedSiteProgram e
    ∀ (φ : K →+* F) (q : ℕ) (adv : ℕ → ℕ) (c k factor : ℕ),
      r = stretch b.ρ n →
      SignedReaderInstallAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor
        (4*(E+2)) (8*(11920000+1500000+16008100*A+37)) n →
      LocatedFrozenTable profileCap w ceiling n r (R+1) tiles J (fun gates o =>
        SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
          gates ceiling ceiling o w desc) := by
  intro runSite φ q adv c k factor batch install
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
  let widths := fun i => Fintype.card (Machine.Guess S (d+1) (fun _ _ => short) i)
  let slots := fun i => Fintype.equivFin (Machine.Guess S (d+1) (fun _ _ => short) i)
  let x := fun _ : Unit => false
  let emit := frozenPacketWithBundles (reserve:=profileCap) S G order position Unit G count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks marked (W.frozenBundleShapes position ((fan S)^T) copies)
  let receipt := frozenPacketWithBundles_clock S G order position Unit G count owners
    room.2.2.2.2.2 (Nat.le_of_lt (Nat.lt_trans (Nat.lt_succ_self cells) room.2.2.2.2.1)) hg shortLink room.2.2.2.1
    (dir) (num) sitePos room.2.2.2.1 task.cube.cellBank task.cube.cellStride task.p.privateGap desc hooks w
    ctrl hs hf room.2.2.2.1 dims.1 room.2.2.2.2.1 shape.2.2.1 dims.2.2.1 origin (head*logWidth r n)
    banks (W.frozenBundleShapes position ((fan S)^T) copies) plan wr hm widths slots E A 37 hpos wordEq qpos paid
    room.2.1 room.2.2.1 le_rfl dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2.1 dims.2.2.2.2.2.2.1
    dims.2.2.2.2.2.2.2 shape.1 le_rfl window x
  let header := grouped (CoverScale.sites (Cube D) (d+1)) (copies*GridHosts.inputBlockWidth r n axes d)
  let key := Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
  let hist := compile (plan.compiled.tapeSteps fmt header key wr hm) T le_rfl
    (repeatLeaf (fan S) (plan.frozenStart G order position Unit) T)
  let raw := geometryTable hist (broadcastOrder (fan S) widths slots T) (plan.profile_order_fits widths slots) emit x
  have positive : 1 ≤ w := wordEq.symm ▸ Nat.pow_pos hpos
  let readOrder := broadcastOrder (fan S) widths slots T
  let slotsFit := plan.profile_order_fits widths slots
  let sourceWidth := desc
  have startup : SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
      raw.size ceiling ceiling o w desc := by
    have boot : SignedTableStartupAt (aux:=φ ∘ cube.table) (q:=q) cube b runSite adv c k factor n
        raw.size (raw.reserve ceiling).size ceiling o w desc := by
      subst r
      exact install hist readOrder slotsFit emit x positive receipt sourceWidth
    have eqn : (raw.reserve ceiling).size=ceiling := receipt.2.1
    rwa [eqn] at boot
  exact ⟨o,dirs,raw,startup,receipt.1,receipt.2.1,receipt.2.2.1,receipt.2.2.2⟩

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPreparedBroadcastGuards

/-! # Raw declaration checks on a signed pre-call path at its published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Tally LocalRow CubeArena CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots Transmission DiagonalResidueRAM
open CellMacro.Generator PackedHistoryCircuit

variable {w n k : ℕ} {pub : Arg → Word w} {baseMac : TeamOpcode.Macros w 8} {gen : Fragment IO}
    {s : Bank w} {initial : Memory w} {trace out saved} (f : BroadcastFrame)
variable (boot : Runs pub (CompactMachine.install gen n baseMac) bootHeader s initial trace out saved) (stable : f.Stable (readings out))
    (positive : (saved f.dst).val ≠ 0)
    (pinRun : (Fin k → Bool) ≃ Pins.Return pub (CompactMachine.install gen n baseMac) (Function.update out 10 (saved f.dst)) saved)
    (pinChoices : ∀ v, (pinRun v).val.1.flatMap TeamRAM.Event.choices = List.ofFn v)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub (CompactMachine.install gen n baseMac) s initial)
    (readChoices : ∀ v, (profile v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
variable {ar : CubeArena.Layout} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {widths : I → ℕ}
    (P : SlottedWriter ar D pp lp pins pub slotted base cell id widths)
    (old : Fin 81 → Word w) (fresh gates outputs width off ell controls : ℕ)
    (G : List Bool) (claims : List (List Bool)) (pad : ℕ) (rawDecl : Broadcast ar.n ar.header.d ar.header.cap)
    (R X : ℕ)
    (room : PinnedRawInput (ar := ar) (D := D) (pp := pp) (lp := lp) (pub := pub) (slotted := slotted) (base := base)
      f old fresh gates outputs width off ell controls G claims pad rawDecl R X)
local notation3 (prettyPrint := false) "published" => Packing.Directory.ISA.publish slotted (pub 0).val base (D.directory pp lp)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install gen n baseMac

include P room boot stable positive pinChoices readChoices in
/-- A complete pinned native preparation on an arbitrary raw cube broadcast
passes the physical range, minimum and load checks at its actual published
slotted writer, even if the remaining private tests fail. -/
theorem prepared_raw_guards (table : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (v : Fin k → Bool)
    (prep : SignedPreps table pub baseMac gen n _ saved pinRun v)
    {events : List (TeamRAM.Event w)} {reg : Bank w}
    (directory : Runs pub mac (.seq PrivatePlacement.program Packing.Directory.ISA.program)
      (profile v).val.2.1 (profile v).val.2.2 events reg published) :
    declarationInRange rawDecl ∧ declaredMinimum rawDecl ∧ ∃ tr mid selected,
      Runs pub mac (.seq LabelIndex.directoryProgram NativeIntervals.prepare) reg published tr mid selected ∧
      (∀ j < ar.publicBase, readings selected j=readings published j) ∧
      capacities (weightLayout ar (pub 0).val (readCode (ar.n+1) rawDecl.1)) (teamLayout ar R) X
        (powerHeaderImage ar f.dst (readings selected)) := by
  let stages := (visitsEquiv table pub mac (pinRun v).val.2.1 (pinRun v).val.2.2).symm prep
  obtain ⟨_,run,silent⟩ := pinnedPublicationRun f boot stable positive pinRun pinChoices profile readChoices v
    stages.profile directory
  exact raw_guards P f old fresh gates outputs width off ell controls G claims pad rawDecl R X room run silent stages.profile

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepBroadcast

/-! # The unique raw public declaration of every passing routed assignment

All bits of the grouping coordinate and the direction-by-direction row lengths
come from the broadcast. The native range check excludes unused codes. At an
in-range code, the selector and row checks determine every decoded integer, hence
the raw broadcast itself. Reports and zero-padding pins remain dependent on the
actual routed assignment throughout this reindexing.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0091 (read_write)

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

/-- The exact field width used by the secondary geometry header. -/
abbrev RawBroadcast := Broadcast ar.n ar.header.d (declarationCap ar.n ar.header.d ar.header.blocks ar.b ar.h ar.s)

/-- Raw bit strings surviving the native axis and row-field range comparisons. -/
abbrev CheckedBroadcast := {raw : RawBroadcast ar // LocalRow.declarationInRange raw}

/-- The actual machine's grouped axis and integer row array after binary decoding. -/
def decodedBroadcast (raw : RawBroadcast ar) : LengthDeclaration ar.n ar.header.d :=
  (Fin.ofNat (ar.n+1) (readCode _ raw.1),fun p j => readCode _ (raw.2 p j))

/-- Public words selected by the physical packet summands of a routed assignment. -/
noncomputable def routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    CheckedBroadcast ar :=
  ⟨broadcast ar.b ar.s q.1,(LocalRow.broadcast_passes_minimum ar.b ar.s q.1).1⟩

/-- The advertised values recovered by the actual decoder are exactly the selector's
chosen axis and all of its measured subtotals. -/
theorem decoded_routeBroadcast (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    decodedBroadcast ar (routeBroadcast ar owners q).val = (Routed.encode owners q).declaration := by
  apply Prod.ext
  · apply Fin.ext
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write,Fin.ofNat,Fin.val_mk,
      Nat.mod_eq_of_lt (chosen ar.b ar.s q.1).isLt]
    rfl
  · funext p j
    simp only [decodedBroadcast,routeBroadcast,broadcast,read_write]
    rfl

/-- At any surviving raw bit string, actual declaration agreement forces
word-for-word equality with the routed assignment's encoding. -/
theorem declared_iff_routeBroadcast (x : CheckedBroadcast ar)
    (q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners) :
    (Routed.encode owners q).declaration = decodedBroadcast ar x.val ↔ x = routeBroadcast ar owners q := by
  constructor
  · intro same
    apply Subtype.ext
    apply (passesBroadcast_iff ar.b ar.s q.1 x.val).mp
    refine ⟨(decodedBroadcast ar x.val).1,?_,(passesLengths_iff ..).mpr same.symm⟩
    exact (Nat.mod_eq_of_lt x.property.1).symm
  · rintro rfl
    exact (decoded_routeBroadcast ar owners q).symm

/-- Summing over the in-range public declaration and every compatible physical
assignment visits each actual route exactly once. -/
noncomputable def declaredBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val)) ≃
      NativeAssignments.Routed (b := ar.b) (s := ar.s) owners where
  toFun x := x.2.val
  invFun q := ⟨routeBroadcast ar owners q,⟨q,(decoded_routeBroadcast ar owners q).symm⟩⟩
  left_inv := by
    rintro ⟨x,⟨q,same⟩⟩
    obtain rfl := (declared_iff_routeBroadcast ar owners x q).mp same
    rfl
  right_inv _ := rfl

variable (pins : ∀ (x : CheckedBroadcast ar) (raw : SharedWords ar (decodedBroadcast ar x.val)),
  Matching ar owners (decodedBroadcast ar x.val) raw.val → Prop)

/-- The host pins on the true routed assignment, evaluated with its unique
public declaration and its unique physical shared row. -/
abbrev BroadcastPinnedRoute := {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners //
  let x := (declaredBroadcastEquiv ar owners).symm q
  let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar x.1.val)).symm x.2
  pins x.1 y.1 y.2}

/-- Eliminate the raw declaration without dropping any of the real host pin checks. -/
noncomputable def pinnedBroadcastEquiv :
    (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      BroadcastPinnedRoute ar owners pins := by
  let joined : (Σ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x)) ≃
      {z : Σ x : CheckedBroadcast ar, Declared ar owners (decodedBroadcast ar x.val) //
        let y := (sharedMatchingEquiv ar owners (decodedBroadcast ar z.1.val)).symm z.2
        pins z.1 y.1 y.2} :=
    { toFun x := ⟨⟨x.1,x.2.val⟩,x.2.property⟩
      invFun z := ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  exact joined.trans (Equiv.subtypeEquivOfSubtype' (declaredBroadcastEquiv ar owners))

/-- Reindex the actual team-local report fibers while eliminating the broadcast
axis. The inverse uses the very same declaration and pinned route for the reports. -/
noncomputable def pinnedBroadcastReportsEquiv
    (Report : ∀ x : CheckedBroadcast ar, PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x) → Type*) :
    (Σ x : CheckedBroadcast ar, Σ q : PinnedDeclared ar owners (decodedBroadcast ar x.val) (pins x), Report x q) ≃
      Σ q : BroadcastPinnedRoute ar owners pins, let z := (pinnedBroadcastEquiv ar owners pins).symm q
        Report z.1 z.2 :=
  (Equiv.sigmaAssoc _).symm.trans (Equiv.sigmaCongrLeft' (pinnedBroadcastEquiv ar owners pins))

/-- Erase precisely the out-of-range raw header fibers when every actual return
of the native stage has passed its range check. -/
def returningBroadcastEquiv (Ret : RawBroadcast ar → Type*) (range : ∀ x, Ret x → LocalRow.declarationInRange x) :
    (Σ x : RawBroadcast ar, Ret x) ≃ (Σ x : CheckedBroadcast ar, Ret x.val) where
  toFun z := ⟨⟨z.1,range z.1 z.2⟩,z.2⟩
  invFun z := ⟨z.1.val,z.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedBootedSites

/-! # The installed signed task and cube fields on the reachable physical pin starts -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine TeamScales
open Branch Crossing TeamContraction TeamContraction.ProcessorSlots GeometryAdvice
open CellMacro.Generator JointHeader BorderVNP.Cube TeamSite
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize a link n ec cubeN box lanes copies symbols : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (id : TableEntry cubeN box lanes copies symbols → ℕ)
    (S : SiteData R r 64 32 w a)
local notation3 (prettyPrint := false) "prog" => (withStartup (signedBody id)).program
local notation3 (prettyPrint := false) "physical" => TimedProcessor.machine prog (siteLibrary SparseExterior.driver) (fun _ => some false)
variable (fit : fitsWith (TimedProcessor.machine (withStartup (signedBody id)).program
      (siteLibrary SparseExterior.driver) (fun _ => some false)) 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ)
    (L : Routing.WireLayout (R+1) r link)
    (layout : Fin (R+1) → SignedTaskArena.Layout) (raw team subtotal : Fin (R+1) → ℕ)
    (old : Fin (R+1) → Fin 81 → Word w) (fresh profile gates outputCount outputWidth geomOff ell d blocks : ℕ)
local notation3 (prettyPrint := false) "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation3 (prettyPrint := false) "overlay" => fun v => CubeHeaderInstall.jointFields v
  fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box lanes symbols
local notation3 (prettyPrint := false) "exts" => fun u : Fin (R+1) =>
  overlay ((layout u).extension (raw u) (team u) (subtotal u) (old u))
local notation3 (prettyPrint := false) "place" => fun u : Fin (R+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (exts u)
local notation3 (prettyPrint := false) "packs" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation3 (prettyPrint := false) "off" => adviceOffsetWith physical r 32 64 w n
local notation3 (prettyPrint := false) "startAt" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 6500 in
/-- The one timed signed program with its sparse private routine starts on the
actual reader packet with the complete cube, signed-task and geometry words.
Every positive exterior gives these same fields at the selected boot memory. -/
theorem ChosenReader.signed_booted_sites (fixed : Routing.Block (R+1)) (pin : Fin indexWidth → Bool)
    (regions : JointRoom D startAt a boot geom)
    (copyRoom : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) (hw : 0 < w) :
    let T := reader.startupSitesWith physical prog S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical prog T indexWidth link n ec fit
    let args := fun u : Fin (R+1) => (arena).unitAddresses off (packs u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (packs u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count w (frame u) (loc u) ≤ T.limit.val) →
    ∃ B : (x : {z // PositiveExterior G args pin w z}) → (u : Fin (R+1)) →
        BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u,
      ∀ x u, let ad := args u
        let F := G.processorFields u pin x.val ad.ibase ad.hbase ad.starbase
        let hdr := observed L x.val fixed
        let pub := T.publicWords u
        let mem := (B x u).memory
        (B x u).used ≤ T.limit.val ∧
        BootHeaderState F (frame u) ad.advice (packs u) pub hdr (B x u).out mem ∧
        JointImage D startAt a boot geom (bootBits u) (geomBits u) strings u.val F ∧
        LocalRow.BootPins pub (frame u) (exts u) hdr mem ∧
        ∀ j : Fin 81, mem ((pub 0).val+31+j.val) =
          (layout u).extension (raw u) (team u) (subtotal u) (overlay (old u)) j := by
  intro T G args frame loc ready
  obtain ⟨B,kept⟩ := reader.booted_positive_sites physical prog S fit valuation entry totals exts L
    D boot geom bootBits geomBits strings SparseExterior.driver fixed pin regions copyRoom ceiling hw ready
  refine ⟨B,?_⟩
  intro x u ad F hdr pub mem
  obtain ⟨paid,packet,image⟩ := kept x u
  obtain ⟨pins,fields⟩ := reader.signedStartup_boot (layout u) arena (valuation u) (entry u) (totals u)
    (raw u) (team u) (subtotal u) (old u) fresh profile gates outputCount outputWidth geomOff ell d cubeN blocks box
    lanes symbols packet
  rw [(layout u).cube_extension_signed (raw u) (team u) (subtotal u) (old u)] at pins
  exact ⟨paid,packet,image,pins,fields⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end
