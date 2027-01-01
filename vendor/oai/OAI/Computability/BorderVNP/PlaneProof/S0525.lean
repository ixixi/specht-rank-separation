module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0519
public import OAI.Computability.BorderVNP.PlaneProof.S0484
public import OAI.Computability.BorderVNP.PlaneProof.S0493
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0491B
public import OAI.Computability.BorderVNP.PlaneProof.S0506

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenSignedPacketGeometry

/-! # The actual signed, sewn terminal packet source on the selected frozen profile -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Retained.Terminal
open Packing.Inherited FrozenTape VPVNP.VerifierNetwork
variable {X Geo : Type} [Fintype X] [Fintype Geo] {sites w d res : ℕ}
    (S : Format) (x : ((X ⊕ Fin res) ⊕ S.Output Geo sites w d) → Bool)
private theorem saved_history_read (z : Pins S.Rows S.Payload d) : (saved S).eval x (.inr z) = (history S).eval x z := by
  simp [saved,history]
private theorem saved_width_read (v : Fin sites) (b : Bool) (j : Fin w) :
    (saved S).eval x (.inl (.inr (v,b,j))) = (width S b).eval x (v,j) := by
  simp [saved,width]
end PackedHistoryCircuit.Retained.Terminal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {n r d T copies headerFactor Q : ℕ} (plan : SeedPlan S n r d T copies headerFactor Q)
    {teams time pins link inner : ℕ} {Edge : Type} [Fintype Edge] (G : Wiring teams r time pins link inner n Edge)
    (order : Fin (GridHosts.tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2)))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {σ : Type} [Fintype σ] {g : ℕ} {len : Fin n} {state : Fin g}
    (W : WiredWitness G len D (Fintype.card (Cube D)) d order state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (sites : (W.routedFine position).Site ↪ Fin ns) (edges : (W.routedFine position).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth G) ↪ Fin np)
    (table : (seedBundle G (Fintype.card (Cube D)) d order position copies).Tables K) (x : σ → Bool)

local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes d
local notation "w" => 60*logWidth r n
local notation "mass" => initialMass (D:=D) n r d copies headerFactor
local notation "V" => CoverScale.sites (Cube D) (d+1)
local notation "extent" => copies*GridHosts.inputBlockWidth r n axes d
local notation "header" => WorkWords.grouped V extent
local notation "key" => Equiv.toEmbedding (finCongr (seedPortCount (D:=D) d))
local notation3 (prettyPrint := false) "geom" => (plan.execute G order position σ).choose.eval x
local notation3 (prettyPrint := false) "old₀" => Boundary.seedBirthPrograms S order position W tag sites edges ports table geom
local notation3 "fmt" => Boundary.seedFormat G order position copies
local notation3 "source" => plan.frozenStart G order position σ

local notation3 (prettyPrint := false) "seed₀" => plan.frozenLeaf G order position W tag sites edges ports table x

variable (wr : WidthRanges S (d+1) T (60*logWidth r n)) (hm : 0 < m)
    (seeds : ∀ t, ∀ i : Fin S.rounds,
      ((Cube D → Deck (S.level (offset S (d+1) t) (i.val+1)+1)) × (S.source.pattern i).bins.Bin) → ℕ)
    (number : e.Entry → ℕ)

local notation3 "compiled" => plan.compiled
local notation3 (prettyPrint := false) "steps" => (compiled).tapeSteps fmt header key wr hm
local notation3 (prettyPrint := false) "names" => (compiled).privateSiteRows key seeds


variable {reserve : ℕ} (widths : ℕ → ℕ)
    (ord : ∀ j, Machine.Guess S (d+1) (fun _ _ => 60*logWidth r n) j ≃ Fin (widths j))
    (fit : broadcastWidth (fan S) widths T ≤ reserve)

local notation3 (prettyPrint := false) "epochFormat" => ProgramSchemas.epoch S (d+1) w fmt T
local notation3 (prettyPrint := false) "aug" => compile steps T le_rfl (repeatLeaf (fan S) source T)
local notation3 (prettyPrint := false) "base" => (plan.execute G order position σ).choose


private theorem merged_mask {az ay : Type} [Fintype az] [Fintype ay] {old : ℕ} {Edge : Type}
    (p : FieldExport.Params) (hp : p.Valid) (edge : Edge ↪ Fin old) (occupied : Fin old → az)
    (f : Frame ay az) (y : ay → Bool)
    (live : ∀ i, (withSewnFields f).eval y (.inl (occupied i))=true ↔ i ∈ Set.range edge)
    (i : Fin (old+p.slots)) :
    (withSewnFields f).eval y (FinalTies.sewnPresent p occupied i) = true ↔ i ∈ Set.range (mergedEdges p hp edge) := by
  apply FinalTies.sewn_present p hp edge occupied f y
  intro j
  simpa only [withSewnFields,Frame.subst_eval,constants_eval,Sum.elim_inl] using live j

private theorem castGroupPort_val {a a' : ℕ} (h : a=a') (j : ℕ)
    (v : Fin ((fan S)^j) × Fin a) :
    (finProdFinEquiv v).val = (Flat.portRows j (privatePorts S (finCongr h).toEmbedding j) v).val := by
  subst a'
  exact (fieldIncomingPorts_val S a j v).symm

variable {R rTime rPins ell rInner : ℕ} {Wire : Type}
    (actual : Wiring R r rTime rPins ell rInner n Wire) (count : (fan S)^T*copies=R+1)
    {cells k packetWidth : ℕ} (cellNumber : (Cube D → Deck (EnrichedOuter.depth S (d+1) T+1)) ≃ Fin cells)
    (vf : (boundaryShape S (d+1) T).sites ≤ 2^(60*logWidth r n)) (cf : cells ≤ 2^k)
    (hg : 0 < inputBlockWidth r n (Fintype.card (Cube D)) d) (short : inputBlockWidth r n (Fintype.card (Cube D)) d ≤ ell)
    (pw : copies*inputBlockWidth r n (Fintype.card (Cube D)) d < 2^(60*logWidth r n))
    (extend : 60*logWidth r n ≤ packetWidth) (room : 15*(S.publicProgramFactor^T*initialMass (D:=D) n r d copies headerFactor) < 2^(60*logWidth r n))
    (hook : Compiled.HookRoom S T (60*logWidth r n) (initialMass (D:=D) n r d copies headerFactor))
    (q : (packHistory (plan.frozenLeaf G order position W tag sites edges ports table x) plan.compiled.machine.epoch T).Index)

local notation3 (prettyPrint := false) "s₁" => ((packHistory seed₀ (compiled).machine.epoch T).term q).val
local notation3 (prettyPrint := false) "N₀" => (flattenPack T (s₁).pack).layout
local notation3 (prettyPrint := false) "code₁" => ((compiled).machine.nativeCode seed₀ base x rfl widths ord fit q).val
local notation3 (prettyPrint := false) "input₁" => Retained.branch aug (broadcastOrder (fan S) widths ord T) fit x code₁
local notation3 (prettyPrint := false) "prior₁" => (compiled).machine.terminalPrivatePrograms names number seed₀ old₀ q
local notation "offs" => flatOffset (compiledOffset S (d+1)) T
local notation "g₁" => inputBlockWidth r n axes d
local notation3 (prettyPrint := false) "p₁" => (⟨R,r,actual.program.length+rTime,ell,g₁,tiles⟩ : FieldExport.Params)
local notation3 (prettyPrint := false) "hp₁" => (⟨hg,short,gridRoom actual Fintype.card_pos⟩ : (p₁).Valid)
local notation3 (prettyPrint := false) "h₁" => attachedHosts actual Fintype.card_pos count N₀
local notation3 (prettyPrint := false) "lane₁" => groupedLane actual tiles Fintype.card_pos ((fan S)^T) copies count
local notation3 (prettyPrint := false) "edge₁" => mergedEdges p₁ hp₁ (s₁).rows.edge
local notation3 (prettyPrint := false) "port₁" => (finProdFinEquiv : FreeBlock R tiles ≃ Fin ((R+1)*tiles)).toEmbedding
local notation3 (prettyPrint := false) "oldPort" => Flat.portRows T (privatePorts S key T)
local notation3 (prettyPrint := false) "finalN" => finalLayout p₁ h₁
local notation3 (prettyPrint := false) "cells₁" => fun v => cellNumber (reduceMove (EnrichedOuter.depth S (d+1) T) ((s₁).route.origin v))
local notation3 (prettyPrint := false) "F₀" => TerminalCells.fields (Move := allowedMoves (Cube D) S.budget) (q := axes)
  (d := EnrichedOuter.depth S (d+1) T) (E := (boundaryShape S (d+1) T).edges) vf cf (@groupRow ((fan S)^T) tiles offs)
  (fun _ => copies*g₁)
local notation3 (prettyPrint := false) "route₁" => Retained.Terminal.route (X := σ) (reserve := reserve) epochFormat
local notation3 (prettyPrint := false) "ext₁" => Retained.Terminal.width (X := σ) (reserve := reserve) epochFormat true
local notation3 (prettyPrint := false) "source₁" => withSewnFields (boundFrame (factorEnum D) cellNumber cf route₁ ext₁)
local notation3 (prettyPrint := false) "F₁" => FieldExport.fields F₀ p₁ (attachedName offs copies)
local notation3 (prettyPrint := false) "source₂" => stagedSource F₁ source₁
local notation3 (prettyPrint := false) "F₂" => Fields.widenWidths (stagedFields F₁) extend (Sum.inr false)
local notation3 (prettyPrint := false) "hist₁" => stagedHistory (Sewn.terminalHistory epochFormat (F₀).sites
  (Grid.physicalOperands actual Fintype.card_pos count hg short F₀ (attachedName offs copies) FinalTies.routePresent))
local notation3 (prettyPrint := false) "saved₁" => (Retained.Terminal.saved epochFormat).eval input₁
local notation3 (prettyPrint := false) "rawState" => sewnPrograms N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
    (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
    (s₁).rows.edge oldPort edge₁ port₁ prior₁
local notation3 (prettyPrint := false) "scp" => (epochFormat).schema.append
  (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*tiles) w)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0434B (oldWire staged_old)

include pw room hook in
/-- With the frozen native code for this history, the actual signed terminal
provides the post-sewing program tape, all its field addresses, and the
true occupied cable and port masks on the same staged output. -/
theorem frozen_signed_packet_geometry :
    (scp).Image ((hist₁).eval (Sum.elim ((source₂).eval input₁) saved₁))
        ((s₁).rows.site.trans Fin.valEmbedding) (fun v => (rawState v).program) ∧
    CellAddressPhysical.Represents finalN cells₁ (fun v => (rawState v).program.size)
      (s₁).rows.site edge₁ port₁ F₂ ((source₂).eval input₁) ∧
    (∀ i, (source₂).eval input₁ (oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)) = true ↔
      i ∈ Set.range edge₁) ∧ ∀ i, true = true ↔ i ∈ Set.range port₁ := by
  have room₂ : 2*(S.publicProgramFactor^T*mass)<2^w := by omega
  have pins := plan.frozen_profile_pins G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit room₂ hook q
  have pin := (pins.2.1 true)
  have row := (Boundary.seedState_rows S G d order position copies table geom).1
  have bounds := plan.frozenLeaf_bankCap G order position W tag sites edges ports table x
  have geo := compiled_terminalFieldReads actual axes d (compiled) seed₀ row key seeds number mass old₀ room
    bounds count cellNumber vf cf hg short pw q route₁ ext₁ input₁ pins.1 pin
  have capPort : ((fan S)^T)*tiles = portCapacity S V T := by
    rw [seedPortCount (D:=D) d]
    simpa only [Parallel.nestedCapacity,pow_zero,one_mul] using (path_count (np:=V) S T 0).symm
  have one : 1 < 2^w := by
    have copiesPos : 0 < copies := Nat.pos_of_ne_zero (fun h => by rw [h,Nat.mul_zero] at count; omega)
    exact (show 1 ≤ copies*g₁ from Nat.mul_pos copiesPos hg).trans_lt pw
  have earlier : (fun z => saved₁ (.inr z)) = (Retained.Terminal.history epochFormat).eval input₁ := by
    exact funext (Retained.Terminal.saved_history_read epochFormat input₁)
  have savedWidth (i : Fin (boundaryShape S (d+1) T).sites) (b : Bool) (j : Fin w) :
      saved₁ (.inl (.inr (i,b,j))) = (Retained.Terminal.width epochFormat b).eval input₁ (i,j) :=
    Retained.Terminal.saved_width_read epochFormat input₁ i b j
  have idEq : (((s₁).rows.site.trans (F₀).sites).trans Fin.valEmbedding) = (s₁).rows.site.trans Fin.valEmbedding :=
    DFunLike.ext _ _ fun _ => rfl
  have image := Grid.staged_terminal_joint_image actual Fintype.card_pos count N₀ h₁ hg short F₀ (attachedName offs copies)
    FinalTies.routePresent epochFormat (s₁).rows.site (s₁).rows.edge oldPort prior₁ source₁ input₁ saved₁ geo.2.zero capPort
    (castGroupPort_val (S:=S) (seedPortCount (D:=D) d) T) geo.2.before geo.2.after geo.2.occupied (by rw [earlier,idEq]; exact pins.2.2)
    (fun v b => (congrArg ParseBatchSort.value (funext (savedWidth ((s₁).rows.site v) b))).trans ((pins.2.1 b).live v)) geo.2.stagedRoom one
  rw [idEq] at image
  refine ⟨image,?_,?_,FinalTies.grouped_port_present p₁⟩
  · let runs := fun v => intervals ((sewnRead N₀ lane₁ (h₁).bundle (fun _ : FreeBlock R tiles => g₁)
      (freeLane hg (gridRoom actual Fintype.card_pos)) (h₁).groupOwner ((h₁).groupAligned hg (gridRoom actual Fintype.card_pos))
      (s₁).rows.edge oldPort edge₁ port₁ v) ∘ Fin.cast (prior₁ v).size)
    have after := staged_represents F₁ source₁ finalN (s₁).rows.site edge₁ port₁ cells₁ (fun v => (prior₁ v).program)
      runs input₁ geo.1 geo.2.stagedRoom
    have zero := staged_constant F₁ source₁ input₁ false
    exact widened_represents (stagedFields F₁) finalN cells₁ _ (s₁).rows.site edge₁ port₁ extend (.inr false)
      ((source₂).eval input₁) (zero.trans geo.2.zero) after
  · intro i
    rw [staged_old]
    exact merged_mask p₁ hp₁ (s₁).rows.edge FinalTies.routePresent
      (boundFrame (factorEnum D) cellNumber cf route₁ ext₁) input₁ geo.2.occupied i

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeRouteCommonSchedules

/-! # Common native writer receipts at the actual joint public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube LocalRow CubeArena CubeHeaderInstall Crossing Physical MeanChoice LabelIndex
open BorderVNP.TeamContraction BorderVNP.Routing BorderVNP.RoutingISA.Transmission

/-- Canonicalize every received eleven-stage writer receipt on the exact nine-stage prefix of
its own run. Directory, symbol owner and receiving-cell agreement follow from the original
placements and the two native label passes. All processor states and trace words are retained. -/
theorem packed_returned_writers {R w D : ℕ} {T : Type*} (team : T → Fin (R+1)) (ref : T) (a : CubeArena.Layout) (frame controls : ℕ) (axis : Fin (a.n+1))
    (pub : T → Arg → Word w) (mac : T → TeamOpcode.Macros w 8)
    (banks afterLabels : T → Bank w) (mem selected : T → Memory w)
    (trace : T → List (TeamRAM.Event w))
    (f : T → BroadcastFrame) (old : T → Fin 81 → Word w)
    (fresh profile gates outputs bits off ell : ℕ) (raw : List Bool)
    (pins : ∀ u, BootPins (pub u) (f u) (jointFields (a.extension (old u)) fresh profile gates outputs bits off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw (mem u))
    (fit : ∀ u, LabelPrefixFits (pub u 0).val w (readings (mem u)))
    (labelRun : ∀ u, Runs (pub u) (mac u) (.seq LabelIndex.directoryProgram NativeIntervals.prepare)
      (banks u) (mem u) (trace u) (afterLabels u) (selected u))
    (count : ∀ u, readings (mem u) ((pub u 0).val+11)=a.cells) (room : a.stop < 2^w)
    (rows : Sym2 (Fin a.header.d) → Fin (a.n+1) → ℕ) (axes : a.header.a=a.n+1) (positive : 0 < a.header.d)
    {P : Type*} {pinWidth : P → ℕ} (N : Network D P pinWidth) (cell : N.Site → Fin a.cells)
    {A : Type*} [Fintype A] (recv : A → Fin a.cells) (width : A → ℕ)
    (directory : Packing.Directory.Layout) (pp lp : T → ℕ → ℕ × ℕ)
    {I : Type*} [Fintype I] (hostCell : I → Fin a.cells) (id : I ↪ ℕ) (bitsAt : I → ℕ)
    (placed : ∀ u, Packing.Directory.BankPlacement directory (pp u) (lp u) I hostCell id bitsAt)
    (keys : ∀ u k, (placed u).key k=(placed ref).key k) (bounds : directory.DestinationBounds)
    (ports : T → Pins.Layout) (preTicks : T → ℕ) (pass : T → Prop) (regs : T → Bank w) (memOut : T → Memory w)
    (events : T → List (TeamRAM.Event w)) (who : ∀ u, (f u).team=(team u).val) :
    let dir := fun u => LabelIndex.layout (pub u 0).val (readings (mem u))
    let cells := fun u => finCongr ((count u).symm : a.cells=(dir u).cells)
    let input := fun u => powerHeaderImage a (f u).dst (readings (selected u))
    let group := fun u (g : Fin a.header.d) => TeamNative.owner R ((weightLayout a frame axis.val).weight (input u)) g.val
    let owner := fun u => a.receivingOwner frame axis R (input u)
    ∀ (edges : ∀ u, N.CrossingEdge cell ↪ Fin (dir u).cableCount) (data : ∀ u, A ↪ Fin (dir u).deliveryCount),
      (∀ u, RowPlacement (networkRows N cell recv width) (fromTables (dir u) (readings (mem u)) (fit u).endpoints)
        (cells u) ((edges u).sumMap (data u))) →
      (∀ u, TestRun (pub u) (mac u) (.block (beforeWriters a.n (Tally.selectorWidth a.n a.K a.h))) (banks u)
        (mem u) (preTicks u) (pass u) (fun z => WriterSources a frame controls (f u).team R ⟨axis,rows⟩ (group u)
          (readings (pub u)) (input u) (readings (mem u)) z.mem w)) →
      ∀ H : ∀ u, WriterHistory a.n (Tally.selectorWidth a.n a.K a.h) (pub u) (mac u) (banks u) (mem u)
        (events u) (regs u) (memOut u),
      (∀ u, ReturnedWriters a directory (pp u) (lp u) (owner u) ⟨axis,rows⟩ (group u) (ports u) (H u)) →
      ∀ u, pass u ∧ ReturnedWriters a directory (pp ref) (lp ref) (owner ref) ⟨axis,rows⟩ (group ref) (ports u) (H u) := by
  intro dir cells input group owner edges data labelPlace before H done
  have post u := (before u).sound (H u).prefixRun
  have owners := packed_exterior_owners team ref a frame controls axis pub mac banks afterLabels mem selected trace
    (fun u => readings (H u).dataInput) f old fresh profile gates outputs bits off ell raw pins fit labelRun count
    room rows axes positive N cell recv width edges data labelPlace (fun u => (post u).2.1)
    (fun u => by rw [← who u]; exact (post u).2.2)
  intro u
  exact ⟨(post u).1,(done u).congr_tables ((placed u).directory_eq (placed ref) (keys u) bounds) (placed ref)
    bounds (owners u).2 (owners u).1⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallySignedHeaderWriters

/-! # The original signed header on the shared writer’s physical input -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing TeamContraction TeamContraction.JointHeader TeamContraction.ProcessorSlots
open BorderVNP.Cube BorderVNP.Cube.Physical RoutingISA.Evaluator RoutingISA.Transmission

variable {w reserve axes groups cap width : ℕ} (l : Layout) (A : StartupArena)
variable (p : PositiveFields reserve axes groups cap l.cube.teams l.dim width)
variable {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} (team : ℕ) (frame : (pub 0).val=A.frame)
variable (size : A.header=PositiveFields.width reserve axes groups cap l.cube.teams l.dim width)
local notation "raw" => rawAddress A reserve axes groups cap
local notation "seed" => HeaderSeed l p pub raw team

include frame size in
/-- Reconstruction, private slot placement, and the actual demand-directory
publication preserve the previously copied claim in the post-pin image. -/
theorem HeaderSeed.afterEpochs {o : ℕ} {s t : Bank w} {pinMem : Memory w} {fresh dest clock : ℕ}
    {out : Fin o → ℕ} {es geom slotted}
    (input : seed pinMem)
    (geometry : PackedHistoryCircuit.GeometryReturn pub mac s pinMem fresh dest clock out es t geom)
    (placement : PrivatePlacement.Layout) (image : placement.Image (readings geom) placement.entries (readings slotted))
    (base : ℕ) (rows : List Packing.Directory.Row)
    (low : A.next ≤ fresh ∧ A.next ≤ placement.raw ∧ A.next ≤ placement.scratch ∧ A.next ≤ base) :
    seed (Packing.Directory.ISA.publish slotted (pub 0).val base rows) := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  exact ReaderKept.afterEpochs_word geometry placement image base rows A.next x low
    ((seedRead_before_pins l A size hx).trans_le next) (frame ▸ headerSeedRead_other hx lower (j:=9) (by decide) (by decide))

include frame size in
/-- From the actual public schedule return, the genuine shared-row writer’s input
contains the same parsed fields and reference operands as the original geometry. -/
theorem HeaderSeed.sharedInput {R : ℕ} {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration l.cube.n l.cube.header.d} {group : Fin l.cube.header.d → Fin (R+1)} {pins : Pins.Layout}
    {s t : Bank w} {mem mt : Memory w} {es}
    (H : WriterHistory l.cube.n (Tally.selectorWidth l.cube.n l.cube.K l.cube.h) pub mac s mem es t mt)
    (cert : ReturnedWriters l.cube D pp lp owner decl group pins H) (input : seed mem)
    (placed : A.next ≤ l.cube.header.header) : seed H.sharedInput := by
  apply input.transfer
  intro x hx
  rw [frame] at hx
  obtain ⟨lower,_,next⟩ := rawAddress_room l A size
  have primary := (seedRead_before_pins l A size hx).trans_le (next.trans placed)
  have ne : x≠(pub 0).val+13 := frame ▸ headerSeedRead_other hx lower (j:=13) (by decide) (by decide)
  have data : x<(DataWriter.layout (readings pub) (readings H.dataInput)).output :=
    cert.emission.demand.records ▸ primary.trans_le (secondary_le_records l.cube)
  rw [H.dataImage cert.emission.demand.ready,DataWriter.publish,Function.update_of_ne ne,
    Directory.ISA.putWords_outside _ _ _ _ (.inl data)]
  exact cert.low x primary

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedSupportedReaderClock

/-! # The charged lead reader on a booted positive prefix and returning private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier Diagonal
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator
open BorderVNP.Cube
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "par" => pairedTableParameters (k+1) s
local notation "J" => e.Entry ⊕ ι
local notation "bits" => (par+2)*pin
local notation "query" => Board.Physical par pin w J
local notation "guesses" => Guess (Fin par) reader.gridRank (Nat.clog 2 C.p+1) (Nat.clog 2 C.p)

variable {sites t link inner n : ℕ} {Edge : Type} {gen : Fragment IO}
    {W : Wiring R sites t ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool} {ext : Exterior R sites link → Bool}
    (B : BootedPinStart gen W pub reg args col ext 0)
local notation3 (prettyPrint := false) "ad" => args 0
local notation3 (prettyPrint := false) "fr" => W.transferFrame 0 (args 0).header (args 0).dst
local notation3 (prettyPrint := false) "loc" => W.pinLayout 0 (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "src" => W.processorFields 0 col ext (args 0).ibase (args 0).hbase (args 0).starbase
local notation3 (prettyPrint := false) "mac" => install gen n B.start.routines

/-- Starting before the local deadline is assigned, every returning team-zero
reader uses at most its seven guard instructions and the charged chosen
circuit. The loaded registers and the branch-updated pin registers are read
at their own physical stages. -/
theorem BootedPinStart.supported_lead_ticks {dim box lanes sels syms : ℕ} {id : TableEntry dim box lanes sels syms → ℕ}
    (p : B.start.Prefix id) (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=R+1)
    (subt : ℕ) (extension : Fin 81 → Word w) (hdr : List Bool)
    (iBase : (args 0).ibase=A.ibase) (hBase : (args 0).hbase=A.hbase) (dst : (args 0).advice.dst=A.dense)
    (frame : (pub 0 0).val=A.frame) (stride : (loc).stride<2^w)
    (total : sites*(W.program.length+t)<2^w) (width : bits ≤ sites*(W.program.length+t))
    (loop : Pins.LoopFits w loc) (sep : Pins.Separated loc)
    (geometry : A.next≤l.cube.header.header) (index : bits ≤ A.count)
    (call : Returns callOwnedCells (pub 0) mac p.2.val.2.1 p.2.val.2.2)
    (z : Returns (finishExpansion signedOccurrences) (pub 0) mac call.val.2.1 call.val.2.2)
    {claim : List (List Bool)} {rows : Fin (R+1) → Fin (par+Fintype.card J) → ℕ}
    (receipt : PositiveFields.FinishInput 0 rows subt (pub 0) mac call.val.2.1 call.val.2.2 claim)
    (placed : receipt.post=l.after)
    (protect : ∀ a<l.after.start, a≠(pub 0 0).val+35 → receipt.selected a=call.val.2.2 a) :
    let u := Fintype.card query
    let v := Fintype.card guesses
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    BootHeaderState src fr (ad).advice packet (pub 0) hdr B.out B.memory →
    pub 0 20=word w start → packet.entry.length*w ≤ A.copied → l.endAddress w u v reader.gates<2^w →
    ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
    ∀ ret : Returns leadEntry (pub 0) mac z.val.2.1 z.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro u v start packet loaded op advice endFit before ret
  have same : (loc).guessWidth=bits := by simp [Pins.Layout.guessWidth,Wiring.pinLayout]
  let row : Fin bits → Bool := fun j => p.1 (Fin.cast same.symm j)
  have spell : (B.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row := by
    have castTape {a b : ℕ} (e : a=b) (g : Fin a → Bool) :
        List.ofFn g=List.ofFn (fun i : Fin b => g (Fin.cast e.symm i)) := by
      subst b
      rfl
    exact (B.outputs p.1).1.trans (castTape same p.1)
  have atCall := CellDispatch.memory_after_owned_calls call.property
  have carried : ReaderKept A packet.entry.length bits B.memory (B.pins p.1).val.2.2 call.val.2.2 := atCall.symm ▸ before
  rw [iBase,hBase] at loaded loop sep stride
  have adviceEq : (ad).advice=⟨(ad).advice.offset,(ad).advice.count,A.dense⟩ := by
    rcases h : (ad).advice with ⟨o,c,v⟩
    have eq := h ▸ dst
    exact congrArg (fun d => AdviceLayout.mk o c d) eq
  rw [adviceEq] at loaded
  exact reader.leadTicks_after_finish l A pdim gdim teams subt extension W (ad).starbase ext row col fr
    (ad).advice.offset (ad).advice.count (pub 0) mac hdr B.start.bank B.memory (B.pins p.1) spell claim rows receipt placed z
    loaded op frame stride total width loop sep geometry index advice endFit protect carried ret

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end
