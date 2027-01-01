module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0565
public import OAI.Computability.BorderVNP.PlaneProof.S0580
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public import OAI.Computability.BorderVNP.PlaneProof.S0537
public import OAI.Computability.BorderVNP.PlaneProof.S0584B
public import OAI.Computability.BorderVNP.PlaneProof.S0569
public import OAI.Computability.BorderVNP.PlaneProof.S0547B
public import OAI.Computability.BorderVNP.PlaneProof.S0576
public import OAI.Computability.BorderVNP.PlaneProof.S0474

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarArgumentWindow

/-! # The argument window on the calendar's two actual sorted packet banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Diagonal.ExternalSew Cover Packing Packing.DeckGrid Crossing Branch Epoch PackedHistoryCircuit
open PackedHistoryCircuit.Normalized SelectedSchedule EnrichedOuter TeamScales TeamContraction ProcessorSlots
open VPVNP ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open FieldProcessor RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding RoutingISA.Pins VPVNP.BurstRAM RoutingISA.CompactMachine TeamSite
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BorderVNP.Epoch.Cube

set_option maxRecDepth 7000
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false

variable {D m : ℕ} [NeZero D] {F K : Type} [Field F] [Field K] {paid : PaidIdentity F D m}
    {S : SiteSchedule paid} {cube : FixedCube K} {extra E p Q breadth sourcePower : ℕ}
    {scales : EpochScales S (cube.pred+1) extra}
    {b : JointSchedule.{0} scales (E+1) (max (5*(E+2)) p) Q 3076 (breadth+10) (sourcePower+1)}
    {φ : K →+* F} {q : ℕ} {hm : 0 < «m»} {header C A₀ a B₀ b₀ J j coeff addr power cut : ℕ}
    {adv : ℕ → ℕ} {c charge factor l : ℕ}
    (cal : SignedCalendarAt cube b φ q hm header C A₀ a B₀ b₀ J j coeff addr power cut adv c charge factor (l+1))

local notation "n₁" => l+1
local notation "r₁" => stretch b.ρ (l+1)
local notation "size₁" => stretch b.σ (l+1)
local notation "R₁" => b.physical.teamsPred (l+1)
local notation "w₁" => b.physical.word (l+1)
local notation "ξ₁" => (scales.τ:ℝ)/5
local notation "ℓ₁" => TeamScales.link (ξ₁) (R₁+1) (l+1)
local notation "ec₁" => Wires.sortExponent (block (ξ₁) (l+1))
local notation "budget₁" => adv (adviceScale b.σ b.ρ (l+1))
local notation "pins₁" => (pairedTableParameters (l+1) (size₁)+2)*(budget₁+6)
local notation "d₁" => CoverScale.initialDepth (Cube D) (r₁) (l+1)-1
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => GridHosts.tileCount axes (d₁)
local notation3 (prettyPrint := false) "order₁" => (Fintype.equivFin (Fin axes → Deck (d₁+2))).symm
local notation3 (prettyPrint := false) "geo₁" => cal.sites.choose
local notation3 (prettyPrint := false) "prog₁" => cube.signedSiteProgram paid
local notation "a₁" => FieldProcessor.freeWidth (prog₁) scales.α 32 64 (r₁) (w₁) (l+1)
local notation "extra₁" => setupWidth (w₁+1) (l+1)+(prefixCapacity (r₁) 32 64 (w₁) (l+1)+1+a₁)
local notation3 (prettyPrint := false) "tape₁" => tapeTemplate (R:=R₁) (r:=r₁) (link:=ℓ₁) (regs:=64) (w:=w₁)
  (e:=ec₁) (width:=w₁+1) (k:=l) (a:=extra₁) (prog₁) (geo₁).fits (pins₁)

variable (grid : LocatedSignedGridAt cube b header (l+1)) (qpos : 1 ≤ Q)
    (position : (Fin (Fintype.card (Cube D)) → Deck (CoverScale.initialDepth (Cube D)
      (stretch b.ρ (l+1)) (l+1)-1+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
local notation "T₁" => epochs scales.τ (l+1)
local notation "copies₁" => TeamScales.width (l+1) scales.α
local notation "J₁" => (fan S)^T₁*tiles
local notation "description" => seedDescriptionWidth (l+1) (r₁) axes (d₁) (header*logWidth (r₁) (l+1))
  (BottomGridBank.bodyBudget (seedBoxCapacity (l+1) (r₁) axes (d₁) (Fintype.card (Direction axes))))
local notation "cap₁" => SeedPlan.profileReserve (r₁) (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) (r₁) (l+1)
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description

variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "layout₁" => cal.frozenLayout chart reader chargeFit
local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (layout₁).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation3 (prettyPrint := false) "task₁" => b.frozenSignedTask cube (l+1) l (size₁) header (initial₁)
  (dir₁) cap₁ ceiling₁ (located₁).outputs (w₁) (located₁).directories

open Packing.Inherited Packing.Inherited.FrozenTape CellPacketGeometry CellPacketGeometry.History
open CellPacketGeometry.LiveWords CellSparse.Packet TerminalCells
open Diagonal.CellEntries ParseBatchSort
local notation "short₁" => 60*logWidth (r₁) (l+1)
local notation "cells₁" => CoverScale.sites (Cube D) (EnrichedOuter.depth S (d₁+1) T₁)
local notation "live₁" => (R₁+1)*tiles
local notation "hooks₁" => Fintype.card (paid.Entry ⊕ _root_.OAI.Computability.BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
local notation3 (prettyPrint := false) "num₁" => fun z : paid.Entry => cube.scalarNumber paid (.inl z)
local notation3 (prettyPrint := false) "fmt₁" => Boundary.seedFormat tape₁ order₁ position copies₁

local notation3 (prettyPrint := false) "shape₁" => boundaryShape S (d₁+1) T₁
local notation3 (prettyPrint := false) "cables₁" => (shape₁).edges+4*(R₁+1)*tiles
local notation3 (prettyPrint := false) "sources₁" => (ProgramSchemas.epoch S (d₁+1) short₁ fmt₁ T₁).schema.append
  (Sewn.schema (2*(shape₁).edges+6*(R₁+1)*tiles) short₁)
local notation3 (prettyPrint := false) "last₁" => FinalTies.tieSchema cables₁ live₁ w₁
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes dir₁ rfl num₁ grid.sites_pos
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells₁) (g:=hooks₁) (digits:=w₁) (E:=Fin J₁)
local notation "tagCap₁" => ProgramSchemas.signedTagCapacity (e:=paid)
local notation "marked₁" => BottomReports.BundleSort.markedDepth cells₁ J₁
local notation3 (prettyPrint := false) "tpl₁" "(" hs "," hf ")" => template sources₁ last₁ boxes₁ hs hf priv₁ reports₁

open RoutingISA.Evaluator.ScheduleClock _root_.OAI.Computability.BorderVNP.Cube

include grid in
/-- Recover the selected packet's tag bound directly from the calendar grid. -/
private theorem argumentPacketTags :
    (∀ j, ((sources₁).tags j).length≤tagCap₁) ∧ (∀ j, ((last₁).tags j).length≤tagCap₁) := by
  have literal := (grid.template_directory (pins₁) (geo₁)).1
  have inputs := grid.packet_inputs φ q adv c charge factor coeff cal.output tape₁ literal grid.link_eq.symm
    order₁ position description
  have bound := inputs grid.sites_pos
  dsimp only at bound
  rw [←Nat.mul_assoc 6 (R₁+1) tiles,←Nat.mul_assoc 4 (R₁+1) tiles] at bound
  exact ⟨bound.2.2.2.2.choose,bound.2.2.2.2.choose_spec.choose⟩

private theorem slots_with_banks {a b e live words saved : ℕ} :
    signedGridOutputCount a b e live 37 words+saved =
      signedGridOutputCount a b e live (37+saved) words := by
  unfold signedGridOutputCount
  omega

/-- Once both numerical rates hold at the calendar length, every genuine
label directory of its deployed sparse emitter fits its argument window.
The two depths are fixed by the very template installed in the frozen
gate table, including its two original-bundle sort banks. -/
theorem SignedCalendarAt.frozenSites_argument_window
    (bound : LocatedTableArgumentAt cube b (l+1))
    (rate : CalendarPostRateAt cube b φ q adv c charge (l+1)) :
    let task := cal.frozenTask grid qpos position chart reader chargeFit
    let ar := task.cube
    let dir := dir₁
    let tags := argumentPacketTags cal grid position
    let tpl := tpl₁(tags.1,tags.2)
    let powers := ar.teams*(task.p.parameters*Nat.clog 2 (r₁*(2*l+1)+1))
    let ext := exterior (ξ₁) (r₁) (l+1)
    let fixed := (CubeConstants.install task.id).slots
    let coeff := cubeCoefficient ar.n ar.b ar.h ar.K ar.s (Tally.argumentWidth ar.n ar.b ar.h ar.K ar.s)
    ∀ pp lp (frame axis : ℕ) (after : ℕ → ℕ),
      let labels := LabelIndex.layout frame after
      let groups := LocalRow.weightLayout ar frame axis
      let owners := LocalRow.teamLayout ar (R₁)
      labels.cells=ar.cells → labels.cableCount=ar.cables →
      labels.deliveryCount=(dir.directory pp lp).length → labels.labels=ar.alphabet →
      fixed+argumentDirectory ar.cells dir.entries+
        32*descriptorTicks labels after (ar.alphabet-1) (ar.n+1) groups owners+
        (82*labels.cableCount+coeff*(ar.alphabet^2+ext+1))+
        cellWork (w₁) (2^tpl.publicDepth+2^tpl.chunkDepth) powers ext ≤
          (scales.chosenSignedWindows cube E (l+1) r₁).argumentsCalls := by
  intro task ar dir tags tpl powers ext fixed coeff pp lp frame axis after labels groups owners hc he hr hl
  have slots : powers ≤ r₁ := (rate l rfl chart reader chargeFit).1
  have endFit := (cal.frozenTask_room grid qpos position chart reader chargeFit).2.1
  have before : task.before.limit < 2^w₁ := (task.finish_word_room endFit).2.2.2
  have full : ar.stop ≤ task.before.limit := by
    change task.cube.stop ≤ task.before.limit
    apply le_trans _ (show task.before.start ≤ task.before.limit by rw [task.before.footprint]; omega)
    apply le_trans _ task.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have stop : ar.stop < 2^w₁ := full.trans_lt before
  have level : (d₁)+1=CoverScale.initialDepth (Cube D) (r₁) (l+1) := Nat.sub_add_cancel (Nat.succ_pos _)
  have cables : ar.cables=cables₁ := by
    change (boundary S _ T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) _) =
      (boundaryShape S ((d₁)+1) T₁).edges+4*(R₁+1)*tiles
    calc
      _ = (boundary S ((d₁)+1) T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) ((d₁)+1)) :=
        congrArg (fun start => (boundary S start T₁).edges+4*((R₁+1)*CoverScale.sites (Cube D) start)) level.symm
      _ = _ := by
        rw [←seedPortCount (D:=D) d₁,Nat.mul_assoc]
        rfl
  have cells : ar.cells=cells₁ :=
    congrArg (fun start => CoverScale.sites (Cube D) (EnrichedOuter.depth S start T₁)) level.symm
  have emit : (located₁).outputs=signedGridOutputCount cables₁ cells₁ J₁ live₁ 37
      (Total tpl.publicDepth tpl.chunkDepth)+(2^marked₁+2^marked₁) := rfl
  let t := located₁
  have shape : t.outputs = signedGridOutputCount ar.cables ar.cells dir.entries live₁
      (37+(2^marked₁+2^marked₁)) (Total tpl.publicDepth tpl.chunkDepth) := by
    rw [cells,cables]
    exact emit.trans slots_with_banks
  have dirEq : dir=b.signedStartupDirectory (l+1) description := (grid.template_directory (pins₁) (geo₁)).2
  have measured := bound initial₁ description ceiling₁ l (size₁) header tiles J₁ t
  rw [←dirEq] at measured
  exact measured tpl.publicDepth tpl.chunkDepth live₁ (37+(2^marked₁+2^marked₁)) powers shape slots
    pp lp frame axis after stop hc he hr hl

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedPinnedArgumentRows

/-! # The genuine signed source publication supplies the pre-call owned clock -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing PackedHistoryCircuit
open BorderVNP.Cube Cube.Physical Cube.Scatter Cube.TeamRows Scatter.Assignment DiagonalTallyPacketEmit
open FiniteEvaluator Evaluator SignedPrep Packing RoutingOutputs Crossing CellAddresses CellAddressCircuit
open Packing.Directory CellAddressPhysical Cube.MeanChoice Cube.LabelIndex Cube.NativeIntervals Cube.HostScatter
open TeamContraction.JointHeader CubeHeaderInstall LocalRow Physical.NativeAssignments
open Diagonal.ExternalSew.Fragments
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0504B (pointer_fit)
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5500

variable {R r t pins₀ link inner e₀ w : ℕ} {Edge : Type} {G : Wiring R r t pins₀ link inner e₀ Edge}
variable {pin : Fin pins₀ → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {histDir : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {ownedOrigin ownedStride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L histDir pp lp owner ownedOrigin ownedStride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable (u : Fin (R+1))
variable {D s n d k b : ℕ} {P σ : Type} [Fintype P] [Fintype σ] {bits : P → ℕ}
    {task : SignedTaskArena.Layout} (dir : Directory.Layout) (N : Network D P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    (F : Fields s task.cube.cables n task.cube.cells d k b σ) (x : σ → Bool)
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (wordFit : b ≤ w) (positive : 0<task.cube.cells)
    (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (liveWidth : ∀ j,bits (live j)=dir.block) (bounds : dir.DestinationBounds)
    (base origin gap : ℕ) (before mid : Memory w)

local notation3 (prettyPrint := false) "pub" => (H u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "pr" => privateLayout head origin task.cube.cables task.cube.cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "tables" => bases origin task.cube.cables task.cube.cells dir.entries
local notation3 (prettyPrint := false) "placedOriginal" => ISA.placement (readings mid) (pr).raw
local notation3 (prettyPrint := false) "placedLive" => ISA.placement (readings mid) (tables).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory placedOriginal placedLive
local notation3 (prettyPrint := false) "published" => readings (ISA.publish mid head base rows)
local notation3 (prettyPrint := false) "geometry" => LabelIndex.layout head published
local notation3 (prettyPrint := false) "list" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds

local notation3 (prettyPrint := false) "width₀" => fun i : Fin (list).length => list[i.val].width

variable {decl : LengthDeclaration task.cube.n task.cube.header.d}
variable {group : Fin task.cube.header.d → Fin (R+1)}

variable {template : Frame} {id : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ} {count : ℕ}

variable (U : Fin (R+1) → PinStart SparseExterior.driver e₀ w)
    (active : PinStart.JointPrefix id U)
local notation3 (prettyPrint := false) "owned" => PinStart.ownedVisits (ar:=task.cube) U active
local notation3 (prettyPrint := false) "v" => PinStart.visits id U (active u)
local notation3 (prettyPrint := false) "il" => signedChooserLayout task.cube head origin
variable (alphabet : 0<task.cube.header.d)
local notation3 (prettyPrint := false) "lab" => meanPackedLabel N cell recv width₀ (List.finRange task.cube.cells) task.cube.n task.cube.header.d alphabet
local notation3 (prettyPrint := false) "who" => greedyOwner (blocks:=task.cube.header.blocks) (K:=task.cube.K) (h:=task.cube.h) R task.cube.b task.cube.s lab recv width₀
local notation3 (prettyPrint := false) "entryMem" => Packing.Directory.ISA.publish mid head base rows

include net ids wireFit hk wordFit positive liveWidth in
/-- The checked signed publication on the original network determines the
physical padding guard and cable clock at this team's genuine owned return.
The same selected interval and declared tableau supply its group-weight image. -/
theorem SharedWriters.signed_pinned_argument_rows
    {I : Type} [Fintype I] {sc : I → Fin task.cube.cells} {sid : I ↪ ℕ} {sw : I → ℕ} {sourcePins}
    (write : SlottedWriter task.cube dir placedOriginal placedLive sourcePins pub mid base sc sid sw)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings before))
    (place : (pr).Image (readings before) dir.entries (readings mid)) (fit : (pr).Fits w (readings before))
    (hdr : Header head origin task.cube.cables task.cube.cells dir.entries (readings before))
    (scratch : base+7*dir.candidates≤origin) (originFits : origin<2^w)
    (teams : dir.teams≤2^w) (procs : dir.processors≤2^w) (fields : dir.fields≤2^w) (literal : dir.literal<2^w)
    (cells : task.cube.cells≤2^w) (stride : task.cube.cellStride≤2^w) (below : origin+3*task.cube.cables≤task.cube.header.header)
    {bf : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs width off ell controls X : ℕ}
    {inputBits : List Bool} {claims : List (List Bool)} {pad : ℕ} {raw : Broadcast task.cube.n task.cube.header.d task.cube.header.cap}
    (room : PinnedRawInput (ar:=task.cube) (D:=dir) (pp:=placedOriginal) (lp:=placedLive) («pub»:=pub) (slotted:=mid) (base:=base)
      bf old fresh gates outputs width off ell controls inputBits claims pad raw R X)
    (writer : SharedWriters f g src) (symbols : SymbolFrame g (src anchor) task.cube.header.blocks task.cube.K task.cube.h decl group)
    (handoff : OwnedHandoff f g src task.cube decl group template id count owned)
    (q : NativeAssignments.Routed (b:=task.cube.b) (s:=task.cube.s) who)
    (receipt : ObservedOwned task.cube decl group owned who (f.receivedRows g group) q)
    (decoded : (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) raw.1),
      fun pair j => readCode (task.cube.header.cap+1) (raw.2 pair j))=decl)
    {reg rt : Bank w} {last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory task.cube.n (Cube.Tally.selectorWidth task.cube.n task.cube.K task.cube.h) pub (H u).macros reg entryMem es rt last)
    (ready : DataReady pub W.dataInput) (records : (DataWriter.layout (readings pub) (readings W.dataInput)).output=task.cube.records)
    (source : src u=readings W.sharedInput)
    (templateFit : LocalRow.templateLimit task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s<2^w)
    (site : bf.team=u.val)
    (cap : ∀ pair, load (cablePair (NativeDemands.cableOrder N cell edgeID) (crossSrc N cell) (crossDst N cell) lab)
      (crossWidth N cell ∘ (NativeDemands.cableOrder N cell edgeID).symm) pair ≤ task.cube.header.blocks*(task.cube.h*task.cube.b)) :
    ∃ z : Returns (.seq LabelIndex.directoryProgram NativeIntervals.prepare) pub (H u).macros reg entryMem,
      let here := readings (U u).pub 0
      let mem := readings (v).owned.val.2.2
      let native := HostScatter.Layout.fromFrame here mem
      let prof := powerHeaderImage task.cube bf.dst (readings z.val.2.2)
      GroupWeights.PhysicalImage (weightLayout task.cube here decl.1.val) prof task.cube.header.blocks task.cube.b task.cube.K task.cube.h decl lab recv width₀ ∧
      (∃ scheduled, GroupWeights.ScheduleResult (weightLayout task.cube here decl.1.val) (teamLayout task.cube R) prof scheduled ∧
        CubeArena.DirectoryImage task.cube here controls decl.1 R prof scheduled (readings W.dataInput) ∧
        (TeamBudget.Layout.mk (R+1) X task.cube.teamTotals).Passes scheduled) ∧
      Padding.Returned task.cube decl.1 group u here w mem (fun k => readings z.val.2.2 ((il).widths+k)) ∧
      ∃ _ : native.ScheduledCables mem (task.cube.header.blocks*(task.cube.h*task.cube.b)) decl.1 (fun x => (group x).val),
        native.team=u.val ∧ native.count=task.cube.cables := by
  have rawRead := W.broadcast_of_pinned_decode write bf old fresh gates outputs width off ell controls inputBits claims pad raw R X
    room who q (decoded.trans receipt.observed.1.symm)
  obtain ⟨z,_,entry,_⟩ := writer.signed_pinned_host u dir N cell aux siteID edgeID portID F x net ids wireFit hk
    wordFit positive original live liveWidth bounds base origin gap before mid alphabet write img place fit hdr scratch originFits
    teams procs fields literal cells stride below room symbols handoff q receipt decoded W ready records source
  refine ⟨z,?_⟩
  intro here mem native prof
  obtain ⟨before₀,interval,intervalFit,fields₀,columns,low,row,_,physical⟩ :=
    signed_published_interval_rows task.cube dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
      original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs
      fields literal cells stride room below z.property
  let recovered := Scatter.Assignment.Routed.trueDeclaration task.cube.b task.cube.s q.1
  have image : GroupWeights.PhysicalImage (weightLayout task.cube head recovered.1.val) prof
      task.cube.header.blocks task.cube.b task.cube.K task.cube.h recovered lab recv width₀ := signed_published_weight_image task.cube dir N cell aux siteID edgeID portID F x net ids wireFit hk wordFit positive
    original live liveWidth bounds pub base origin gap before mid write img place fit hdr scratch originFits teams procs fields
    literal cells stride bf old fresh gates outputs width off ell controls (H u).macros reg inputBits claims pad X raw room z alphabet q rawRead
  have trueDecl : Scatter.Assignment.Routed.trueDeclaration task.cube.b task.cube.s q.1=decl := receipt.observed.1
  change recovered=decl at trueDecl
  rw [trueDecl] at image
  have axis : chosen task.cube.b task.cube.s q.1=decl.1 := congrArg Prod.fst trueDecl
  change NativeEntry task.cube here controls (chosen task.cube.b task.cube.s q.1) R prof published (readings W.dataInput) at entry
  rw [axis] at entry
  have hereEq : here=head := congrFun (congrArg readings (handoff.pub u)) 0
  have fixed : CubeAllocation.HostPointers task.cube head published := by
    intro idx member value operand
    exact room.boot.arenaOperand task.cube old fresh inputBits.length gates outputs width off ell operand
      (pointer_fit task.cube room.arena templateFit member operand)
  have cableCount : readings entryMem (head+7)=task.cube.cables := by
    obtain ⟨_,edges,_,_,_,_,_,_,_,_⟩ := signed_published_cable_rows task.cube dir N cell aux siteID edgeID portID F x
      net ids wireFit hk wordFit positive original live liveWidth bounds pub base origin gap before mid
      write img place fit hdr scratch originFits teams procs fields literal cells stride
    exact edges
  have teamWord : readings entryMem head=u.val := room.boot.team.trans site
  have entryHere := entry
  rw [hereEq] at entry
  have paid := SharedWriters.owned_argument_rows (a:=task) (f:=f) (q:=q) (ctl:=controls) (broadcast:=bf.dst) U active lab recv width₀ writer symbols handoff receipt u W ready records source
    N cell (signedChooserLayout task.cube head origin) (readings before₀) (readings z.val.2.2) rfl physical interval
    intervalFit fields₀ rfl columns rfl low fixed teamWord cableCount cap entry image
  obtain ⟨scheduled,schedule,remaining⟩ := entryHere.image
  have useSchedule := schedule
  rw [hereEq,←trueDecl] at useSchedule
  have budget := W.pinned_budget_on_return write bf old fresh gates outputs width off ell controls inputBits claims pad raw R X
    room z q.1 rawRead scheduled useSchedule
  rw [←hereEq] at image
  exact ⟨image,⟨scheduled,schedule,remaining,budget⟩,paid⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointArgumentAssembly

/-! # The complete argument charge on one actual supported team and pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM RoutingISA RoutingISA.Transmission RoutingISA.Evaluator RoutingISA.Evaluator.ScheduleClock Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows BorderVNP.Cube.TeamRowSources
open Scatter.Assignment FiniteEvaluator FiniteEvaluator.OpenSuffix Evaluator CellMacro.Generator CellDispatch DiagonalTallyCellReports
open scoped Classical

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {receive : ℕ → Fin (R+1)} {origin stride : ℕ}
    {hist : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
    {f : ReturnedDelivery G pin ext wire D pp lp receive origin stride hist pins} {g : SharedRows.Layout}
    {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {a : SignedTaskArena.Layout} {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (p : PinStart.JointPrefix id U)
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {group : Fin a.cube.header.d → Fin (R+1)}
    {Site E I A P : Type} [Fintype A] [Fintype P]
    {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    {template : DiagonalTallyPacketEmit.Frame} {count : ℕ}
    {X width publicDepth chunkDepth originalTeams parameters exponent description fixedTicks : ℕ}
    {profile assigned : ℕ → ℕ}
    {offsets ctl live ports bundles b : ℕ} {bundleOwner : Fin bundles → Fin a.cube.cells}
    {bundleHeader : Fin bundles → Packing.BottomReports.BundleHeader}

set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
local notation3 (prettyPrint := false) "owners" => greedyOwner R a.cube.b a.cube.s label recv incoming
local notation3 (prettyPrint := false) "family" => PinStart.ownedVisits (ar:=a.cube) U p

variable (u : Fin (R+1))
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "V" => PinStart.visits id U (p u)
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "ownedMem" => (V).owned.val.2.2
local notation3 (prettyPrint := false) "argMem" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "parts" => (argumentVisitsEquiv pub mac (V).reports.val.2.1 argMem).symm (V).arguments
local notation3 (prettyPrint := false) "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local notation3 (prettyPrint := false) "ws" => LocalRow.weightLayout a.cube head decl.1.val
local notation3 (prettyPrint := false) "ts" => LocalRow.teamLayout a.cube R
local notation3 (prettyPrint := false) "H" => a.openInputs u.val head offsets ctl live ports bundles b bundleOwner bundleHeader

/-- A returning argument phase reads the original route's literal pair words,
the owned interval rows, and the same sparse tasks and report directory as
its local continuation. The cost uses the two true source packet depths and
the complete original-power rectangle. -/
theorem SharedWriters.arguments_on_joint_prefix (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) a.cube.header.blocks a.cube.K a.cube.h decl group)
    (handoff : OwnedHandoff f g src a.cube decl group template id count family)
    {q : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) owners}
    (observed : ObservedOwned a.cube decl group family owners (f.receivedRows g group) q)
    (schedule : GroupWeights.ScheduleResult ws ts profile assigned)
    (image : GroupWeights.PhysicalImage ws profile a.cube.header.blocks a.cube.b a.cube.K a.cube.h decl label recv incoming)
    (pass : (TeamBudget.Layout.mk (R+1) X a.cube.teamTotals).Passes assigned)
    (copies : 1≤a.cube.K) (hw : 0<w) (descPositive : 1≤description)
    (fixedCost : (CubeConstants.install id).slots ≤ fixedTicks)
    (used : ℕ → ℕ) (padding : Padding.Returned a.cube decl.1 group u head w (readings ownedMem) used)
    (occupied : ∃ _ : (host).ScheduledCables (readings ownedMem) (a.cube.header.blocks*(a.cube.h*a.cube.b))
        decl.1 (fun z => (group z).val), (host).team=u.val ∧ (host).count=a.cube.cables)
    (ready : Ready H head (readings ownedMem) w) (fr : FragmentDirectoryInput pub argMem)
    (desc : LabelIndex.Layout) (after : ℕ → ℕ) (z axes : ℕ)
    (cableCount : desc.cableCount=a.cube.cables) (frCables : fr.layout.host.count=a.cube.cables)
    (frRows : fr.layout.count≤desc.deliveryCount) (frCells : fr.layout.cells≤desc.cells)
    (native : PinStart.SparseSource id U (p u)) {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (production : ProducedRoster a (H).control (readings (parts).1.val.2.2) places geom extra native.source)
    (S : SparseReportSources Site E I P a.cube decl label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent native.source fr.layout (readings argMem) (H).control (readings (parts).1.val.2.2))
    (cursor : ReportCursor) (seed : PreparedReportInput pub (V).controls.val.2.2 S.reportRows cursor description) :
    let input := PinStart.afterRoute id U (p u)
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      fixedTicks+
      argumentDirectory a.cube.cells bundles+32*descriptorTicks desc after z axes ws ts+
      (82*desc.cableCount+cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s width*(a.cube.alphabet^2+X+1))+
      cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  intro input
  obtain ⟨room,words,received⟩ := writer.received_on_joint_prefix U p symbols handoff u
  have legal : passesLengths a.cube.b a.cube.s q.1 decl := (passesLengths_iff ..).mpr observed.observed.1.symm
  have numbering : (fun z : Fin a.cube.header.d => assigned (a.cube.ownerBase+z.val))=fun z => (group z).val := by
    funext z
    exact (greedyOwner_stored schedule q.1 legal label recv incoming image z).trans (congrArg (fun h => (h z).val) observed.allocation)
  have tail := padding.tail
  have numeric : Padding.TailHeader decl.1 (fun z => (group z).val) (Function.Embedding.refl ℕ) u.val
      (Padding.Layout.fromFrame head (readings ownedMem)) (readings ownedMem) used a.cube.header.blocks a.cube.b a.cube.h a.cube.K a.cube.s :=
    ⟨tail.alphabet,tail.banks,tail.site,tail.owners,tail.widths,tail.triples⟩
  obtain ⟨cables,team,physicalCount⟩ := occupied
  rw [←numbering] at words received numeric cables
  have positive : 0<a.cube.h*a.cube.b := Nat.pos_of_mul_pos_left room.payload
  have cost := PinStart.arguments_source_clock (width:=width) id U u (p u) native a copies room schedule image positive room.alphabet pass hw descPositive
    desc after z axes words received used numeric team cables (physicalCount.trans cableCount.symm).le H ready le_rfl
    fr (frCables.trans cableCount.symm).le frRows frCells production S cursor seed
  rw [show (H).bundles.bundles=bundles from rfl] at cost
  exact cost.trans (by gcongr)

end TeamContraction

end BorderVNP
end Computability
end OAI

end
