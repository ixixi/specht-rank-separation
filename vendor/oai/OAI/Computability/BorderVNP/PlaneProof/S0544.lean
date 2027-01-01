module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0530B
public import OAI.Computability.BorderVNP.PlaneProof.S0538
public import OAI.Computability.BorderVNP.PlaneProof.S0537
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0454
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0194
public import OAI.Computability.BorderVNP.PlaneProof.S0539

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedFrozenInverseRanks

/-! # Complete descriptor inverse ranks and extent on an original frozen history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Shortening.PublicCapacity
open Shortening.PreparedBins
open Packing.PhysicalEpochs
open Packing Packing.DeckGrid Packing.Inherited Packing.Inherited.FrozenTape Packing.Inherited.WorkWords
open Diagonal.ExternalSew TeamContraction ParseBatch ParseBatchVerifier Prewire VPVNP VPVNP.ParseGrammar
open EnrichedOuter TeamScales VPVNP.VerifierNetwork
open TerminalCells FieldExport GridHosts Diagonal.ExternalSew.RowTrace Packing.CellAddressCircuit Packing.SewnField
open scoped Classical BorderVNP.Epoch.Cube
open CellPacketGeometry CellPacketGeometry.History CellPacketGeometry.History.Native CellPacketGeometry.LiveWords
open Packing.CellAddresses Packing.CellAddressPhysical Packing.RoutingOutputs CellSparse.Packet SiteWords
set_option quotPrecheck false
open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator ParseBatchSort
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
local notation3 (prettyPrint := false) "a₀" => Boundary.seedState S G d order position copies table geom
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
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0467 (select_id)

variable (dir : Directory.Layout) (sitePos : 0 < (boundaryShape S (d+1) T).sites)
    (cellPos : 0 < cells) (ownerFits : k ≤ packetWidth)
local notation "H₁" => boundaryShape S (d+1) T
local notation "J₁" => (fan S)^T*tiles
local notation "live₁" => (R+1)*tiles
local notation "actualShape" => (⟨(H₁).sites,(H₁).edges+(p₁).slots⟩ : Shape)
local notation3 (prettyPrint := false) "publicDir" => {dir with sites := tiles, entries := J₁}
local notation3 (prettyPrint := false) "boxes₁" => scheduledBoxes publicDir rfl number sitePos
local notation3 (prettyPrint := false) "old₁" => (originalPins sitePos offs : Fin J₁ → Fin (H₁).sites)
local notation3 (prettyPrint := false) "roles₁" => (⟨(s₁).rows.site,edge₁⟩ : Rows actualShape finalN)
local notation3 (prettyPrint := false) "channels" => (groupedGridRows G axes d order position copies).edge
local notation "groups" => Equiv.toEmbedding (Equiv.refl (Fin tiles))
local notation3 (prettyPrint := false) "body₁" => fun j : Fin J₁ => W.seedStored position tag sites edges ports channels groups
  (order (finProdFinEquiv.symm j).2)
local notation3 (prettyPrint := false) "occupied₁" => fun i => oldWire (FinalTies.sewnPresent p₁ FinalTies.routePresent i)
local notation3 (prettyPrint := false) "keep₁" => Retained.Terminal.saved (X := σ) (reserve := reserve) epochFormat

variable {qbits tagCap control : ℕ} (arena stride gap desc gadgets digits : ℕ)
    (controls : Fin control → Fin (2^packetWidth))
local notation3 (prettyPrint := false) "final₁" => FinalTies.tieSchema ((H₁).edges+(p₁).slots) live₁ packetWidth
local notation3 (prettyPrint := false) "priv₁" => FinalReports.Spare.priv (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "reports₁" => FinalReports.Spare.reports (C:=cells) (g:=gadgets) (digits:=digits) (E:=Fin J₁)
local notation3 (prettyPrint := false) "signed₁" => SignedFields.liveFrame F₂ boxes₁ old₁ arena stride gap desc gadgets digits
local notation3 (prettyPrint := false) "feeds₁" => Terminal.feeds (s:=actualShape) F₂ occupied₁ (fun _ => true) boxes₁ hist₁ signed₁ (.inr true)
variable (hs : ∀ j, (((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).tags j).length≤tagCap) (hf : ∀ j, ((FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth).tags j).length≤tagCap)
    (keyFits : 60*logWidth r n≤qbits) (sitesFit : (boundaryShape S (d+1) T).sites<2^qbits)
    (keysFit : cells+1<2^k) (sw : ∀ j, ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))).width j≤packetWidth)
local notation3 (prettyPrint := false) "tpl₁" => template scp final₁ boxes₁ hs hf priv₁ reports₁
local notation3 (prettyPrint := false) "ptr₁" => (fun i : Fin J₁ => Sum.inl (Sum.inr i) : Fin J₁ → (tpl₁).Fields)
variable (pad : (roster (boundaryShape S (d+1) T).sites ((ProgramSchemas.epoch S (d+1) (60*logWidth r n) (Boundary.seedFormat G order position copies) T).schema.append
      (Sewn.schema (2*(boundaryShape S (d+1) T).edges+6*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) (60*logWidth r n))) (FinalTies.tieSchema ((boundaryShape S (d+1) T).edges+4*(R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d)
      ((R+1)*GridHosts.tileCount (Fintype.card (Cube D)) d) packetWidth)).length<2^qbits)
    (dest hdr : ℕ)
local notation3 (prettyPrint := false) "at₁" => Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ control
local notation3 (prettyPrint := false) "packet₁" => (feeds₁).ordered scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
  (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
local notation3 (prettyPrint := false) "out₁" => frozenPacketEmitter (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls
  hs hf keyFits sitesFit keysFit sw pad dest hdr
local notation3 (prettyPrint := false) "read₁" => Sum.elim ((source₂).eval input₁) saved₁
local notation3 (prettyPrint := false) "cell₁" => TerminalTable.cell F₂ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "bit₁" => TerminalTable.bitStart F₂ ((source₂).eval input₁)
local notation3 (prettyPrint := false) "box₁" => TerminalTable.boxStart F₂ boxes₁ cellPos ((source₂).eval input₁)
local notation3 (prettyPrint := false) "args₁" => (feeds₁).arguments read₁
local notation3 (prettyPrint := false) "directory₁" => directory scp final₁ boxes₁ hs hf priv₁ reports₁
  args₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁
local notation3 (prettyPrint := false) "field₁" => fun (i : Fin (roster (H₁).sites scp final₁).length) =>
  scalarArgs (cap := tagCap) scp final₁ ((hist₁).eval read₁) ((feeds₁).binding.eval read₁) bit₁ box₁ ((roster (H₁).sites scp final₁).get i)

/-- The actual signed packet's grouped cell directory on this original
frozen history. It includes the native private, report and placed code fields. -/
noncomputable def frozenIssuedDirectory :
    SiteWords.Directory (Fin (roster (H₁).sites scp final₁).length) (Fin J₁) (cells+1) := directory₁

local notation3 (prettyPrint := false) "attachedProgram[" h "]" => sewnPrograms N₀ lane₁ (h).bundle
  (fun _ : FreeBlock R tiles => g₁) (freeLane hg (gridRoom actual Fintype.card_pos)) (h).groupOwner
    ((h).groupAligned hg (gridRoom actual Fintype.card_pos)) (s₁).rows.edge oldPort edge₁ port₁ prior₁

include pw room hook in
/-- The actual published private width at this ordinal is the width of the
original enriched network, after transporting its complete site programs,
including those of all retained old sites. -/
theorem frozen_enriched_directory_width
    (installed : (seed₀).val.pack.layout=(wiredGrid actual axes d order position).groupedRepeat
      (fun _ : Fin tiles => g₁) order copies)
    (sizeFit : ∀ c, guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c < 2^packetWidth)
    (c : Fin cells)
    (countRoom : guessedSize finalN cells₁ c+siteSize finalN cells₁ c (fun v => (rawState v).program.size)
      +suppliedSize finalN cells₁ c+gadgets*digits ≤ 2^packetWidth) :
    let N := enrichedSewnLayout actual axes d order position count (compiled).machine seed₀ installed q
    let ps := enrichedSewnPrograms actual axes d order position count (compiled).machine seed₀ installed oldPort hp₁ q prior₁
    (directory₁).privateWires c.castSucc=externalBase N cells₁ c (fun v => (ps v).program.size) := by
  intro N ps
  have emitted := plan.frozen_private_extent G order position W tag sites edges ports table x wr hm seeds number
    widths ord fit actual count cellNumber vf cf hg short pw extend room hook q dir sitePos cellPos arena stride gap
    desc gadgets digits hs hf sizeFit c countRoom
  let attach := h₁
  let retained := enrichedBlockHosts actual axes d order position count (compiled).machine seed₀ installed q
  have same : attach=retained :=
    enrichedBlockHosts_attached actual axes d order position count (compiled).machine seed₀ installed q
  apply emitted.1.trans
  change externalBase (finalLayout p₁ attach) cells₁ c (fun v => ((attachedProgram[attach]) v).program.size) =
    externalBase (finalLayout p₁ retained) cells₁ c (fun v => ((attachedProgram[retained]) v).program.size)
  rw [same]

variable (bankLayout : CellBanks.Layout) (bundleBits : ℕ) (shapes : Fin ((fan S)^T*GridHosts.tileCount (Fintype.card (Cube D)) d) → BottomReports.BundleSort.Shape)
local notation3 (prettyPrint := false) "banks" => ({bankLayout with cells := cells} : CellBanks.Layout)
local notation3 (prettyPrint := false) "bankValid" => VPVNP.VerifierNetwork.Frame.initial (fun _ : Unit => Sum.inr true)
local notation3 (prettyPrint := false) "bankSource" => BottomReports.BundleSort.source cells bundleBits
  (BottomReports.BundleSort.geometryHeaders F₂ old₁ desc (BottomReports.BundleSort.bankConfig banks gap bankValid) shapes)
local notation3 (prettyPrint := false) "packetSize" => signedGridOutputCount ((H₁).edges+4*(R+1)*tiles) cells J₁ live₁
  control (Total (tpl₁).publicDepth (tpl₁).chunkDepth)
local notation3 (prettyPrint := false) "fullSize" => packetSize+(2^bundleBits+2^bundleBits)
local notation3 (prettyPrint := false) "fullEmit" => frozenPacketWithBundles (reserve := reserve) S G order position σ actual
  count cellNumber vf cf hg short extend dir number sitePos ownerFits arena stride gap desc gadgets digits controls hs hf
  keyFits sitesFit keysFit sw pad dest hdr bankLayout bundleBits shapes

/-- Every inverse descriptor rank in the complete padded sort is directly
read on this frozen return. Its two banks, including all unused ordinals,
lie in the emitted public output before the signed cube header. -/
theorem frozen_bundle_descriptor_inverse (fixed : control=37) (wide : 2^(tpl₁).chunkDepth≤2^packetWidth)
    {hw guess timeBound : ℕ} {code : Code} {pub : Arg → Word hw} {mac : TeamOpcode.Macros hw 8}
    {bank : RoutingISA.Bank hw} {mem : Memory hw} {ok : Prop} {resident : (Fin guess → Bool) → Memory hw → Prop}
    (wfit : packetWidth≤hw)
    (paths : ProfilePaths code guess pub mac bank mem ok timeBound dest (emittedWords aug (broadcastOrder (fan S) widths ord T)
      fit fullEmit x code₁) resident) (run : Returns code pub mac bank mem) :
    let dirs := frozenPacketDirectories tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits
    (∀ i : Fin dirs.padded, readings run.val.2.2 (dirs.sorted+(dirs.padded+i.val))<dirs.padded) ∧
      dirs.sorted=descriptorBank at₁ (tpl₁).publicDepth ∧ dirs.padded=2^(tpl₁).chunkDepth ∧
      dirs.stops=cells+1+(Schema.coords ((directory₁).referenceRows ptr₁).length).length ∧
      dirs.sorted+2*dirs.padded≤dest+fullSize := by
  intro dirs
  have split := ProfilePaths.split_headerBanks aug (broadcastOrder (fan S) widths ord T) fit x code₁ out₁ source₂
    banks F₂ old₁ desc gap shapes bankValid paths
  have output := (plan.frozen_prepared_words G order position W tag sites edges ports table x wr hm number widths ord fit actual
    count cellNumber vf cf hg short extend q dir sitePos ownerFits arena stride gap desc gadgets digits controls hs hf keyFits
    sitesFit keysFit sw pad dest hdr wfit split.1 run).2.2.2
  let lim := descriptorBank at₁ (tpl₁).publicDepth+2^(tpl₁).chunkDepth
  have ranks := (feeds₁).descriptor_room scp final₁ boxes₁ hs hf priv₁ reports₁ keyFits keyFits sitesFit
    (Nat.lt_trans (Nat.lt_succ_self cells) keysFit) sw (fun _ => le_rfl) (fun _ => Fin.last cells) ptr₁ pad at₁ hdr
    read₁ (readings run.val.2.2) wide lim le_rfl output
  have loc := frozenPacketDirectories_locations tpl₁ dest ((H₁).edges+(p₁).slots) J₁ live₁ bundleBits
  have baseEq : at₁=Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37 :=
    congrArg (Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁) fixed
  have sortBase : dirs.sorted=descriptorBank at₁ (tpl₁).publicDepth := baseEq ▸ loc.1
  have refs := directory_reference_count scp final₁ boxes₁ hs hf priv₁ reports₁ args₁ ((hist₁).eval read₁)
    ((feeds₁).binding.eval read₁) cell₁ bit₁ box₁ ptr₁
  refine ⟨?_,sortBase,loc.2.1,?_,?_⟩
  · intro i
    rw [sortBase]
    exact (ranks i).1
  · rw [refs,Schema.coords_length]
    exact loc.2.2.1
  · have payload : dirs.bundlePayload=dest+packetSize :=
      loc.2.2.2.1.trans (congrArg (fun c : ℕ => dest+signedGridOutputCount ((H₁).edges+(p₁).slots)
        cells J₁ live₁ c (Total (tpl₁).publicDepth (tpl₁).chunkDepth)) fixed.symm)
    have endOfSort : dirs.sorted+2*dirs.padded=dirs.bundlePayload := by
      change descriptorBank (Retained.packetBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁ 37) (tpl₁).publicDepth +
        2*2^(tpl₁).chunkDepth = controlsBase dest ((H₁).edges+(p₁).slots) cells J₁ live₁+37+Total (tpl₁).publicDepth (tpl₁).chunkDepth
      simp only [descriptorBank,Retained.packetBase,Total]
      omega
    rw [endOfSort,payload]
    exact Nat.add_le_add_left (Nat.le_add_right packetSize _) dest

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootedLeadPacket

/-! # Lead reader input at the actual joint-header boot and supported positive prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins ProcessorSlots

/-- Selecting the positive branch updates register ten. Every saved
register read by the broadcast frame and the full boot memory agree. -/
theorem BootHeaderState.branchRegister {w d : ℕ} {l : Pins.Layout} {F : ProcessorFields l} {f : BroadcastFrame}
    {A : AdviceLayout} {ref : ReferencePacket w d} {pub : Arg → Word w} {hdr : List Bool} {s : Bank w} {m : Memory w}
    (h : BootHeaderState F f A ref pub hdr s m) (flag : Word w) :
    BootHeaderState F f A ref pub hdr (Function.update s 10 flag) m := by
  refine ⟨h.input,h.frame,h.core,h.extension,h.entry,h.reference,h.header,?_⟩
  simpa [BroadcastFrame.Stable,readings,Function.update] using h.registers

end TeamContraction.JointHeader

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {e : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField e aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult w psize pc routines a link n ec : ℕ} (reader : ChosenReader chart (R+1) r mult w w psize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (L : Routing.WireLayout (R+1) r link)
    (sa : Fin (R+1) → SignedTaskArena.Layout) (cable plan : Fin (R+1) → ℕ)
    (extension : Fin (R+1) → Fin 81 → Word w)
    (dir : Packing.Directory.Layout) (bootStripe geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin dir.entries → Fin dir.description → Bool)
local notation "bits" => (pairedTableParameters (k+1) s+2)*psize
local notation "Q" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) psize w (e.Entry ⊕ ι))
local notation3 (prettyPrint := false) "N" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))

/-- Install the ordinary and packed operands first, then read the packet at
the actual positive program's memory. The selected row is the spelling of
this native prefix's own pin guesses. -/
noncomputable def ChosenReader.leadPacketOfBootedSource {x b h j z : ℕ}
    (id : TableEntry x b h j z → ℕ) (gen : Fragment IO) (col : Fin bits → Bool)
    (ext : Exterior R r link → Bool) (header : List Bool) (positiveHeader : 0 < L.header)
    (copies : reader.packetBitCount ≤ r) (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst) :
    let A := reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
    let starts := fun u : Fin (R+1) => (sa u).entry w Q N reader.gates
    let values := fun u : Fin (R+1) => (sa u).valuation w
    let totals := fun u : Fin (R+1) => (sa u).tallyBits
    let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extension u)
    let ordinary := withOrdinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    let site := reader.startupSitesWith physical P ordinary place fit dir bootStripe geom bootBits geomBits strings L.header
    let W := wiringWith physical P site bits link n ec fit
    let pack := fun u : Fin (R+1) => reader.packetAt (place u)
    let off := adviceOffsetWith physical r 32 64 w n
    let args := fun u : Fin (R+1) => A.unitAddresses off (pack u)
    let star := (args 0).starbase
    let f := W.transferFrame 0 L.header A.broadcastBase
    ∀ B : BootedPinStart gen W site.publicWords site.registers args col ext 0,
      ∀ next : PositiveContinuation id gen n (site.publicWords 0) B.start.routines B.start.bank B.memory B.pins B.used limit,
      let T := next.team burst cap B.frameFit
      ∀ p : T.Prefix,
      BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f (args 0).advice (pack 0)
        (site.publicWords 0) header B.out B.memory →
      A.next < 2^w → (sa 0).endAddress w Q N reader.gates < 2^w →
      ReaderKept A (6+3*reader.gates+Q) bits B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      reader.LeadPacketAt (sa 0) A W T p p.1 col := by
  intro A starts values totals place ordinary site W pack off args star f B next T p stored ceiling endRoom kept
  have bounds := reader.chosen_packet_pin_bounds physical P site fit values starts totals extension L 0 positiveHeader copies ceiling
  have boot := stored.branchRegister (B.memory (W.transferFrame 0 (args 0).header (args 0).dst).dst)
  have inputs := SignedTaskArena.joint_ordinary S sa A cable plan (fun _ => Q) (fun _ => N) (fun _ => reader.gates)
    (reader.siteOperandsWith physical P ordinary place fit L.header) dir (freeStartWith physical r 32 64 w n)
    pack bootStripe geom bootBits geomBits strings 0
  exact ⟨extension 0,star,ext,f,off,A.copied,header,boot,(B.outputs p.1).1,inputs.2.2.2.2.2,
    bounds.1,bounds.2.1,bounds.2.2.1,bounds.2.2.2.1,bounds.2.2.2.2.1,bounds.2.2.2.2.2.1,
    bounds.2.2.2.2.2.2,endRoom,kept⟩


/-- Transport the real lead packet across the decoded pin spelling of a
reconstructed physical prefix. Only the lead team chooses these bits, so
applying the joint pin wiring to its inverse yields exactly the requested row. -/
def ChosenReader.LeadPacketAt.decodedRow {x b h j z sites t wires length : ℕ} {Edge : Type}
    {id : TableEntry x b h j z → ℕ} {gen : Fragment IO} {team : PositiveTeam id gen n w} {phase : team.Prefix}
    {l : SignedTaskArena.Layout} {A : StartupArena} {W : Wiring R sites t bits link wires length Edge}
    {row src col : Fin bits → Bool} (data : reader.LeadPacketAt l A W team phase row col)
    (ib hb sb : Fin (R+1) → ℕ)
    (digits : List.ofFn row=List.ofFn ((W.jointGuess ib hb sb).symm src 0)) :
    reader.LeadPacketAt l A W team phase src col := by
  have lead : (W.jointGuess ib hb sb).symm src 0=src := (W.jointGuess ib hb sb).apply_symm_apply src
  exact (List.ofFn_injective digits |>.trans lead) ▸ data

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReferenceFrame

/-! # A single calibrated route layout for every exterior at the chosen declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

/-- One actual return on the reference exterior fixes link widths and both
relay loads. Every other exterior sharing this header installs its own native
writer without a further choice of wire layout. -/
noncomputable def PreparationFrame.ofReferenceWriters
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    PreparationFrame G wire ar decl header pin pub mac reg mem := by
  exact PreparationFrame.ofCompleteWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
    pub mac reg mem epoch published endReg out events W empty done teams fit.teams calibrated.widths
    (fit.tables pp lp).1 fit.ceiling calibrated.rowFit calibrated.capacity fit.frameBefore base pointers sources inputRoom
    subRoom frameFit cell key bits placement bounds slabs processors literal copied

/-- Physical addressing and memory readback of the selected writer on its
own exterior. The schedule includes exactly its epoch, directory publication
and ordered group scan. -/
structure PreparationFrame.WriterProjection (F : PreparationFrame G wire ar decl header pin pub mac reg mem) : Prop where
  table : F.tab=tab
  slot : F.row=row
  directory : F.dataDir=D
  privatePairs : F.privatePlacement=pp
  livePairs : F.livePlacement=lp
  owned : F.cellOwner=owner
  origin : F.origin=ar.cellBank
  stride : F.stride=ar.cellStride
  destination : F.destination=dst
  input : F.inputBase=ib
  column : F.columnBase=hb
  reference : F.referenceBase=sb
  guesses : F.guess=guess
  shared : F.rows=rows
  groupNumber : F.group=group
  anchor : F.anchor=0
  image : ∀ x u,F.source x u=readings (W x u).sharedInput
  stages : ∀ x u,F.schedule x u=SignedPrep.returnedSchedule (epoch x u) (published x u) (W x u)

set_option maxHeartbeats 1500000 in
/-- The actual reference-calibrated preparation exports the source memory,
schedule and every static field used by the later readback. No second
writer or new choice of a schedule is involved. -/
theorem PreparationFrame.reference_sources
    (empty : ∀ x u, (epoch x u).val.1.flatMap TeamRAM.Event.choices=[])
    (done : ∀ x u, ReturnedWriters ar D pp lp owner decl group (PL u) (W x u))
    {α ξ : ℝ} {n₀ : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ n₀ w frame link)
    (teams : R+1=ar.teams)
    {reference : Exterior R r link → Bool} {referencePub : Fin (R+1) → Arg → Word w}
    {referenceMem : Fin (R+1) → Memory w}
    (calibrated : SharedRoutePrepared G pin reference wire D pp lp owner ar.cellBank ar.cellStride tab row
      referencePub referenceMem dst ib hb sb guess)
    (base : ∀ x u, (pub x u 0).val=frame)
    (pointers : ∀ x u, TablePointers tab (readings (published x u).val.2.2))
    (sources : ∀ (x : X) u, ProfileRouteInputs (G.processorFields u pin x.val (ib u) (hb u) (sb u))
      (BF u) (pub x u) (guess u) (published x u).val.2.2)
    (inputRoom : ∀ (x : X) u, (G.processorFields u pin x.val (ib u) (hb u) (sb u)).header.length ≤ frame)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count ≤ ar.header.header)
    (frameFit : ∀ x u, (BF u).Fits w (pub x u 0).val)
    {I : Type*} [Fintype I] (cell : I → Fin ar.cells) (key : I ↪ ℕ) (bits : I → ℕ)
    (placement : Packing.Directory.BankPlacement D pp lp I cell key bits) (bounds : D.DestinationBounds)
    (slabs : ∀ c, Packing.Directory.DataSlabs.size cell bits c ≤ ar.cellStride)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t)
    (copied : ∀ x : X, ReturnedHeaders G pin x.val wire w) :
    let F := PreparationFrame.ofReferenceWriters G wire ar D pp lp owner decl group frame header len pin guess dst ib hb sb
      pub mac reg mem epoch published endReg out events W empty done fit teams calibrated base pointers sources inputRoom
      subRoom frameFit cell key bits placement bounds slabs processors literal copied
    PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
      epoch published endReg out events W F := by
  intro F
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
