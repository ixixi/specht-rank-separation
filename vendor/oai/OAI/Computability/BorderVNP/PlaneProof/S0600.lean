module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0590
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0576
public import OAI.Computability.BorderVNP.PlaneProof.S0590B
public import OAI.Computability.BorderVNP.PlaneProof.S0381
public import OAI.Computability.BorderVNP.PlaneProof.S0312
public import OAI.Computability.BorderVNP.PlaneProof.S0484
public import OAI.Computability.BorderVNP.PlaneProof.S0580
public import OAI.Computability.BorderVNP.PlaneProof.S0325

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointPublishedPinWriter

/-! # The admitted writer and scan on the published pin of a joint return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex Cube.MeanChoice Cube.Tally Directory.PrivateBank
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall TeamContraction JointHeader ProcessorSlots VPVNP.BurstRAM
open RoutingISA.CompactMachine
open scoped Classical

set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {w dim s p depth k b d : ℕ} (task : SignedTaskArena.Layout) (dir : Directory.Layout)
  (a : StartupArena) (u : Fin a.teams) (slot : ℕ) (packet : ReferencePacket w d) (other : Arg → Word w)
  (old : Fin 81 → Word w) (raw team subtotal fresh gates outputs width off ell origin gap : ℕ)
  (profile : List Bool) (claims : List (List Bool)) (pad : ℕ)
  (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
  {R : ℕ} (X : ℕ)
  {P : Type} [Fintype P] {bits : P → ℕ} (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
  (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin p)
  {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables p task.cube.cells depth k b σ) {x : σ → Bool}
  (original : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
  (liveWidth : ∀ q, bits (live q)=dir.block) (bounds : dir.DestinationBounds) {ad : AdviceLayout}

local notation "ar" => SignedTaskArena.Layout.cube task
local notation "B" => a.operands u slot packet
local notation3 (prettyPrint := false) "installedPub" => (B).bank (core (withDemandBase (task.routeBank a.frame other) a.next)
  origin (ar).cables (ar).cells)
local notation3 (prettyPrint := false) "control" => controlsBase origin (ar).cables (ar).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "tabs" => bases origin (ar).cables (ar).cells dir.entries
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (ar).cables (ar).cells
local notation3 (prettyPrint := false) "ext" => signedProfileExtension task old dir origin (ar).cables (ar).cells raw team subtotal
  fresh profile.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (profile++DeclarationBits.spelling word) claims) pad

local notation3 (prettyPrint := false) "supply" => Sum.elim (fun z : SuppliedWord N cell => z.1) (id : Fin task.cube.cells → Fin task.cube.cells)
local notation3 (prettyPrint := false) "sWidth" => Sum.elim (supplyWidth N cell) (fun _ : Fin task.cube.cells => gap)
local notation3 (prettyPrint := false) "sId" => reserveID (C := task.cube.cells) (suppliedID N cell edgeID portID)
local notation3 (prettyPrint := false) "host" => Sum.elim supply (cell ∘ original)
local notation3 (prettyPrint := false) "key" => numbered sId
local notation3 (prettyPrint := false) "sizes" => Sum.elim sWidth (fun _ : Fin dir.entries => dir.description)

local notation3 (prettyPrint := false) "rep" => NativeDemands.privatePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "liveRep" => NativeDemands.livePair N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "rr" => NativeDemands.rows N cell edgeID portID dir original live gap
local notation3 (prettyPrint := false) "recv" => NativeDemands.receiver N cell edgeID portID dir original live gap bounds
local notation3 (prettyPrint := false) "dataBits" => fun i : Fin (rr).length => (rr)[i.val].width
local notation3 (prettyPrint := false) "axis" => Fin.ofNat ((ar).n+1) (readCode ((ar).n+1) word.1)
local notation3 (prettyPrint := false) "decl" => Prod.mk axis (fun (p : Sym2 (Fin (ar).header.d)) (j : Fin ((ar).n+1)) =>
  readCode ((ar).header.cap+1) (word.2 p j))

variable {r t link inner n : ℕ} {Edge : Type} {machine : Wiring R r t d link inner n Edge}
    {pubs : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    {col : Fin d → Bool} {wire : Exterior R r link → Bool}
    (index : TableEntry task.cube.n task.cube.b task.cube.h task.cube.K task.cube.s → ℕ)
    (crew : ∀ i, BootedPinStart SparseExterior.driver machine pubs regs args col wire i)
    (tuple : PinStart.JointPrefix index (fun i => (crew i).start)) (i : Fin (R+1))
local notation3 (prettyPrint := false) "lib" => install SparseExterior.driver n (crew i).start.routines
local notation3 (prettyPrint := false) "f₀" => machine.transferFrame i (args i).header (args i).dst
local notation3 (prettyPrint := false) "initial" => processorMemory
  (machine.processorFields i col wire (args i).ibase (args i).hbase (args i).starbase) w
local notation3 (prettyPrint := false) "Full" => Returns (withStartup pinGeometry) (pubs i) lib (regs i) initial
local notation3 (prettyPrint := false) "sub" => (tuple i).1
local notation3 (prettyPrint := false) "pinRun" => (crew i).pins sub
local notation3 (prettyPrint := false) "used" => (crew i).used+traceCost (pinRun).val.1

include liveWidth in
/-- The actual booted pin and its seven-word directory scan suffice for admission.
The returned writer and its charge use the same output registers and memory as
that scan, starting at the dictionary entry of the original prefix. -/
theorem joint_published_pin_writer
    (net : CellAddressPhysical.Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k≤b) (hb : b≤w) (positive : 0<(ar).cells)
    (fields : 0<dir.fields)
    (tail : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pf : Pins.ProcessorFields (B).layout}
    (pubEq : pubs i=installedPub)
    (paths : (Fin (crew i).start.guessWidth → Bool) ≃ Full)
    (spells : ∀ v,(paths v).val.1.flatMap TeamRAM.Event.choices=List.ofFn v)
    (ret : Full) (digits : ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn sub)
    (kept : BootResidence (F:=pf) a u slot packet f₀ ad (pubs i) lib copy initial (regs i) sub ret.val.2.2)
    (pubRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap f₀ copy pf (pubs i) lib
      sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used (traceCost ret.val.1))
    (installed : packet.extension=ext) (dst : (f₀).dst=a.broadcastBase) (len : (copy).length=a.header) (operands : (B).Fits w)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings ret.val.2.2))
    (gapControl : ∀ i : Fin 28, readings ret.val.2.2 (control+i.val)=task.controls i.val)
    (span : a.next+7*dir.candidates≤origin) (controlLo : control+28≤(ar).header.header)
    (dimension : dir.teams=(B).layout.teams ∧ dir.processors=(B).layout.processors ∧
      dir.literal=(B).layout.literal ∧ dir.link=(B).layout.link)
    (room : Directory.ISA.wordBound (Directory.ISA.placementBound dir (tabs).privatePairs (tabs).livePairs (ar).cellStride)<2^w)
    (sh : (ar).header=geometryInputs fresh profile.length gates outputs width w (ar).header.d (ar).n (ar).header.blocks (ar).b (ar).h (ar).s)
    (two : 2≤(ar).header.d) (replay : (ar).ReplayRoom w a.frame)
    (teams : (ar).teams=R+1) (budget : (prev 0).val=X)
    (million : 1000000<2^w) (scaled : 1000000*X*(R+1)<2^w)
    (proc : 0<dir.processors)
    (rawSpace : 1000000*((ar).stop+3*dir.teams*(dir.processors*dir.literal))+2*(ar).stop<2^w)
    {α ξ : ℝ} (route : Diagonal.RouteTableInputs ar dir α ξ n w a.frame link)
    (envelope : LabelIndex.wordEnvelope (ar).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^w) :
    let label := meanPackedLabel N cell recv dataBits (List.finRange (ar).cells) (ar).n (ar).header.d (Nat.zero_lt_of_lt two)
    let mass := declarationWeight (ar).header.blocks (ar).b (ar).K (ar).h decl label recv dataBits
    let group := fun j : Fin (ar).header.d => TeamNative.owner R mass j.val
    let owner := fun c : ℕ => if h:c<(ar).cells then group (label ⟨c,h⟩ axis) else 0
    paths sub=ret ∧ declarationInRange word ∧
      broadcastAllowed R X (ar).header.blocks (ar).b (ar).K (ar).h label recv dataBits word ∧
    ∃ (epoch : Returns epochPlacement (pubs i) lib (pinRun).val.2.1 (pinRun).val.2.2)
      (published : Returns Directory.ISA.program (pubs i) lib epoch.val.2.1 epoch.val.2.2) (mid : Memory w)
      (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) (pubs i) lib
        (paths sub).val.2.1 (paths sub).val.2.2),
      let L := LabelIndex.layout a.frame (readings scan.val.2.2)
      epoch.val.2.2=mid ∧ published.val.2.2=Directory.ISA.publish mid (pubs i 0).val a.next rr ∧
      epoch.val.1.flatMap TeamRAM.Event.choices=[] ∧
      used+traceCost epoch.val.1+traceCost published.val.1≤traceCost ret.val.1+deliveryScanTicks dir.entries dir.teams dir.sites ∧
      scan.val.2=published.val.2 ∧ traceCost scan.val.1≤deliveryScanTicks dir.entries dir.teams dir.sites ∧
      ProfileRouteInputs pf f₀ (pubs i) (Pins.extendGuess sub) published.val.2.2 ∧
      pf.header.length=(pubs i 0).val ∧ (∀ count,TablePointers ((ar).table a.frame count) (readings published.val.2.2)) ∧
      Nonempty (SlottedWriter ar dir rep liveRep (B).layout (pubs i) mid a.next host key sizes) ∧
      SignedPrep.PinnedRawInput («ar»:=ar) (D:=dir) (pp:=rep) (lp:=liveRep) (pub:=pubs i) (slotted:=mid) (base:=a.next)
        f₀ prev fresh gates outputs width off ell control profile claims pad word R X ∧
      PublishedRowPlacement N cell recv dataBits (pubs i 0).val scan.val.2.2 ∧
      Nonempty (SignedPrep.HeaderWriterReceipt ar dir rep liveRep owner decl group (B).layout f₀ (pubs i) lib
        scan.val.2.1 scan.val.2.2) ∧
      L.cells=(ar).cells ∧ L.cableCount=(ar).cables ∧ L.deliveryCount=(rr).length ∧ L.labels=(ar).alphabet := by
  intro label mass group owner
  have normalizedKept : BootResidence (F:=pf) a u slot packet f₀ ad installedPub lib copy initial
      (regs i) sub ret.val.2.2 := by rw [←pubEq]; exact kept
  have normalizedRun : PublishedPin task dir N cell edgeID portID original live a u slot packet origin gap
      f₀ copy pf installedPub lib sub (pinRun).val.2.1 (pinRun).val.2.2 ret.val.2.1 ret.val.2.2 used
      (traceCost ret.val.1) := by rw [←pubEq]; exact pubRun
  let ref := NativeDemands.referenceBank N cell edgeID portID dir original live gap liveWidth
  have keys := NativeDemands.referenceBank_key N cell edgeID portID dir original live gap liveWidth
  have rcv := NativeDemands.receiver_val N cell edgeID portID dir original live gap bounds
  have fixed := signed_published_row_input task dir a u slot packet other old raw team subtotal fresh gates outputs
    width off ell origin gap profile claims pad word R X ret.val.2.2 N cell aux siteID edgeID portID F original live
    rep liveRep ref recv net ids wireFit hk hb positive liveWidth bounds fields tail sub lib (pinRun).val.2.1 (pinRun).val.2.2
    ret.val.2.1 used (traceCost ret.val.1) normalizedKept normalizedRun installed dst len operands img gapControl span controlLo
    dimension room sh two replay rfl teams budget million scaled proc rawSpace route envelope keys rcv
  rw [←pubEq] at fixed
  obtain ⟨epoch,published,mid,atEpoch,pubAt,empty,paid,sources,header,pointers,⟨writer⟩,input,placed,⟨scan,endState,time⟩,_,dims⟩ := fixed
  have memory := congrArg Prod.snd endState
  rw [←memory] at placed dims
  obtain ⟨eqn,valid,allowed,receipt⟩ := BootedPinStart.joint_published_admission index crew tuple i writer prev
    fresh gates outputs width off ell control profile claims pad word X input paths spells ret digits scan (memory.trans pubAt)
    N cell recv placed (Nat.zero_lt_of_lt two)
  subst ret
  exact ⟨rfl,valid,allowed,epoch,published,mid,scan,atEpoch,pubAt,empty,paid,endState,time,sources,header,pointers,
    ⟨writer⟩,input,placed,receipt,dims⟩

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarEarlyHistoryWidth

/-! # The initial physical network of an issued calendar history -/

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
set_option maxHeartbeats 5000000
attribute [local irreducible] Nat.clog Fintype.card Finset.univ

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


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val

local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "originalWire" => wiringWith (prog₁) (program₁) blank₁ (pins₁) (ℓ₁) (l+1) ec₁ (geo₁).fits
local notation "outside" => TeamScales.exterior ξ₁ r₁ (l+1)

/-- The native source rows on the initial physical wiring use the original
terminal block hosts. The sparse width of their crossings therefore fits the chosen
exterior clock. -/
theorem SignedCalendarAt.frozenEarlyHistoryWidth
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (history : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let state := stageAt[values,history]
    let before := (Shortening.Adaptive.flattenPack T₁ state.pack).layout
    let attached := GridHosts.attachedHosts originalWire Fintype.card_pos grid.count before
    let params : FieldExport.Params := ⟨R₁,r₁,(originalWire).program.length+(cutWidth (l+1)+extra₁),
      ℓ₁,GridHosts.inputBlockWidth r₁ (l+1) axes d₁,tiles⟩
    let net := FieldExport.finalLayout params attached
    let cell := fun v : net.Site => owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) (state.route.origin v))
    intercellWidth net cell ≤ 2*(R₁+1)*outside := by
  intro state before attached params
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁
    values x₁).trans (CellEntries.SewnTape.native_grid_installed (R:=R₁) (r:=r₁) (copies:=copies₁) (pins:=pins₁)
      order₁ position prog₁ program₁ blank₁ (geo₁).fits)
  have same := enrichedBlockHosts_attached originalWire axes d₁ order₁ position grid.count
    (plan₁).compiled.machine (seed₁[values]) installed history
  let literal := (blank₁).enrichedFree prog₁ program₁ (l+1) ec₁ ℓ₁
  have widths : (plan₁).SewnWidths grid.count ℓ₁ outside (1/2) :=
    (congrArg (fun link => (plan₁).SewnWidths grid.count link outside (1/2)) grid.link_eq).mp
      (routing.sewn header Q (plan₁)).choose_spec
  have sparse := (plan₁).frozen_signed_intercell_width prog₁ (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ literal grid.count widths history owners₁
  dsimp only [attached]
  rw [same]
  exact sparse.trans (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (by decide : 0<2)))

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedFrontWindow

/-! # Native demand rows and both front windows of the issued calendar history -/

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
set_option maxHeartbeats 1900000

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
local notation3 (prettyPrint := false) "dir₁" => freeDirectory (R₁) (r₁)
  ((tape₁).program.length+(cutWidth (l+1)+extra₁)) (ℓ₁) tiles (GridHosts.inputBlockWidth (r₁) (l+1) axes (d₁)) J₁ description


open Packing.Inherited Packing.Inherited.FrozenTape Shortening.PublicCapacity BorderVNP.Epoch.Round Cover
open EnrichedOuter Diagonal.CellEntries

attribute [local instance] portFintype
local notation3 (prettyPrint := false) "plan₁" => cal.seed.choose
variable {ord : Fin (l+1) × Bool ≃ Fin (2*(l+1))}
    {common : CommonField paid (φ ∘ cube.table) q l (stretch b.σ (l+1)) ord}
    (chart : AdvisedBranch common) [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    (reader : ChosenReader chart (b.physical.teamsPred (l+1)+1) (stretch b.ρ (l+1))
      (b.physical.multBits (l+1)) (b.physical.tally (l+1)) (b.physical.word (l+1))
      (adv (adviceScale b.σ b.ρ (l+1))+6))
    (chargeFit : reader.charge ≤ c*(adv (adviceScale b.σ b.ρ (l+1))+1)^charge)


local notation3 (prettyPrint := false) "program₁" => (withStartup (signedBody (cube.cubeID paid))).program
local notation3 (prettyPrint := false) "blank₁" => TimedProcessor.scaleData (signedProgram (cube.cubeID paid)).program
  (siteLibrary SparseExterior.driver) (fun _ : Fin 8 => some false) (geo₁)
  (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => false) (fun _ _ _ => false)
local notation3 (prettyPrint := false) "forward₁" => wiringWith prog₁ program₁ blank₁ pins₁ ℓ₁ (l+1) ec₁ (geo₁).fits
local notation3 (prettyPrint := false) "names₁" => (cal.frozenWitness).routedFine position
local notation3 (prettyPrint := false) "sites₁" => (Fintype.equivFin (names₁).Site).toEmbedding
local notation3 (prettyPrint := false) "edges₁" => (Fintype.equivFin (names₁).Edge).toEmbedding
local notation3 (prettyPrint := false) "ports₁" => (Fintype.equivFin (Fin (r₁) × Fin (publicWidth (tape₁)))).toEmbedding
local notation3 (prettyPrint := false) "tag₁" => ParseTable.signedLiteralCode (s:=size₁) ord
local notation3 (prettyPrint := false) "x₁" => fun _ : Unit => false

local notation3 (prettyPrint := false) "seed₁[" v "]" => (plan₁).frozenLeaf (tape₁) (order₁) position
  cal.frozenWitness tag₁ sites₁ edges₁ ports₁ v x₁
local notation3 (prettyPrint := false) "owners₁" => Fintype.equivFin (Cube D → Deck (EnrichedOuter.depth S (d₁+1) T₁+1))
local notation3 (prettyPrint := false) "free₁" => (blank₁).enrichedFree (prog₁) (program₁) (l+1) ec₁ ℓ₁
local notation3 (prettyPrint := false) "task₁" => cal.frozenTask grid qpos position chart reader chargeFit
local notation3 (prettyPrint := false) "stageAt[" v "," h "]" => ((packHistory (seed₁[v]) (plan₁).compiled.machine.epoch T₁).term h).val
local notation3 (prettyPrint := false) "netAt[" v "," h "]" =>
  FieldExport.finalLayout (fieldSewParams forward₁ axes d₁)
    (GridHosts.attachedHosts forward₁ Fintype.card_pos grid.count (Shortening.Adaptive.flattenPack T₁ (stageAt[v,h]).pack).layout)
local notation3 (prettyPrint := false) "cellsAt[" v "," h "]" => fun site : (netAt[v,h]).Site =>
  owners₁ (reduceMove (EnrichedOuter.depth S (d₁+1) T₁) ((stageAt[v,h]).route.origin site))
local notation3 (prettyPrint := false) "hostsAt[" v "," h "]" =>
  originalDescriptionRows (plan₁).compiled.machine (seed₁[v]) h dir₁ rfl (order₁)

open Packing.RoutingOutputs RoutingISA.Evaluator.ScheduleClock

local notation3 (prettyPrint := false) "initial₁" => reader.startupArenaWith (n:=l+1) (reg:=64)
  (prog₁) (a₁) (ℓ₁) (cal.frozenLayout chart reader chargeFit).header
local notation3 (prettyPrint := false) "located₁" => cal.locatedGateTable grid qpos position (initial₁)
local notation "X₁" => TeamScales.exterior ξ₁ r₁ (l+1)
local notation "cap₁" => SeedPlan.profileReserve r₁ (l+1)
local notation "ceiling₁" => geometryGateCeiling (8*(11920000+1500000+16008100*coeff+37)) (4*(E+2)) r₁ (l+1)
local notation3 (prettyPrint := false) "fixed₁" => (CubeConstants.install (cube.cubeID paid)).slots
local notation "args₁" => _root_.OAI.Computability.BorderVNP.Cube.Tally.argumentWidth cube.pred cube.b cube.h cube.copies cube.width
local notation "finish₁" => cubeCoefficient cube.pred cube.b cube.h cube.copies cube.width args₁
local notation "read₁" => _root_.OAI.Computability.BorderVNP.Cube.TeamRowClock.physicalCoefficient cube.pred cube.b cube.h cube.copies cube.width

local notation "public₁" => ⌈publicWork (cube.pred+1) scales.α r₁ (l+1) (R₁+1)⌉₊
local notation "local₁" => ⌈localWork (cube.pred+1) (E+2) scales.α ξ₁ r₁ (l+1) (R₁+1)⌉₊
local notation "route₁" => 512*(cube.pred+1+_root_.OAI.Computability.BorderVNP.Cube.Tally.selectorWidth cube.pred cube.copies cube.h+1)

attribute [local irreducible] Nat.clog Fintype.card Finset.univ

set_option maxHeartbeats 3600000 in
/-- On the original issued history, the seven-word directory and its actual post-publication
layout determine the core and preparation charges on the chosen calendar. -/
theorem SignedCalendarAt.frozenSites_issued_front_window
    (front : LocatedTableFrontAt cube b (E+2) fixed₁ finish₁ read₁ (l+1))
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,hist]
    let cell := cellsAt[values,hist]
    let old := hostsAt[values,hist]
    let dir := dir₁
    let task := task₁
    let ar := task.cube
    let tab := located₁
    let initial := initial₁
    let live := Function.Embedding.refl (Fin (R₁+1) × Fin tiles)
    let cost := uniformWindows r₁ (R₁+1) X₁ public₁ local₁ route₁ fixed₁ finish₁ read₁
    ∀ {ne np : ℕ} (edge : N.Edge ↪ Fin ne) (port : (Fin (R₁+1) × Fin tiles) ↪ Fin np)
      (axis : ℕ) (after : ℕ → ℕ),
      let layout := _root_.OAI.Computability.BorderVNP.Cube.LabelIndex.layout initial.frame after
      let rows := NativeDemands.rows N cell edge port dir old live task.p.privateGap
      layout.cells=ar.cells → layout.cableCount=ar.cables → layout.deliveryCount=rows.length → layout.labels=ar.alphabet →
      2048*(X₁+(R₁+1+1)^3+(rows.length+ar.header.d.choose 2)+r₁+1)≤cost.core ∧
        GeometryAdviceRate.ticks (tab.raw.reserve ceiling₁).size cap₁ tab.outputs w₁ w₁+
          beforeDirectory (R₁+1) dir.sites dir.entries+
          rawScheduleTicks ar initial.frame initial.broadcastBase axis R₁ rows.length after≤cost.before := by
  intro N cell old dir task ar tab initial live cost ne np edge port axis after layout rows hc he hr hl
  let pp := NativeDemands.privatePair N cell edge port dir old live task.p.privateGap
  let lp := NativeDemands.livePair N cell edge port dir old live task.p.privateGap
  have bound := cal.frozenSites_front_windows grid qpos position chart reader chargeFit (E+2) fixed₁ finish₁ read₁
    front routing pp lp axis after hc he hr hl
  have selected : scales.signedWindows (E+2) route₁ fixed₁ finish₁ read₁ (l+1) r₁ = cost := by
    dsimp only [cost,EpochScales.signedWindows]
    rw [(b.sizes (Nat.succ_pos l)).1]
  rw [←selected]
  exact bound

set_option maxHeartbeats 3600000 in
/-- The same physical stride bounds each cell's private tail and the global original-row
scan. The live and private pair addresses used by the scan fit the hardware word. -/
theorem SignedCalendarAt.frozenSites_issued_placement_bounds
    (routing : LocatedFrozenRoutingAt cube b φ q adv c charge (l+1))
    (values : (seedBundle (tape₁) axes d₁ (order₁) position copies₁).Tables F)
    (hist : (packHistory (seed₁[values]) (plan₁).compiled.machine.epoch T₁).Index) :
    let N := netAt[values,hist]
    let cell := cellsAt[values,hist]
    let old := hostsAt[values,hist]
    let dir := dir₁
    let task := task₁
    let ar := task.cube
    let tab := located₁
    let initial := initial₁
    let origin := Allocation.dest (initial.next+7*dir.candidates) cap₁ ceiling₁ tab.outputs w₁
    let pl := privateLayout initial.frame origin ar.cables ar.cells dir.entries dir.description task.p.privateGap
    let ports := bases origin ar.cables ar.cells dir.entries
    (∀ c, Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+
      (∑ j, if cell (old j)=c then dir.description else 0)≤ar.cellStride) ∧
      (∀ c, Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+dir.entries*dir.description≤ar.cellStride) ∧
      controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)+8<2^w₁ ∧
      Directory.ISA.wordBound (Directory.ISA.placementBound dir pl.raw ports.livePairs ar.cellStride)<2^w₁ := by
  intro N cell old dir task ar tab initial origin pl ports
  have loads : (plan₁).SewnCellLoads grid.count ℓ₁ := by rw [←grid.link_eq]; exact grid.cellLoads _ _
  have installed := ((plan₁).frozen_leaf_installed tape₁ order₁ position cal.frozenWitness tag₁ sites₁ edges₁ ports₁ values x₁).trans
    (SewnTape.native_grid_installed order₁ position prog₁ program₁ blank₁ (geo₁).fits)
  have aligned := enrichedBlockHosts_attached forward₁ axes d₁ order₁ position grid.count (plan₁).compiled.machine (seed₁[values]) installed hist
  have prepared := (plan₁).frozen_signed_placement_extents prog₁ (geo₁).fits cal.frozenWitness position tag₁
    sites₁ edges₁ ports₁ values x₁ free₁ grid.count loads hist owners₁ old
    (fun n small => grid.placementSpan ((l+1)^2) n le_rfl small)
  have cells (c) : (Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+
      (∑ j, if cell (old j)=c then dir.description else 0)≤ar.cellStride) ∧
      Packing.CellAddresses.suppliedSize N cell c+task.p.privateGap+dir.entries*dir.description≤ar.cellStride := by
    dsimp only [N]
    rw [aligned]
    exact prepared c
  obtain ⟨_,_,ctl,words,_⟩ := cal.locatedGateTable_routing grid qpos position chart reader chargeFit routing
  have headerFit : ar.header.header<2^w₁ := (cal.frozenControlFormats grid qpos position chart reader chargeFit).2.2.1
  rw [tab.reserved_size] at ctl words
  refine ⟨fun c => (cells c).1,fun c => (cells c).2,?_,words⟩
  have fields : controlsBase origin ar.cables ar.cells dir.entries (dir.teams*dir.sites)+37≤ar.header.header := ctl
  omega

end Diagonal

end BorderVNP
end Computability
end OAI

end
