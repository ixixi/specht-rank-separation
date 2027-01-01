module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0562
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0424B
public import OAI.Computability.BorderVNP.PlaneProof.S0546B
public import OAI.Computability.BorderVNP.PlaneProof.S0562B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0540B
public import OAI.Computability.BorderVNP.PlaneProof.S0521B
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0455

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPinnedRawInput

/-! # Computing the raw finite schedule inputs from the reached publication -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA RoutingISA.Evaluator RoutingISA.LocalRow CubeHeaderInstall
open TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

variable {R r lit link inner n w nt ng o : ℕ} {Edge : Type} {Q Γ : Type} {K : Type*} [Field K]
    (G : Wiring R r lit 0 link inner n Edge) (u : Fin (R+1)) (ext : Exterior R r link → Bool)
    (ib hb sb header dst : ℕ) (pub : Arg → Word w) (bank : Bank w)
    (lib : Fin 8 → TeamSite.Macro Q Γ nt ng) (ret : FieldProcessor.Returns Q Γ K nt 8) (fuel : ℕ)

local notation "wf" => Wiring.transferFrame G u header dst
local notation "pf" => Wiring.processorFields G u (Fin.elim0 : Fin 0 → Bool) ext ib hb sb
local notation "mc" => TeamSiteEvents.macros lib fuel

/-- The actual returning geometry processor retains the copied bit string,
all signed extension words, and the native team ID before private placement.
These are the inputs to the label-arena bound on the published table. -/
theorem FrontReceipt.geometry_boot {count pinClock fresh origin : ℕ} {extension : Fin 81 → Word w}
    {copy : List Bool} {words : Fin o → ℕ} {z : Returns profileFront pub mc bank (processorMemory pf w)}
    (receipt : FrontReceipt G u ext ib hb sb header dst pub bank lib ret fuel z count extension copy pinClock fresh origin words)
    (frameEnd : (pub 0).val+112 ≤ dst) (indexStart : dst ≤ ib) (liveStart : dst ≤ hb)
    (endBank : ib+(G.pinLayout u ib hb sb).count ≤ fresh) :
    BootPins pub wf extension copy z.val.2.2 := by
  obtain ⟨inputs,_,read⟩ := receipt.route_sources G u ext ib hb sb header dst pub bank lib ret fuel
    frameEnd indexStart liveStart endBank
  exact ⟨inputs.broadcast.1,inputs.broadcast.2.1,inputs.broadcast.2.2.2.2.2.2,read,receipt.headerAt⟩

end FiniteDiagonal

namespace RoutingISA.Evaluator

open Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.LabelIndex
open RoutingISA.LocalRow CubeHeaderInstall TeamContraction TeamContraction.JointHeader VPVNP.BurstRAM
open PackedHistoryCircuit RoutingOutputs FiniteDiagonal

variable {W e s n d k b : ℕ} {pub : Arg → Word W} {f : BroadcastFrame} (task : SignedTaskArena.Layout)
    (old : Fin 81 → Word W) (dir : Directory.Layout)
    (fresh gates outputs width off ell raw team subtotal : ℕ) (historyBits : List Bool)
    (claims : List (List Bool)) (pad : ℕ) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (R X origin next gap : ℕ) (start mid : Memory W)
    {P : Type} [Fintype P] {bits : P → ℕ} (N : Network e P bits) (cell : N.Site → Fin task.cube.cells)
    (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin task.cube.cables) (portID : P ↪ Fin n)
    {σ : Type*} [Fintype σ] (F : Fields s task.cube.cables n task.cube.cells d k b σ) {x : σ → Bool}
    (original : Fin dir.entries → N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)

local notation3 (prettyPrint := false) "a" => SignedTaskArena.Layout.cube task
local notation3 (prettyPrint := false) "frame" => (pub 0).val
local notation3 (prettyPrint := false) "addr" => controlsBase origin (a).cables (a).cells dir.entries (dir.teams*dir.sites)
local notation3 (prettyPrint := false) "q" => privateLayout frame origin (a).cables (a).cells dir.entries dir.description gap
local notation3 (prettyPrint := false) "t" => bases origin (a).cables (a).cells dir.entries
local notation3 (prettyPrint := false) "pp" => Directory.ISA.placement (readings mid) (q).raw
local notation3 (prettyPrint := false) "lp" => Directory.ISA.placement (readings mid) (t).livePairs
local notation3 (prettyPrint := false) "rows" => dir.directory pp lp
local notation3 (prettyPrint := false) "after" => Directory.ISA.publish mid frame next rows
local notation3 (prettyPrint := false) "prev" => routingExtension (task.extension raw team subtotal old) dir origin (a).cables (a).cells
local notation3 (prettyPrint := false) "extra" => signedProfileExtension task old dir origin (a).cables (a).cells raw team subtotal fresh historyBits.length gates outputs width off ell
local notation3 (prettyPrint := false) "copy" => padded (spelling (historyBits++DeclarationBits.spelling word) claims) pad

set_option maxRecDepth 5000 in
set_option maxHeartbeats 2400000 in
/-- After the reached private table and seven-word publication, the header
addresses, chooser rows and the two physical cube-buffer operands meet the
scheduler input predicate even on an incorrect declaration. -/
theorem SlottedWriter.signed_pinned_input
    (net : Represents N cell aux siteID edgeID portID F x) (ids : ∀ c,(F.cells c).val=c.val)
    (small : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (hk : k ≤ b) (hb : b ≤ W) (positive : 0<(a).cells)
    (block : ∀ key, bits (live key)=dir.block) (destinations : dir.DestinationBounds)
    (fields : 0 < dir.fields) (tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2))
    {pins : Pins.Layout} {I : Type*} [Fintype I] {host : I → Fin task.cube.cells} {id : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter a dir pp lp pins pub mid next host id size)
    (beforeBoot : BootPins pub f extra copy start) (publishedBoot : BootPins pub f extra copy after)
    (img : Image F (siteID ∘ original) (portID ∘ live ∘ finProdFinEquiv.symm) x origin (readings start))
    (hdr : Header frame origin (a).cables (a).cells dir.entries (readings start))
    (demand : readings start (frame+8)=next) (pointer : readings start (frame+92)=addr)
    (controls : ∀ i : Fin 28, readings start (addr+i.val)=task.controls i.val)
    (prior : frame+112 ≤ next) (front : frame+112 ≤ f.dst) (copied : f.dst+(copy).length ≤ next)
    (span : next+7*dir.candidates ≤ origin) (endCables : origin+(a).cables*3 ≤ (a).publicBase)
    (placed : (q).Image (readings start) dir.entries (readings mid)) (fit : (q).Fits W (readings start))
    (dims : dir.teams≤2^W ∧ dir.processors≤2^W ∧ dir.fields≤2^W ∧ dir.literal<2^W ∧
      (a).cells≤2^W ∧ (a).cellStride≤2^W) (count : (rows).length<2^W)
    (shape : (a).header=geometryInputs fresh historyBits.length gates outputs width W (a).header.d (a).n (a).header.blocks (a).b (a).h (a).s)
    (secondary : addr+10 < (a).header.header) (two : 2 ≤ (a).header.d)
    (replay : (a).ReplayRoom W frame) (teamCount : f.teams=R+1) (teamArena : (a).teams=R+1)
    (budget : (prev 0).val=X) (million : 1000000 < 2^W) (scaled : 1000000*X*(R+1) < 2^W)
    (processors : 0 < dir.processors) (payload : 0 < dir.block) (fieldsMax : dir.fields≤2)
    (rawSpace : 1000000*((a).stop+3*dir.teams*(dir.processors*dir.literal))+2*(a).stop < 2^W)
    (records : (rows).length+(a).header.d.choose 2 ≤ (a).maxRows)
    (envelope : LabelIndex.wordEnvelope (a).alphabet (Diagonal.ExternalSew.intercellWidth N cell+
      dir.teams*((dir.fields+1)*(dir.processors*dir.literal))) < 2^W) :
    SignedPrep.PinnedRawInput (ar := task.cube) (D := dir) («pp» := pp) («lp» := lp) (pub := pub)
      (slotted := mid) (base := next) f prev fresh gates outputs width off ell addr historyBits claims pad word R X := by
  have hlen := dir.directory_length_le pp lp
  have room : next+7*(rows).length ≤ origin := (Nat.add_le_add_left (Nat.mul_le_mul_left 7 hlen) next).trans span
  have geo : origin ≤ addr := by simp [controlsBase,bases]; omega
  have low : next ≤ origin := (Nat.le_add_right ..).trans span
  have numbers := slotted_row_words writer dims.1 dims.2.1 dims.2.2.1 dims.2.2.2.1 dims.2.2.2.2.1 dims.2.2.2.2.2
  have lab := labelPrefixFits_published a prev fresh historyBits.length gates outputs width off ell start mid beforeBoot
    N cell aux siteID edgeID portID F net ids small hk hb positive dir original live block destinations fields tails
    origin next gap img hdr demand prior copied (.inl (by omega)) endCables
    (by have h := replay.primary; omega) replay.alphabet replay.stopFit envelope placed fit room count numbers
  obtain ⟨_,_,_,_,cellCount⟩ := chooser_header (readings start) mid rows hdr demand (by omega) (by omega) placed count
  obtain ⟨ptr,ctrl⟩ := directoryPublished_controls dir pp lp (fun j => task.controls j.val) prior span placed pointer controls
  rw [ptr] at ctrl
  exact ⟨publishedBoot,shape,replay.primary,by omega,two,Nat.pos_of_mul_pos_right replay.payload,replay.positive,
    replay.stopFit,lab,cellCount,teamCount,teamArena,budget,million,scaled,secondary,
    ⟨ptr,(ctrl 9).trans task.consumer_words.2.2.1,(ctrl 10).trans task.consumer_words.2.2.2.1⟩,
    processors,payload,fieldsMax,rawSpace,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedFrameClock

/-! # The admitted profile clock on the deployed signed verifier -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 1200000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {paid : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {C : CommonField paid aux q k s ord} {chart : AdvisedBranch C}
    [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r rw pinWidth pc a link ec axes d : ℕ}
    (reader : ChosenReader chart (R+1) r rw rw rw pinWidth) (physical : UniversalMachine.Program)
    (P : TeamOpcode.Program pc 64 32 8) (S : SiteData R r 64 32 rw a)
    (fit : fitsWith physical 64 32 r rw a R link (k+1) ec)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
local notation "tail" => setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)

variable {gridOrder : Fin (GridHosts.tileCount axes d) ≃ (Fin axes → Deck (d+2))}
    (W : WiredWitness (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
        (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a))
        physical fit ((pairedTableParameters (k+1) s+2)*pinWidth)) (Fin.last k) D axes d gridOrder
        (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (pos : (Fin axes → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) {ns ne np : ℕ}
    (sites : (W.routedFine pos).Site ↪ Fin ns) (edges : (W.routedFine pos).Edge ↪ Fin ne)
    (ports : Fin r × Fin (publicWidth (tapeTemplate (R:=R) (r:=r) (link:=link) (regs:=64) (w:=rw) (e:=ec) (width:=rw+1)
      (k:=k) (a:=setupWidth (rw+1) (k+1)+(prefixCapacity r 32 64 rw (k+1)+1+a)) physical fit
      ((pairedTableParameters (k+1) s+2)*pinWidth))) ↪ Fin np)
    (copies bundles headerFactor : ℕ)
    (L : Routing.WireLayout (R+1) r link) {reserve o field : ℕ}
    (t : Table (Fin reserve ⊕ Fin 0) o field) (task : SignedTaskArena.Layout) (exteriorBudget : ℕ)

local notation "tiles" => GridHosts.tileCount axes d
local notation "capacity" => seedBoxCapacity (k+1) r axes d (Fintype.card (Direction axes))
local notation "desc" => seedDescriptionWidth (k+1) r axes d (headerFactor*logWidth r (k+1)) (BottomGridBank.bodyBudget capacity)
local notation3 (prettyPrint := false) "A₀" => reader.startupArenaWith (n:=k+1) (reg:=64) physical a link L.header
local notation "dir" => freeDirectory R r (StartupArena.literal A₀) link tiles
  (GridHosts.inputBlockWidth r (k+1) axes d) (bundles*tiles) desc
local notation "gap" => 7*(Directory.Layout.candidates dir)
local notation "fresh" => StartupArena.next A₀+gap
local notation "origin" => Allocation.dest fresh reserve (Table.size t) o field
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pinWidth rw (paid.Entry ⊕ ι))
local notation "guesses" => Fintype.card (Guess (Fin (pairedTableParameters (k+1) s)) reader.gridRank
  (Nat.clog 2 C.p+1) (Nat.clog 2 C.p))
local notation3 (prettyPrint := false) "ordinary" => SignedTaskArena.withOrdinary S (fun _ => task) A₀
  (fun _ => origin) (fun _ => 0) (fun _ => query) (fun _ => guesses) (fun _ => reader.gates)
local notation3 (prettyPrint := false) "routed" => routingExtension (signedBudgetWords rw exteriorBudget)
  dir origin task.cube.cables task.cube.cells
local notation3 (prettyPrint := false) "places" u => reader.frozenTaskPlacement task A₀ u routed
local notation3 (prettyPrint := false) "pinned" u => CubeHeaderInstall.pinFields (places u).extension
  (Allocation.stop fresh reserve (Table.size t) o field rw) task.cube.header.d (task.cube.n+1)
  (task.cube.h*task.cube.b) task.cube.header.blocks reserve
  (BorderVNP.Cube.Physical.declarationCap task.cube.n task.cube.header.d task.cube.header.blocks task.cube.b task.cube.h task.cube.s)
local notation "first" => freeStartWith physical r 32 64 rw (k+1)


local notation "off" => StartupArena.literal A₀/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "sitePlace" => fun u : Fin (R+1) => ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell)
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget

open RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator ScheduleClock

/-- Discharge the geometry part of the returned frame's clock with the very
profile return and directory scan on the installed signed verifier. -/
theorem ChosenReader.deployedFrozenSites_early (u : Fin (R+1)) (pin : Fin indexWidth → Bool)
    (ext : Exterior R r link → Bool) (copiesFit : reader.packetBitCount≤r) :
    let G := wiringWith physical P deployed indexWidth link (k+1) ec fit
    let pack := fun j : Fin (R+1) => reader.packetAt (sitePlace j)
    let slot := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun j => (A₀).unitAddresses slot (pack j)
    let op := reader.siteOperandsWith physical P ordinary sitePlace fit L.header u
    let f := G.transferFrame u L.header (A₀).broadcastBase
    let F := G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase
    let init := processorMemory F rw
    let pub := (deployed).publicWords u
    let bank := (deployed).registers u
    let count := (pack u).bits.length
    let geometry := GeometryAdviceRate.ticks t.size reserve o field rw
    let cost := jointBudget count rw+f.readTicks+2+((pinSetup.slots+17*op.layout.count+1)+geometry)
    ∀ (B : ∀ j, BootedPinStart SparseExterior.driver G (deployed).publicWords (deployed).registers args pin ext j)
      (joint : PinStart.JointPrefix task.id (fun j => (B j).start)),
      let mac := install SparseExterior.driver (k+1) (B u).start.routines
      let visit := PinStart.visits task.id (fun j => (B j).start) (joint u)
      ∀ {dest scanTicks : ℕ} {values : Fin o → ℕ} {resident : (Fin (B u).start.guessWidth → Bool) → Memory rw → Prop}
        {scheduled : Bank rw × Memory rw} {budget : PhaseCharges},
        BootedPinStart.ProfileClock (ar:=task.cube) task.id B joint u L.header count geometry scanTicks scheduled budget →
        ProfilePaths (withStartup pinGeometry) (B u).start.guessWidth pub mac bank init True cost dest values resident →
        ∀ (ret : Returns (withStartup pinGeometry) pub mac bank init)
          (scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac ret.val.2.1 ret.val.2.2),
          ret.val.1.flatMap TeamRAM.Event.choices=List.ofFn (joint u).1 →
          scan.val.2=scheduled → traceCost scan.val.1 ≤ scanTicks →
          (B u).used+traceCost ((B u).pins (joint u).1).val.1+traceCost visit.profile.val.1+
            traceCost visit.routing.val.1≤budget.core+budget.before := by
  intro G pack slot args op f F init pub bank count geometry cost B joint mac visit dest scanTicks values resident
    scheduled budget front paths ret scan spelled finished time
  obtain ⟨profile,spelling,same,charge⟩ := reader.deployedFrozenSites_profile_charge physical P S fit W pos sites edges
    ports copies bundles headerFactor L t task exteriorBudget u pin ext (B u) paths (joint u).1 ret spelled
  subst ret
  have operands := reader.deployedFrozenSites_frontOperands physical P S fit W pos sites edges ports copies bundles
    headerFactor L t task exteriorBudget u
  exact front profile scan operands.2.2.1 operands.2.1 (operands.1.trans_le copiesFit) spelling charge finished time

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointCalibratedClocks

/-! # The two front clock windows of a joint return on its calibrated wire -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.CompactMachine
open Routing BorderVNP.Cube Physical Tally LocalRow PackedHistoryCircuit
open ScheduleClock

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {pub : Fin (R+1) → Arg → Word w}
    {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses} {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (B : ∀ u, BootedPinStart SparseExterior.driver G pub reg args pin ext u)
    (a : PinStart.JointPrefix id (fun u => (B u).start))

local notation3 (prettyPrint := false) "lib(" i ")" => install SparseExterior.driver n (B i).start.routines
local notation3 (prettyPrint := false) "sub(" i ")" => (B i).pins (a i).1
local notation3 (prettyPrint := false) "loc(" i ")" => G.pinLayout i (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "cpu(" i ")" => G.processorFields i pin ext (args i).ibase (args i).hbase (args i).starbase
local notation3 (prettyPrint := false) "bf(" i ")" => G.transferFrame i (args i).header (args i).dst

variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    {frame hdr : ℕ}
local notation3 (prettyPrint := false) "declared" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "tab" => ar.table frame ((D.directory pp lp).length+ar.header.d.choose 2)
variable (label : Fin ar.cells → Label (ar.n+1) ar.header.d) (recv : Fin (D.directory pp lp).length → Fin ar.cells)
local notation3 (prettyPrint := false) "amount" => fun i : Fin (D.directory pp lp).length => (D.directory pp lp)[i.val].width
local notation3 (prettyPrint := false) "groups" => fun j : Fin ar.header.d => TeamNative.owner R
  (declarationWeight ar.header.blocks ar.b ar.K ar.h declared label recv amount) j.val
local notation3 (prettyPrint := false) "owners" => fun c : ℕ => if h:c<ar.cells then (groups) (label ⟨c,h⟩ (declared).1) else 0

set_option maxRecDepth 5500
set_option maxHeartbeats 1500000

/-- The admitted geometric labels of this prefix determine its route, and
each team's actual writer at its scanned directory pays the same two front
windows. A single calibrated wire serves the entire tuple. -/
theorem joint_calibrated_clocks
    (epoch : ∀ u, Returns epochPlacement (pub u) (lib(u)) (sub(u)).val.2.1 (sub(u)).val.2.2)
    (published : ∀ u, Returns Packing.Directory.ISA.program (pub u) (lib(u))
      (epoch u).val.2.1 (epoch u).val.2.2)
    (empty : ∀ u, (epoch u).val.1.flatMap TeamRAM.Event.choices=[])
    {atWriter : Fin (R+1) → Bank w × Memory w}
    (scanState : ∀ u, atWriter u=(published u).val.2)
    (W : ∀ u, SignedPrep.HeaderWriterReceipt ar D pp lp owners declared groups (loc(u)) (bf(u))
      (pub u) (lib(u)) (atWriter u).1 (atWriter u).2)
    {α ξ : ℝ} (fit : Diagonal.RouteTableInputs ar D α ξ n w frame link)
    (base : ∀ u, (pub u 0).val=frame) (headers : ∀ u, (args u).header=hdr)
    (pointers : ∀ u, TablePointers tab (readings (published u).val.2.2))
    (sources : ∀ u, ProfileRouteInputs (cpu(u)) (bf(u)) (pub u) (Pins.extendGuess (a u).1) (published u).val.2.2)
    (inputSize : ∀ u, (cpu(u)).header.length=(pub u 0).val)
    (subRoom : ∀ u, frame+13<(args u).ibase ∧ (args u).ibase+(loc(u)).count≤ar.header.header)
    (frameFit : ∀ u, (bf(u)).Fits w (pub u 0).val)
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ}
    {mid : Memory w} {raw : ℕ} (writer : SlottedWriter ar D pp lp (loc(0)) (pub 0) mid raw cell key widths)
    (atRaw : (published 0).val.2.2=Packing.Directory.ISA.publish mid (pub 0 0).val raw (D.directory pp lp))
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal≤TeamScales.literal α n) (headerRoom : (hdr:ℝ)≤r*(n:ℝ)^(24/25:ℝ))
    (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell controls : ℕ) (profile : List Bool)
    (claims : List (List Bool)) (pad : ℕ)
    (room : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub 0) (slotted:=mid) (base:=raw)
      (bf(0)) old fresh gates outputs bitWidth off ell controls profile claims pad word R (TeamScales.exterior ξ r n))
    (valid : declarationInRange word)
    (allowed : broadcastAllowed R (TeamScales.exterior ξ r n) ar.header.blocks ar.b ar.K ar.h label recv amount word)
    (hosts : ∀ i,(recv i).val=(D.directory pp lp)[i.val].cell)
    (pos : 0<D.processors) (two : D.fields≤2) (block : 0<D.block)
    (budget : PhaseCharges) (count geometry : ℕ) (bound : CoreAt α ξ n)
    (coreRoom : 2048*(TeamScales.exterior ξ r n+(R+1+1)^3+(tab).count+r+1)≤budget.core)
    (beforeRoom : ∀ u, geometry+beforeDirectory (R+1) D.sites D.entries+
      rawScheduleTicks ar frame (args u).dst (declared).1.val R (D.directory pp lp).length
        (readings (atWriter u).2)≤budget.before) :
    ∀ u, ProfileClock (ar:=ar) id B a u hdr count geometry (deliveryScanTicks D.entries (R+1) D.sites)
      (atWriter u) budget := by
  obtain ⟨wire,head,ready,_⟩ := joint_calibrated_front id B a word epoch published empty scanState W fit
    base headers pointers sources inputSize subRoom frameFit writer atRaw processors literal teams literalRoom
    headerRoom old fresh gates outputs bitWidth off ell controls profile claims pad room valid
  intro u
  exact profileClock_of_writer (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (frame:=frame) (label:=label) (recv:=recv)
    (decl:=declared) (α:=α) (ξ:=ξ) (published:=atWriter u) id B a u ready head (fit.physicalLink.trans (by rw [room.teamArena]))
    allowed.2 hosts processors literal literalRoom pos writer.fields two block (headers u ▸ W u)
    rfl budget count geometry bound coreRoom (beforeRoom u)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenOwnedBundleTransport

/-! # The full original marked site at the actual owned host scatter -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open CellSparse.Packet.Source
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

open DiagonalTallyCellReports

/-- Retain the complete original site, including every mark, tally and padding bit, across
the actual routed and owned-group runs on this receiving team. -/
theorem SharedWriters.owned_bundle_at (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (begins : ar.cellBank ≤ bundle.header.siteSlot) (ends : bundle.header.siteSlot+description ≤ ar.stop)
    (arrived : bundle.delivered l description (readings (H u).history.val.2.2)) :
    bundle.delivered l description (readings (F.output u)) := by
  have low : ar.publicBase ≤ ar.cellBank := (Nat.le_add_right ..).trans (host_order ar).2.1
  intro bit
  have inRange := bit.isLt
  have stored := writer.owned_delivery_word symbols handoff receipt u (bundle.header.siteSlot+bit.val)
    (by omega) (Or.inl (by omega))
  exact (congrArg Fin.val stored).trans (arrived bit)

end TeamContraction

namespace FiniteEvaluator.CubeAllocation

open BorderVNP.Cube RoutingISA Packing Crossing
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The host scatter writes only in the supplied prefix of each actual cable endpoint.
The complete original interval in its claimed cell therefore survives, including unused
padding and all tally-sidecar positions needed by the native signed report reader. -/
theorem hostImage_bundle_at (ar : CubeArena.Layout) (frame : ℕ) (returned : ℕ → ℕ)
    {D m s n d k b J P₀ origin : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin m) (ports : P ↪ Fin n)
    (F : Fields s m n ar.cells d k b σ) {x : σ → Bool} {old : Fin J → Fin s} {live : Fin P₀ → Fin n}
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ ar.cellStride)
    {geo : ℕ → ℕ} (hdr : Header frame origin m ar.cells J returned) (img : Image F old live x origin geo)
    (sectionWords : ∀ z, origin ≤ z → z < origin+5*m → returned z=geo z)
    (pointer : returned (frame+72)=ar.hostDirectory)
    (banks : ∀ c<ar.cells, returned (ar.hostDirectory+2*c+1)=ar.cellBank+c*ar.cellStride)
    (c : Fin ar.cells) (l : ReportLayout) (bundle : ReportBundle) (description : ℕ)
    (above : ar.cellBank+c.val*ar.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+description ≤ ar.cellBank+c.val*ar.cellStride+ar.cellStride)
    (entry : bundle.delivered l description returned) :
    bundle.delivered l description (OpenSuffix.hostImage frame returned) := by
  let base := ar.cellBank+c.val*ar.cellStride
  let offset := bundle.header.siteSlot-base
  have low : base+suppliedSize N cell c ≤ bundle.header.siteSlot := above
  have high : bundle.header.siteSlot+description ≤ base+ar.cellStride := inside
  have address : bundle.header.siteSlot=base+offset := by dsimp only [offset]; omega
  have ends := host_ends_supplied ar frame returned N cell aux sites edges ports F rep ids room hdr img sectionWords
  intro bit
  have bfit := bit.isLt
  have avoid := host_avoids_private ar frame returned (fun v => suppliedSize N cell v) space
    pointer banks ends c (offset+bit.val) (by omega) (by omega)
  have read := HostScatter.Layout.prefix_outside (HostScatter.Layout.fromFrame frame returned) returned
    (HostScatter.Layout.fromFrame frame returned).count (base+(offset+bit.val)) avoid
  change OpenSuffix.hostImage frame returned (bundle.header.siteSlot+bit.val)=_
  rw [address, Nat.add_assoc]
  exact read.trans (by simpa only [address,Nat.add_assoc] using entry bit)

end FiniteEvaluator.CubeAllocation


namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator Packing Crossing FiniteEvaluator
open CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs DiagonalTallyCellReports

/-- The actual data-writer, published seven-word directory and control-entry return together
transport every bit of a received original site into its physical signed report source. -/
theorem FrozenControlEntry.published_bundle_at {t : SignedTaskArena.Layout} {prog : OpenSuffix.Inputs}
    {frame current control offsets w raw gap origin : ℕ} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {profile placed out : Memory w} {input written : ℕ → ℕ} {axis : Fin (t.cube.n+1)} {R : ℕ}
    (entry : NativeEntry t.cube frame control axis R input
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written)
    {D s n d k b P₀ : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (aux : N.Site → ℕ)
    (sites : N.Site ↪ Fin s) (edges : N.Edge ↪ Fin t.cube.cables) (ports : P ↪ Fin n)
    (F : Fields s t.cube.cables n t.cube.cells d k b σ)
    {x : σ → Bool} {old : Fin dir.entries → Fin s} {live : Fin P₀ → Fin n}
    (controlEntry : FrozenControlEntry t prog frame current control offsets w (fun c => suppliedSize N cell c) written (readings out))
    (rep : Represents N cell aux sites edges ports F x) (ids : ∀ c, (F.cells c).val=c.val)
    (room : ∀ c, guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^b)
    (space : ∀ c, suppliedSize N cell c ≤ t.cube.cellStride)
    (hdr : Header frame origin t.cube.cables t.cube.cells dir.entries (readings profile))
    (image : Image F old live x origin (readings profile))
    (placement : (privateLayout frame origin t.cube.cables t.cube.cells dir.entries dir.description gap).Image
      (readings profile) dir.entries (readings placed))
    (first : frame+112 ≤ raw) (reserve : raw+7*dir.candidates ≤ origin)
    (geoEnd : origin+5*t.cube.cables ≤ t.cube.header.header)
    (l : ReportLayout) (bundle : ReportBundle) (c : Fin t.cube.cells)
    (above : t.cube.cellBank+c.val*t.cube.cellStride+suppliedSize N cell c ≤ bundle.header.siteSlot)
    (inside : bundle.header.siteSlot+dir.description ≤ t.cube.cellBank+c.val*t.cube.cellStride+t.cube.cellStride)
    (arrived : bundle.delivered l dir.description (readings out)) :
    bundle.delivered l dir.description (OpenSuffix.hostImage frame (readings out)) := by
  have kept : CubeAllocation.HostRetention t.cube frame
      (readings (Directory.ISA.publish placed frame raw (dir.directory pp lp))) written (readings out) :=
    ⟨controlEntry.retained.primary,
      fun z hi ne13 ne46 => (controlEntry.retained.lower z hi ne13 ne46).trans (entry.low z hi),
      controlEntry.retained.tables⟩
  have last := kept.header (published_routing_header pp lp placement hdr first reserve)
  apply CubeAllocation.hostImage_bundle_at t.cube frame (readings out) N cell aux sites edges ports F
    rep ids room space last image _ controlEntry.placement.pointer controlEntry.placement.bank c l bundle dir.description
    above inside arrived
  intro z lo hi
  exact (kept.geometry (by omega) z lo (hi.trans_le geoEnd)).trans
    (published_cable_words pp lp placement first reserve z lo hi)

end TeamContraction


namespace RoutingISA.Evaluator.SignedPrep

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory

/-- Membership of an actual visited original bundle identifies its true receiving team,
also after changing report use flags, tally digits, or physical layout indices. -/
theorem SameReportCells.source_owner {l l' : ReportLayout} {C J : ℕ}
    {cs : List (ReportCell l)} {host : Fin J → Fin C} {payload : Fin J → ReportBundle}
    {team : ℕ} {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells cs (sourceCells l' host payload team who bank supply privateWidth digits))
    (j : Fin J) (visited : ∃ c∈cs, (host j).val=c.number) : who (host j).val=team := by
  obtain ⟨c,inList,atCell⟩ := visited
  have member : (host j).val ∈ cs.map ReportCell.number :=
    List.mem_map.mpr ⟨c,inList,atCell.symm⟩
  rw [same.numbers] at member
  obtain ⟨row,arrived,num⟩ := List.mem_map.mp member
  obtain ⟨i,own,rfl⟩ := List.mem_map.mp arrived
  change i=(host j).val at num
  exact num ▸ of_decide_eq_true (List.mem_filter.mp own).2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0347 (detOfUnsigned)

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

open DiagonalTallyCellReports DiagonalTallyCellReports.ReportDirectory RoutingISA.Evaluator.SignedPrep

/-- Each actually visited site uses the delivery to its own routed team. The membership
test is read from the computed signed report directory, and the protected memory word
comes from the return on that same team for every original descriptor bit. -/
theorem SharedWriters.owned_report_deliveries (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q)
    (u : Fin (R+1)) {l l' : ReportLayout} {J : ℕ} (description : ℕ) (host : Fin J → Fin ar.cells)
    (packets : Fin J → ReportBundle) {rows : List (ReportCell l)} {templatePackets : Fin J → ReportBundle}
    {who bank supply privateWidth : ℕ → ℕ} {digits : ℕ → Fin l'.gadgets → Fin l'.countWidth → Bool}
    (same : SameReportCells rows (sourceCells l' host templatePackets u.val who bank supply privateWidth digits))
    (ownerAt : ∀ c : Fin ar.cells, who c.val=(owner c.val).val)
    (begins : ∀ j, ar.cellBank ≤ (packets j).header.siteSlot)
    (ends : ∀ j, (packets j).header.siteSlot+description ≤ ar.stop)
    (delivered : ∀ j, (packets j).delivered l description (readings (H (owner (host j).val)).history.val.2.2)) :
    ∀ j, (∃ c∈rows, (host j).val=c.number) →
      (packets j).delivered l description (readings (F.output u)) := by
  intro j visited
  have atTeam : owner (host j).val=u := Fin.ext ((ownerAt _).symm.trans (same.source_owner j visited))
  have arrived := delivered j
  rw [atTeam] at arrived
  exact writer.owned_bundle_at symbols handoff receipt u l (packets j) description (begins j) (ends j) arrived

end TeamContraction

end BorderVNP
end Computability
end OAI

end
