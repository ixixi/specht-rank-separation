module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0580B
public import OAI.Computability.BorderVNP.PlaneProof.S0542
public import OAI.Computability.BorderVNP.PlaneProof.S0572B
public import OAI.Computability.BorderVNP.PlaneProof.S0501
public import OAI.Computability.BorderVNP.PlaneProof.S0562
public import OAI.Computability.BorderVNP.PlaneProof.S0583

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalBootChargeDomains

/-! # Clocks and charged visits of one physical boot family -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine BorderVNP.Cube

variable {R r time width link inner n w : ℕ} {Edge : Type}
    {G : Wiring R r time width link inner n Edge}
    {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin width → Bool}
    (B : (x : {e // PositiveExterior G args pin w e}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
    {cn cb ch cK cs : ℕ} (id : TableEntry cn cb ch cK cs → ℕ)
    (cost : ScheduleClock.PhaseCharges)

/-- Every exterior with an attained tuple of positive prefixes obeys the
phase clock on this same family of booted original processors. -/
def SupportedBootClock : Prop :=
  ∀ x : {e // PositiveExterior G args pin w e ∧
      PinStart.preCallSupport (fun y u => (B y u).start) id e},
    let nodes := B ⟨x.val,x.property.1⟩
    PinStart.JointClock id (fun u => (nodes u).start) (fun u => (nodes u).used) cost

/-- The reader, argument and returning-call receipts at every team of each
actually attained prefix tuple. -/
def AllBootChargedVisits (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks : ℕ) : Prop :=
  ∀ (x : {e // PositiveExterior G args pin w e})
      (a : PinStart.JointPrefix id (fun v => (B x v).start)) (u : Fin (R+1)),
    PinStart.ChargedVisit id (fun v => (B x v).start) (fun v => (B x v).used)
      cost task A entryWords indexBits dim tallyWidth publicTicks localTicks finishTicks readerTicks a u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedJointClock

/-! # The original supported native team clocks on the deployed signed site -/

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


open RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "actual" => reader.deployedFrozenSites physical P S fit W pos sites edges ports copies bundles
  headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "sewn" => SewnTape.wiring (regs:=64) (w:=rw) (ec:=ec) (width:=rw+1) physical fit
  ((actual).enrichedFree physical P (k+1) ec link) indexWidth
local notation3 (prettyPrint := false) "adOff" => adviceOffsetWith physical r 32 64 rw (k+1)
local notation3 (prettyPrint := false) "rawBase" => SignedTaskArena.rawAddress A₀ task.cube.header.profile task.cube.n
  task.cube.header.d task.cube.header.cap
local notation3 (prettyPrint := false) "off" => (A₀).literal/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "st" => Allocation.stripe fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "installed" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field off ell
local notation3 (prettyPrint := false) "loc" u => ReaderPlacement.inArena A₀ (places u).valuation (places u).entry (places u).totals (installed u)
local notation3 (prettyPrint := false) "pk" u => reader.packetAt (loc u)
local notation3 (prettyPrint := false) "args" => fun u : Fin (R+1) => (A₀).unitAddresses adOff (pk u)
local notation3 (prettyPrint := false) "geomBits" => GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh
  (Allocation.packed fresh reserve (Table.size t) o field rw) t (fun i => (A₀).broadcastBase+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "frame" u => (sewn).transferFrame u L.header (A₀).broadcastBase
local notation3 (prettyPrint := false) "full" u => signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin
  task.cube.cables task.cube.cells rawBase (Fin.val u) rw fresh reserve (Table.size t) o field off ell


open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena CellMacro.Generator

/-- Every actual supported boot runs with the same length-only phase budget.
The local observations concern arbitrary pre-call prefixes and native finish
returns, before checking their signed reports. The lead reader is charged
from the actual installed chosen packet, and every nonlead reads its retained
team word and exits. -/
theorem ChosenReader.deployedFrozenSites_joint_clock (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost := by
  intro chosen cost pin x B U early arguments post
  have base (u : Fin (R+1)) : ((actual).publicWords u 0).val=(A₀).frame :=
    (reader.siteOperandsWith physical P ordinary (fun v => loc v) fit L.header u).frameBase_word
      ((ordinary).publicWords u)
      (reader.arena_fitsWith physical P ordinary fit (fun v => (places v).valuation)
        (fun v => (places v).entry) (fun v => (places v).totals) (fun v => installed v) L u hdr copiesFit memFit).1
  refine PinStart.JointClock.ofPhysicalPost task.id U (fun u => (B u).used) (fun _ => task) (fun _ => A₀)
    r exteriorBudget global localRoom fixedTicks routeK emitted visits
    (pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)) rw reader.charge early arguments
    (fun a u => (post a u).2) base (fun _ => position) ?_ rectangle ?_
  · intro a u p call
    rw [CellDispatch.memory_after_owned_calls call.property]
    exact ((post a u).1).teamAt (base u) (chosen.2.choose_spec pin ⟨x.val,x.property.1⟩ u).2.1.frame.pins
  · intro a p call z receipt ret
    exact reader.deployedLeadClock physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions hdr copiesFit memFit hw teamFit param gadgets teams position endRoom clock
      pin ⟨x.val,x.property.1⟩ (B 0) (a 0) (post a 0).1 call z receipt ret


set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The joint clock problem on the chosen all-pin boot. Keeping this type named
prevents the full physical history and evaluator from expanding during installation. -/
def ChosenReader.DeployedClockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (global localRoom routeK fixedTicks emitted visits : ℕ) : Prop :=
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    let cost := uniformWindows r (R+1) exteriorBudget global localRoom routeK fixedTicks emitted visits
    ∀ (pin : Fin indexWidth → Bool)
        (x : {z // PositiveExterior sewn args pin rw z ∧
          PinStart.preCallSupport (fun y u => (chosen.2.choose pin y u).start) task.id z}),
      let B := chosen.2.choose pin ⟨x.val,x.property.1⟩
      let U := fun u => (B u).start
      (∀ (a : PinStart.JointPrefix task.id U) u, let v := PinStart.visits task.id U (a u)
        (B u).used+traceCost ((B u).pins (a u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let input := PinStart.afterRoute task.id U (a u)
        traceCost input.val.1+privateDirectoryTicks ((actual).publicWords u) input.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (a : PinStart.JointPrefix task.id U) u, let p := a u
        let mac := install SparseExterior.driver (k+1) (U u).routines
        ReaderKept A₀ (6+3*reader.gates+query) indexWidth (B u).memory ((B u).pins p.1).val.2.2 p.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells ((actual).publicWords u) mac p.2.val.2.1 p.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) ((actual).publicWords u) mac call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
              (width:=rw) u task global localRoom emitted visits ((actual).publicWords u) mac call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock task.id U (fun u => (B u).used) cost

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2400000 in
/-- The original joint-clock proof with its full dependent output kept as
the named request until a concrete prefix is supplied. -/
theorem ChosenReader.deployedFrozenSites_clockRequest (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (teamFit : R+1<2^rw) (position : (A₀).next≤task.cube.header.header)
    (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (rectangle : 512*((R+1)+1)*(pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι)+1)*(rw+1)+
      (7+reader.charge) ≤ r)
    (global localRoom routeK fixedTicks emitted visits : ℕ) :
    reader.DeployedClockRequest physical P S fit W pos sites edges ports copies bundles headerFactor L
      t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock global localRoom routeK fixedTicks emitted visits := by
  unfold DeployedClockRequest
  exact @ChosenReader.deployedFrozenSites_joint_clock K _ D m ι _ paid aux q k s ord C chart _ _
    R r rw pinWidth pc a link ec axes d reader physical P S fit gridOrder W pos ns ne np sites edges ports
    copies bundles headerFactor L reserve o field t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    param gadgets teams teamFit position endRoom rectangle global localRoom routeK fixedTicks emitted visits

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCandidateSite

/-! # Bare-header signed sites and the common physical frame of an admitted declaration -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

/-- The public information of an individual physical team on one bare header.
The retained row image, raw guard, and both executions refer to this same pin.
An admitted declaration can therefore be replayed before a joint-preparation
tuple has been selected. -/
structure CandidateSite {w R X : ℕ} (ar : CubeArena.Layout) (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (word : Broadcast ar.n ar.header.d ar.header.cap) (owner : ℕ → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (group : Fin ar.header.d → Fin (R+1))
    (frame receivingBase : ℕ) (pins : Pins.Layout) (fields : Pins.ProcessorFields pins) (f : BroadcastFrame)
    (guess : ℕ → Bool) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (reg : Bank w) (mem : Memory w)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ) where
  /-- Epoch and private placement on the actual chosen pin memory. -/
  epoch : Returns epochPlacement pub mac reg mem
  /-- Next header and seven-word demand-directory publication. -/
  published : Returns Directory.ISA.program pub mac epoch.val.2.1 epoch.val.2.2
  /-- RAM among the two native passes, before the public table is written. -/
  middle : Memory w
  epochMemory : epoch.val.2.2=middle
  actual : published.val.2.2=Directory.ISA.publish middle (pub 0).val receivingBase (D.directory pp lp)
  empty : epoch.val.1.flatMap TeamRAM.Event.choices=[]
  /-- Cost at the pinned entry, including its returned boot and pin. -/
  used : ℕ
  /-- Measured cost of the complete frozen geometry interpreter. -/
  profileCost : ℕ
  cost : used+traceCost epoch.val.1+traceCost published.val.1 ≤ profileCost+deliveryScanTicks D.entries D.teams D.sites
  origin : (pub 0).val=frame
  sources : ProfileRouteInputs fields f pub guess published.val.2.2
  fieldLength : fields.header.length=(pub 0).val
  pointers : ∀ count, TablePointers (ar.table frame count) (readings published.val.2.2)
  space : f.Fits w (pub 0).val
  /-- The occupied rows use the common actual keys, including live zero-width entries. -/
  placement : SlottedWriter ar D pp lp pins pub middle receivingBase host key sizes
  /-- Prior machine fields and budget of this site's physical frame. -/
  old : Fin 81 → Word w
  /-- Beginning of the geometry's scratch region. -/
  fresh : ℕ
  /-- Actual number of native gates in the profile. -/
  gates : ℕ
  /-- Actual geometry output count. -/
  outputs : ℕ
  /-- Number of bits in each emitted field. -/
  width : ℕ
  /-- Offset of the striped input. -/
  off : ℕ
  /-- Length of the striped input. -/
  ell : ℕ
  /-- Base of the signed physical controls. -/
  control : ℕ
  /-- Copied geometry history. -/
  profile : List Bool
  /-- Copied report claims of the selected header. -/
  claims : List (List Bool)
  /-- Trailing header padding length. -/
  pad : ℕ
  input : PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=middle) (base:=receivingBase)
    f old fresh gates outputs width off ell control profile claims pad word R X
  rows : PublishedRowPlacement N cell recv amount (pub 0).val published.val.2.2
  /-- Registers at the end of geometry, before private placements. -/
  geometryRegs : Bank w
  /-- The terminal frozen geometry's actual RAM. -/
  geometry : Memory w
  /-- The chronological return of the two publication passes on the terminal frozen memory. -/
  scan : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac geometryRegs geometry
  scanState : scan.val.2=published.val.2
  scanCost : traceCost scan.val.1≤deliveryScanTicks D.entries D.teams D.sites
  dimensions : let l := LabelIndex.layout frame (readings published.val.2.2)
    l.cells=ar.cells ∧ l.cableCount=ar.cables ∧ l.deliveryCount=(D.directory pp lp).length ∧ l.labels=ar.alphabet
  /-- The real native scheduler of this admitted declaration at this own team. -/
  receipt : HeaderWriterReceipt ar D pp lp owner decl group pins f pub mac published.val.2.1 published.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission
open BorderVNP.Cube Physical Tally JointHeader PackedHistoryCircuit LocalRow Crossing

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (len : header.length=skeleton.header)
    (ar : CubeArena.Layout) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (group : Fin ar.header.d → Fin (R+1))
    (word : Broadcast ar.n ar.header.d ar.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)

local notation3 (prettyPrint := false) "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (ar.n+1) (readCode (ar.n+1) word.1))
  (fun (p : Sym2 (Fin ar.header.d)) (j : Fin (ar.n+1)) => readCode (ar.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

set_option maxHeartbeats 3200000
set_option maxRecDepth 6000

include len in
/-- Choose the checked header's layout from its bare physical sites. Every exterior
and team is represented by a site at the actual epoch and directory memories,
independently of whether a joint-preparation prefix has previously been supplied.
All public data and paid report inputs on those sites remain accessible after relayout. -/
theorem signed_candidate_frame {α ξ : ℝ} {scale : ℕ} (fit : Diagonal.RouteTableInputs ar D α ξ scale w frame link)
    {I : Type*} [Fintype I] (host : I → Fin ar.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {D₀ : ℕ} {P A : Type*} {bits : P → ℕ} (N : Network D₀ P bits) (cell : N.Site → Fin ar.cells)
    (recv : A → Fin ar.cells) (amount : A → ℕ)
    (site : ∀ (x : X) u, SignedPrep.CandidateSite («X»:=TeamScales.exterior ξ r scale) ar D pp lp word owner decl group
      frame receivingBase (PL u) (G.processorFields u pin x.val (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u) (reg x u) (mem x u)
      host key sizes N cell recv amount)
    (subRoom : ∀ u, frame+13 < ib u ∧ ib u+(PL u).count≤ar.header.header)
    (copied : ∀ x : X,ReturnedHeaders G pin x.val skeleton w) (x₀ : X)
    (processors : D.processors=r) (literal : D.literal=G.program.length+t) (teams : D.teams=R+1)
    (literalRoom : D.literal ≤ TeamScales.literal α scale) (headRoom : (skeleton.header:ℝ) ≤ r*(scale:ℝ)^(24/25:ℝ))
    (valid : declarationInRange word) :
    ∃ (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header),
      let back := (HeaderExterior.changeLayout skeleton wire same header).symm
      let W := fun (x : HeaderExterior wire header) u => (site (back x) u).receipt
      ∃ F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back),
        PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb
          (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back) (fun x u => (site (back x) u).epoch)
          (fun x u => (site (back x) u).published) (fun x u => (W x u).endReg)
          (fun x u => (W x u).out) (fun x u => (W x u).events) (fun x u => (W x u).history) F := by
  let first := site x₀ 0
  exact signed_shared_candidate G skeleton header len ar D pp lp pin guess dst ib hb sb frame owner group word pub mac reg mem
    (fun x u => (site x u).epoch) (fun x u => (site x u).published) (fun x u => (site x u).receipt)
    (fun x u => (site x u).empty) fit (fun x u => (site x u).origin) (fun x u => (site x u).pointers _)
    (fun x u => (site x u).sources) (fun x u => (site x u).fieldLength.le.trans_eq (site x u).origin)
    subRoom (fun x u => (site x u).space) copied x₀ host key sizes first.middle receivingBase first.placement
    first.actual processors literal teams literalRoom headRoom first.old first.fresh first.gates first.outputs
    first.width first.off first.ell first.control first.profile first.claims first.pad first.input valid

end TeamContraction

end BorderVNP
end Computability
end OAI

end
