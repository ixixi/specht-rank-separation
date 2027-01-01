module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0513B
public import OAI.Computability.BorderVNP.PlaneProof.S0542
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0542B
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0439B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOwnedReportSourceWords

/-! # Source-word authentication on all of the true owner report returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams dim box lanes copies symbols w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (scans : ∀ u, ReportsThrough (pub u) (mac u) (s u) (m u))
    {id : TableEntry dim box lanes copies symbols → ℕ}
    (visits : ∀ u, Visits id (pub u) (mac u) (s u) (m u))
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : Fin teams → BeforeTasks} {post : Fin teams → AfterTasks} {banks : Fin teams → CellBanks.Layout}
    {q : Fin teams → ReportCursor} {description : Fin teams → ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_through_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (m u)) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (m u)))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (scans u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (scans (src c)).reports.val.2.2) := by
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j hj
  obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  have number := roster.number u i
  have base := ((alloc u).receiving ((roster.cells u).get i) (List.get_mem _ _)).1
  rw [CellBanks.Layout.bank,origins,strides,number] at base
  have small : j < (roster.cells u)[i.val].supplied := hj.trans_eq (widths u i).symm
  have keep := (scans u).report_host_word a (H u) (ready u) (placed u) (alloc u) (seed u) i ⟨j,small⟩
  change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at base
  rw [base] at keep
  let c := roster.order ⟨u,i⟩
  let who := (roster.order.symm c).1
  let after (v : Fin teams) := (scans v).reports.val.2.2
  have home : who=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
  change readings (after who) (origin+c.val*stride+j) =
    OpenSuffix.hostImage (pub u 0).val (readings (m u)) (origin+c.val*stride+j)
  rw [congrArg after home]
  exact keep


/-- The endpoint and literal bits on the host-scatter image may be read
from the physical report return in the owning team. Ownership and the
reader’s compact ordinal use the same global bijection, including when
a team has no receiving cells. -/
theorem sourceWords_after_reports (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ u, OpenSuffix.Ready (H u) (pub u 0).val (readings (visits u).owned.val.2.2) w)
    (placed : ∀ u, OpenSuffix.Placement (H u) a (pre u) (pub u 0).val (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (pre u) (post u) (banks u) (l u) (roster.cells u) (q u))
    (seed : ∀ u, PreparedReportInput (pub u) (visits u).controls.val.2.2 (roster.cells u) (q u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (visits (src c)).owned.val.2.2))) :
    SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => readings (visits (src c)).reports.val.2.2) := by
  exact roster.sourceWords_through_reports N cell edgeID portID hg space lp origin stride input ends
    (fun u => (visits u).throughReports) a H placement ready placed alloc seed origins strides widths source

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedPrefixEarly

/-! # The measured early clock on the inverse of an issued joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)

local notation "Fields" => PositiveFields reserve axes groups cap (R+1) dim tally
local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id
local notation3 (prettyPrint := false) "ib" => fun u => (args u).ibase
local notation3 (prettyPrint := false) "hb" => fun u => (args u).hbase
local notation3 (prettyPrint := false) "sb" => fun u => (args u).starbase
local notation "guess" => (fun (_ : {ext // PositiveExterior G args pin w ext}) (_ : Fin (R+1)) => rfl)

local notation "headers" => positiveExteriorFieldsEquiv G args pin L fixed hw size base fit headerWidth
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)


variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
local notation3 (prettyPrint := false) "decode" => (decoder.bare Route Report routed).val



open RoutingISA.Evaluator.ScheduleClock RoutingISA.SignedTaskArena

local notation3 (prettyPrint := false) "frontCost(" x "," a "," u ")" =>
  let team := B x
  let v := PinStart.visits id (fun i => (team i).start) (a u)
  (team u).used+traceCost ((team u).pins (a u).1).val.1+
    traceCost v.profile.val.1+traceCost v.routing.val.1

/-- Restoring an issued prefix gives its own decoded history and header. Transport a
measured front bound onto that tuple before any later private postcondition. -/
theorem routedBareTuple.prefixEarly {cost : PhaseCharges}
    (measured : ∀ (h : Hist) (p : Fields) (x : {e // PositiveExterior G args pin w e}),
      (∀ c, JointHeader.observed L x.val c=p.bits) → code h=p.profile →
      ∀ (a : PinStart.JointPrefix id (fun i => (B x i).start)) (u : Fin (R+1)), frontCost(x,a,u)≤cost.core+cost.before) :
    ∀ f : Issued, let z := routedBareTuple routed f
      ∀ u : Fin (R+1), frontCost(z.1,z.2,u)≤cost.core+cost.before := by
  intro f z u
  exact measured f.2.1 (issuedHeader routed f) z.1 (routedBareTuple.observed routed f) rfl z.2 u

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedSharedHeaderBoot

/-! # The chosen deployed boot on every exterior spelling the shared header -/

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

/-- A copied positive declaration supplies an input to the same deployed boot family
for every exterior wire assignment. Its physical receipt restores the supplied
header and every signed extension word at the actual team. -/
theorem ChosenReader.deployed_header_boot (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) st) (copiesFit : reader.packetBitCount≤r)
    (memFit : (A₀).next<2^rw) (hw : 0<rw) (three : 2<R+1) (hdr : 0<L.header) (cap : L.header≤r*link)
    (clock : ∀ u, packetUnitBudget ((args) u).advice.count rw (frame u)
      ((sewn).pinLayout u ((args) u).ibase ((args) u).hbase ((args) u).starbase)≤S.limit.val)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve task.cube.n task.cube.header.d
      task.cube.header.cap (R+1) task.dim rw)
    (pin : Fin indexWidth → Bool)
    (p : JointHeader.PositiveFields reserve task.cube.n task.cube.header.d task.cube.header.cap (R+1) task.dim rw)
    (wire : HeaderExterior L p.bits) :
    let chosen := reader.deployedFrozenSites_boots physical P S fit W pos sites edges ports copies bundles headerFactor
      L t task exteriorBudget fixed regions copiesFit memFit hw three hdr cap clock
    ∃ positive : PositiveExterior sewn args pin rw wire.val, ∀ u,
      let B := chosen.2.choose pin ⟨wire.val,positive⟩ u
      let ad := (args) u
      let F := (sewn).processorFields u pin wire.val ad.ibase ad.hbase ad.starbase
      let pub := (actual).publicWords u
      B.used≤(actual).limit.val ∧ BootHeaderState F (frame u) ad.advice (pk u) pub p.bits B.out B.memory ∧
        JointImage dir first a (signedBootStripe first) st [] geomBits strings u.val F ∧
        LocalRow.BootPins pub (frame u) (full u) p.bits B.memory ∧
        ∀ j : Fin 81, B.memory ((pub 0).val+31+j.val)=(full u) j := by
  intro chosen
  have positive := (positiveExterior_iff_fields sewn args pin L fixed hw (fun _ => rfl)
    (fun u => ((actual).publicWords u 0).val) (fun u => ((chosen.1 u).1).physical) headerWidth wire.val).mpr
    ⟨p,wire.property,fun other same => PositiveFields.bits_injective ((same fixed).symm.trans (wire.property fixed))⟩
  refine ⟨positive,?_⟩
  intro u B ad F pub
  obtain ⟨ticks,boot,image,pins,loaded⟩ := chosen.2.choose_spec pin ⟨wire.val,positive⟩ u
  have copied := wire.property fixed
  refine ⟨ticks,?_,image,?_,loaded⟩
  · exact (congrArg (fun received => BootHeaderState F (frame u) ad.advice (pk u) pub received B.out B.memory) copied).mp boot
  · exact (congrArg (fun received => LocalRow.BootPins pub (frame u) (full u) received B.memory) copied).mp pins

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorDeclarationReturn

/-! # Reading the declaration used by the finite field evaluator's route inverse

An actual return of the powers, static initializer, declaration parser and
first-minimum guard supplies the intermediate registers, row words and pointer
bounds for recovering the later all-team owned assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.DeclarationReturn

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Tally
open RoutingISA RoutingISA.CubeHeaderInstall RoutingISA.LocalRow TeamContraction.JointHeader

variable {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
variable (r : Bank w) (m : Memory w) (a : CubeArena.Layout) (saved : ℕ)
variable (geometry : List Bool) (claims : List (List Bool)) (pad : ℕ)
variable (word : Broadcast a.n a.header.d a.header.cap)

local notation "width" => selectorWidth (CubeArena.Layout.n a) (CubeArena.Layout.K a) (CubeArena.Layout.h a)
local notation "raw" => padded (TeamContraction.JointHeader.spelling (geometry++DeclarationBits.spelling word) claims) pad
local notation "dyn" => Inputs.decoder (CubeArena.Layout.header a) saved

/-- Construct the declaration recovery inputs from the physical compact stream,
the addressed pre-boot frame, and the actual powered decoder and minimum returns.
The coordinate and dense rows in the conclusion are the words from that stream. -/
theorem ofPublicBoot
    (loaded : a.header.Loaded (readings pub) (readings m)) (profile : a.header.profile=geometry.length)
    (bc : frameField (readings pub) (readings m) 61=a.h*a.b) (powers : frameField (readings pub) (readings m) 62=a.powerBase)
    (start : frameField (readings pub) (readings m) 25=saved) (copied : FlatAt m saved raw)
    (extent : saved+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (run : Evaluator.Returns (.seq (publicBoot a.n width) CubeLengths.minimum) pub mac r m) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨out,after,es,fs,_,boot,minimum⟩ := Runs.seq_iff.mp run.property
  obtain ⟨t,mt,gs,hs,_,pow,prepared⟩ := Runs.seq_iff.mp boot
  obtain ⟨u,mu,ds,js,_,installed,decoded⟩ := Runs.seq_iff.mp prepared
  let frame := readings pub 0
  have fit := staticFits_of_arena a w frame room.primary room.alphabet room.positive room.stopFit
  have decoderFit := decoderFits_of_copy a.header w a.n width frame saved geometry claims pad word
    room.axes profile extent fit
  have ⟨_,labelFit⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) room.stopFit
  have sumRoom := columnSum_room a w room.stopFit
  have ⟨valid,image⟩ := (publicBoot_run pub mac r m a saved geometry claims pad word loaded room.axes profile bc powers
    start copied room.primary extent room.alphabet room.stopFit labelFit fit decoderFit sumRoom).sound boot
  have rows : DecodedRows a (readings pub) saved word (readings m) (.ofWords out after) := image
  have fields := rows.minimumLayout a (readings pub) saved word (readings m) _ room.axes
  change CubeLengths.layout (readings pub) (readings after) = _ at fields
  obtain ⟨bank,sep,top⟩ := arenaExtents a
  have headLow : a.header.header+13 ≤ a.header.packetBase := by unfold Inputs.packetBase; omega
  have low := room.primary
  have high := room.stopFit
  change a.packetEnd+8+a.h ≤ a.powerBase at sep
  have powImage : readings mt=CubePowers.image a.header.d a.powerBase (a.n+1) (readings m) :=
    (((CubePowers.install_run pub mac r m a.header.d (a.n+1) a.powerBase loaded.d (loaded.a.trans room.axes)
      powers room.alphabet (by omega) (by omega) labelFit).asTest (by decide)).sound pow).2
  have same (j : ℕ) (hj : j<112) : frameField (readings pub) (readings mt) j = frameField (readings pub) (readings m) j := by
    rw [powImage]
    simp [frameField,CubePowers.image,show ¬ a.powerBase ≤ readings pub 0+j by omega]
  have source : a.header.Loaded (readings pub) (readings mt) :=
    ⟨(same 63 (by decide)).trans loaded.header,(same 59 (by decide)).trans loaded.d,
     (same 60 (by decide)).trans loaded.a,(same 109 (by decide)).trans loaded.blocks,
     (same 110 (by decide)).trans loaded.profile,(same 111 (by decide)).trans loaded.cap⟩
  have static : readings mu=a.header.image a.n width (readings mt) :=
    (((install_run pub mac t mt a.header source fit).asTest (install_deterministic ..)).sound installed).2
  have atFrame : HeaderDecode.AtFrame dyn (readings pub) (readings mu) :=
    static ▸ a.header.decoder_at a.n width saved (readings pub) (readings mt) source ((same 25 (by decide)).trans start) low
  have packet : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have sizes : CubeLengths.Fits w (readings pub) (readings after) := by
    refine ⟨by omega,?_,?_,?_,?_⟩
    · rw [show frameField (readings pub) (readings after) 63=a.header.header from rows.2.1.header]
      omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; omega
    · rw [fields]; dsimp only; have := room.axes; omega
  refine ⟨valid,⟨⟨dyn,u,mu,⟨⟨js,out,after⟩,decoded⟩,⟨⟨fs,run.val.2⟩,minimum⟩,decoderFit,atFrame,by omega,?_,?_,?_,
    sumRoom,rfl,room.axes,sizes,congrArg CubeLengths.Layout.claimed fields,congrArg CubeLengths.Layout.totals fields,
    (congrArg CubeLengths.Layout.coordinates fields).trans room.axes.symm,congrArg CubeLengths.Layout.chosen fields,
    rows.2.2.2.2.2.1⟩⟩⟩
  · change a.header.header+12 < _; omega
  · exact packet.le
  · left
    change a.header.header+13+a.header.entries+a.header.entries ≤ a.header.header+13+2*a.header.entries
    omega


/-- At the genuine public writer entry, the physical joint pins and common
header copy supply the declaration checks for any returning schedule. The
label and interval passes retain the copy and primary operands before the
three powered decoder passes and first-minimum guard execute. -/
theorem ofWriterHistory
    (f : RoutingISA.BroadcastFrame) (old : Fin 81 → Word w) (fresh gates outputs bitWidth off ell : ℕ)
    (pins : BootPins pub f (jointFields (a.extension old) fresh geometry.length gates outputs bitWidth off ell
      a.header.d a.n a.header.blocks a.b a.h a.s) raw m)
    (shape : a.header=geometryInputs fresh geometry.length gates outputs bitWidth w a.header.d a.n a.header.blocks a.b a.h a.s)
    (extent : f.dst+(raw).length ≤ a.header.header) (room : a.ReplayRoom w (readings pub 0))
    (labelsFit : LabelPrefixFits (pub 0).val w (readings m))
    {es : List (TeamRAM.Event w)} {out : Bank w} {after : Memory w}
    (history : Evaluator.WriterHistory a.n width pub mac r m es out after) :
    ∃ valid : declarationInRange word, Nonempty (DeclarationReturn
      (⟨⟨readCode (a.n+1) word.1,valid.1⟩,fun pair j => readCode (a.header.cap+1) (word.2 pair j)⟩ :
        LengthDeclaration a.n a.header.d) pub mac) := by
  obtain ⟨s₁,m₁,_,_,_,labels,rest⟩ := Runs.seq_iff.mp history.prefixRun
  obtain ⟨s₂,m₂,_,_,_,intervals,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,powers,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,installed,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,decoded,rest⟩ := Runs.seq_iff.mp rest
  obtain ⟨_,_,_,_,_,minimum,_⟩ := Runs.seq_iff.mp rest
  have kept := (labelPrefix_preserved pub mac labelsFit (labels.seq intervals)).1
  have stop := room.stopFit
  have bounds := a.separated
  have base : readings m ((pub 0).val+48)=a.publicBase :=
    pins.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega)
  have before := header_le_publicBase a
  have middle := pins.below (room.primary.trans before) (extent.trans before)
    (fun addr inside => kept addr (base.symm ▸ inside))
  have fit := staticFits_of_arena a w (pub 0).val room.primary room.alphabet room.positive stop
  have bank : a.header.header+13+2*a.header.entries+a.header.a < 2^w := fit.bank
  have ⟨block,_⟩ := bootScalars_of_arena a w room.alphabet (Nat.pos_of_mul_pos_right room.payload) stop
  have len : geometry.length ≤ (raw).length := by simp only [TeamContraction.JointHeader.padded,TeamContraction.JointHeader.spelling,List.length_append,List.length_cons,List.length_replicate]; omega
  have power := (arenaExtents a).2.2
  obtain ⟨loaded,bc⟩ := resident_inputs pub m₂ (a.extension old) fresh geometry.length gates outputs bitWidth off ell
    a.header.d a.n a.header.blocks a.b a.h a.s middle.extension (shape ▸ fit) (by omega) block
  exact ofPublicBoot pub mac s₂ m₂ a f.dst geometry claims pad word (shape ▸ loaded) (congrArg Inputs.profile shape)
    bc (middle.arenaOperand a old fresh geometry.length gates outputs bitWidth off ell rfl (by omega))
    middle.saved middle.copy extent room ⟨⟨_,_,_⟩,(powers.seq (installed.seq decoded)).seq minimum⟩

end FiniteEvaluator.DeclarationReturn

end BorderVNP
end Computability
end OAI

end
