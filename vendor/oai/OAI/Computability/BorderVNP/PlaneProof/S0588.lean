module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0580B
public import OAI.Computability.BorderVNP.PlaneProof.S0550B
public import OAI.Computability.BorderVNP.PlaneProof.S0551

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedLeadPacket

/-! # The Fourier reader on the physically installed frozen signed tape -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Branch Cover Packing Packing.DeckGrid CellEntries ExternalSew ExternalSew.RowTrace
open VPVNP BurstRAM VerifierNetwork ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar
open TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Pins RoutingISA.Transmission
open GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit TeamScales MvPolynomial
open DiagonalResidueRAM ResidueEntryInput ResidueRates ResiduePins RoutingISA.Evaluator CompactMachine CellMacro.Generator JointHeader
open scoped Classical BigOperators

set_option maxRecDepth 6000
set_option maxHeartbeats 3500000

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


local notation3 (prettyPrint := false) "held" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "off" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve t.size o field*rw) r
local notation3 (prettyPrint := false) "wordExt" u => Allocation.fields (pinned u) fresh reserve t.size o field off ell
local notation3 (prettyPrint := false) "payloads" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve t.size o field rw) t
    (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))

/-- The actual frozen site and its real bootstrap certify the lead reader
on each returning supported prefix. The gate table, extension, guess and
input lengths are those of this very signed deployment. -/
noncomputable def ChosenReader.deployedLeadPacket
    (col : Fin indexWidth → Bool) (ext : Exterior R r link → Bool) (header : List Bool)
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
  let A := A₀
  let z := held
  let G := wiringWith physical P z indexWidth link (k+1) ec fit
  let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
    A.ibase A.hbase task.tallyBits (wordExt v)
  let args := fun v : Fin (R+1) => A.unitAddresses (adviceOffsetWith physical r 32 64 rw (k+1)) (pack v)
  let f := G.transferFrame 0 L.header A.broadcastBase
  ∀ (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col ext 0)
    (_ : BootHeaderState (G.processorFields 0 col ext A.ibase A.hbase (args 0).starbase) f (args 0).advice
      (pack 0) (z.publicWords 0) header B.out B.memory)
    (_ : A.next<2^rw) (_ : task.endAddress rw query guesses reader.gates<2^rw),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack args f B boot ceiling endRoom
  exact reader.leadPacketAfterBoot physical P S fit L (fun _ => task) (fun _ => origin) (fun _ => 0)
          (fun u => wordExt u) dir (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell)
          (fun _ => []) payloads strings task.id SparseExterior.driver col ext header positive copiesFit
          z.limit.val z.burst.val cap B boot ceiling endRoom

/-- On the positive branch the reference data are recovered from the actual
common header. Supply the fitted meter for the deployed block and the
returned protected bank on the supported prefix. -/
noncomputable def ChosenReader.deployedLeadPacketAt
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (three : 2<R+1) (positive : 0 < L.header) (headerCap : L.header≤r*link) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw)
    (secondary : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw)
    (cap : TeamScales.width (k+1) (1/2) ≤ (held).burst.val) :
    let A := A₀
    let z := held
    let G := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let addr := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses addr (pack v)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior G args col rw e})
      (B : BootedPinStart SparseExterior.driver G z.publicWords z.registers args col x.val 0),
      reader.ProtectedReader task A G B z.limit.val z.burst.val cap := by
  intro A z G pack addr args frame loc clock col x B

  have ready (u : Fin (R+1)) : (args u).Fitted G u (pack u) (z.publicWords u) addr ∧
    packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val :=
    ⟨by
      rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports
        copies bundles headerFactor L t task exteriorBudget u]
      exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
        three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
          (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling,clock u⟩
  have get := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
      exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endRoom ready col x 0 B
  exact reader.deployedLeadPacket physical P S fit W pos sites edges ports copies bundles headerFactor L t task
        exteriorBudget col x.val (JointHeader.observed L x.val fixed) positive copiesFit cap B get.2.1 ceiling endRoom

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGuardedPreparationTransport

/-! # Guarded packets along the original preparation equality -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier ResidueRates
open DiagonalResidueRAM VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator
open CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyCellReports
open scoped Classical BigOperators
set_option Elab.async false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7200
set_option synthInstance.maxSize 3000

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {common : CommonField G aux q k s ord} {chart : AdvisedBranch common}
    [Fact common.p.Prime] [Algebra (ZMod common.p) chart.E]
    {R r mult w pin : ℕ} (reader : ChosenReader chart (R+1) r mult w w pin)
local notation "bits" => (pairedTableParameters (k+1) s+2)*pin
local notation "query" => Fintype.card (Board.Physical (pairedTableParameters (k+1) s) pin w (G.Entry ⊕ ι))
local notation "dim" => pairedTableParameters (k+1) s+Fintype.card (G.Entry ⊕ ι)

variable (l : SignedTaskArena.Layout) (A : StartupArena)
    {sites time link inner n : ℕ} {Edge : Type}
    (wire : Wiring R sites time ((pairedTableParameters (k+1) s+2)*pin) link inner n Edge)
    {pub : Fin (R+1) → Arg → Word w} {regs : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
    (col : Fin ((pairedTableParameters (k+1) s+2)*pin) → Bool)
    (boot : (x : {ext // PositiveExterior wire args col w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver wire pub regs args col x.val u)
    (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
open Routing BootedPinStart

/-- Transport the protected packet using the identified physical preparation.
The equality determines the original routed inverse and all report witnesses. -/
theorem ChosenReader.preparedPacketsAlong
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    (issued : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder)
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    {routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v}
    {prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report}
    (same : prep = (decoder.supported limit burst cap run Route Report routed).val) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits prep := by
  rw [same]
  refine fun {Private} => ?_
  exact reader.preparedPacketsOnIssued l A wire col boot limit burst cap decoder issued run routed (Private:=Private)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChargedPostProjection

/-! # The argument and post-call part of a charged native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The argument, input reader, and post executions of one original prefix,
with the same continuation register bank in each returned call. -/
def ChargedPost {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (budget : ℕ)
    (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤budget ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)


/-- Join the genuine front cost to the argument and post on this same return. -/
theorem ChargedPost.withFront {R n w a b h K s : ℕ} {id : Cube.TableEntry a b h K s → ℕ}
    {U : Fin (R+1) → PinStart SparseExterior.driver n w} {used : Fin (R+1) → ℕ}
    {cost : PhaseCharges} {task : SignedTaskArena.Layout} {A : StartupArena}
    {entryWords indexBits dim subt P L F H : ℕ} {run : JointPrefix id U} {u : Fin (R+1)}
    (post : ChargedPost id U cost.argumentsCalls task A entryWords indexBits dim subt P L F H run u)
    (front : used u+traceCost ((U u).pins (run u).1).val.1+
      traceCost (visits id U (run u)).profile.val.1+traceCost (visits id U (run u)).routing.val.1 ≤ cost.core+cost.before) :
    ChargedVisit id U used cost task A entryWords indexBits dim subt P L F H run u :=
  ⟨front,post⟩

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReportInputs

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The fitted source tape and sparse inputs on a decoded preparation -/

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {L : WireLayout (R+1) r link} {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    (fixed : Block (R+1)) {header : List Bool} {pin : Fin d → Bool}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    (S : SourceReports ar owners) (F : PreparationFrame G L ar decl header pin pub mac reg mem)
    (B : F.Builders fixed id owners)

set_option maxHeartbeats 170000
set_option maxRecDepth 6500

/-- At the inverse of the actual source equivalence the scanner on the
source rows chooses exactly the supplied tape. The fitted argument launcher
starts at this same native report return. -/
theorem PreparationFrame.sourceEquiv_report_cut (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let data := (B raw).localRows checked u
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    Nonempty (ReportArgumentCut v.reports (reports u) data.cursor data.description) := by
  intro full raw a checked data v
  let ctl := (((B raw).paths a).returns.mpr checked.property).some u
  have h := F.sourceEquiv_report_visits fixed S B agree q reports u
  exact ⟨data.observedCut ctl (agree.cells raw checked u) (reports u) v.reports
    (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2.1) h)⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
