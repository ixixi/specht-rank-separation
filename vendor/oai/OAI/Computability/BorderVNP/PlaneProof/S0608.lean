module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0595
public import OAI.Computability.BorderVNP.PlaneProof.S0581B
public import OAI.Computability.BorderVNP.PlaneProof.S0598
public import OAI.Computability.BorderVNP.PlaneProof.S0582
public import OAI.Computability.BorderVNP.PlaneProof.S0552B
public import OAI.Computability.BorderVNP.PlaneProof.S0598B
public import OAI.Computability.BorderVNP.PlaneProof.S0568
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0552
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarNativeNextSelection

/-! # Agreement of the measured calendar and its selected sparse calls

The calendar returns a continuation for the selected pin, measured clock
and sparse input. Its selection theorem specializes the native call
identity to the exact operands of that calendar, including the returned
call whose private inputs are charged at the selected clock.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction.ProcessorSlots

/-- Apply the native selection identity to the particular call made by the
calendar, retaining the calendar selector itself on the left side. -/
private def measuredSourceAgreement : TermElabM (Expr × Expr) := do
  let cal ← mkConstWithLevelParams ``SignedCalendarAt.frozenNativeNext
  let info ← getConstInfo ``SignedCalendarAt.frozenNativeNext
  lambdaTelescope info.value! fun calendar _ => do
    let selection := mkAppN cal calendar
    forallBoundedTelescope (← inferType selection) (some 3) fun measured _ => do
      unless measured.size == 3 do throwError "expected the pin, measured clock, and sparse source"
      let actual := mkAppN selection measured
      let some call ← whnfUntil actual ``BootedPinStart.nativeNext |
        throwError "the frozen selector does not select a native measured call"
      -- The native identity has the same parameters as this native call.
      let read := mkAppN (← mkConstWithLevelParams ``BootedPinStart.nativeNext_eq) call.getAppArgs
      let equal ← inferType read
      let some (carrier, _, chosen) := equal.eq? | throwError "the native selector did not return an equality"
      let target := mkApp3 equal.getAppFn carrier actual chosen
      let parameters := calendar ++ measured
      return (← mkForallFVars parameters target, ← mkLambdaFVars parameters read)

open Elab.Command in
run_cmd liftTermElabM do
  let (statement, proof) ← measuredSourceAgreement
  -- Naming the complete proposition keeps its exported signature compact.
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.MeasuredNativeNextSelection
  addDecl (.defnDecl {
    name := claim
    levelParams := []
    type := mkSort .zero
    value := statement
    hints := .abbrev
    safety := .safe })
  addDocStringCore claim "On each measured calendar pin the continuation is the family chosen by its sparse calls."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenNativeNext_selection
  addDecl (.thmDecl {name:=n, levelParams:=[], type:=mkConst claim, value:=proof})
  addDocStringCore n "The measured calendar continuation equals the original sparse continuation on every supported exterior and team."

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedPublishedSourceBanks

/-! # Protected reader fields from the deployed positive site’s published pin -/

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

open SignedTaskArena Routing RoutingISA.Evaluator JointHeader BorderVNP.Cube RoutingISA.CompactMachine

local notation3 (prettyPrint := false) "geomOff" => StartupArena.literal A₀/4
local notation3 (prettyPrint := false) "stripeWidth" => GeometryAdviceRate.stripeWidth
  (GeometryOutput.packetCount reserve (Table.size t) o field*rw) r
local notation3 (prettyPrint := false) "geom" => Allocation.stripe fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "geometryBits" => fun _ : Fin (R+1) =>
  GeometryAdvice.serialized (GeometryAdvice.packet (w:=rw) fresh (Allocation.packed fresh reserve (Table.size t) o field rw)
    t (fun i => StartupArena.broadcastBase A₀+1+Fin.val i))
local notation3 (prettyPrint := false) "strings" => W.seedLiteralMatrix pos (ParseTable.signedLiteralCode ord) sites edges ports
  copies bundles (headerFactor*logWidth r (k+1))
local notation3 (prettyPrint := false) "deployed" => reader.deployedFrozenSites physical P S fit W pos sites edges ports
  copies bundles headerFactor L t task exteriorBudget
local notation3 (prettyPrint := false) "extra" u => Allocation.fields (pinned u) fresh reserve (Table.size t) o field geomOff stripeWidth
local notation3 (prettyPrint := false) "payload" u => reader.packetAt (ReaderPlacement.inArena A₀
  (places u).valuation (places u).entry (places u).totals (extra u))
local notation3 (prettyPrint := false) "signedRaw" => rawAddress A₀ task.cube.header.profile task.cube.n task.cube.header.d
  task.cube.header.cap

open Physical Scatter Scatter.Assignment TeamRows Diagonal.Layout DiagonalTallyPacketEmit

set_option maxHeartbeats 3400000
set_option maxRecDepth 8500

/-- Every original positive team's reached source has the boot's true reader
and subtotal header. The independently returned directory also supplies the
signed pointer array. All three observations use the stored publication of the
installed site and its actual protected low memory. -/
theorem ChosenReader.deployed_published_source_banks
    (fixed : Routing.Block (R+1)) (regions : JointRoom dir first a (signedBootStripe first) geom)
    (copiesFit : reader.packetBitCount ≤ r) (ceiling : (A₀).next < 2^rw) (hw : 0<rw)
    (teams : task.cube.teams=R+1) (teamFit : R+1<2^rw) (secondary : (A₀).next ≤ task.cube.header.header)
    (endFits : task.endAddress rw query guesses reader.gates < 2^rw) :
    let T := deployed
    let G := wiringWith physical P T indexWidth link (k+1) ec fit
    let off := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun u => (A₀).unitAddresses off (payload u)
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).Fitted G u (payload u) (T.publicWords u) off ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ T.limit.val) →
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z})
      (B : (i : Fin (R+1)) → BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val i)
      (active : (i : Fin (R+1)) → (B i).start.Prefix task.id) (u : Fin (R+1))
      (p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw), p.bits=observed L x.val fixed →
      BootedPinStart.PublishedSourceReadback task B active u A₀ p origin
        (6+3*reader.gates+query) indexWidth := by
  intro T G off args frame loc ready pin x B active u p header
  have start := reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit secondary endFits ready pin x u (B u)
  have seed := (start.2.2.2 p header).1
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw :=
    (observed_length L x.val fixed).symm.trans ((congrArg List.length header).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  have atFrame : (T.publicWords u 0).val=(A₀).frame := op.frameBase_word ((ordinary).publicWords u) fitsAll.1
  have ge : (A₀).next≤origin := by unfold Allocation.dest Allocation.temp; omega
  intro wire₀ hdr₀ len₀ pub₀ op₀ regs₀ mem₀ who F sourceAt proto amount route owned
  exact BootedPinStart.publishedReadbackFromBoot task B active u A₀ p origin (6+3*reader.gates+query) indexWidth
    bounds.2.2.2.2.2.2 bounds.2.2.2.2.2.1 rfl rfl atFrame size seed ge secondary F sourceAt owned

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPrefixSparseReportClock

/-! # The sparse argument and funded report source on the very same native prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM BorderVNP.Cube Evaluator Evaluator.ScheduleClock SignedTaskArena CellSparse CellSparse.Packet
open CellSparse.Packet.Source CellPacket CellPacket.Supplement DiagonalTallyAllocation SparseExterior TypedTaskBuilder

open BorderVNP.Cube.Physical BorderVNP.Cube.TeamRowClock BorderVNP.Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacketGeometry CellDispatch Packing.BundleDirectory
open DiagonalTallyCellReports.ReportDirectory

variable {teams n w axes b h K symbols : ℕ} (id : TableEntry axes b h K symbols → ℕ)
    (U : Fin (teams+1) → PinStart SparseExterior.driver n w) {agent : Fin (teams+1)} (p : (U agent).Prefix id)
local notation3 (prettyPrint := false) "pub" => (U agent).pub
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n (U agent).routines
local notation3 (prettyPrint := false) "visit" => PinStart.visits id U p
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (visit).reports.val.2.1 (visit).reports.val.2.2).symm (visit).arguments
local notation3 (prettyPrint := false) "bank" => (stages).2.1.val.2.1
local notation3 (prettyPrint := false) "buf" => (visit).controls.val.2.2

variable {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
    (dir : Packing.Directory.Layout)

set_option quotPrecheck false
local notation "R" => a.controlRows agent.val frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before raw (R).cells
local notation "idx" => globalCell (R).toLayout raw
variable (patch : SparsePatch (w:=w) (Fin dir.entries) (a.controlRows agent.val frame offsets ctl live ports) (readings e.output))
    (row : (i : Fin ((a.controlRows agent.val frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
      SparseCell a f orig data i.val)
local notation "src" => Batch.produced R raw patch.placed patch.geometry patch.extra
local notation "field" => SparseEmission.globalCells (team:=agent.val) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live)
  (ports:=ports) e row
local notation "os" => fun i => field (idx i)
local notation "sl" => batchLayout a frame ctl num
local notation "task" => fun i => ((os) i).typed sl (src i).typed
local notation "logical" => fun c => SparseExterior.logicalCell (patch.placed c) (patch.extra c) (field c).field

variable {E I P A : Type} [Fintype P] {wp wd copies H B : ℕ}
    (D : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (assigned : ℕ → ℕ)
    {J : ℕ} (L : ReportLayout) (home : Fin J → Fin a.cube.cells) (payload : Fin J → ReportBundle)
    (eb supply privateWidth : ℕ → ℕ) (digits : ℕ → Fin L.gadgets → Fin L.countWidth → Bool)
    {q : ReportCursor} (tape : ℕ → Bool) (position : ℕ → ℕ)
local notation "owner" => scheduledCellOwner a.cube D label assigned
local notation "baseRow" => sourceCell L home payload eb supply privateWidth digits
local notation "baseReports" => sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits
variable (seed : PreparedReportInput (U agent).pub (PinStart.visits id U p).controls.val.2.2
    (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output))
      eb supply privateWidth digits) q dir.description)
local notation "atReported" => fun c : ℕ => (baseRow c).withTape tape (position c)
local notation "sample" => fun c : Fin a.cube.cells => (atReported) c.val
local notation "sampledReports" => ((List.range a.cube.cells).filter (fun c => decide ((R).owner raw c=agent.val))).map (atReported)

variable (fp : ((U agent).pub 0).val=frame) (facts : ReachedReportCells (n:=n) e patch row dir.description)
    (address : patch.built=((argumentVisitsEquiv (U agent).pub (CompactMachine.install SparseExterior.driver n (U agent).routines)
      (PinStart.visits id U p).reports.val.2.1 (PinStart.visits id U p).reports.val.2.2).symm
      (PinStart.visits id U p).arguments).2.1.val.2.2)
    {z ns ne np nc : ℕ} {bits : P → ℕ} (N : Network z P bits) (host : N.Site → Fin a.cube.cells)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (ord : N.CrossingEdge host ≃ Fin nc)
    (cables : CableRows N host edge port f.host (readings orig))
    (pp lp : ℕ → ℕ × ℕ)
    (physicalRows : (List.range f.count).map (f.row (readings orig))=dir.directory pp lp)
    (located : RowLocations (dir.directory pp lp) (Fin.val : Fin a.cube.cells → ℕ) recv incoming)
    (boxRows : dir.OriginalBoxRows pp (fun c : Fin a.cube.cells => patch.placed c.val))
    (bundleEntry : Fin J ↪ Fin dir.entries) (sentTo : ∀ j, (pp (bundleEntry j).val).1=(home j).val)
    (literal : 0<dir.literal/2) (descriptionFits : dir.description≤dir.literal/2)
    (pairBound : ∀ pair, load (cablePair ord (crossSrc N host) (crossDst N host) label)
      (crossWidth N host ∘ ord.symm) pair ≤ a.cube.header.blocks*(a.cube.h*a.cube.b))
    (template : LiveWords.Template E I (Fin dir.entries) ns (a.cube.cells+1))
    (site : Fin ns → Fin (a.cube.cells+1)) (arg : E → ℕ) (emit : Fin ns → I → ℕ)
    (shape : TypedBatch.SourceFootprint (fun c => patch.placed c.val) (template.directory site arg emit))
    (pubRoom : (a.cube.cells+1)+template.atoms.length+(a.cube.cells+1) ≤ 2^wp)
    (descRoom : (a.cube.cells+1)+(Schema.coords template.chunkLabels.length).length+(a.cube.cells+1) ≤ 2^wd)
    (counts : ∀ c : Fin a.cube.cells, (patch.placed c.val).reports.length=L.gadgets)
    (fieldDigits : ∀ c : Fin a.cube.cells, ∀ g ∈ (patch.placed c.val).reports, g.length=L.countWidth)
    (body : ∀ c < (a.controlRows agent.val frame offsets ctl live ports).cells,
      (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c=
        (a.controlRows agent.val frame offsets ctl live ports).team → ∀ j,
      (patch.placed c).headerWidth+(boxBody ((patch.placed c).factors j)).length ≤ dir.description)
    (owners : ∀ c : Fin a.cube.cells, (a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output) c.val=
      scheduledCellOwner a.cube D label assigned c)
    {banks : CellBanks.Layout}
    (reportOutput : orig=(PinStart.visits id U p).reports.val.2.2)
    (tailTable : a.before.tailWidths=L.tailWidths)
    (alloc : ReportAllocation a.before a.after banks L
      (sourceCells L home payload agent.val ((a.controlRows agent.val frame offsets ctl live ports).owner (readings e.output)) eb supply privateWidth digits) q)
    (emitExtras : patch.extra=seedExtras (visitedReportRows (a.controlRows agent.val frame offsets ctl live ports)
      (readings e.output) (sourceCell L home payload eb supply privateWidth digits)) q)
    (marked : ((c : {c : Fin a.cube.cells // scheduledCellOwner a.cube D label assigned c=agent.val}) ×
      UsePositions (((sourceCell L home payload eb supply privateWidth digits c.val.val).withTape tape
        (position c.val.val)).bundles)) ↪
      Diagonal.CellEntries.PowerSlot (Fin copies) (Fin H) B)

local notation3 (prettyPrint := false) "paidReports" native =>
  ∃ S : SparseReportSources (Fin dir.entries) E I P a.cube D label recv incoming assigned agent.val dir.description
    wp wd copies H B (PinStart.SparseSource.source native) f (readings orig) R raw,
    S.LocalReadback (team:=agent) patch.geometry patch.placed patch.extra field (sample) baseReports sampledReports ∧
    PreparedReportInput pub buf (S.reportRows (team:=agent)) q dir.description

include seed fp facts address cables physicalRows located boxRows sentTo literal descriptionFits pairBound shape pubRoom
  descRoom counts fieldDigits body owners reportOutput tailTable alloc emitExtras marked

set_option maxHeartbeats 2200000 in
/-- Recover the sparse and report charges from a previously saved native
submission on the same pre-call prefix. This preserves the particular chosen
argument, including other physical readbacks retained by the caller. -/
theorem _root_.OAI.Computability.BorderVNP.RoutingISA.Evaluator.ScheduleClock.SparseReportSources.reachedFromRoster (native : PinStart.SparseSource id U p)
    (roster : ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source)
    (owned : native.source.owned=os) (tasks : native.source.tasks=task) : paidReports native := by
  have finalImage : readings (stages).2.1.val.2.2=(R).toLayout.published raw := address ▸ patch.image
  have submitted : native.source.tasks=fun j =>
      (SparseExterior.supplementalRow R raw native.source.layout field patch.placed patch.geometry patch.extra j).typed := by
    rw [roster.layout]
    exact tasks
  have orderedRows : sourceCells L home payload agent.val ((R).owner raw) eb supply privateWidth digits =
      visitedReportRows R raw baseRow := (visitedReportRows_scan R raw baseRow).symm
  have rowTail (j : Fin num) : (row j).tail.length=(baseRow (row j).number.val).tailWidth := by
    have selected := global_spec (R).toLayout raw j.isLt
    have owned : (R).owner raw (row j).number.val=(R).team := (facts.ownerOrder j) ▸ selected.2.1
    have width := returned_owned_width R raw baseRow (fun _ => rfl) orderedRows alloc seed
      (visit).reports (row j).number.val (row j).number.isLt owned
    have stored := (row j).tailLength
    have memory := congrArg (fun m : Memory w => readings m (a.before.tailWidths+(row j).number.val)) reportOutput
    have address := congrArg (fun base => readings (visit).reports.val.2.2 (base+(row j).number.val)) tailTable
    exact stored.symm.trans (memory.trans (address.trans width))
  let cursor (c : Fin a.cube.cells) := visitedLocalCursor R raw (atReported) q c.val
  let base (c : Fin a.cube.cells) := L.bundleTable+6*((sample) c).first
  let source (c : Fin a.cube.cells) := visitedBundleMemory R raw (atReported) q buf c.val
  have scanned := PreparedReportInput.visitedSource R raw q baseRow seed tape position
  have bind (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      patch.extra c.val=bindingRows ((sample) c).bundles (cursor c) := by
    rw [emitExtras]
    exact visited_seedExtras_sampled R raw baseRow q (fun _ => rfl) tape position c.val c.isLt ((owners c).trans owned)
  have bundles (c : Fin a.cube.cells) (owned : owner c=agent.val) :
      bundleInputs w L dir.description ((sample) c).bundles (cursor c) (base c) (source c) :=
    PreparedReportInput.ownedBundleAt R raw (atReported) scanned c.val c.isLt ((owners c).trans owned)
  exact SparseReportSources.localLaunch e agent row facts.ownerOrder pub (stages).2.1.val.2.2 dir
    patch.placed patch.geometry patch.extra D label recv incoming assigned L home payload eb supply privateWidth digits
    tape position native.source roster fp finalImage owned submitted N host edge port ord cables pp lp physicalRows located
    boxRows bundleEntry sentTo literal descriptionFits pairBound template site arg emit shape pubRoom descRoom cursor base
    source rowTail counts fieldDigits body owners bind bundles marked seed

set_option maxHeartbeats 2200000 in
/-- One physical pre-call computation supplies its original native packet, its
owner roster, the proposed report rows, their funded scanner input and the
generated calls on the returned prefix memory. -/
theorem SparseEmission.launched_report_clock_on_prefix {u v k : ℕ}
    (place : a.SparsePlacement frame ctl) (geo : SparseGeometry a f offsets ctl)
    (limit : a.endAddress w u v k<2^w)
    (word : readings orig (frame+30)=w) (controls : ∀ i : Fin 37, readings orig (ctl+i.val)=a.controls i.val)
    (taskFields : (R).toLayout.Fields raw)
    (last : Returns (.block [CellPacket.Supplement.Batch.entry,SparseExterior.prepare,TypedBatch.entry]) pub mac bank patch.built)
    (returned : last.val.2=(visit).arguments.val.2) :
    (∃ native : PinStart.SparseSource id U p,
      native.logicalAt=logical ∧
      native.bytesAt=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) ∧
      ProducedRoster a R raw patch.placed patch.geometry patch.extra native.source ∧
      native.source.count=num ∧ native.source.owned=os ∧ native.source.tasks=task ∧
      (∀ i : Fin num, native.source.owned i.val=(row i).owned (fit:=fit) (cells:=cells)) ∧
      paidReports native) ∧
    ∃ out : GeneratedCells SparseExterior.driver n pub p.2.val.2.2, out.cell=logical ∧
      out.payload=(fun c => Packet.input ((logical) c).directory ((logical) c).privateWires (field c).field.bytes) := by
  obtain ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt⟩,calls⟩ :=
    SparseEmission.launched_on_prefix id U p e patch row place geo limit fp word controls taskFields facts.ownerOrder facts.rank facts.publicEnd
      facts.geometry dir.description facts.originals facts.sup facts.stored facts.sizes facts.paid address last returned
  refine ⟨⟨native,logicalCells,bytes,roster,len,owned,tasks,rowAt,?_⟩,calls⟩
  exact SparseReportSources.reachedFromRoster id U p e dir patch row D label recv incoming assigned L home payload eb supply
    privateWidth digits tape position seed fp facts address N host edge port ord cables pp lp physicalRows located boxRows bundleEntry sentTo
    literal descriptionFits pairBound template site arg emit shape pubRoom descRoom counts fieldDigits body owners reportOutput
    tailTable alloc emitExtras marked native roster owned tasks

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedPostInputs

/-! # Simultaneous owned header, reader and source lookup on the selected public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator ProcessorSlots

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
    {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
    (sa : SignedTaskArena.Layout)
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d} {group : Fin sa.cube.header.d → Fin (R+1)}
    {owners : (Packet sa.cube.n sa.cube.header.d sa.cube.header.blocks → Selector sa.cube.n sa.cube.K sa.cube.h) →
      Fin sa.cube.header.d → Fin (R+1)} {template : Frame} {rows : ℕ}

open CellMacro.Generator RoutingISA.CompactMachine RoutingISA.Evaluator RoutingISA.Pins JointHeader SignedTaskArena
open PackedHistoryCircuit

variable {pub : Fin (R+1) → Arg → Word w}
  {reg : Fin (R+1) → Bank w} {args : Fin (R+1) → UnitAddresses}
  (B : (u : Fin (R+1)) → BootedPinStart SparseExterior.driver G pub reg args pin ext u)
  (active : (u : Fin (R+1)) → (B u).start.Prefix sa.id) (u : Fin (R+1))
local notation3 (prettyPrint := false) "history" => PinStart.ownedVisits (ar:=sa.cube) (fun t => (B t).start) active
local notation3 (prettyPrint := false) "V" => PinStart.visits sa.id (fun t => (B t).start) (active u)
local notation3 (prettyPrint := false) "afterPin" => ((B u).pins (active u).1).val.2
set_option maxRecDepth 7500
set_option maxHeartbeats 2200000


variable {exteriorHeader : List Bool}
    {publicAt : HeaderExterior L exteriorHeader → Fin (R+1) → Arg → Word w}
    {macAt : HeaderExterior L exteriorHeader → Fin (R+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior L exteriorHeader → Fin (R+1) → Bank w}
    {memAt : HeaderExterior L exteriorHeader → Fin (R+1) → Memory w}
    (F : PreparationFrame G L sa.cube decl exteriorHeader pin publicAt macAt regsAt memAt)


open Crossing BorderVNP.Packing BorderVNP.Packing.RoutingOutputs RoutingISA.LocalRow

local notation3 (prettyPrint := false) "machine" => install SparseExterior.driver n (B u).start.routines

/-- All protected post operands use one selected preparation frame, its own
replayed origin and the identical emitted writer. The lookup is valid for
every subsequent gadget count on the actual local team. -/
theorem PreparationFrame.ReturnedOwnershipAt.postInputs
    {v : NativeAssignments.Routed (b:=sa.cube.b) (s:=sa.cube.s) owners}
    (origin : HeaderExterior L exteriorHeader)
    (owned : F.ReturnedOwnershipAt sa origin ext template rows v history)
    (A : StartupArena) {res side blocks hdrCap digits : ℕ}
    (p : PositiveFields res side blocks hdrCap sa.cube.teams sa.dim digits)
    (dest entries indices : ℕ)
    (read : BootedPinStart.PublishedSourceReadback sa B active u A p dest entries indices)
    (index₀ : Fin A.teams) (slot : ℕ) (reference : ReferencePacket w d) (copy : BroadcastFrame)
    (advice : AdviceLayout) (fields : Pins.ProcessorFields (A.operands index₀ slot reference).layout)
    (header : List Bool)
    (sameLayout : (A.operands index₀ slot reference).layout =
      G.pinLayout u (args u).ibase (args u).hbase (args u).starbase)
    {geo : Memory w}
    (resident : BootResidence (F:=fields) A index₀ slot reference copy advice (pub u)
      (install SparseExterior.driver n (B u).start.routines)
      header (processorMemory (G.processorFields u pin ext (args u).ibase (args u).hbase (args u).starbase) w)
      (reg u) (active u).1 geo)
    (gap : ℕ)
    {D ports : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
    (cell : N.Site → Fin sa.cube.cells) (edgeID : N.Edge ↪ Fin sa.cube.cables)
    (portID : P ↪ Fin ports) (original : Fin F.dataDir.entries → N.Site)
    (live : (Fin F.dataDir.teams × Fin F.dataDir.sites) ↪ P) (preRegs : Bank w) (usedPin profCost : ℕ)
    (sources : PublishedPin sa F.dataDir N cell edgeID portID original live A index₀ slot reference dest gap copy header
      fields (pub u) machine (active u).1 afterPin.1 afterPin.2 preRegs geo usedPin profCost)
    (epoch : Returns epochPlacement (pub u) machine afterPin.1 afterPin.2)
    (published : Returns Directory.ISA.program (pub u) machine epoch.val.2.1 epoch.val.2.2)
    {s z : Bank w} {after : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory sa.cube.n (Tally.selectorWidth sa.cube.n sa.cube.K sa.cube.h) (pub u) machine s
      published.val.2.2 es z after)
    (written : ReturnedWriters sa.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner decl F.group
      (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u)) W)
    (source : F.source origin u=readings W.sharedInput)
    (base : Fin 81 → Word w) (area cables cells raw team subtotal fresh slots gates outputs width off ell : ℕ)
    (literal : reference.extension=signedProfileExtension sa base F.dataDir area cables cells raw team subtotal
      fresh slots gates outputs width off ell)
    (room : sa.after.packed≤2^w) (head : (pub u 0).val+112 ≤ sa.cube.header.header) :
    (ReaderKept A entries indices (B u).memory afterPin.2 (V).owned.val.2.2 ∧
      HeaderSeed sa p (pub u) (rawAddress A res side blocks hdrCap) u.val (V).owned.val.2.2) ∧
      ∀ count, LookupPointers (sa.lookupFrame count) sa.after.ids (pub u 0).val (F.source origin u) := by
  obtain ⟨before,publishedBoot⟩ := read F origin owned index₀ slot reference copy advice fields header sameLayout
    resident gap N cell edgeID portID original live preRegs usedPin profCost sources epoch published W written source
  rw [literal] at publishedBoot
  refine ⟨before,fun count => ?_⟩
  rw [source]
  exact written.signed_lookup sa W base area cables cells raw team subtotal fresh slots gates outputs width off ell count
    publishedBoot room head

end TeamContraction

end BorderVNP
end Computability
end OAI

end
