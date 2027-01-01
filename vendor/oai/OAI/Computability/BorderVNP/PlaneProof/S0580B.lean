module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0544
public import OAI.Computability.BorderVNP.PlaneProof.S0572B
public import OAI.Computability.BorderVNP.PlaneProof.S0525
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0525B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedLeadClock

/-! # The lead reader clock on the physically installed frozen signed tape -/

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

/-- The actual ordinary operand bank in the signed frozen literal is the
startup allocator's unit, including its exact dense advice count. -/
theorem ChosenReader.deployed_publicOperands (u : Fin (R+1)) :
    let A := A₀
    let packet := reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt u)
    (held).publicWords u=(A.operands u (adviceOffsetWith physical r 32 64 rw (k+1)) packet).bank
      ((ordinary).publicWords u) := by
  intro A packet
  let vals := fun _ : Fin (R+1) => task.valuation rw
  let entries := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun v : Fin (R+1) => wordExt v
  exact congrArg (fun o : PacketOperands => o.bank ((ordinary).publicWords u))
    (reader.siteOperands_arenaWith physical P ordinary fit vals entries totals extensions L u)

/-- The chosen deployed literal bounds every returning lead reader before
any later machine acceptance is known. The local receipt can contain
arbitrary declared subtotals. -/
theorem ChosenReader.deployedLeadClock
    (fixed : Routing.Block (R+1))
    (regions : JointRoom dir first a (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell))
    (positive : 0 < L.header) (copiesFit : reader.packetBitCount ≤ r)
    (ceiling : (A₀).next < 2^rw) (hw : 0<rw) (teamFit : R+1<2^rw)
    (param : task.p.parameters=pairedTableParameters (k+1) s)
    (gadgets : Fintype.card (paid.Entry ⊕ ι)=task.p.report.gadgets) (teams : task.cube.teams=R+1)
    (position : (A₀).next ≤ task.cube.header.header) (endRoom : task.endAddress rw query guesses reader.gates < 2^rw) :
    let A := A₀
    let z := held
    let wire := wiringWith physical P z indexWidth link (k+1) ec fit
    let pack := fun v : Fin (R+1) => reader.nativePacket (task.valuation rw) (task.entry rw query guesses reader.gates)
      A.ibase A.hbase task.tallyBits (wordExt v)
    let off₀ := adviceOffsetWith physical r 32 64 rw (k+1)
    let args := fun v : Fin (R+1) => A.unitAddresses off₀ (pack v)
    let frame := fun u => wire.transferFrame u (args u).header (args u).dst
    let loc := fun u => wire.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val) →
    ∀ (col : Fin indexWidth → Bool) (x : {e // PositiveExterior wire args col rw e})
      (B : BootedPinStart SparseExterior.driver wire z.publicWords z.registers args col x.val 0)
      (p : B.start.Prefix task.id),
      ReaderKept A (6+3*reader.gates+query) indexWidth B.memory (B.pins p.1).val.2.2 p.2.val.2.2 →
      let mac := install SparseExterior.driver (k+1) B.start.routines
      ∀ call : Returns callOwnedCells (z.publicWords 0) mac p.2.val.2.1 p.2.val.2.2,
      ∀ finish : Returns (finishExpansion signedOccurrences) (z.publicWords 0) mac call.val.2.1 call.val.2.2,
      ∀ {P₀ L₀ F H : ℕ},
        PinStart.PhysicalPost (teams:=R+1) (d:=pairedTableParameters (k+1) s+Fintype.card (paid.Entry ⊕ ι))
          (width:=rw) 0 task P₀ L₀ F H (z.publicWords 0) mac call.val.2.1 call.val.2.2 finish →
        ∀ ret : Returns leadEntry (z.publicWords 0) mac finish.val.2.1 finish.val.2.2, traceCost ret.val.1 ≤ 7+reader.charge := by
  intro A z wire pack off₀ args frame loc clock col x B p kept mac call finish P₀ L₀ F H post ret
  let edge : Routing.Block (R+1) := ⟨(⟨0,by have h := L.three; omega⟩,⟨1,by have h := L.three; omega⟩),Nat.zero_lt_one⟩
  have headerCap : L.header≤r*link := by have h := L.fits edge; omega
  have ready (u : Fin (R+1)) : (args u).Fitted wire u (pack u) (z.publicWords u) off₀ ∧
      packetUnitBudget (args u).advice.count rw (frame u) (loc u) ≤ z.limit.val := by
    refine ⟨?_,clock u⟩
    rw [show z.publicWords u=_ from reader.deployed_publicOperands physical P S fit W pos sites edges ports copies bundles headerFactor L t task exteriorBudget u]
    exact fitted_programArena physical P z fit L.header reader.packetBitCount u (pack u) ((ordinary).publicWords u)
      L.three positive headerCap (reader.packetAt_length (ReaderPlacement.inArena A (task.valuation rw)
        (task.entry rw query guesses reader.gates) task.tallyBits (wordExt u))).le copiesFit ceiling
  have loaded := (reader.deployed_boot_reader physical P S fit W pos sites edges ports copies bundles headerFactor L t task
    exteriorBudget fixed regions copiesFit ceiling hw teams teamFit position endRoom ready col x 0 B).2.1
  let values := fun _ : Fin (R+1) => task.valuation rw
  let starts := fun _ : Fin (R+1) => task.entry rw query guesses reader.gates
  let totals := fun _ : Fin (R+1) => task.tallyBits
  let extensions := fun u : Fin (R+1) => wordExt u
  let place := fun u : Fin (R+1) => ReaderPlacement.inArena A (values u) (starts u) (totals u) (extensions u)
  let ops := reader.siteOperandsWith physical P ordinary place fit L.header
  have geom := reader.chosen_packet_pin_bounds physical P z fit values starts totals extensions L 0 positive copiesFit ceiling
  have base := (ops 0).frameBase_word ((ordinary).publicWords 0)
    (reader.arena_fitsWith physical P ordinary fit values starts totals extensions L 0 positive copiesFit ceiling).1
  have receipt := SignedTaskArena.joint_ordinary S (fun _ => task) A (fun _ => origin) (fun _ => 0)
    (fun _ => query) (fun _ => guesses) (fun _ => reader.gates) ops dir first pack
    (signedBootStripe first) (Allocation.stripe fresh reserve t.size o field off ell) (fun _ => []) payloads strings 0
  have length : (pack 0).entry.length=6+3*reader.gates+query := DiagonalResidueRAM.payload_length ..
  exact B.supported_lead_ticks reader p task A param gadgets teams rw (extensions 0) (JointHeader.observed L x.val fixed) rfl rfl rfl base
    geom.1 geom.2.1 geom.2.2.1 geom.2.2.2.1 geom.2.2.2.2.1 position geom.2.2.2.2.2.1
    call finish post.receipt post.location post.retained loaded receipt.2.2.2.2.2
    (length.symm ▸ geom.2.2.2.2.2.2) endRoom (length.symm ▸ kept) ret


end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalGuardedPreparedColumn

/-! # The checked packet after fixing the actual prepared equivalence -/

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

/-- The last packet after the continuation and the original prepared reader
equivalence have already been fixed. It retains the same physical prefix for
every possible report proposal. -/
def ChosenReader.GuardedPreparedColumn
    (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    (reserve groups capacity digits : ℕ) {Hist : Type} {Route : Hist → Type}
    {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (prep : JointBeforeCells (BootedPinStart.supportedTeam l.id boot limit burst cap run) ≃
      PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report) : Prop :=
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    ∀ {Private : Hist → Type}
      (joined : ∀ x (p : (u : Fin (R+1)) → (teams x u).Prefix),
        JoinedCells (fun u => (teams x u).pub) (fun u => (teams x u).postMemory) (fun u => (teams x u).generated) p)
      (banks : ∀ f : PreparedFields (Fin bits → Bool) Hist (Fin ((R+1)*dim*digits) → Bool) Route Report,
        (joined (prep.symm f).1 (prep.symm f).2).Private ≃ Private f.2.1)
      {i : Fin bits → Bool} {hist : Hist} {v : Route hist × Private hist}
      (rows : PreparedCellRows teams joined prep banks i hist v)
      (fields : PositiveFields reserve l.cube.n groups capacity (R+1) dim digits)
      (actualRows : Fin (R+1) → Fin dim → ℕ) (trueColumn : Fin dim → ℕ),
      (∃ H : rows.candidate.Completion fields,H.rows=actualRows ∧ (∀ proposed t,H.Protected rows.candidate proposed t l A) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c) →
      (∀ z : JointBeforeCells teams, let b := boot ⟨z.1.val,z.1.property.1⟩ 0
        ReaderKept A (6+3*reader.gates+query) bits b.memory (b.pins (z.2 0).1).val.2.2 (z.2 0).2.val.2.2) →
      ∃ H : rows.candidate.Completion fields, Nonempty (reader.CompletedPacket wire rows.candidate H i col) ∧
        ∀ c,(∑ t,H.rows t c)=trueColumn c

/-- The packet on a checked decoder is a packet on exactly its returned
preparation, including every independent native subtotal and report. -/
theorem ChosenReader.preparedPacketsOnIssued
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
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v) :
    reader.GuardedPreparedColumn l A wire col boot limit burst cap run reserve groups capacity digits
      (decoder.supported limit burst cap run Route Report routed).val :=
  issued run routed

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedJointCharge

/-! # Full native clock on the original returned source tuples -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator TeamContraction.ProcessorSlots
open RoutingISA.SignedTaskArena ScheduleClock

/-- The measured front and constructor on one genuine native prefix, together
with the preserved reader and actual physical receipts for every returning call
and its suffix. All registers, traces and memories come from the same visit. -/
def ChargedVisit {R n w a b h K s : ℕ} (id : Cube.TableEntry a b h K s → ℕ)
    (U : Fin (R+1) → PinStart SparseExterior.driver n w) (used : Fin (R+1) → ℕ)
    (cost : PhaseCharges) (task : SignedTaskArena.Layout) (A : StartupArena)
    (entryWords indexBits dim subt P L F H : ℕ) (run : JointPrefix id U) (u : Fin (R+1)) : Prop :=
  let p := run u
  let v := visits id U p
  let input := afterRoute id U p
  let mac := install SparseExterior.driver n (U u).routines
  used u+traceCost ((U u).pins p.1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
      cost.core+cost.before ∧
  traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2≤cost.argumentsCalls ∧
  ReaderKept A entryWords indexBits (U u).memory ((U u).pins p.1).val.2.2 p.2.val.2.2 ∧
  ∀ call : Returns callOwnedCells (U u).pub mac p.2.val.2.1 p.2.val.2.2,
    ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac call.val.2.1 call.val.2.2,
      Nonempty (PhysicalPost (teams:=R+1) (d:=dim) (width:=subt) u task P L F H
        (U u).pub mac call.val.2.1 call.val.2.2 z)

end RoutingISA.Evaluator.PinStart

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

variable (task : SignedTaskArena.Layout) (A : StartupArena) (cost : PhaseCharges)
    (entryWords indexBits tallyDim subt P L₀ F H : ℕ)
local notation3 (prettyPrint := false) "measuredAt(" z ")" =>
  ∀ u : Fin (R+1), PinStart.ChargedVisit id (U (z).1) (fun u => (B (z).1 u).used) cost task A entryWords
    indexBits tallyDim subt P L₀ F H (z).2 u

set_option maxHeartbeats 1100000 in
include decoder in
/-- The issued source suffices for every supported native tuple: invert the
public routing and reporting returns, keeping the reached memory of every
team, then assemble the calibrated clock on the original tuple. No terminal
consistency is required of the issued reports. -/
theorem PreparedHistoryDecoder.clockFromIssued
    (source : ∀ f : Issued, measuredAt(routedBareTuple routed f))
    (x : {e // PositiveExterior G args pin w e ∧ active e}) :
    let nodes := B ⟨x.val,x.property.1⟩
    let starts := fun i => (nodes i).start
    let used := fun i => (nodes i).used
    ((∀ (tuple : PinStart.JointPrefix id starts) u, let v := PinStart.visits id starts (tuple u)
        used u+traceCost ((starts u).pins (tuple u).1).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤
          cost.core+cost.before) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let arg := PinStart.afterRoute id starts (tuple u)
        traceCost arg.val.1+privateDirectoryTicks (pub u) arg.val.2.2 ≤ cost.argumentsCalls) →
      (∀ (tuple : PinStart.JointPrefix id starts) u, let path := tuple u
        let lib := install SparseExterior.driver n (starts u).routines
        ReaderKept A entryWords indexBits (nodes u).memory ((nodes u).pins path.1).val.2.2 path.2.val.2.2 ∧
        ∀ call : Returns callOwnedCells (pub u) lib path.2.val.2.1 path.2.val.2.2,
          ∀ z : Returns (finishExpansion signedOccurrences) (pub u) lib call.val.2.1 call.val.2.2,
            Nonempty (PinStart.PhysicalPost (teams:=R+1) (d:=tallyDim) (width:=subt) u task P L₀ F H (pub u) lib
              call.val.2.1 call.val.2.2 z)) →
      PinStart.JointClock id starts used cost) →
    PinStart.JointClock id starts used cost := by
  intro nodes starts used close
  let original := decoder.issuedNative routed (fun z : Bare => measuredAt(z)) source
  have observations (tuple : PinStart.JointPrefix id starts) :=
    original ⟨⟨x.val,x.property.1⟩,tuple⟩
  exact close (fun tuple u => (observations tuple u).1) (fun tuple u => (observations tuple u).2.1)
    (fun tuple u => (observations tuple u).2.2)

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceReportVisit

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The three chronological local calls on a reconstructed source report -/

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

set_option maxHeartbeats 420000
set_option maxRecDepth 6500

/-- For arbitrary report guesses the actual source equivalence returns that
same report on the previously reconstructed control state and then runs the
typed argument program on its particular output. No equality of field values
or validity test of the private cells is used. -/
theorem PreparationFrame.sourceEquiv_report_visits (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) (u : Fin (R+1)) :
    let full := (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let ctl := (((B raw).paths a).returns.mpr checked.property).some u
    let data := (B raw).localRows checked u
    let bits := ((agree.cells raw checked u).equiv).symm (reports u)
    let report := assignedReportReturnEquiv (data.seed ctl) (mac full.1 u) ctl.val.2.1 bits
    let args := (arguments_returns (data.argumentsFit ctl bits)).some
    let v := (visitsEquiv id (pub full.1 u) (mac full.1 u) (reg full.1 u) (mem full.1 u)).symm (full.2 u)
    (v.controls.val,v.reports.val,v.arguments.val)=(ctl.val,report.val,args.val) := by
  intro full raw a checked ctl data bits report args v
  let physical := (B raw).owned.symm a
  let z := F.replay fixed raw
  let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
  let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
  have fullEq := F.sourceEquiv_chosen_return fixed S B agree q reports
  have last := nativeOwnedReportEquiv_rebuilt ar owners decl raw.val id (pub z.1) (mac z.1)
    (fun t => (z.2 t).val.2.1) (fun t => (z.2 t).val.2.2) (B raw).constants (B raw).owned (B raw).pins
    (B raw).controlsAt (B raw).paths (B raw).localRows checked rs u
  let tail := (fittedReportTailEquiv ctl (data.seed ctl) (data.argumentsFit ctl)).symm bits
  have localInput : inputs u=(inputCut id (pub z.1 u) (mac z.1 u) ((B raw).constants u)).symm
      ⟨physical u,tail⟩ := last
  with_reducible_and_instances
    have assembled := returned_report_visits id pub mac reg mem z.1 (F.schedule z.1) (F.empty z.1)
      z.2 inputs full fullEq u ((B raw).constants u) (physical u) ctl data bits localInput
  dsimp only [v,report,args]
  with_reducible_and_instances exact assembled

end TeamContraction

end BorderVNP
end Computability
end OAI

end
