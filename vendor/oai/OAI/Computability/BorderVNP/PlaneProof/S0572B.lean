module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0535
public import OAI.Computability.BorderVNP.PlaneProof.S0566
public import OAI.Computability.BorderVNP.PlaneProof.S0325
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0519B
public import OAI.Computability.BorderVNP.PlaneProof.S0566B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalDeployedReaderHeader

/-! # The actual deployed positive boot, live pins and arbitrary subtotal header -/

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

set_option maxHeartbeats 2600000 in
/-- Every positive boot of the deployed site has the true reader packet
and the exact transmitted subtotal on the very memory used to prepare
its pins. The caller can use its own independently enumerated boot on the
same exterior. All permitted pin guesses preserve that arbitrary claim. -/
theorem ChosenReader.deployed_boot_reader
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
    ∀ (pin : Fin indexWidth → Bool) (x : {z // PositiveExterior G args pin rw z}) (u : Fin (R+1))
      (B : BootedPinStart SparseExterior.driver G T.publicWords T.registers args pin x.val u),
      let args₀ := args u
      let F := G.processorFields u pin x.val args₀.ibase args₀.hbase args₀.starbase
      let head := observed L x.val fixed
      B.used ≤ T.limit.val ∧ BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head B.out B.memory ∧
      JointImage dir first a (signedBootStripe first) geom [] (geometryBits u) strings u.val F ∧
      ∀ p : PositiveFields task.cube.header.profile task.cube.n task.cube.header.d task.cube.header.cap
        task.cube.teams task.dim rw, p.bits=head →
        HeaderSeed task p (T.publicWords u) signedRaw u.val B.memory ∧
        ∀ g : Fin (loc u).guessWidth → Bool, ReaderKept A₀ (6+3*reader.gates+query) indexWidth
          B.memory (B.pins g).val.2.2 (B.pins g).val.2.2 ∧
          HeaderSeed task p (T.publicWords u) signedRaw u.val (B.pins g).val.2.2 := by
  intro T G off args frame loc ready pin x u B args₀ F head
  obtain ⟨boot,good⟩ := reader.booted_positive_sites physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L dir (signedBootStripe first)
    geom (fun _ => []) geometryBits strings SparseExterior.driver fixed pin regions copiesFit ceiling hw ready
  obtain ⟨paid,loaded,image⟩ := good x u
  have same := (boot x u).boot.unique_of_deterministic (by decide) B.boot
  have traceEq := same.1
  have saved := same.2.2
  have bank := same.2.1
  change BootHeaderState F (frame u) args₀.advice (payload u) (T.publicWords u) head (boot x u).out (boot x u).memory at loaded
  rw [bank,saved] at loaded
  refine ⟨?_,loaded,image,?_⟩
  · change traceCost B.trace+2 ≤ _
    rw [←traceEq]
    exact paid
  intro p actual
  have size : (A₀).header=PositiveFields.width task.cube.header.profile task.cube.n task.cube.header.d
      task.cube.header.cap task.cube.teams task.dim rw := by
    change L.header=_
    exact (observed_length L x.val fixed).symm.trans ((congrArg List.length actual).symm.trans p.bits_length)
  have positive : 0<L.header := by rw [show L.header=(A₀).header from rfl,size]; unfold PositiveFields.width; omega
  have literal : (payload u).extension = signedProfileExtension task (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
      signedRaw u.val rw fresh reserve (Table.size t) o field geomOff stripeWidth := by
    apply ChosenReader.deployedFrozenSites_fields
  have seed := B.taskHeader task A₀ p (payload u) (signedBudgetWords rw exteriorBudget) dir origin task.cube.cables task.cube.cells
    fresh reserve (Table.size t) o field geomOff stripeWidth literal (by simpa only [actual] using loaded) rfl size teams secondary endFits
    teamFit le_rfl hw
  have bounds := reader.chosen_packet_pin_bounds physical P T fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  refine ⟨seed,fun g => ⟨B.readerAtPin A₀ _ _ bounds.2.2.2.2.2.2 rfl rfl g,?_⟩⟩
  rw [(B.outputs g).2.2.2.2]
  apply HeaderSeed.afterPins task A₀ p (pins := loc u) (Pins.extendGuess g) seed _ rfl rfl size
  let op := reader.siteOperandsWith physical P ordinary (fun i => ReaderPlacement.inArena A₀
    (places i).valuation (places i).entry (places i).totals (extra i)) fit L.header u
  have fitsAll := reader.arena_fitsWith physical P ordinary fit (fun i => (places i).valuation)
    (fun i => (places i).entry) (fun i => (places i).totals) (fun i => extra i) L u positive copiesFit ceiling
  exact op.frameBase_word ((ordinary).publicWords u) fitsAll.1

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedDecoderPackets

/-! # Completed packets on an already installed history decoder -/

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

/-- The guarded packet property with the source history decoder already
fixed, before the routed source, supported continuation and private report
bits are selected. -/
def ChosenReader.GuardedIssuedDecoder
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : Prop :=
  ∀ (run : (x : {ext // PositiveExterior wire args col w ext ∧ PinStart.preCallSupport (fun z u => (boot z u).start) l.id ext}) →
      (u : Fin (R+1)) → let b := boot ⟨x.val,x.property.1⟩ u
        PositiveContinuation l.id SparseExterior.driver n (pub u)
          (TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n))
          b.start.bank b.memory b.pins b.used limit)
    {Route : Hist → Type} {Report : (Fin bits → Bool) → (h : Hist) → Route h → Type}
    (routed : ∀ (i : Fin bits → Bool) (h : Hist) (claim : Fin ((R+1)*dim*digits) → Bool),
      (Σ c : Physical.Broadcast l.cube.n groups capacity,
        ParsedPreCall wire args col L fixed hw size base fit headerWidth (fun x u => (boot x u).start)
          (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase)
          (fun _ _ => rfl) l.id i ⟨enc h,c,claim⟩) ≃ Σ v : Route h,Report i h v),
    let teams := BootedPinStart.supportedTeam l.id boot limit burst cap run
    let prep := (decoder.supported limit burst cap run Route Report routed).val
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

/-- Specialize a checked guarded column to the particular decoder already
installed by the calendar on these original boots. -/
theorem ChosenReader.guardedPacketsOnIssuedDecoder
    (attached : reader.GuardedDecodedColumn l A wire col boot limit burst cap)
    {Hist : Type}
    {reserve groups capacity digits : ℕ}
    {L : WireLayout (R+1) sites link} {headerWidth : L.header=PositiveFields.width reserve l.cube.n groups capacity (R+1) dim digits}
    {enc : Hist ↪ (Fin reserve → Bool)} {fixed : Block (R+1)} {hw : 0<w}
    {size : ∀ u, (args u).header=L.header} {base : Fin (R+1) → ℕ}
    {fit : ∀ u,(wire.transferFrame u (args u).header (args u).dst).Fits w (base u)}
    (decoder : PreparedHistoryDecoder SparseExterior.driver l.id wire pub regs col L headerWidth enc args fixed hw size base fit boot)
    : reader.GuardedIssuedDecoder l A wire col boot limit burst cap decoder := by
  intro run Route Report routed
  exact attached run L headerWidth enc fixed hw size base fit decoder routed

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointPhysicalPost

/-! # The all-team clock from a physical receipt on each returning owned finish -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM CompactMachine CellMacro.Generator BorderVNP.Cube BorderVNP.Cube.Tally ScheduleClock
open TeamContraction TeamContraction.JointHeader TeamContraction.JointHeader.PositiveFields TeamContraction.ProcessorSlots
open DiagonalTallyCellReports SignedTaskArena

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)
local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "pin(" a "," u ")" => (U u).pins (a u).1

variable (used : Fin (R+1) → ℕ) (l : Fin (R+1) → SignedTaskArena.Layout) (A : Fin (R+1) → StartupArena)
    (batch X P L fixed K F H d subt read : ℕ)
local notation3 (prettyPrint := false) "cost" => uniformWindows batch (R+1) X P L K fixed F H

/-- Combine each real local finish, including those obtained from inconsistent
shared subtotals, into the uniform window. On the lead team the claimed bits
are passed to the staged reader. On all other teams the original team number
is retained and the reader's ordinary guard returns immediately. -/
theorem JointClock.ofPhysicalPost
    (before : ∀ (a : JointPrefix id U) u, let v := visits id U (a u)
      used u+traceCost pin(a,u).val.1+traceCost v.profile.val.1+traceCost v.routing.val.1 ≤ (cost).core+(cost).before)
    (arguments : ∀ (a : JointPrefix id U) u, let input := afterRoute id U (a u)
      traceCost input.val.1+privateDirectoryTicks (U u).pub input.val.2.2 ≤ (cost).argumentsCalls)
    (post : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U u).pub mac(u) q.val.2.1 q.val.2.2,
        Nonempty (PhysicalPost (d:=d) (width:=subt) u (l u) P L F H (U u).pub mac(u) q.val.2.1 q.val.2.2 z))
    (frame : ∀ u, ((U u).pub 0).val=(A u).frame)
    (placement : ∀ u,(A u).next ≤ (l u).cube.header.header)
    (number : ∀ (a : JointPrefix id U) u, let p := (a u).2
      ∀ q : Returns callOwnedCells (U u).pub mac(u) p.val.2.1 p.val.2.2, (q.val.2.2 ((U u).pub 0).val).val=u.val)
    (rectangle : 512*((R+1)+1)*(d+1)*(w+1)+(7+read) ≤ batch)
    (lead : ∀ (a : JointPrefix id U), let p := (a (0 : Fin (R+1))).2
      ∀ q : Returns callOwnedCells (U 0).pub mac(0) p.val.2.1 p.val.2.2,
      ∀ z : Returns (finishExpansion signedOccurrences) (U 0).pub mac(0) q.val.2.1 q.val.2.2,
      PhysicalPost (d:=d) (width:=subt) (0 : Fin (R+1)) (l 0) P L F H (U 0).pub mac(0) q.val.2.1 q.val.2.2 z →
      ∀ v : Returns leadEntry (U 0).pub mac(0) z.val.2.1 z.val.2.2, traceCost v.val.1 ≤ 7+read) :
    JointClock id U used cost := by
  refine ⟨before,arguments,?_,?_⟩
  · intro a u p q z
    obtain ⟨b⟩ := post a u q z
    exact uniform_finish_of_packet b.measured b.occupied b.slots b.localUnits (by omega)
  · intro a u p q z v
    obtain ⟨b⟩ := post a u q z
    change traceCost v.val.1 ≤ batch
    by_cases same : u=0
    · subst u
      exact (lead a q z b v).trans (by omega)
    · have off : u.val≠0 := fun h => same (Fin.ext (by simpa only [Fin.val_zero] using h))
      exact (b.receipt.nonleadTicks (l u) (A u) b.location b.retained (frame u) (placement u) (number a u q)
        off z v).trans (by omega)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSourceChosenReturn

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The routed physical return selected by a particular joint report proposal -/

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

set_option maxHeartbeats 550000
set_option maxRecDepth 6500

local notation3 (prettyPrint := false) "chosenAt(" packet "," ok ")" =>
  (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm ⟨(packet).val,ok⟩

private theorem changeInputIndex {I X : Type*} {V W : I → Type*} (start : X ≃ Sigma V)
    (localEquiv : ∀ i, V i ≃ W i) (i j : I) (a : W i) (b : W j) (h : Sigma.mk i a=Sigma.mk j b) :
    start.symm ⟨i,(localEquiv i).symm a⟩=start.symm ⟨j,(localEquiv j).symm b⟩ :=
  congrArg (fun packet : Sigma W => start.symm ⟨packet.1,(localEquiv packet.1).symm packet.2⟩) h

/-- A declared proposal reconstructs the particular shipped router and the
matching owned/local input continuation for every team. The equality retains
the whole source run, including its registers and memory. -/
theorem PreparationFrame.sourceEquiv_chosen_return (agree : F.SourceAgreement fixed S B)
    (q : {v : Declared ar owners decl // S.pins v.val}) (reports : S.actual q.val.val) :
    let raw := declaredWords ar owners decl q.val
    let a : Matching ar owners decl raw.val := ⟨q.val.val,q.val.property,rfl⟩
    let checked : Subtype (B raw).pins := ⟨a,(agree.pins raw a).mpr q.property⟩
    let rs := fun t => (agree.cells raw checked t).equiv.symm (reports t)
    let z := F.replay fixed raw
    let inputs := (F.reportInputEquiv fixed B raw).symm ⟨checked,rs⟩
    (F.sourceEquiv fixed S B agree).symm ⟨q,reports⟩ =
      ⟨z.1,fun t => (fixedScheduleEquiv id (F.schedule z.1 t) (F.empty z.1 t)) ⟨z.2 t,inputs t⟩⟩ := by
  intro raw a checked rs z inputs
  let pn : PinnedDeclared ar owners decl (fun raw => (B raw).pins) := ⟨q.val,checked.property⟩
  have s0 := F.sourceEquiv_return_reports fixed S B agree q reports
  have s1 := F.returnEquiv_input fixed B pn rs
  have s2 := F.preparedRawEquiv_rebuilt (id:=id) fixed raw inputs
  dsimp only [pn,rs,inputs,raw,a,checked] at s0 s1 s2
  with_reducible_and_instances have firstTwo := s0.trans s1
  let named := (pinnedMatchingEquiv ar owners decl (fun word => (B word).pins)).symm pn
  let original : Σ word, F.LocalSelections fixed B word := ⟨named.1,named.2,rs⟩
  let current : Σ word, F.LocalSelections fixed B word := ⟨raw,checked,rs⟩
  have name_eq : original=current := by rfl
  let leftData : F.LocalSelections fixed B (chosenAt(q,checked.property)).1 := ⟨(chosenAt(q,checked.property)).2,rs⟩
  have state_eq := changeInputIndex (V:=fun word => F.RoutedInputs (id:=id) fixed word)
      (W:=fun word => F.LocalSelections fixed B word) (F.preparedRawEquiv (id:=id) fixed)
      (fun word => F.reportInputEquiv fixed B word) (chosenAt(q,checked.property)).1 raw leftData ⟨checked,rs⟩ name_eq
  dsimp only [leftData,pn,rs,raw,a,checked] at state_eq
  with_reducible_and_instances have currentState := firstTwo.trans state_eq
  with_reducible_and_instances have fullEq := currentState.trans s2
  dsimp only [z,inputs,rs,checked,a,raw]
  with_reducible_and_instances exact fullEq

end TeamContraction

end BorderVNP
end Computability
end OAI

end
