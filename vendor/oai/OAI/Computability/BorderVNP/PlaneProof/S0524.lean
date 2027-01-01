module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0502
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0488
public import OAI.Computability.BorderVNP.PlaneProof.S0487B
public import OAI.Computability.BorderVNP.PlaneProof.S0517
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0457B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveCoreReports

/-! # Report and subtotal choices before any original core is screened -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction TeamContraction.JointHeader CompactMachine CellMacro.Generator _root_.OAI.Computability.BorderVNP.Cube
open DiagonalTallyCellReports
open scoped BigOperators Classical

variable {axes box lanes selectors symbols T n w reserve groups cap dim width : ℕ}
    {id : TableEntry axes box lanes selectors symbols → ℕ} {gen : Fragment IO}
    {p : PositiveFields reserve axes groups cap T dim width}

/-- Real preparation states and private input vectors of an arbitrary original
candidate, prior to checking the source's native guards. -/
structure UncheckedCandidate (id : TableEntry axes box lanes selectors symbols → ℕ)
    (gen : Fragment IO) (n w : ℕ) (T dim width : ℕ) where
  /-- Report layout at each current owner. -/
  layout : Fin T → ReportLayout
  /-- Physical cell directories and original raw input bits in report order. -/
  assigned : ∀ u, List (AssignedCell (layout u))
  /-- Native positive team at the proposed fields. -/
  team : NativeReports assigned → (Fin (T*dim*width) → Bool) → Fin T → PositiveTeam id gen n w
  /-- Native directories grouped under their real owners. -/
  joined : ∀ r raw (a : (u : Fin T) → (team r raw u).Prefix),
    JoinedCells (fun u => (team r raw u).pub) (fun u => (team r raw u).postMemory) (fun u => (team r raw u).generated) a
  /-- Actual pre-dispatch register state, full RAM and all original private bits. -/
  candidate : ∀ r raw, PositiveAssignment (team r raw) (joined r raw)
  /-- Addressed native reports read by every owned cell at every proposed field. -/
  image : ∀ r raw, (joined r raw (candidate r raw).1).ReportImage (candidate r raw).2 assigned r

namespace UncheckedCandidate

variable (X : UncheckedCandidate id gen n w T dim width)

/-- Data obtained from a successful original guard. The arithmetic allocator
starts only on its native report image. Its receipt comes from the genuine
selected-ID program on that post-builder state. -/
structure Completion (X : UncheckedCandidate id gen n w T dim width) (p : PositiveFields reserve axes groups cap T dim width) where
  core : ∀ u s, s ∈ X.assigned u → s.Passing w n
  /-- The original physical owners' parameter and scalar counts. -/
  rows : Fin T → Fin dim → ℕ
  /-- Selected native operands of the same guarded original source. -/
  input : ∀ raw u, let r := canonicalReports X.assigned core
    let S := X.team r raw u
    let a := (X.candidate r raw).1 u
    let mac := install gen n S.routines
    PositiveFields.FinishInput u rows width S.pub mac (cellBank S.pub mac a.2.val.2.1 a.2.val.2.2) a.2.val.2.2
      (p.withSubtotals raw).tallyWords
  widthFit : width ≤ w
  rowFit : ∀ u c, rows u c < 2^width
  sumFit : ∀ c, ∑ u,rows u c < 2^w

/-- Install the checked reports and physical row counts on the original
machine and the very same pre-dispatch bank. -/
def completed (h : X.Completion p) : NativeReportCandidate id gen n w p :=
  ⟨X.layout,X.assigned,h.core,h.rows,X.team,X.joined,X.candidate,X.image,h.input,h.widthFit,h.rowFit,h.sumFit⟩

/-- Eliminate the report and shared subtotal fields across *all* proposed
original source cores. Only the actual positive predicate occurs on the
physical side. The completed evaluator is used just on surviving cores. -/
noncomputable def guardedSourceEquiv {Source : Type*} (A : Source → UncheckedCandidate id gen n w T dim width)
    (fields : Source → PositiveFields reserve axes groups cap T dim width) (guard : Source → Prop)
    (read : ∀ a r raw, ((A a).joined r raw ((A a).candidate r raw).1).privateWeight ((A a).candidate r raw).2 ≠ 0 → guard a)
    (close : ∀ a,guard a → (A a).Completion (fields a)) :
    (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃ {a : Source // guard a} := by
  let checked (u : {a : Source // guard a}) := (A u.val).completed (close u.val u.property)
  let includeGuard : (Σ a : Source, Σ r : NativeReports (A a).assigned, {raw : Fin (T*dim*width) → Bool //
      positivePass ((A a).team r raw) ((A a).joined r raw) ((A a).candidate r raw)}) ≃
      (Σ u : {a : Source // guard a}, Σ r : NativeReports (checked u).assigned, {raw : Fin (T*dim*width) → Bool //
        positivePass ((checked u).team r raw) ((checked u).joined r raw) ((checked u).candidate r raw)}) :=
    { toFun := fun ⟨a,r,b,h⟩ => ⟨⟨a,read a r b h.1⟩,r,b,h⟩
      invFun := fun ⟨u,r,b,h⟩ => ⟨u.val,r,b,h⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  refine includeGuard.trans {
    toFun := Sigma.fst
    invFun := fun u => ⟨u,canonicalReports (checked u).assigned (checked u).core,
      PositiveFields.canonicalSubtotals width (checked u).rows,((checked u).pass_iff _ _).mpr ⟨rfl,rfl⟩⟩
    left_inv := ?_
    right_inv := fun _ => rfl }
  rintro ⟨u,r,raw,h⟩
  obtain ⟨rfl,rfl⟩ := ((checked u).pass_iff r raw).mp h
  rfl

end UncheckedCandidate
end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenSupportedHistories

/-! # The actual reserved profile and pins of every clocked joint preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput DiagonalResidueRAM
open VPVNP BurstRAM RAMTape TeamContraction TeamContraction.ProcessorSlots VerifierNetwork
open RoutingISA RoutingISA.Pins GeometryAdvice GeometryFrameEncoding PackedHistoryCircuit
open Shortening Adaptive Packing Epoch.Round RoutingISA.Evaluator
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.EnrichedOuter PublicCapacity
open Cover Packing.Inherited Packing.Inherited.FrozenTape PackedHistoryCircuit.Normalized.SelectedSchedule
open ParseBatch ParseBatchVerifier Prewire VPVNP.ParseGrammar BorderVNP.Cube
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype

variable {K : Type} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
variable {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
variable {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {R : CommonField paid aux q k s ord}
variable {chart : AdvisedBranch R} [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
variable {teams r multBits tally W pinWidth pc routines a link n e : ℕ}
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinWidth
variable (reader : ChosenReader chart (teams+1) r multBits tally W pinWidth)
variable (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
variable (S : SiteData teams r 64 32 W a) (fit : fitsWith physical 64 32 r W a teams link n e)
variable (valuation entry totals : Fin (teams+1) → ℕ) (old : Fin (teams+1) → Fin 81 → Word W)
variable (L : Routing.WireLayout (teams+1) r link)
variable [NeZero dim] {sched : Normalized.SiteSchedule paid} {depth rounds copies headerFactor Q : ℕ}
    (plan : SelectedSchedule.SeedPlan sched n r depth rounds copies headerFactor Q)
    {time p₀ seedLink inner : ℕ} {Edge : Type} [Fintype Edge] (G₀ : Wiring teams r time p₀ seedLink inner n Edge)
    (tileOrder : Fin (ExternalSew.GridHosts.tileCount (Fintype.card (Epoch.Cube dim)) depth) ≃
      (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)))
    (position : (Fin (Fintype.card (Epoch.Cube dim)) → Cover.Deck (depth+2)) →
      {v : EuclideanSpace ℝ (Fin dim) // ‖v‖ ≤ 1})
    {X : Type} [Fintype X] {g : ℕ} {len : Fin n} {state : Fin g}
    (witness : DeckGrid.WiredWitness G₀ len dim (Fintype.card (Epoch.Cube dim)) depth tileOrder state)
    (tag : GrammarLabel (Fin n × Bool) (Fin g) n ↪ ℕ) {ns ne np : ℕ}
    (siteID : (witness.routedFine position).Site ↪ Fin ns) (edgeID : (witness.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth G₀) ↪ Fin np)
    (tableData : (DeckGrid.seedBundle G₀ (Fintype.card (Epoch.Cube dim)) depth tileOrder position copies).Tables K)
    (x : X → Bool)
    (wr : SelectedSchedule.WidthRanges sched (depth+1) rounds (60*TeamScales.logWidth r n)) (hm : 0<labels)
    {reserve o b : ℕ} (widths : ℕ → ℕ)
    (order : ∀ j, EnrichedOuter.Machine.Guess sched (depth+1) (fun _ _ => 60*TeamScales.logWidth r n) j ≃ Fin (widths j))
    (fits : broadcastWidth (fan sched) widths rounds ≤ reserve)
    (emit : Frame ((X ⊕ Fin reserve) ⊕ ProgramSchemas.outerPins sched (depth+1) (60*TeamScales.logWidth r n)
      (Boundary.seedFormat G₀ tileOrder position copies) rounds) (Fin o × Fin b))

local notation3 (prettyPrint := false) "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "bottom" => (plan.execute G₀ tileOrder position X).choose
local notation3 (prettyPrint := false) "leaf" => plan.frozenLeaf G₀ tileOrder position witness tag siteID edgeID portID tableData x
local notation3 (prettyPrint := false) "source" => plan.frozenStart G₀ tileOrder position X
local notation3 (prettyPrint := false) "fmt" => Boundary.seedFormat G₀ tileOrder position copies
local notation "hdrPorts" => WorkWords.grouped (CoverScale.sites (Epoch.Cube dim) (depth+1))
  (copies*ExternalSew.GridHosts.inputBlockWidth r n (Fintype.card (Epoch.Cube dim)) depth)
local notation "key" => Equiv.toEmbedding (finCongr (SelectedSchedule.seedPortCount (D:=dim) depth))
local notation3 (prettyPrint := false) "aug" => plan.compiled.tapeSteps fmt hdrPorts key wr hm
local notation3 (prettyPrint := false) "history" => PackedHistoryCircuit.compile aug rounds le_rfl (repeatLeaf (fan sched) source rounds)
local notation "slots" => broadcastOrder (fan sched) widths order rounds
local notation3 (prettyPrint := false) "nativeCode" => plan.compiled.machine.nativeCode leaf bottom x rfl widths order fits
variable (D : Packing.Directory.Layout)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "fresh" => StartupArena.next arena + 7*D.candidates
variable (gateCeiling : ℕ)
local notation "table" => reservedGeometryTable history slots fits emit x gateCeiling
local notation "off" => StartupArena.literal arena/4
local notation "ell" => GeometryAdviceRate.stripeWidth (GeometryOutput.packetCount reserve (Table.size table) o b*W) r
local notation "st" => Allocation.stripe fresh reserve (Table.size table) o b off ell
local notation "extWords" => fun u : Fin (teams+1) => Allocation.fields (old u) fresh reserve (Table.size table) o b off ell
local notation "place" => fun u : Fin (teams+1) =>
  ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extWords u)
local notation "geometryBits" => fun _ : Fin (teams+1) => GeometryAdvice.serialized (GeometryAdvice.packet (w := W)
  fresh (Allocation.packed fresh reserve (Table.size table) o b W) table (fun i => StartupArena.broadcastBase arena+1+Fin.val i))
variable (boot : GeometryAdvice.Stripe) (bootBits : Fin (teams+1) → List Bool)
variable (strings : Fin D.entries → Fin D.description → Bool)
local notation "start" => freeStartWith physical r 32 64 W n
local notation "sites" => reader.startupSitesWith physical P S place fit D boot st bootBits geometryBits strings L.header
variable {axes groups cap columns box lanes selectors symbols : ℕ}
variable (gen : CellMacro.Generator.Fragment CellMacro.Generator.IO)
    (id : Cube.TableEntry axes box lanes selectors symbols → ℕ)

open Routing Cube.Physical CellMacro.Generator RoutingISA.CompactMachine

set_option maxRecDepth 7500
set_option maxHeartbeats 2400000

/-- Decode the supported positive branch of the chosen reader. Every returned
profile is a true shortened geometry history because the machine ran the same
augmented, reserved table on this very shared exterior. Pins, claims and routes
are restored on the individual teams' original registers and memories. -/
noncomputable def ChosenReader.frozenSupportedPreparations (gateFit : (geometryTable history slots fits emit x).size ≤ gateCeiling)
    (headerWidth : L.header = JointHeader.PositiveFields.width reserve axes groups cap (teams+1) columns tally)
    (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot st) (copiesFit : reader.packetBitCount ≤ r)
    (width : b ≤ W) (endFits : Allocation.stop fresh reserve gateCeiling o b W < 2^W)
    (args : Fin (teams+1) → UnitAddresses) (fixed : Block (teams+1)) (hw : 0<W)
    (size : ∀ u, (args u).header=L.header) (base : Fin (teams+1) → ℕ) :
    let T := sites
    let G := wiringWith physical P T indexWidth link n e fit
    let code := (nativeCode).toEmbedding.trans (Function.Embedding.subtype _)
    ∀ (fr : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits W (base u))
      (B : (y : {ext // PositiveExterior G args pin W ext}) → (u : Fin (teams+1)) →
        BootedPinStart gen G T.publicWords T.registers args pin y.val u),
      BootedPinStart.PreparedHistoryDecoder gen id G T.publicWords T.registers pin L headerWidth code args fixed hw
        size base fr B := by
  intro T G code fr B
  apply BootedPinStart.decodePreparedHistory
  intro p wire u node prep
  let native := TeamSiteEvents.macros (w := W) (siteLibrary gen) (nativeClock n)
  have read := reader.frozen_profile_positive_sites physical P S fit valuation entry totals old L plan G₀ tileOrder
    position witness tag siteID edgeID portID tableData x wr hm widths order fits emit D gateCeiling boot bootBits strings
    p gateFit (p.bits_length.trans headerWidth.symm) wire u pin native (T.registers u) regions copiesFit width endFits
  exact (read.1.mp (node.profileOfPrefix prep)).exists

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedReaderChosen

/-! # The chosen lead team's typed chart entry on a genuine signed prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Branch Crossing MvPolynomial ResidueBox ResiduePins ResidueEntryInput ResidueIndex ResidueFourier
open DiagonalResidueRAM ResidueRates VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.SignedTaskArena
open TeamContraction TeamContraction.ProcessorSlots TeamContraction.JointHeader
open RoutingISA.Evaluator CompactMachine CellMacro.Generator BorderVNP.Cube DiagonalTallyMaterialize
open scoped Classical BigOperators

variable {K : Type} [Field K] {D m : ℕ} {ι : Type} [Fintype ι] {G : PaidIdentity K D m}
    {aux : ι → K} {q k s : ℕ} {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))}
    {R : CommonField G aux q k s ord} {chart : AdvisedBranch R}
    [Fact R.p.Prime] [Algebra (ZMod R.p) chart.E]
    {T r mult w pin : ℕ} (reader : ChosenReader chart (T+1) r mult w w pin)

local notation "par" => pairedTableParameters (k+1) s
local notation "J" => G.Entry ⊕ ι
local notation "query" => Board.Physical par pin w J
local notation "guess" => Guess (Fin par) reader.gridRank (Nat.clog 2 R.p+1) (Nat.clog 2 R.p)
local notation "bits" => (par+2)*pin

/-- Build the typed chart receipt on the lead team's actual chosen finish,
starting at its real boot, its real pin choice and its checked operand rows.
Only the column sums are identified with the mathematical path tally: a
routing assignment can change which team carries an individual power bit. -/
noncomputable def readerImageOfPacketFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (extension : Fin 81 → Word w) (W : Wiring T sites t bits link inner length Edge)
    (star : ℕ) (ext : Exterior T sites link → Bool) (row col : Fin bits → Bool)
    (f : BroadcastFrame) (off copied : ℕ) (hdr : List Bool)
    (os : List Operand) (rows : Fin (T+1) → Fin (par+Fintype.card J) → ℕ)
    (bank : Bank w) (selected : Memory w) (es : List (TeamRAM.Event w))
    (tally : Tally (Fin (T+1)) (Fin par) J B) :
    let u := Fintype.card query
    let v := Fintype.card guess
    let start := l.entry w u v reader.gates
    let packet := reader.nativePacket (l.valuation w) start A.ibase A.hbase l.tallyBits extension
    let pins := W.pinLayout 0 A.ibase A.hbase star
    let mac := install gen n S.routines
    let ar := l.after.arenaFor os.length raw (par+Fintype.card J) (T+1) 0 subt
    BootHeaderState (W.processorFields 0 col ext A.ibase A.hbase star) f ⟨off,copied,A.dense⟩
      packet S.pub hdr S.bank S.memory →
    (S.pins p.1).val.1.flatMap TeamRAM.Event.choices=List.ofFn row →
    S.pub 20=word w start → (S.pub 0).val=A.frame →
    pins.stride<2^w → sites*(W.program.length+t)<2^w → bits ≤ sites*(W.program.length+t) →
    Pins.LoopFits w pins → Pins.Separated pins →
    A.next ≤ l.cube.header.header → bits ≤ A.count → packet.entry.length*w ≤ A.copied →
    l.endAddress w u v reader.gates < 2^w → os.length ≤ l.after.bound.operands →
    ReaderKept A packet.entry.length bits S.memory (S.pins p.1).val.2.2 p.2.val.2.2 →
    Runs S.pub mac (.seq DiagonalTallyPacketEmit.producePacketIDs DiagonalTallyCubeSuffix.appendCubeOperands)
      (cellBank S.pub mac p.2.val.2.1 p.2.val.2.2) p.2.val.2.2 es bank selected →
    (∀ a < l.after.start, a ≠ (S.pub 0).val+35 → selected a=p.2.val.2.2 a) →
    DiagonalTallyRAM.AlignedAllocationInput ar S.pub selected os (DiagonalTallyRAM.broadcast subt rows) l.after.descriptors →
    (∀ c, ar.localRow os c.val=rows 0 c) →
    (∀ i c,rows i c<2^subt) → (∀ c, ∑ i,rows i c<2^w) →
    (∀ c, (∑ i,rows i c)=∑ i, DiagonalTallyRAM.tallyRow (tally.numberScalars (Fintype.equivFin J)) i c) →
    ReaderImage reader S.pub (S.finish p ok).val.2.2 row col tally.exponents (fun x ↦ ∑ a : Fin (T+1),tally.counts a x) := by
  intro u v start packet pins mac ar loaded tape operand frame stride extent width loop separate
    geometry index advice endFit cap before prepared keep input counts small total columns
  have pk : packet.entry.length = 6+3*reader.gates+u := payload_length ..
  have room := l.reader_room A geometry index (pk ▸ advice) endFit
  have dimEq : l.dim=par+Fintype.card J := by rw [SignedTaskArena.Layout.dim,pdim,gdim]
  obtain ⟨retained,sums⟩ := S.reader_finish p ok l A packet.entry.length bits raw _ _ 0 subt os rows
    bank selected es dimEq teams prepared keep input counts small total frame advice index geometry cap before
  apply readerImageOfTypedPacketTally reader l A pdim gdim extension W star ext row col f off copied S.pub mac
    hdr S.bank S.memory (S.finish p ok).val.2.2 (S.pins p.1) tape tally loaded operand frame room.1
    stride extent width loop separate retained room.2.1 room.2.2.1 room.2.2.2 endFit
  intro c j hj
  rw [←columns]
  exact sums c j hj

/-- Specialization to the basic signed task extension. -/
noncomputable abbrev readerImageOfFinish {dim b h C z n sites t link inner length B : ℕ}
    {id : TableEntry dim b h C z → ℕ} {gen : Fragment IO} {Edge : Type}
    (S : PositiveTeam id gen n w) (p : S.Prefix) (ok : S.tallyReturns p)
    (l : SignedTaskArena.Layout) (A : StartupArena) (pdim : l.p.parameters=par)
    (gdim : Fintype.card J=l.p.report.gadgets) (teams : l.cube.teams=T+1)
    (raw subt : ℕ) (old : Fin 81 → Word w) :=
  readerImageOfPacketFinish (sites := sites) (t := t) (link := link) (inner := inner) (length := length)
    (B := B) (Edge := Edge) reader S p ok l A pdim gdim teams raw subt (l.extension raw 0 subt old)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenIntervalBudget

/-! # Physical report interval bounds at the chosen frozen task -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Filter Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open ExternalSew EnrichedOuter RoutingISA RoutingISA.SignedTaskArena TeamContraction.ProcessorSlots
open scoped Classical BigOperators BorderVNP.Epoch.Cube

set_option maxHeartbeats 1100000
set_option maxRecDepth 5500

variable {F K : Type} [Field F] [Field K] {D m : ℕ} [NeZero D] {e : PaidIdentity F D m}
    {S : SiteSchedule e} (cube : FixedCube K)
    {extra E dlog Q A B j : ℕ} {s : EpochScales S (cube.pred+1) extra}

/-- Quantities consumed by the original report-directory traversal. All
bounds apply to the same word width, exponent and physical cell stride. -/
structure FrozenIntervalBudget (S : SiteSchedule e) (n r d T copies header link w exponent : ℕ)
    (p : SignedTaskArena.Parameters) : Prop where
  batch : 1 ≤ r
  short : GridHosts.inputBlockWidth r n (Fintype.card (Cube D)) d ≤ link
  word : 60*logWidth r n ≤ w
  gap : p.privateGap = n^2
  gadgets : 0<p.report.gadgets
  scale :
    let axes := Fintype.card (Cube D)
    let cap := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
    let mass := S.publicProgramFactor^T*initialMass (D:=D) n r d copies header
    let coeff := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
    SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) p.report.countWidth
      p.report.gadgets mass (max (tableLimit e) (max 8 cap)) (signedMarkedLimit copies cap coeff mass)
      ((logWidth r n+1)^exponent)
  storage :
    let axes := Fintype.card (Cube D)
    let count := (epochCopies S)^T*GridHosts.tileCount axes d
    let size := seedDescriptionWidth n r axes d (header*logWidth r n)
      (BottomGridBank.bodyBudget (seedBoxCapacity n r axes d (Fintype.card (Direction axes))))
    ∀ {cells : ℕ} (home : Fin count → Fin cells) (c : Fin cells) (g x : ℕ), g≤n^2 →
      x≤TeamScales.width n (1/5) → x+g+(∑ i, if home i=c then size else 0) ≤ 3*(r*n)^2+1

/-- One sufficiently large length pays for the receives of every returned
team and every source selected later. The published task uses the actual
cube-scalar numbering, reserved gap, gadget count and native word.
The sewn-record bound is available on the same threshold and supplies
the scalar premise of `storage` on every attained cell. -/
theorem JointSchedule.eventually_frozen_interval_budget (b : JointSchedule.{0} s (E+1) dlog Q A B j)
    (header : ℕ) (large : E+2 ≤ dlog) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let T := epochs s.τ n
      let copies := TeamScales.width n s.α
      let w := b.physical.word n
      let link := b.physical.link n
      (∀ work (plan : SeedPlan S n r d T copies header work)
        (count : (fan S)^T*copies=b.physical.teamsPred n+1), plan.SewnCellLoads count link) ∧
        ∀ l size (initial : StartupArena) (dir : Packing.Directory.Layout)
          (profile ceiling outputs field : ℕ) (dirs : GeometryDirectories),
          let task := b.frozenSignedTask cube n l size header initial dir profile ceiling outputs field dirs
          FrozenIntervalBudget S n r d T copies header link w (E+2) task.p ∧
            (∀ z : e.Entry, cube.scalarNumber e (.inl z) ≤ task.p.report.gadgets-1) ∧
            (∀ z : BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width,
              cube.cubeID e z ≤ task.p.report.gadgets-1) := by
  let g := Fintype.card (e.Entry ⊕ BorderVNP.Cube.TableEntry cube.pred cube.b cube.h cube.copies cube.width)
  filter_upwards [b.eventually_signed_received_scale header g large,b.eventually_frozen_supplied_directory header,
    b.eventually_signed_grid,b.eventually_signedSewnCellLoads header,b.eventually_directory_word,eventually_ge_atTop (2^60)]
    with n scale bank grid loads wide hn
  intro r d T copies w link
  constructor
  · intro work plan count
    exact (loads work plan).choose_spec
  intro l size initial dir profile ceiling outputs field dirs task
  have numbers := b.frozenSignedTask_scalarNumbers e cube n l size header initial dir profile ceiling outputs field dirs
  have hr : 1≤r := stretch_one ..
  have logLo : 60 ≤ logWidth r n := by
    rw [Shortening.PublicCapacity.public_logWidth,← Nat.clog_pow 2 60 (by decide)]
    exact Nat.clog_mono_right _ (hn.trans ((show n ≤ 2*n by omega).trans (Nat.le_mul_of_pos_right _ hr)))
  have word : 60*logWidth r n ≤ w := by
    apply le_trans _ wide.2
    rw [pow_two]
    exact Nat.mul_le_mul_right _ logLo
  refine ⟨⟨hr,grid.2.2,word,rfl,numbers.2.1,scale,?_⟩,numbers.2.2.1,numbers.2.2.2.1⟩
  intro axes count bytes cells home c gap x hg hx
  have rows : (∑ i : Fin count, if home i=c then bytes else 0) ≤ count*bytes := by
    calc
      _ ≤ ∑ _ : Fin count, bytes := Finset.sum_le_sum fun i _ => by split <;> simp
      _ = _ := by simp
  exact (Nat.add_le_add_left rows _).trans (bank gap x hg hx)

end Diagonal

namespace PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

open Branch Crossing Cover Shortening Shortening.Adaptive Packing PhysicalEpochs Packing.DeckGrid
open Diagonal Diagonal.CellEntries Diagonal.ExternalSew GridHosts TeamContraction TeamScales EnrichedOuter
open ParseBatch ParseBatchVerifier Prewire VPVNP BorderVNP.Epoch BorderVNP.Epoch.Round
open ResidueIndex ResidueBox
open scoped Classical BigOperators BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 1800000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 4000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K]
    {e : PaidIdentity K D m} {S : SiteSchedule e}
    {R r k pins link a regs w ec width s copies T d header Q : ℕ} (plan : SeedPlan S (k+1) r d T copies header Q)
    (p : UniversalMachine.Program)
    (fit : 2*((UniversalMachine.programPrefix p).length+(TeamContraction.cutWidth (k+1)+a))+
      R*link+Wires.innerWidth r regs w ec width ≤ k+1)
local notation "axes" => Fintype.card (Cube D)
local notation "tiles" => tileCount (Fintype.card (Cube D)) d
local notation "G₀" => tapeTemplate p fit pins
local notation "budget" => boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)
local notation "word₀" => 60*logWidth r (k+1)
variable {order : Fin (tileCount (Fintype.card (Cube D)) d) ≃ (Fin (Fintype.card (Cube D)) → Deck (d+2))}
    (W : WiredWitness (tapeTemplate p fit pins) (Fin.last k) D (Fintype.card (Cube D)) d order
      (0 : ParseTable.State (Fin (k+1) × Bool) s))
    (position : (Fin (Fintype.card (Cube D)) → Deck (d+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    (code : PairedParameters k s ↪ ℕ) {ns ne np : ℕ}
    (siteID : (W.routedFine position).Site ↪ Fin ns) (edgeID : (W.routedFine position).Edge ↪ Fin ne)
    (portID : Fin r × Fin (publicWidth (tapeTemplate p fit pins)) ↪ Fin np)
    (table : (seedBundle (tapeTemplate p fit pins) (Fintype.card (Cube D)) d order position copies).Tables K)
variable (words : Boundary.Pins S (d+1) (boundary S (d+1)) (60*logWidth r (k+1)) 0 → Bool)
    (good : Boundary.Good (boundaryBudget S (initialMass (D:=D) (k+1) r d copies header)) 0 (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words))
    (free : Fin (R+1) → Fin r → Fin a → Bool) (count : (fan S)^T*copies=R+1)
local notation "M" => plan.compiled.machine
local notation3 (prettyPrint := false) "goodState" => Boundary.Good (S:=S) (start:=d+1) (P:=Fin tiles)
  (bits:=fun _ => copies*GridHosts.inputBlockWidth r (k+1) axes d)
  (shape:=boundaryShape S (d+1)) (w:=word₀) budget
local notation3 (prettyPrint := false) "leaf" => (Subtype.mk (Boundary.seedState S G₀ d order position copies table words)
  good : Admissible goodState 0)

variable {c : ℕ} (loads : plan.SewnCellLoads count link)
    (q : (packHistory (Subtype.mk (Boundary.seedState S (tapeTemplate p fit pins) d order position copies table words) good)
      plan.compiled.machine.epoch T).Index)
    (number : (Cube D → Deck (depth S (d+1) T+1)) ≃ Fin c)
local notation3 (prettyPrint := false) "net" => EnrichedTape.network (pins:=pins) p fit position free count M leaf rfl q
local notation3 (prettyPrint := false) "state" => ((packHistory (Pack:=Admissible goodState) (K:=fan S) leaf (M).epoch T).term q).val
local notation3 (prettyPrint := false) "cell" => fun v : (net).Site => number (reduceMove (depth S (d+1) T) ((state).route.origin v))

include W code siteID edgeID portID loads in
/-- Each numbered cell of the attained signed network reads at most the
supplied-word allowance. The bound holds for every accepted public word
spelling of the seed before the report scanner reads private choices. -/
theorem supplied_width_on_source_words (v : Fin c) :
    Packing.CellAddresses.suppliedSize net cell v ≤ TeamScales.width (k+1) (1/5) := by
  let tile (z : (net).Site) := reduceMove (depth S (d+1) T) ((state).route.origin z)
  have test : (fun z : (net).Site => cell z=v) = (fun z => tile z=number.symm v) :=
    funext fun _ => propext number.eq_symm_apply.symm
  have measured := (loads G₀ order position W code siteID edgeID portID table words good q (number.symm v)).2
  have supplied (prior payload : (net).Site → ℕ) :
      Packing.CellAddresses.suppliedSize net cell v ≤ localRecords net true prior payload (fun z => tile z=number.symm v) := by
    rw [←test]
    exact (Nat.le_add_left ..).trans (Packing.CellAddresses.wireCapacity_le net cell v prior payload)
  exact (supplied _ _).trans measured

end PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

end BorderVNP
end Computability
end OAI

end
