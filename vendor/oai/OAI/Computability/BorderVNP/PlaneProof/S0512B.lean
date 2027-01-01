module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0506
public import OAI.Computability.BorderVNP.PlaneProof.S0413
public import OAI.Computability.BorderVNP.PlaneProof.S0314
public import OAI.Computability.BorderVNP.PlaneProof.S0501
public import OAI.Computability.BorderVNP.PlaneProof.S0481
public import OAI.Computability.BorderVNP.PlaneProof.S0354

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepOwnedReports

/-! # Admitted owned cube assignments and physical report rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {w : ℕ}

/-- Owned cell headers and their physical report and task allocations on the
particular state returned by the ownership scan. -/
structure LocalReportData (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) where
  /-- Addresses and word widths of the report traversal. -/
  layout : ReportLayout
  /-- Actual cells, in the returned ownership order. -/
  cells : List (ReportCell layout)
  /-- Initial report descriptor and counter cursors. -/
  cursor : ReportCursor
  /-- Width of a delivered private site record. -/
  description : ℕ
  seed : ∀ d : Returns controls pub mac s m, PreparedReportInput pub d.val.2.2 cells cursor description
  /-- Fitted argument writers on each particular report assignment. -/
  argumentsFit : ∀ (d : Returns controls pub mac s m) (rows : ReportAssignments cells),
    let r := assignedReportReturnEquiv (seed d) mac d.val.2.1 rows
    ArgumentInput pub mac r.val.2.1 r.val.2.2

private def restrictBase {A : Type*} {T : A → Type*} {P : A → Prop} (valid : ∀ a, T a → P a) :
    (Σ a, T a) ≃ Σ p : Subtype P, T p.val where
  toFun q := ⟨⟨q.1,valid q.1 q.2⟩,q.2⟩
  invFun p := ⟨p.1.val,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {R : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)
    (constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u))

local notation "Q" => Matching ar owners decl raw
set_option quotPrecheck false in
local notation "End" => OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2)

/-- For the observed public declaration and raw shared rows, the true signed
builders are indexed by a compatible routed cube assignment satisfying all
physical zero pins, followed by an independent assignment of the report digits
at each team's actual received cells. The ownership equivalence is supplied
by `SharedWriters.physicalOwnedEquiv` and the control relation by
`SharedWriters.controls_iff_pins`. -/
noncomputable def nativeOwnedReportEquiv (owned : End ≃ Q) (pins : Q → Prop)
    (controlsAt : Q → Fin (R+1) → OpenSuffix.Inputs)
    (controlPaths : ∀ a : Q, let z := owned.symm a
      OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a))
    (data : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
      LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2) :
    ((u : Fin (R+1)) → Returns (signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s))
      (pub u) (mac u) (reg u) (mem u)) ≃
      Σ a : Subtype pins, (u : Fin (R+1)) → ReportAssignments (data a u).cells := by
  let tail (q : Q) := (u : Fin (R+1)) → LocalTail (pub u) (mac u) (owned.symm q u).val.2.1 (owned.symm q u).val.2.2
  have pin (q : Q) (x : tail q) : pins q := (controlPaths q).returns.mp ⟨fun u => (x u).1⟩
  let positive (q : Subtype pins) := ((controlPaths q.val).returns.mpr q.property).some
  let rows (q : Subtype pins) (u : Fin (R+1)) :=
    fittedReportTailEquiv (pub := pub u) (mac := mac u) (positive q u) ((data q u).seed (positive q u))
      ((data q u).argumentsFit (positive q u))
  exact (jointInputCut id pub mac reg mem constants).trans ((Equiv.sigmaCongrLeft' owned).trans
    ((restrictBase (T := tail) pin).trans (Equiv.sigmaCongrRight fun q => Equiv.piCongrRight (rows q))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalChosenBootPinStart

/-! # The signed pin state on the chosen reader's physical site table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open VPVNP BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Pins TeamScales
open Branch Crossing MvPolynomial TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.CompactMachine CellMacro.Generator JointHeader
open scoped Classical

variable {K : Type*} [Field K] {dim labels : ℕ} {ι : Type} [Fintype ι]
    {paid : PaidIdentity K dim labels} {aux : ι → K} {q k s : ℕ}
    {ord : Fin (k+1) × Bool ≃ Fin (2*(k+1))} {C : CommonField paid aux q k s ord}
    {chart : AdvisedBranch C} [Fact C.p.Prime] [Algebra (ZMod C.p) chart.E]
    {R r mult tally w pinSize pc routines a link n ec : ℕ}
    (reader : ChosenReader chart (R+1) r mult tally w pinSize)
    (physical : UniversalMachine.Program) (P : TeamOpcode.Program pc 64 32 routines)
    (S : SiteData R r 64 32 w a) (fit : fitsWith physical 64 32 r w a R link n ec)
    (valuation entry totals : Fin (R+1) → ℕ) (extension : Fin (R+1) → Fin 81 → Word w)
    (L : Routing.WireLayout (R+1) r link)
local notation "arena" => reader.startupArenaWith (n:=n) (reg:=64) physical a link L.header
local notation "place" => fun u : Fin (R+1) => ReaderPlacement.inArena arena (valuation u) (entry u) (totals u) (extension u)
local notation "pack" => fun u : Fin (R+1) => reader.packetAt (place u)
local notation "indexWidth" => (pairedTableParameters (k+1) s+2)*pinSize
local notation "off" => adviceOffsetWith physical r 32 64 w n
local notation "start" => freeStartWith physical r 32 64 w n
variable (D : Packing.Directory.Layout) (boot geom : GeometryAdvice.Stripe)
    (bootBits geomBits : Fin (R+1) → List Bool) (strings : Fin D.entries → Fin D.description → Bool)

set_option maxRecDepth 4500 in
set_option maxHeartbeats 2200000 in
/-- Choose the actual native-valued positive pin start on any exterior with the
common positive header. Its preserved source contains the installed boot,
geometry and private description bits, before joining any routed payloads. -/
theorem ChosenReader.booted_sitesCommon (gen : Fragment IO) (tail : List Bool) (length : (true::tail).length=L.header)
    (ext : Exterior R r link → Bool)
    (common : ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length)
    (u : Fin (R+1)) (pin : Fin indexWidth → Bool) (regions : JointRoom D start a boot geom)
    (copies : reader.packetBitCount ≤ r) (ceiling : (arena).next < 2^w) :
    let T := reader.startupSitesWith physical P S place fit D boot geom bootBits geomBits strings L.header
    let G := wiringWith physical P T indexWidth link n ec fit
    let args := fun v : Fin (R+1) => (arena).unitAddresses off (pack v)
    let ad := args u
    let F := G.processorFields u pin ext ad.ibase ad.hbase ad.starbase
    let f := G.transferFrame u ad.header ad.dst
    ad.Fitted G u (pack u) (T.publicWords u) off → modeTag (w := w) G args pin ext u ≠ 0 →
    ∃ B : BootedPinStart gen G T.publicWords T.registers args pin ext u,
      B.used ≤ jointBudget ad.advice.count w+f.readTicks+2 ∧
      BootHeaderState F f ad.advice (pack u) (T.publicWords u) (true::tail) B.out B.memory ∧
      JointImage D start a boot geom (bootBits u) (geomBits u) strings u.val F := by
  intro T G args ad F f ready tag
  let mac := TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)
  have hdr : 0 < L.header := by rw [←length]; simp
  have fields := reader.arena_fitsWith physical P S fit valuation entry totals extension L u hdr copies ceiling
  have operands := reader.siteOperands_arenaWith physical P S fit valuation entry totals extension L u
  rw [operands] at fields
  have loops : LoopFits w (G.pinLayout u ad.ibase ad.hbase ad.starbase) := fields.2.2.2.2.1
  obtain ⟨es,z,mz,run,cost,_,post,image⟩ := reader.arena_header_startupCommonWith physical P S fit
    valuation entry totals extension L D boot geom bootBits geomBits strings (true::tail) length ext common u pin
    mac (T.registers u) regions hdr copies ceiling
  rw [operands] at run cost post image
  have paid : traceCost es ≤ jointBudget ad.advice.count w+f.readTicks := by
    change traceCost es ≤ jointBudget reader.packetBitCount w+f.readTicks
    rw [reader.packetAt_length] at cost
    exact cost
  obtain ⟨B,small,_,out,mem⟩ := bootedPinStart_of_header gen G T.publicWords T.registers args pin ext u tail
    ready loops tag es z mz run paid post
  exact ⟨B,small,out ▸ mem ▸ post,image⟩

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointBootedSupport

/-! # The signed processor on the actual jointly prepared exterior -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator RoutingISA.CompactMachine
open PackedHistoryCircuit BorderVNP.Cube CellMacro.Generator JointHeader Routing
open scoped Classical BigOperators

variable {R r t d link inner n w : ℕ} {Edge : Type}
    (G : Wiring R r t d link inner n Edge) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1))

/-- At every positive shared exterior the header observed on the fixed physical
block starts with the evaluation bit. Every other block supplies these same
digits, including on exteriors which later fail a route or directory check. -/
theorem positive_common_boot_header (hw : 0 < w) (size : ∀ i, (args i).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ i, (G.transferFrame i (args i).header (args i).dst).Fits w (base i))
    (ext : Exterior R r link → Bool) (positive : PositiveExterior G args pin w ext) :
    ∃ tail : List Bool, observed L ext fixed=true::tail ∧
      ∃ length : (true::tail).length=L.header,
        ∀ b, (L.exteriorEquiv ext).broadcast b = headerBits (true::tail) length := by
  obtain ⟨equal,tag,_⟩ := observed_positive G args pin ext L hw size base fit (fun u => (positive u).2) (positive 0).1 fixed
  cases shape : observed L ext fixed with
  | nil => simp [shape] at tag
  | cons v tail =>
    have on : v=true := Option.some.inj (show some v=some true by simpa only [shape,List.head?_cons] using tag)
    subst v
    have length := (congrArg List.length shape).symm.trans (observed_length ..)
    refine ⟨tail,rfl,length,fun b => (equal b).trans ?_⟩
    have digits := observed_bits L ext fixed
    let get := fun s : {l : List Bool // l.length=L.header} => headerBits s.val s.property
    exact digits.symm.trans (congrArg get (Subtype.ext shape : (⟨_,observed_length L ext fixed⟩ : {l : List Bool // l.length=L.header}) = ⟨_,length⟩))

section Installed

variable {dim box lanes selectors symbols a ec : ℕ}

/-- Execute and retain the true boot and pin dictionary on every startup-admitted
exterior, before deciding whether all teams can reach the private call. The stored
header is exactly the original block's observed bits, with no canonicality
requirement on any payload or unused link position. -/
theorem exists_joint_booted_starts (physical : UniversalMachine.Program)
    (id : TableEntry dim box lanes selectors symbols → ℕ) (gen : Fragment IO)
    (data : SiteData R r 64 32 w a) (packet : Fin (R+1) → ReferencePacket w d)
    (fit : fitsWith physical 64 32 r w a R link n ec) (args : Fin (R+1) → UnitAddresses)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link) (fixed : Block (R+1)) (hw : 0 < w) :
    let G := wiringWith physical (withStartup (signedBody id)).program (data.withPacket packet) d link n ec fit
    let frame := fun u => G.transferFrame u (args u).header (args u).dst
    let loc := fun u => G.pinLayout u (args u).ibase (args u).hbase (args u).starbase
    (∀ u, (args u).header=L.header) →
    (∀ u, (args u).Fitted G u (packet u) (data.publicWords u) (adviceOffsetWith physical r 32 64 w n)) →
    (∀ u, LoopFits w (loc u)) → (∀ u, (data.publicWords u 0).val+112 ≤ (args u).dst) →
    (∀ u, (args u).advice.dst+(packet u).bits.length ≤ (args u).dst ∨
      (args u).dst+(args u).header ≤ (args u).advice.dst) →
    ∃ B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
        BootedPinStart gen G data.publicWords data.registers args pin x.val u,
      ∀ x u, (B x u).used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
        BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
          (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) (B x u).out (B x u).memory := by
  intro G frame loc size ready loops front apart
  have result (x : {ext // PositiveExterior G args pin w ext}) (u : Fin (R+1)) :
      ∃ B : BootedPinStart gen G data.publicWords data.registers args pin x.val u,
        B.used ≤ jointBudget (args u).advice.count w+(frame u).readTicks+2 ∧
          BootHeaderState (G.processorFields u pin x.val (args u).ibase (args u).hbase (args u).starbase)
            (frame u) (args u).advice (packet u) (data.publicWords u) (observed L x.val fixed) B.out B.memory := by
    obtain ⟨tail,same,length,header⟩ := positive_common_boot_header G args pin L fixed hw size
      (fun u => (data.publicWords u 0).val) (fun u => (ready u).physical) x.val x.property
    rw [same]
    exact bootedPinStart_of_common physical id gen data packet fit args pin L x.val u tail length header
      (size u) (ready u) (loops u) (x.property u).1 (front u) (apart u)
  exact ⟨fun x u => (result x u).choose,fun x u => (result x u).choose_spec⟩

end Installed

namespace BootedPinStart

variable {dim box lanes selectors symbols : ℕ} {gen : Fragment IO}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)
local notation "mac" => TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n)

/-- The real positive masked contribution of a shared input vanishes when
even one team cannot complete its pre-call preparation. -/
theorem product_zero (limit burst clock : ℕ) (ext : Exterior R r link → Bool)
    (agrees : PositiveExterior G args pin w ext)
    (outside : ¬ PinStart.preCallSupport (fun x u => (B x u).start) id ext) :
    (∏ u, positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst clock ext u)=0 := by
  apply PinStart.product_zero_off_support (fun x u => (B x u).start) ext agrees outside
  exact fun u h => (B ⟨ext,agrees⟩ u).zero_of_empty id limit burst clock h

local notation "active" => PinStart.preCallSupport (fun x u => BootedPinStart.start (B x u)) id
local notation "X" => {ext // PositiveExterior G args pin w ext ∧ active ext}

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (x : {ext // PositiveExterior G args pin w ext ∧
        PinStart.preCallSupport (fun z u => (B z u).start) id ext}) (u : Fin (R+1)),
      let boot := B ⟨x.val,x.property.1⟩ u
      PositiveContinuation id gen n (pub u) (TeamSiteEvents.macros (w := w) (siteLibrary gen) (nativeClock n))
        boot.start.bank boot.memory boot.pins boot.used limit)

/-- Use the calibrated continuation only after the tuple of physical prefixes
establishes joint reachability. All earlier pin states and traces are retained. -/
noncomputable def supportedTeam (x : X) (u : Fin (R+1)) : PositiveTeam id gen n w :=
  (next x u).team burst cap (B ⟨x.val,x.property.1⟩ u).frameFit

/-- The supported team has the original booted registers, memory and pin dictionary. -/
theorem supportedTeam_start (x : X) (u : Fin (R+1)) :
    (supportedTeam id B limit burst cap next x u).start = (B ⟨x.val,x.property.1⟩ u).start := rfl

/-- The true signed positive branch, with its exact remaining clock after
bootstrap, on each shared exterior used by the private decoder. -/
theorem supportedTeam_value (paid : ∀ x u, (B x u).used ≤ limit) (x : X) (u : Fin (R+1)) :
    let T := supportedTeam id B limit burst cap next x u
    positiveMaskedNativeValue G (signedBody id) mac pub reg args pin limit burst (n^25) x.val u =
      boundedValue (signedBody id) T.pub (install gen n T.routines) T.bank T.memory
        (T.limit-T.used) T.burst (n^25) :=
  (B ⟨x.val,x.property.1⟩ u).team_value id limit burst (paid _ u) cap (next x u)

end BootedPinStart
end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointSparseReadback

/-! # Occupied signed inputs on every joint completion of the same local prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch BorderVNP.Cube ScheduleClock
open TeamContraction.ProcessorSlots CellMacro.Generator

variable {R n w dim box lanes selectors symbols : ℕ}
    (id : TableEntry dim box lanes selectors symbols → ℕ) (U : Fin (R+1) → PinStart SparseExterior.driver n w)

local notation3 (prettyPrint := false) "mac(" u ")" => install SparseExterior.driver n (U u).routines
variable {id U} in
/-- Signed input after expanding the actual sparse row at this global index. -/
noncomputable abbrev SparseSource.logicalAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  SparseExterior.logicalCell (data.arguments.placed i) (data.arguments.extra i) (data.arguments.field i)

variable {id U} in
/-- Packed payload before expansion of the locally received sparse bank. -/
noncomputable abbrev SparseSource.bytesAt {u} {p : (U u).Prefix id} (data : SparseSource id U p) (i : ℕ) :=
  CellSparse.Packet.input (data.logicalAt i).directory (data.arguments.placed i).privateWires (data.arguments.field i).bytes

/-- Replay the actual argument and typed writers for this source all the
way to the local dispatch memory. -/
theorem SparseSource.generated {u} {p : (U u).Prefix id} (data : SparseSource id U p) :
    ∃ A : GeneratedCells SparseExterior.driver n (U u).pub p.2.val.2.2, A.cell=data.logicalAt ∧ A.payload=data.bytesAt := by
  let v := visits id U p
  let cut := SignedPrep.typedParts id (U u).pub mac(u) v
  obtain ⟨rows,read,wire⟩ := typedRows_on_arguments v.arguments cut.1 data.source data.arguments
  obtain ⟨A,ha,hp,_⟩ := signedPrep_generated id (U u).pub (U u).routines SparseExterior.driver n (U u).bank (U u).memory
    (U u).pins p.1 p.2 rows
  exact ⟨A,ha.trans read,hp.trans wire⟩

/-- Any two honest argument receipts at the same reached preparation
agree on every cell executed by its team. -/
theorem SparseSource.same_owned {u} {p : (U u).Prefix id} (d e : SparseSource id U p) (i : ℕ)
    (fit : i<(Frame.ofMemory (U u).pub p.2.val.2.2).count)
    (mine : readings p.2.val.2.2 ((Frame.ofMemory (U u).pub p.2.val.2.2).address i)=
      (Frame.ofMemory (U u).pub p.2.val.2.2).team) : d.logicalAt i=e.logicalAt i := by
  obtain ⟨A,ha,hp⟩ := d.generated id U
  obtain ⟨B,hb,hq⟩ := e.generated id U
  have eq := SparseExterior.owned_input_unique A B i fit mine (congrFun hp i) (congrFun hq i)
    (congrFun ha i) (congrFun hb i)
  exact (congrFun ha i).symm.trans (eq.trans (congrFun hb i))

variable (used : Fin (R+1) → ℕ) (c : PhaseCharges)

/-- One continuation implements the reached sparse cell on *every* joint
input, even though the scalar clock certificate for each local prefix was
obtained with one chosen completion on the other teams. -/
theorem joint_sparse_continuation_on_inputs (ok : jointSupport id U) {limit : ℕ}
    (paid : c.core+c.before+c.argumentsCalls+c.finish+c.reader ≤ limit)
    (measured : JointClock id U used c) (source : ∀ a : JointPrefix id U, ∀ u, SparseSource id U (a u))
    (u : Fin (R+1)) :
    ∃ C : PositiveContinuation id SparseExterior.driver n (U u).pub (U u).routines (U u).bank (U u).memory
      (U u).pins (used u) limit, ∀ a : JointPrefix id U, let f := Frame.ofMemory (U u).pub (a u).2.val.2.2
        ∀ i < f.count, readings (a u).2.val.2.2 (f.address i)=f.team →
          (C.cells (a u).1 (a u).2).cell i= (source a u).logicalAt i := by
  obtain ⟨C,read⟩ := joint_sparse_continuation id U used c ok paid measured source u
  refine ⟨C,?_⟩
  intro a f i hi here
  let d := onLocal id U ok source (a u)
  have native := congrFun (read (a u).1 (a u).2).1 i
  exact native.trans (SparseSource.same_owned id U d (source a u) i hi here)

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end
