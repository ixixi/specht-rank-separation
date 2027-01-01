module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0517B
public import OAI.Computability.BorderVNP.PlaneProof.S0474B
public import OAI.Computability.BorderVNP.PlaneProof.S0518
public import OAI.Computability.BorderVNP.PlaneProof.S0482B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedNativeCalls

/-! # The selected native sparse continuations and their readbacks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine CellMacro.Generator BorderVNP.Cube
open PinStart CellDispatch ScheduleClock
open scoped Classical
set_option quotPrecheck false
set_option maxRecDepth 4000
set_option maxHeartbeats 1300000

variable {R r t d link inner n w dim box lanes selectors symbols : ℕ} {Edge : Type}
    (id : TableEntry dim box lanes selectors symbols → ℕ)
    {G : Wiring R r t d link inner n Edge} {pub : Fin (R+1) → Arg → Word w} {reg : Fin (R+1) → Bank w}
    {args : Fin (R+1) → UnitAddresses} {pin : Fin d → Bool}
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart SparseExterior.driver G pub reg args pin x.val u)
local notation3 (prettyPrint := false) "X" => {ext // PositiveExterior G args pin w ext ∧
  preCallSupport (fun x u => (B x u).start) id ext}
local notation3 (prettyPrint := false) "bt(" x ", " u ")" => B ⟨Subtype.val x,(Subtype.property x).1⟩ u
local notation3 (prettyPrint := false) "U(" x ")" => fun u => BootedPinStart.start (bt(x,u))
local notation3 (prettyPrint := false) "used(" x ")" => fun u => BootedPinStart.used (bt(x,u))
local notation3 (prettyPrint := false) "logical(" src ")" => fun i => SparseExterior.logicalCell
  ((SparseSource.arguments src).placed i) ((SparseSource.arguments src).extra i) ((SparseSource.arguments src).field i)

variable (limit burst : ℕ) (cap : TeamScales.width n (1/2)≤burst)

universe u v

/-- A selected native continuation with its absolute boot bound and
the exact post-call readout certified for that continuation. -/
structure SelectedCalls (paidBound : Prop) {Continuations : Type u} (readback : Continuations → Prop) where
  /-- The original absolute boot times fit the deployed limit. -/
  paid : paidBound
  /-- The continuations selected on all genuinely productive exteriors. -/
  next : Continuations
  /-- The cell readback on every attained tuple for these same continuations. -/
  reads : readback next

private abbrev selectedBy {cost : Type v} {fits measured : cost → Prop}
    {continuations : Type u} {reads : continuations → Prop} (paid : Prop)
    (_ : ∀ c, fits c → measured c → ∃ k, reads k) := SelectedCalls paid reads

/-- Sparse sources of the actual complete tuples at the common physical boot. -/
abbrev NativeSources := ∀ (x : X) (p : JointPrefix id (U(x))) u, SparseSource id (U(x)) (p u)

/-- The selected family uses exactly the joint sparse team's native readback
predicate, on the prefix domain measured by the original boot. -/
abbrev NativeCalls (source : NativeSources id B) :=
  selectedBy (∀ x u, (B x u).used≤limit)
    (fun charges fits measured => exists_sparse_teams id B limit burst cap charges fits measured source)

/-- Select the continuations once, before inspecting any private result. -/
noncomputable def nativeCalls (source : NativeSources id B)
    (paid : ∀ v u, (B v u).used≤limit) (charges : PhaseCharges)
    (fits : charges.core+charges.before+charges.argumentsCalls+charges.finish+charges.reader≤limit)
    (measured : ∀ x : X, JointClock id (U(x)) (used(x)) charges) : NativeCalls id B limit burst cap source :=
  let checked := exists_sparse_teams id B limit burst cap charges fits measured source
  ⟨paid,checked.choose,checked.choose_spec⟩

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISASignedPrepEnd

/-! # Joint signed preparations at a fixed public profile and substituted column -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube Physical Physical.NativeAssignments DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator

variable {R w : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (decl : LengthDeclaration ar.n ar.header.d) (raw : Symbols ar.header.d → List Bool)
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : Fin (R+1) → Bank w) (mem : Fin (R+1) → Memory w)

/-- Data of the three physically validated local stages after a fixed delivery.
The owned cube path bijection is `SharedWriters.physicalOwnedEquiv`, the padding
guards are `SharedWriters.controls_iff_pins`, and `LocalReportData` gives the
actual directory operands for the native report and typed sparse writers. -/
structure DeliveredBuilder where
  /-- Real returning instructions installing the cube lookup tables. -/
  constants : ∀ u, Returns (CubeConstants.install id) (pub u) (mac u) (reg u) (mem u)
  /-- The physical ownership fiber on the installed states. -/
  owned : OwnedRuns ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) ≃
    Matching ar owners decl raw
  /-- Each decoded assignment spells its true private choices and received rows. -/
  observes : ∀ z, Cube.Scatter.Assignment.Routed.encode owners (owned z).val =
    (ownedHistory ar pub mac (fun u => (constants u).val.2.1) (fun u => (constants u).val.2.2) z).observed ar decl raw
  /-- Both ends of each unused physical host slot pass the zero tests. -/
  pins : Matching ar owners decl raw → Prop
  /-- Actual host, bundle and control directories for the received cube assignment. -/
  controlsAt : Matching ar owners decl raw → Fin (R+1) → OpenSuffix.Inputs
  paths : ∀ a : Matching ar owners decl raw, let z := owned.symm a
    OpenSuffix.ControlFamily (controlsAt a) pub mac (fun u => (z u).val.2.1) (fun u => (z u).val.2.2) (pins a)
  /-- Physical report and typed operands on the native owned scan output. -/
  localRows : ∀ a : Subtype pins, ∀ u, let z := owned.symm a.val u
    LocalReportData (pub u) (mac u) z.val.2.1 z.val.2.2

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type}
variable (G : Wiring R r t d link inner n Edge) (L : WireLayout (R+1) r link)
variable (tab : TableLayout) (row : ℕ → TableRow) (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
variable (guess : Fin (R+1) → ℕ → Bool) (g : SharedRows.Layout) (ar : CubeArena.Layout)
variable (decl : LengthDeclaration ar.n ar.header.d) (fixed : Block (R+1)) (header : List Bool) (len : header.length=L.header)
variable (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
variable (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))

local notation "Domain" => HeaderExterior L header
local notation "Input" => signedInputs id (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
local notation "Prepared" => prepareExpansion epochPlacement (scheduleGroups ar.n (selectorWidth ar.n ar.K ar.h)) Input

/-- Every family of genuine pre-call preparations, including its actual exterior,
is indexed at the fixed public header by one pinned routed assignment and the
independently sampled physical report digits at its true receiving cells. -/
noncomputable def nativePreparedReportEquiv {pin : Fin d → Bool} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {dst ib hb sb : Fin (R+1) → ℕ} {src : HeaderExterior L header → Fin (R+1) → ℕ → ℕ}
    {group : Fin ar.header.d → Fin (R+1)} {anchor : Fin (R+1)}
    (pub : Domain → Fin (R+1) → Arg → Word w) (mac : Domain → Fin (R+1) → TeamOpcode.Macros w 8)
    (bank : Domain → Fin (R+1) → Bank w) (mem : Domain → Fin (R+1) → Memory w)
    (schedule : ∀ x u, Returns (SignedPrep.schedule ar.n ar.K ar.h) (pub x u) (mac x u) (bank x u) (mem x u))
    (empty : ∀ x u, (schedule x u).val.1.flatMap TeamRAM.Event.choices=[])
    (initialized : ∀ x : Domain, SharedRoutePrepared G pin x.val L D pp lp owner origin stride tab row (pub x)
      (fun u => (schedule x u).val.2.2) dst ib hb sb guess)
    (copies : ∀ x : Domain, ReturnedHeaders G pin x.val L w)
    (emitted : ∀ x u, g.Emitted (src x u) (readings (schedule x u).val.2.2)) (fitted : ∀ x u, g.Fits w (src x u))
    (records : tab.records=g.records) (count : tab.count=g.dataCount+g.groups.choose 2)
    (dataCount : (D.directory pp lp).length=g.dataCount) (room : g.banks+g.stride*g.groups^2 ≤ 2^w)
    (frame : ∀ x, SymbolFrame g (src x anchor) ar.header.blocks ar.K ar.h decl group) :
    let E := exteriorNativeRoutesEquiv G L tab row D pp lp guess g decl fixed header len pub mac
      (fun x u => (schedule x u).val.2.1) (fun x u => (schedule x u).val.2.2) initialized copies
      emitted fitted records count dataCount room frame
    ∀ (B : ∀ raw : SharedWords ar decl, let z := E.symm raw
      DeliveredBuilder ar owners decl raw.val id (pub z.1) (mac z.1) (fun u => (z.2 u).val.2.1) (fun u => (z.2 u).val.2.2)),
    let pins := fun raw => (B raw).pins
    (Σ x : Domain, (u : Fin (R+1)) → Returns Prepared (pub x u) (mac x u) (bank x u) (mem x u)) ≃
      Σ q : PinnedDeclared ar owners decl pins, let x := (pinnedMatchingEquiv ar owners decl pins).symm q
        (u : Fin (R+1)) → ReportAssignments ((B x.1).localRows x.2 u).cells := by
  intro E B pins
  let source := exteriorPreparedEquiv G L tab row D pp lp guess g decl fixed header len id pub mac bank mem schedule
    empty initialized copies emitted fitted records count dataCount room frame
  let cut (raw : SharedWords ar decl) := nativeOwnedReportEquiv ar owners decl raw.val id _ _ _ _
    (B raw).constants (B raw).owned (B raw).pins (B raw).controlsAt (B raw).paths (B raw).localRows
  exact source.trans ((Equiv.sigmaCongrRight cut).trans (jointRowReportsEquiv ar owners decl pins
    (fun raw q u => ((B raw).localRows q u).layout) (fun raw q u => ((B raw).localRows q u).cells)))

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSignedRouteReceipt

/-! # Physical input to a signed finite-field route and its exact path sum

The common returned delivery, all per-team pointers and program bounds are
recorded at the same decoded raw assignment. The conclusion derives the
distributed private fiber and the residual program weight from that evidence.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA RoutingISA.Transmission TeamContraction Routing
open VPVNP VPVNP.BurstRAM Diagonal.Layout DiagonalTallyPacketEmit
open scoped BigOperators Classical

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F}
variable {S : FieldSiteDirectory N T}

/-- A single reached routing branch and the shared, checked operands for its
native cube and private finite-field continuation. -/
structure SignedRouteReceipt (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R) (codec : Cells.Codec := .dense) where
  /-- Word width of this actual machine. -/
  w : ℕ
  /-- Address of the secondary cube header. -/
  header : ℕ
  /-- Length of the geometry profile before the cube declaration. -/
  profile : ℕ
  /-- Number of receiving cells in the common arena. -/
  cells : ℕ
  /-- Number of public cable slots. -/
  cables : ℕ
  /-- Reserved capacity of the transmission row arrays. -/
  maxRows : ℕ
  /-- Word capacity of each physical receiving-cell bank. -/
  stride : ℕ
  /-- The field deck installed by all participating teams. -/
  table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F
  /-- Report, fragment, geometry and scratch dimensions in the signed task allocation. -/
  params : SignedTaskArena.Parameters
  /-- Number of processors in each team. -/
  r : ℕ
  /-- Number of literal bits following the common validator program at each site. -/
  t : ℕ
  /-- Number of pinned Boolean inputs. -/
  d : ℕ
  /-- Number of exterior bits per processor and partner block. -/
  link : ℕ
  /-- Number of processor slots for interior wires. -/
  inner : ℕ
  /-- Common processor tape length, including padding. -/
  n : ℕ
  /-- Index type of the internal wires on a team. -/
  Edge : Type
  /-- Placement of program, literal, exterior and internal wire slots. -/
  G : Wiring R r t d link inner n Edge
  /-- Values of the pinned input bits. -/
  pin : Fin d → Bool
  /-- Common exterior Boolean wire assignment. -/
  ext : Exterior R r link → Bool
  /-- Layout of the two transmission legs and the shared prefix. -/
  wire : WireLayout (R+1) r link
  /-- The private and live rows decoded by the native demand producer. -/
  dir : Packing.Directory.Layout
  /-- Private-row placement as a cell number and relative word offset. -/
  pp : ℕ → ℕ × ℕ
  /-- Live-row placement as a cell number and relative word offset. -/
  lp : ℕ → ℕ × ℕ
  /-- The team assigned to a receiving cell. -/
  owner : ℕ → Fin (R+1)
  /-- Start of the destination banks of the completed delivery. -/
  origin : ℕ
  /-- Width between consecutive banks of that delivery. -/
  sendStride : ℕ
  /-- The complete native histories and pin layouts at the routing return. -/
  H : Fin (R+1) → TeamHistory w
  /-- Each team's prepared pin layout. -/
  pins : Fin (R+1) → Pins.Layout
  /-- Actual returned histories for the physical routing table. -/
  delivery : ReturnedDelivery G pin ext wire dir pp lp owner origin sendStride H pins
  /-- Layout used by the common-row writer. -/
  g : SharedRows.Layout
  /-- Word memories from which the teams wrote their common rows. -/
  src : Fin (R+1) → ℕ → ℕ
  /-- Team whose reference words identify the transmitted symbols. -/
  anchor : Fin (R+1)
  /-- Number of populated transmission records. -/
  count : ℕ
  /-- Each team's pointer to the geometry offset table. -/
  offsets : Fin (R+1) → ℕ
  /-- Each team's pointer to its signed task controls. -/
  control : Fin (R+1) → ℕ
  /-- Input length determining the installed macro interpreter clock. -/
  length : ℕ
  /-- Native instruction budget of each team. -/
  ticks : Fin (R+1) → ℕ
  /-- Maximum number of addressed words in one native call burst. -/
  burst : ℕ
  /-- Maximum number of private Boolean choices at any instruction in a bounded trace. -/
  clock : ℕ
  /-- Source evidence of the two actual native writers and the common transmitted symbols. -/
  writer : SharedWriters delivery g src
  symbols : SymbolFrame g (src anchor) L.blocks L.alternatives L.copies
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1) (V.owners R raw.1.1)
  emits : sharedWords (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1)
    (Assignment.Routed.physicalShared (V.owners R) raw.1) = delivery.receivedRows g (V.owners R raw.1.1)
  /-- Group streams, public directory and scanner words in the actual signed arena. -/
  banks : g.banks=(planArena L R header profile cells cables maxRows stride).pairBase
  spacing : g.stride=(planArena L R header profile cells cables maxRows stride).pairStride
  tab : ∀ u, delivery.table=(planArena L R header profile cells cables maxRows stride).table (readings (H u).pub 0) count
  frame : ∀ u, g.frame=readings (H u).pub 0
  room : ∀ u, (planArena L R header profile cells cables maxRows stride).ReplayRoom w (readings (H u).pub 0)
  scanner : ∀ u, (planArena L R header profile cells cables maxRows stride).ScannerWords (readings (H u).pub 0) u.val
    (chosen L.bitWidth L.supply raw.1.1).val (Fin.val ∘ V.owners R raw.1.1) (readings (H u).pub) (src u)
    (Assignment.Routed.trueDeclaration L.bitWidth L.supply raw.1.1).2
  /-- Published lookup pointers and four field-deck words in each reached memory. -/
  pointers : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    ∀ u, LookupPointers (sa.lookupFrame (V.teamPairs R raw u).length) sa.after.ids (readings (H u).pub 0) (src u)
  fields : let sa := signedPlanArena L R header profile cells cables maxRows stride table params
    let fresh := (planArena L R header profile cells cables maxRows stride).stop
    ∀ u, let f := sa.lookupFrame (V.teamPairs R raw u).length
      CubeConstants.Fields (CubeConstants.inArena f fresh L.dimension L.bitWidth L.copies L.alternatives L.supply)
        (readings (H u).pub 0) (CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply) (src u)
  /-- Physical address, actual count and bit-width limits of the lookup. -/
  wide : CubeDeck.minimumWidth F L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ w
  word : (signedPlanArena L R header profile cells cables maxRows stride table params).after.packed ≤ 2^w
  reportCap : ∀ u, (V.teamPairs R raw u).length ≤ params.report.vertices
  digits : argumentWidth L.dimension L.bitWidth L.copies L.alternatives L.supply ≤ params.report.cubeWidth
  /-- Every path uses the public packet's fixed field table. -/
  fixed : ∀ p, L.table p=table
  /-- The chosen codec and native clock install the executed team macros. -/
  model : ∀ u, (H u).macros=TeamSiteEvents.macros (w:=w) (Cells.library F codec) (CompactMachine.nativeClock length)
  /-- The whole installation and owned-group prefix fits its team's clock. -/
  roomTicks : ∀ u, (CubeDeck.install table).slots+V.ownedTicks R raw header profile cells cables maxRows stride
    (fun j => (H j).pub) u ≤ ticks u
  choice : 1 ≤ clock

namespace SignedRouteReceipt

variable {V : FieldRawLayout L S} {R : ℕ} {raw : V.Raw R} {codec : Cells.Codec}
variable (a : SignedRouteReceipt V R raw codec)

/-- Cube header and receiving bank layout of the actual routing history. -/
noncomputable abbrev arena := planArena L R a.header a.profile a.cells a.cables a.maxRows a.stride

/-- Complete signed allocation, including the fragment and report regions. -/
noncomputable abbrev signedArena := signedPlanArena L R a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

/-- Public argument words, by team. -/
abbrev pub (u : Fin (R+1)) := (a.H u).pub

/-- Registers reached on the actual native route, by team. -/
abbrev regs (u : Fin (R+1)) := (a.H u).history.val.2.1

/-- Memory reached on the actual native route, by team. -/
abbrev original (u : Fin (R+1)) := (a.H u).history.val.2.2

/-- The installed macros for this route's true cell decoder and length. -/
noncomputable abbrev macros := TeamSiteEvents.macros (w:=a.w) (Cells.library F codec) (CompactMachine.nativeClock a.length)

/-- Lookup operands indexed by the actual distributed private choice. -/
noncomputable abbrev inputs (f : CubeTriple.Fiber raw.1.2) (u : Fin (R+1)) :=
  V.signedInputs R (V.withPrivate R raw f) u a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params

local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "group" => V.owners R (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis group
local notation "lib" => Cells.library F codec
local notation "ret" => Cells.terminals F codec
local notation "fuel" => CompactMachine.nativeClock a.length

set_option maxHeartbeats 1800000 in
/-- The real installer and owned-group returns form exactly the private fiber.
The product of bounded machine sums uses those same histories, with each
prefix's actual cost subtracted before the private continuation. -/
noncomputable abbrev Product (prep : Code) : Prop :=
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ ((u : Fin (R+1)) → Evaluator.Returns (CubeTriple.installGroups a.table)
        (a.pub u) a.macros (a.regs u) (a.original u)),
      ((∀ f, let next := V.withPrivate R raw f
        (∀ u, let out := E f u
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 u).val) out.val.1.length ∧
            traceCost out.val.1 ≤ (CubeDeck.install a.table).slots+
              V.ownedTicks R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.pub u ∧
            CubePacket.Prepared (a.inputs f u) (a.pub u) out.val.2.2 ∧
            CubePacket.Sources (a.inputs f u) (a.signedArena.tasks u.val (readings (a.pub u) 0) (a.offsets u) (a.control u)) ∧
            ∀ x, group (x.row axis).1=u →
              (V.bankData R next a.arena.header.packetBase a.arena.singleBank).Holds out.val.2.2 x) ∧
          (∏ u, ∏ i, (a.inputs f u).scalar i)=cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2) ∧
      (∏ u, boundedWeight (a.pub u) lib ret fuel (.seq (openCells a.table) (.seq prep privateReturns)) (a.regs u) (a.original u) (a.ticks u) a.burst a.clock) =
        ∑ f : CubeTriple.Fiber raw.1.2, ∏ u, let z := E f u
          boundedWeight (a.pub u) lib ret fuel (OwnedContinuation.codeFor prep) z.val.2.1 z.val.2.2
            (a.ticks u-traceCost z.val.1) a.burst a.clock)

set_option maxHeartbeats 1800000 in
/-- Split the native installation and group program from an arbitrary actual
private task stage, retaining the precise residual budgets. -/
theorem product_stage (prep : Code) : a.Product prep :=
  V.signed_route_product_stage (prep:=prep) (codec:=codec) R raw a.header a.profile a.cells a.cables a.maxRows a.stride a.table a.params
    a.length a.ticks a.burst a.clock a.writer a.symbols a.emits a.count a.offsets a.control
    a.banks a.spacing a.tab a.frame a.room a.scanner a.pointers a.fields a.wide a.word a.reportCap a.digits
    a.fixed a.model a.roomTicks a.choice

/-- The signed product for the finite evaluator's standard task preparation. -/
theorem product : a.Product prepareTasks := a.product_stage prepareTasks

end SignedRouteReceipt

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveUncheckedCores

/-! # Passing private native weights force all original cell guards -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments

open Crossing Packing.CellAddresses Packing.BottomReports Packing.Inherited Site.Programs CellSparse
open RoutingISA.Evaluator RoutingISA.CompactMachine DiagonalTallyCellReports VPVNP.BurstRAM
open scoped Classical BigOperators

variable {D C ns ne np n d blocks b h K s T w order : ℕ} {P Team : Type} [Fintype P]
    {bits : P → ℕ} (N : Network D P bits) (cell : N.Site → Fin C)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)
    (state : Site.Programs N) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (slot : LiveBit N cell ↪ Slot n d blocks (h*b)) (ports : Ports bits)
    (owner : Fin ns → ℕ) (reports : Fin C → List (List ℕ))
    (q : Routed (b:=b) (s:=s) owners)
local notation3 "size" => placedSize N state
variable (raw : (c : Fin C) → Fin (externalBase N cell c (placedSize N state)) → Bool)
    {layout : Fin T → ReportLayout} (ss : ∀ u,List (AssignedCell (layout u)))

/-- Identify every original finite cell with the actual received owned row
at its native team. The table and the bank include its guessed internal
wires, retained-site staging and addressed path supply. -/
structure OriginalRows where
  /-- Actual local report ordinal at the native owner. -/
  atRow : Fin C → Σ u : Fin T,Fin (ss u).length
  directory : ∀ c, ((ss (atRow c).1).get (atRow c).2).initial=
    FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) c.val (reports c)
  coreBank : ∀ c, ((ss (atRow c).1).get (atRow c).2).pre=
    bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
      (pathSupply N cell edgeID portID owners slot ports q c)
  unsigned : ∀ c,((ss (atRow c).1).get (atRow c).2).initial.SignFree

variable (image : OriginalRows N cell siteID edgeID portID state owners slot ports owner reports q raw ss)
    (ho : ∀ v,owner (siteID v)=(cell v).val) (hin : ∀ v,(state v).program.incoming=incoming N v)
    (schema : ∀ v,(state v).program.Schema) (locality : ∀ v,(state v).program.Local)
    (relative : ∀ v,(state v).program.RelativeBoxes)

local notation3 "guard" => GuardedCores N cell siteID edgeID portID state owners slot ports owner reports
local notation3 "dir" c => FinalCell.directory owner N (fun v => (cell v).val) siteID edgeID portID (fun v => (state v).program) (Fin.val c) (reports c)
local notation3 (prettyPrint := false) "before" c => bank N cell c size (privateWires N cell size c (raw c)) (privateStaging N cell size c (raw c))
  (pathSupply N cell edgeID portID owners slot ports q c)

include ho hin schema locality relative in
/-- Failure is preserved on every possible byte suffix at the actual ordinal. -/
theorem OriginalRows.absent_tail (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    ∀ tail,A.initial.guardedObservations (lookup (A.pre++tail))=none := by
  intro j A tail
  change ((ss (image.atRow c).1).get (image.atRow c).2).initial.guardedObservations
    (lookup (((ss (image.atRow c).1).get (image.atRow c).2).pre++tail))=none
  rw [image.directory c,image.coreBank c]
  exact (FinalCell.finite_guarded_tail N cell c siteID edgeID portID owner state (reports c) ho hin schema
    locality relative _ _ _ tail).trans bad

include ho hin schema locality relative in
/-- At a failed original cell no actual clocked validator can return, for
either sign and for any received report digits. -/
theorem OriginalRows.no_return (c : Fin C) (bad : (dir c).guardedObservations (lookup (before c))=none) :
    let j := image.atRow c
    let A := (ss j.1).get j.2
    0<w → A.initial.ProfileWidths →
    (∀ x : Fin A.report.tailWidth → Bool,FiniteDiagonal.CellTrace.Copied.FitsClock A.augmented w order A.privateWires
      (A.boundary++List.ofFn x)) →
    ∀ (r : ReportCell (layout j.1)), r.bits.length=A.report.tailWidth → ∀ ret,¬ A.Returns w order r ret := by
  intro j A hw profile clock r len ret
  exact A.no_return (image.unsigned c) (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c bad) hw profile clock r len ret

variable {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {Prefix : Fin T → Type}
    {pub : Fin T → RoutingISA.Arg → Word w} {mem : ∀ u,Prefix u → Memory w}
    {cells : ∀ u a,GeneratedCells gen order (pub u) (mem u a)} {pre : ∀ u, Prefix u}
    (J : JoinedCells pub mem cells pre) (z : J.Private)
    (r : NativeReports ss) (physical : J.ReportImage z ss r)

include image physical ho hin schema locality relative in
/-- Recover all original compact guards from the true positive product.
The supplied pin condition is checked by the native control visits before
the report-stage state exists. Failed original cells have zero local weight
on every proposed report, including otherwise valid subtotal headers. -/
theorem OriginalRows.guarded_of_nonzero (pins : Path.Pins N cell slot (rawPath N cell edgeID state owners q raw))
    (weight : J.privateWeight z ≠ 0) : guard q raw := by
  refine ⟨pins,?_⟩
  intro c
  let j := image.atRow c
  let A := (ss j.1).get j.2
  let row := (r j.1).val.get (Fin.cast (assignedRows_length (r j.1)).symm j.2)
  cases obs : (dir c).guardedObservations (lookup (before c)) with
  | some os => exact ⟨os,rfl⟩
  | none =>
    have zero : A.reportWeight row=0 := A.reportWeight_zero (image.unsigned c)
      (OriginalRows.absent_tail N cell siteID edgeID portID state owners slot ports owner reports q raw ss image ho hin schema locality relative c obs) row
    have nonzero := (Finset.prod_ne_zero_iff.mp weight) (physical.number ⟨j.1,j.2⟩) (Finset.mem_univ _)
    rw [physical.directory,physical.privateBits,physical.external,← List.append_assoc] at nonzero
    exact (nonzero zero).elim

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end
