module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0641
public import OAI.Computability.BorderVNP.PlaneProof.S0622
public import OAI.Computability.BorderVNP.PlaneProof.S0601B
public import OAI.Computability.BorderVNP.PlaneProof.S0609B
public import OAI.Computability.BorderVNP.PlaneProof.S0643B
public import OAI.Computability.BorderVNP.PlaneProof.S0646
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarIssuedObservedAt

/-! # The observed header of every issued calendar field -/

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
    (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
    (limit burst : ℕ) (privateSize : TeamScales.width n (1/2) ≤ burst)

open Crossing Packing.Inherited Packing.BottomReports Cube.Physical Cube.Physical.NativeAssignments
open DiagonalTallyCellReports RoutingISA.CompactMachine
variable {D nativeGroups : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Hist → Network D P bits} {count : Hist → ℕ}
    (core : ∀ h, CoreDirectory (N h) axes nativeGroups (count h) box lanes selectors R)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}
    (roster : SourceRoster core d symbols) (taskBase : ℕ)

variable (routed : decoder.RosterRoutes limit burst privateSize core roster taskBase)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- At every exterior block the roster inverse observes the header of its own issued
field, including its original declaration and proposed subtotals. -/
def PreparedHistoryDecoder.ObservedAtRoutes : Prop :=
  ∀ (f : _) (cut : Block (R+1)),
    JointHeader.observed L (routedBareTuple routed f).1.val cut = (issuedHeader routed f).bits

/-- The original header observation on this native roster. -/
theorem PreparedHistoryDecoder.observedAtRoster :
    decoder.ObservedAtRoutes limit burst privateSize core roster taskBase routed :=
  fun f cut => routedBareTuple.observed routed f cut

end TeamContraction.ProcessorSlots.BootedPinStart

namespace Diagonal

open Lean Meta TeamContraction.ProcessorSlots

private def observationOnSelectedRoutes : MetaM Expr := do
  let .defnInfo declaration ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calibrated family of issuing routes"
  forallTelescope declaration.value fun parameters result => do
    let some roster ← whnfUntil result ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
      | throwError "expected the selected source roster"
    let routed := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let observation ← mkConstWithLevelParams ``BootedPinStart.PreparedHistoryDecoder.observedAtRoster
    mkLambdaFVars parameters (mkAppN observation (roster.getAppArgs.push routed))

local elab "selectedHeaderObservationType%" : term => do
  inferType (← observationOnSelectedRoutes)

/-- The header assertion on all original inputs of the calibrated routing family. -/
abbrev SignedCalendarAt.FrozenObservedHeaders : Prop := selectedHeaderObservationType%

/-- The selected exterior sees the issued header at every cut on every prepared field. -/
theorem SignedCalendarAt.issuedObservedAtOfCandidates : SignedCalendarAt.FrozenObservedHeaders := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← observationOnSelectedRoutes)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalOwnership

/-! # The observed native owner on the original signed tuple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots RoutingISA RoutingISA.Evaluator

private abbrev NamedArguments := Array (Name × Expr)

private def argument (args : NamedArguments) (name : Name) : MetaM Expr := do
  let some (_, value) := args.find? (fun p => p.1 == name)
    | throwError "missing source argument {name}"
  return value

private def atHead (type : Expr) (name : Name) : MetaM Expr := do
  let some result ← whnfUntil type name | throwError "expected the native source type {name}"
  return result

private def argumentsOf (application : Expr) : MetaM NamedArguments := do
  let some name := application.getAppFn.constName? | throwError "expected a native source declaration"
  let mut type := (← getConstInfo name).type
  let mut args := #[]
  for value in application.getAppArgs do
    let .forallE binder _ body _ := type | throwError "too many source arguments for {name}"
    args := args.push (binder, value)
    type := body
  return args

private def applyNamed (name : Name) (args : NamedArguments) : MetaM Expr := do
  let mut term ← mkConstWithLevelParams name
  let mut type := (← getConstInfo name).type
  while let .forallE binder _ body _ := type do
    term := mkApp term (← argument args binder)
    type := body
  return term

/-- The three routed inputs index a pin, a history, and a subtotal. The result
provides the types of a true route and the reports written on that route. -/
private def preparedFamilies (routes : Expr) : MetaM (Expr × Expr × Expr) := do
  forallBoundedTelescope routes (some 3) fun xs result => do
    unless xs.size == 3 do throwError "expected the pin, history, and subtotal of the source"
    let issued ← atHead result ``Equiv
    let fields ← atHead issued.getAppArgs[1]! ``Sigma
    let routes ← mkLambdaFVars #[xs[1]!] fields.getAppArgs[0]!
    let reports ← mkLambdaFVars #[xs[0]!, xs[1]!] fields.getAppArgs[1]!
    let whole := mkAppN (← mkConstWithLevelParams ``PreparedFields)
      #[← inferType xs[0]!, ← inferType xs[1]!, ← inferType xs[2]!, routes, reports]
    return (whole, routes, reports)

/-- Apply the original-return reindexing lemma to the same candidate receipt
and the two proved equalities for its original exterior and its actual scans. -/
private def originalOwnerTerm : MetaM Expr := do
  let .defnInfo shape ← getConstInfo ``SignedCalendarAt.FrozenIssuingRoutes
    | throwError "expected the calibrated route family"
  forallTelescope shape.value fun parameters selected => do
    let roster ← atHead selected ``BootedPinStart.PreparedHistoryDecoder.RosterRoutes
    let native := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuingRoutes) parameters
    let (whole, routes, reports) ← preparedFamilies roster
    let physical ← argumentsOf roster
    withLocalDeclD `f whole fun f => do
      let pin := mkProj ``Sigma 0 f
      let historyAndEntries := mkProj ``Sigma 1 f
      let history := mkProj ``Sigma 0 historyAndEntries
      let entries := mkProj ``Sigma 1 historyAndEntries
      let route := mkProj ``Sigma 0 entries
      let proposed := mkProj ``Sigma 1 entries
      let subtotal := mkProj ``Prod 0 proposed
      let rows := mkProj ``Prod 1 proposed
      let receipt := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedOwnershipAtOfCandidates)
        (parameters ++ #[pin, history, subtotal, route, rows])
      let observed ← argumentsOf (← atHead (← inferType receipt) ``PreparationFrame.ReturnedOwnershipAt)
      let arena := mkApp (mkConst ``SignedTaskArena.Layout.cube) (← argument observed `sa)
      let same ← applyNamed ``BootedPinStart.routedBareTuple_owner_observation
        (#[ (`gen, mkConst ``SparseExterior.driver), (`ar, arena), (`Route, routes), (`Report, reports),
            (`routed, native), (`f, f) ] ++ physical)
      let equations ← atHead (← inferType same) ``And
      let exterior ← atHead equations.getAppArgs[0]! ``Eq
      let scans ← atHead equations.getAppArgs[1]! ``Eq
      let proof ← applyNamed ``PreparationFrame.ReturnedOwnershipAt.onOriginal
        (#[ (`x, ← argument observed `exterior), (`y, exterior.getAppArgs[1]!),
            (`template, ← argument observed `template₀), (`before, ← argument observed `run),
            (`after, scans.getAppArgs[1]!), (`real, receipt), (`same, same) ] ++ observed)
      mkLambdaFVars (parameters.push f) proof

local elab "calendarOriginalOwnerType%" : term => do inferType (← originalOwnerTerm)

/-- The original full prepared tuple at each admitted route of the calibrated calendar. -/
abbrev SignedCalendarAt.FrozenOriginalOwnerStatement : Prop := calendarOriginalOwnerType%

/-- The returned writer has the original exterior and chronological owner scans
of the genuine all-team native prefix on this prepared field. -/
theorem SignedCalendarAt.frozenIssuedOwnershipAtOriginalOfCandidates :
    SignedCalendarAt.FrozenOriginalOwnerStatement := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← originalOwnerTerm)
    Lean.Elab.Tactic.replaceMainGoal []

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarRegisteredSiteOperator

/-! # Selecting the installed publication of an original issued field -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta TeamContraction TeamContraction.ProcessorSlots

/-- Read the next input type from a calibrated family of original fields or
their returned sites. -/
def SignedCalendarAt.nextIssuedInput (operator : Expr) : MetaM Expr := do
  let .forallE _ input _ _ ← whnf (← inferType operator)
    | throwError "expected a family on the original fields or their publication sites"
  return input

private def publicationArguments (siteType : Expr) : MetaM (Expr × Expr) := do
  let some site ← whnfUntil siteType ``PreparationFrame.SelectedLookupSites
    | throwError "expected the enrolled publication sites"
  let args := site.getAppArgs
  -- The preparation frame and its return predicate are the final site parameters.
  let frame := args[args.size-2]!
  unless frame.getAppFn.isConstOf ``AdmittedPinnedFrames.frame do
    throwError "expected the frame of the original admitted field"
  let params := frame.getAppArgs
  return (params[params.size-2]!, params.back!)

/-- Select the genuine returned site at an original field. The readback takes
the native pin, history and claim. The certificate takes the field and a site
on its enrolled frame. Both are specialized to the same calendar data. -/
def SignedCalendarAt.selectIssuedSite (readback certificate f : Expr) : MetaM Expr := do
  let (raw, granted) ← publicationArguments (← SignedCalendarAt.nextIssuedInput (mkApp certificate f))
  let records := mkProj ``Sigma 1 f
  let clauses := mkProj ``Sigma 1 records
  let checked := mkAppN readback #[mkProj ``Sigma 0 f, mkProj ``Sigma 0 records,
    mkProj ``Prod 0 (mkProj ``Sigma 1 clauses)]
  return mkApp2 (mkProj ``CheckedRouteReadback 1 checked) raw granted

/-- Apply an original-selection certificate to the arguments recorded by
`withCheckedRouteOperands`. The certificate takes the execution whose grid
appears in the route checks, followed by those same entries and checks. -/
def SignedCalendarAt.certifyOnCheckedCalendar (operation : Name) (inputs calibrated : Array Expr) :
    MetaM Expr := do
  let some executionIndex ← inputs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `oper)
    | throwError "expected the operative frozen calendar"
  let route ← getConstInfo ``SignedCalendarAt.FrozenRouteChecks
  let gridIndex ← forallTelescope route.type fun args _ => do
    let some i ← args.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `grid)
      | throwError "expected the frozen grid on this route"
    return i
  return mkAppN (← mkConstWithLevelParams operation) (calibrated.set! gridIndex inputs[executionIndex]!)

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedWindowTransport

/-! # The charged window on the very same relabelled emitter return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open Evaluator VPVNP.BurstRAM BorderVNP.Cube Physical

/-- The original public-directory return and assignment still certify the
window on the jointly relabelled emitter, seed, native launch and report data.
Both observations are retained on that report's emitted words. -/
theorem EmittedReport.reindex_issued_window
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win : d.Window X budget,
      win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧ ∃ win : (d.reindex layout q same).Window X budget,
      win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨z,assigned,ran,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,ran,next.val,next.property⟩

/-- Attach a registered window at the construction of the real report. The
declaration and three native packet arrays are those used in its issued data,
and the relabelled window refers to its very same emitted RAM. -/
theorem EmittedReport.reindex_issued_packet
    {teams n w X budget offsets ctl live ports wp wd B J : ℕ}
    {a b : SignedTaskArena.Layout} {U : Fin (teams+1) → PinStart SparseExterior.driver n w}
    {u : Fin (teams+1)} {p : (U u).Prefix a.id} {q : (U u).Prefix b.id} {dir : Packing.Directory.Layout}
    {E I P A Z : Type} [Fintype P] [Fintype A] (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    (layout : a=b) (same : HEq p q) {decl : LengthDeclaration a.cube.n a.cube.header.d}
    {label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d} {recv : A → Fin a.cube.cells} {incoming : A → ℕ}
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl,label,recv,incoming))
    (profile : Z → ℕ → ℕ) (observed : Z → (ℕ → ℕ) → Prop)
    (source : ∃ z assigned, observed z assigned ∧ ∃ win :
      PinStart.PublishedArgumentWindow a a.id U p decl label recv incoming X dir.description wp wd a.cube.teams a.p.parameters B
        (FragmentRows.Layout.fromFrame ((U u).pub 0).val (readings (PinStart.visits a.id U p).reports.val.2.2))
        (a.controlRows u.val ((U u).pub 0).val offsets ctl live ports) (readings d.emission.output) budget,
        win.profile=profile z ∧ win.assigned=assigned) :
    ∃ z assigned, observed z assigned ∧
      (∃ win : d.Window X budget, win.profile=profile z ∧ win.assigned=assigned) ∧
      ∃ win : (d.reindex layout q same).Window X budget, win.profile=profile z ∧ win.assigned=assigned := by
  obtain ⟨declAt,rest⟩ := Prod.mk.inj coordinates
  obtain ⟨labelAt,rest⟩ := Prod.mk.inj rest
  obtain ⟨recvAt,widthAt⟩ := Prod.mk.inj rest
  subst decl
  subst label
  subst recv
  subst incoming
  obtain ⟨z,assigned,runs,win,auth⟩ := source
  let next := d.reindexWith (fun _ _ report =>
    {payment : report.Window X budget // payment.profile=profile z ∧ payment.assigned=assigned})
    layout q same ⟨win,auth⟩
  exact ⟨z,assigned,runs,⟨win,auth⟩,next.val,next.property⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedGeometryOnPrefix

/-! # The returned candidate's control frame on the original joint prefix -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open scoped Classical

variable {D w R X : ℕ} {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (t : SignedTaskArena.Layout) (cell : N.Site → Fin t.cube.cells)
    (recv : A → Fin t.cube.cells) (size : A → ℕ) {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : Fin (R+1) → Bank w} {mem : Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout} {fields : (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {f : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {keyID : I ↪ ℕ} {sizes : I → ℕ}
    {owner : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap)
    (site : ∀ u, CandidateSite (X:=X) t.cube d pp lp raw owner
      (Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
        (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j)))
      group initialBase receiving (pins u) (fields u) (f u) (guess u) (pub u) (mac u) (reg u) (mem u)
      resides keyID sizes N cell recv size)
    (origin : Fin (R+1) → ℕ)
local notation3 (prettyPrint := false) "base(" u ")" => (pub u 0).val
local notation3 (prettyPrint := false) "tables(" u ")" => bases (origin u) t.cube.cables t.cube.cells d.entries
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d ((Nat.succ_pos 1).trans_le (site 0).input.alphabet)
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
variable {cb lb polyWord outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (F : Fields ns t.cube.cables np t.cube.cells cb lb polyWord σ) {x : Fin (R+1) → σ → Bool}
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) (bank : Fin (R+1) → Fin d.entries → ℕ → Bool)
    {b gap : ℕ} (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))
variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeAssignments GeometryAdvice Evaluator.ScheduleClock

set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w) (active : PinStart.JointPrefix t.id U)
    (u : Fin (R+1))

local notation3 (prettyPrint := false) "V" => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "mp" => (V).reports.val.2.2
local notation3 (prettyPrint := false) "core" => (U u).pub
local notation3 (prettyPrint := false) "code" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "sc" => FragmentRows.Layout.fromFrame (core 0).val (readings mp)
local notation3 (prettyPrint := false) "steps" => (argumentVisitsEquiv core code (V).reports.val.2.1 mp).symm (V).arguments
local notation3 (prettyPrint := false) "up" => receiving+7*d.candidates
local notation3 (prettyPrint := false) "dst" => Allocation.dest up (site u).profile.length (site u).gates (site u).outputs (site u).width
local notation3 (prettyPrint := false) "dataRows" => (d.directory pp lp).length


local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "nativeControl" => (V).controls.val.2.2
local notation3 (prettyPrint := false) "input" => OpenSuffix.hostImage (base(u)) (readings (V).owned.val.2.2)
local notation3 (prettyPrint := false) "sourceWords" => grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  host (bodyAt(u)) input
local notation3 (prettyPrint := false) "scan" => t.controlRows u.val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)
local notation3 (prettyPrint := false) "rows₀" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries) scan
  (report(u)) host (bodyAt(u)) sourceWords (counts u)
local notation3 (prettyPrint := false) "directories" => SignedTaskArena.GeometryDirectories.mk
  t.p.sorted t.p.padded t.p.stops t.p.bundlePayload t.p.bundleInverse

/-- The returned source supplies the typed geometry on this arbitrary physical
prefix, including its original report memory and unchanged private packet
body. Only the public frame address and original owned memory are identified. -/
theorem ReturnedCandidateReports.issuedGeometryOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (pubAt : (ep u 0).val=(core 0).val) (owned : out u=(V).owned.val.2.2)

    {banks : CellBanks.Layout} {cur : ReportCursor} {desc : ℕ}
    (alloc : ReportAllocation t.before t.after banks (report(u)) rows₀ cur)
    (seed : PreparedReportInput core nativeControl rows₀ cur desc)
    (startBank : banks.bankStart=t.cube.cellBank) (stride : banks.stride=t.cube.cellStride)
    {fresh fieldHeader gates words bitWidth column : ℕ}
    (dest : origin u=Allocation.dest fresh fieldHeader gates words bitWidth)
    (start : base(u)+112≤fresh) (cap : t.cube.cells≤t.p.report.cells)
    (whole : t.cube.cables*3+(Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries (d.teams*d.sites)+
      ((t.cube.cells+(d.entries+t.cube.cells))+(37+(column+2*t.p.padded)))) ≤ words)
    (top : t.cube.header.header=Allocation.stop fresh fieldHeader gates words bitWidth w)
    (sorted : t.p.sorted=ctl(u)+37+column)
    (markers : (directories).MarkerBounds t.cube.cells (readings (site u).geometry))
    (boot : readings (site u).geometry (base(u)+30)=w ∧ readings (site u).geometry (base(u)+14)=t.before.limit ∧
      readings (site u).geometry (base(u)+89)=(t.tasks 0 0 0 0).tasks) :
    IssuedGeometry t u.val (core 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry) sourceWords (readings nativeControl) (readings mp) := by
  have stage := actual.opened.2 u
  rw [pubAt,owned] at stage
  exact (site u).issued_report_geometry N t cell recv size raw u host (bodyAt(u)) (counts u)
    stage (actual.place u) (actual.low u) (actual.reserve u) (V).controls alloc seed (V).reports
    dest start cap whole top sorted markers startBank stride (actual.space u) boot

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
