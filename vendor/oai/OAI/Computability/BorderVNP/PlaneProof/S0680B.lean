module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0676
public import OAI.Computability.BorderVNP.PlaneProof.S0662
public import OAI.Computability.BorderVNP.PlaneProof.S0646
public import OAI.Computability.BorderVNP.PlaneProof.S0668B
public import OAI.Computability.BorderVNP.PlaneProof.S0663
public import OAI.Computability.BorderVNP.PlaneProof.S0676B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFrozenReportKTerm

/-! # Forming the frozen report certificate from its selected frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction RoutingISA.Evaluator.SignedPrep

private def instanceSlot (parameter : LocalDecl) : MetaM Name := do
  if !parameter.binderInfo.isInstImplicit then return parameter.userName
  unless parameter.type.isAppOf ``Fintype do
    throwError "unexpected instance parameter in the selected report"
  let type := parameter.type.appArg!
  return Name.str `fintypeFor (← type.fvarId!.getUserName).toString

private def reportParams (type : Expr) (head : Name) : MetaM (Expr × NameMap Expr) := do
  let some app ← whnfUntil type head | throwError "expected {head} in the selected report"
  let info ← getConstInfo head
  forallTelescope info.type fun ps _ => do
    let mut args : NameMap Expr := {}
    for p in ps, v in app.getAppArgs do
      args := args.insert (← instanceSlot (← p.fvarId!.getDecl)) v
    return (app,args)

private def reportArg (args : NameMap Expr) (key : Name) : MetaM Expr := do
  let some arg := args.find? key | throwError "missing {key} in the selected report"
  return arg

private partial def staticKWithInventory (provider index : TSyntax `term) : TermElabM Expr := do
  match provider with
  | `(($t)) => staticKWithInventory t index
  | `($fn $args*) => elabTerm (← `($fn $args* (I := $index))) none
  | _ => throwError "expected the frozen calibration and history application"

private def frozenKSpine (provider : TSyntax `term) (fixed word site frame : Expr) : TermElabM Expr := do
  let (_,fr) ← reportParams (← inferType frame) ``PreparationFrame
  forallBoundedTelescope (← inferType site) (some 2) fun inputs result => do
    unless inputs.size == 2 do throwError "expected an exterior and team for the selected site"
    let (_,atSite) ← reportParams result ``CandidateSite
    let mut args : NameMap Expr := {}
    for n in [`L,`pin,`pub,`mac,`reg,`mem] do
      args := args.insert n (← reportArg fr n)
    args := args.insert `broadcastHeader (← reportArg fr `header)
    for n in [`X,`pp,`lp,`group,`I,`sizes,Name.str `fintypeFor "I"] do
      args := args.insert n (← reportArg atSite n)
    for (target,source) in [(`representative,`owner),(`initialBase,`frame),(`receiving,`receivingBase),
        (`resides,`host),(`keyID,`key)] do
      args := args.insert target (← reportArg atSite source)
    let team := inputs[1]!
    for (target,source) in [(`pinSites,`pins),(`broadcastFrame,`f),(`guess,`guess)] do
      args := args.insert target (← mkLambdaFVars #[team] (← reportArg atSite source))
    args := args.insert `inputFields (← mkLambdaFVars inputs (← reportArg atSite `fields))
      |>.insert `fixed fixed |>.insert `raw word |>.insert `site site |>.insert `frame frame
    let index ← exprToSyntax (← reportArg atSite `I)
    let providerExpr ← staticKWithInventory provider index
    let op := ``SignedCalendarAt.frozenReportK
    let info ← getConstInfo op
    forallTelescope info.type fun binders _ => do
      let keys ← binders.mapM fun b => b.fvarId!.getUserName
      let some hist := keys.idxOf? `hist | throwError "expected a frozen-history parameter"
      let actual := providerExpr.getAppArgs
      unless actual.size > hist do throwError "supply the calibration, values and history"
      let static := actual.extract 0 (hist+1)
      let later ← (binders.extract (hist+1) keys.size).mapM fun b => do
        instanceSlot (← b.fvarId!.getDecl)
      unless later[0]? == some `X && later.back? == some `frame do
        throwError "expected the original site and frame of the frozen report: {later}"
      let fn := Lean.mkConst op [← getDecLevel (← reportArg atSite `I)]
      let applied ← later.mapM fun key => do
        let arg ← reportArg args key
        return arg
      return mkAppN (mkAppN fn static) applied

private def keepLookupParameters (s : Expr) (op : Name) : MetaM Expr := do
  let (head, args) ← reportParams (← inferType s) ``PreparationFrame.SelectedLookupSites
  let info ← getConstInfo op
  forallTelescope info.type fun binders _ => do
    let mut applied := #[]
    for p in binders do
      let key ← instanceSlot (← p.fvarId!.getDecl)
      if key == `chosen then return mkApp (mkAppN (Lean.mkConst op head.getAppFn.constLevels!) applied) s
      applied := applied.push (← reportArg args key)
    throwError "expected the chosen lookup argument"

/-- Use the return family and its preparation frame to specialize the frozen
certificate with the exact inventory and physical input functions. -/
elab "frozenReportKAtSite%" provider:term:max fixed:term:max word:term:max site:term:max frame:term:max : term => do
  frozenKSpine provider (← elabTerm fixed none) (← elabTerm word none)
    (← elabTerm site none) (← elabTerm frame none)

/-- Form the same certificate directly on the issued lookup, retaining the
enumerations with which its sites and preparation frame were selected. -/
elab "frozenReportKAtLookup%" provider:term:max fixed:term:max word:term:max lookup:term:max : term => do
  let s ← elabTerm lookup none
  let site ← keepLookupParameters s ``PreparationFrame.SelectedLookupSites.returnedSite
  let frame ← keepLookupParameters s ``PreparationFrame.SelectedLookupSites.installedFrame
  frozenKSpine provider (← elabTerm fixed none) (← elabTerm word none) site frame

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedPostAtGuess

/-! # The original published writer on the recovered local guess -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent}
variable {D : LengthDeclaration a.cube.n a.cube.header.d} {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    (F : PreparationFrame G wire a.cube D common col publicAt macroAt regsAt memAt)
    (origin : HeaderExterior wire common)

variable {F origin}

set_option maxHeartbeats 1500000 in
/-- Recover the original writer at its physical pin spelling, then identify that spelling
with the local guess of the returning joint preparation. -/
def WriterPostRequest.PublishedWriter.fromPublicationAtGuess (request : WriterPostRequest a nodes active agent)
    {g : Fin (nodes agent).start.guessWidth → Bool}
    (guessEq : g = (active agent).1)
    {fields : Pins.ProcessorFields (request.startup.operands request.team request.slot request.packet).layout}
    {geometry returned : Memory w} {x : Exterior teams r₀ link → Bool} {headerBits : List Bool}
    {pinReg : Bank w} {pinMem : Memory w}
    (headerEq : headerBits=request.fields.bits) (exteriorEq : x=ext)
    (stateEq : (pinReg,pinMem)=((nodes agent).pins g).val.2)
    (geometryEq : geometry=returned)
    (resident : BootResidence (F:=fields) request.startup request.team request.slot request.packet request.copy request.advice
      (pubs agent) mac headerBits
      (processorMemory (G.processorFields agent col x (args agent).ibase (args agent).hbase (args agent).starbase) w)
      (regs agent) g returned)
    {directoryLayout : Packing.Directory.Layout} (same : F.dataDir=directoryLayout)
    {dimension ports : ℕ} {Port : Type} [Fintype Port] {portWidth : Port → ℕ} {N : Network dimension Port portWidth}
    {cell : N.Site → Fin a.cube.cells} {edgeID : N.Edge ↪ Fin a.cube.cables} {portID : Port ↪ Fin ports}
    {original : Fin directoryLayout.entries → N.Site} {live : (Fin directoryLayout.teams × Fin directoryLayout.sites) ↪ Port}
    {registers : Bank w} {pinCost profileCost : ℕ}
    (published : PublishedPin a directoryLayout N cell edgeID portID original live request.startup request.team request.slot request.packet
      request.destination request.gap request.copy headerBits fields (pubs agent) mac g
      pinReg pinMem registers geometry pinCost profileCost)
    (epoch : Returns epochPlacement (pubs agent) mac pinReg pinMem)
    (directory : Returns Packing.Directory.ISA.program (pubs agent) mac epoch.val.2.1 epoch.val.2.2)
    {before after : Bank w} {finalMemory : Memory w} {events : List (TeamRAM.Event w)}
    (writer : WriterHistory a.cube.n (Tally.selectorWidth a.cube.n a.cube.K a.cube.h) (pubs agent) mac before directory.val.2.2
      events after finalMemory)
    (written : ReturnedWriters a.cube F.dataDir F.privatePlacement F.livePlacement F.cellOwner D F.group
      (G.pinLayout agent (F.inputBase agent) (F.columnBase agent) (F.referenceBase agent)) writer)
    (source : F.source origin agent=readings writer.sharedInput) : PublishedWriter F origin request := by
  subst g
  exact fromPublication request headerEq exteriorEq stateEq geometryEq resident same published
    epoch directory writer written source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedWriterPost

/-! # The charged post-call return on the physically acquired report -/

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

open TeamContraction VPVNP BurstRAM TeamContraction.ProcessorSlots BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator

variable {teams n w r₀ clocks pinBits link inner : ℕ} {Edge : Type} {G : Wiring teams r₀ clocks pinBits link inner n Edge}
    {col : Fin pinBits → Bool} {ext : Exterior teams r₀ link → Bool}
    {pubs : Fin (teams+1) → Arg → Word w} {regs : Fin (teams+1) → Bank w} {args : Fin (teams+1) → UnitAddresses}
    (a : SignedTaskArena.Layout)
    (nodes : (i : Fin (teams+1)) → BootedPinStart SparseExterior.driver G pubs regs args col ext i)
    (active : PinStart.JointPrefix a.id (fun i => (nodes i).start)) (agent : Fin (teams+1))

local notation3 (prettyPrint := false) "pub" => ((fun i => (nodes i).start) agent).pub
local notation3 (prettyPrint := false) "frame" => (((fun i => (nodes i).start) agent).pub 0).val
local notation3 (prettyPrint := false) "mac" => CompactMachine.install SparseExterior.driver n ((fun i => (nodes i).start) agent).routines
local notation3 (prettyPrint := false) "v" => PinStart.visits a.id (fun i => (nodes i).start) (active agent)
local notation3 (prettyPrint := false) "orig" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "buf" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "stages" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 orig).symm (v).arguments
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame frame (readings orig)

open RoutingISA.Transmission TeamContraction.ProcessorSlots TeamContraction.JointHeader
open PackedHistoryCircuit RoutingISA.CompactMachine Diagonal.Layout Routing DiagonalTallyPacketEmit TeamScales BorderVNP.Cube.Tally
set_option maxHeartbeats 3300000
set_option maxRecDepth 7500

variable {a nodes active agent} (request : WriterPostRequest a nodes active agent)
    {E I P A : Type} [Fintype P] [Fintype A] {J : ℕ}
    (d : EmittedReport a (fun i => (nodes i).start) agent (active agent) request.directory request.offsets
      request.control request.liveStart request.portCount E I P A request.wp request.wd request.privateSize J)
    {wire : WireLayout (teams+1) r₀ link} {common : List Bool}
    {publicAt : HeaderExterior wire common → Fin (teams+1) → Arg → Word w}
    {macroAt : HeaderExterior wire common → Fin (teams+1) → TeamOpcode.Macros w 8}
    {regsAt : HeaderExterior wire common → Fin (teams+1) → Bank w}
    {memAt : HeaderExterior wire common → Fin (teams+1) → Memory w}
    {F : PreparationFrame G wire a.cube d.declaration common col publicAt macroAt regsAt memAt}
    {origin : HeaderExterior wire common} {proto : DiagonalTallyPacketEmit.Frame} {amount : ℕ}
    {route : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s)
      (greedyOwner teams a.cube.b a.cube.s d.label d.recv d.incoming)}

set_option quotPrecheck false
local notation3 (prettyPrint := false) "scan" => a.controlRows agent.val frame request.offsets request.control request.liveStart request.portCount
local notation3 (prettyPrint := false) "baseRows" =>
  sourceCells d.layout d.home d.payload agent.val ((scan).owner (readings d.emission.output)) d.external d.supply d.privateWidth d.digits

set_option maxHeartbeats 2200000 in
/-- Charge the native argument and private calls on this exact emitted report.
The protected banks, output registers, source writer and final clocks all
refer to the same recovered prefix. -/
theorem WriterPostRequest.finishEmitted
    (owned : F.ReturnedOwnershipAt a origin ext proto amount route (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F origin request) :
    PinStart.ChargedPost a.id (fun i => (nodes i).start) request.budget a request.startup
      (6+3*request.gates+request.query) request.indexWidth (request.parameters+request.scalars) w
      ⌈publicWork (a.cube.n+1) request.alpha request.batch request.length (teams+1)⌉₊
      ⌈localWork (a.cube.n+1) request.logPower request.alpha request.exponent request.batch request.length (teams+1)⌉₊
      (cubeCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s
        (argumentWidth a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s))
      (TeamRowClock.physicalCoefficient a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s) active agent := by
  exact request.runAtOwner (label:=d.label) (recv:=d.recv) (incoming:=d.incoming) owned
    d.fit d.cells d.emission d.data d.patch d.row E I P inferInstance J d.layout d.home d.payload
    d.external d.supply d.privateWidth d.digits d.cursor d.seed d.issued window d.output_eq layout directory
    marked geometry controls source.fields source.geometry source.resident source.dimension source.portCount
    source.Port source.finite source.portWidth source.network source.cell source.edgeID source.portID source.originalSite
    source.nativePorts source.profileRegisters source.pinCost source.profileCost source.published source.epoch source.directory
    source.writerStart source.writerEnd source.finalMemory source.events source.writer source.written source.source

variable {decl₀ : LengthDeclaration a.cube.n a.cube.header.d}
    {labels : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {receiver : A → Fin a.cube.cells} {widths : A → ℕ}
    {F₀ : PreparationFrame G wire a.cube decl₀ common col publicAt macroAt regsAt memAt}
    {actualOwner : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (teams+1)}
    {route₀ : NativeAssignments.Routed (b:=a.cube.b) (s:=a.cube.s) actualOwner}

set_option maxHeartbeats 1800000 in
/-- Use the coordinates recorded by the native report to apply the writer and
ownership of the registered frame to the very same charged emission. -/
theorem WriterPostRequest.finishRegisteredEmission
    (coordinates : (d.declaration,d.label,d.recv,d.incoming)=(decl₀,labels,receiver,widths))
    (ownerEq : actualOwner=greedyOwner teams a.cube.b a.cube.s labels receiver widths)
    (owned : F₀.ReturnedOwnershipAt a origin ext proto amount route₀
      (PinStart.ownedVisits (ar:=a.cube) (fun i => (nodes i).start) active))
    (window : d.Window request.limit request.budget)
    (layout : d.layout=reportLayout a.before a.after frame request.control a.p.parameters a.p.siteWidth a.p.bodyCap a.cube.stop)
    (directory : F₀.dataDir=request.directory)
    (marked : ∀ x∈baseRows, ∀ y∈x.bundles, ∀ z∈y.positions, z.parameter<2^w ∧ z.place<w)
    (geometry : SparseGeometry a f request.offsets request.control)
    (controls : ∀ i : Fin 37, readings orig (request.control+i.val)=a.controls i.val)
    (source : WriterPostRequest.PublishedWriter F₀ origin request) : request.Charge := by
  obtain ⟨hd,h⟩ := Prod.mk.inj coordinates
  obtain ⟨hl,h⟩ := Prod.mk.inj h
  obtain ⟨hr,hw⟩ := Prod.mk.inj h
  subst actualOwner decl₀ labels receiver widths
  exact request.finishEmitted d owned window layout directory marked geometry controls source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedFundedGeometry

/-! # The native geometry of the actually returned and reported candidate -/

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
local notation3 (prettyPrint := false) "bodyAt(" u ")" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (bank u j)
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "key" => fun v : N.Site => (cell v).val
local notation3 (prettyPrint := false) "aux" => fun v : N.Site => Site.size (state v)
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label (fun u => report(u))
  host frozen (fun c => suppliedSize N key c) (fun c => guessedSize N key c+siteSize N key c aux)
local notation3 (prettyPrint := false) "prog(" u ")" => t.openInputs (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs
  (d.teams*d.sites) d.entries b host hdr
local notation3 (prettyPrint := false) "rows(" u ")" => t.controlRows (u).val (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites)

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}
    (counts : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool)
open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot counts U active}
/-- The native control and report returns of this very candidate provide
all ten fields and address ranges of the sparse compiler, once its original
source's registered geometry packet is read. -/
theorem ReturnedCandidateReports.issuedGeometryAtOwnPacket
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    {u : Fin (R+1)}
    (packet : ReportTaskImage t d.entries (d.teams*d.sites) (base(u)) (origin u) w (readings (site u).geometry)) :
    IssuedGeometry t u.val ((U u).pub 0).val (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) w
      (readings (site u).geometry)
      (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u))
        (OpenSuffix.hostImage (base(u)) (readings (visit u).owned.val.2.2)))
      (readings (visit u).controls.val.2.2) (readings (visit u).reports.val.2.2) := by
  have prepared := ReturnedCandidateReports.preparedOriginalRows N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active actual u
  exact ReturnedCandidateReports.issuedGeometryFromPacket N t cell recv size raw site origin state
    siteID edgeID portID F original live host hdr body factors bank slot counts U active u actual rfl rfl
    prepared.1.2 prepared.1.1 rfl rfl packet

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
