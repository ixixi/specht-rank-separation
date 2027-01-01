module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0656
public import OAI.Computability.BorderVNP.PlaneProof.S0624
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0656B
public import OAI.Computability.BorderVNP.PlaneProof.S0605
public import OAI.Computability.BorderVNP.PlaneProof.S0587B
public import OAI.Computability.BorderVNP.PlaneProof.S0588B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalCandidateFamilyTerm

/-! # Recovering the selected route's candidate on its original native visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open RoutingISA.Evaluator TeamContraction

open Lean Meta Elab Term in
/-- Quantify the actual reported bank, digits and native visit at every original field. -/
elab (name := originalCandidateFamily) "originalCandidateFamily% " writers:term:max returnedSites:term:max
    admissions:term:max planner:term:max : term => do
  let native ← elabTerm writers none
  let lookup ← elabTerm returnedSites none
  let admitted ← elabTerm admissions none
  let task ← elabTerm planner none
  let .forallE _ fieldType _ _ ← whnf (← inferType native) |
    throwError "expected the native writer on each original calendar field"
  withLocalDeclD `f fieldType fun field => do
    let fields := mkProj ``Sigma 1 field
    let hist := mkProj ``Sigma 0 fields
    let entries := mkProj ``Sigma 1 fields
    let submitted := mkProj ``Subtype 0 (mkProj ``Sigma 0 entries)
    let claim := mkProj ``Prod 0 (mkProj ``Sigma 1 entries)
    let checked := mkApp3 lookup (mkProj ``Sigma 0 field) hist claim
    let honest := mkApp admitted hist
    let physical := mkProj ``And 0 (mkApp native field)
    let seen := mkProj ``And 0 physical
    let same := mkProj ``And 1 physical
    let t ← exprToSyntax task
    let route ← exprToSyntax submitted
    let raw ← elabTerm (← `(SignedPrep.routeBroadcast ($t).cube _ $route)) none
    synthesizeSyntheticMVarsNoPostponing
    let selected ← exprToSyntax (← instantiateMVars raw)
    let registered ← exprToSyntax checked
    let accepted ← exprToSyntax honest
    let witnessed ← exprToSyntax seen
    let attained ← exprToSyntax same
    let report ← elabTerm (← `(sourceCandidateAtVisit%
      (returnedReportOnRoute% $registered $selected $accepted $route) $witnessed $attained)) none
    let reportType ← inferType report
    let sameType ← inferType same
    let statement ← mkForallFVars #[field] (mkApp2 (mkConst ``And) reportType sameType)
    let both := mkAppN (mkConst ``And.intro) #[reportType,sameType,report,same]
    let certificate ← mkLambdaFVars #[field] both
    let propositions := mkSort .zero
    let identity := mkLambda `p .default propositions (.bvar 0)
    return mkAppN (mkConst ``PSigma.mk [.ofNat 1,.zero]) #[propositions,identity,statement,certificate]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStoredOriginalFieldFacts

/-! # Coordinates, layout and payload of an original funded report -/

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
open TeamContraction BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams + 1) → PinStart SparseExterior.driver n w} {u : Fin (teams + 1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

local notation "report" => EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J

/-- The original funding receipt supplies the report coordinates, its layout in the chart,
and the saved payload used to bound its marks. -/
theorem EmittedReport.payStoredOriginalFields
    (decl : LengthDeclaration a.cube.n a.cube.header.d)
    (label : Fin a.cube.cells → Label (a.cube.n + 1) a.cube.header.d) (recv : A → Fin a.cube.cells)
    (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells) (layout chart : ReportLayout) (payload : Fin J → ReportBundle)
    (coordinates marks : report → Prop)
    (paysCoordinates : ∀ d : report, d.declaration = decl → d.label = label →
      d.recv = recv → d.incoming = incoming → coordinates d)
    (paysMarks : ∀ d : report, d.payload = payload → marks d)
    (atChart : layout = chart)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells = (fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows + 1))
    (original : {d : report // d.FundedFacts emission decl label recv incoming home layout payload
      seed native owner index want directory})
    : coordinates original.val ∧ original.val.layout = chart ∧ marks original.val := by
  obtain ⟨hDecl, hLabel, hRecv, hIncoming, _, _, hLayout, hPayload, _⟩ := original.property
  exact ⟨paysCoordinates original.val hDecl hLabel hRecv hIncoming,
    hLayout.trans atChart, paysMarks original.val hPayload⟩

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStoredOriginalSourceOperands

/-! # Recovering the operands of a report collected at its original site -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term RoutingISA.FragmentRows

private def originalFields (head : Name) (applied : Expr) : MetaM (NameMap Expr) := do
  let mut signature := (←getConstInfo head).type
  let mut fields : NameMap Expr := {}
  for v in applied.getAppArgs do
    let .forallE key _ rest _ := signature | throwError "unexpected original report metadata"
    fields := fields.insert key v
    signature := rest
  return fields

/-- Read the genuine original report's schema, emission, ownership and directory
from its funded subtype. The bank is the stored argument of its retained bundle.
The extra return value is the port enumeration stored on this same report. -/
def SignedCalendarAt.storedOriginalInputs (receipt : Expr) : MetaM (NameMap Expr × Expr) := do
  let d := mkProj ``Subtype 0 receipt
  let some model ← whnfUntil (←inferType d) ``EmittedReport | throwError "expected the emitted original report"
  let some native ← whnfUntil (←inferType (mkProj ``Subtype 1 receipt)) ``EmittedReport.FundedFacts |
    throwError "expected all saved facts of the same original report"
  let mut fields ← originalFields ``EmittedReport.FundedFacts native
  let schema ← originalFields ``EmittedReport model
  for key in [`E,`I,`P] do
    let some value := schema.find? key | throwError "missing original schema {key}"
    fields := fields.insert key value
  let some payload := fields.find? `payload | throwError "missing saved payload"
  let some retained ← whnfUntil payload ``Packing.DeckGrid.WiredWitness.retainedBundle |
    throwError "expected this history's retained report bundle"
  fields := fields.insert `bank retained.getAppArgs.back!
  let mut signature := (←getConstInfo ``EmittedReport).type
  for v in model.getAppArgs do
    let .forallE _ _ rest info := signature | throwError "unknown original report schema"
    if info.isInstImplicit then return (fields,v)
    signature := rest
  throwError "missing original port enumeration"

/-- Apply a field-and-team operation to a single received funded report. All
the intermediate arguments are read from that same report's type. -/
def SignedCalendarAt.payStoredOriginalReport (point receipt : Expr) : MetaM Expr := do
  let (native,port) ← storedOriginalInputs receipt
  let mut value := point
  let mut type ← inferType point
  for _ in [:45] do
    let .forallE name domain body info ← whnf type | throwError "expected the received original report"
    let key := name.eraseMacroScopes
    if key == `original then return mkApp value receipt
    let supplied := if info.isInstImplicit then some port else native.find? key
    let some x := supplied
      | if (←whnfUntil domain ``Subtype).isSome then return mkApp value receipt
        else throwError "the genuine original report has no {name} operand"
    value := mkApp value x
    type := body.instantiate1 x
  throwError "the stored original report is missing"

private def restoreOriginalSchema (point : Expr) : MetaM Expr := do
  let .forallE first _ _ _ ← whnf (←inferType point) | throwError "expected a report-paying operation"
  if first.eraseMacroScopes == `E then return point
  let applied ← if point.isFVar then pure ((←point.fvarId!.getDecl).value?.getD point) else pure point
  let args := applied.getAppArgs
  for n in [1:5] do
    if n ≤ args.size && (args.extract (args.size-n) args.size).all (fun x => x.getAppFn.isMVar) then
      let original := mkAppN applied.getAppFn (args.extract 0 (args.size - n))
      let .forallE key _ _ _ ← whnf (←inferType original) | continue
      if key.eraseMacroScopes == `E then return original
  throwError "expected the paying operation before its original report schema"

/-- Pay for the original case using the single received source at that field and team. -/
elab "payStoredOriginalReport% " point:term:max receipt:term:max : term => do
  let p ← if point.raw.isIdent then
    match (←getLCtx).findFromUserName? point.raw.getId with
    | some decl => pure decl.toExpr
    | none => elabTerm point none
  else elabTerm point none
  let original ← elabTerm receipt none
  SignedCalendarAt.payStoredOriginalReport (←restoreOriginalSchema p) original

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarOriginalReportObservation

/-! # The original report cut on the admitted calendar route

The checked calendar routing map fixes the history, private source and table
indices. We instantiate the admitted-frame cut with that map's literal
arguments. In particular each recovered report and each row-range check comes
from the same routed input. Keeping the shared arguments also avoids expanding
the entire frozen decoder at each application of the observer.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term
open TeamContraction TeamContraction.ProcessorSlots PackedHistoryCircuit.Normalized.SelectedSchedule.SeedPlan

/-- Pair each argument of the admitted route with its original binder. The
route is applied to two extra arguments, its selected frames and row checks. -/
private def actualArgs (c : Expr) : MetaM (Array (Name × Expr)) := do
  let some n := c.getAppFn.constName? | throwError "expected a calibration declaration"
  let mut t := (← getConstInfo n).type
  let mut xs := #[]
  for x in c.getAppArgs do
    if !t.isForall then break
    xs := xs.push (t.bindingName!,x)
    t := t.bindingBody!.instantiate1 x
  return xs

private def param (args : Array (Name × Expr)) (key : Name) : MetaM Expr := do
  let some a := args.toList.lookup key | throwError "missing {key}"
  return a

private def calApp (p : Expr) (n : Name) : MetaM Expr := do
  let some a ← whnfUntil p n | throwError "expected {n}"
  return a

private def cutoff (args : Array (Name × Expr)) (key : Name) : MetaM (Array Expr) := do
  let some ix := args.findIdx? (fun a => a.1 == key) | throwError "missing endpoint {key}"
  return (args.extract 0 (ix+1)).map Prod.snd

/-- Both the startup frame and the physical output origin are constant on
the physical team index. -/
private def constantBody (fn : Expr) : MetaM Expr := do
  lambdaTelescope (← instantiateMVars fn) fun _ body => pure body

/-- Recover the numerical model from the existing admitted implementation.
The final input binders of the calendar route are the raw pin, history and
subtotal. The observed theorem also takes the route, proposal and team. -/
private def buildFrozenCut : TermElabM Expr := do
  let route ← mkConstWithLevelParams ``SignedCalendarAt.frozenRoutedInputs
  forallTelescope (← inferType route) fun xs _ => do
    let calWidth ← xs.findIdxM? (fun x => return (← x.fvarId!.getDecl).userName == `values)
    let some ix := calWidth | throwError "missing matrices"
    let external := xs.extract (xs.size-3) xs.size
    let original := xs.extract 0 (xs.size-3)
    let cargs := xs.extract 0 ix
    let applied ← calApp (mkAppN route xs) ``signedAdmittedRouting
    let args ← actualArgs applied
    let point := applied.getAppArgs
    -- These are the actual arguments of the returned admitted preparation.
    let frames := point[point.size-2]!
    let passed := point.back!
    let fArgs ← actualArgs (← calApp (← inferType frames) ``AdmittedPinnedFrames)
    let align := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites_frames) cargs
    let frameBase ← constantBody (← inferType align).getAppArgs.back!
    let outputBase ← constantBody (← param args `origin)
    let get := param args
    let lam := mkLambdaFVars external
    let decoder := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenIssuedHistoryDecoder)
      ((xs.extract 0 (ix+1)).push (← get `readerPin))
    let sites := mkAppN (← mkConstWithLevelParams ``SignedCalendarAt.frozenSites) cargs
    let limit ← mkAppM ``Fin.val #[← mkAppM ``SiteData.limit #[sites]]
    let burst ← mkAppM ``Fin.val #[← mkAppM ``SiteData.burst #[sites]]
    let room := mkApp (mkConst ``Nat.le_refl) burst
    -- The honest broadcast lemma takes the history just after its lower
    -- bound hypothesis. All remaining static arguments agree with the route.
    let mut hs := (← cutoff args `hp).push external[1]!
    let bound ← cutoff args `profileBits
    let hp ← cutoff args `hp
    hs := hs ++ bound.extract hp.size bound.size
    let honest := mkAppN (← mkConstWithLevelParams ``signedBroadcastAllowed_honest) (hs.push (← get `admitted))
    let mid ← #[`clockWidth,`tallyWidth,`pub,`reg,`args,`readerPin,`layout,`fixed,`hw,`agreeWidth,`base,`hdr,`room,`enc,`B₀].mapM (fun k => liftM (get k))
    -- Reuse the actual frames and their survived checks at every original
    -- pin, decoded history and subtotal before supplying the measured clock.
    let inputs := bound ++ #[frameBase,outputBase,← get `frame] ++ mid ++
      #[← lam (← param fArgs `allowed),← lam (← get `template),← lam (← get `entries),
        ← lam frames,← lam passed,← lam honest,decoder,limit,burst,room]
    let partialRead := mkAppN (← mkConstWithLevelParams ``signedAdmittedCutAtOriginalFrame) inputs
    forallBoundedTelescope (← inferType partialRead) (some 1) fun next _ => do
      let reader := mkAppN partialRead (next.push align)
      forallTelescope (← inferType reader) fun point' _ => do
        let read := mkAppN reader point'
        let ty ← inferType read
        let down := mkApp2 (mkConst ``PLift.down [Level.zero]) ty.getAppArgs.back! read
        mkLambdaFVars (original ++ next ++ point') down

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let proof ← buildFrozenCut
  let type ← inferType proof
  -- Give the complete quantified statement a name. This keeps the theorem
  -- signature small while its proposition unfolds to the original cut.
  let claim := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.OriginalReportObservation
  addDecl (.defnDecl {
    name := claim
    levelParams := []
    type := mkSort .zero
    value := type
    hints := .abbrev
    safety := .safe })
  addDocStringCore claim "The original admitted route has a physical scanner cut at every calendar input, private report, subtotal and team."
  let n := `OAI.Computability.BorderVNP.Diagonal.SignedCalendarAt.frozenOriginalReportObservation
  addDecl (.thmDecl { name:=n, levelParams:=[], type:=mkConst claim, value:=proof })
  addDocStringCore n "The original team report scanner has a physical cursor, descriptor, and argument cut for each admitted calendar route and proposed source assignment."

end Diagonal

end BorderVNP
end Computability
end OAI

end
