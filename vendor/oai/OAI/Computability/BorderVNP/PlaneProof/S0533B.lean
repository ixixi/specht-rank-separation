module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0523
public import Lean.Elab.Term
public import OAI.Computability.BorderVNP.PlaneProof.S0526B
public import OAI.Computability.BorderVNP.PlaneProof.S0521
public meta import OAI.Computability.BorderVNP.PlaneProof.S0527B
public import OAI.Computability.BorderVNP.PlaneProof.S0355
public import OAI.Computability.BorderVNP.PlaneProof.S0463B
public import OAI.Computability.BorderVNP.PlaneProof.S0285
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalReportSpine

/-! # Original calendar operands from a measured route

The route checker and the physical readback take the same calendar arguments.
The registrar also records the actual word entries and the checker for those
entries. These term elaborators reuse those recorded arguments when applying
the corresponding operation to a particular original report. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

private partial def recordedApplication (expression : Expr) : MetaM Expr := do
  let term := (← instantiateMVars expression).consumeMData.headBeta
  match term.getAppFn with
  | .const .. => return term
  | .fvar id =>
    let some value := (← id.getDecl).value? | throwError "expected a recorded calendar application"
    recordedApplication (mkAppN value term.getAppArgs)
  | _ => throwError "expected a recorded calendar operation"

private def argumentsThrough (application : Expr) (last : Name) : MetaM (Array Expr) := do
  let mut type := (← getConstInfo application.getAppFn.constName!).type
  let mut args := #[]
  for x in application.getAppArgs do
    unless type.isForall do break
    args := args.push x
    if type.bindingName! == last then return args
    type := type.bindingBody!
  throwError "no recorded calendar parameter {last} in {application.getAppFn.constName?}"

private def calendarOperation (source : Syntax) (last : Option Name) (operation : Syntax)
    (tail : Array (TSyntax `term)) : TermElabM Expr := do
  let recorded ← recordedApplication (← elabTerm source none)
  let args ← match last with
    | none => pure recorded.getAppArgs
    | some binder => argumentsThrough recorded binder
  let op ← realizeGlobalConstNoOverloadWithInfo operation
  let levels := recorded.getAppFn.constLevels!
  unless (← getConstInfo op).levelParams.length == levels.length do
    throwError "the calendar and its source operation have different universe parameters"
  let rest ← tail.mapM fun x => elabTerm x none
  return mkAppN (mkConst op levels) (args ++ rest)

/-- Apply the readback to the actual checker's calendar, pin, history, and subtotal. -/
elab "originalCheckedReadback% " source:term:max " using " op:ident " at " "[" xs:term,* "]" : term =>
  calendarOperation source none op xs.getElems

/-- Apply a source operation with the calendar operands through the named
parameter, followed by the supplied original field and team coordinates. -/
elab "originalCalibratedOperation% " source:term:max " through " last:ident
    " using " op:ident " at " "[" xs:term,* "]" : term =>
  calendarOperation source (some last.getId) op xs.getElems

private def originalArgument (application : Expr) (name : Name) : MetaM Expr := do
  let args ← argumentsThrough application name
  return args.back!

/-- Form the declaration for a pinned original route at the very arena of
this readback's selected sites. The route itself records its owner map and
team index, so these need no new inference from the ambient calendar. -/
elab "originalCheckedDeclaration% " family:term:max " at " pinned:term:max : term => do
  let sites ← elabTerm family none
  let .forallE _ declared _ _ ← whnf (← inferType sites)
    | throwError "expected the original readback's selected sites"
  let some field ← whnfUntil declared ``RoutingISA.Evaluator.SignedPrep.CheckedBroadcast
    | throwError "expected the original checked broadcast arena"
  let arena := field.getAppArgs.back!
  let route := mkProj ``Subtype 0 (← elabTerm pinned none)
  let some original ← whnfUntil (← inferType route) ``Cube.Physical.NativeAssignments.Routed
    | throwError "expected a pinned native route"
  let owners ← originalArgument original `owners
  let team ← originalArgument original `Team
  let some teams ← whnfUntil team ``Fin | throwError "expected the finite team index of an original route"
  let count := mkApp (mkConst ``Nat.pred) teams.getAppArgs.back!
  return mkAppN (← mkConstWithLevelParams ``RoutingISA.Evaluator.SignedPrep.routeBroadcast) #[count,arena,owners,route]

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedReportSplice

/-! # The native builder's ordered sidecar on every sampled report path -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0471 (bundleCursor_tape)

private theorem taped_take_cursor {l : ReportLayout} (tape : ℕ → Bool) (cs : List (ReportCell l))
    (p i : ℕ) (q : ReportCursor) :
    ((tapeCells tape p cs).take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  induction cs generalizing p i q with
  | nil => rfl
  | cons c cs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have after : (c.withTape tape p).after q=c.after q := bundleCursor_tape ..
      simp only [tapeCells,List.take_succ_cons,List.foldl_cons,after,ih]

/-- Arbitrary report guesses keep the actual cumulative cursor at each
visited ordinal, even for an empty bundle list. -/
theorem ReportAssignments.take_cursor {l : ReportLayout} {cs : List (ReportCell l)}
    (rows : ReportAssignments cs) (i : ℕ) (q : ReportCursor) :
    (rows.val.take i).foldl (fun a c => c.after a) q=(cs.take i).foldl (fun a c => c.after a) q := by
  let tape := (reportAssignmentEquiv cs).symm rows
  have same : cellsOfTape cs tape=rows.val := congrArg Subtype.val ((reportAssignmentEquiv cs).apply_symm_apply rows)
  rw [←same]
  exact taped_take_cursor _ cs 0 i q

end DiagonalTallyCellReports

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM DiagonalTallyCellReports DiagonalTallyAllocation CellSparse Packet

variable {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s : Bank w} {m : Memory w} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout}
    {cs : List (ReportCell rl)} {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks)
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm r
local notation3 (prettyPrint := false) "row" => (chosen).val[i.val]'(i.isLt.trans_eq (chosen).length.symm)
local notation3 (prettyPrint := false) "cursor" => ((chosen).val.take i.val).foldl (fun a c => c.after a) q

include alloc image low control high in
/-- Decode the live builder memory at the supplement and counter pointers
of this very sampled row. Both cursor and record order refer to the
actual return before fragment emission and compact task production. -/
theorem returned_binding_rows_at_builder :
    readBindingRows (readings next) (rl.supplement+(row).number*rl.supplementStride) (rl.counters+2*(row).number) =
      bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number,(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.readBindingRows

include alloc image low control high in
/-- The native typed packet appends the exact binding sequence at this
physical ordinal. This identifies every successful merged source, including
before any report guard has been tested. -/
theorem returned_typed_binding_rows {Site : Type} (o : CellPacket.Supplement.Batch.Owned Site)
    {taskBase ctlBase : ℕ} (parsed : MergeFields o taskBase ctlBase i.val next)
    (counters : o.layout.counters=rl.counters+2*(row).number)
    (supplement : o.layout.supplement=rl.supplement+(row).number*rl.supplementStride) :
    o.extra=bindingRows (row).bundles ((row).localStart cursor) := by
  have saved := supplement_at_builder alloc seed r i e b next image low control high
  have number := congrArg ReportCell.number ((chosen).row_eq i)
  change (row).number=cs[i.val].number at number
  rw [number] at counters supplement
  rw [(chosen).take_cursor i.val q,assigned_bindingRows (chosen) i]
  exact saved.mergeRows parsed counters supplement

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPretypedFundedInputs

/-! Elaborate original packet data that already has a type before passing it
to the ordinary funded input compiler. The compiled program and its implicit
indices still come from the original native operand implementation. -/

namespace OAI
namespace Computability
namespace BorderVNP

open Lean Meta Elab Term

namespace Diagonal.FundedNativeInputs

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0527B (fromEvidence fill)

private def physicalInputs :=
  #[`repNet,`routingImage,`limit,`image,`rows,`scheduled,`observed₀,`writer,`keep]

/-- These expressions name existing data. Dependent introductions and holes
still need the original elaborator's expected type. -/
private partial def hasIndependentType (term : Syntax) : TermElabM Bool := do
  if term.isOfKind ``Lean.Parser.Term.paren then return ← hasIndependentType term[1]
  if term.isOfKind ``Lean.Parser.Term.proj then return ← hasIndependentType term[0]
  if term.isIdent then
    let name := term.getId
    let ctx ← getLCtx
    return (ctx.findFromUserName? name).isSome || (ctx.findFromUserName? name.getRoot).isSome
  if term.isOfKind ``Lean.Parser.Term.app then
    let fn := term[0]
    let name := fn.getId.eraseMacroScopes
    if fn.isIdent && #[`readings,`RoutingISA.readings,``RoutingISA.readings].contains name &&
        term[1].getArgs.size == 1 then
      return ← hasIndependentType term[1][0]
    return false
  return #["issuedNetworkField%","capturedReportWidth%","issuedOpenBits%","issuedOpenHeader%"].contains
    term[0].getAtomVal

/-- Store the written positional arguments under their original parameter names.
Only the explicit parameters consumed by the original call appear here. -/
private def namePositions (head : Expr) («given» : NameMap Syntax) (positions : Array Syntax) :
    TermElabM (NameMap Syntax) := do
  forallTelescopeReducing (← inferType head) fun binders _ => do
    let mut named := «given»
    let mut index := 0
    let mut seen : NameSet := {}
    for b in binders do
      let decl ← b.fvarId!.getDecl
      let key := decl.userName
      if named.contains key && seen.contains key then throwError "ambiguous physical parameter {key}"
      seen := seen.insert key
      if decl.binderInfo.isExplicit && !named.contains key then
        let some term := positions[index]? | throwError "missing original positional operand {key}"
        named := named.insert key term
        index := index+1
    unless index == positions.size do throwError "unused positional operands for original source"
    return named

/-- Return the original nine data terms and every additional typed field which
can be obtained directly from the written expression. -/
private def recordedInputs (named : NameMap Syntax) : TermElabM (NameMap Expr) := do
  let mut typed := {}
  for key in physicalInputs do
    let some term := named.find? key | throwError "missing the original {key}"
    typed := typed.insert key (← elabTerm term none)
  for (key,term) in named.toList do
    if !typed.contains key && (← hasIndependentType term) then
      let state ← saveState
      try
        let value ← withoutErrToSorry <| elabTerm term none
        synthesizeSyntheticMVarsNoPostponing
        let value ← instantiateMVars value
        if value.hasMVar || value.hasSorry then state.restore
        else typed := typed.insert key value
      catch _ => state.restore
  return typed

/-- Assemble the original native reader using its recorded operand types.
Explicitly dependent terms are elaborated at the reader's expected types. -/
elab "originalFundedTypedInputs% " call:term:max : term => do
  let mut app := call.raw
  while app.isOfKind ``Lean.Parser.Term.paren do app := app[1]
  unless app.isOfKind ``Lean.Parser.Term.app do throwErrorAt call "expected an original funded reader application"
  let head ← elabTerm app[0] none
  let mut named : NameMap Syntax := {}
  let mut pos := #[]
  for term in app[1].getArgs do
    if term.isOfKind ``Lean.Parser.Term.namedArgument then
      let key := term[1].getId.eraseMacroScopes
      if named.contains key then throwErrorAt term "repeated funded reader input {key}"
      named := named.insert key term[3]
    else pos := pos.push term
  named ← namePositions head named pos
  let typed ← recordedInputs named
  let hidden ← fromEvidence typed
  fill head (← inferType head) named typed [] hidden

end Diagonal.FundedNativeInputs

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalFragmentPlacements

/-! # Canonical private and live entries at a returned fragment bank -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing RoutingISA Directory CellAddresses CellAddressCircuit CellAddressPhysical
open Diagonal.ExternalSew

variable {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ)
local notation3 (prettyPrint := false) "priv" => privatePair N cell edge port dir old live gap

/-- Once the report's supplied column has been read, every canonical original cell box
starts past it. The stronger displacement includes every bit of its reserved report gap. -/
theorem private_after_returned_supply (out : ℕ → ℕ) (base : ℕ)
    (counts : ∀ c : Fin C, out (base+c.val)=suppliedSize N cell c) (j : Fin dir.entries) :
    out (base+(priv j.val).1)+gap ≤ (priv j.val).2 := by
  have hk := keyPair N cell edge port dir old live gap (.inl j)
  have owner : (priv j.val).1=(cell (old j)).val := congrArg Prod.fst hk
  have slot : (priv j.val).2=(destination N cell edge port dir old live gap (.inl j)).2 := congrArg Prod.snd hk
  rw [owner,counts,slot]
  exact (private_description_interval N cell edge port dir old live gap j).1

end Packing.RoutingOutputs.NativeDemands

namespace Diagonal.ExternalSew

open Crossing Packing Packing.RoutingOutputs Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical
open Packing.Directory Packing.Directory.PrivateBank
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0168 (reserve_val)

variable {D C ne np R V g r w link J desc : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edge : N.Edge ↪ Fin ne) (port : FreeBlock R V ↪ Fin np) (old : Fin J ↪ N.Site) (gap : ℕ)
local notation3 (prettyPrint := false) "dir" => freeDirectory R r w link V g J desc
local notation3 (prettyPrint := false) "live" => Function.Embedding.refl (FreeBlock R V)

/-- The canonical signed directory locates every free block by its supplied-port slab
even if its cell has emitted no positive private description. -/
theorem live_pair_slots :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  intro a
  refine (NativeDemands.keyPair N cell edge port dir old live gap (.inr a)).trans ?_
  apply Prod.ext
  · rfl
  change DataSlabs.base
    (Sum.elim (Sum.elim (fun z : SuppliedWord N cell => z.1) id) (cell ∘ old))
    (numbered (reserveID (C:=C) (suppliedID N cell edge port)))
    (Sum.elim (Sum.elim (supplyWidth N cell) (fun _ : Fin C => gap)) (fun _ : Fin J => desc))
    (.inl (.inl (suppliedPort N cell a)))=_
  rw [base_supplied,reserve_val,base_supplied]
  exact dataSlabs_base N cell edge port _ (.inr ⟨a,rfl⟩)

/-- The signed live directory uses the actual supplied row and offset of every
free block, as measured by the original returned geometry. -/
theorem canonical_live_placement {ns levels k b rw : ℕ} {σ : Type} [Fintype σ] (aux : N.Site → ℕ)
    (site : N.Site ↪ Fin ns) (F : Fields ns ne np C levels k b σ) (x : σ → Bool)
    (net : Represents N cell aux site edge port F x) (ids : ∀ c,(F.cells c).val=c.val)
    (wireFit : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c<2^b)
    (frame origin : ℕ) (before after : ℕ → ℕ)
    (img : Image F (site ∘ old) (port ∘ finProdFinEquiv.symm) x origin before)
    (run : (privateLayout frame origin ne C J desc gap).Image before J after)
    (room : (privateLayout frame origin ne C J desc gap).Fits rw before) :
    LivePlacement N cell edge port (NativeDemands.livePair N cell edge port dir old live gap) := by
  have keys := NativeDemands.returned_key_placements N cell edge port dir old live gap (fun _ => rfl)
    aux site F x net ids wireFit frame origin before after img run room
  have actual := live_placement_of_image N cell edge port aux site F net ids wireFit old frame origin desc gap before after img run
  exact fun a => (keys (.inr a)).trans (actual a)

end Diagonal.ExternalSew

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedNativePlacementCast

/-! # Placements and writers at equal finite cable rectangles -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing

/-- Reindexing the numbered cables along their size equality preserves both
complete native placement functions. -/
theorem placements_beforeCableCast {D C ne np : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site) (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) {cables : ℕ} (same : ne = cables) (atCable : N.Edge ↪ Fin cables)
    (retained : HEq atCable edge) :
    privatePair N cell atCable port dir old live gap = privatePair N cell edge port dir old live gap ∧
    livePair N cell atCable port dir old live gap = livePair N cell edge port dir old live gap := by
  subst cables
  cases eq_of_heq retained
  exact ⟨rfl,rfl⟩

end Packing.RoutingOutputs.NativeDemands

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM
/-- The same physical writer on two equal private/live placement functions. -/
def SlottedWriter.atEqualPlacements {w : ℕ} {ar : CubeArena.Layout} {D : Packing.Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub : Arg → Word w} {mem : Memory w}
    {base : ℕ} {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter ar D pp lp pins pub mem base cell id width)
    (pp' lp' : ℕ → ℕ × ℕ) (same : pp=pp' ∧ lp=lp') :
    SlottedWriter ar D pp' lp' pins pub mem base cell id width := by
  rcases same with ⟨rfl,rfl⟩
  exact writer

end RoutingISA.Evaluator

namespace Diagonal
open Lean Meta RoutingISA.Evaluator ExternalSew.Fragments Packing.RoutingOutputs

private def nativeWriterType (type : Expr) : MetaM Expr := do
  let some writer ← whnfUntil type ``SlottedWriter | throwError "expected a native slotted writer"
  return writer

private def nativeArgument (app : Expr) (key : Name) : MetaM Expr := do
  let mut t := (← getConstInfo app.getAppFn.constName!).type
  for v in app.getAppArgs do
    if t.bindingName! == key then return v
    t := t.bindingBody!
  throwError "missing native argument {key}"

/-- Recover equality of the two physical placement functions from the original
observed cable count and the returned writer's literal edge-index cast. -/
def fundedPlacementFunctionEquality (observed donorType requiredType : Expr) : MetaM Expr := do
  let actual ← nativeWriterType donorType
  let wanted ← nativeWriterType requiredType
  let some src ← whnfUntil (← nativeArgument actual `pp) ``NativeDemands.privatePair | throwError "expected returned placements"
  let some dst ← whnfUntil (← nativeArgument wanted `pp) ``NativeDemands.privatePair | throwError "expected funded placements"
  let some came ← whnfUntil (← inferType observed) ``CableRows | throwError "expected the recorded cable rows"
  let some edged ← whnfUntil (← nativeArgument came `edgeID) ``Function.Embedding.trans | throwError "expected the calibrated cable renumbering"
  let some adjusted ← whnfUntil edged.getAppArgs.back! ``Equiv.toEmbedding | throwError "missing the calibrated finite equivalence"
  let some he ← whnfUntil adjusted.getAppArgs.back! ``finCongr | throwError "missing the observed cable count equality"
  let edge ← nativeArgument src `edgeID
  let some castEdge ← whnfUntil edge ``cast | throwError "expected the returned edge cast"
  let aligned := mkAppN (mkConst ``cast_heq castEdge.getAppFn.constLevels!) castEdge.getAppArgs
  return mkAppN (← mkConstWithLevelParams ``NativeDemands.placements_beforeCableCast)
    (dst.getAppArgs ++ #[← nativeArgument src `ne,he.getAppArgs.back!,edge,aligned])

/-- Move an actual returned writer to the original funded edge rectangle using
the same observed cable rows and the funded reader's SlottedWriter domain. -/
def fundedNativeWriterAt (observed donor requiredType : Expr) : MetaM Expr := do
  let input ← inferType donor
  let src ← nativeWriterType input
  let dst ← nativeWriterType requiredType
  let same ← fundedPlacementFunctionEquality observed input requiredType
  return mkAppN (mkConst ``SlottedWriter.atEqualPlacements src.getAppFn.constLevels!)
    (src.getAppArgs ++ #[donor,← nativeArgument dst `pp,← nativeArgument dst `lp,same])

end Diagonal

end BorderVNP
end Computability
end OAI

end
