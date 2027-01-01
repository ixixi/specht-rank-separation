module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0673
public import OAI.Computability.BorderVNP.PlaneProof.S0010
public import OAI.Computability.BorderVNP.PlaneProof.S0655
public import OAI.Computability.BorderVNP.PlaneProof.S0615B
public import OAI.Computability.BorderVNP.PlaneProof.S0673B
public import OAI.Computability.BorderVNP.PlaneProof.S0660
public import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0662B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalRegisteredDeclaredOwnerRead

/-! # Declared owner words at a supplied selected lookup

The selected lookup already fixes the network, enumerations, broadcast and
preparation frame. Apply the owner read with those same parameters and then
use the lookup's own writer projection to read the configured team.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term RoutingISA.Evaluator.SignedPrep

private def declaredReadOnSelected (selected : Expr) (word : Option Syntax)
    (route declaration : Syntax) : TermElabM Expr := do
  let some record ← whnfUntil (← inferType selected) ``PreparationFrame.SelectedLookupSites |
    throwError "expected the selected lookup on its preparation frame"
  let lemmaInfo ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  let levels := record.getAppFn.constLevels!.take lemmaInfo.levelParams.length
  let read := mkAppN (mkConst lemmaInfo.name levels) (record.getAppArgs.push selected)
  let storedType := (← whnf (← inferType read)).bindingDomain!
  let stored ← match word with
    | some witness => elabTermEnsuringType witness storedType
    | none => forallTelescope storedType fun cell equality => do
      let some (_, value, _) := equality.eq? | throwError "expected the declared team's stored owner word"
      mkLambdaFVars cell (← mkEqRefl value)
  let native ← elabTerm route none
  let advertised ← elabTerm declaration none
  return mkAppN read #[stored, native, advertised]

/-- Read the declared owner at every cell of the supplied route using the
configured native word or an explicit proof of its value. -/
syntax "selectedDeclaredOwner% " term:max " on " term:max " matching " term:max (ppSpace "given " term:max)? : term

elab_rules : term
  | `(selectedDeclaredOwner% $s on $q matching $d given $w) => withoutErrToSorry do
    declaredReadOnSelected (← elabTerm s none) (some w) q d
  | `(selectedDeclaredOwner% $s on $q matching $d) => withoutErrToSorry do
    declaredReadOnSelected (← elabTerm s none) none q d

/-- Read the receiving team's word through the projection of the same registered lookup.
The optional witness supplies the native owner at each cell. The calendar installs
this declared word definitionally. -/
syntax "registeredOwnerWords% " term:max " on " term:max " matching " term:max (ppSpace "given " term:max)? : term

macro_rules
  | `(registeredOwnerWords% $s on $q matching $d given $w) => do
    let owned := mkIdent `owned
    let projection := mkIdent `projection
    `(publishedOwnerRead% (selectedDeclaredOwner% $s on $q matching $d given $w)
        via (issuedField% $owned (issuedField% $projection $s)))
  | `(registeredOwnerWords% $s on $q matching $d) => do
    let owned := mkIdent `owned
    let projection := mkIdent `projection
    `(publishedOwnerRead% (selectedDeclaredOwner% $s on $q matching $d)
        via (issuedField% $owned (issuedField% $projection $s)))

open Lean.Elab.Command in
run_cmd liftTermElabM do
  let prior ← getConstInfo ``PreparationFrame.SelectedLookupSites.ownerOnDeclaredCell
  let proof ← forallTelescope prior.type fun inputs _ => do
    let (site, written, route, declaration) := (inputs[inputs.size-5]!, inputs[inputs.size-4]!,
      inputs[inputs.size-3]!, inputs[inputs.size-2]!)
    let s ← exprToSyntax site
    let w ← exprToSyntax written
    let q ← exprToSyntax route
    let d ← exprToSyntax declaration
    let read ← withoutErrToSorry <| elabTerm (← `(registeredOwnerWords% $s on $q matching $d given $w)) none
    mkLambdaFVars (inputs.extract 0 (inputs.size-1)) (← instantiateMVars read)
  let name := `OAI.Computability.BorderVNP.TeamContraction.PreparationFrame.SelectedLookupSites.publishedOwnerOnDeclaredCell
  addDecl (.thmDecl { name := name, levelParams := prior.levelParams, type := ← inferType proof, value := proof })
  addDocStringCore name "On each matching route, every cell reads the configured owner's receiving-team word through the writer of its own selected lookup."

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedHistoryHostTables

/-! # Host tables on the actual registered processor history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM TeamContraction JointHeader Packing BorderVNP.Cube Physical LocalRow
open PackedHistoryCircuit Crossing

variable {w R X : ℕ} {ar : CubeArena.Layout} {D : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {owner : ℕ → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {frame base : ℕ} {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {reg : Bank w} {mem : Memory w}
    {I : Type*} [Fintype I] {host : I → Fin ar.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {d : ℕ} {P A : Type*} {bits : P → ℕ} {N : Network d P bits} {cell : N.Site → Fin ar.cells}
    {recv : A → Fin ar.cells} {amount : A → ℕ}

variable (s : CandidateSite (X:=X) ar D pp lp word owner decl group frame base pins fields f guess
      pub mac reg mem host key sizes N cell recv amount) {front : Arg → Word w} {routines : TeamOpcode.Macros w 8}
    (hpub : front=pub) (hmac : routines=mac)


theorem CandidateSite.rebankPublic_published :
    (s.rebankPublic hpub hmac).published.val.2.1=s.published.val.2.1 ∧
    (s.rebankPublic hpub hmac).published.val.2.2=s.published.val.2.2 := by
  cases hpub
  cases hmac
  exact ⟨rfl,rfl⟩

end RoutingISA.Evaluator.SignedPrep

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout Routing RoutingISA RoutingISA.Evaluator RoutingISA.Transmission RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Scatter.Assignment JointHeader PackedHistoryCircuit LocalRow Crossing
open DiagonalTallyPacketEmit FiniteEvaluator
open scoped BigOperators

variable {R r t d link inner n w volume : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (skeleton : WireLayout (R+1) r link) (header : List Bool) (task : SignedTaskArena.Layout)
    (D : Packing.Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
    (frame receivingBase : ℕ) (owner : ℕ → Fin (R+1)) (word : Broadcast task.cube.n task.cube.header.d task.cube.header.cap)
    (pub : HeaderExterior skeleton header → Fin (R+1) → Arg → Word w)
    (mac : HeaderExterior skeleton header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior skeleton header → Fin (R+1) → Bank w) (mem : HeaderExterior skeleton header → Fin (R+1) → Memory w)
    {I : Type*} [Fintype I] (host : I → Fin task.cube.cells) (key : I ↪ ℕ) (sizes : I → ℕ)
    {dim : ℕ} {P A : Type*} {bits : P → ℕ} [Fintype A] (N : Network dim P bits) (cell : N.Site → Fin task.cube.cells)
    (label : Fin task.cube.cells → Label (task.cube.n+1) task.cube.header.d) (recv : A → Fin task.cube.cells) (amount : A → ℕ)

set_option quotPrecheck false
local notation "ar" => task.cube
local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (task.cube.n+1) (readCode (task.cube.n+1) word.1))
  (fun (p : Sym2 (Fin task.cube.header.d)) (j : Fin (task.cube.n+1)) => readCode (task.cube.header.cap+1) (word.2 p j))
local notation3 (prettyPrint := false) "grp" => declaredTeam ar decl label recv amount R
local notation3 (prettyPrint := false) "own" => greedyOwner R task.cube.b task.cube.s label recv amount
local notation "count" => (D.directory pp lp).length
local notation "total" => count+task.cube.header.d.choose 2
local notation "X" => HeaderExterior skeleton header
local notation3 (prettyPrint := false) "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation3 (prettyPrint := false) "BF" u => G.transferFrame u skeleton.header (dst u)

variable (wire : WireLayout (R+1) r link) (same : wire.header=skeleton.header)
local notation3 (prettyPrint := false) "back" => (HeaderExterior.changeLayout skeleton wire same header).symm


set_option maxHeartbeats 1800000
set_option maxRecDepth 7000

local notation3 (prettyPrint := false) "atSite(" x "," u ")" => CandidateSite («X»:=volume) ar D pp lp word owner decl grp frame receivingBase
    (PL u) (G.processorFields u pin (Subtype.val x) (ib u) (hb u) (sb u)) (BF u) (guess u) (pub x u) (mac x u)
    (reg x u) (mem x u) host key sizes N cell recv amount
variable {G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
  pub mac reg mem host key sizes N cell label recv amount wire same}

theorem PreparationFrame.SelectedLookupSites.onHistoryHostTables
    {F : PreparationFrame G wire ar decl header pin (pub ∘ back) (mac ∘ back) (reg ∘ back) (mem ∘ back)}
    {evidence : ∀ (x : X) (u : Fin (R+1)), atSite(x,u) → Prop}
    (chosen : F.SelectedLookupSites G skeleton header task D pp lp pin guess dst ib hb sb frame receivingBase owner word
      pub mac reg mem host key sizes N cell label recv amount wire same evidence)
    (x : HeaderExterior wire header) (H : Fin (R+1) → TeamHistory w) {tail : Fin (R+1) → Prop}
    (actual : ∀ u, (H u).pub=(pub ∘ back) x u ∧ (H u).macros=(mac ∘ back) x u ∧ tail u) (u : Fin (R+1))
    {old : Fin 81 → Word w} {first gates outputs width off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)}
    {pad : ℕ} {state : Bank w} {memory : Memory w} {used charged : ℕ}
    (onReturn : (chosen.returnedSite x u).OnReturn old first gates outputs width off ell ctl profile claims pad
      state memory used charged) :
    let site := chosen.siteOnHistory x H actual u
    let orig := chosen.returnedSite x u
    let src := Packing.Directory.ISA.publish site.middle ((H u).pub 0).val receivingBase (D.directory pp lp)
    ProfileRouteInputs (G.processorFields u pin (back x).val (ib u) (hb u) (sb u)) (BF u) (H u).pub (guess u) src ∧
      (BF u).team=u.val ∧ Nonempty (SlottedWriter ar D pp lp (PL u) (H u).pub site.middle receivingBase host key sizes) ∧
      PinnedRawInput («ar»:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=(H u).pub) (slotted:=site.middle) (base:=receivingBase)
        (BF u) old first gates outputs width off ell ctl profile claims pad word R volume ∧
      site.published.val.2.2=src ∧ site.published.val.2.1=orig.published.val.2.1 ∧
      site.published.val.2.2=orig.published.val.2.2 ∧
      ∃ issued : HeaderWriterReceipt ar D pp lp owner decl grp (PL u) (BF u) (H u).pub
          (H u).macros site.published.val.2.1 src, F.source x u=readings issued.history.sharedInput := by
  intro site orig src
  have returned := orig.rebankPublic_onReturn (actual u).1 (actual u).2.1 onReturn
  obtain ⟨sources,writer,raw,stored,issued,shared⟩ := site.onReturnHostInputs returned
  have physical := orig.rebankPublic_published (actual u).1 (actual u).2.1
  have linked := (chosen.siteOnHistory_stages x H actual u).2.2.2.2.2.2
  exact ⟨sources,rfl,writer,raw,stored,physical.1,physical.2,issued,linked.trans (congrArg readings shared).symm⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedHostFrameTerm

/-! # Reading the host frame types and returns at the issued inventory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0662B (reachedLookupProjection)

/-- The type of an independently selected frame on a legal routing of the same header. -/
elab "originalHostFrameAt% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.FrameAt

/-- The true candidates on that routing, at the original frame's inventory and site evidence. -/
elab "originalHostSitesAt% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.SitesAt

/-- The original field and cable enumerations of this particular selection. -/
elab "originalHostInventories% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.issuedEnumerations

/-- The chosen candidate with its public operands indexed by the returned team history. -/
elab "originalOnHistorySites% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.siteOnHistory

/-- The genuine intermediate memory and register equalities of those reindexed candidates. -/
elab "originalOnHistoryStages% " source:term:max : term =>
  reachedLookupProjection source ``PreparationFrame.SelectedLookupSites.siteOnHistory_stages

end TeamContraction

namespace RoutingISA.Evaluator.SignedPrep

open Lean Meta Elab Term

/-- Use the registered processor fields and finite enumeration when reading the site's return predicate. -/
elab "originalHostReturn% " source:term:max : term => do
  let site ← elabTerm source none
  let some native ← whnfUntil (← inferType site) ``CandidateSite | throwError "expected the issued candidate site"
  return mkAppN (mkConst ``CandidateSite.OnReturn native.getAppFn.constLevels!) (native.getAppArgs.push site)

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
