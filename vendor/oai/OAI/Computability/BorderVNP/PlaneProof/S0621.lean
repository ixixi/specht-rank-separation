module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0610B
public import OAI.Computability.BorderVNP.PlaneProof.S0608B
public import OAI.Computability.BorderVNP.PlaneProof.S0555
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReturnedFields

/-! # The returned directory candidate on its installed processor fields -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP BurstRAM Crossing Packing RoutingISA RoutingISA.Transmission TeamContraction
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Cube.Tally LabelIndex PackedHistoryCircuit LocalRow

variable {w R dim X : ℕ} {Port I : Type*} [Fintype I] {bits : Port → ℕ}
    {ar : CubeArena.Layout} {dir : Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {fields : Pins.ProcessorFields pins} {f : BroadcastFrame}
    {guess : ℕ → Bool} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {code : Code} {regs : Bank w} {ram : Memory w} {saved ret : Returns code pub mac regs ram}
    {pinRegs : Bank w} {pinMem : Memory w} {used frame base : ℕ}
    {host : I → Fin ar.cells} {key : I ↪ ℕ} {widths : I → ℕ} {old : Fin 81 → Word w}
    {fresh gates outputs field off ell ctl : ℕ} {profile : List Bool} {claims : List (List Bool)} {pad : ℕ}
    {word : Broadcast ar.n ar.header.d ar.header.cap} {N : Network dim Port bits}
    {cell : N.Site → Fin ar.cells} {recv : Fin (dir.directory pp lp).length → Fin ar.cells}
    {size : Fin (dir.directory pp lp).length → ℕ} {label : Fin ar.cells → Label (ar.n+1) ar.header.d}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)} {owner : ℕ → Fin (R+1)}

/-- On an admitted word the selected scan gives a candidate for the actual
installed fields. Its register bank, RAM, charge and chronological evidence
all come from the supplied return. -/
theorem CandidateSite.of_returned_scan_fields
    (source : Diagonal.ReturnedWriterScan ar dir (dir.directory pp lp) pp lp fields f guess pub mac saved ret
      pinRegs pinMem used frame base host key widths old fresh gates outputs field off ell ctl profile claims pad
      word X N cell recv size label decl group owner)
    (origin : (pub 0).val=frame) (space : f.Fits w (pub 0).val) (valid : declarationInRange word)
    (allowed : broadcastAllowed R X ar.header.blocks ar.b ar.K ar.h label recv size word)
    {actualPins : Pins.Layout} (actualFields : Pins.ProcessorFields actualPins)
    (shape : pins=actualPins) (same : HEq fields actualFields)
    (traceFacts : Returns code pub mac regs ram → Prop) (evidence : traceFacts ret) :
    ∃ (r : Returns code pub mac regs ram) (site : CandidateSite (X:=X) ar dir pp lp word owner decl group
        frame base actualPins actualFields f guess pub mac pinRegs pinMem host key widths N cell recv size),
      site.OnReturn old fresh gates outputs field off ell ctl profile claims pad
        r.val.2.1 r.val.2.2 used (traceCost r.val.1) ∧ traceFacts r := by
  obtain ⟨site, observed⟩ := CandidateSite.of_returned_writer_scan source origin space valid allowed
  exact CandidateSite.reindex_fields_return (preRegs:=fun r : Returns code pub mac regs ram => r.val.2.1)
    (preMem:=fun r => r.val.2.2) (charged:=fun r => traceCost r.val.1) (physical:=traceFacts)
    actualFields shape same ⟨ret,site,observed,evidence⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSelectedCandidateFrameTerm

/-! # The original preparation frame on all returned candidate sites -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction TeamContraction.ProcessorSlots
open RoutingISA.Evaluator

private def frameHead (type : Expr) (head : Name) : MetaM Expr := do
  let some op ← whnfUntil type head | throwError "expected the observed {head}"
  return op

private def frameHeadPairs (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (x,v) =>
    if x.isFVar then some (x.fvarId!,v) else none

private def frameLevels (lhs rhs : Expr) : List (Name × Level) :=
  (lhs.getAppFn.constLevels!.zip rhs.getAppFn.constLevels!).filterMap fun (a,b) =>
    match a with
    | .param n => some (n,b)
    | _ => none

/-- Form the actual selected preparation frame from the candidate sites
already returned for each source exterior and team. -/
syntax "plannerCandidateFrame% " term:max term:max term:max term:max term:max term:max
    term:max term:max term:max term:max term:max term:max term:max term:max term:max term:max
    term:max term:max term:max term:max : term

elab_rules : term
  | `(plannerCandidateFrame% $wiring $layout $header $width $pin $guess $dst $ib $hb $sb $fit $per
       $room $copies $processors $literal $teams $literalRoom $headRoom $valid) => do
    let lctx ← getLCtx
    let instances ← getLocalInstances
    let arg (stx : Syntax) (type : Option Expr := none) : TermElabM Expr :=
      withLCtx lctx instances (Term.elabTerm stx type)
    let G ← arg wiring
    let limits ← arg fit
    let sites ← arg per
    let geo ← frameHead (← inferType G) ``Wiring
    let bound ← frameHead (← inferType limits) ``RouteTableInputs
    let theoremInfo ← getConstInfo ``signed_selected_candidates
    forallTelescope theoremInfo.type fun ps _ => do
      let mut fields := #[]
      let mut us := []
      let mut property := none
      for p in ps do
        let name ← p.fvarId!.getUserName
        if name == `G || name == `fit then
          let real := if name == `G then geo else bound
          let pattern ← frameHead (← inferType p) real.getAppFn.constName?.get!
          fields := fields ++ frameHeadPairs pattern real
          us := frameLevels pattern real ++ us
        if name == `perPin then
          -- Read the property and the four initial memory functions on the very
          -- same exterior and team as the supplied candidate.
          let (more,levels,pred) ← forallBoundedTelescope (← inferType p) (some 2) fun _ prop => do
            let ex ← frameHead prop ``Exists
            let formal ← frameHead ex.getAppArgs[0]! ``SignedPrep.CandidateSite
            forallBoundedTelescope (← inferType sites) (some 2) fun actual body => do
              let witness ← frameHead body ``Exists
              let physical ← frameHead witness.getAppArgs[0]! ``SignedPrep.CandidateSite
              let mut found := frameHeadPairs formal physical
              for (f,v) in formal.getAppArgs.zip physical.getAppArgs do
                let fvar := f.getAppFn
                if fvar.isFVar && f.getAppNumArgs == 2 then
                  found := found.push (fvar.fvarId!, ← mkLambdaFVars actual v)
              let keep ← mkLambdaFVars actual witness.getAppArgs[1]!
              return (found,frameLevels formal physical,keep)
          fields := fields ++ more
          us := levels ++ us
          property := some pred
      let levels ← theoremInfo.levelParams.mapM fun n => do
        let some (_,u) := us.find? (·.1 == n) | throwError "missing site universe {n}"
        return u
      let mut op := Lean.mkConst theoremInfo.name levels
      let mut type ← inferType op
      for p in ps do
        let name ← p.fvarId!.getUserName
        let value ← match name with
          | `G => pure G | `skeleton => arg layout | `header => arg header | `len => arg width
          | `pin => arg pin | `guess => arg guess | `dst => arg dst
          | `ib => arg ib | `hb => arg hb | `sb => arg sb
          | `fit => pure limits | `perPin => pure sites | `P₀ => pure property.get!
          | `subRoom => arg room | `copied => arg copies
          | `processors => arg processors (some type.bindingDomain!)
          | `literal => arg literal (some type.bindingDomain!)
          | `teams => arg teams (some type.bindingDomain!)
          | `literalRoom => arg literalRoom | `headRoom => arg headRoom | `valid => arg valid
          | _ => do
            let some (_,v) := fields.find? (·.1 == p.fvarId!) | throwError "missing physical frame input {name}"
            pure v
        op := mkApp op value
        type := type.bindingBody!.instantiate1 value
      return op

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateReportFamily

/-! # The joint private reports of a returned candidate -/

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
local notation3 (prettyPrint := false) "ret(" u ")" => OpenSuffix.hostImage (base(u)) (readings (out u))
local notation3 (prettyPrint := false) "cs(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u)) (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u)) (ret(u))) (counts u)
local notation3 (prettyPrint := false) "roster(" u "," c ")" => (Packing.BundleDirectory.sourceRows host (c).val).map (bodyAt(u))

/-- The public packet, its per-team starting states, and the resources for the
private continuation at one owned return. These fields identify actual input
words before any successful reports have been chosen. -/
structure ReturnedCandidateReports (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns) where
  /-- The 81 words underlying the literal signed task extension at each site. -/
  old : Fin (R+1) → Fin 81 → Word w
  /-- The original raw pin register stored in the task extension. -/
  pin : ℕ
  /-- The width of each signed subtotal claim. -/
  subtotal : ℕ
  literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells
  address : ∀ u,(site u).control=ctl(u)
  descFit : t.after.descriptors<2^w
  paramFit : t.p.parameters<2^w
  range : declarationInRange raw
  declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
  opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u))
  space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w
  image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry)
  net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)
  codes : ∀ c,(F.cells c).val=c.val
  widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord
  place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle)
  low : ∀ u,base(u)+112≤receiving
  reserve : ∀ u,receiving+7*d.candidates≤origin u
  /-- The remaining geometry output after the private layout views. -/
  rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)
  fit : polyWord≤w
  words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j)))
  allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride
  charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap
  supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride
  marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked
  uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses
  siteWidth : t.p.siteWidth≤w
  bodyFit : t.p.siteWidth+t.p.bodyCap<2^w
  /-- The number of input operands in the entry-reader allocation. -/
  a : ℕ
  /-- The number of gates in the entry-reader allocation. -/
  k : ℕ
  /-- The number of gates reserved for the private reader. -/
  l : ℕ
  endFit : t.endAddress w a k l<2^w
  sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w
  returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1800000 in
/-- Realize all the report paths of a single matching owned assignment. The
directory agreement is available before choosing reports and identifies the
originals actually delivered to each receiving team. -/
theorem candidate_report_family
    (q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns)
    (old : Fin (R+1) → Fin 81 → Word w) (pin subtotal : ℕ)
    (literal : ∀ u,(site u).old=routingExtension (t.extension pin (f u).team subtotal (old u)) d (origin u) t.cube.cables t.cube.cells)
    (address : ∀ u,(site u).control=ctl(u))
    (descFit : t.after.descriptors<2^w) (paramFit : t.p.parameters<2^w)
    (range : declarationInRange raw)
    (declared : (Scatter.Assignment.Routed.encode owns q).declaration=
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j)))
    (opened : OpenSuffix.ControlFamily (fun u : Fin (R+1) => prog(u)) ep em er out ((source).pins q) ∧
      ∀ u, FrozenControlEntry t (prog(u)) (base(u)) (ep u 0).val (ctl(u)) (tables(u)).ends w
        (fun c => suppliedSize N cell c) (readings (site u).receipt.history.dataInput) (readings (out u)))
    (space : ∀ u,t.OpenRoom (base(u)) (tables(u)).ends (ctl(u)) (tables(u)).livePairs (d.teams*d.sites) d.entries (2^b) w)
    (image : ∀ u, Image F (siteID ∘ original) (portID ∘ live) (x u) (origin u) (readings (site u).geometry))
    (net : ∀ u,Represents N cell aux siteID edgeID portID F (x u)) (codes : ∀ c,(F.cells c).val=c.val)
    (widths : ∀ c,guessedSize N cell c+siteSize N cell c aux+suppliedSize N cell c < 2^polyWord)
    (place : ∀ u,(privateLayout (base(u)) (origin u) t.cube.cables t.cube.cells d.entries d.description gap).Image
      (readings (site u).geometry) d.entries (readings (site u).middle))
    (low : ∀ u,base(u)+112≤receiving) (reserve : ∀ u,receiving+7*d.candidates≤origin u)
    (rest : Fin (R+1) → Frame σ (Outputs outputs polyWord)) (fit : polyWord≤w)
    (words : ∀ u (i : Fin ((t.cube.cells+(d.entries+t.cube.cells))+outputs)),
      (site u).geometry (origin u+t.cube.cables*3+Packing.RoutingOutputs.count t.cube.cables t.cube.cells d.entries
         (d.teams*d.sites)+i.val)=word w (ParseBatchSort.value fun j => (withPrivateViews F (siteID ∘ original) (rest u)).eval (x u) (.inl (i,j))))
    (allocation : ∀ c : Fin t.cube.cells,suppliedSize N cell c+gap≤t.cube.cellStride)
    (charge : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),t.p.report.gadgets*t.p.report.countWidth+weightedCopies (roster(u,c))≤gap)
    (supp : ∀ (u : Fin (R+1)) (c : Fin t.cube.cells),supplementWords (roster(u,c))≤t.p.report.supplementStride)
    (marked : ∀ (u : Fin (R+1)) (j : Fin d.entries),(bodyAt(u) j).positions.length≤t.p.report.marked)
    (uses : ∀ u : Fin (R+1),(∑ j,(bodyAt(u) j).useCount)≤t.p.report.uses)
    (siteWidth : t.p.siteWidth≤w) (bodyFit : t.p.siteWidth+t.p.bodyCap<2^w) {a k l : ℕ} (endFit : t.endAddress w a k l<2^w)
    (sourceRoom : ∀ u : Fin (R+1), SiteIntervals ((source).cells q u) d.description t.cube.cellStride ∧
      ∀ c∈(source).cells q u,c.privateWires+c.supplied+c.tailWidth<2^w)
    (returned : (source).pins q → ∀ u : Fin (R+1), SameReportCells (cs(u)) ((source).cells q u) →
      (∀ j, (∃ c∈cs(u),(host j).val=c.number) → (bodyAt(u) j).delivered (report(u)) d.description (ret(u)) ∧
        (bodyAt(u) j).SiteRoom (report(u)) w d.description) ∧
      (∀ (advance : Returns SignedPrep.controls (ep u) (em u) (er u) (out u))
        (run : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2),
        PreparedReportInput (ep u) advance.val.2.2 (cs(u)) t.after.reportCursor d.description →
        ReportAllocation t.before t.after (t.cube.cellWriter (base(u)) (ctl(u)) (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1)))
          (report(u)) (cs(u)) t.after.reportCursor →
        Nonempty (ArgumentInput (ep u) (em u) run.val.2.1 run.val.2.2))) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) := by
  refine ⟨_,opened.1,?_⟩
  intro valid u
  have same {cap : ℕ} (h : cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s)
      (word : Broadcast t.cube.n t.cube.header.d cap) (validWord : declarationInRange word)
      (decoded : (Scatter.Assignment.Routed.encode owns q).declaration=
        (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) word.1),fun p j => readCode (cap+1) (word.2 p j))) :
      h ▸ word=broadcast t.cube.b t.cube.s q.1 := by
    subst cap
    exact congrArg Subtype.val ((declared_iff_routeBroadcast t.cube owns ⟨word,validWord⟩ q).mp decoded)
  have spells (h : t.cube.header.cap=declarationCap t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.s) :=
    same h raw range declared
  have fixed := (site u).owned_local_reports N t cell recv size raw (origin:=origin u) (ownedPub:=ep u) (ownedMac:=em u) (ownedReg:=er u) (out:=out u) state siteID edgeID portID F
    original live u host hdr body factors (bank u) (old u) pin subtotal (literal u) (address u) descFit paramFit q
    spells slot (opened.2 u) (space u) (image u) (net u) codes widths (place u) (low u) (reserve u) (rest u) fit (words u) (counts u)
  obtain ⟨delivered,args⟩ := returned valid u fixed.1
  obtain ⟨intervals,privateFit⟩ := fixed.1.physicalRoom (sourceRoom u).1 (sourceRoom u).2
  exact fixed.2 allocation (charge u) (supp u) (marked u) (uses u) delivered intervals privateFit siteWidth bodyFit endFit args

/-- Apply the accepted chronological report programs to the frozen words of
one returned family. An arbitrary subtotal claim may be read by the sparse
continuation of each successfully reported row. -/
theorem ReturnedCandidateReports.paths {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) :
    ∃ program : Fin (R+1) → OpenSuffix.Inputs,
      OpenSuffix.ControlFamily program ep em er out ((source).pins q) ∧
      ((source).pins q → ∀ u, ∃ data : LocalReportData (ep u) (em u) (er u) (out u),
        SameReportCells data.cells ((source).cells q u)) :=
  candidate_report_family N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body
    factors bank slot counts q actual.old actual.pin actual.subtotal actual.literal actual.address actual.descFit
    actual.paramFit actual.range actual.declared actual.opened actual.space actual.image actual.net actual.codes actual.widths
    actual.place actual.low actual.reserve actual.rest actual.fit actual.words actual.allocation actual.charge actual.supp
    actual.marked actual.uses actual.siteWidth actual.bodyFit actual.endFit actual.sourceRoom actual.returned

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end
