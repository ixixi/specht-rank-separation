module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0569B
public import OAI.Computability.BorderVNP.PlaneProof.S0645
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0646B
public import OAI.Computability.BorderVNP.PlaneProof.S0646
public import OAI.Computability.BorderVNP.PlaneProof.S0524B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedOriginalHostOnPrefix

/-! # Original delivered bundles on the same returned native control family -/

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



/-- At a source satisfying the opening test, the delivery law alone supplies
every visited bundle. Both cell lists are read before any argument input is
constructed or any sparse program is executed. -/
theorem originalHostAfterDelivery {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (delivery : CandidateBundleDelivery N t cell recv size raw site origin state host hdr body factors bank slot counts q
      (out:=out))
    (accepted : (source).pins q)
    (u : Fin (R+1)) (same : SameReportCells (cs(u)) ((source).cells q u))
    {target : ReportLayout} (semantic : List (ReportCell target)) (matched : SameReportCells (cs(u)) semantic) :
    ∀ j : Fin d.entries, (∃ c∈semantic, c.number=(host j).val) →
      (frozen j).delivered target d.description (ret(u)) ∧ (frozen j).SiteRoom target w d.description := by
  obtain ⟨shape,rows⟩ := matched
  subst target
  intro j visited
  have original := (show SameReportCells (cs(u)) semantic from ⟨rfl,rows⟩).originalVisit _ visited
  obtain ⟨word,room⟩ := delivery accepted u same j original
  exact ⟨word,room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩

/-- A submitted semantic report identifies the original visited bundle. The
actually returned controls on all teams certify padding, so the retained
source provides its bytes and room before private calls are executed. -/
theorem ReturnedCandidateReports.hostOfControls {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q)
    (controls : OpenSuffix.TeamControls ep em er out)
    (u : Fin (R+1)) (same : SameReportCells (cs(u)) ((source).cells q u))
    {target : ReportLayout} (semantic : List (ReportCell target)) (matched : SameReportCells (cs(u)) semantic) :
    ∀ j : Fin d.entries, (∃ c∈semantic, c.number=(host j).val) →
      (frozen j).delivered target d.description (ret(u)) ∧ (frozen j).SiteRoom target w d.description := by
  exact originalHostAfterDelivery N t cell recv size raw site origin state host hdr body factors bank slot counts
    (fun ok k rows => (actual.returned ok k rows).1) (actual.opened.1.returns.mp ⟨controls⟩) u same semantic matched

open CompactMachine
variable {n : ℕ} (U : Fin (R+1) → PinStart SparseExterior.driver n w)
    (active : PinStart.JointPrefix t.id U)
local notation3 (prettyPrint := false) "visit" u => PinStart.visits t.id U (active u)
local notation3 (prettyPrint := false) "openedRows(" u ")" => directoryCells (t.bundleLayout (base(u)) (ctl(u)) d.entries)
  (rows(u)) (report(u)) host (bodyAt(u))
  (grouped (t.bundleLayout (base(u)) (ctl(u)) d.entries) host (bodyAt(u))
    (OpenSuffix.hostImage (base(u)) (readings (visit u).owned.val.2.2))) (counts u)

/-- The opening and delivery stages alone establish the actual original
site words on a simultaneous control return. This is available before
constructing the sparse argument for this prefix. -/
theorem originalHostOnOpenedPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot q
      (b:=b) (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2))
    (delivered : CandidateBundleDelivery N t cell recv size raw site origin state host hdr body factors bank
      slot counts q (out:=fun z => (visit z).owned.val.2.2))
    (u : Fin (R+1)) (same : SameReportCells (openedRows(u)) ((source).cells q u))
    {target : ReportLayout} (semantic : List (ReportCell target)) (matched : SameReportCells (openedRows(u)) semantic) :
    ∀ j : Fin d.entries, (∃ c∈semantic, c.number=(host j).val) →
      (frozen j).delivered target d.description (OpenSuffix.hostImage ((U u).pub 0).val (readings (visit u).owned.val.2.2)) ∧
      (frozen j).SiteRoom target w d.description := by
  have ok := opening.1.returns.mp ⟨fun k => (visit k).controls⟩
  have frameEq : ((U u).pub 0).val=(pub u 0).val := (opening.2 u).frame
  rw [frameEq]
  exact originalHostAfterDelivery N t cell recv size raw site origin state host hdr body factors bank slot counts
    delivered ok u same semantic matched

/-- At the original visited source, all required opening runs are the
control projections of the joint prefix. A remote source or a successful
private argument is unnecessary for this delivered-site read. -/
theorem ReturnedCandidateReports.hostOnPrefix
    {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=fun z => (U z).pub) (em:=fun z => install SparseExterior.driver n (U z).routines)
      (er:=fun z => (visit z).owned.val.2.1) (out:=fun z => (visit z).owned.val.2.2) counts (outputs:=outputs) (x:=x) q)
    (u : Fin (R+1)) (same : SameReportCells (openedRows(u)) ((source).cells q u))
    {target : ReportLayout} (semantic : List (ReportCell target)) (matched : SameReportCells (openedRows(u)) semantic) :
    ∀ j : Fin d.entries, (∃ c∈semantic, c.number=(host j).val) →
      (frozen j).delivered target d.description (OpenSuffix.hostImage ((U u).pub 0).val (readings (visit u).owned.val.2.2)) ∧
      (frozen j).SiteRoom target w d.description := by
  exact originalHostOnOpenedPrefix N t cell recv size raw site origin state host hdr body factors bank slot counts
    U active actual.opened (fun ok k eqn => (actual.returned ok k eqn).1) u same semantic matched

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalCandidateVisitTerm

/-! # The report candidate on its attained original visit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

private def originalInputs (proof : Expr) (service : Name) : MetaM Expr := do
  let some type ← whnfUntil (← inferType proof) service |
    throwError "expected an application of {service}"
  return type

/-- Apply the original-visit theorem to the returned builder, the observed
owner and the equality identifying its native prefix. -/
elab (name := sourceCandidateAtVisit) "sourceCandidateAtVisit% " candidate:term:max observed:term:max attained:term:max : term => do
  let returned ← elabTerm candidate none
  let route ← elabTerm observed none
  let visited ← elabTerm attained none
  let requests := [(`K,returned,``PreparationFrame.CandidateReportsOnReplay),
    (`seen,route,``PreparationFrame.OwnedRouteOn),(`atVisit,visited,``Eq)]
  let method := ``PreparationFrame.CandidateReportsOnReplay.atOriginalVisit
  let signature ← getConstInfo method
  let scheme ← originalInputs returned ``PreparationFrame.CandidateReportsOnReplay
  let source ← getConstInfo ``PreparationFrame.CandidateReportsOnReplay
  let recordedLevels := source.levelParams.zip scheme.getAppFn.constLevels!
  let levels ← signature.levelParams.mapM fun name => do
    let some level := recordedLevels.lookup name | throwError "missing universe {name}"
    return level
  forallTelescope signature.type fun parameters _ => do
    let names ← parameters.mapM fun p => p.fvarId!.getUserName
    let mut patterns := #[]
    let mut values := #[]
    for (label,value,head) in requests do
      let some pos := names.idxOf? label | throwError "missing the original parameter {label}"
      patterns := patterns ++ (← originalInputs parameters[pos]! head).getAppArgs
      values := values ++ (← originalInputs value head).getAppArgs
    let args ← parameters.mapM fun p => do
      let name ← p.fvarId!.getUserName
      if let some item := requests.find? (fun row => row.1 == name) then return item.2.1
      let some i := patterns.findIdx? (· == p) | throwError "missing the recorded parameter {name}"
      return values[i]!
    return mkAppN (mkConst method levels) args

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedReportAddresses

/-! # Relabelling the addresses of an already funded original report -/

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
open TeamContraction BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows Scatter.Assignment FiniteEvaluator
open CompactMachine CellMacro.Generator

set_option quotPrecheck false
local notation3 (prettyPrint := false) "visit(" a "," U "," p ")" => PinStart.visits (a : SignedTaskArena.Layout).id U p
local notation3 (prettyPrint := false) "memory(" a "," U "," p ")" => (visit(a,U,p)).reports.val.2.2
local notation3 (prettyPrint := false) "fragment(" a "," U "," u "," p ")" =>
  FragmentRows.Layout.fromFrame (((U) (u)).pub 0).val (readings memory(a,U,p))

variable {teams n w : ℕ} {a : SignedTaskArena.Layout}
    {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)} {p : (U u).Prefix a.id}
    {dir : Packing.Directory.Layout} {offsets ctl live ports : ℕ} {E I P A : Type}
    [Fintype P] [Fintype A] {wp wd B J : ℕ}

/-- The original source facts in the funded report constructor. The emitted
RAM, original seed, issued call and saved placement use the same witness. -/
abbrev EmittedReport.FundedFacts (d : EmittedReport a U u p dir offsets ctl live ports E I P A wp wd B J)
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    (emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells)
    (decl : LengthDeclaration a.cube.n a.cube.header.d) (label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d)
    (recv : A → Fin a.cube.cells) (incoming : A → ℕ) (home : Fin J → Fin a.cube.cells)
    (layout : ReportLayout) (payload : Fin J → ReportBundle) {Seed : Prop} (seed : Seed)
    (native : PinStart.SparseSource a.id U p) (owner : ℕ → ℕ) {Index : Type*} (index : Index → ℕ)
    (want : Index → CellInput) {tags rows : ℕ} (directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)) :=
  d.declaration=decl ∧ d.label=label ∧ d.recv=recv ∧ d.incoming=incoming ∧
    d.emission=emission ∧ d.home=home ∧ d.layout=layout ∧ d.payload=payload ∧ HEq d.seed seed ∧
    d.launch.native=native ∧ OwnerTable (U u).pub p.2.val.2.2 ⟨u.val,a.before.limit,a.cube.cells⟩ owner ∧
    (∀ i,d.launch.native.logicalAt (index i)=want i) ∧ Nonempty (SavedSparsePlacement directory d.launch.native.logicalAt)

local notation3 (prettyPrint := false) "report(" idx ")" =>
  EmittedReport a U u p dir (idx : ℕ × ℕ × ℕ).1 idx.2.1 idx.2.2 ports E I P A wp wd B J

/-- The original report and any dependent observation of it survive equal
offset, control, and live table addresses on the same task and prefix. -/
def EmittedReport.reindexExactAddressesWith {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    (moved : report(after)) ×' Q after moved := by
  subst after
  exact ⟨d,receipt⟩

/-- In particular the moved emitter and its seed, launch, patch, issued
roster and the accompanying receipt are the ones in the original return. -/
theorem EmittedReport.reindexExactAddressesWith_keeps {before after : ℕ × ℕ × ℕ} (same : before=after)
    (Q : (k : ℕ × ℕ × ℕ) → report(k) → Sort*) (d : report(before)) (receipt : Q before d) :
    let moved := d.reindexExactAddressesWith same Q receipt
    moved.1.emission=d.emission ∧ HEq moved.1.seed d.seed ∧ HEq moved.1.patch d.patch ∧
      HEq moved.1.launch d.launch ∧ HEq moved.1.issued.roster d.issued.roster ∧ HEq moved.2 receipt := by
  subst after
  exact ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl,HEq.rfl⟩

/-- Move the complete result of the funded issuer to its equal reader
addresses, with each original source read and geometric assignment intact. -/
def EmittedReport.atReportAddresses (a : SignedTaskArena.Layout) (dir : Packing.Directory.Layout)
    (before after : ℕ × ℕ × ℕ) (ports : ℕ) (same : before=after)
    {teams n w : ℕ} {U : Fin (teams+1) → PinStart SparseExterior.driver n w} {u : Fin (teams+1)}
    {p : (U u).Prefix a.id} {E I P A : Type} [Fintype P] [Fintype A] {wp wd B J : ℕ}
    {fit : (fragment(a,U,u,p)).Fits w (readings memory(a,U,p))}
    {cells : a.fragments.cells=(fragment(a,U,u,p)).cells}
    {emission : SparseEmission a (fragment(a,U,u,p)) (memory(a,U,p)) fit cells}
    {decl : LengthDeclaration a.cube.n a.cube.header.d} {label : Fin a.cube.cells → Label (a.cube.n+1) a.cube.header.d}
    {recv : A → Fin a.cube.cells} {incoming : A → ℕ} {home : Fin J → Fin a.cube.cells}
    {layout : ReportLayout} {payload : Fin J → ReportBundle} {Seed : Prop} {seed : Seed}
    {native : PinStart.SparseSource a.id U p} {owner : ℕ → ℕ} {Index : Type*} {index : Index → ℕ}
    {want : Index → CellInput} {tags rows : ℕ} {directory : SiteWords.Directory (Fin tags) (Fin dir.entries) (rows+1)}
    (source : {d : EmittedReport a U u p dir before.1 before.2.1 before.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory}) :
    {d : EmittedReport a U u p dir after.1 after.2.1 after.2.2 ports E I P A wp wd B J // d.FundedFacts emission decl label recv incoming home layout payload seed
      native owner index want directory} := by
  subst after
  exact source

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end
