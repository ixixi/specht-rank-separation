module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0647B
public import OAI.Computability.BorderVNP.PlaneProof.S0592
public import OAI.Computability.BorderVNP.PlaneProof.S0596B
public import OAI.Computability.BorderVNP.PlaneProof.S0646
public import OAI.Computability.BorderVNP.PlaneProof.S0010
public import OAI.Computability.BorderVNP.PlaneProof.S0585
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateOriginalPrefixRun

/-! # The original selected finite report source at its literal returned prefix -/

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

open CompactMachine CellMacro.Generator TeamContraction.JointHeader TeamContraction.ProcessorSlots
open SignedTaskArena Physical.NativeLedger Physical.NativeAssignments

set_option maxRecDepth 9000
set_option maxHeartbeats 2200000
set_option autoImplicit false

variable {n : ℕ} (S : PositiveTeam t.id SparseExterior.driver n w) (pr : S.Prefix)
local notation3 (prettyPrint := false) "V" => prefixVisits S pr
local notation3 (prettyPrint := false) "sz" => (S.pub 0).val
local notation3 (prettyPrint := false) "chart(" u ")" => reportLayout t.before t.after sz (ctl(u)) t.p.parameters
  t.p.siteWidth t.p.bodyCap t.cube.stop

local notation3 (prettyPrint := false) "changeAt(" u "," h ")" =>
  congrArg (fun f => reportLayout t.before t.after f (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) h

/-- The exact input of the original prepared execution, using its fixed
common receiving frame and its physical source tape for the same proposed
subtotal. This is evaluated on the chosen return before reindexing its private
rows to the final candidate. -/
theorem ReturnedCandidateReports.originalPrefixRun {q : NativeAssignments.Routed (b:=t.cube.b) (s:=t.cube.s) owns}
    (actual : ReturnedCandidateReports N t cell recv size raw site origin state siteID edgeID portID F
      original live host hdr body factors bank (b:=b) (gap:=gap) slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) counts (outputs:=outputs) (x:=x) q) (u : Fin (R+1))
    (nu : Fin t.cube.teams) (numberEq : nu.val=u.val)
    (publishedFrame : (ep u 0).val=sz) (owned : out u=(V).owned.val.2.2)
    (cap : d.candidates ≤ t.cube.maxRows)
    (gid : TableEntry t.cube.n t.cube.b t.cube.h t.cube.K t.cube.s → Fin t.p.report.gadgets)
    (assignment : Fin t.cube.header.d → Fin t.cube.teams)
    (path : Path N cell t.cube.n t.cube.header.d t.cube.header.blocks t.cube.b t.cube.h t.cube.K t.cube.s)
    (fbase : ℕ) (fEq : fbase=sz)
    (r : ReceivedRows (fun _ : Fin t.cube.teams =>
      reportLayout t.before t.after fbase (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop) t.cube.cells)
    (proposed : ∀ k, ReportAssignments (r.cells k))
    {res groups capacity width : ℕ} (startup : Fin t.cube.teams → StartupArena)
    (header : PositiveFields res t.cube.n groups capacity t.cube.teams t.dim width)
    (cc : Fin (t.cube.teams*t.dim*width) → Bool)
    (frame : sz=(startup nu).frame)
    (copied : HeaderSeed t (header.withSubtotals cc) S.pub (rawAddress (startup nu) res t.cube.n groups capacity) nu.val (V).owned.val.2.2)
    (prepared : CubePacket.WordPrepared (gadgetLookup t S.pub (Fin.val ∘ assignment) nu.val D
      (pathBanks path t.cube.header.packetBase t.cube.singleBank)) t.id S.pub (V).owned.val.2.2)
    (axis : Fin (t.cube.n+1))
    (allocation : ReportAllocation t.before t.after (t.cube.cellWriter sz (ctl(u)) axis)
      (chart(u)) ((r.atLayout (changeAt(u,fEq))).cells nu) t.after.reportCursor)
    (marks : ∀ c ∈ (r.atLayout (changeAt(u,fEq))).cells nu, ∀ b ∈ c.bundles, ∀ g ∈ b.positions, g.parameter<2^w ∧ g.place<w)
    (query guesses gates : ℕ) (addresses : t.FinishAddresses (startup nu) (ctl(u)) res t.cube.n groups capacity width w query guesses gates)
    {cur : ReportCursor} {descriptor : ℕ}
    (observed : ReportArgumentCut (V).reports (r.assignmentsAtLayout (changeAt(u,fEq)) proposed nu) cur descriptor)
    {Orig : Type} (patch : ℕ → CellPacket.Placed Orig) (locations : ℕ → ℕ) (extras : ℕ → List CellSparse.Record)
    (roster : let parts := (ScheduleClock.argumentVisitsEquiv S.pub (install SparseExterior.driver n S.routines)
      (V).reports.val.2.1 (V).reports.val.2.2).symm (V).arguments
      ∃ input : ScheduleClock.SparseCallInput S.pub parts.2.1.val.2.2,
        ScheduleClock.ProducedRoster t (t.controlRows nu.val sz (tables(u)).ends (ctl(u)) (tables(u)).livePairs
          (d.teams*d.sites)) (readings parts.1.val.2.2) patch locations extras input)
    (ids : ∀ e,t.id e=(gid e).val) :
    OriginalPrefixRun t header gid assignment path fbase (ctl(u)) t.p.siteWidth t.p.bodyCap startup r nu S pr
      proposed cc := by
  refine ⟨fEq,?_⟩
  rw [r.tapesAtLayout_assignments (changeAt(u,fEq)) proposed]
  exact actual.finishOnPrefix N t cell recv size raw site origin state siteID edgeID portID F original live
    host hdr body factors bank slot counts S pr u nu numberEq publishedFrame owned cap gid assignment path
    (r.atLayout (changeAt(u,fEq))) (r.assignmentsAtLayout (changeAt(u,fEq)) proposed) (startup nu)
    (header.withSubtotals cc) frame copied prepared axis allocation marks query guesses gates addresses
    observed patch locations extras roster ids

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalStoredPacketValue

/-! # The sparse call packet carried by a stored original report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.SignedCalendarAt

open Lean Meta RoutingISA.FragmentRows
open BorderVNP.Cube.Physical.NativeAssignments.CoreDirectory

/-- Construct the packet at its original field and team. The native launch, owner table,
source reads and saved placement all come from the same certified report. -/
def originalStoredPacketValue (issuer placementAtHistory f u storedAt : Expr) : MetaM Expr := do
  let certified ← storedReportAtOriginalSite storedAt
  let report := mkProj ``Subtype 0 certified
  let some launchField := (getStructureFields (← getEnv) ``EmittedReport).findIdx? (· == `launch) |
    throwError "missing the sparse launch on the original report"
  let launch := mkProj ``EmittedReport launchField report
  let native := mkProj ``SparseEmission.NativeInputAt 0 launch

  -- In FundedFacts, the ten equalities through the native identity precede
  -- the owner-table observation, the ordered logical reads and the saved placement.
  let mut physical := mkProj ``Subtype 1 certified
  for _ in [:10] do physical := mkProj ``And 1 physical
  let owner := mkProj ``And 0 physical
  let tail := mkProj ``And 1 physical
  let reads := mkProj ``And 0 tail
  let saved := mkProj ``And 1 tail

  let site ← originalStoredPacketType issuer f u
  let some pair ← whnfUntil (mkApp site.getAppArgs[1]! native) ``Prod |
    throwError "expected a receipt and placement for this sparse source"
  let some lifted ← whnfUntil pair.getAppArgs[0]! ``PLift | throwError "missing the original receipt"
  let some receipt ← whnfUntil lifted.getAppArgs[0]! ``IssuedReceipt |
    throwError "expected the owner and ordered logical reads of the issued call"
  let observed := mkAppN (mkConst ``IssuedReceipt.mk receipt.getAppFn.constLevels!)
    (receipt.getAppArgs ++ #[owner, reads])
  let evidence := mkAppN (mkConst ``PLift.up lifted.getAppFn.constLevels!) (lifted.getAppArgs.push observed)

  let transport := mkApp placementAtHistory receipt.getAppArgs.back!
  let some movement ← whnfUntil (← inferType transport) ``Iff |
    throwError "expected the original-to-emitted placement equivalence"
  let moved := mkAppN (mkConst ``Iff.mp) (movement.getAppArgs ++ #[transport, saved])
  let some available ← whnfUntil movement.getAppArgs[1]! ``Nonempty |
    throwError "missing the saved placement in the emitted directory"
  let placed := mkApp2 (mkConst ``Classical.choice available.getAppFn.constLevels!) pair.getAppArgs[1]! moved
  let details := mkAppN (mkConst ``Prod.mk pair.getAppFn.constLevels!) (pair.getAppArgs ++ #[evidence, placed])
  return mkAppN (mkConst ``Sigma.mk site.getAppFn.constLevels!) (site.getAppArgs ++ #[native, details])

end Diagonal.SignedCalendarAt

end BorderVNP
end Computability
end OAI

end
