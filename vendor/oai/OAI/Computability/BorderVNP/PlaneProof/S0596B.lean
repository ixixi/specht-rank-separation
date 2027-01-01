module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0537B
public import OAI.Computability.BorderVNP.PlaneProof.S0588
public import OAI.Computability.BorderVNP.PlaneProof.S0550B
public import OAI.Computability.BorderVNP.PlaneProof.S0588B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedSupportedReader

/-! # Reader operands on every supported return from a measured source -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots.BootedPinStart

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.CompactMachine Routing JointHeader
open CellMacro.Generator BorderVNP.Cube Diagonal

section Sources

variable {R r t d link inner n w reserve axes groups cap dim tally box lanes selectors symbols : ℕ}
    {Edge Hist : Type} (gen : Fragment IO) (id : TableEntry axes box lanes selectors symbols → ℕ)
    (G : Wiring R r t d link inner n Edge) (pub : Fin (R+1) → Arg → Word w) (reg : Fin (R+1) → Bank w)
    (pin : Fin d → Bool) (L : WireLayout (R+1) r link)
    (headerWidth : L.header=PositiveFields.width reserve axes groups cap (R+1) dim tally)
    (code : Hist ↪ (Fin reserve → Bool))
    (args : Fin (R+1) → UnitAddresses) (fixed : Block (R+1)) (hw : 0<w)
    (size : ∀ u, (args u).header=L.header) (base : Fin (R+1) → ℕ)
    (fit : ∀ u, (G.transferFrame u (args u).header (args u).dst).Fits w (base u))
    (B : (x : {ext // PositiveExterior G args pin w ext}) → (u : Fin (R+1)) →
      BootedPinStart gen G pub reg args pin x.val u)

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary gen) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)
  (decoder : PreparedHistoryDecoder gen id G pub reg pin L headerWidth code args fixed hw size base fit B)

variable {gen id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Bare" =>
  ((x : {ext // PositiveExterior G args pin w ext}) × ((u : Fin (R+1)) → (B x u).start.Prefix id))
local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The reader words observed on each reconstructed bare source survive on
every supported prefix of the same boot and continuation. -/
theorem PreparedHistoryDecoder.supportedReaderKept
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id gen n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    (observed : ∀ f : Issued, let z := routedBareTuple routed f
      let b := B z.1 u
      ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 := by
  let predicate := fun y : Bare => let b := B y.1 u
    ReaderKept A entryWords indexBits b.memory (b.pins (y.2 u).1).val.2.2 (y.2 u).2.val.2.2
  exact decoder.issuedNative routed predicate observed ⟨⟨z.1.val,z.1.property.1⟩,z.2⟩

end Sources

section Charged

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

local notation3 (prettyPrint := false) "U" => fun x u => (B x u).start
local notation "mac" => TeamSiteEvents.macros (w:=w) (siteLibrary SparseExterior.driver) (nativeClock n)
local notation "active" => PinStart.preCallSupport U id

variable (decoder : PreparedHistoryDecoder SparseExterior.driver id G pub reg pin L headerWidth code args fixed hw size base fit B)
variable {Route : Hist → Type} {Report : (Fin d → Bool) → (q : Hist) → Route q → Type}
  (routed : ∀ (i : Fin d → Bool) (q : Hist) (claim : Fin ((R+1)*dim*tally) → Bool),
    (Σ c : Physical.Broadcast axes groups cap,
      ParsedPreCall G args pin L fixed hw size base fit headerWidth (fun x u => (B x u).start)
        (fun u => (args u).ibase) (fun u => (args u).hbase) (fun u => (args u).starbase) (fun _ _ => rfl) id i ⟨code q,c,claim⟩) ≃
        Σ v : Route q,Report i q v)

variable {id G pub reg pin L headerWidth code args fixed hw size base fit B}

local notation3 (prettyPrint := false) "Issued" =>
  PreparedFields (Fin d → Bool) Hist (Fin ((R+1)*dim*tally) → Bool) Route Report
include decoder in
/-- The measured post of the clock protects the same reader on a supported
return. The decoder fixes the heterogeneous bare prefix types before its
routed source and the later continuation are instantiated. -/
theorem PreparedHistoryDecoder.supportedKeptOfChargedPost
    (limit burst : ℕ) (room : TeamScales.width n (1/2) ≤ burst)
    (next : ∀ (y : {ext // PositiveExterior G args pin w ext ∧ active ext}) (u : Fin (R+1)),
      let node := B ⟨y.val,y.property.1⟩ u
      PositiveContinuation id SparseExterior.driver n (pub u) mac node.start.bank node.memory node.pins node.used limit)
    (task : SignedTaskArena.Layout) (A : StartupArena) (entryWords indexBits : ℕ) (u : Fin (R+1))
    {budget tallyDim subt publicCost localCost finishCost readCost : ℕ}
    (post : ∀ f : Issued, let z := routedBareTuple routed f
      PinStart.ChargedPost id (fun v => (B z.1 v).start) budget task A entryWords indexBits
        tallyDim subt publicCost localCost finishCost readCost z.2 u)
    (z : JointBeforeCells (supportedTeam id B limit burst room next)) :
    let b := B ⟨z.1.val,z.1.property.1⟩ u
    ReaderKept A entryWords indexBits b.memory (b.pins (z.2 u).1).val.2.2 (z.2 u).2.val.2.2 :=
  decoder.supportedReaderKept routed limit burst room next A entryWords indexBits u (fun f => (post f).2.1) z

end Charged

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedReportCutBroadcast

/-! # The observed report tape after restoring the physical broadcast -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Evaluator SignedPrep Routing
open BorderVNP.Cube Physical Physical.NativeAssignments Scatter Tally DiagonalTallyCellReports

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge) (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (S : SourceReports ar owners)
    (L : RawBroadcast ar → WireLayout (R+1) r link) (fixed : Block (R+1)) (header : RawBroadcast ar → List Bool)
    (pin : Fin d → Bool)

variable (pub : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Arg → Word w)
    (mac : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Bank w) (mem : ∀ c : RawBroadcast ar, HeaderExterior (L c) (header c) → Fin (R+1) → Memory w)

/-- The report scanner and argument launcher of one specified joint return.
All native registers and RAM addresses are obtained by splitting that return. -/
def broadcastReportCutAt (u : Fin (R+1)) {l : ReportLayout} {cells : List (ReportCell l)}
    (rows : ReportAssignments cells) (cursor : ReportCursor) (description : ℕ)
    (full : Σ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c) : Prop :=
  let v := (visitsEquiv id (pub full.1 full.2.1 u) (mac full.1 full.2.1 u) (reg full.1 full.2.1 u)
    (mem full.1 full.2.1 u)).symm (full.2.2 u)
  Nonempty (ReportArgumentCut v.reports rows cursor description)

variable (allowed : RawBroadcast ar → Prop)
    (checked : ∀ c : RawBroadcast ar, BroadcastPreparations ar id L header pub mac reg mem c → LocalRow.declarationInRange c ∧ allowed c)
    (honest : ∀ q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners,
      allowed (routeBroadcast ar owners q).val)
    (frames : ∀ c : CheckedBroadcast ar, allowed c.val → PreparationFrame G (L c.val) ar (decodedBroadcast ar c.val)
      (header c.val) pin (pub c.val) (mac c.val) (reg c.val) (mem c.val))
    (builders : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).Builders fixed id owners)
    (source : ∀ (c : CheckedBroadcast ar) (a : allowed c.val), (frames c a).SourceAgreement fixed S (builders c a))

local notation3 (prettyPrint := false) "joint" => allBroadcastPreparedEquiv G ar owners id S L fixed header pin
  pub mac reg mem allowed checked honest frames builders source


local notation3 (prettyPrint := false) "broadcast(" x ")" => routeBroadcast ar owners (Subtype.val x)

set_option maxHeartbeats 350000
set_option maxRecDepth 7500

/-- Decoding the full broadcast preserves the chronological report return.
The sparse launcher on its output and the chosen source tape are fitted to
that same preparation memory. -/
theorem allBroadcastPreparedEquiv_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v}) (reports : S.actual q.val)
    (u : Fin (R+1)) :
    let c := routeBroadcast ar owners q.val
    let raw := declaredWords ar owners (decodedBroadcast ar c.val) ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩
    let B := builders c (honest q.val) raw
    let a : Matching ar owners (decodedBroadcast ar c.val) raw.val := ⟨q.val,(decoded_routeBroadcast ar owners q.val).symm,rfl⟩
    let checkedRows : Subtype B.pins := ⟨a,((source c (honest q.val)).pins raw a).mpr q.property⟩
    let data := B.localRows checkedRows u
    broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
      ((joint).symm ⟨q,reports⟩) := by
  intro c raw B a checkedRows data
  let observed := broadcastReportCutAt ar id L header pub mac reg mem u (reports u) data.cursor data.description
  change observed ((joint).symm ⟨q,reports⟩)
  apply (congrArg observed (allBroadcastPreparedEquiv_restored G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports)).mpr
  have sourceCut := PreparationFrame.sourceEquiv_report_cut (G:=G) (L:=L (broadcast(q)).val) (ar:=ar) (decl:=decodedBroadcast ar (broadcast(q)).val)
    (header:=header (broadcast(q)).val) (pin:=pin) (pub:=pub (broadcast(q)).val) (mac:=mac (broadcast(q)).val) (reg:=reg (broadcast(q)).val) (mem:=mem (broadcast(q)).val)
    (id:=id) (owners:=owners) fixed S (frames (broadcast(q)) (honest q.val)) (builders (broadcast(q)) (honest q.val)) (source (broadcast(q)) (honest q.val))
    ⟨⟨q.val,(decoded_routeBroadcast ar owners q.val).symm⟩,q.property⟩ reports u
  dsimp only at sourceCut
  dsimp only [observed,broadcastReportCutAt]
  dsimp only [data,checkedRows,a,B,raw,c] at sourceCut ⊢
  exact sourceCut

/-- Both the initial cursor and the source-description width can be retained
with the fitted inputs when the control frame will subsequently supply their
physical addresses. -/
theorem allBroadcastPreparedEquiv_exists_reportCut
    (q : {v : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners // S.pins v})
    (reports : S.actual q.val) (u : Fin (R+1)) :
    ∃ cur desc, broadcastReportCutAt ar id L header pub mac reg mem u (reports u) cur desc
      ((joint).symm ⟨q,reports⟩) :=
  ⟨_,_,allBroadcastPreparedEquiv_reportCut G ar owners id S L fixed header pin pub mac reg mem
    allowed checked honest frames builders source q reports u⟩


end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalPrefixRuns

/-! # Native prefix runs on the original source, with its actual report tapes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeLedger
open VPVNP.BurstRAM Crossing Diagonal Diagonal.CellEntries DiagonalTallyAllocation DiagonalTallyCellReports RoutingISA
open TeamContraction.ProcessorSlots TeamContraction.JointHeader RoutingISA.Evaluator RoutingISA.SignedTaskArena
open CompactMachine CellMacro.Generator NativeAssignments

set_option autoImplicit false
set_option quotPrecheck false

variable {D n w : ℕ} {P : Type} {bits : P → ℕ} {N : Network D P bits}
    (sa : SignedTaskArena.Layout) {gen : Fragment IO} {reserve groups cap width : ℕ}
    (p : PositiveFields reserve sa.cube.n groups cap sa.cube.teams sa.dim width)
    {cell : N.Site → Fin sa.cube.cells}
    (id : TableEntry sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s → Fin sa.p.report.gadgets)
    (owner : Fin sa.cube.header.d → Fin sa.cube.teams)
    (a : Path N cell sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b sa.cube.h sa.cube.K sa.cube.s)
    (frame control fieldWidth bodyCap : ℕ) (A : Fin sa.cube.teams → StartupArena)
    (R : ReceivedRows (fun _ : Fin sa.cube.teams =>
      reportLayout sa.before sa.after frame control sa.p.parameters fieldWidth bodyCap sa.cube.stop) sa.cube.cells)
local notation3 (prettyPrint := false) "chart" f =>
  reportLayout sa.before sa.after f control sa.p.parameters fieldWidth bodyCap sa.cube.stop
local notation3 (prettyPrint := false) "native(" t "," u "," pr "," src "," cc "," h ")" =>
  PrefixFinishRun sa u pr control fieldWidth bodyCap id owner a (R.atLayout (congrArg (fun f => chart f) h)) t
    (R.tapesAtLayout (congrArg (fun f => chart f) h) (fun k => (reportAssignmentEquiv (R.cells k)).symm (src k)))
    (A t) (p.withSubtotals cc)

/-- A single real team and raw prefix admit the native finish setup on
their received tape at the true public frame. This is independent of which
proof identifies the allocated frame in the final candidate. -/
def OriginalPrefixRun (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool) : Prop :=
  ∃ h : frame=(u.pub 0).val,Nonempty (native(t,u,pr,src,cc,h))

/-- Select the genuine run at the assigned frame equality. -/
theorem originalPrefixRun_at (t : Fin sa.cube.teams) (u : PositiveTeam sa.id gen n w) (pr : u.Prefix)
    (src : ∀ k,ReportAssignments (R.cells k)) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (ok : OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t u pr src cc)
    (h : frame=(u.pub 0).val) : Nonempty (native(t,u,pr,src,cc,h)) := by
  obtain ⟨_,run⟩ := ok
  exact run

/-- Every canonical subtotal candidate obtains its execution certificate from
the source run on that same returned report and the same prepared prefix. -/
noncomputable def prefixRunsOfOriginalReturns
    (X : UncheckedCandidate sa.id gen n w sa.cube.teams sa.dim width)
    (proposal : NativeReports X.assigned → ∀ k,ReportAssignments (R.cells k))
    (original : ∀ (r : NativeReports X.assigned) cc t,
      OriginalPrefixRun sa p id owner a frame control fieldWidth bodyCap A R t (X.team r cc t)
        ((X.candidate r cc).1 t) (proposal r) cc)
    (fr : ∀ (ok : ∀ u c,c∈X.assigned u → c.Passing w n) cc t,
      frame=((X.team (canonicalReports X.assigned ok) cc t).pub 0).val)
    (ok : ∀ u c,c∈X.assigned u → c.Passing w n) (cc : Fin (sa.cube.teams*sa.dim*width) → Bool)
    (t : Fin sa.cube.teams) :
    let r := canonicalReports X.assigned ok
    native(t,X.team r cc t,(X.candidate r cc).1 t,proposal r,cc,fr ok cc t) := by
  let r := canonicalReports X.assigned ok
  exact Classical.choice (originalPrefixRun_at sa p id owner a frame control fieldWidth bodyCap A R
    t (X.team r cc t) ((X.candidate r cc).1 t) (proposal r) cc (original r cc t) (fr ok cc t))

end Cube.Physical.NativeLedger

end BorderVNP
end Computability
end OAI

end
