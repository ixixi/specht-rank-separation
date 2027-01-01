module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0621
public import OAI.Computability.BorderVNP.PlaneProof.S0583B
public import OAI.Computability.BorderVNP.PlaneProof.S0621B
public import OAI.Computability.BorderVNP.PlaneProof.S0544B
public import OAI.Computability.BorderVNP.PlaneProof.S0617
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCandidateAfterOwned

/-! # Private continuations of the selected header frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open _root_.OAI.Computability.BorderVNP.Cube Physical Tally MeanChoice GroupWeights LocalRow SignedPrep DiagonalTallyPacketEmit
open Crossing Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation ReportDirectory

variable {D w R X r teams pinsCount link inner n : ℕ} {Edge : Type} {G : Wiring R r teams pinsCount link inner n Edge}
    {L : WireLayout (R+1) r link} {header : List Bool} {pin : Fin pinsCount → Bool} (fixed : Block (R+1))
    (t : SignedTaskArena.Layout) {P A : Type} [Fintype P] [Fintype A] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin t.cube.cells) (recv : A → Fin t.cube.cells) (size : A → ℕ)
    {d : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ}
    {pub : HeaderExterior L header → Fin (R+1) → Arg → Word w}
    {mac : HeaderExterior L header → Fin (R+1) → TeamOpcode.Macros w 8}
    {reg : HeaderExterior L header → Fin (R+1) → Bank w} {mem : HeaderExterior L header → Fin (R+1) → Memory w}
    {initialBase receiving : ℕ} {pins : Fin (R+1) → Pins.Layout}
    {fields : HeaderExterior L header → (u : Fin (R+1)) → Pins.ProcessorFields (pins u)}
    {bf : Fin (R+1) → BroadcastFrame} {guess : Fin (R+1) → ℕ → Bool} {I : Type*} [Fintype I]
    {resides : I → Fin t.cube.cells} {key : I ↪ ℕ} {sizes : I → ℕ}
    {representative : ℕ → Fin (R+1)} {group : Fin t.cube.header.d → Fin (R+1)}
    (raw : Broadcast t.cube.n t.cube.header.d t.cube.header.cap) (positive : 0<t.cube.header.d)
    (site : ∀ z u, CandidateSite (X:=X) t.cube d pp lp raw representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      group initialBase receiving (pins u) (fields z u) (bf u) (guess u) (pub z u) (mac z u) (reg z u) (mem z u)
      resides key sizes N cell recv size)
    (F : PreparationFrame G L t.cube
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun p j => readCode (t.cube.header.cap+1) (raw.2 p j))
      header pin pub mac reg mem)
    (template : Frame) (count : ℕ) (origin : Fin (R+1) → ℕ)
    {cb lb widthO outputs ns np : ℕ} {σ : Type} [Fintype σ] (state : N.Site → Packing.Inherited.Site)
    (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin t.cube.cables) (portID : P ↪ Fin np)
    (geom : Fields ns t.cube.cables np t.cube.cells cb lb widthO σ)
    (input : HeaderExterior L header → Fin (R+1) → σ → Bool)
    (original : Fin d.entries → N.Site) (live : Fin (d.teams*d.sites) → P)
    (host : Fin d.entries → Fin t.cube.cells) (hdr : Fin d.entries → BundleHeader)
    (body factors : Fin d.entries → List CellSparse.Factor) {b gap : ℕ}
    (slot : LiveBit N cell ↪ Slot t.cube.n t.cube.header.d t.cube.header.blocks (t.cube.h*t.cube.b))

local notation3 (prettyPrint := false) "decl" => Prod.mk (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1))
  (fun (p : Sym2 (Fin t.cube.header.d)) (j : Fin (t.cube.n+1)) => readCode (t.cube.header.cap+1) (raw.2 p j))
local notation3 (prettyPrint := false) "label" => meanPackedLabel N cell recv size (List.finRange t.cube.cells)
  t.cube.n t.cube.header.d positive
local notation3 (prettyPrint := false) "owns" => greedyOwner R t.cube.b t.cube.s label recv size
local notation3 (prettyPrint := false) "frozen" => fun j : Fin d.entries => physicalBundle (hdr j) (body j) (factors j) (fun _ => false)
local notation3 (prettyPrint := false) "ctl(" u ")" => controlsBase (origin u) t.cube.cables t.cube.cells d.entries (d.teams*d.sites)
local notation3 (prettyPrint := false) "report(" x "," u ")" => reportLayout t.before t.after x (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop
local notation3 (prettyPrint := false) "source" => routedSourceReports t.cube N cell owns slot label
  (fun u => report(initialBase,u)) host frozen (fun c => suppliedSize N (fun v => (cell v).val) c)
  (fun c => guessedSize N (fun v => (cell v).val) c+siteSize N (fun v => (cell v).val) c (fun v => ((state v).size)))
local notation3 (prettyPrint := false) "total" => count+t.cube.header.d.choose 2

/-- All original report data issued by every physical replay and its actual
ownership scan. This is the input to both the report-path builder and the
per-source finish on the selected frame. -/
abbrev PreparationFrame.CandidateReportsOnReplay : Prop :=
  ∀ operands : SharedWords t.cube decl, let z := F.replay fixed operands
      ∀ (H : Fin (R+1) → TeamHistory w)
        (delivery : ReturnedDelivery G pin z.1.val L F.dataDir F.privatePlacement F.livePlacement F.cellOwner
          F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
        delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
        (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
        (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
          (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
        ∀ (q : Matching t.cube owns decl (delivery.receivedRows F.rows F.group))
          (endRows : TeamRows.Returns (Fin (R+1)) t.cube w),
          OwnedHandoff delivery F.rows (F.source z.1) t.cube decl F.group template t.id total endRows →
          ObservedOwned t.cube decl F.group endRows owns (delivery.receivedRows F.rows F.group) q.val →
          ∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
          ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
            Nonempty (ReturnedCandidateReports N t cell recv size raw (site z.1) origin state siteID edgeID portID geom
              original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=endRows.pub) (em:=endRows.macros)
              (er:=endRows.finalRegs) (out:=endRows.output) digits (outputs:=outputs) (x:=input z.1) q.val)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- For the very frame recovered from every real exterior, consume the
geometry and checked candidate report inputs on the observed owned state.
This supplies the continuation required by the fixed-broadcast builder. -/
theorem PreparationFrame.afterOwnedFromSites
    (reached : F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
      state siteID edgeID portID geom input original live host hdr body factors slot) :
    F.AfterOwned t fixed label recv size template count source := by
  intro operands z H delivery table row writers actual guesses data q endRows handoff seen
  obtain ⟨bank,digits,⟨available⟩⟩ := reached operands H delivery table row writers actual guesses data q endRows handoff seen
  let anchor := (F.replay fixed operands).1
  have run := available.paths N t cell recv size raw (site anchor) origin state siteID edgeID portID geom original live
    host hdr body factors bank slot digits
  have chart : (fun u : Fin (R+1) => report((pub anchor u 0).val,u))=fun u : Fin (R+1) => report(initialBase,u) := by
    funext u
    rw [(site anchor u).origin]
  rw [chart] at run
  exact run

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedWriterGuardTerm

/-! # Reading the two native guards from the observed signed writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term TeamContraction.ProcessorSlots

/-- Match the parameters observable directly in the boot and signed scan.
Larger computed expressions in these types are already specified by those
parameters, so the application needs no search for them. -/
private def scanFields (model actual : Expr) : Array (FVarId × Expr) :=
  (model.getAppArgs.zip actual.getAppArgs).filterMap fun (p,v) =>
    if p.isFVar then some (p.fvarId!,v) else none

private def writerHead (stated : Expr) (name : Name) : MetaM Expr := do
  let some head ← whnfUntil stated name | throwError "expected a physical {name}"
  return head

private def levelPairs (model actual : Expr) : List (Name × Level) :=
  (model.getAppFn.constLevels!.zip actual.getAppFn.constLevels!).filterMap fun (lhs,rhs) =>
    match lhs with
    | .param n => some (n,rhs)
    | _ => none

/-- Apply the two native guard checks using the indices carried by the
actual returned writer and its originating boot. The operands are the
entry identifier, boot, guess, profile, proof of its spelling, observed
scan, positive header width, returned prefix and agreement on the guess. -/
syntax (name := returnedWriterGuard) "returnedWriterGuard% " term:max term:max term:max term:max term:max term:max
  term:max term:max term:max : term

elab_rules : term
  | `(returnedWriterGuard% $id $boot $g $prof $spelling $observed $hd $pfx $chosen) => do
    let caller ← getLCtx
    let callerInstances ← getLocalInstances
    let explicitInput (arg : Syntax) (expected : Option Expr) : TermElabM Expr :=
      withLCtx caller callerInstances (elabTerm arg expected)
    let node ← explicitInput boot none
    let source ← explicitInput observed none
    let nodeType ← writerHead (← inferType node) ``BootedPinStart
    let sourceType ← writerHead (← inferType source) ``ReturnedWriterScan
    let decl ← getConstInfo ``BootedPinStart.published_returned_scan_checks
    forallTelescope decl.type fun ps _ => do
      let mut fields := #[]
      let mut universes := []
      for param in ps do
        let name ← param.fvarId!.getUserName
        if name == `B || name == `source then
          let actual := if name == `B then nodeType else sourceType
          let model ← writerHead (← inferType param) actual.getAppFn.constName?.get!
          fields := fields ++ scanFields model actual
          universes := levelPairs model actual ++ universes
      let levels ← decl.levelParams.mapM fun n => do
        let some (_,u) := universes.find? (·.1 == n)
          | throwError "the returned scan does not determine universe {n}"
        return u
      let mut op := Lean.mkConst decl.name levels
      let mut ty ← inferType op
      for param in ps do
        let name ← param.fvarId!.getUserName
        let dom := ty.bindingDomain!
        let value ← match name with
          | `B => pure node
          | `source => pure source
          | `id => explicitInput id none
          | `g => explicitInput g none
          | `profile => explicitInput prof none
          | `spelling => explicitInput spelling (some dom)
          | `hd => explicitInput hd none
          | `code => explicitInput pfx none
          | `chosen => explicitInput chosen none
          | _ => do
            let some (_,v) := fields.find? (·.1 == param.fvarId!)
              | throwError "the returned writer leaves input {name} undetermined"
            pure v
        op := mkApp op value
        ty := ty.bindingBody!.instantiate1 value
      return op

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalIssuedHeaderAtRoster

/-! # Dependent native data on the original issued header -/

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

variable (data : (x : {ext // PositiveExterior G args pin w ext}) →
    PinStart.JointPrefix id (fun i => (B x i).start) → Fin (R+1) →
    (fields : PositiveFields reserve axes groups cap (R+1) dim tally) →
    fields.bits = observed L x.val fixed → Type)

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Each issued team carries native data indexed by its recovered header and
the observation of those bits on the original positive exterior. -/
noncomputable def PreparedHistoryDecoder.OriginalRouteHeaderData : Type :=
  (f : _) → (u : Fin (R+1)) →
    let z := routedBareTuple routed f
    let fields := issuedHeader routed f
    data z.1 z.2 u fields (routedBareTuple.observed routed f fixed).symm

set_option maxRecDepth 6500 in
set_option maxHeartbeats 1200000 in
/-- Apply the physical source to the actual header and observation supplied
by this roster's inverse, before any report or subtotal is tested. -/
noncomputable def PreparedHistoryDecoder.collectOnRouteHeaders
    (source : ∀ x active u (fields : PositiveFields reserve axes groups cap (R+1) dim tally)
      (seen : fields.bits = observed L x.val fixed), data x active u fields seen) :
    decoder.OriginalRouteHeaderData limit burst privateSize core roster taskBase routed data :=
  fun f u =>
    let z := routedBareTuple routed f
    source z.1 z.2 u (issuedHeader routed f) (routedBareTuple.observed routed f fixed).symm

end TeamContraction.ProcessorSlots.BootedPinStart

end BorderVNP
end Computability
end OAI

end
