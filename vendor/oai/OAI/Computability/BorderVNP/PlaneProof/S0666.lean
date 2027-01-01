module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0658B
public import OAI.Computability.BorderVNP.PlaneProof.S0564
public import OAI.Computability.BorderVNP.PlaneProof.S0660
public import OAI.Computability.BorderVNP.PlaneProof.S0564B
public import OAI.Computability.BorderVNP.PlaneProof.S0654B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedCandidateReportGeometry

/-! # Original wire and cell records at a candidate's returned report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Crossing _root_.OAI.Computability.BorderVNP.Cube Physical MeanChoice GroupWeights LabelIndex Tally
open TeamContraction JointHeader LocalRow Transmission VPVNP.BurstRAM PackedHistoryCircuit
open Packing.CellAddresses Packing.CellAddressCircuit Packing.CellAddressPhysical Packing.RoutingOutputs
open VPVNP.VerifierNetwork Packing.Inherited Packing.BottomReports DiagonalTallyCellReports
open DiagonalTallyAllocation ReportDirectory DiagonalResidueRAM FiniteEvaluator GeometryFrameEncoding
open CellMacro.Generator Diagonal.ExternalSew.Fragments
open scoped Classical

set_option maxRecDepth 6100
set_option maxHeartbeats 1200000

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
local notation3 (prettyPrint := false) "report(" u ")" => reportLayout t.before t.after (base(u)) (ctl(u)) t.p.parameters t.p.siteWidth t.p.bodyCap t.cube.stop

variable {ep : Fin (R+1) → Arg → Word w} {em : Fin (R+1) → TeamOpcode.Macros w 8}
    {er : Fin (R+1) → Bank w} {out : Fin (R+1) → Memory w}

variable {N t cell recv size raw site origin state siteID edgeID portID F original live host hdr body factors bank slot}

/-- The physical signed report preserves the original cable rows and every
cell's supply count and receiving-bank pointer, including on a rejected proposal. -/
theorem CandidateReportPublication.reportGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride := by
  let v := site u
  have pinned := v.input
  rw [K.literal u] at pinned
  have native := v.receipt.native_entry t v.placement (f u) (K.old u) (origin u) t.cube.cables t.cube.cells
    K.pin K.subtotal v.fresh v.gates v.outputs v.width v.off v.ell v.control v.profile v.claims v.pad raw v.actual pinned
  have ctl := opening.2 u
  let init := readings v.published.val.2.2
  let written := readings v.receipt.history.dataInput
  have keep : CubeAllocation.HostRetention t.cube (base(u)) init written (readings (out u)) :=
    ⟨ctl.retained.primary,fun j hj h₀ h₁ => (ctl.retained.lower j hj h₀ h₁).trans (native.low j hj),ctl.retained.tables⟩
  have actual : readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))=init := by
    dsimp only [init]
    rw [v.actual]
  have retained := t.signed_report_words (team:=u.val) (offsets:=(tables(u)).ends) (ctl:=ctl(u))
    (live:=(tables(u)).livePairs) (ports:=d.teams*d.sites) (b:=b) host hdr advance report seed
    (ctl.frame.symm ▸ keep) (by simpa only [ctl.frame] using ctl.ready)
    (by simpa only [ctl.frame] using ctl.placement) alloc baseBank
  have keepOriginal : SignedTaskArena.ReportWords t (base(u))
      (readings (Packing.Directory.ISA.publish v.middle (base(u)) receiving (d.directory pp lp))) written
      (readings report.val.2.2) true := by
    rw [actual,←ctl.frame]
    exact retained
  have visible := published_routing_header pp lp (K.place u) geomHeader (K.low u) (K.reserve u)
  have hostPtr := (keep.open_frame 72 (by decide)).symm.trans ctl.placement.pointer
  have stop : origin u+5*t.cube.cables+t.cube.cells≤t.cube.header.header := by
    have cap := congrArg (fun h => h.header) v.input.geometry
    change t.cube.header.header=GeometryAdvice.Allocation.stop v.fresh v.profile.length v.gates v.outputs v.width w at cap
    rw [cap,located]
    dsimp only [v,GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense]
    dsimp only [TerminalCells.signedGridOutputCount,Packing.RoutingOutputs.count] at sized
    omega
  obtain ⟨scheduled,_,assignment⟩ := native.image
  have received := keepOriginal.returnedGeometry t N cell (fun v => Site.size (state v)) siteID edgeID portID F d pp lp
    (C.net u) C.codes C.widths (K.image u) (K.place u) (K.low u) (K.reserve u) stop visible
    (by rw [actual]; exact hostPtr) assignment
  refine ⟨retained,?_⟩
  rw [ctl.frame]
  exact received

/-- The same returned memory supplies both the fragment opened by the
native processor and the surviving wire, supply, and bank tables. -/
theorem CandidateReportPublication.reportFrameGeometry
    (K : CandidateReportPublication N t cell recv size raw site origin siteID portID F original live
      (outputs:=outputs) (x:=x) (b:=b) (gap:=gap))
    (C : CandidateReportCapacity N t cell recv size raw site origin state siteID edgeID portID F
      host hdr body factors bank slot (x:=x) (gap:=gap))
    {q : NativeAssignments.Routed (blocks:=t.cube.header.blocks) (K:=t.cube.K) (h:=t.cube.h)
      (b:=t.cube.b) (s:=t.cube.s) owns}
    (opening : CandidateReportOpening N t cell recv size raw site origin state host hdr body factors slot
      (ep:=ep) (em:=em) (er:=er) (out:=out) (b:=b) q)
    (u : Fin (R+1))
    (first : (site u).fresh=receiving+7*d.candidates)
    (located : origin u=GeometryAdvice.Allocation.dest (site u).fresh (site u).profile.length
      (site u).gates (site u).outputs (site u).width)
    (sized : TerminalCells.signedGridOutputCount t.cube.cables t.cube.cells d.entries (d.teams*d.sites) 37 0 ≤ (site u).outputs)
    (geomHeader : Header (base(u)) (origin u) t.cube.cables t.cube.cells d.entries (readings (site u).geometry))
    (advance : Returns controls (ep u) (em u) (er u) (out u))
    (report : Returns prepareCellReports (ep u) (em u) advance.val.2.1 advance.val.2.2)
    {L : ReportLayout} {cells : List (ReportCell L)} {cursor : ReportCursor} {banks : CellBanks.Layout} {description : ℕ}
    (seed : PreparedReportInput (ep u) advance.val.2.2 cells cursor description)
    (alloc : ReportAllocation t.before t.after banks L cells cursor) (baseBank : banks.bankStart=t.cube.cellBank) :
    let ram := readings report.val.2.2
    let fields := FragmentRows.Layout.fromFrame (ep u 0).val ram
    ScheduleClock.IssuedReportFrame t (ep u) report.val.2.2 (tables(u)).ends (ctl(u)) (d.directory pp lp).length ∧
    SignedTaskArena.ReportWords t (ep u 0).val (readings (site u).published.val.2.2)
      (readings (site u).receipt.history.dataInput) ram true ∧
      CableRows N cell edgeID portID fields.host ram ∧
      (∀ c : Fin t.cube.cells, ram (fields.supplied+c.val)=suppliedSize N cell c) ∧
      ∀ c : Fin t.cube.cells, ram (fields.host.cells+2*c.val+1)=t.cube.cellBank+c.val*t.cube.cellStride :=
  ⟨K.issuedFrameOnReturn C opening u first located sized geomHeader advance report seed alloc baseBank,
    K.reportGeometry C opening u located sized geomHeader advance report seed alloc baseBank⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRecordedOriginalHostSourceTerm

/-! # The original report before reading host cells -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term
open RoutingISA.Evaluator.SignedPrep

private def selectedReturn (sites exterior : Expr) : MetaM Expr := do
  let some selection ← whnfUntil (← inferType sites) ``PreparationFrame.SelectedLookupSites
    | throwError "expected the original selected frame and its sites"
  let stages := mkAppN (mkConst ``PreparationFrame.SelectedLookupSites.returnedSiteStages
    selection.getAppFn.constLevels!) (selection.getAppArgs ++ #[sites,exterior])
  forallBoundedTelescope (← inferType stages) (some 1) fun teams _ => do
    let observed := mkProj ``And 0 (mkAppN stages teams)
    let some existsSite ← whnfUntil (← inferType observed) ``Exists
      | throwError "missing the original reached site"
    let returned := mkAppN (mkConst ``Exists.choose_spec existsSite.getAppFn.constLevels!)
      (existsSite.getAppArgs.push observed)
    mkLambdaFVars teams (mkProj ``And 0 returned)

private def onReturnedTeams (reader returned : Expr) : MetaM Expr := do
  forallBoundedTelescope (← inferType returned) (some 1) fun teams property => do
    let some observed ← whnfUntil property ``CandidateSite.OnReturn
      | throwError "expected the complete native candidate return"
    let fields := observed.getAppArgs
    let start := fields.size-15
    -- The reader consumes the two charges before the final registers and RAM.
    let mut data := #[]
    for i in #[0,1,2,3,4,5,6,7,8,9,10,13,14,11,12] do
      let v := fields[start+i]!
      if 1 ≤ i && i ≤ 7 then
        if v.containsFVar teams[0]!.fvarId! then throwError "a common report word varies across teams"
        data := data.push v
      else data := data.push (← mkLambdaFVars teams v)
    return mkAppN reader (data.push returned)

/-- Apply the signed host reader to the same registered sites, their reported
exterior, the original writer operands, and the three reached report stages. -/
elab "applyOriginalHostOnReplay%" worker:term:max sites:term:max exterior:term:max
    "at" "[" values:term,* "]" : term => do
  let current ← elabTerm sites none
  let x ← elabTerm exterior none
  let read ← elabTerm (← `(originalHostAtSibling% $worker $sites)) none
  let inputs ← values.getElems.mapM fun v => elabTerm v none
  let returned ← selectedReturn current x
  onReturnedTeams (mkAppN read inputs) returned

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalCanonicalCandidateReplay

/-! # The report opening and full report family at the selected physical writer -/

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
local notation3 (prettyPrint := false) "opening(" z "," q "," rows ")" =>
  CandidateReportOpening N t cell recv size raw (site z) origin state host hdr body factors slot q
    (b:=b) (ep:=(rows).pub) (em:=(rows).macros) (er:=(rows).finalRegs) (out:=(rows).output)
local notation3 (prettyPrint := false) "test(" side ")" =>
  F.ReportTest (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site template count origin
    state siteID edgeID portID geom input original live host hdr body factors slot side
local notation3 (prettyPrint := false) "total" => count+t.cube.header.d.choose 2
local notation3 (prettyPrint := false) "assembled(" z "," q "," run ")" =>
  (∃ bank : Fin (R+1) → Fin d.entries → ℕ → Bool,
   ∃ digits : Fin (R+1) → ℕ → Fin t.p.report.gadgets → Fin t.p.report.countWidth → Bool,
     Nonempty (ReturnedCandidateReports N t cell recv size raw (site z) origin state siteID edgeID portID geom
       original live host hdr body factors bank (b:=b) (gap:=gap) slot (ep:=(run).pub) (em:=(run).macros)
       (er:=(run).finalRegs) (out:=(run).output) digits (outputs:=outputs) (x:=input z) q))

variable {nativeFrame : ℕ} {dst ib hb sb : Fin (R+1) → ℕ}
    {epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u)}
    {published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2}
    {endReg : HeaderExterior L header → Fin (R+1) → Bank w} {out : HeaderExterior L header → Fin (R+1) → Memory w}
    {events : HeaderExterior L header → Fin (R+1) → List (TeamRAM.Event w)}
    {W : ∀ x u, WriterHistory t.cube.n (selectorWidth t.cube.n t.cube.K t.cube.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u)}
    (picked : PreparationFrame.WriterProjection G L t.cube d pp lp representative
      (Fin.ofNat (t.cube.n+1) (readCode (t.cube.n+1) raw.1),fun pair j => readCode (t.cube.header.cap+1) (raw.2 pair j))
      group nativeFrame header
      pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F)

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- The opening test can read the canonical wiring and writer on the very
owned return under examination. -/
theorem PreparationFrame.ReportTest.opening_ofCanonical
    (handle : picked.CanonicalReportReplay fixed owns template t.id total (fun z q run => opening(z,q,run))) :
    test(.opening) := by
  exact picked.observeReportReplay fixed owns template t.id total (fun z q run => opening(z,q,run)) handle

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
/-- Reassemble the full report family at its original output registers and
memory using a handler on the chosen physical native writer. -/
theorem PreparationFrame.CandidateReportsOnReplay.ofCanonical
    (handle : picked.CanonicalReportReplay fixed owns template t.id total (fun z q run => assembled(z,q,run))) :
    F.CandidateReportsOnReplay (b:=b) (gap:=gap) (outputs:=outputs) fixed t N cell recv size raw positive site
      template count origin state siteID edgeID portID geom input original live host hdr body factors slot := by
  exact picked.observeReportReplay fixed owns template t.id total (fun z q run => assembled(z,q,run)) handle

end TeamContraction

end BorderVNP
end Computability
end OAI

end
