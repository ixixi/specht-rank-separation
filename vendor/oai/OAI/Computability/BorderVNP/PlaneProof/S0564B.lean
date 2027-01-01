module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0557
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0482B
public import OAI.Computability.BorderVNP.PlaneProof.S0475B
public import OAI.Computability.BorderVNP.PlaneProof.S0553B
public import OAI.Computability.BorderVNP.PlaneProof.S0557B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPaidReturnedSparseFields

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Paying honest sparse rows using their actual ordered source spans -/

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.Evaluator RoutingISA.SparseExterior RoutingISA.CompactMachine
open Cube.Physical DiagonalTallyCellReports DiagonalTallyAllocation CellSparse
open scoped Classical
set_option maxHeartbeats 1400000

variable {D R r literalWidth link V g edges entries desc w : ℕ}
    (arena : SignedTaskArena.Layout) (N : Network D (FreeBlock R V) (fun _ => g))
    (cell : N.Site → Fin arena.fragments.cells) (edgeID : N.Edge ↪ Fin edges)
    (head base : ℕ) (old : Memory w) (actual : Fin arena.fragments.cells → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g) (pp lp : ℕ → ℕ × ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
    {description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    (banks : CellBanks.Layout) (alloc : ReportAllocation arena.before arena.after banks l cs q)
    (seed : PreparedReportInput pub m cs q description)
    (header : CellPacket.WordsAt (readings m) l.headers (cs.flatMap ReportCell.headerWords))
    (run : Returns prepareCellReports pub mac s m)
local notation3 (prettyPrint := false) "mem" => readings run.val.2.2
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings run.val.2.2)
local notation3 (prettyPrint := false) "supplied" => fun n : ℕ => mem ((f).supplied+n)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "publication" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))
local notation3 (prettyPrint := false) "chosen" => (assignedReportReturnEquiv seed mac s).symm run

open RoutingISA.FragmentRows
set_option maxRecDepth 7200

include place alloc header in
/-- Before the full argument is available, the report's actual publication already proves
ordered spans. A proposed-row budget may use them to pay the genuine sparse row constructor. -/
theorem paid_returned_sparse_fields (fits : (f).Fits w mem) (hCells : arena.fragments.cells=(f).cells)
    (e : SparseEmission arena f run.val.2.2 fits hCells) {team offsets ctl live ports : ℕ}
    (src : ReportAssignments cs) (returned : (assignedReportReturnEquiv seed mac s).symm run=src)
    (host : Fin cs.length → Fin arena.fragments.cells)
    (bankStart : banks.bankStart=arena.cube.cellBank) (stride : banks.stride=arena.cube.cellStride)
    (wiring : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin arena.fragments.cells, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1≤(pp j.val).2)
    (bases : ∀ v : Fin arena.fragments.cells, mem ((f).host.cells+2*v.val+1)=arena.cube.cellBank+v.val*arena.cube.cellStride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp arena.cube.cellBank arena.cube.cellStride
      input ends (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (len : ((dir).directory pp lp).length<2^w)
    (words : ∀ j : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[j.val].words, x<2^w)
    (ptr : mem (head+8)=publication (head+8)) (total : mem (head+9)=publication (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=publication addr)
    {n : ℕ} (packet : Fin cs.length → CellSparse.Directory) (pw : Fin cs.length → ℕ)
    (hn : 1≤n) (hw : 0<w) (hw' : w≤n) (window : arena.p.scratchStride=SignedTaskArena.scratchWindow n) :
    let R := arena.controlRows team head offsets ctl live ports
    let count := R.toLayout.before (readings e.output) arena.cube.cells
    let proposed := fun i : Fin cs.length => src.val.get (Fin.cast src.length.symm i)
    ∀ (roster : count=cs.length),
    (∀ i : Fin count, (host (Fin.cast roster i)).val=RoutingISA.TypedTaskBuilder.globalCell R.toLayout (readings e.output) i.val) →
    (∀ i, let c := host i; let r := proposed i
      c.val=r.number ∧ actual c=run.val.2.2 ∧ mem ((f).host.cells+2*c.val+1)=r.external ∧ supplied c.val=r.supplied) →
    ((∀ i, SparseExterior.Ordered (supplied (host i).val) 0
        (spans ((f).stream mem) data (host i).val)) →
      ∀ i, let c := host i; let rr := proposed i
      let field : SparseExterior.Field := ⟨rr.supplied,spans ((f).stream mem) data c.val,rr.bits⟩
      (CompactFrame.pack w (Packet.input (packet i) (pw i) field.bytes)).length≤TeamScales.width n (1/2)) →
    ∃ rows : (j : Fin count) → SparseCell arena f run.val.2.2 data j.val,
      (∀ j,(rows j).number=host (Fin.cast roster j) ∧ (rows j).tail=(proposed (Fin.cast roster j)).bits) ∧
      ∀ i : Fin cs.length, let c := host i
        ((e.globalCells (team:=team) (frame:=head) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports)
          rows c.val).field).values=
            List.ofFn (Placement.endSupply N cell c edgeID finProdFinEquiv.toEmbedding bank ends)++(proposed i).bits := by
  intro R count proposed roster order owned pay
  have sorted (i : Fin cs.length) := (published_report_spans (entries:=entries) (desc:=desc) N cell edgeID head base old
    run.val.2.2 actual hg room pp lp arena.cube.cellBank arena.cube.cellStride place input ends (host i)
    (proposed i).bits wiring counts privateAfter bases read original apart len words ptr total kept).1
  exact returned_sparse_fields (entries:=entries) (desc:=desc) arena N cell edgeID head base old actual hg room
    pp lp place input ends banks alloc seed header run fits hCells e src returned host bankStart stride wiring counts
    privateAfter bases read original apart len words ptr total kept packet pw hn hw hw' window roster order owned (pay sorted)

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalRoutedCallRows

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Reading the routed source row through its actual global call ordinal -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM Crossing CellDispatch CellMacro.Generator BorderVNP.Cube Physical Physical.NativeAssignments
open DiagonalTallyCellReports ReportDirectory
open scoped Classical

variable {R J : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Label (ar.n+1) ar.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin ar.cells) (bodies : Fin J → ReportBundle)
    (supplied wires : ℕ → ℕ) (q : Routed (b:=ar.b) (s:=ar.s) owners)
local notation3 (prettyPrint := false) "routed" => routedReceivedRows ar owners label charts home bodies supplied wires q
local notation3 (prettyPrint := false) "own" => fun c => owners q.1 (label c (chosen ar.b ar.s q.1))
local notation3 (prettyPrint := false) "bank" => fun c => ar.cellBank+c*ar.cellStride

/-- All fields of an original routed cell are fixed by its actual global
ordinal, including its empty initial report digits and exact per-cell sidecars. -/
theorem routedReceivedRow (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    ((routed).cells u).get i =
      sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false) ((routed).order ⟨u,i⟩).val := by
  let old := ((routed).cells u).get i
  let src := sourceCell (charts u) home bodies bank supplied wires (fun _ _ _ => false)
  have mem := List.get_mem ((routed).cells u) i
  change old ∈ ((List.range ar.cells).filter fun c => decide (routedOwnerWord ar owners label q c=u.val)).map src at mem
  obtain ⟨n,_,e⟩ := List.mem_map.mp mem
  have key : n=((routed).order ⟨u,i⟩).val :=
    (congrArg ReportCell.number e).trans ((routed).number u i)
  exact e.symm.trans (congrArg src key)

/-- An actual post-builder owner table for the selected cube gives an occupied
dispatch entry for every source row of the native preparing equivalence. -/
theorem routedDispatch {w n : ℕ} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {gen : Fragment IO}
    (S : Fin (R+1) → PositiveTeam id gen n w) (p : ∀ u,(S u).Prefix) (calls : ℕ)
    (table : ∀ u, OwnerTable (S u).pub ((S u).postMemory (p u)) ⟨u.val,calls,ar.cells⟩ (PositiveTeam.ownerWord own))
    (u : Fin (R+1)) (i : Fin ((routed).cells u).length) :
    let c := (routed).order ⟨u,i⟩
    let f := Frame.ofMemory (S u).pub ((S u).postMemory (p u))
    c.val<f.count ∧ readings ((S u).postMemory (p u)) (f.address c.val)=f.team := by
  intro c f
  have owns := receivedSourceRows_owner charts home bodies own (routedOwnerWord ar owners label q)
    (routedOwnerWord_at ar owners label q) bank supplied wires (fun _ _ _ _ => false) u i
  have word := (table u).atRow c.val c.isLt
  rw [PositiveTeam.ownerWord,dite_eq_left c.isLt] at word
  have same : f=⟨u.val,calls,ar.cells⟩ := (table u).frame
  rw [same]
  exact ⟨c.isLt,word.trans (congrArg Fin.val owns)⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOneReportSourceWords

/-! # Source words for one returned report and the other teams' host copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Physical.NativeAssignments.ReceivedRows

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses
open RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep FiniteEvaluator
open Diagonal.ExternalSew Diagonal.ExternalSew.Fragments DiagonalTallyCellReports DiagonalTallyAllocation
open scoped Classical

variable {D R r t link tiles g ne np C teams w : ℕ}
    {l : Fin teams → ReportLayout} (roster : ReceivedRows l C)
    (N : Network D (FreeBlock R tiles) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin ne) (portID : FreeBlock R tiles ↪ Fin np)
    (hg : 0<g) (space : r*(2*t+R*link)≤tiles*g) (lp : ℕ → ℕ × ℕ)
    (origin stride : ℕ) (input : FreePort R r t → Bool) (ends : Bool → LiveBit N cell → Bool)
    {pub : Fin teams → Arg → Word w} {mac : Fin teams → TeamOpcode.Macros w 8}
    {s : Fin teams → Bank w} {m : Fin teams → Memory w}
    (a : CubeArena.Layout) (H : Fin teams → OpenSuffix.Inputs)
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}
    {q : ReportCursor} {description : ℕ}
local notation3 (prettyPrint := false) "src" c => (roster.order.symm c).1

/-- Other teams' native host copies already supply the endpoints and literals
needed to fit this team's reported rows. They need no local report choices. -/
theorem sourceWords_one_report (u : Fin teams) (cut : ReportsThrough (pub u) (mac u) (s u) (m u))
    (placement : LivePlacement N cell edgeID portID lp)
    (ready : ∀ v, OpenSuffix.Ready (H v) (pub v 0).val (readings (m v)) w)
    (placed : OpenSuffix.Placement (H u) a pre (pub u 0).val (readings (m u)))
    (alloc : ReportAllocation pre post banks (l u) (roster.cells u) q)
    (seed : PreparedReportInput (pub u) cut.controls.val.2.2 (roster.cells u) q description)
    (base : banks.bankStart=origin) (step : banks.stride=stride)
    (widths : ∀ i : Fin (roster.cells u).length,
      ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩))
    (source : SourceWords N cell edgeID portID hg space lp origin stride input ends
      (fun c => OpenSuffix.hostImage (pub (src c) 0).val (readings (m (src c))))) :
    ∃ memories : Fin teams → Memory w, memories u=cut.reports.val.2.2 ∧
      (∀ v, v≠u → readings (memories v)=OpenSuffix.hostImage (pub v 0).val (readings (m v))) ∧
      SourceWords N cell edgeID portID hg space lp origin stride input ends
        (fun c => readings (memories (src c))) := by
  classical
  have copies (v : Fin teams) : ∃ out : Memory w, readings out=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    obtain ⟨_,_,out,_,_,_,_,eq⟩ := HostScatter.run_fromFrame (pub v) (mac v) (s v) (m v)
      (ready v).host (ready v).frameRoom (ready v).headerRoom
    exact ⟨out,eq⟩
  let mem (v : Fin teams) := if v=u then cut.reports.val.2.2 else (copies v).choose
  have same : mem u=cut.reports.val.2.2 := by simp [mem]
  have other (v : Fin teams) (h : v≠u) :
      readings (mem v)=OpenSuffix.hostImage (pub v 0).val (readings (m v)) := by
    simpa [mem,h] using (copies v).choose_spec
  refine ⟨mem,same,other,?_⟩
  apply SourceWords.protected N cell edgeID portID hg space lp origin stride input ends source placement
  intro c j small
  obtain ⟨⟨v,i⟩,rfl⟩ := roster.order.surjective c
  simp only [Equiv.symm_apply_apply]
  by_cases h : v=u
  · subst v
    rw [same]
    have b := (alloc.receiving ((roster.cells u).get i) (List.get_mem _ _)).1
    rw [CellBanks.Layout.bank,base,step,roster.number] at b
    have within := small.trans_eq (widths i).symm
    have kept := cut.report_host_word a (H u) (ready u) placed alloc seed i ⟨j,within⟩
    change (roster.cells u)[i.val].external=origin+(roster.order ⟨u,i⟩).val*stride at b
    rwa [b] at kept
  · exact congrFun (other v h) _

end Cube.Physical.NativeAssignments.ReceivedRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalOwnerReplayTerm

/-! # Reading the original writer on an observed returned history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open Lean Meta Elab Term

private def replayParameters (proof : Expr) (head : Name) : TermElabM (NameMap Expr) := do
  let some application ← whnfUntil (← inferType proof) head |
    throwError "expected {head} on the opened history"
  let info ← getConstInfo head
  forallTelescope info.type fun parameters _ => do
    let mut fields : NameMap Expr := {}
    for parameter in parameters, value in application.getAppArgs do
      fields := fields.insert (← parameter.fvarId!.getUserName) value
    return fields

private def replayParameter (fields : NameMap Expr) (name : Name) : TermElabM Expr := do
  let some value := fields.find? name | throwError "missing reached owner parameter {name}"
  return value

/-- Apply the shared writer replay with the gate identifiers and row count from the actual
handoff, and the owner and routed assignment from its original observation. -/
elab "reachedSharedOwner% " selected:term:max exterior:term:max history:term:max delivery:term:max
    tableEq:term:max rowEq:term:max writer:term:max substitution:term:max handoff:term:max seen:term:max : term => do
  let projection ← elabTerm selected none
  let some frame ← whnfUntil (← inferType projection) ``PreparationFrame.WriterProjection |
    throwError "expected the original writer projection"
  let hand ← elabTerm handoff none
  let observation ← elabTerm seen none
  let issued ← replayParameters hand ``OwnedHandoff
  let observed ← replayParameters observation ``ObservedOwned
  let replay := Lean.mkConst ``PreparationFrame.WriterProjection.owned_replay frame.getAppFn.constLevels!
  let original := mkAppN replay (frame.getAppArgs.push projection)
  let inputs := #[← replayParameter observed `owners, ← replayParameter issued `template,
    ← replayParameter issued `id, ← replayParameter issued `count, ← elabTerm exterior none,
    ← elabTerm history none, ← elabTerm delivery none, ← elabTerm tableEq none, ← elabTerm rowEq none,
    ← elabTerm writer none, ← elabTerm substitution none, ← replayParameter observed `q,
    ← replayParameter issued `F, hand, observation]
  return mkAppN original inputs

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalProjectedReportObservation

/-! # Report observations on the canonical writer of an actual replay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout Routing RoutingISA RoutingISA.Transmission RoutingISA.Evaluator
open BorderVNP.Cube Physical Tally SharedRows PackedHistoryCircuit
open BorderVNP.Cube.Scatter TeamRows Scatter.Assignment SignedPrep

variable {R r t d link inner n w : ℕ} {Edge : Type} (G : Wiring R r t d link inner n Edge)
    (wire : WireLayout (R+1) r link) (ar : CubeArena.Layout) (D : Packing.Directory.Layout)
    (pp lp : ℕ → ℕ × ℕ) (owner : ℕ → Fin (R+1)) (decl : LengthDeclaration ar.n ar.header.d)
    (group : Fin ar.header.d → Fin (R+1)) (frame : ℕ) (header : List Bool) (len : header.length=wire.header)
    (pin : Fin d → Bool) (guess : Fin (R+1) → ℕ → Bool) (dst ib hb sb : Fin (R+1) → ℕ)
local notation "X" => HeaderExterior wire header
local notation "entries" => List.length (D.directory pp lp)
local notation "rows" => ar.sharedRows frame (Fin.val (Prod.fst decl)) entries
local notation "tab" => ar.table frame (entries+ar.header.d.choose 2)
local notation "row" => RouteRecords.combinedRow (D.directory pp lp) owner ar.header.blocks ar.K ar.h decl group
local notation "PL" u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "BF" u => G.transferFrame u wire.header (dst u)

variable (pub : HeaderExterior wire header → Fin (R+1) → Arg → Word w) (mac : HeaderExterior wire header → Fin (R+1) → TeamOpcode.Macros w 8)
    (reg : HeaderExterior wire header → Fin (R+1) → Bank w) (mem : HeaderExterior wire header → Fin (R+1) → Memory w)
    (epoch : ∀ x u, Returns epochPlacement (pub x u) (mac x u) (reg x u) (mem x u))
    (published : ∀ x u, Returns Packing.Directory.ISA.program (pub x u) (mac x u)
      (epoch x u).val.2.1 (epoch x u).val.2.2)
    (endReg : HeaderExterior wire header → Fin (R+1) → Bank w) (out : HeaderExterior wire header → Fin (R+1) → Memory w)
    (events : HeaderExterior wire header → Fin (R+1) → List (TeamRAM.Event w))
    (W : ∀ x u, WriterHistory ar.n (selectorWidth ar.n ar.K ar.h) (pub x u) (mac x u)
      (published x u).val.2.1 (published x u).val.2.2 (events x u) (endReg x u) (out x u))

variable {G wire ar D pp lp owner decl group frame header pin guess dst ib hb sb pub mac reg mem
  epoch published endReg out events W}

variable (F : PreparationFrame G wire ar decl header pin pub mac reg mem)
    (fixed : Block (R+1))
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (template : DiagonalTallyPacketEmit.Frame) (eid : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ) (count : ℕ)
    (test : HeaderExterior wire header → NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners → TeamRows.Returns (Fin (R+1)) ar w → Prop)

/-- An observation on the actual matching route and the original joint return from the owner scan. -/
abbrev PreparationFrame.ObservedReportReplay : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire F.dataDir F.privatePlacement F.livePlacement F.cellOwner
        F.origin F.stride H (fun u => G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))),
      delivery.table=F.tab → delivery.row=F.row → SharedWriters delivery F.rows (F.source z.1) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (F.inputBase u) (F.columnBase u) (F.referenceBase u))
        (F.guess u) (H u).initial) → delivery.receivedRows F.rows F.group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows F.rows F.group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery F.rows (F.source z.1) ar decl F.group template eid count endRows →
        ObservedOwned ar decl F.group endRows owners (delivery.receivedRows F.rows F.group) q.val →
        test z.1 q.val endRows

variable {F}
local notation3 (prettyPrint := false) "writerProjection" => PreparationFrame.WriterProjection G wire ar D pp lp owner decl group frame header
  pin guess dst ib hb sb pub mac reg mem epoch published endReg out events W F
local notation3 (prettyPrint := false) "payload(" x ")" => (fun u => readings (W x u).sharedInput)

/-- The same report observation, with the directory, registers, writer input, and symbol
frame of the physically selected writer available to its handler. -/
abbrev PreparationFrame.WriterProjection.CanonicalReportReplay (_picked : writerProjection) : Prop :=
  ∀ operands : SharedWords ar decl, let z := F.replay fixed operands
    ∀ (H : Fin (R+1) → TeamHistory w)
      (delivery : ReturnedDelivery G pin z.1.val wire D pp lp owner ar.cellBank ar.cellStride H
        (fun u => G.pinLayout u (ib u) (hb u) (sb u))),
      delivery.table=tab → delivery.row=row → SharedWriters delivery rows (payload(z.1)) →
      (∀ u, (H u).pub=pub z.1 u ∧ (H u).macros=mac z.1 u ∧ (H u).history.val.2=(z.2 u).val.2) →
      (∀ u, Pins.SubstitutionAt (G.pinLayout u (ib u) (hb u) (sb u)) (guess u) (H u).initial) →
      delivery.receivedRows rows group=operands.val →
      ∀ (q : Matching ar owners decl (delivery.receivedRows rows group))
        (endRows : TeamRows.Returns (Fin (R+1)) ar w),
        OwnedHandoff delivery rows (payload(z.1)) ar decl group template eid count endRows →
        ObservedOwned ar decl group endRows owners (delivery.receivedRows rows group) q.val →
        SymbolFrame rows ((payload(z.1)) 0) ar.header.blocks ar.K ar.h decl group →
        test z.1 q.val endRows

set_option maxHeartbeats 1800000 in
/-- Use the selected writer on precisely the original replay, matching assignment
and owner return. This single transport applies to opening, delivery and launch as
well as to the assembled report family. -/
theorem PreparationFrame.WriterProjection.observeReportReplay (picked : writerProjection)
    (checked : picked.CanonicalReportReplay fixed owners template eid count test) :
    F.ObservedReportReplay fixed owners template eid count test := by
  intro operands z H delivery tableAt rowAt writer returned substituted selected q endRows active seen
  obtain ⟨actual,tableEq,rowEq,writes,readEq,handoff,observed,_sameDelivery,pinned,symbols⟩ :=
    picked.owned_replay z.1 H delivery tableAt rowAt writer substituted active seen
  let matching : Matching ar owners decl (actual.receivedRows rows group) :=
    ⟨q.val,q.property.1,q.property.2.trans readEq.symm⟩
  exact checked operands H actual tableEq rowEq writes returned pinned (readEq.trans selected) matching
    endRows handoff observed symbols

end TeamContraction

end BorderVNP
end Computability
end OAI

end
