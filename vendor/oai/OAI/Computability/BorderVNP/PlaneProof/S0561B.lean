module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0553
public import OAI.Computability.BorderVNP.PlaneProof.S0526B
public import OAI.Computability.BorderVNP.PlaneProof.S0543B
public import OAI.Computability.BorderVNP.PlaneProof.S0549B
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0535B
public import OAI.Computability.BorderVNP.PlaneProof.S0553B
public import OAI.Computability.BorderVNP.PlaneProof.S0510B
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0423B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalVisitedReportWidths

/-! # Recovering each returned sparse tail width on the local report owner scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator TypedTaskBuilder DiagonalTallyAllocation

variable {w description : ℕ} {l : ReportLayout} {cs : List (ReportCell l)} {q : ReportCursor}
    {pub : Arg → Word w} {m : Memory w} {mac : TeamOpcode.Macros w 8} {s : Bank w}
    {pre : BeforeTasks} {post : AfterTasks} {banks : CellBanks.Layout}

/-- The real signed report return published the unfilled row's tail width at
its original global number for every choice of its count and use bits. -/
theorem returned_report_width (alloc : ReportAllocation pre post banks l cs q)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) (i : Fin cs.length) :
    readings ret.val.2.2 (l.tailWidths+cs[i].number)=cs[i].tailWidth := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let j : Fin chosen.val.length := ⟨i.val,i.isLt.trans_eq chosen.length.symm⟩
  have actual := returned_report_binding alloc seed ret j
  have same := chosen.row_eq i
  have ordinal := congrArg ReportCell.number same
  have number : chosen.val[j].number=cs[i].number := ordinal
  have width : chosen.val[j].tailWidth=cs[i].tailWidth :=
    (congrArg ReportCell.tailWidth same).trans (ReportCell.withTape_tailWidth ..)
  exact (congrArg (fun k => readings ret.val.2.2 (l.tailWidths+k)) number.symm).trans (actual.width.trans width)

/-- The word indexed by an owned global number on the actual report return
holds the width of the selected source row. -/
theorem returned_owned_width (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (atCell : ℕ → ReportCell l)
    (numbers : ∀ c, (atCell c).number=c) (csEq : cs=visitedReportRows layout raw atCell)
    (alloc : ReportAllocation pre post banks l cs q) (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (c : ℕ) (realCell : c<layout.cells)
    (owned : layout.owner raw c=layout.team) :
    readings ret.val.2.2 (l.tailWidths+c)=(atCell c).tailWidth := by
  subst cs
  obtain ⟨i,_,selected⟩ := visitedReportRows_owned layout raw atCell c realCell owned
  have width := returned_report_width alloc seed ret i
  change readings ret.val.2.2 (l.tailWidths+((visitedReportRows layout raw atCell).get i).number)=
    ((visitedReportRows layout raw atCell).get i).tailWidth at width
  rwa [selected,numbers] at width

/-- The actual native report return determines its chronological count and use
stream, padded with false only beyond the last requested digit. -/
noncomputable def PreparedReportInput.returnedTape (seed : PreparedReportInput pub m cs q description)
    (ret : Returns prepareCellReports pub mac s m) (k : ℕ) : Bool :=
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  let tape := (reportAssignmentEquiv cs).symm chosen
  if h : k < (reportBits cs).length then tape ⟨k,h⟩ else false

/-- Offset of the first chosen bit of the indicated global cell on this
one native team, following every preceding local row in chronological order. -/
def returnedTapePosition (layout : CellControlRows.Layout) (raw : ℕ → ℕ) (source : List (ReportCell l)) (c : ℕ) : ℕ :=
  ((source.take (layout.before raw c)).map ReportCell.tailWidth).sum

/-- Stable compact enumeration of the proposed global source cells reconstructs
the exact returned assignment, including all digits of rejected private reports. -/
theorem PreparedReportInput.returnedVisitedRows (layout : CellControlRows.Layout) (raw : ℕ → ℕ)
    (atCell : ℕ → ReportCell l) (order : cs=visitedReportRows layout raw atCell)
    (seed : PreparedReportInput pub m cs q description) (ret : Returns prepareCellReports pub mac s m) :
    visitedReportRows layout raw (fun c => (atCell c).withTape (seed.returnedTape ret)
      (returnedTapePosition layout raw cs c)) = ((assignedReportReturnEquiv seed mac s).symm ret).val := by
  let chosen := (assignedReportReturnEquiv seed mac s).symm ret
  have length : cs.length = layout.before raw layout.cells := by
    rw [order,visitedReportRows,List.length_ofFn]
  apply List.ext_getElem
  · simpa only [visitedReportRows,List.length_ofFn] using length.symm.trans chosen.length.symm
  · intro i hi hi'
    have inRange : i<cs.length := hi'.trans_eq chosen.length
    let j : Fin cs.length := ⟨i,inRange⟩
    have native := chosen.row_eq j
    change chosen.val[i]=cs[i].withTape (seed.returnedTape ret) ((cs.take i).map ReportCell.tailWidth).sum at native
    have range : i<layout.before raw layout.cells := j.isLt.trans_eq length
    have cell : cs[i]=atCell (globalCell layout.toLayout raw i) := by
      calc
        cs[i] = (visitedReportRows layout raw atCell)[i]'(order ▸ inRange) := getElem_congr_coll order
        _ = _ := by simp only [visitedReportRows,List.getElem_ofFn]
    have pos := (global_spec layout.toLayout raw range).2.2
    simp only [visitedReportRows,List.getElem_ofFn]
    rw [native,cell]
    exact congrArg ((atCell _).withTape _) (congrArg (fun k => ((cs.take k).map ReportCell.tailWidth).sum) pos)

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSparseReportOrdinals

/-! # The signed receiving-cell roster at the real fragment bucket output -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0453 (tape_map)

/-- Changing the physical layout type or sampling new digits preserves the complete
ordered list of global cell numbers in the received directory. -/
theorem SameReportCells.numbers {l l' : ReportLayout} {cs : List (ReportCell l)} {ds : List (ReportCell l')}
    (h : SameReportCells cs ds) : cs.map ReportCell.number=ds.map ReportCell.number := by
  obtain ⟨rfl,same⟩ := h
  have ids (xs : List (ReportCell l)) : (eraseReportBits xs).map ReportCell.number=xs.map ReportCell.number :=
    tape_map (fun _ => false) _ (fun _ _ => rfl) xs 0
  exact (ids cs).symm.trans ((congrArg (List.map ReportCell.number) same).trans (ids ds))

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    {id : TableEntry a.cube.n a.cube.b a.cube.h a.cube.K a.cube.s → ℕ}
    (V : SignedPrep.Visits id pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem Visits.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings V.owned.val.2.2) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

/-- If the original source lists these real cells in increasing global order,
each returned sparse row is the original cell with exactly that local ordinal. -/
theorem emitted_roster_order {label : ReportLayout} {cs : List (ReportCell label)}
    (rows : CellControlRows.Layout) (mem who : ℕ → ℕ) (C u : ℕ)
    (size : rows.cells=C) (processor : rows.team=u)
    (owners : ∀ c : Fin C, rows.owner mem c.val=who c.val)
    (listed : cs.map ReportCell.number=(List.range C).filter (fun c => decide (who c=u))) :
    ∃ roster : rows.before mem C=cs.length,
      ∀ i : Fin (rows.before mem C), (cs.get (Fin.cast roster i)).number=globalCell rows.toLayout mem i.val := by
  let ids := List.ofFn fun i : Fin (rows.before mem C) => globalCell rows.toLayout mem i.val
  have ord : ids=cs.map ReportCell.number := by
    rw [listed]
    have physical := globalCell_prefix rows.toLayout mem rows.cells le_rfl
    rw [size] at physical
    refine physical.trans ?_
    apply List.filter_congr
    intro c hc
    rw [owners ⟨c,List.mem_range.mp hc⟩,processor]
  have roster : rows.before mem C=cs.length := by simpa only [ids,List.length_ofFn,List.length_map] using congrArg List.length ord
  refine ⟨roster,fun i => ?_⟩
  have same := List.getElem_of_eq ord (i:=i.val) (by simpa only [ids,List.length_ofFn] using i.isLt)
  simpa only [ids,List.getElem_ofFn,List.getElem_map,List.get_eq_getElem,Fin.val_cast,Fin.eta] using same.symm


open Cube.Physical Cube.Physical.NativeAssignments DiagonalTallyCellReports.ReportDirectory

/-- The global identifier in the routed received roster equals the task builder's
cell at that compact ordinal. The first cast reindexes the actual scanner's
physical cells and the second one those of the selected source history. -/
theorem routed_emitted_ordinals {R bundles : ℕ} (ar : CubeArena.Layout)
    (owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1))
    (label : Fin ar.cells → Cube.Label (ar.n+1) ar.header.d) (charts : Fin (R+1) → ReportLayout)
    (home : Fin bundles → Fin ar.cells) (bodies : Fin bundles → ReportBundle) (supply wire : ℕ → ℕ)
    (q : Routed (b:=ar.b) (s:=ar.s) owners) (u : Fin (R+1)) (rows : CellControlRows.Layout) (mem : ℕ → ℕ)
    {l : ReportLayout} (cs : List (ReportCell l)) :
    let issued := routedReceivedRows ar owners label charts home bodies supply wire q
    SameReportCells cs (issued.cells u) → rows.cells=ar.cells → rows.team=u.val →
    (∀ c : Fin ar.cells, rows.owner mem c.val=(owners q.1 (label c (chosen ar.b ar.s q.1))).val) →
    ∃ physical : rows.before mem ar.cells=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin (rows.before mem ar.cells), (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell rows.toLayout mem i.val := by
  intro issued same size processor stored
  let who := routedOwnerWord ar owners label q
  have named : (issued.cells u).map ReportCell.number=(List.range ar.cells).filter (fun c => decide (who c=u.val)) := by
    change (((List.range ar.cells).filter _).map _).map _=_
    simp only [List.map_map,Function.comp_def,sourceCell]
    exact List.map_id _
  have names : ∀ c : Fin ar.cells, rows.owner mem c.val=who c.val :=
    fun c => (stored c).trans (routedOwnerWord_at ar owners label q c).symm
  obtain ⟨roster,pos⟩ := emitted_roster_order rows mem who ar.cells u.val size processor names named
  have len : cs.length=(issued.cells u).length := by simpa only [List.length_map] using congrArg List.length same.numbers
  refine ⟨roster.trans len.symm,len,fun i => ?_⟩
  exact ((issued.number u (Fin.cast roster i)).symm.trans (pos i))

/-- On a genuine physical report and stable fragment return, the received
selector's ordered cells are the actual sparse tasks. Only the original
owner word from the public owned scan is needed to recover their order. -/
theorem Visits.routed_roster_on_emission {R J : ℕ} (u : Fin (R+1)) (axis : Fin (a.cube.n+1))
    (owners : (Packet a.cube.n a.cube.header.d a.cube.header.blocks → Selector a.cube.n a.cube.K a.cube.h) →
      Fin a.cube.header.d → Fin (R+1))
    (label : Fin a.cube.cells → Cube.Label (a.cube.n+1) a.cube.header.d)
    (charts : Fin (R+1) → ReportLayout) (home : Fin J → Fin a.cube.cells) (bodies : Fin J → ReportBundle)
    (supply wire : ℕ → ℕ) (route : Routed (b:=a.cube.b) (s:=a.cube.s) owners)
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings V.owned.val.2.2))
    (ready : OpenSuffix.Ready H head (readings V.owned.val.2.2) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (source : ∀ c : Fin a.cube.cells, readings V.owned.val.2.2 (a.cube.hostDirectory+2*c.val)=
      (owners route.1 (label c (chosen a.cube.b a.cube.s route.1))).val)
    (teamIndex : team=u.val) :
    let issued := routedReceivedRows a.cube owners label charts home bodies supply wire route
    let count := (cols).before (readings e.output) a.cube.cells
    SameReportCells cs (issued.cells u) →
    ∃ physical : count=cs.length, ∃ source : cs.length=(issued.cells u).length,
      ∀ i : Fin count, (issued.order ⟨u,Fin.cast source (Fin.cast physical i)⟩).val=
        globalCell (cols).toLayout (readings e.output) i.val := by
  intro issued count same
  let who := routedOwnerWord a.cube owners label route
  have kept := V.owners_at_emission a owner header axis room position ready seed alloc e ptr who
    (fun c => (source c).trans (routedOwnerWord_at a.cube owners label route c).symm)
  exact routed_emitted_ordinals a.cube owners label charts home bodies supply wire route u (cols) (readings e.output)
    cs same rfl teamIndex (fun c => (kept c).trans (routedOwnerWord_at a.cube owners label route c))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPhysicalReportSourceWords

/-! # The actual recovered routed assignment in all signed report memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP BurstRAM Crossing TeamContraction RoutingISA RoutingISA.Transmission RoutingISA.Pins Routing
open Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical Cube.Scatter Cube.NativeIntervals
open Cube.HostAddress Cube.HostScatter Cube.TeamRows Cube.Tally Scatter.Assignment
open Diagonal.Layout DiagonalTallyPacketEmit FiniteEvaluator RoutingISA.Evaluator CellMacro.Generator
open DiagonalTallyCellReports DiagonalTallyAllocation NativeAssignments
open scoped Classical
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

/-- The public owned-group processor on one simultaneous tuple of native
prefix returns, before invoking a single private checker. -/
abbrev visitedOwnedScans {ar : CubeArena.Layout} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {R w : ℕ}
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    {s : Fin (R+1) → Bank w} {m : Fin (R+1) → Memory w}
    (v : ∀ u, SignedPrep.Visits id (pub u) (mac u) (s u) (m u)) :=
  SignedPrep.ownedHistory ar pub mac (fun u => (v u).constants.val.2.1) (fun u => (v u).constants.val.2.2)
    (fun u => (v u).owned)

variable {R r t pins link inner n W V g entries desc D C m nP M : ℕ}
    {Edge : Type} {G : Wiring R r t pins link inner n Edge}
    {inputPin : Fin pins → Bool} {ext : Exterior R r link → Bool} {wire : WireLayout (R+1) r link}
    {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
    {H : Fin (R+1) → TeamHistory W} {ib hb sb : Fin (R+1) → ℕ}
    {layout : SharedRows.Layout} {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
    {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)}
    {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
    {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {teamPub : Fin (R+1) → Arg → Word W} {teamMac : Fin (R+1) → TeamOpcode.Macros W 8}
    {teamReg : Fin (R+1) → Bank W} {teamMem : Fin (R+1) → Memory W}
    (visits : ∀ u, SignedPrep.Visits id (teamPub u) (teamMac u) (teamReg u) (teamMem u))
local notation3 (prettyPrint := false) "owned" => visitedOwnedScans (ar:=ar) visits

local notation "PL" => fun u => G.pinLayout u (ib u) (hb u) (sb u)
local notation "dir" => freeDirectory R r (G.program.length+t) link V g entries desc

variable {f : ReturnedDelivery G inputPin ext wire
    (freeDirectory R r (G.program.length+t) link V g entries desc) pp lp owner origin stride H
    (fun u => G.pinLayout u (ib u) (hb u) (sb u))}
    (writer : SharedWriters f layout src) (symbols : SymbolFrame layout (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f layout src ar decl group template id count (visitedOwnedScans (ar:=ar) visits))
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group (visitedOwnedScans (ar:=ar) visits) owners (f.receivedRows layout group) q)
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C)
    (edgeID : N.Edge ↪ Fin m) (portID : FreeBlock R V ↪ Fin nP)
    {il : NativeIntervals.Layout} (ord : N.CrossingEdge cell ≃ Fin M) {row : Fin M ↪o Fin il.count}
    (label : Fin C → Label (ar.n+1) ar.header.d)
    {before scan : Fin (R+1) → ℕ → ℕ} {hz : ar.header.d^(ar.n+1) = il.alphabet}

set_option quotPrecheck false in
local notation "axis" => chosen ar.b ar.s q.1
local notation3 (prettyPrint := false) "host" => hostLayout (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output

variable (tab : HostTables (blocks := ar.header.blocks) (b := ar.b) (h := ar.h) (K := ar.K) (s := ar.s)
    N cell edgeID portID il ord row label (chosen ar.b ar.s q.1) group Fin.valEmbedding (visitedOwnedScans (ar:=ar) visits).pub (visitedOwnedScans (ar:=ar) visits).output origin stride before scan hz)
    (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
      (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

variable {reports : Fin (R+1) → ReportLayout} (roster : ReceivedRows reports C)
    (sections : Fin (R+1) → OpenSuffix.Inputs)
    {post : Fin (R+1) → AfterTasks} {beforeTasks : Fin (R+1) → BeforeTasks}
    {banks : Fin (R+1) → CellBanks.Layout} {cursor : Fin (R+1) → ReportCursor} {description : Fin (R+1) → ℕ}
local notation3 (prettyPrint := false) "slot" => packedSlotEmbedding N cell ord label ar.header.blocks (ar.h*ar.b) cap
local notation3 (prettyPrint := false) "whereTeam" c => (roster.order.symm c).1

include writer symbols handoff receipt tab in
/-- The receiving teams read exactly the recovered physical routed bits and
substituted raw inputs, after their actual arbitrarily guessed reports have
already been stored. This applies also to rejected cell data. -/
theorem visited_report_words_at_inputs (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ z : FreePort R r (G.program.length+t),
      let c := cell (N.attach (freeLane hg room z).1)
      owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length),group (label (roster.order ⟨u,i⟩) axis)=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  have original := native_source_words_at_inputs writer symbols handoff receipt N cell edgeID portID ord label tab cap hg
    room place input subst assigned pointers baseAddr strideAddr cells
  have eqn : hostWords label axis group (owned).pub (owned).output =
      (fun c => OpenSuffix.hostImage (teamPub (whereTeam c) 0).val (readings (visits (whereTeam c)).owned.val.2.2)) := by
    funext c
    obtain ⟨⟨u,i⟩,rfl⟩ := roster.order.surjective c
    let c := roster.order ⟨u,i⟩
    have who : (roster.order.symm c).1=u := congrArg Sigma.fst (roster.order.symm_apply_apply ⟨u,i⟩)
    have receiver : group (label c axis)=u := belongs u i
    change OpenSuffix.hostImage ((owned).pub (group (label c axis)) 0).val (readings ((owned).output (group (label c axis)))) =
      OpenSuffix.hostImage (teamPub (roster.order.symm c).1 0).val (readings (visits (roster.order.symm c).1).owned.val.2.2)
    rw [who,receiver]
    rfl
  rw [eqn] at original
  exact roster.sourceWords_after_reports N cell edgeID portID hg room lp origin stride (freeBits G input)
    (routedEnds N cell owners slot q) (a := ar) (H := sections) (visits := fun u => visits u)
    place ready placed alloc seed origins strides widths original

include writer symbols handoff receipt tab in
/-- The global receiving schedule specializes the two independent facts about
the sender's actual input lanes and the receiver's own compact cell enumeration. -/
theorem visited_report_source_words (hg : 0<g) (room : r*(2*(G.program.length+t)+R*link)≤V*g)
    (place : LivePlacement N cell edgeID portID lp) (input : Fin pins → Bool)
    (subst : ∀ u, SubstitutionAt (PL u) (extendGuess input) (H u).initial)
    (assigned : ∀ c : Fin C, owner c.val=group (label c axis))
    (pointers : ∀ u, (host u).packets=ar.header.packetBase ∧ (host u).singles=ar.singleBank)
    (baseAddr : origin=ar.cellBank) (strideAddr : stride=ar.cellStride) (cells : C≤ar.cells)
    (belongs : ∀ u (i : Fin (roster.cells u).length), owner (roster.order ⟨u,i⟩).val=u)
    (ready : ∀ u, OpenSuffix.Ready (sections u) (teamPub u 0).val (readings (visits u).owned.val.2.2) W)
    (placed : ∀ u, OpenSuffix.Placement (sections u) ar (beforeTasks u) (teamPub u 0).val
      (readings (visits u).owned.val.2.2))
    (alloc : ∀ u, ReportAllocation (beforeTasks u) (post u) (banks u) (reports u) (roster.cells u) (cursor u))
    (seed : ∀ u, PreparedReportInput (teamPub u) (visits u).controls.val.2.2 (roster.cells u) (cursor u) (description u))
    (origins : ∀ u, (banks u).bankStart=origin) (strides : ∀ u, (banks u).stride=stride)
    (widths : ∀ u (i : Fin (roster.cells u).length), ((roster.cells u).get i).supplied=suppliedSize N cell (roster.order ⟨u,i⟩)) :
    SourceWords N cell edgeID portID hg room lp origin stride (freeBits G input)
      (routedEnds N cell owners slot q) (fun c => readings (visits (whereTeam c)).reports.val.2.2) := by
  exact visited_report_words_at_inputs visits writer symbols handoff receipt N cell edgeID portID ord label tab cap
    roster sections hg room place input subst (fun z => assigned (cell (N.attach (freeLane hg room z).1))) pointers
    baseAddr strideAddr cells (fun u i => (assigned (roster.order ⟨u,i⟩)).symm.trans (belongs u i)) ready placed alloc seed
    origins strides widths

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end
