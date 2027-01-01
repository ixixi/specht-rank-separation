module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0508B
public import OAI.Computability.BorderVNP.PlaneProof.S0477B
public import OAI.Computability.BorderVNP.PlaneProof.S0453
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0506B
public import OAI.Computability.BorderVNP.PlaneProof.S0504
public import OAI.Computability.BorderVNP.PlaneProof.S0514B
public import OAI.Computability.BorderVNP.PlaneProof.S0444
public import OAI.Computability.BorderVNP.PlaneProof.S0504B
public import OAI.Computability.BorderVNP.PlaneProof.S0511B
public import OAI.Computability.BorderVNP.PlaneProof.S0515B
public import OAI.Computability.BorderVNP.PlaneProof.S0352

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockPublishedFields

/-! # The geometry and signed-report words at each owned merge row

The geometry publication supplies the original descriptor, public and
private source sections. Each real report return supplies the two sidecar
counters and concatenated binding records. These words survive the
fragment directory, stable bucket and task-row writes in the fixed arena.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube DiagonalTallyCellReports DiagonalTallyAllocation CellPacket CellSparse
open CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement.Batch CellPacketGeometry.History.Native

private theorem records_le_words (rs : List Record) : rs.length ≤ (rs.flatMap record).length := by
  induction rs with
  | nil => rfl
  | cons x xs ih =>
    have pos : 1≤(record x).length := by cases x <;> simp [record]
    simp only [List.length_cons,List.flatMap_cons,List.length_append]
    omega

/-- The complete binding records and both counters of the actual sampled
report are still present at the word memory returned by the task builder. -/
theorem supplement_at_builder {w description : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m} {a : SignedTaskArena.Layout} {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)}
    {q : ReportCursor} (alloc : ReportAllocation a.before a.after banks rl cs q)
    (seed : PreparedReportInput pub m cs q description) (r : Returns prepareCellReports pub mac s m) (i : Fin cs.length)
    {f : FragmentRows.Layout} {fit : f.Fits w (readings r.val.2.2)} {cells : a.fragments.cells=f.cells}
    (e : FragmentRows.SparseEmission a f r.val.2.2 fit cells) (b : TypedTaskBuilder.Layout) (next : Memory w)
    (image : readings next=b.published (readings e.output))
    (low : b.frame+112≤a.fragments.limit) (control : f.control+37≤a.fragments.limit)
    (high : a.before.limit≤b.calls ∧ a.before.limit≤b.tasks) :
    cs[i].SupplementStored ((cs.take i.val).foldl (fun z c => c.after z) q) (readings next) := by
  let c := cs[i]
  let cursor := (cs.take i.val).foldl (fun z c => c.after z) q
  let rows := bindingRows c.bundles (c.localStart cursor)
  have input := report_return_supplement alloc seed r i
  obtain ⟨source,number,length⟩ := input
  have keep (z : ℕ) (hz : a.fragments.limit ≤ z) (top : z<a.before.limit) :
      readings next z=readings r.val.2.2 z := by
    rw [image,TypedTaskBuilder.Layout.published,Function.update_of_ne (by omega : z≠b.frame+90)]
    rw [b.image_outside _ _ le_rfl z (by
      rintro (h|⟨j,_,h⟩|h)
      · change b.tasks≤z ∧ _ at h; omega
      · change z=b.calls+3*j at h; omega
      · omega)]
    exact e.original z (by omega) (.inr hz)
  have mem : c∈cs := List.getElem_mem _
  have num := alloc.number_lt c mem
  have extent := alloc.supplements c mem
  have scaled := Nat.mul_le_mul_right a.before.bound.supplementStride (Nat.succ_le_of_lt num)
  rw [Nat.succ_mul] at scaled
  have srcBase := alloc.supplement
  have stride := alloc.stride
  have ctrBase := alloc.counters
  have srcLo : a.fragments.limit≤a.before.supplement := Nat.le_add_right ..
  have srcEnd : a.before.supplement+a.before.bound.cells*a.before.bound.supplementStride=a.before.counters := rfl
  have ctrEnd : a.before.counters+2*a.before.bound.cells≤a.before.limit := by
    simp only [BeforeTasks.limit,BeforeTasks.bundleTable,BeforeTasks.ranges,BeforeTasks.six,BeforeTasks.four,BeforeTasks.merged]
    omega
  have width : (rows.flatMap record).length ≤ a.before.bound.supplementStride := (binding_words ..).le.trans extent
  change WordsAt (readings next) (rl.supplement+c.number*rl.supplementStride) (rows.flatMap record) ∧
    readings next (rl.counters+2*c.number)=rows.length ∧ readings next (rl.counters+2*c.number+1)=(rows.flatMap record).length
  refine ⟨?_,(keep _ (by omega) (by omega)).trans number,(keep _ (by omega) (by omega)).trans length⟩
  intro j
  have lt := j.isLt
  have dst := keep (rl.supplement+c.number*rl.supplementStride+j.val) (by omega) (by rw [srcBase,stride]; omega)
  exact dst.trans (source j)

/-- The final original descriptor, real private box sources and signed
sidecar words establish a merge row before compression. Only the two
needed scalar words of the original tail and the original chunk sources
are read from the geometry publication. -/
theorem MergeFields.ofPublished {Site : Type} {w table controls i exclusive description : ℕ}
    (o : Owned Site) (m : Memory w) (origin : ℕ → ℕ)
    (geo : CellMemory o.placed o.geometry exclusive origin) (row : o.typed.Stored m table i)
    (ctl : WordsAt (readings m) (controls+4*i) [o.layout.supplement,o.layout.counters,o.layout.merged,o.layout.reportWords])
    (endPrefix : o.placed.descriptorBase+(CellPacket.descriptors (Supplement.prefixChunks o.placed)).length=o.layout.tail)
    (descKept : ∀ j : Fin (CellPacket.descriptors (Supplement.prefixChunks o.placed)).length,
      readings m (o.placed.descriptorBase+j.val)=origin (o.placed.descriptorBase+j.val))
    (pubKept : ∀ j : Fin ((Supplement.prefixParts o.placed).flatMap Part.publicBuffer).length,
      readings m (o.placed.publicBase+j.val)=origin (o.placed.publicBase+j.val))
    (geomKept : ∀ j : Fin (fieldList record o.placed.rows++fieldList vector o.placed.reports).length,
      readings m (o.geometry+j.val)=origin (o.geometry+j.val))
    (tailKept : ∀ j ∈ [1,2], readings m (o.layout.tail+j)=origin (o.layout.tail+j))
    (delivered : ∀ j, Part.original j∈Supplement.prefixParts o.placed →
      Delivered (description:=description) (readings m) (o.placed.slot j) o.placed.headerWidth (o.placed.factors j))
    (bodies : ∀ j, o.placed.headerWidth+(boxBody (o.placed.factors j)).length≤description)
    (sizes : ∀ j, (boxBody (o.placed.factors j)).length<2^o.placed.headerWidth)
    {rl : ReportLayout} (c : ReportCell rl) (cursor : ReportCursor) (saved : c.SupplementStored cursor (readings m))
    (bindings : o.extra=bindingRows c.bundles (c.localStart cursor))
    (supplement : o.layout.supplement=rl.supplement+c.number*rl.supplementStride)
    (counters : o.layout.counters=rl.counters+2*c.number)
    (reports : o.layout.reportWords=(fieldList vector o.placed.reports).length)
    (counterFit : o.layout.counters+1<2^w)
    (separated : exclusive≤o.layout.merged)
    (geometryEnd : o.geometry+(fieldList record o.placed.rows++fieldList vector o.placed.reports).length≤o.layout.supplement)
    (supplementEnd : o.layout.supplement+(o.extra.flatMap record).length<2^w) : MergeFields o table controls i m := by
  have supp : WordsAt (readings m) o.layout.supplement (o.extra.flatMap record) := by
    rw [bindings,supplement]; exact saved.1
  have source := geo.metadata o m descKept pubKept geomKept delivered bodies sizes supp
  have tail := geo.tail
  rw [endPrefix] at tail
  have ptr := (tailKept 1 (by decide)).trans (tail ⟨1,by simp⟩)
  have words := (tailKept 2 (by decide)).trans (tail ⟨2,by simp⟩)
  have count : readings m o.layout.counters=o.extra.length := by rw [bindings,counters]; exact saved.2.1
  have len : readings m (o.layout.counters+1)=(o.extra.flatMap record).length := by rw [bindings,counters]; exact saved.2.2
  have ex := geo.endAddress
  rw [endPrefix] at ex
  have last := tailEnd_of_taskRow m o.placed o.layout o.geometry o.callRow o.extra endPrefix row
  have tailFit := last.symm.trans_lt (m (table+7*i+1)).isLt
  have head := records_le_words o.placed.rows
  have extra := records_le_words o.extra
  simp only [List.length_append,fieldList,List.length_cons] at geometryEnd
  refine ⟨row,ctl,ptr,?_,count,len,reports,endPrefix,source,⟨tailFit,counterFit,?_,?_⟩,Or.inr (ex ▸ separated)⟩
  · rw [reports]; exact words
  · change o.geometry+1+(o.placed.rows.flatMap record).length<2^w; omega
  · change o.placed.rows.length+o.extra.length<2^w; omega

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointSparseInputClock

/-! # Charging the actual signed arguments of a jointly reachable private call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.PinStart

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open Cube.Physical Cube.TeamRowClock Cube.TeamRowSources ScheduleClock DiagonalTallyCellReports
open BorderVNP.FiniteEvaluator.OpenSuffix

set_option maxHeartbeats 2300000
set_option maxRecDepth 4500

variable {teamsPred n w X width publicDepth chunkDepth originalTeams parameters exponent description : ℕ}
    {Site E I A P : Type} [Fintype A] [Fintype P] {ar : CubeArena.Layout}
    (id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ)
    (U : Fin (teamsPred+1) → PinStart SparseExterior.driver n w) (u : Fin (teamsPred+1))
    (localRun : (U u).Prefix id)
    {orig assigned : ℕ → ℕ} {D : LengthDeclaration ar.n ar.header.d}
    {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {recv : A → Fin ar.cells} {incoming : A → ℕ}
    (data : SparseSource id U localRun)
local notation3 (prettyPrint := false) "pub" => (U u).pub
local notation3 (prettyPrint := false) "mac" => install SparseExterior.driver n (U u).routines
local notation3 (prettyPrint := false) "v" => visits id U localRun
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "weights" => LocalRow.weightLayout ar head D.1.val
local notation3 (prettyPrint := false) "teams" => LocalRow.teamLayout ar teamsPred
local notation3 (prettyPrint := false) "owner" => fun z : Fin ar.header.d => assigned (ar.ownerBase+z.val)
local notation3 (prettyPrint := false) "ownedMem" => (v).owned.val.2.2
local notation3 (prettyPrint := false) "reportMem" => (v).controls.val.2.2
local notation3 (prettyPrint := false) "argumentMem" => (v).reports.val.2.2
local notation3 (prettyPrint := false) "args" => (argumentVisitsEquiv pub mac (v).reports.val.2.1 argumentMem).symm (v).arguments
local notation3 (prettyPrint := false) "host" => HostScatter.Layout.fromFrame head (readings ownedMem)
local notation3 (prettyPrint := false) "pad" => Padding.Layout.fromFrame head (readings ownedMem)

/-- Every returning input on this native prefix uses the very same compact
directory and physical sparse rows as its positive continuation. Charge the
installed constants, owned traversal, controls, report choices, task writes
and private probes; later rejection of a local cell is allowed. -/
theorem arguments_source_clock (arena : SignedTaskArena.Layout) (copies : 1 ≤ ar.K) (room : ar.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig ar.header.blocks ar.b ar.K ar.h D label recv incoming)
    (positive : 0<ar.h*ar.b) (alphabet : 0<ar.header.d)
    (pass : (TeamBudget.Layout.mk (teamsPred+1) X ar.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    (words : ar.ScannerWords head u.val D.1.val owner (readings pub) (readings (v).constants.val.2.2) D.2)
    (received : LocalReceived ar head u.val D owner (v).constants.val.2.2)
    (used : ℕ → ℕ) (tail : Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) u.val pad (readings ownedMem) used
      ar.header.blocks ar.b ar.h ar.K ar.s)
    (teamId : (host).team=u.val) (cables : (host).ScheduledCables (readings ownedMem) (ar.header.blocks*(ar.h*ar.b)) D.1 owner)
    (hostCount : (host).count ≤ desc.cableCount)
    (L : Inputs) (ready : Ready L head (readings ownedMem) w) (bundleCount : L.bundles.cells ≤ ar.cells)
    (fr : FragmentDirectoryInput pub argumentMem) (frCables : fr.layout.host.count ≤ desc.cableCount)
    (frRows : fr.layout.count ≤ desc.deliveryCount) (frCells : fr.layout.cells ≤ desc.cells)
    {places : ℕ → CellPacket.Placed Site} {geom : ℕ → ℕ} {extra : ℕ → List CellSparse.Record}
    (roster : ProducedRoster arena L.control (readings (args).1.val.2.2) places geom extra data.source)
    (source : SparseReportSources Site E I P ar D label recv incoming assigned u.val description publicDepth chunkDepth
      originalTeams parameters exponent data.source fr.layout (readings argumentMem) L.control (readings (args).1.val.2.2))
    (q : ReportCursor) (seed : PreparedReportInput pub reportMem source.reportRows q description) :
    let input := afterRoute id U localRun
    traceCost input.val.1+privateDirectoryTicks pub input.val.2.2 ≤
      (CubeConstants.install id).slots+argumentDirectory ar.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient ar.n ar.b ar.h ar.K ar.s width*(ar.alphabet^2+X+1))+
        cellWork w (2^publicDepth+2^chunkDepth) (originalTeams*(parameters*exponent)) X := by
  let x := afterRoute id U localRun
  have h := signedInputs_source_charge (Site:=Site) (E:=E) (I:=I) (P:=P) (team:=u) (width:=width) (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) id copies room schedule image
    positive alphabet pass hw descPositive desc before z axes x
  let split := SignedPrep.inputVisitsEquiv id pub mac (TeamRows.ownedGroups ar.n ar.b ar.h ar.K ar.s)
    (v).routing.val.2.1 (v).routing.val.2.2
  have same : split.symm x = ⟨(v).constants,(v).owned,(v).controls,(v).reports,(v).arguments⟩ :=
    split.symm_apply_apply _
  let cost := InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=u) (X:=X) (width:=width)
    (p:=publicDepth) (d:=chunkDepth) (R:=originalTeams) (H:=parameters) (B:=exponent) (description:=description)
    (label:=label) (recv:=recv) (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
  have observed := Eq.mp (congrArg cost same) h
  exact observed words received used tail teamId cables hostCount L ready bundleCount fr frCables frRows frCells
    roster.fields roster.room data.source source q seed

end RoutingISA.Evaluator.PinStart

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedFinishSizes

/-! # The actual owned cube vertices and original power slots charged after the private calls -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Crossing BorderVNP.Cube Physical Padding.Banks Cube.TeamRows TeamRowClock FiniteEvaluator VPVNP.BurstRAM
open Evaluator.ScheduleClock
open scoped Classical BigOperators

variable {w : ℕ} (sa : Layout) (pub : Arg → Word w) (owner : Fin sa.cube.header.d → ℕ) (R : ℕ)
    (u : Fin (R+1)) (demand : ℕ) (data : Data sa.cube.n sa.cube.header.d sa.cube.header.blocks sa.cube.b
        sa.cube.h sa.cube.K sa.cube.s) (before after : ℕ → ℕ)
local notation "groups" => sa.cube.header.d
local notation "scan" => sa.cube.scanner (Fin.val (pub 0)) u.val data.axis.val sa.cube.rowSelectorBits
local notation "weights" => LocalRow.weightLayout sa.cube (Fin.val (pub 0)) data.axis.val
local notation "teams" => LocalRow.teamLayout sa.cube R

/-- Every reference actually emitted for this team's signed cube tally was
visited in the physical group scan. Its local budget uses exactly the groups
assigned by the checked owner memory. -/
theorem gadgetLookup_visited_le {Operand : Type*} [Fintype Operand]
    {decl : LengthDeclaration sa.cube.n sa.cube.header.d}
    {label : Fin sa.cube.cells → Label (sa.cube.n+1) sa.cube.header.d}
    {recv : Operand → Fin sa.cube.cells} {incoming : Operand → ℕ}
    (scheduled : GroupWeights.ScheduleResult weights teams before after)
    (image : GroupWeights.PhysicalImage weights before sa.cube.header.blocks sa.cube.b sa.cube.K sa.cube.h
      decl label recv incoming) (stored : ∀ i : Fin groups, owner i = after ((teams).owners+i.val))
    (X : ℕ) (positive : 0 < sa.cube.h*sa.cube.b) (alphabet : 0<groups)
    (pass : (TeamBudget.Layout.mk (R+1) X (teams).totals).Passes after) :
    (gadgetLookup sa pub owner u.val demand data).frame.count ≤
      physicalCoefficient sa.cube.n sa.cube.b sa.cube.h sa.cube.K sa.cube.s * ((groups^(sa.cube.n+1))^2+X) := by
  let cap := groups*groups
  have seen := CubeTriple.prefix_length (l:=scan) data.axis sa.cube.header.blocks owner cap le_rfl
  have full : CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap =
      CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val := by
    simp only [CubeTriple.visited,CubeVisits.teamList,List.take_of_length_le (show (List.finRange (groups*groups)).length ≤ cap by simp [cap])]
  change (CubeTriple.visited data.axis sa.cube.header.blocks owner u.val cap).length =
    vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap at seen
  change (CubeVisits.teamList data.axis sa.cube.header.blocks owner u.val).length ≤ _
  rw [←full,seen]
  have names : vertexPrefix scan (wordOwner owner) sa.cube.n sa.cube.header.blocks cap =
      vertexPrefix scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks cap := by
    unfold vertexPrefix
    apply Finset.sum_congr rfl
    intro j hj
    let i : Fin (groups*groups) := ⟨j,Finset.mem_range.mp hj⟩
    have word : wordOwner owner (j/groups) = after ((teams).owners+j/groups) := by
      change wordOwner owner i.divNat.val = after ((teams).owners+i.divNat.val)
      simpa only [wordOwner,dite_eq_left i.divNat.isLt,Fin.eta] using stored i.divNat
    exact congrArg (fun v => if v = u.val ∧ j/groups ≠ j%groups then
      strictVertices sa.cube.n groups sa.cube.header.blocks else 0) word
  rw [names]
  exact (vertexPrefix_le_roleTicks scan (fun i => after ((teams).owners+i)) sa.cube.n sa.cube.header.blocks
    sa.cube.b sa.cube.h sa.cube.K sa.cube.s (d:=groups) rfl decl.1).trans
    (checkedTeamTicks_le_sq scheduled image u scan rfl rfl X sa.cube.s positive alphabet pass)

end RoutingISA.SignedTaskArena

namespace DiagonalTallyCellReports

open Diagonal.CellEntries
open scoped BigOperators

/-- Each unary operand occupies one cell, bundle and marked copy ordinal. -/
theorem teamWeighted_eq_card {l : ReportLayout} (cs : List (ReportCell l)) :
    teamWeighted cs = Fintype.card (UseOccurrence cs) := by
  rw [occurrence_card]
  simp only [←List.sum_ofFn]
  have inner (c : ReportCell l) :
      (List.ofFn (fun j : Fin c.bundles.length => c.bundles[j].useCount)).sum = weightedCopies c.bundles :=
    congrArg List.sum (List.ofFn_getElem_eq_map c.bundles ReportBundle.useCount)
  simp_rw [inner]
  exact (congrArg List.sum (List.ofFn_getElem_eq_map cs (fun c => weightedCopies c.bundles))).symm

/-- The expanded count of unary operands at an owning team fits the global
original slot roster, even when some unchecked shared report bits are zero. -/
theorem teamWeighted_le_powerSlots {l : ReportLayout} {Team Param : Type} [Fintype Team] [Fintype Param]
    {B : ℕ} (cs : List (ReportCell l)) (toSlot : UseOccurrence cs ↪ PowerSlot Team Param B) :
    teamWeighted cs ≤ Fintype.card (PowerSlot Team Param B) := by
  rw [teamWeighted_eq_card]
  exact Fintype.card_le_of_injective _ toSlot.injective

/-- Embed the work positions of a local returning report into its actual
reserved capacity, using the complete physical owned-cell permutation. This
counts arbitrary locally received words before any cross-team acceptance. -/
noncomputable def ReportAllocation.ownedUseSlots {l : ReportLayout} {p : DiagonalTallyAllocation.BeforeTasks}
    {a : DiagonalTallyAllocation.AfterTasks} {banks : BorderVNP.RoutingISA.CellBanks.Layout}
    {q : ReportCursor} {cs : List (ReportCell l)} (space : ReportAllocation p a banks l cs q)
    {C R H B : ℕ} (owner : Fin C → ℕ) (u : ℕ) (reports : Fin C → ReportCell l)
    (order : Fin cs.length ≃ {c : Fin C // owner c=u})
    (grouped : ∀ j, cs[j].bundles=(reports (order j).val).bundles) (reserved : a.bound.uses ≤ R*(H*B)) :
    ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) ↪
      PowerSlot (Fin R) (Fin H) B := by
  classical
  let slots := PowerSlot (Fin R) (Fin H) B
  let retained : UseOccurrence cs ≃ ((c : {c : Fin C // owner c=u}) × UsePositions (reports c.val).bundles) :=
    (Equiv.sigmaCongrRight fun i => Equiv.cast (congrArg UsePositions (grouped i))).trans
      (Equiv.sigmaCongrLeft (β := fun c : {c : Fin C // owner c=u} => UsePositions (reports c.val).bundles) order)
  have fits : Fintype.card (UseOccurrence cs) ≤ Fintype.card slots := by
    rw [←teamWeighted_eq_card]
    simpa only [slots,PowerSlot,Fintype.card_prod,Fintype.card_fin] using space.uses.trans reserved
  exact retained.symm.toEmbedding.trans ((Fintype.equivFin _).toEmbedding.trans
    (Fin.castLEEmb fits |>.trans (Fintype.equivFin slots).symm.toEmbedding))

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeReturnedHost

/-! # The host cable scatter at an actual all-team owned return

The fetched signed scalar fields, reached group schedule, emitted
cell/pair directory, directed crossing ordinals and receiving banks all
refer to one chronology. Every execution of the host cable copy therefore
has its actual numerical and source-separation prerequisites at that memory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim sites ports cellBits lenBits geometryBits J A geoOrigin m : ℕ} {P σ : Type*} [Fintype P] [Fintype σ] {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells) (aux : N.Site → ℕ)
variable (siteID : N.Site ↪ Fin sites) (edgeID : N.Edge ↪ Fin ar.cables) (portID : P ↪ Fin ports)
variable (geoFields : Fields sites ar.cables ports ar.cells cellBits lenBits geometryBits σ) {x : σ → Bool}
variable {old : Fin J → Fin sites} {live : Fin A → Fin ports}
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The physical post-owned state satisfies the host program, including all
protected read addresses. The proof consumes the previously emitted geometry,
selected input labels and intervals, and the genuine native directory history. -/
theorem SharedWriters.returned_host_ready (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial))
    (rep : Represents N cell aux siteID edgeID portID geoFields x) (codes : ∀ c, (geoFields.cells c).val=c.val)
    (fieldRoom : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^geometryBits)
    (supplyRoom : ∀ c, suppliedSize N cell c ≤ ar.cellStride) {geometry : ℕ → ℕ}
    (header : Header il.frame geoOrigin ar.cables ar.cells J (readings initial)) (image : Image geoFields old live x geoOrigin geometry)
    (previousGeo : ∀ z, geoOrigin ≤ z → z<geoOrigin+5*ar.cables → readings initial z=geometry z)
    (start : il.frame+112 ≤ geoOrigin) (before : geoOrigin+5*ar.cables ≤ ar.header.header)
    (radix : 0 < ar.header.d) (chunk : 0 < ar.h*ar.b) (room : ar.stop < 2^w) :
    let frame := readings (F.pub u) 0
    let mem := readings (F.output u)
    CubeAllocation.HostRetention ar frame (readings initial) (readings W.dataInput) mem ∧
      CubeAllocation.HostReady ar frame mem w := by
  intro frame mem
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  obtain ⟨host,packet,single,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have atOutput : NativeEntry ar frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput) := by
    rwa [base]
  exact ⟨keep,CubeAllocation.host_ready_of_retention ar frame mem w N cell aux siteID edgeID portID geoFields data rows interval cap
    keep rep codes fieldRoom supplyRoom (base ▸ header) image previousGeo (base ▸ start) before host packet single radix chunk room decl.1 atOutput⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterReturnedPadding

/-! # Real occupied widths, owner and packet addresses at the distributed padding guard -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA VPVNP.BurstRAM

/-- The allocated scalar cache, real checked owner and width tables and all
numerical startup conditions of this native guard. -/
structure Returned (ar : CubeArena.Layout) {R : ℕ} (axis : Fin (ar.n+1)) (group : Fin ar.header.d → Fin (R+1))
    (u : Fin (R+1)) (frame w : ℕ) (mem used : ℕ → ℕ) : Prop where
  layout : Layout.fromFrame frame mem = (arenaPointers ar).layout frame u.val ar.header.packetBase axis
    ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  header : HeaderFits w frame mem
  tail : TailHeader axis group Fin.valEmbedding u (Layout.fromFrame frame mem) mem used ar.header.blocks ar.b ar.h ar.K ar.s
  fits : (Layout.fromFrame frame mem).Fits w mem

end Cube.Padding

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator
open BorderVNP.Crossing Packing CellAddresses CellAddressCircuit CellAddressPhysical RoutingOutputs
open NativeIntervals HostAddress VPVNP.MotifBase

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {anchor : Fin (R+1)}
variable {ar : CubeArena.Layout} {decl : LengthDeclaration ar.n ar.header.d}
variable {group : Fin ar.header.d → Fin (R+1)} {F : TeamRows.Returns (Fin (R+1)) ar w}
variable {owners : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) → Fin ar.header.d → Fin (R+1)}
variable {template : Frame} {id : TableEntry ar.n ar.b ar.h ar.K ar.s → ℕ} {count : ℕ}

variable {dim m : ℕ} {P : Type*} {bits : P → ℕ}
variable (N : Network dim P bits) (cell : N.Site → Fin ar.cells)
variable (il : NativeIntervals.Layout) (previous dir : ℕ → ℕ) {ord : N.CrossingEdge cell ≃ Fin m}
variable {row : Fin m ↪o Fin il.count} {label : Fin ar.cells → Label (ar.n+1) ar.header.d} {hz : ar.header.d^(ar.n+1)=il.alphabet}
variable (rows : PhysicalRows N cell il previous ord row Fin.valEmbedding label (productCode ar.n ar.header.d il.alphabet hz))
variable (interval : il.Image previous il.count dir)
variable (cap : ∀ u, load (cablePair ord (crossSrc N cell) (crossDst N cell) label)
  (crossWidth N cell ∘ ord.symm) u ≤ ar.header.blocks*(ar.h*ar.b))

include rows interval cap in
/-- The earlier native interval and pair producers, true boot pointers, actual
data writer and arbitrary owned traversal supply every operand and bound at
the padding instruction's true entry. -/
theorem SharedWriters.returned_padding (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output=ar.records)
    (source : src u=readings W.sharedInput)
    (fit : il.Fits w previous) (fields : il.Fields previous) (atFrame : il.frame=readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il previous) (widths : il.widths=ar.widthBase)
    (low : ∀ z<ar.publicBase, dir z=readings initial z)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (fixed : CubeAllocation.HostPointers ar il.frame (readings initial)) :
    Padding.Returned ar decl.1 group u (readings (F.pub u) 0) w (readings (F.output u)) (fun k => dir (il.widths+k)) := by
  let frame := readings (F.pub u) 0
  let mem := readings (F.output u)
  have base : frame=il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have entry' := atFrame ▸ entry
  have keep := writer.owned_host_retention symbols handoff receipt u W ready records source _ entry'
  have input : CubeAllocation.HostPointers ar g.frame (src u) := by
    rw [source,handoff.frame u]
    exact (show CubeAllocation.HostPointers ar (readings (H u).pub 0) (readings initial) from atFrame ▸ fixed).after_data
      W entry' ready records (handoff.room u).primary
  have widthRead := Padding.owned_widths keep (base ▸ entry) base.symm fields interval low widths space.ordinals
  obtain ⟨layout,header,ownersWord⟩ := writer.owned_padding_frame symbols handoff receipt u input widthRead.1
  obtain ⟨host,_,_,_⟩ := writer.owned_host_words symbols handoff receipt u input
  have data := writer.owned_host_columns symbols handoff receipt u W ready records source il previous dir interval fit fields
    atFrame space widths low entry (fixed 91 (by decide) _ rfl) (fixed 93 (by decide) _ rfl) (fixed 94 (by decide) _ rfl)
  have triples := data.triples
  rw [host.pairs] at triples
  have room := handoff.room u
  let l := (Padding.arenaPointers ar).layout frame u.val ar.header.packetBase decl.1 ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s
  have tail : Padding.TailHeader decl.1 group Fin.valEmbedding u l mem (fun k => dir (il.widths+k))
      ar.header.blocks ar.b ar.h ar.K ar.s := by
    refine ⟨⟨rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,rfl,ownersWord,?_,triples⟩
    intro k hk
    exact widthRead.2 k (by simpa only [l,Padding.Pointers.layout,Padding.Layout.count,pow_two,CubeArena.Layout.alphabet] using hk)
  have bounds := Padding.physicalRoom_of_arena ar frame u.val decl.1 room.alphabet room.stopFit
  have all := tail.fits_of_room room.alphabet bounds (Padding.occupied_le rows interval cap)
  exact ⟨layout,header,layout ▸ tail,layout ▸ all⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
