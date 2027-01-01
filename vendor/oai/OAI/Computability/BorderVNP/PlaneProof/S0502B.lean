module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public import OAI.Computability.BorderVNP.PlaneProof.S0496
public import OAI.Computability.BorderVNP.PlaneProof.S0470
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0362
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0441
public import OAI.Computability.BorderVNP.PlaneProof.S0498
public import OAI.Computability.BorderVNP.PlaneProof.S0493
public import OAI.Computability.BorderVNP.PlaneProof.S0453B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalJointProfileRouteClock

/-! # Joint profile publication and four-pass transmission on the same native execution -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.ProcessorSlots

open VPVNP VPVNP.BurstRAM RoutingISA RoutingISA.Pins RoutingISA.Evaluator Transmission
open PackedHistoryCircuit Packing BorderVNP.Cube BorderVNP.Cube.Physical LocalRow
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0470 (groups_deterministic)

/-- The actual boot, substituted pin, reconstructed geometry, demand publication and
group schedule lead directly into the real send/receive passes. The startup and the
sparse-literal scan are charged once even though their code occurs in the profile
reader and the route estimate uses the same allowances. -/
theorem profile_route_visit_charge {w k : ℕ} (f : BroadcastFrame) {pub : Arg → Word w}
    {mac : TeamOpcode.Macros w 8} {bank : Bank w} {initial : Memory w} {es z saved}
    (boot : Runs pub mac JointHeader.bootHeader bank initial es z saved) (stable : f.Stable (readings z))
    (positive : (saved f.dst).val ≠ 0)
    (pins : (Fin k → Bool) ≃ Pins.Return pub mac (Function.update z 10 (saved f.dst)) saved)
    (streams : ∀ b, (pins b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (profile : (Fin k → Bool) ≃ Returns (withStartup pinGeometry) pub mac bank initial)
    (guesses : ∀ b, (profile b).val.1.flatMap TeamRAM.Event.choices = List.ofFn b)
    (b : Fin k → Bool) (geometry count teams sites : ℕ) (ar : CubeArena.Layout) (dir : Directory.Layout)
    {R : ℕ} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {decl : LengthDeclaration ar.n ar.header.d}
    {group : Fin ar.header.d → Fin (R+1)} (layout : Pins.Layout) (scheduled : ℕ) {pass : Prop}
    (paid : traceCost (profile b).val.1 ≤ jointBudget count w+f.readTicks+2+
      (pinSetup.slots+17*(f.processors*f.literal)+1)+geometry)
    (directory : Returns (.seq PrivatePlacement.program Directory.ISA.program) pub mac
      (profile b).val.2.1 (profile b).val.2.2)
    (scan : traceCost directory.val.1 ≤ deliveryScanTicks dir.entries teams sites)
    (clocked : PublicSchedule ar dir pp lp owner decl group layout pub mac directory.val.2.1 directory.val.2.2 scheduled pass)
    (before : Returns (beforeRoute epochPlacement (scheduleGroups ar.n (Tally.selectorWidth ar.n ar.K ar.h))) pub mac
      (pins b).val.2.1 (pins b).val.2.2)
    (routed : Returns route pub mac before.val.2.1 before.val.2.2)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (ordered : l.Ordered) (rows : l.RowsFit w row)
    (frame : (pub 0).val=l.frame) (loaded : l.frameFields (readings before.val.2.2))
    (original : l.recordsMatch row (readings before.val.2.2)) (atFrame : f.At (readings pub) (readings before.val.2.2))
    (fit : f.Fits w (pub 0).val) (size : f.teams=l.teams)
    (capacity : ∀ u v, f.header+Routing.legLoad al.teamCount (l.widthMatrix row) u v+
      Routing.legLoad al.teamCount (l.widthMatrix row) v u ≤ f.capacity)
    (ranges : ∀ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) → RouteRanges l pub mt) :
    ∃ mt : Memory w, l.Image row (readings before.val.2.2) (readings mt) ∧
      traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1+traceCost routed.val.1 ≤
        coreTicks count f l row (tableRange l mt) (directoryFrame pub mt 0) +
          (geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled) := by
  let upperFront := traceCost es+2+traceCost (pins b).val.1+traceCost before.val.1
  let groupTicks := geometry+ScheduleClock.beforeDirectory teams sites dir.entries+scheduled
  obtain ⟨actual,groupRun,_,cost⟩ := beforeRoute_after_profile f boot stable positive pins streams profile guesses b
    ar.n (Tally.selectorWidth ar.n ar.K ar.h) before
  obtain ⟨esame,bsame,msame⟩ := actual.property.unique_of_deterministic (by decide) directory.property
  have identical : actual = directory := Subtype.ext (Prod.ext esame (Prod.ext bsame msame))
  subst actual
  obtain ⟨_,_,_,actualSchedule,_,groupCost⟩ := clocked.1 (clocked.2 groupRun.property).1
  have groupBound : traceCost groupRun.val.1 ≤ scheduled := by
    rw [(groupRun.property.unique_of_deterministic (groups_deterministic ..) actualSchedule.runs).1]
    exact groupCost
  have scanBound : traceCost directory.val.1 ≤ ScheduleClock.beforeDirectory teams sites dir.entries := by
    simpa only [deliveryScanTicks,ScheduleClock.beforeDirectory,Nat.add_assoc] using scan
  change upperFront = _ at cost
  have prior : upperFront ≤ (jointBudget count w+f.readTicks+2)+(pinSetup.slots+17*(f.processors*f.literal)+1)+groupTicks := by
    dsimp only [groupTicks]
    omega
  obtain ⟨mt,image,physical⟩ := coreTicks_covers_profile_route l row pub mac before.val.2.1 before.val.2.2
    al ordered rows frame loaded original f atFrame fit size capacity ranges count upperFront groupTicks prior
  exact ⟨mt,image,physical routed⟩

end TeamContraction.ProcessorSlots

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsBucketStored

/-! # Reading each cell's actual sparse exterior from the published directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments

variable {l : Layout} {m : ℕ → ℕ} {w : ℕ} (fit : l.Fits w m)
variable (b : FragmentBucket.Layout) (count : b.rows=(l.stream m).length) (cells : b.cells=l.cells)
local notation "tag" => l.bucketTag fit b count cells
local notation "row" => l.bucketRow m b count

/-- Enumerating the physically published ordinals gives the producer's true source list. -/
theorem Layout.bucket_enumeration (l : Layout) (m : ℕ → ℕ) (b : FragmentBucket.Layout)
    (count : b.rows=(l.stream m).length) : List.ofFn (l.bucketRow m b count)=l.stream m := by
  rw [List.ofFn_congr count]
  exact List.ofFn_get (l.stream m)

/-- The actual global cell's original dense supplied pointer, width, compact header and
report suffix determine the native sparse exterior writer's row. -/
def Layout.bucketOwned (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) : SparseExterior.Owned :=
  ⟨c.val,m (l.host.cells+2*c.val+1),FragmentBucket.start tag c.val,
    ⟨m (l.supplied+c.val),spans (l.stream m) data c.val,tail⟩⟩

/-- A bucket result publishes the ordinal and number of the true source spans of the cell. -/
theorem Layout.bucket_header {before z : NatState} (data : ℕ → ℕ → Bool) (c : Fin b.cells)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z) :
    z.mem (b.pairs+2*c.val)=FragmentBucket.start tag c.val ∧
      z.mem (b.pairs+2*c.val+1)=(spans (l.stream m) data c.val).length :=
  SparseExterior.Native.cell_header row data c _ (l.bucket_enumeration m b count) (fun _ => rfl) result

/-- The sorted memory supplies every physical triple of the cell's genuine source stream.
The individual live and report bits are read from the same memory as the triples. -/
theorem Layout.bucket_stored {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tb : ℕ) (tail : List Bool)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before (.ofWords t mt))
    (read : ∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat)
    (report : CompactWrite.Source mt tb tail) :
    SparseExterior.Native.Stored mt (b.triples+3*FragmentBucket.start tag c.val) tb
      (spans (l.stream m) data c.val) tail := by
  apply SparseExterior.Native.stored_from_bucket row data c _ (l.bucket_enumeration m b count)
    (fun _ => rfl) result _ tb tail report
  intro r hr
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
  obtain ⟨hm,owner⟩ := List.mem_filter.mp hq
  exact Quad.span_reads _ _ _ (read q hm (of_decide_eq_true owner))

/-- The joined emitter and bucketer preserve each preceding physical word other
than the emitter's count publication. This applies to the original data lanes and the
guessed report suffix, as well as earlier header and task arrays. -/
theorem Layout.preserved_before_quads {before z : NatState} (image : before.mem=l.image m)
    (result : FragmentBucket.Result b tag (fun i => fieldValue (row i)) before z)
    (a : ℕ) (clear : a≠l.control+29) (low : a<l.quads)
    (separate : l.quads≤b.pairs ∧ l.quads≤b.triples ∧ l.quads≤b.cursors) : z.mem a=m a := by
  rw [result.other a (Or.inl (low.trans_le separate.1)) (Or.inl (low.trans_le separate.2.1))
    (Or.inl (low.trans_le separate.2.2)),image]
  exact FragmentArena.image_below l m a low clear

/-- Populate the native per-owned-cell traversal input from the actual stable bucket
result and the original dense task and header words. -/
theorem Layout.bucket_initial {before : NatState} {t : Bank w} {mt : Memory w}
    (data : ℕ → ℕ → Bool) (c : Fin b.cells) (tail : List Bool) (batch : SparseExterior.Layout)
    (i : ℕ) (pair : batch.pairs=b.pairs) (triple : batch.triples=b.triples)
    (result : FragmentBucket.Result b tag (fun j => fieldValue (row j)) before (.ofWords t mt)) :
    let o := Layout.bucketOwned fit b count cells data c tail
    readings mt (batch.six+6*i)=c.val → readings mt (batch.six+6*i+2)=o.field.width →
    readings mt (batch.tasks+7*i+2)=o.dense → readings mt (batch.tasks+7*i+3)=o.field.width+tail.length →
    (∀ q ∈ l.stream m, q.cell=c.val → ∀ j : Fin q.width, readings mt (q.source+j.val)=(data q.cell (q.start+j.val)).toNat) →
    CompactWrite.Source mt (o.dense+o.field.width) tail → o.Fits batch i w →
    SparseExterior.Ordered o.field.width 0 o.field.spans →
    SparseExterior.Native.Room w (batch.triples+3*o.first) (o.dense+o.field.width) (o.dest batch)
      o.field.bytes.length o.field.spans o.field.tail →
    o.Initial batch i mt := by
  intro o num width base size read report bound order room
  obtain ⟨first,length⟩ := Layout.bucket_header fit b count cells data c result
  refine ⟨⟨num,width,base,size,?_,?_⟩,?_,bound,order,room⟩
  · exact pair ▸ first
  · exact pair ▸ length
  · exact triple ▸ Layout.bucket_stored fit b count cells data c (o.dense+o.field.width) tail result read report

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellSparseExteriorNativeOwned

/-! # Initial native exterior task of a genuinely owned signed cell -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SparseExterior

open FragmentBucket Diagonal.ExternalSew.Fragments VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0441 (batch_regions)

variable {w : ℕ} (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : ℕ → ℕ)
    (fit : f.Fits w orig) (cells : a.fragments.cells=f.cells)

local notation "B" => a.fragments.bucket (List.length (f.stream orig))
local notation "tagOf" => f.bucketTag fit B rfl cells
local notation "quadAt" => f.bucketRow orig B rfl

/-- Its true global ordinal, sorted triple start, dense bank and compact input. -/
noncomputable def emittedOwned (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool) (dense width : ℕ) (tail : List Bool) : Owned :=
  ⟨c.val,dense,start tagOf c.val,⟨width,spans (f.stream orig) data c.val,tail⟩⟩

/-- The bucket output plus the physical task and report scan supply every
precondition of the per-owned-cell writer. Only the assigned cell's data
words enter this statement. The other teams' inputs may differ. -/
theorem initial_from_emission (c : Fin a.fragments.cells) (data : ℕ → ℕ → Bool)
    (dense width : ℕ) (tail : List Bool) (frame ctl count i : ℕ) {before : NatState}
    (bankRegs : Bank w) (bucketMem m : Memory w)
    (result : Result B tagOf (fun j => FragmentRows.fieldValue (quadAt j)) before (.ofWords bankRegs bucketMem))
    (kept : ∀ addr, (a.fragments.pairs ≤ addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream orig).length) →
      readings m addr=readings bucketMem addr)
    (header : readings m (a.before.six+6*i)=c.val ∧ readings m (a.before.six+6*i+2)=width)
    (task : readings m ((a.tasks 0 0 0 0).tasks+7*i+2)=dense ∧
      readings m ((a.tasks 0 0 0 0).tasks+7*i+3)=width+tail.length)
    (ordered : Ordered width 0 (spans (f.stream orig) data c.val))
    (reads : ∀ r ∈ spans (f.stream orig) data c.val, r.Reads m)
    (reports : CompactWrite.Source m (dense+width) tail)
    (low : ∀ r ∈ spans (f.stream orig) data c.val, r.source+r.bits.length≤a.fragments.start)
    (tailLow : dense+width+tail.length≤a.fragments.start)
    (extent : (encode width tail 0 (spans (f.stream orig) data c.val)).length≤a.fragments.stride)
    (capacity : (f.stream orig).length≤a.fragments.capacity)
    (idx : i<a.cube.cells ∧ i<a.p.report.cells)
    (wide : 7<2^w) (high : (a.tasks 0 0 0 0).scratch<2^w) :
    (emittedOwned a f orig fit cells c data dense width tail).Initial (batchLayout a frame ctl count) i m := by
  let o := emittedOwned a f orig fit cells c data dense width tail
  let sp := spans (f.stream orig) data c.val
  let first := start tagOf c.val
  have enum : List.ofFn quadAt=f.stream orig := List.ofFn_getElem
  have own (j : Fin (f.stream orig).length) : (tagOf j).val=(quadAt j).cell := rfl
  obtain ⟨p,h⟩ := Native.cell_header quadAt data c (f.stream orig) enum own result
  change readings bucketMem (a.fragments.pairs+2*c.val)=first at p
  change readings bucketMem (a.fragments.pairs+2*c.val+1)=sp.length at h
  have num : FragmentBucket.count tagOf c = sp.length := (result.counts c).symm.trans h
  have past : first+sp.length≤(f.stream orig).length := by
    rw [←num]
    change start tagOf c.val+FragmentBucket.count tagOf c≤(f.stream orig).length
    exact (start_step tagOf c).symm.le.trans (start_le_rows tagOf (Nat.succ_le_of_lt c.isLt))
  have bankRows := Native.rows_from_bucket quadAt data c (f.stream orig) enum own result
  have inputRows : Native.Stored m (a.fragments.triples+3*first) (dense+width) sp tail := by
    refine ⟨?_,reads,reports⟩
    intro j
    have row := bankRows j
    have words (k : ℕ) (hk : k<3) :
        readings m (a.fragments.triples+3*first+3*j.val+k)=readings bucketMem (a.fragments.triples+3*first+3*j.val+k) := by
      have hi := j.isLt
      apply kept _ (.inr ⟨by omega,by omega⟩)
    exact ⟨(words 0 (by decide)).trans row.logical,(words 1 (by decide)).trans row.physical,
      (words 2 (by decide)).trans row.length⟩
  have layout := batch_regions a
  have scratch : (a.tasks 0 0 0 0).scratch=(a.tasks 0 0 0 0).tasks+7*a.cube.cells := rfl
  have lim : a.fragments.limit≤2^w := by omega
  have room := Native.room_from_arena a.fragments c.val first (dense+width) _ sp tail c.isLt
    (past.trans capacity) low tailLow extent lim
  have countEnd : a.fragments.counts+c.val<a.fragments.limit := by
    have := c.isLt
    dsimp only [FragmentArena.Layout.limit]; omega
  have tableFits := room.tableFits
  have tailFits := room.reportFits
  have outFits := room.outputFits
  have pairLo : a.fragments.pairs+2*a.fragments.cells≤a.fragments.triples := le_rfl
  have tripleLow : a.fragments.triples≤a.fragments.limit := by
    dsimp only [FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external,
      FragmentArena.Layout.cursors]; omega
  have ci := c.isLt
  have firstKept := kept (a.fragments.pairs+2*c.val) (.inl ⟨by omega,by omega⟩)
  have secondKept := kept (a.fragments.pairs+2*c.val+1) (.inl ⟨by omega,by omega⟩)
  change o.Initial _ _ _
  refine ⟨⟨header.1,header.2,task.1,task.2,firstKept.trans p,secondKept.trans h⟩,inputRows,?_,ordered,room⟩
  refine ⟨wide,?_,?_,?_,?_,tailFits,outFits,?_,?_⟩
  · change a.before.six+6*i+2<2^w; omega
  · change (a.tasks 0 0 0 0).tasks+7*i+3<2^w; omega
  · change a.fragments.pairs+2*c.val+1<2^w; omega
  · change a.fragments.triples+3*(first+sp.length)<2^w
    rw [Nat.mul_add]; omega
  · change a.fragments.counts+c.val<2^w; omega
  · omega

end RoutingISA.SparseExterior

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterOwnedHostColumns

/-! # Source rows at the physical host program after a genuine distributed return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows
open Scatter.Assignment DiagonalTallyPacketEmit FiniteEvaluator Evaluator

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

/-- The complete returned team image retains the input of the actual data descriptor
compiler at every immutable low geometry or public table word below the records. -/
theorem SharedWriters.owned_data_input_static (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (x : ℕ) (before : x < ar.records) (extent : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
    (emitter : x ≠ readings (H u).pub 0+13) (directory : x ≠ readings (H u).pub 0+46) :
    readings (F.output u) x = readings W.dataInput x := by
  have no13 : x ≠ g.frame+13 := (handoff.frame u) ▸ emitter
  have no46 : x ≠ readings (F.pub u) 0+46 := (handoff.pub u) ▸ directory
  have returned := writer.owned_output_static symbols handoff receipt u x before extent no13 no46
  have same : W.sharedInput x = W.dataInput x := by
    rw [W.dataImage ready,DataWriter.publish,Function.update_of_ne (show x ≠ ((H u).pub 0).val+13 from emitter),
      Packing.Directory.ISA.putWords_outside _ _ _ _ (.inl (records ▸ before))]
  exact returned.trans ((congrFun source x).trans (congrArg Fin.val same))

/-- At an actual owned return, the host reads exactly the true cells, widths, chosen
product labels, within-bin ordinal and packet triples from the physical geometry.
The table indices and all five dynamic host sizes refer to that team's returned RAM. -/
theorem SharedWriters.owned_host_columns (writer : SharedWriters f g src)
    (symbols : SymbolFrame g (src anchor) ar.header.blocks ar.K ar.h decl group)
    (handoff : OwnedHandoff f g src ar decl group template id count F)
    {q : NativeAssignments.Routed (b := ar.b) (s := ar.s) owners}
    (receipt : ObservedOwned ar decl group F owners (f.receivedRows g group) q) (u : Fin (R+1))
    {controls broadcast width : ℕ} {rr rt : Bank w} {initial last : Memory w} {es : List (TeamRAM.Event w)}
    (W : WriterHistory ar.n width (H u).pub (H u).macros rr initial es rt last)
    (ready : DataReady (H u).pub W.dataInput)
    (records : (DataWriter.layout (readings (H u).pub) (readings W.dataInput)).output = ar.records)
    (source : src u = readings W.sharedInput)
    (il : NativeIntervals.Layout) (before dir : ℕ → ℕ)
    (interval : il.Image before il.count dir) (fit : il.Fits w before)
    (fields : il.Fields before) (atFrame : il.frame = readings (H u).pub 0)
    (space : HostScatter.CableColumns ar il.frame il before) (widths : il.widths = ar.widthBase)
    (low : ∀ x < ar.publicBase, dir x = readings initial x)
    (entry : NativeEntry ar il.frame controls decl.1 R (LocalRow.powerHeaderImage ar broadcast dir) (readings initial) (readings W.dataInput))
    (pair : readings initial (il.frame+91) = ar.pairDirectory)
    (packetWidth : readings initial (il.frame+93) = Tally.bankWidth ar.n ar.b ar.h ar.K ar.s)
    (selWidth : readings initial (il.frame+94) = Tally.selectorWidth ar.n ar.K ar.h) :
    HostScatter.ResidentRows (HostScatter.Layout.fromFrame (readings (F.pub u) 0) (readings (F.output u)))
      il before dir (readings (F.output u)) ar.n ar.header.d ar.header.blocks ar.b ar.h ar.K ar.s := by
  let out := readings (F.output u)
  let host := HostScatter.Layout.fromFrame il.frame out
  have base : readings (F.pub u) 0 = il.frame := (congrFun (congrArg readings (handoff.pub u)) 0).trans atFrame.symm
  have gFrame : g.frame = il.frame := (handoff.frame u).trans atFrame.symm
  have primary : il.frame+112 ≤ ar.header.header := atFrame ▸ (handoff.room u).primary
  have same (x : ℕ) (hx : x < ar.records) (extents : x < ar.header.header+13 ∨ ar.publicBase ≤ x)
      (emitter : x ≠ il.frame+13) (directory : x ≠ il.frame+46) : out x = readings W.dataInput x := by
    exact writer.owned_data_input_static symbols handoff receipt u W ready records source x hx extents
      (atFrame ▸ emitter) (atFrame ▸ directory)
  have htop := ar.writer_order.1
  have original (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = readings initial (il.frame+j) := by
    have lo := (Nat.add_lt_add_left hj _).trans_le primary
    exact (same _ (lo.trans_le (secondary_le_records ar)) (.inl (by omega)) (Nat.add_left_cancel.mt h13)
      (Nat.add_left_cancel.mt h46)).trans (entry.low _ lo)
  have beforeFrame (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) : out (il.frame+j) = before (il.frame+j) := by
    have lo : il.frame+j < ar.publicBase := by omega
    have wi := ar.group_order.2.2.2.2.1
    have oi := ar.group_order.2.2.2.2.2.1
    have unchanged := interval.outside (il.frame+j) (by rw [widths]; omega) (by rw [space.ordinals]; omega)
    exact (original j hj h13 h46).trans ((low _ lo).symm.trans unchanged)
  have ptrs := handoff.source u
  have keep (j : ℕ) (hj : j < 112) (h13 : j ≠ 13) (h46 : j ≠ 46) :
      out (il.frame+j) = src u (il.frame+j) :=
    writer.owned_output_static symbols handoff receipt u _ ((Nat.add_lt_add_left hj _).trans_le
      (primary.trans (secondary_le_records ar))) (.inl (by omega)) (gFrame ▸ Nat.add_left_cancel.mt h13)
      (base ▸ Nat.add_left_cancel.mt h46)
  have hd : out (il.frame+63) = ar.header.header := (keep 63 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.header)
  have payload : out (il.frame+61) = ar.h*ar.b := (keep 61 (by decide) (by decide) (by decide)).trans (atFrame ▸ ptrs.setup.bc)
  have hostHeader : out (ar.header.header+7) = ar.header.blocks := by
    obtain ⟨_,_,_,_,pairEnd,hostEnd,_,_⟩ := ar.writer_order
    have group := ar.group_order
    apply (writer.owned_output_static symbols handoff receipt u _ (by omega) (.inl (by omega))
      (by rw [gFrame]; omega) (by rw [base]; omega)).trans
    exact ptrs.setup.blocks
  rw [base]
  apply HostScatter.residentRows_of_columns host space fit interval low entry primary same
  · obtain ⟨c,num,lab,alpha,_,ordinal⟩ := fields
    exact ⟨(beforeFrame 7 (by decide) (by decide) (by decide)).trans num,
      (beforeFrame 56 (by decide) (by decide) (by decide)).trans alpha,
      (beforeFrame 6 (by decide) (by decide) (by decide)).trans c,
      (beforeFrame 48 (by decide) (by decide) (by decide)).trans lab,
      (beforeFrame 58 (by decide) (by decide) (by decide)).trans ordinal,
      (original 91 (by decide) (by decide) (by decide)).trans pair⟩
  · exact ⟨by change out (out (il.frame+63)+7) = _; rw [hd,hostHeader],payload,
      (original 93 (by decide) (by decide) (by decide)).trans packetWidth,
      (original 94 (by decide) (by decide) (by decide)).trans selWidth⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end
