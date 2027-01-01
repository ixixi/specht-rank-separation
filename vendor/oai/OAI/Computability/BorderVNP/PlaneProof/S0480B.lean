module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0473B
public import OAI.Computability.BorderVNP.PlaneProof.S0313
public import OAI.Computability.BorderVNP.PlaneProof.S0383
public import OAI.Computability.BorderVNP.PlaneProof.S0474
public import OAI.Computability.BorderVNP.PlaneProof.S0422
public import OAI.Computability.BorderVNP.PlaneProof.S0439
public import OAI.Computability.BorderVNP.PlaneProof.S0467
public import OAI.Computability.BorderVNP.PlaneProof.S0429
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0446B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockMergeRangesGeometry

/-! # Public and original chunk intervals in the supplemental allocation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source CellPacket.Supplement
open DiagonalTallyCellReports CellPacketGeometry

private theorem chunk_intervals {Site : Type} (slot : Site → ℕ) (width : ℕ) (fs : Site → List Factor)
    (parts : List (Source.Part Site)) (base lo hi stop : ℕ)
    (publicEnd : base+(parts.flatMap Part.publicBuffer).length ≤ lo)
    (original : ∀ j, Part.original j ∈ parts → hi ≤ slot j ∧ slot j+width+(boxBody (fs j)).length ≤ stop) :
    ∀ c ∈ chunks slot width fs base parts, c.endSource ≤ lo ∨ hi ≤ c.base ∧ c.endSource ≤ stop := by
  induction parts generalizing base with
  | nil => simp [chunks]
  | cons h ps ih =>
    cases h with
    | publicWords xs =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.length_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inl (by change base+xs.length ≤ lo; omega)
      · exact ih (base+xs.length) (by omega) (fun j h => original j (List.mem_cons_of_mem _ h)) c rest
    | original j =>
      simp only [List.flatMap_cons,Part.publicBuffer,List.nil_append] at publicEnd
      intro c member
      obtain rfl | rest := List.mem_cons.mp member
      · exact .inr (original j List.mem_cons_self)
      · exact ih base publicEnd (fun j h => original j (List.mem_cons_of_mem _ h)) c rest

/-- The actual fixed-width public section, private site slots, and reserved
supplemental stride determine every chunk interval needed by the merge. -/
theorem MergeSections.of_public_private {Site : Type} (l : CellControlRows.Layout) (p : ℕ → Placed Site)
    (geom : ℕ → ℕ) (extra : ℕ → List Record) (description : ℕ)
    (publicEnd : ∀ c < l.cells, (p c).publicBase+((p c).parts.flatMap Part.publicBuffer).length ≤ l.sorted)
    (geometryBase : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) :
    MergeSections l p geom extra := by
  have whole (c : ℕ) : (p c).parts=prefixParts (p c)++[.publicWords (fieldList record (p c).rows++fieldList vector (p c).reports)] := rfl
  have endAt (c : ℕ) (hc : c<l.cells) := publicEnd c hc
  simp only [whole,List.flatMap_append,List.flatMap_singleton,Part.publicBuffer,List.length_append,fieldList,List.length_cons] at endAt
  constructor
  · intro c hc
    apply chunk_intervals _ _ _ _ _ _ _ _ (by have h := endAt c hc; omega)
    intro j member
    have site : Sum.inr j ∈ (p c).boxes := by
      obtain h | h := List.mem_cons.mp member
      · contradiction
      · obtain ⟨b,hb,eq⟩ := List.mem_map.mp h
        cases b with
        | inl fs => contradiction
        | inr k => cases eq; exact hb
    obtain ⟨lo,hi,fit⟩ := slots c hc j site
    exact ⟨lo,by omega⟩
  · intro c hc
    rw [geometryBase c hc]
    simp only [fieldList,List.length_cons]
    have h := endAt c hc
    omega
  · exact supplement

/-- The actual public inverse ranks put the complete ordinary words of
every cell before the descriptor bank, including its report-address suffix. -/
theorem publicSection_end {C p d H dest : ℕ} {S Orig E : Type} {D : SiteWords.Directory S Orig C}
    {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ} {fit : C+D.words.length+C ≤ 2^p}
    {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d} {π : Equiv.Perm (Fin (2^p))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π) (c : Fin C) :
    let r := sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)
    r.1+((plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c)).flatMap Part.publicBuffer).length ≤
      descriptorBank dest p := by
  intro r
  rw [←(buf.publicWords c).1]
  change dest+mem (dest+(2^p+(Markers.start fit c).val))+1+
    (mem (dest+(2^p+(Markers.stop fit c).val))-mem (dest+(2^p+(Markers.start fit c).val))-1) ≤ dest+(2^p+2^p)
  rw [buf.positions,buf.positions]
  have a := (π.symm (Markers.start fit c)).isLt
  have b := (π.symm (Markers.stop fit c)).isLt
  omega

/-- Obtain the public and opaque source intervals directly from the reconstructed
cell buffers, the actual received site slots, and the report stride. -/
theorem MergeSections.of_buffers {C bits d H dest description : ℕ} {S Orig E : Type}
    {D : SiteWords.Directory S Orig C} {pin : Orig → E} {arg : E → ℕ} {mem : ℕ → ℕ}
    {fit : C+D.words.length+C ≤ 2^bits} {space : C+(Schema.coords (D.referenceRows pin).length).length+C ≤ 2^d}
    {π : Equiv.Perm (Fin (2^bits))}
    (buf : Schema.Buffers D fit space dest H (fun i => ((D.referenceRows pin).get i).2)
      (fun i => ((D.referenceRows pin).get i).1) arg mem π)
    (l : CellControlRows.Layout) (p : ℕ → Placed Orig) (geom : ℕ → ℕ) (extra : ℕ → List Record)
    (cells : l.cells=C) (sorted : l.sorted=descriptorBank dest bits)
    (bases : ∀ c : Fin C, (p c.val).publicBase=(sectionRange mem dest (Markers.start fit c) (Markers.stop fit c)).1)
    (parts : ∀ c : Fin C, (p c.val).parts=plan (D.privateWires c) (D.cellBoxes c) (D.cellRecords c) (D.reports c))
    (geometry : ∀ c < l.cells, geom c=(p c).publicBase+((prefixParts (p c)).flatMap Part.publicBuffer).length)
    (slots : ∀ c < l.cells, ∀ j, Sum.inr j ∈ (p c).boxes → l.sorted+l.padded ≤ (p c).slot j ∧
      (p c).slot j+description ≤ l.supplemental ∧ (p c).headerWidth+(boxBody ((p c).factors j)).length ≤ description)
    (supplement : ∀ c < l.cells, ((extra c).flatMap record).length ≤ l.stride) : MergeSections l p geom extra := by
  apply MergeSections.of_public_private l p geom extra description _ geometry slots supplement
  intro c hc
  let i : Fin C := ⟨c,hc.trans_eq cells⟩
  rw [bases i,parts i,sorted]
  exact publicSection_end buf i

/-- The signed arena locates the typed task table above the report partition,
and the actual descriptor bank ends before the receiving cube cells. -/
theorem MergeArena.of_signed_layout (l : CellControlRows.Layout) (a : SignedTaskArena.Layout) (team frame offsets ctl : ℕ)
    (tasks : l.toLayout=a.tasks team frame offsets ctl) (cells : l.cells≤a.before.bound.cells)
    (sort : l.sorted+l.padded ≤ a.cube.cellBank) (supplement : l.supplemental=a.before.supplement)
    (stride : l.stride=a.before.bound.supplementStride) (counters : l.counters=a.before.counters)
    (merged : l.merged=a.before.merged) (four : l.four=a.before.four) : MergeArena l := by
  apply MergeArena.of_before l a.before cells supplement stride counters merged four
  · apply sort.trans
    apply (show a.cube.cellBank ≤ a.cube.stop from Nat.le_add_right ..).trans
    apply le_trans _ a.constants_le_before
    simp only [CubeConstants.arenaEnd,CubeConstants.idBase]
    omega
  · rw [tasks]
    exact Nat.le_add_right ..

/-- The allocation for this emitted report bounds the actual supplemental
records in its cell's reservation for every choice of the local cursor. -/
theorem allocated_binding_stride {pre : DiagonalTallyAllocation.BeforeTasks} {post : DiagonalTallyAllocation.AfterTasks}
    {banks : CellBanks.Layout} {rl : ReportLayout} {cs : List (ReportCell rl)} {q : ReportCursor}
    (allocation : ReportAllocation pre post banks rl cs q) (c : ReportCell rl) (hc : c∈cs) (cursor : LocalReportCursor) :
    ((bindingRows c.bundles cursor).flatMap record).length ≤ pre.bound.supplementStride := by
  rw [binding_words]
  exact allocation.supplements c hc

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeOpenRoom

/-! # Word bounds for the signed bundle and cell-control writers

The cable offset and live-port arrays occupy the geometry region. The host
directory precedes the receiving-cell banks. After the immutable cube deck and
fragment workspace, the report allocation reserves the two compact header
tables followed by the bundle ranges and payloads. This order also proves the
non-aliasing premises for the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing DiagonalTallyAllocation

variable {t : Layout} {frame offsets control live ports bundles width w : ℕ}

/-- Address placements and size ceilings for one reached public geometry. -/
structure Layout.OpenRoom (t : Layout) (frame offsets control live ports bundles width w : ℕ) : Prop where
  primary : frame+112 ≤ t.cube.hostDirectory
  offsetsLow : frame+112 ≤ offsets
  offsetsEnd : offsets+2*t.cube.cables+t.cube.cells ≤ t.cube.cellBank
  liveLow : frame+112 ≤ live
  liveEnd : live+2*ports+t.cube.cells ≤ t.cube.cellBank
  controlEnd : control+37 ≤ t.cube.header.header
  payloadEnd : t.p.bundlePayload+width ≤ t.cube.header.header
  rankEnd : t.p.bundleInverse+width ≤ t.cube.header.header
  markers : t.cube.cells+6*bundles+t.cube.cells ≤ width
  cells : t.cube.cells ≤ t.p.report.cells
  bundles : bundles ≤ t.p.report.bundles
  top : t.before.limit < 2^w

/-- The secondary header and full native host directory precede the receiving
banks, which in turn precede the signed report controls. -/
theorem Layout.open_table_order (t : Layout) :
    t.cube.header.header ≤ t.cube.cellBank ∧ t.cube.hostDirectory+2*t.cube.cells ≤ t.cube.cellBank ∧
    t.cube.cellBank ≤ t.before.start := by
  have pairBank : t.cube.pairBase ≤ t.cube.cellBank := Nat.le_add_right ..
  have header := t.cube.group_order.1.trans t.cube.separated.2.2.2.1
  have records : t.cube.records ≤ t.cube.pairBase := by
    dsimp only [CubeArena.Layout.pairBase,TableLayout.reserveEnd]
    omega
  have deck : t.cube.stop ≤ CubeConstants.arenaEnd t.cube.stop t.id := by
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  exact ⟨header.trans pairBank,records.trans pairBank,
    t.cube.separated.2.2.2.2.2.trans (deck.trans t.constants_le_before)⟩

private theorem before_order (a : BeforeTasks) :
    a.start ≤ a.supplement ∧ a.supplement+a.bound.supplementStride*a.bound.cells=a.counters ∧
    a.counters+2*a.bound.cells=a.merged ∧ a.merged+a.bound.cells=a.four ∧
    a.four+4*a.bound.cells=a.six ∧ a.six+6*a.bound.cells=a.ranges ∧
    a.ranges+2*a.bound.cells=a.bundleTable ∧ a.bundleTable+6*a.bound.bundles=a.limit := by
  refine ⟨Nat.le_add_right ..,?_,rfl,rfl,rfl,rfl,rfl,rfl⟩
  rw [BeforeTasks.counters,Nat.mul_comm a.bound.cells a.bound.supplementStride]

section

variable (room : t.OpenRoom frame offsets control live ports bundles width w)
include room

/-- The two input sort banks lie below both compacted output arrays, whose
full length-only capacity fits in the machine address width. -/
theorem Layout.OpenRoom.bundle_fit : (t.bundleLayout frame control bundles).Fits w width := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have bundle : bundles ≤ t.before.bound.bundles := room.bundles
  have primary := room.primary
  have controlEnd := room.controlEnd
  have payloadEnd := room.payloadEnd
  have rankEnd := room.rankEnd
  have top := room.top
  constructor
  · change frame+92 < 2^w; omega
  · change control+21 < 2^w; omega
  · exact room.markers
  · change t.p.bundlePayload+width < 2^w; omega
  · change t.p.bundleInverse+width < 2^w; omega
  · change t.before.ranges+2*t.cube.cells < 2^w; omega
  · change t.before.bundleTable+6*bundles < 2^w; omega
  · exact Or.inl (show t.before.ranges+2*t.cube.cells ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.ranges by omega)
  · exact Or.inr (show t.p.bundleInverse+width ≤ t.before.bundleTable by omega)
  · exact Or.inr (show t.p.bundlePayload+width ≤ t.before.bundleTable by omega)

/-- The true signed cell-control layout is safe for every reached ownership
choice. Even its two per-cell bundle ordinal reads lie outside both tables
being written and outside the published frame count. -/
theorem Layout.OpenRoom.controls_fit (team : ℕ) : (t.controlRows team frame offsets control live ports).Room w := by
  obtain ⟨hdr,bank,start⟩ := t.open_table_order
  obtain ⟨sp,ct,mg,four,six,ranges,rows,last⟩ := before_order t.before
  have primary := room.primary
  have offsetsLow := room.offsetsLow
  have offsetsEnd := room.offsetsEnd
  have liveLow := room.liveLow
  have liveEnd := room.liveEnd
  have controlEnd := room.controlEnd
  have top := room.top
  have cell : t.cube.cells ≤ t.before.bound.cells := room.cells
  have supplement := Nat.mul_le_mul_left t.before.bound.supplementStride cell
  constructor
  · change frame+112 < 2^w ∧ control+19 < 2^w; omega
  · change t.cube.hostDirectory+2*t.cube.cells < 2^w ∧
      offsets+2*t.cube.cables+t.cube.cells < 2^w ∧ live+2*ports+t.cube.cells < 2^w ∧ t.before.ranges+2*t.cube.cells < 2^w
    omega
  · change t.before.four+4*t.cube.cells < 2^w ∧ t.before.six+6*t.cube.cells < 2^w; omega
  · change t.before.supplement+t.before.bound.supplementStride*t.cube.cells < 2^w ∧
      t.before.counters+2*t.cube.cells < 2^w ∧ t.before.merged+t.cube.cells < 2^w
    omega
  · intro c hc a ha hout
    change c < t.cube.cells at hc
    change a=t.cube.hostDirectory+2*c ∨ a=t.cube.hostDirectory+2*c+1 ∨
      a=offsets+2*t.cube.cables+c ∨ a=live+2*ports+c ∨ a=t.before.ranges+2*c ∨ a=t.before.ranges+2*c+1 at ha
    change (t.before.four ≤ a ∧ a < t.before.four+4*t.cube.cells) ∨
      (t.before.six ≤ a ∧ a < t.before.six+6*t.cube.cells) ∨ a=frame+90 at hout
    omega
  · change (t.before.four+4*t.cube.cells ≤ t.before.six ∨ t.before.six+6*t.cube.cells ≤ t.before.four) ∧
      frame+112 ≤ t.before.four ∧ frame+112 ≤ t.before.six
    omega

end

/-- The end of the signed reader covers all pre-task report reservations,
including the two compact tables and the bundle ranges and output. -/
theorem Layout.before_limit_le_endAddress (t : Layout) (w u v k : ℕ) : t.before.limit ≤ t.endAddress w u v k := by
  have tasks : t.before.limit ≤ t.after.start := by
    dsimp only [Layout.after,TypedTaskBuilder.Layout.windowsEnd]
    omega
  have tally : t.after.start ≤ t.after.localBase := by
    rw [AfterTasks.localBase,t.after.footprint]
    omega
  apply (tasks.trans tally).trans
  dsimp only [Layout.endAddress,Layout.entry,DiagonalResidueRAM.gateBase,Layout.valuation,Layout.tallyBits]
  omega

/-- Specialize the room proof to actual geometry output addresses. The sort
banks are a pair of adjacent blocks at the chosen output column. The geometry
allocator places every used output column before the secondary cube header. -/
theorem Layout.openRoom_of_geometry (t : Layout) {frame fresh profile gates outputs bits J ports bundles width w sortColumn u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (routing : t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+37)) ≤ outputs)
    (sort : sortColumn+2*width ≤ outputs)
    (cube : t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w)
    (payload : t.p.bundlePayload = GeometryAdvice.Allocation.dest fresh profile gates outputs bits+sortColumn)
    (rank : t.p.bundleInverse = t.p.bundlePayload+width)
    (markers : t.cube.cells+6*bundles+t.cube.cells ≤ width)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : bundles ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    t.OpenRoom frame tables.ends (RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports)
      tables.livePairs ports bundles width w := by
  intro origin tables
  have afterFrame : frame+112 ≤ origin := by
    dsimp only [origin,GeometryAdvice.Allocation.dest,GeometryAdvice.Allocation.temp]; omega
  have endCols : origin+outputs ≤ t.cube.header.header := by
    rw [cube]
    dsimp only [GeometryAdvice.Allocation.stop,GeometryAdvice.Allocation.packed,GeometryAdvice.Allocation.dense,origin]; omega
  have hdrBank := t.open_table_order.1
  obtain ⟨hdr,_,_,_,_,_,power,powers,group,team,owner,pair,_⟩ := t.cube.group_order
  have ctl : RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports+37 ≤ origin+outputs := by
    dsimp only [RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count] at routing ⊢
    omega
  constructor
  · omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · dsimp only [tables,RoutingOutputs.bases]; omega
  · dsimp only [tables,RoutingOutputs.controlsBase,RoutingOutputs.bases] at ctl ⊢; omega
  · exact ctl.trans endCols
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · change t.p.bundlePayload=origin+sortColumn at payload; omega
  · exact markers
  · exact cells
  · exact count
  · exact (t.before_limit_le_endAddress w u v k).trans_lt word

/-- The concrete signed profile emits routing words, private markers, 28 task
controls and nine fragment controls, then the chosen prefix, both marked
header banks, and the remaining outputs. Its literal output arity supplies
the two output-room premises directly. -/
theorem Layout.openRoom_of_profile (t : Layout) {frame fresh profile gates bits J ports b q o w u v k : ℕ}
    (low : frame+112 ≤ fresh)
    (markers : t.cube.cells+6*J+t.cube.cells ≤ 2^b)
    (cells : t.cube.cells ≤ t.p.report.cells) (count : J ≤ t.p.report.bundles)
    (word : t.endAddress w u v k < 2^w) :
    let outputs := t.cube.cables*3+(RoutingOutputs.count t.cube.cables t.cube.cells J ports+
      ((t.cube.cells+(J+t.cube.cells))+(28+(9+(q+((2^b+2^b)+o))))))
    let origin := GeometryAdvice.Allocation.dest fresh profile gates outputs bits
    let tables := RoutingOutputs.bases origin t.cube.cables t.cube.cells J
    let control := RoutingOutputs.controlsBase origin t.cube.cables t.cube.cells J ports
    t.cube.header.header = GeometryAdvice.Allocation.stop fresh profile gates outputs bits w →
    t.p.bundlePayload = control+37+q → t.p.bundleInverse = t.p.bundlePayload+2^b →
    t.OpenRoom frame tables.ends control tables.livePairs ports J (2^b) w := by
  intro outputs origin tables control cube payload rank
  let sortColumn := t.cube.cables*3+RoutingOutputs.count t.cube.cables t.cube.cells J ports+
    (t.cube.cells+(J+t.cube.cells))+37+q
  apply t.openRoom_of_geometry (sortColumn:=sortColumn) low _ _ cube _ rank markers cells count word
  · dsimp only [outputs]; omega
  · dsimp only [sortColumn,outputs]; omega
  · rw [payload]
    change control+37+q=origin+sortColumn
    dsimp only [control,sortColumn,RoutingOutputs.controlsBase,RoutingOutputs.bases,RoutingOutputs.count]
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedReceivedScale

/-! # Joint size of signed reports, compact compiler operands and actual sewn rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover BorderVNP.Epoch Packing Packing.DeckGrid Packing.Inherited Packing.PhysicalEpochs TeamScales Filter
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule
open scoped Classical BorderVNP.Epoch.Cube

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m} {S : SiteSchedule e}
    {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- The scalar cap for the full signed directory, after adding its actual
zero and equality intervals to the complete named history. -/
def signedMarkedLimit (copies initialCap coefficient mass : ℕ) :=
  max (max 2 (max copies initialCap)) (max (coefficient*(mass+1)) (max 1 (15*mass)))

/-- The joint source range used by the physically prepared report array. -/
structure SignedReceivedScale (M ext w gadgets mass low Z digitBound : ℕ) : Prop where
  program : 1042*mass ≤ M
  publicWord : 0 < w
  wordFit : w ≤ M
  digitFit : M < 2^w
  gadgetsFit : gadgets ≤ M+1
  space : 3*M+gadgets*w ≤ ext
  digits : w ≤ digitBound
  marked : 3*M+Z ≤ 4*(M+ext+1)^3
  relative : low ≤ 4*(M+ext+1)^3

set_option maxHeartbeats 1000000 in
/-- The physical word width, private checker, actual tilted grid and shared
subtotal layout work at one length threshold before any chart or wire assignment. -/
theorem JointSchedule.eventually_signed_received_scale (b : JointSchedule s (E+1) deg Q A B j)
    (header gadgets : ℕ) (large : E+2 ≤ deg) :
    ∀ᶠ n : ℕ in atTop,
      let r := stretch b.ρ n
      let d := CoverScale.initialDepth (Cube D) r n-1
      let axes := Fintype.card (Cube D)
      let K₀ := seedBoxCapacity n r axes d (Fintype.card (Direction axes))
      let copies := TeamScales.width n s.α
      let mass := S.publicProgramFactor^epochs s.τ n*initialMass (D:=D) n r d copies header
      let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
      SignedReceivedScale (TeamScales.width n (1/5)) (TeamScales.width n (1/4)) (b.physical.word n) gadgets
        mass (max (tableLimit e) (max 8 K₀)) (signedMarkedLimit copies K₀ C₀ mass) ((logWidth r n+1)^(E+2)) := by
  let C₀ := (birthWordCoefficient e+8)*(BankCharges.bound e+1)*(S.populationFactor+2)
  let g := max gadgets (max 8 (tableLimit e))
  filter_upwards [b.eventually_signed_program_mass header 1042,b.eventually_signed_report_room g C₀ large] with n charge room
  intro r d axes K₀ copies mass C
  let M := TeamScales.width n (1/5)
  let ext := TeamScales.width n (1/4)
  let w := b.physical.word n
  have hm : mass≤M := (Nat.le_mul_of_pos_left _ (by decide : 0<1042)).trans charge
  have positive : 0 < S.publicProgramFactor := by
    unfold SiteSchedule.publicProgramFactor SiteSchedule.bankRecordFactor Epoch.Round.epochRecordFactor
    positivity
  have init : initialMass (D:=D) n r d copies header ≤ mass := Nat.le_mul_of_pos_left _ (Nat.pow_pos positive)
  have seed := SeedPlan.seedScalar_le_mass (D:=D) (n:=n) (r:=r) (d:=d) (copies:=copies) (headerFactor:=header)
  change max 2 (max copies (max K₀ (2*copies*K₀))) ≤ _ at seed
  have src : max 2 (max copies K₀) ≤ M :=
    (max_le_max_left _ (max_le_max_left _ (le_max_left ..))).trans (seed.trans (init.trans hm))
  obtain ⟨hw,word,digit,fit,space,digits,marked⟩ := room
  have gadgetsFit : gadgets≤g := le_max_left ..
  have columns : max 8 (tableLimit e) ≤ g := le_max_right ..
  refine ⟨charge,hw,word,digit,gadgetsFit.trans fit,?_,digits,?_,?_⟩
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_right w gadgetsFit) _).trans space
  · exact marked mass (max 2 (max copies K₀)) (signedMarkedLimit copies K₀ C mass) hm src le_rfl
  · change max (tableLimit e) (max 8 K₀) ≤ 4*(M+ext+1)^3
    have basis : M+1 ≤ 4*(M+ext+1)^3 := by nlinarith [Nat.zero_le (M^2*ext),Nat.zero_le (M*ext^2)]
    omega

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedDemandLabels

/-! # Selection of the signed cube placement on every attained public history -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Crossing Cover Epoch Epoch.Round Shortening Shortening.Adaptive Packing PhysicalEpochs DeckGrid
open TeamScales Filter ExternalSew ParseBatch ParseBatchVerifier Prewire
open PackedHistoryCircuit.Normalized PackedHistoryCircuit.Normalized.SelectedSchedule EnrichedOuter
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxRecDepth 6000
set_option maxHeartbeats 2400000

variable {D m : ℕ} [NeZero D] {K : Type} [Field K] {e : PaidIdentity K D m}
    {S : PackedHistoryCircuit.Normalized.SiteSchedule e} {a extra E deg Q A B j : ℕ} {s : EpochScales S a extra}

/-- One threshold supplies all numerical and structural assumptions of the
native conditional-mean placement on the selected signed startup's own rows. -/
theorem JointSchedule.eventually_signed_label_rows (b : JointSchedule s E deg Q A B j) (header : ℕ) :
    ∀ᶠ n : ℕ in atTop,
    let r := stretch b.ρ n
    let d := CoverScale.initialDepth (Cube D) r n-1
    let T := epochs s.τ n
    let copies := width n s.α
    let R := b.physical.teamsPred n
    ∀ work : ℕ, ∀ plan : SeedPlan S n r d T copies header work,
      ∃ count : (fan S)^T*copies=R+1, plan.SignedLabelRows count (b.physical.link n) a s.α ((s.τ:ℝ)/5) := by
  have α0 : 0 < (s.α:ℝ) := by exact_mod_cast s.alpha_pos
  have litPositive : 0 < 1-(s.α:ℝ)/3 := by linarith [s.alpha_small]
  have litLarge := ((tendsto_rpow_atTop litPositive).comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_ge_atTop 2
  filter_upwards [b.eventually_signedSewnWidths (1/2) (by norm_num),b.eventually_signedSewnCellLoads header,
    b.eventually_geometricSeedStorage header,b.eventually_signed_grid,
    RoutingOutputs.NativeDemands.eventually_rows_budget α0 a s.label_slack.1 s.label_slack.2.1,litLarge]
    with n wires loads storage grid budget literalBig
  intro r d T copies R work plan
  obtain ⟨count,wire⟩ := wires header work plan
  obtain ⟨_,load⟩ := loads work plan
  refine ⟨count,?_⟩
  intro time pins inner Edge _ G lit order pos g len st W tag ns ne np sites edges ports table words ready dir
  have two : 2 ≤ literal s.α n := Nat.le_floor literalBig
  have half : 0 < (G.program.length+time)/2 := by rw [lit]; omega
  have hr : 0 < r := stretch_one ..
  have bounds : dir.DestinationBounds := by
    refine ⟨half,grid.2.1,hr,le_rfl,?_⟩
    simpa only [dir,freeDirectory,Directory.Layout.stride,Nat.add_sub_cancel,publicWidth] using
      GridHosts.gridRoom G (show 0<GridHosts.tileCount (Fintype.card (Cube D)) d from Fintype.card_pos)
  refine ⟨bounds,?_⟩
  intro bottom M q cells number state N cell old live ce cp edge port gap list recv
  obtain ⟨paid,wc,lc⟩ := plan.signed_directory_resources count G order pos W tag sites edges ports table words
    ready wire load number q
  have allTeams := (Nat.mul_comm copies ((fan S)^T)).trans count
  have tails : dir.entries*dir.description ≤ dir.teams*dir.processors*(dir.literal/2) := by
    change _ ≤ (R+1)*r*((G.program.length+time)/2)
    rw [←allTeams,lit]
    exact storage.2.2.2.2
  exact budget N cell edge port dir old live gap bounds _ _ (Nat.succ_pos R) (by decide : 0<2) tails lit
    paid (fun _ => rfl) wc lc

end Diagonal

end BorderVNP
end Computability
end OAI

end
