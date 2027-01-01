module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0514
public import OAI.Computability.BorderVNP.PlaneProof.S0512
public import OAI.Computability.BorderVNP.PlaneProof.S0503B
public import OAI.Computability.BorderVNP.PlaneProof.S0515
public import OAI.Computability.BorderVNP.PlaneProof.S0504
public import OAI.Computability.BorderVNP.PlaneProof.S0513
public import OAI.Computability.BorderVNP.PlaneProof.S0501B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FragmentRowsSparseLaunch

/-! # Launching the physical sparse encoder from the actual report memory

Every bounded owned ordinal is decoded by the true typed-task producer.
The report memory supplies its compact cell header, live physical bits and
raw suffix. The fragment and patch images transport those words to the
sparse encoder, with explicit separation between all successive row writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM Diagonal.ExternalSew.Fragments SparseExterior SignedTaskArena TypedTaskBuilder
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0508 (ordered_stop)

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
variable {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}

/-- The actual cell in the chronological report memory, before fragment emission. -/
structure SparseCell (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (orig : Memory w)
    (data : ℕ → ℕ → Bool) (i : ℕ) where
  /-- Global cell number of the compact task. -/
  number : Fin a.fragments.cells
  /-- Raw chronological count and use bits of this report. -/
  tail : List Bool
  bank : readings orig (f.host.cells+2*number.val+1)=a.cube.cellBank+number.val*a.cube.cellStride
  full : readings orig (f.supplied+number.val)+tail.length≤a.cube.cellStride
  sixNumber : readings orig (a.before.six+6*i)=number.val
  sixWidth : readings orig (a.before.six+6*i+2)=readings orig (f.supplied+number.val)
  tailLength : readings orig (a.before.tailWidths+number.val)=tail.length
  ordered : Ordered (readings orig (f.supplied+number.val)) 0 (spans (f.stream (readings orig)) data number.val)
  sources : ∀ r ∈ spans (f.stream (readings orig)) data number.val, r.Reads orig
  reports : CompactWrite.Source orig (readings orig (f.host.cells+2*number.val+1)+readings orig (f.supplied+number.val)) tail
  extent : (encode (readings orig (f.supplied+number.val)) tail 0 (spans (f.stream (readings orig)) data number.val)).length ≤ a.fragments.stride

variable (e : SparseEmission a f orig fit cells)
variable {team frame offsets ctl live ports : ℕ} {Site : Type} {data : ℕ → ℕ → Bool}
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "src" => readings e.output
local notation "O" => readings orig
local notation "num" => TypedTaskBuilder.Layout.before (CellControlRows.Layout.toLayout R) (readings e.output) a.cube.cells
variable (x : SparsePatch (w:=w) Site (a.controlRows team frame offsets ctl live ports) (readings e.output)) (place : a.SparsePlacement frame ctl)

/-- The fragment collector and task builder address the same physical bank
and the same supplied-width array in the public geometry layout. -/
structure SparseGeometry (a : SignedTaskArena.Layout) (f : FragmentRows.Layout) (offsets ctl : ℕ) : Prop where
  control : f.control=ctl
  controller : ctl+37≤a.cube.header.header
  banks : f.host.cells=a.cube.hostDirectory
  widths : f.supplied=offsets+2*a.cube.cables
  widthEnd : f.supplied+a.cube.cells≤ctl

/-- Native sparse record for the compact owned cell of the selected ordinal. -/
noncomputable def SparseCell.owned {i : ℕ} (c : SparseCell a f orig data i) : SparseExterior.Owned :=
  emittedOwned a f (O) fit cells c.number data ((O) (f.host.cells+2*c.number.val+1))
    ((O) (f.supplied+c.number.val)) c.tail

include e x place in
/-- A live cell's real six-word header, bank and raw report bits in the
post-report memory suffice for its exact native sparse-entry precondition. -/
theorem SparseEmission.initial_in_patch {u v k i : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (hi : i<num) (c : SparseCell a f orig data i)
    (global : c.number.val=globalCell (R).toLayout (src) i) :
    (c.owned (fit:=fit) (cells:=cells)).Initial (batchLayout a frame ctl num) i x.memory := by
  let g := c.number.val
  let width := (O) (f.supplied+g)
  let dense := (O) (f.host.cells+2*g+1)
  have ord := a.sparse_order place.cells
  have order := arena_order a
  have frag : a.fragments.start≤a.fragments.limit := by rw [a.fragments.footprint]; omega
  have gc : g<a.cube.cells := c.number.isLt
  have index : i<a.cube.cells := hi.trans_le ((R).before_le (src) (R).cells)
  have pairRoom : a.fragments.start≤a.fragments.pairs ∧ a.fragments.pairs+2*a.fragments.cells ≤ a.fragments.triples ∧
      a.fragments.triples+3*a.fragments.capacity≤a.fragments.cursors ∧ a.fragments.cursors≤a.fragments.limit := by
    simp only [FragmentArena.Layout.pairs,FragmentArena.Layout.quads,FragmentArena.Layout.triples,
      FragmentArena.Layout.cursors,FragmentArena.Layout.limit,FragmentArena.Layout.counts,FragmentArena.Layout.external]; omega
  have size := e.capacity
  have kept (addr : ℕ) (ht : (a.fragments.pairs≤addr ∧ addr<a.fragments.pairs+2*a.fragments.cells) ∨
      (a.fragments.triples≤addr ∧ addr<a.fragments.triples+3*(f.stream (O)).length)) : readings x.memory addr=(src) addr :=
    e.patch_region x place _ (by omega) (by omega)
  have task := x.dense_task (show (R).sorted+(R).padded ≤ (R).tasks by have sorted := place.sortedBank; change a.p.sorted+a.p.padded ≤ (a.tasks 0 0 0 0).tasks; omega)
    (show (R).merged+(R).cells≤(R).tasks by change a.before.merged+a.cube.cells≤(a.tasks 0 0 0 0).tasks; omega) hi
  rw [←global] at task
  have hdr := geo.controller
  have group := a.cube.writer_order
  have limit := place.beforeBank
  have ptr : (src) ((R).banks+2*g+1)=dense := by
    change (src) (a.cube.hostDirectory+2*g+1)=_
    dsimp only [dense]; rw [geo.banks]
    apply e.original _ (by rw [geo.control]; omega) (.inl ?_)
    change _ < a.fragments.quads; omega
  have supplied : (src) ((R).offsets+2*(R).cables+g)=width := by
    change (src) (offsets+2*a.cube.cables+g)=_
    rw [←geo.widths]
    have before := geo.widthEnd
    exact e.original _ (by rw [geo.control]; omega) (.inl (by omega))
  have tail : (src) ((R).tails+g)=c.tail.length := by
    change (src) (a.before.tailWidths+g)=_
    have reserve : a.fragments.limit ≤ a.before.tailWidths := le_rfl
    exact (e.original _ (by rw [geo.control]; omega) (.inr (by omega))).trans c.tailLength
  have beforeCell (z : ℕ) (lo : a.cube.cellBank≤z) (upper : z<a.cube.stop) : readings x.memory z=(O) z :=
    (e.patch_region x place z lo (by omega)).trans (e.original _ (by rw [geo.control]; omega) (.inl (by omega)))
  have location (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.source=dense+r.start := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
    obtain ⟨hq,tag⟩ := List.mem_filter.mp hq
    have eq : q.cell=g := of_decide_eq_true tag
    have found := (stream_located f.host (O) (fun j => (O) (f.supplied+j)) _ q hq).2
    change q.source=dense+q.start
    rwa [eq] at found
  have bank : dense=a.cube.cellBank+g*a.cube.cellStride := c.bank
  have full : width+c.tail.length≤a.cube.cellStride := c.full
  have spanReads (r : Span) (hr : r ∈ spans (f.stream (O)) data g) : r.Reads x.memory := by
    intro j hj
    have bound := ordered_stop c.ordered hr
    change r.start+r.bits.length ≤ width at bound
    have loc := location r hr
    apply (beforeCell _ (by omega) ?_).trans (c.sources r hr j hj)
    rw [loc,bank,Nat.add_assoc]
    exact cell_address gc (by omega)
  have tailReads : CompactWrite.Source x.memory (dense+width) c.tail := by
    intro j hj
    apply (beforeCell (dense+width+j) (by omega) ?_).trans (c.reports j hj)
    rw [bank,Nat.add_assoc]; exact cell_address gc (by omega)
  exact owned_initial_in_arena a f (O) fit cells c.number data c.tail frame ctl num i u v k e.bank e.output x.memory
    e.result kept c.bank c.full e.cables e.raw ⟨index,index.trans_le place.cells⟩ high
    ((e.six_word x place geo.control index (k:=0) (by decide)).trans c.sixNumber)
    ((e.six_word x place geo.control index (k:=2) (by decide)).trans c.sixWidth)
    (task.1.trans ptr) (task.2.trans (congrArg₂ Nat.add supplied tail)) c.ordered spanReads tailReads c.extent

/-- The total array used by the native loop. Its unused entries have empty fields,
so this definition also covers zero cells and zero owned rows. -/
noncomputable def SparseEmission.ownedArray {count : ℕ} (atRow : (i : Fin count) → SparseCell a f orig data i.val)
    (i : ℕ) : SparseExterior.Owned :=
  if hi : i<count then (atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) else ⟨0,0,0,⟨0,[],[]⟩⟩

include e x place in
/-- All actual sparse entry inputs and independence of earlier writes follow
simultaneously from the post-report owned rows and the genuine native bucket. -/
theorem SparseEmission.launch {u v k : ℕ} (geo : SparseGeometry a f offsets ctl)
    (high : a.endAddress w u v k<2^w) (atRow : (i : Fin num) → SparseCell a f orig data i.val)
    (global : ∀ i, (atRow i).number.val=globalCell (R).toLayout (src) i.val) :
    let os := SparseEmission.ownedArray (fit:=fit) (cells:=cells) atRow
    let l := batchLayout a frame ctl num
    (∀ i < l.count, (os i).Initial l i x.memory) ∧
      ∀ i < l.count, ∀ j < i, ∀ addr, (os i).Source l i addr → (os j).Outside l j addr := by
  intro os l
  have row (i : ℕ) (hi : i<num) : os i=(atRow ⟨i,hi⟩).owned (fit:=fit) (cells:=cells) :=
    dite_eq_left hi
  refine ⟨fun i hi => (row i hi) ▸ e.initial_in_patch x place geo high hi (atRow ⟨i,hi⟩) (global _),?_⟩
  apply batch_independent a frame ctl num os (((R).before_le (src) (R).cells).trans place.cells)
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).number.isLt
  · intro i hi; rw [row i hi]; exact e.triples_bound data (atRow ⟨i,hi⟩).number
  · intro i hi; rw [row i hi]; exact (atRow ⟨i,hi⟩).extent
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).2
  · intro i hi; rw [row i hi]; let c := atRow ⟨i,hi⟩
    exact (owned_bank_bounds a f (O) c.number data c.tail c.bank c.full c.ordered).1

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedCommonPlacement

/-! # A common signed source directory on physically different pinned memories -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open Packing Packing.Directory TeamContraction VPVNP.BurstRAM
open _root_.OAI.Computability.BorderVNP.Cube Cube.Physical Tally LocalRow JointHeader

variable {w : ℕ} {ar : CubeArena.Layout} {D : Layout} {pp lp pp' lp' : ℕ → ℕ × ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {slotted : Memory w} {base : ℕ}
    {I : Type*} [Fintype I] {cell : I → Fin ar.cells} {id : I ↪ ℕ} {width : I → ℕ}

/-- The native input on this particular pinned memory can use the common
representative's placement table. Equality of the actual destination keys
suffices even if unused physical cells of the two tables differ. -/
noncomputable def SlottedWriter.commonPlacement (writer : SlottedWriter ar D pp lp pins pub slotted base cell id width)
    (ref : BankPlacement D pp' lp' I cell id width) (same : ∀ k,writer.placement.key k=ref.key k) :
    SlottedWriter ar D pp' lp' pins pub slotted base cell id width where
  pinFrame := writer.pinFrame
  pointers := writer.pointers
  rawStart := writer.rawStart
  rawEnd := by
    rw [←writer.placement.directory_eq ref same writer.destinations]
    exact writer.rawEnd
  teams := writer.teams
  fields := writer.fields
  tailRoom := writer.tailRoom
  active := writer.active
  processors := writer.processors
  literal := writer.literal
  tapeRoom := writer.tapeRoom
  substituteRoom := writer.substituteRoom
  placement := ref
  destinations := writer.destinations
  slabs := writer.slabs

variable {f : BroadcastFrame} {old : Fin 81 → Word w} {fresh gates outputs widthBits off ell controls : ℕ}
    {G : List Bool} {claims : List (List Bool)} {pad : ℕ} {word : Broadcast ar.n ar.header.d ar.header.cap}
    {R X : ℕ}

/-- The raw scheduler guard reads the identical seven-word demand list after
renumbering unused placement addresses. Its reached memory is unchanged. -/
theorem SignedPrep.PinnedRawInput.commonPlacement
    (cert : SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp) (lp:=lp) (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X)
    (same : D.directory pp lp=D.directory pp' lp') :
    SignedPrep.PinnedRawInput (ar:=ar) (D:=D) (pp:=pp') (lp:=lp') (pub:=pub) (slotted:=slotted) (base:=base)
      f old fresh gates outputs widthBits off ell controls G claims pad word R X := by
  obtain ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩ := cert
  rw [same] at boot labels cells pointers records
  exact ⟨boot,geometry,frame,copied,alphabet,blocks,bank,arena,labels,cells,teams,count,budget,
    million,scaled,low,pointers,processors,payload,fields,space,records⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteRouteNumberedImage

/-! # Original finite cell and delivery numbers in the public histogram -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.GroupWeights

open Crossing Physical MeanChoice LabelIndex RoutingISA

variable {l : Layout} {dir : LabelIndex.Layout} {before m : ℕ → ℕ} {ep : Endpoints dir before}
    {D n blocks b K h : ℕ} {P : Type*} {bits : P → ℕ} {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → Fin l.cells) (recv : A → Fin l.cells) (width : A → ℕ)
    (same : l.cells=dir.cells) {edgeOrd : N.CrossingEdge cell ↪ Fin dir.cableCount}
    {dataOrd : A ↪ Fin dir.deliveryCount}
    (placed : RowPlacement (networkRows N cell recv width) (fromTables dir before ep)
      (finCongr same) (edgeOrd.sumMap dataOrd))

private theorem finRange_cast {x y : ℕ} (e : x=y) :
    (List.finRange y).map (finCongr e).symm = List.finRange x := by
  subst y
  exact List.map_id _

include placed in
/-- Reading the emitted fixed-order rows recovers exactly the source operands'
widths at each original numeric cell and its ascending conditional-mean label.
Slots in the native allocated directory which carry zero bits contribute zero. -/
theorem numbered_directory_image (pos : 0<l.groups) (decl : LengthDeclaration n l.groups)
    (native : PhysicalImage l m blocks b K h decl (directoryLabel same pos ep n)
      (directoryRecv same ep) (fun j => (deliveryAt dir before j.val).2)) :
    PhysicalImage l m blocks b K h decl
      (meanPackedLabel N cell recv width (List.finRange l.cells) n l.groups pos) recv width := by
  refine ⟨native.axes,native.axis,native.rows,native.selectors,native.alphabet,native.blockCount,
    native.blockWidth,?_,?_⟩
  · intro c
    have code := decoded_tableCodes N cell recv width dir before ep (finCongr same) placed n l.groups pos c
    rw [finRange_cast same] at code
    exact (native.labels c).trans (congrArg (fun value => (finFunctionFinEquiv value).val) code)
  · intro c
    rw [native.demands c]
    symm
    apply Fintype.sum_of_injective dataOrd dataOrd.injective
    · intro j unused
      have empty := placed.unused (.inr j) (by
        rintro ⟨i|a,eq⟩
        · contradiction
        · exact unused ⟨a,Sum.inr.inj eq⟩)
      change (deliveryAt dir before j.val).2=0 at empty
      simp [empty]
    · intro a
      have correct := placed.live (.inr a)
      change rowEquivalent
        (.delivery ⟨(deliveryAt dir before (dataOrd a).val).1,_⟩ (deliveryAt dir before (dataOrd a).val).2)
        (.delivery ((finCongr same) (recv a)) (width a)) at correct
      rcases correct with eq | ⟨empty,zero⟩
      · obtain ⟨dest,size⟩ := Traffic.delivery.inj eq
        have index : directoryRecv same ep (dataOrd a) = recv a := Fin.ext (congrArg (fun j : Fin dir.cells => j.val) dest)
        rw [index,size]
      · change (deliveryAt dir before (dataOrd a).val).2=0 at empty
        change width a=0 at zero
        simp only [empty,zero,ite_self]

end Cube.GroupWeights

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseReports

/-! # Physical operands after every real sparse field-report preparation

The genuine producer, bucket, patch and compression images determine a
word RAM at each field report. A proof on that computed image supplies
all rows and cube operands for the team, uniformly across returning paths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open Crossing Packing FiniteDiagonal VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped BigOperators Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}

/-- Word RAM of the computed five-stage result at the chosen report bits. -/
noncomputable def Inputs.imageMemory (a : Inputs pub m) : Memory w := fun i => word w (a.image i)

/-- Each actual final memory equals this word RAM at every address. -/
theorem Inputs.eq_imageMemory (a : Inputs pub m) (out : Memory w) (same : readings out=a.image) :
    out=a.imageMemory := by
  funext i
  apply Fin.ext
  change (out i).val=(word w (a.image i)).val
  have atI := congrFun same i
  change (out i).val=a.image i at atI
  rw [←atI,word_val _ _ (out i).isLt]

set_option synthInstance.maxSize 4096
set_option maxRecDepth 6000
set_option maxHeartbeats 1500000

variable {D n b h K t : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R) (u : Fin (R+1))
  {l : Reports.Layout} {rows : List Reports.Row} (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w) (fields : l.scalars=Fintype.card F)
  (a : ∀ c : TaskReadback.Matrices F l.digits rows, Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (a c).Ready) (Y : CubePacket.Inputs n b h K t F)
  (length previous ticks : ℕ)

local notation "Values" => TaskReadback.Matrices F l.digits rows

include ready in
/-- Native reports and all physical private-call operands, from numerical
source conditions on the actual computed compression image. Each report can
have its own sparse description for the same physical driver. -/
theorem preparedReports
    (operands : ∀ c : Values, let final := (a c).imageMemory
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub final length (.sparse sparse) ∧ CubePacket.Prepared Y pub final ∧ CubePacket.Sources Y X.layout ∧
        Merged.RowInputs V R bank z u l.digits rows order X c ∧
        (∀ i < X.layout.cells, (final (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+(Reports.setup.slots+Reports.ticks rows+(a c).cost)+X.validatorCost pub final+X.scalarCost+Y.cost ≤ ticks) :
    ∃ E : Values ≃ Returns prepareSparseTasks pub mac s m, ∀ c, let out := E c
      (∀ i : Fin rows.length, ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=
        FiniteScalarRounds.stream F (c i)) ∧
      ∃ (X : Cells.Inputs F) (sparse : ℕ → SparseExterior.Field),
        Cells.Prepared X pub out.val.2.2 length (.sparse sparse) ∧ CubePacket.Prepared Y pub out.val.2.2 ∧
        CubePacket.Sources Y X.layout ∧ Merged.RowInputs V R bank z u l.digits rows order X c ∧
        CellDispatch.Frame.ofMemory pub out.val.2.2=⟨X.layout.team,X.layout.calls,X.layout.cells⟩ ∧
        (∀ i < X.layout.cells, (out.val.2.2 (X.layout.call i)).val=X.layout.owner X.publicMem i) ∧
        previous+traceCost out.val.1+X.validatorCost pub out.val.2.2+X.scalarCost+Y.cost ≤ ticks := by
  let E := matrixReturns start mac s F fields a ready
  refine ⟨E,fun c => ⟨matrixReturns_bits start mac s F fields a ready c,?_⟩⟩
  obtain ⟨X,desc,ok,cube,sites,host,owners,time⟩ := operands c
  obtain ⟨_,_,_,cost,_,image⟩ := matrixReturns_spec start mac s F fields a ready c
  change traceCost (E c).val.1 ≤ Reports.setup.slots+Reports.ticks rows+(a c).cost at cost
  have memEq : (E c).val.2.2=(a c).imageMemory := (a c).eq_imageMemory _ image
  rw [memEq]
  refine ⟨X,desc,ok,cube,sites,host,?_,owners,by omega⟩
  unfold CellDispatch.Frame.ofMemory
  rw [ok.pointer]
  congr 1
  · exact ok.fields.outer.1
  · exact ok.fields.outer.2.2.1
  · exact ok.fields.outer.2.2.2.1

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalProducedArgumentCells

/-! # Private cells at the actual sparse argument producer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket TypedTaskBuilder
open CellPacket.Supplement.Batch

variable {w n : ℕ} {Site : Type} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (a : SignedTaskArena.Layout) (l : CellControlRows.Layout) (raw : ℕ → ℕ)
    (p : ℕ → Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List Record) (cells : ℕ → SparseExterior.Owned)

set_option maxHeartbeats 1400000

/-- The native exterior writer keeps the frame count, team, call pointer and
every global owner word. This also holds before the last seven-word publication. -/
theorem SparseCallInput.compressed_roster (src : SparseCallInput pub m) (f : Frame) (owner : ℕ → ℕ)
    (old : OwnerTable pub (written m src.merge src.count) f owner)
    (registers : ∀ i < src.layout.count, ∀ k ∈ [0,14,15], (src.owned i).Outside src.layout i (src.layout.frame+k))
    (owners : ∀ i < src.layout.count, ∀ j < f.count, (src.owned i).Outside src.layout i (f.address j)) :
    OwnerTable pub src.compressed f owner := by
  let patched := written m src.merge src.count
  have keep (x : ℕ) (clear : ∀ i < src.layout.count, (src.owned i).Outside src.layout i x) :
      src.compressed x=patched x := by
    apply Fin.ext
    change readings src.compressed x=readings patched x
    rw [src.image]
    exact SparseExterior.written_preserve src.layout src.owned (readings patched) (i:=0) (Nat.zero_le _) x
      (fun i _ hi => clear i hi)
  exact old.kept (fun k hk => keep _ (src.root ▸ fun i hi => registers i hi k hk))
    (fun i hi => keep _ (fun j hj => owners j hj i hi))

/-- The burst slot at a compact ordinal contains the supplemented logical
cell at the native global owner row. Its suffix is the physical span and
report encoding selected by that row. -/
theorem produced_call_burst (j : ℕ) :
    let i := globalCell l.toLayout raw j
    let row := produced l raw p geom extra j
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
    (((cells i).typed layout row.typed).cell.burst w) =
      CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes) := by
  intro i row layout input
  exact congrArg (fun packet => CompactFrame.pack w
    (RationalHitting.StackLanguage.codeWord packet ++ (cells i).field.bytes))
    (SparseExterior.supplemented_packet (l.atCell raw p i) (extra i) (cellLayout l raw i) (geom i))

/-- The scheduled physical word allowance on the owner rows supplies the
burst hypothesis of the native argument producer for its complete table. -/
theorem produced_call_cap
    (cap : ∀ i < l.cells, l.owner raw i=l.team →
      let input := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      (CompactFrame.pack w (Packet.input input.directory input.privateWires (cells i).field.bytes)).length ≤
        TeamScales.width n (1/2)) :
    let layout := SparseExterior.batchLayout a l.frame l.control (l.before raw l.cells)
    ∀ j < l.before raw l.cells, let i := globalCell l.toLayout raw j
      (((cells i).typed layout (produced l raw p geom extra j).typed).cell.burst w).length ≤ TeamScales.width n (1/2) := by
  intro layout j hj i
  have ordinal := global_spec l.toLayout raw hj
  exact (congrArg List.length (produced_call_burst (w := w) a l raw p geom extra cells j)).le.trans
    (cap i ordinal.1 ordinal.2.1)

/-- Read the global roster in any sparse memory returned with the producer's
actual occupied row names and layout. No identity of the input witness
constructed by a prior existential choice is needed. -/
theorem ProducedRoster.compressed {src : SparseCallInput pub m} (roster : ProducedRoster a l raw p geom extra src)
    (fp : (pub 0).val=l.frame) (image : readings m=l.toLayout.published raw)
    (calls : l.calls=a.before.limit) (cellsFit : l.cells≤a.cube.cells) :
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let f := Frame.mk l.team l.calls l.cells
  have old : OwnerTable pub (written m src.merge src.count) f (l.owner raw) := by
    rw [roster.merge,roster.count]
    exact ownerTable_supplemented l raw p geom extra fp roster.fields roster.room image roster.span roster.frameLow roster.callsHigh
  have protectedRows := SparseExterior.frame_owners_outside a l.frame l.control src.count src.owned f
    roster.globals roster.widths roster.early calls cellsFit
  exact src.compressed_roster pub m f _ old (by
    rw [roster.layout]
    intro i hi j member
    exact protectedRows.1 i hi j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; omega))
    (by rw [roster.layout]; exact protectedRows.2)

/-- The actual compressed memory retains the entire global owner column. -/
theorem SparseCallInput.ofOwned_compressed
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap} :
    let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
    OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have kept : ProducedRoster a l raw p geom extra src := SparseCallInput.ofOwned_roster a l raw p geom extra cells
  exact kept.compressed pub m a l raw p geom extra fp image callBase cellCount.le

/-- The actual owned-row producer determines the typed source, physical
compressed operand, and its logical supplemented input at the same global
cell. Only owned rows require the private time bound. -/
noncomputable def SparseCallInput.ofOwnedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) := by
  let src := SparseCallInput.ofOwned (n:=n) pub mac s m a l raw p geom extra cells fp fields room image word hdr
    fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi ctrlSorted
    ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap
  have roster : OwnerTable pub src.compressed ⟨l.team,l.calls,l.cells⟩ (l.owner raw) :=
    SparseCallInput.ofOwned_compressed pub mac s m a l raw p geom extra cells
  refine ⟨Site,p,extra,(fun i => (cells i).field),rfl,?_,?_,?_⟩
  · rw [roster.frame]
    exact (Nat.le_of_lt room.calls)
  · intro i _ _
    rfl
  · intro i hi mine
    change i < (Frame.ofMemory pub src.compressed).count at hi
    change readings src.compressed ((Frame.ofMemory pub src.compressed).address i)=(Frame.ofMemory pub src.compressed).team at mine
    rw [roster.frame] at hi mine
    exact paid i hi ((roster.atRow i hi).symm.trans mine)

/-- The same logical cells for a producer supplied with a full array of fields. -/
noncomputable def SparseCallInput.ofProducedCells
    {fp fields room image word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh
      controlLo controlHi ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap}
    (paid : ∀ i < l.cells, l.owner raw i=l.team →
      let c := SparseExterior.logicalCell (p i) (extra i) (cells i).field
      c.directory.ProfileWidths ∧ SparseExterior.clock w c.directory c.privateWires (cells i).field ≤ n^25) :
    SparseArgumentCells n (SparseCallInput.ofProduced (n:=n) pub mac s m a l raw p geom extra cells fp fields room image
      word hdr fourRoom table four callBase cellCount reportCount controller span frameLow callsHigh controlLo controlHi
      ctrlSorted ctrlMerged early mergeFields ranges global extent spans tails inputs intervals region arenas cap) :=
  SparseCallInput.ofOwnedCells pub mac s m a l raw p geom extra cells paid

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
