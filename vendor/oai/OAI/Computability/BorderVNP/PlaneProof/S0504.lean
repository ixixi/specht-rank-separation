module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0499
public import OAI.Computability.BorderVNP.PlaneProof.S0495
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0484B
public import OAI.Computability.BorderVNP.PlaneProof.S0497
public import OAI.Computability.BorderVNP.PlaneProof.S0436B
public import OAI.Computability.BorderVNP.PlaneProof.S0403
public import OAI.Computability.BorderVNP.PlaneProof.S0499B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskReadback

/-! # The actual physical words across sparse finite task preparation

The emitter and bucket operands are constructed from the real arena and its
37 published control words. The following readbacks identify both encoded
task operands, the compressed bit bank, and the retained cube input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM

/-- The earlier signed arena publication determines all stable-bucket bases,
the true number of occupied rows, and their word-address bounds. -/
noncomputable def FragmentDirectoryInput.ofPublishedSignedArena {w : ℕ} (pub : Arg → Word w) (m : Memory w)
    (a : SignedTaskArena.Layout) (ctl u v k : ℕ)
    (fit : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).Fits w (readings m))
    (ptr : readings m (readings pub 0+92)=ctl) (words : ∀ j : Fin 37, readings m (ctl+j.val)=a.controls j.val)
    (low : readings pub 0+112≤ctl) (below : ctl+37≤a.fragments.quads)
    (cables : (FragmentRows.Layout.fromFrame (readings pub 0) (readings m)).host.count=a.cube.cables)
    (raw : readings m (readings pub 0+9)≤a.cube.maxRows) (cells : readings m (readings pub 0+11)=a.cube.cells)
    (high : a.endAddress w u v k<2^w) : FragmentDirectoryInput pub m := by
  let f := FragmentRows.Layout.fromFrame (readings pub 0) (readings m)
  let b := a.fragments.bucket (f.stream (readings m)).length
  obtain ⟨room,header,frame,control⟩ := FragmentArena.bucket_after_emitter a (readings m) ptr words low below cables raw high
  refine ⟨f,b,ctl,rfl,fit,?_,rfl,cells.symm,room,header,frame,control⟩
  change a.fragments.quads=readings m (readings m (readings pub 0+92)+28)
  rw [ptr]
  exact (words (28 : Fin 37)).symm

end RoutingISA.Evaluator.ScheduleClock

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM CellPacket.Supplement

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
variable (X : Inputs pub m)

/-- The three true task-builder operands suffice for the computed compact word
publication, prior to establishing the supplemental and sparse entry conditions. -/
theorem Inputs.built_of_bucket (mac : TeamOpcode.Macros w 8) (bank : Bank w) (sorted : Memory w)
    (output : readings sorted=X.bucketImage) (frame : (pub 0).val=X.tasks.frame)
    (fields : X.tasks.Fields X.bucketImage) (room : X.tasks.Room X.bucketImage w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨_,_,built,_,_,words⟩ := TypedTaskBuilder.program_run pub mac bank sorted X.tasks frame
    (output ▸ fields) (output ▸ room)
  have actual : readings built=X.tasks.published X.bucketImage := words.trans (congrArg X.tasks.published output)
  funext a
  change (word w (X.tasks.published X.bucketImage a)).val=X.tasks.published X.bucketImage a
  exact word_val _ _ ((congrFun actual a) ▸ (built a).isLt)

/-- The actual typed word memory has exactly the seven-word task publication
computed on the stable bucket, including the global call owners and compact count. -/
theorem Inputs.built_words (ready : X.Ready) (mac : TeamOpcode.Macros w 8) (s : Bank w) :
    readings X.built=X.tasks.published X.bucketImage := by
  obtain ⟨v,_,sorted,_,_,_⟩ := run_visits X ready mac s
  exact X.built_of_bucket mac v.bucket.val.2.1 v.bucket.val.2.2 sorted ready.taskFrame ready.taskFields ready.taskRoom

/-- All words below the fragment reservations except the one published count
are retained from the actual post-report RAM. -/
theorem Inputs.bucket_below (a : ℕ) (low : a<X.fragments.layout.quads)
    (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) : X.bucketImage a=readings m a := by
  unfold Inputs.bucketImage FragmentBucket.Layout.wordImage
  simp only [not_le_of_gt pairs,not_le_of_gt triples,not_le_of_gt cursors,false_and,dite_eq_right,not_false_eq_true]
  exact FragmentArena.image_below X.fragments.layout (readings m) a low clear

/-- Words below the fragment arena, outside the task, supplemental and sparse
output rows, survive all five stages in the true returned word RAM. -/
theorem Inputs.word_below (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    (a : ℕ) (low : a<X.fragments.layout.quads) (clear : a≠X.fragments.layout.control+29)
    (pairs : a<X.fragments.bucket.pairs) (triples : a<X.fragments.bucket.triples)
    (cursors : a<X.fragments.bucket.cursors) (tasks : ¬X.tasks.outputAt a)
    (supp : ∀ i < X.count, (X.merge i).Outside a)
    (sparse : ∀ i < X.exterior.count, (X.owned i).Outside X.exterior i a) : ret.val.2.2 a=m a := by
  apply Fin.ext
  change readings ret.val.2.2 a=readings m a
  rw [(return_facts X ready ret).2.2,Inputs.image,SparseExterior.written_preserve X.exterior X.owned
    (readings X.patched) (i:=0) (Nat.zero_le _) a (fun j _ hj => sparse j hj)]
  change readings (Batch.written X.built X.merge X.count) a=readings m a
  have kept := congrArg Fin.val (Batch.preserve X.built X.merge (i:=0) (Nat.zero_le X.count) a (fun i _ hi => supp i hi))
  exact kept.trans ((congrFun (X.built_words ready mac s) a).trans
    ((Batch.task_published_outside X.tasks X.bucketImage a tasks).trans (X.bucket_below a low clear pairs triples cursors)))

/-- Read both published exterior operands and every actual compressed bit from
any five-stage return, at the exact task record and destination stride. -/
theorem Inputs.exterior_words (ready : X.Ready) (ret : Returns SignedPrep.beforeTyped pub mac s m)
    {original : ℕ → TypedBatch.Task} (safe : SparseExterior.Protected X.exterior X.owned original)
    (i : ℕ) (hi : i<X.exterior.count) :
    let l := X.exterior
    let o := X.owned i
    readings ret.val.2.2 (l.tasks+7*i+2)=o.dest l ∧
      readings ret.val.2.2 (l.tasks+7*i+3)=o.field.bytes.length ∧
      ∀ j : Fin o.field.bytes.length, readings ret.val.2.2 (o.dest l+j.val)=o.field.bytes[j].toNat := by
  intro l o
  have post := (return_facts X ready ret).2.2
  have later (a : ℕ) (apart : ∀ j, i < j → j < l.count → (X.owned j).Outside l j a) :
      readings ret.val.2.2 a=o.image l i (SparseExterior.written l X.owned (readings X.patched) i) a := by
    rw [post]
    exact SparseExterior.written_preserve l X.owned (readings X.patched) (i:=i+1) hi a (fun j h h' => apart j h h')
  have task (k : ℕ) (hk : k ∈ [2,3]) := later (l.tasks+7*i+k) (fun j hj h => safe.row i hi j h hj.ne' k hk)
  have counter : l.counts+o.global ≠ l.tasks+7*i+2 ∧ l.counts+o.global ≠ l.tasks+7*i+3 := safe.counter i hi
  have distinct : l.tasks+7*i+2 ≠ l.tasks+7*i+3 := by omega
  constructor
  · rw [task 2 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.1.symm,
      Function.update_of_ne distinct,Function.update_self]
  constructor
  · rw [task 3 (by decide),SparseExterior.Owned.image,Function.update_of_ne counter.2.symm,Function.update_self]
  · intro j
    have separate := safe.self i hi j.val j.isLt
    rw [later _ (fun k h h' => safe.bytes i hi j.val j.isLt k h' h.ne'),SparseExterior.Owned.image,
      Function.update_of_ne separate.2.2,Function.update_of_ne separate.2.1,Function.update_of_ne separate.1]
    exact CellPacketEncode.putDigits_read _ _ _ j

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorSparseTaskMatrices

/-! # The genuine report choices of the complete sparse preparation

The scalar-report producer is followed by the actual fragment writer, stable
bucket, typed table, supplemental splice and sparse exterior emitter. Every
fixed legal report matrix determines one full native return. Every native
return recovers its matrix and the final compressed memory of those stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.SparseTasks

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator DiagonalResidueRAM
open scoped Classical

variable {w : ℕ} {pub : Arg → Word w} {m : Memory w}
  {l : Reports.Layout} {rows : List Reports.Row}
  (start : Reports.Start pub m l rows) (mac : TeamOpcode.Macros w 8) (s : Bank w)
  (F : Type*) [Fintype F] (fields : l.scalars=Fintype.card F)

local notation "Values" => TaskReadback.Matrices F l.digits rows
local notation "first" => Reports.Start.matrixEquiv start mac s F fields
local notation "before" => SignedPrep.beforeTyped
local notation "join" => seqReturnEquiv prepareReports before pub mac s m

variable (X : ∀ c : TaskReadback.Matrices F l.digits rows,
  Inputs pub ((Reports.Start.matrixEquiv start mac s F fields) c).val.2.2)
  (ready : ∀ c, (X c).Ready)

include X ready in
/-- The actual unique five-stage suffix from the report producer's physical
bank and memory. -/
noncomputable def suffixReturn (c : Values) :
    Returns before pub mac ((first) c).val.2.1 ((first) c).val.2.2 :=
  (return_unique (X c) (ready c) mac ((first) c).val.2.1).exists.choose

include X ready in
/-- Genuine choice matrices are in bijection with all native histories of
the real six-stage field task preparation. -/
noncomputable def matrixReturns : Values ≃ Returns prepareSparseTasks pub mac s m := by
  let forward := fun c : Values => (join) ⟨(first) c,suffixReturn start mac s F fields X ready c⟩
  refine Equiv.ofBijective forward ⟨?_,?_⟩
  · intro c d same
    exact (first).injective (congrArg Sigma.fst ((join).injective same))
  · intro full
    obtain ⟨⟨head,tail⟩,back⟩ := (join).surjective full
    obtain ⟨c,rfl⟩ := (first).surjective head
    exact ⟨c,(congrArg (fun v => (join) ⟨(first) c,v⟩) (return_eq _ tail)).trans back⟩

/-- The entire chronology, exact compressed final image, real middle report
image, signed output, and native charge all belong to this same run. -/
theorem matrixReturns_spec (c : Values) :
    let out := matrixReturns start mac s F fields X ready c
    let head := (first) c
    let tail := suffixReturn start mac s F fields X ready c
    let bs := (TaskReadback.matrixEquiv F l.digits rows (start.bit_length F fields) c).val
    out.val.1=head.val.1++tail.val.1 ∧ out.val.2=tail.val.2 ∧
    TraceOK out.val.1 bs out.val.1.length ∧
    traceCost out.val.1 ≤ Reports.setup.slots+Reports.ticks rows+(X c).cost ∧
    readings head.val.2.2=Reports.image l (Reports.rebit rows bs) (readings m) ∧
    readings out.val.2.2=(X c).image := by
  let head := (first) c
  let tail := suffixReturn start mac s F fields X ready c
  obtain ⟨earlier,upper,report⟩ := start.matrixEquiv_spec mac s F fields c
  obtain ⟨suffix,lower,done⟩ := return_facts (X c) (ready c) tail
  refine ⟨rfl,rfl,?_,?_,report,done⟩
  · change TraceOK (head.val.1++tail.val.1) _ (head.val.1++tail.val.1).length
    simpa only [List.append_nil,List.length_append] using earlier.append suffix
  · change traceCost (head.val.1++tail.val.1) ≤ _
    rw [Transmission.cost_append]
    exact Nat.add_le_add upper lower

/-- At every actual six-stage endpoint the recovered matrix has exactly the
bit-major report written by the guesser at each real owned row. -/
theorem matrixReturns_bits (c : Values) (i : Fin rows.length) :
    let out := matrixReturns start mac s F fields X ready c
    ((Reports.rebit rows (out.val.1.flatMap TeamRAM.Event.choices))[i.val]'(by simp)).bits=FiniteScalarRounds.stream F (c i) := by
  intro out
  let get (bs : List Bool) := ((Reports.rebit rows bs)[i.val]'(by simp)).bits
  refine (congrArg get (matrixReturns_spec start mac s F fields X ready c).2.2.1.2.1).trans ?_
  exact TaskReadback.matrixEquiv_read F l.digits rows (start.bit_length F fields) c i

end FiniteEvaluator.SparseTasks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedSparseScore

/-! # Logical merged cell scores on the real compressed argument memory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.Inherited FiniteDiagonal FiniteDiagonal.CellTrace BorderVNP.Cube Cube.Physical
open VPVNP.BurstRAM RoutingISA RoutingISA.CellPacket.Supplement
open scoped Classical BigOperators

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (bank : Ports bits) (z : V.Public R)
  (u : Fin (R+1)) (digits : ℕ) (rows : List Reports.Row)
  (order : Fin rows.length ≃ {c : L.Cell // V.cellOwner R z c=u})
  {Orig : Type} (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (src : ℕ → Batch.Owned Orig)
  (sl : SparseExterior.Layout) (os : ℕ → SparseExterior.Owned) (fields : ℕ → SparseExterior.Field)
  (claim : ℕ → Fin (Fintype.card F) → Fin digits → Bool)
local notation "site₀" i => rowSite V R z u rows order i
local notation "input₀" i => rowInput V R bank z u rows order i
local notation3 "X₀" => Reports.sparseInputs l raw (fun i => (os i).supplemental sl (src i)) fields (fun _ => digits) claim
local notation "global" i => TypedTaskBuilder.globalCell l raw (Fin.val i)

/-- The sparse argument writer changes the two external operand fields only.
The original geometry and private extent remain the validator's, while the
new compressed field gives the logical delivered endpoints and raw suffix. -/
theorem sparse_rowInputs (count : l.before raw l.cells=rows.length)
    (geometry : ∀ i : Fin rows.length, (src i.val).placed.directory=Placement.packet N L.cell (order i).val
      V.siteID S.edgeID S.portID S.site (Reports.fields (site₀ i).size (Fintype.card F) digits))
    (work : ∀ i : Fin rows.length, (src i.val).placed.privateWires=(site₀ i).work)
    (delivered : ∀ i : Fin rows.length, let e := fields (global i)
      SparseExterior.expand e.width [] 0 e.spans=List.ofFn (input₀ i))
    (tail : ∀ i : Fin rows.length, (fields (global i)).tail=FiniteScalarRounds.stream F (claim i.val)) :
    RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val) := by
  have rank (i : Fin rows.length) : l.before raw (global i)=i.val :=
    (TypedTaskBuilder.global_spec l raw (i.isLt.trans_eq count.symm)).2.2
  refine ⟨count,?_,?_,?_,fun _ => rfl,fun _ _ _ => rfl⟩
  · intro i
    change (src (l.before raw (global i))).placed.directory=_
    rw [rank]
    exact geometry i
  · intro i
    change (src (l.before raw (global i))).placed.privateWires=_
    rw [rank]
    exact work i
  · intro i
    let e := fields (global i)
    change SparseExterior.expand e.width e.tail 0 e.spans=_
    rw [SparseExterior.expand_append_tail,delivered i,tail i]

/-- The native signed and scalar host factors on the actual rewritten sparse
memory. The stored owner bytes survive both the descriptor splice and the
subsequent compression pass. -/
theorem sparse_hostFactor {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (published : readings m=l.published raw) (splice : Reports.MetaOutside l (l.before raw l.cells) src)
    (post : readings mt=SparseExterior.written sl os
      (readings (Batch.written m (fun j => (src j).cell) (l.before raw l.cells))) sl.count)
    (safe : Reports.SparseMetaOutside l sl os)
    (ready : Cells.Prepared X₀ pub mt n (.sparse fields))
    (facts : RowInputs V R bank z u digits rows order X₀ (fun i => claim i.val)) :
    (X₀).hostFactor pub mt=∏ i : Fin rows.length, rowScore V R bank z u digits rows order i (claim i.val) := by
  apply hostFactor_rowScore_memory V R bank z u digits rows order X₀ (fun i => claim i.val) facts pub mt
  · unfold CellDispatch.Frame.ofMemory
    rw [ready.pointer]
    congr 1
    · exact ready.fields.outer.1
    · exact ready.fields.outer.2.2.1
    · exact ready.fields.outer.2.2.2.1
  · intro c hc
    let patched := Batch.written m (fun j => (src j).cell) (l.before raw l.cells)
    let a := l.call c
    have preserved := SparseExterior.written_preserve sl os (readings patched) (i:=0) (Nat.zero_le sl.count)
      a (fun j _ hj => ((safe j hj).2.2 c hc).2)
    have spliceKept := Batch.preserve m (fun j => (src j).cell) (i:=0) (Nat.zero_le (l.before raw l.cells))
      a (fun j _ hj => ((splice j hj).2.2 c hc).2)
    change readings mt a=l.owner raw c
    exact (congrFun post a).trans (preserved.trans ((congrArg Fin.val spliceKept).trans
      ((congrFun published a).trans (l.published_owner raw ready.room hc))))

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockInputVisits

/-! # The signed input window at its actual native returns

The report emitter reads the ordered owned cells and the three argument writers
publish their compressed tasks in the private directory. Charging those two
visits together counts each scheduled delivery and original power slot in the
same cell order as the native writers.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

private theorem inputTicks_le {c o k r a probes fixed cables cableBound cube bundles bundleCells controlCells global
    bundleSetup controlSetup controlStep controlFinish taskSetup taskStep fr desc sparse reports cells : ℕ}
    (constant : c ≤ fixed)
    (control : o+k ≤ 82*cables+cube+(bundleSetup+16*bundleCells+30*bundles+1)+
      (controlSetup+controlCells*controlStep+1+controlFinish))
    (report : r ≤ reports) (args : a+probes ≤ fr+(taskSetup+controlCells*taskStep+2)+sparse)
    (fragment : fr ≤ 32*desc) (cell : sparse+reports ≤ cells)
    (cableFit : cables ≤ cableBound) (bundleFit : bundleCells ≤ global) (controlFit : controlCells=global) :
    c+(o+(k+(r+a)))+probes ≤ fixed+(bundleSetup+16*global+30*bundles+1+
      (controlSetup+global*controlStep+1+controlFinish+(taskSetup+global*taskStep+2)))+32*desc+
      (82*cableBound+cube)+cells := by
  subst global
  omega

section Inputs

variable {Site E I A P : Type} [Fintype A] [Fintype P] {w r X width p d R H B description : ℕ}
    {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {a : CubeArena.Layout} {orig assigned : ℕ → ℕ} {D : LengthDeclaration a.n a.header.d} {team : Fin (r+1)}
    {label : Fin a.cells → Label (a.n+1) a.header.d} {recv : A → Fin a.cells} {incoming : A → ℕ}

set_option quotPrecheck false

local notation "head" => (pub 0).val
local notation "weights" => LocalRow.weightLayout a head D.1.val
local notation "teams" => LocalRow.teamLayout a r
local notation "owner" => (fun z : Fin a.header.d => assigned (a.ownerBase+z.val))
local notation "owned" => TeamRows.ownedGroups a.n a.b a.h a.K a.s

/-- The five successive native returns following the completed routing passes. -/
abbrev InputVisits (id : TableEntry a.n a.b a.h a.K a.s → ℕ) (pub : Arg → Word w)
    (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :=
  Σ c : Returns (CubeConstants.install id) pub mac s m,
  Σ o : Returns owned pub mac c.val.2.1 c.val.2.2,
  Σ d : Returns SignedPrep.controls pub mac o.val.2.1 o.val.2.2,
  Σ r : Returns prepareCellReports pub mac d.val.2.1 d.val.2.2,
    Returns SignedPrep.arguments pub mac r.val.2.1 r.val.2.2

/-- The physical data and charge at the named input cuts. Naming the family
allows transport from the inverse of the seven-stage execution to an explicit
visited tuple without reindexing individual memory-dependent arrays. -/
def InputVisitCost (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m)
    (v : InputVisits (a:=a) id pub mac s m) : Prop :=
    let constantsMem := v.1.val.2.2
    let ownedMem := v.2.1.val.2.2
    let reportMem := v.2.2.1.val.2.2
    let argumentMem := v.2.2.2.1.val.2.2
    let args := (argumentVisitsEquiv pub mac v.2.2.2.1.val.2.1 argumentMem).symm v.2.2.2.2
    let host := HostScatter.Layout.fromFrame head (readings ownedMem)
    let pad := Padding.Layout.fromFrame head (readings ownedMem)
    a.ScannerWords head team.val D.1.val owner (readings pub) (readings constantsMem) D.2 →
    LocalReceived a head team.val D owner constantsMem →
    ∀ used : ℕ → ℕ, Padding.TailHeader D.1 owner (Function.Embedding.refl ℕ) team.val pad (readings ownedMem) used
      a.header.blocks a.b a.h a.K a.s →
    host.team=team.val → host.ScheduledCables (readings ownedMem) (a.header.blocks*(a.h*a.b)) D.1 owner →
    host.count ≤ desc.cableCount →
    ∀ L : BorderVNP.FiniteEvaluator.OpenSuffix.Inputs, Ready L head (readings ownedMem) w → L.bundles.cells ≤ a.cells →
    ∀ fr : FragmentDirectoryInput pub argumentMem, fr.layout.host.count ≤ desc.cableCount →
    fr.layout.count ≤ desc.deliveryCount → fr.layout.cells ≤ desc.cells →
    L.control.toLayout.Fields (readings args.1.val.2.2) → L.control.toLayout.Room (readings args.1.val.2.2) w →
    ∀ (src : SparseCallInput pub args.2.1.val.2.2)
      (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B
        src fr.layout (readings argumentMem) L.control (readings args.1.val.2.2))
      (q : ReportCursor), PreparedReportInput pub reportMem S.reportRows q description →
      traceCost x.val.1+privateDirectoryTicks pub x.val.2.2 ≤
        (CubeConstants.install id).slots+argumentDirectory a.cells L.bundles.bundles+32*descriptorTicks desc before z axes weights teams+
        (82*desc.cableCount+cubeCoefficient a.n a.b a.h a.K a.s width*(a.alphabet^2+X+1))+cellWork w (2^p+2^d) (R*(H*B)) X

set_option maxHeartbeats 2000000 in
/-- Charge every returning signed input and all private argument probes in its
actual final directory. All layout and delivery conditions refer to the native
cut memories of this return. The next private call may still reject. -/
theorem signedInputs_source_charge (id : TableEntry a.n a.b a.h a.K a.s → ℕ)
    (copies : 1 ≤ a.K) (room : a.ReplayRoom w head)
    (schedule : GroupWeights.ScheduleResult weights teams orig assigned)
    (image : GroupWeights.PhysicalImage weights orig a.header.blocks a.b a.K a.h D label recv incoming)
    (positive : 0<a.h*a.b) (alphabet : 0<a.header.d)
    (pass : (TeamBudget.Layout.mk (r+1) X a.teamTotals).Passes assigned)
    (hw : 0<w) (descPositive : 1 ≤ description)
    (desc : LabelIndex.Layout) (before : ℕ → ℕ) (z axes : ℕ)
    {s m} (x : Returns (signedInputs id owned) pub mac s m) :
    InputVisitCost (Site:=Site) (E:=E) (I:=I) (A:=A) (P:=P) (team:=team) (X:=X) (width:=width)
      (p:=p) (d:=d) (R:=R) (H:=H) (B:=B) (description:=description) (label:=label) (recv:=recv)
      (incoming:=incoming) (assigned:=assigned) (D:=D) id desc before z axes x
      ((SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x) := by
  let v := (SignedPrep.inputVisitsEquiv id pub mac owned s m).symm x
  unfold InputVisitCost
  intro constantsMem ownedMem reportMem argumentMem args host pad words views used tails teamID cables hostCount
    L ready bundleCount fr frCables frRows frCells builderFields builderRoom src S q seed
  have constant := constants_charge id v.1.property
  have control := (ownedControls_charge (width:=width) copies room words views schedule image positive alphabet pass used
    tails teamID cables L ready v.2.1.property v.2.2.1.property).1
  have report := report_return_original seed v.2.2.2.1
  have argCost := arguments_source_charge v.2.2.2.2 fr L.control.toLayout ready.controlBase.symm builderFields builderRoom src
  have fragment := fragmentDirectory_le fr.layout (readings argumentMem) desc before z axes weights teams frCables frRows frCells
  have cell := S.charge schedule image hw descPositive pass seed v.2.2.2.2.val.2.2
  have vals := SignedPrep.inputVisitsEquiv_val id pub mac owned v.1 v.2.1 v.2.2.1 v.2.2.2.1 v.2.2.2.2
  change (SignedPrep.inputVisitsEquiv id pub mac owned s m v).val=_ at vals
  rw [show SignedPrep.inputVisitsEquiv id pub mac owned s m v=x from Equiv.apply_symm_apply ..] at vals
  rw [vals]
  simp only [Transmission.cost_append]
  exact inputTicks_le constant control report argCost fragment cell hostCount bundleCount S.cellCount

end Inputs

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSupportedPostSources

/-! # Charged subtotal records in the positive branch's actual compact task order -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM BorderVNP.Cube Cube.Physical Cube.TeamRowClock Cube.TeamRowSources
open Crossing Packing.CellAddresses Packing.Directory DiagonalTallyCellReports
open Diagonal.ExternalSew.Fragments CellPacket CellSparse CellSparse.Packet CellSparse.Packet.Source
open CellPacketGeometry BorderVNP.FiniteEvaluator.OpenSuffix

variable {Site E I A P : Type} [Fintype P] {w : ℕ}
    {a : CubeArena.Layout} {D : LengthDeclaration a.n a.header.d} {label : Fin a.cells → Label (a.n+1) a.header.d}
    {recv : A → Fin a.cells} {incoming : A → ℕ} {pub : Arg → Word w}
    {assigned : ℕ → ℕ} {r description p d R H B : ℕ} {team : Fin (r+1)}
    {m : Memory w} {src : SparseCallInput pub m} {f : FragmentRows.Layout} {bank : ℕ → ℕ}
    {l : CellControlRows.Layout} {mem : ℕ → ℕ}
    (S : SparseReportSources Site E I P a D label recv incoming assigned team.val description p d R H B src f bank l mem)

/-- The two tally scans use the published count fields and the original
power slots owned by this team, on its native compact report array. -/
theorem SparseReportSources.finish_sizes :
    S.reportRows.length*(S.layout.gadgets+S.layout.gadgets*S.layout.countWidth) ≤ 2^p+2^d ∧
      teamWeighted S.reportRows ≤ R*(H*B) := by
  let owner := scheduledCellOwner a D label assigned
  let order := SparseExterior.programOrder l mem owner team.val S.cellCount S.teamID S.owners
  have loads := S.geometryCounts owner team.val
  have count := count_public_capacity owner team.val order S.layout (fun c => S.places c.val) S.reportCount S.digits loads.1
  have size : S.reportRows.length=l.before mem l.cells := List.length_ofFn
  have cost := owned_use_le owner team.val (fun c => (S.reports c).bundles) S.original
  have total := report_sum owner team.val order S.reports (fun c => weightedCopies c.bundles)
  change teamWeighted S.reportRows = _ at total
  exact ⟨size ▸ count.trans (Nat.le_add_right ..),total.trans_le cost⟩

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end
