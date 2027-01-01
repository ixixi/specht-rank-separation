module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0335
public import OAI.Computability.BorderVNP.PlaneProof.S0448
public import OAI.Computability.BorderVNP.PlaneProof.S0466B
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0468
public import OAI.Computability.BorderVNP.PlaneProof.S0460
public import OAI.Computability.BorderVNP.PlaneProof.S0469
public import OAI.Computability.BorderVNP.PlaneProof.S0409B
public import OAI.Computability.BorderVNP.PlaneProof.S0452B
public import OAI.Computability.BorderVNP.PlaneProof.S0447B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeCellRoster

/-! # Physical ownership of the cell dispatch rows through private packet preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellDispatch

open VPVNP.BurstRAM Evaluator TypedTaskBuilder CellPacket.Supplement.Batch

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The team and row count come from the live frame. Each first word of a
three-word call row holds the original placement's owner at that global ordinal. -/
structure OwnerTable (pub : Arg → Word w) (m : Memory w) (f : Frame) (owner : ℕ → ℕ) : Prop where
  /-- All three scalar fields of the native directory. -/
  frame : Frame.ofMemory pub m = f
  /-- Its physically stored owner column. -/
  atRow : ∀ i < f.count, readings m (f.address i) = owner i

variable {m mt : Memory w} {f : Frame} {owner : ℕ → ℕ}

/-- A writer preserving the three scalars and first word of each call row
preserves the entire owner table. -/
theorem OwnerTable.kept (old : OwnerTable pub m f owner)
    (fields : ∀ k ∈ [0,14,15], mt ((pub 0).val+k)=m ((pub 0).val+k))
    (keep : ∀ i < f.count, mt (f.address i)=m (f.address i)) : OwnerTable pub mt f owner := by
  constructor
  · rw [←old.frame]
    simp only [Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fields 0 (by decide),
      fields 14 (by decide),fields 15 (by decide)]
  · intro i hi
    change (mt (f.address i)).val=_
    rw [keep i hi]; exact old.atRow i hi

/-- The native seven-word task builder emits the true owner column, including
every row assigned to a different team and each cell with no private boxes. -/
theorem ownerTable_published (l : TypedTaskBuilder.Layout) (src : ℕ → ℕ)
    (fp : (pub 0).val=l.frame) (fields : l.Fields src) (room : l.Room src w)
    (image : readings m=l.published src) : OwnerTable pub m ⟨l.team,l.calls,l.cells⟩ (l.owner src) := by
  refine ⟨dispatch_frame l src pub m fp fields room image,?_⟩
  intro i hi
  have addr : (Frame.mk l.team l.calls l.cells).address i=l.call i := by
    simp [Frame.address,TypedTaskBuilder.Layout.call,Nat.add_comm,Nat.mul_comm]
  rw [addr,image,l.published_owner src room hi]

/-- Patching the four descriptor triples and merged count of each owned cell
retains the complete global dispatch directory. The native geometry's sorted
markers and the reserved merged-count interval give both write footprints. -/
theorem ownerTable_supplemented {Site : Type} (rows : CellControlRows.Layout) (src : ℕ → ℕ)
    (placed : ℕ → CellPacket.Placed Site) (geom : ℕ → ℕ) (extra : ℕ → List CellSparse.Record)
    (fp : (pub 0).val=rows.frame) (fields : rows.toLayout.Fields src) (room : rows.toLayout.Room src w)
    (image : readings m=rows.toLayout.published src)
    (span : ∀ c < rows.cells, src (rows.sorted+rows.padded+(rows.stops+c))-src (rows.sorted+rows.padded+c)-1 =
      3*((placed c).parts.length+3))
    (low : rows.frame+16 ≤ rows.sorted ∧ rows.frame+16 ≤ rows.merged)
    (high : rows.sorted+rows.padded ≤ rows.calls ∧ rows.merged+rows.cells ≤ rows.calls) :
    let owned := produced rows src placed geom extra
    let count := rows.before src rows.cells
    OwnerTable pub (written m (fun i => (owned i).cell) count)
      ⟨rows.team,rows.calls,rows.cells⟩ (rows.owner src) := by
  intro owned count
  have original := ownerTable_published rows.toLayout src fp fields room image
  apply original.kept
  · intro k hk
    have small : k < 16 := by simp only [List.mem_cons,List.not_mem_nil,or_false] at hk; omega
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    obtain ⟨merged,_,_,tail⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change rows.sorted ≤ (owned j).layout.tail at tail
    change _ ≠ (owned j).layout.merged ∧ (_ < (owned j).layout.tail ∨ _)
    rw [fp]; exact ⟨by omega,Or.inl (by omega)⟩
  · intro i _
    apply preserve m _ (i:=0) (Nat.zero_le count)
    intro j _ hj
    have bound := (global_spec rows.toLayout src hj).1
    obtain ⟨merged,_,endTail,_⟩ := SignedTaskArena.produced_addresses rows src placed geom extra room hj span
    change (owned j).layout.merged=rows.merged+_ at merged
    change (owned j).layout.tail+12 < rows.sorted+rows.padded at endTail
    change i*3+rows.calls ≠ (owned j).layout.merged ∧ (_ ∨ (owned j).layout.tail+12 ≤ i*3+rows.calls)
    exact ⟨by omega,Or.inr (by omega)⟩

/-- Every genuine sparse serializer return preserves the real call header and
owner words using its actual three write regions. -/
theorem OwnerTable.sparse (old : OwnerTable pub m f owner) (l : SparseExterior.Layout)
    (owned : ℕ → SparseExterior.Owned) (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m))
    (frame : l.frame+92 < 2^w) (header : l.control+36 < 2^w)
    (initial : ∀ i < l.count, (owned i).Initial l i m)
    (safe : ∀ i < l.count, ∀ j < i, ∀ a, (owned i).Source l i a → (owned j).Outside l j a)
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < f.count, (owned i).Outside l i (f.address j))
    {s : Bank w} (r : Returns SparseExterior.prepare pub mac s m) :
    OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,next,run,_,effect,_⟩ := SparseExterior.prepare_run (pub:=pub) (mac:=mac) s m l owned fp
    loaded frame header initial safe
  have output := (r.property.unique_of_deterministic SparseExterior.ordinary.1 run).2.2
  rw [output]
  have keep (a : ℕ) (clear : ∀ j < l.count, (owned j).Outside l j a) : next a=m a := by
    apply Fin.ext
    change readings next a=readings m a
    rw [effect]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a fun j _ hj => clear j hj
  exact old.kept (fun k hk => keep _ (fp ▸ fun i hi => registers i hi k hk))
    (fun j hj => keep _ fun i hi => owners i hi j hj)

/-- The final real typed serializer leaves exactly the dispatch owner roster
given by the preceding physical writers. -/
theorem OwnerTable.typed {gen : CellMacro.Generator.Fragment CellMacro.Generator.IO} {n : ℕ}
    (old : OwnerTable pub m f owner) (rows : TypedRowsAt gen n pub m)
    {s : Bank w} (r : Returns TypedBatch.entry pub mac s m) : OwnerTable pub r.val.2.2 f owner := by
  obtain ⟨es,t,run,_,_⟩ := TypedBatch.entry_run pub mac s m rows.tasks rows.frame rows.width rows.base rows.len
    rows.space rows.allocated rows.stored rows.taskRoom
  rw [(r.property.unique_of_deterministic (by decide) run).2.2]
  obtain ⟨frame,keep⟩ := rows.control.survives
  rw [old.frame] at keep
  refine ⟨frame.trans old.frame,fun i hi => ?_⟩
  change (TypedBatch.written m rows.tasks rows.count (f.address i)).val=_
  rw [keep i hi]; exact old.atRow i hi

end RoutingISA.CellDispatch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeTypedContinuation

/-! # Actual task inputs at the final instruction of a signed preparation -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Tally

variable {dim box lanes selectors symbols w : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) {s : Bank w} {m : Memory w}

/-- Final public report return, immediately before writing the typed task directory. -/
abbrev reportReturn (v : Visits id pub mac s m) := v.reports

/-- The true task producers and final seven-word serializer on the saved report state. -/
abbrev TypedParts (v : Visits id pub mac s m) :=
  Σ a : Returns beforeTyped pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2,
    Returns TypedBatch.entry pub mac a.val.2.1 a.val.2.2

private noncomputable def argumentEquiv (v : Visits id pub mac s m) :
    TypedParts id pub mac v ≃ Returns arguments pub mac (reportReturn id pub mac v).val.2.1 (reportReturn id pub mac v).val.2.2 :=
  (seqReturnEquiv beforeTyped TypedBatch.entry pub mac (reportReturn id pub mac v).val.2.1
    (reportReturn id pub mac v).val.2.2).trans (Equiv.subtypeEquivRight fun _ => (arguments_split pub mac).symm)

/-- The true boundaries of one signed preparation's typed task and input construction. -/
noncomputable def typedParts (v : Visits id pub mac s m) : TypedParts id pub mac v :=
  (argumentEquiv id pub mac v).symm v.arguments

/-- Final typed publication and the original complete native preparation have exactly
the same outgoing register bank and memory. -/
theorem typedParts_state (v : Visits id pub mac s m) :
    (typedParts id pub mac v).2.val.2 = (visitsEquiv id pub mac s m v).val.2 :=
  (congrArg (fun z => z.val.2) ((argumentEquiv id pub mac v).apply_symm_apply v.arguments)).trans
    (visitsEquiv_outState id pub mac v).symm

end RoutingISA.Evaluator.SignedPrep

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM TeamContraction CompactMachine CellDispatch CellMacro.Generator BorderVNP.Cube
open TeamContraction.ProcessorSlots
variable {dim box lanes selectors symbols w k : ℕ}
variable (id : TableEntry dim box lanes selectors symbols → ℕ)
variable (pub : Arg → Word w) (routines : TeamOpcode.Macros w 8) (gen : Fragment IO) (n : ℕ)
variable (s : Bank w) (m : Memory w)
variable (pins : (Fin k → Bool) ≃ Pins.Return pub (install gen n routines) s m)
local notation "mac" => install gen n routines

/-- The actual typed source data before the last native writer determine the local
cell and payload function and certify the final dispatch directory for each true prefix. -/
theorem signedPrep_generated (b : Fin k → Bool) (p : SignedPreps id pub routines gen n s m pins b) :
    let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
    let cut := SignedPrep.typedParts id pub mac v
    ∀ rows : TypedRowsAt gen n pub cut.1.val.2.2,
      ∃ C : GeneratedCells gen n pub p.val.2.2, C.cell = rows.cells ∧ C.payload = rows.payload ∧
        let f := Frame.ofMemory pub p.val.2.2
        f.base+3*f.count ≤ 2^w := by
  intro v cut rows
  have final := SignedPrep.typedParts_state id pub mac v
  rw [show SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2 v=p from Equiv.apply_symm_apply _ _] at final
  change cut.2.val.2 = p.val.2 at final
  rw [← final]
  exact rows.returned cut.2

/-- A window together with the real typed sources produces the positive team's entire
local continuation. Each prefix retains the exact logical input and physical payload
functions of the row model selected for that prefix. -/
theorem exists_positive_continuation {used limit : ℕ}
    (window : SignedStageWindow id pub routines gen n s m pins used limit)
    (rows : ∀ b (p : SignedPreps id pub routines gen n s m pins b),
      let v := (SignedPrep.visitsEquiv id pub mac (pins b).val.2.1 (pins b).val.2.2).symm p
      TypedRowsAt gen n pub (SignedPrep.typedParts id pub mac v).1.val.2.2) :
    ∃ C : PositiveContinuation id gen n pub routines s m pins used limit, ∀ b p,
      (C.cells b p).cell = (rows b p).cells ∧ (C.cells b p).payload = (rows b p).payload := by
  classical
  have existsRows b p := signedPrep_generated id pub routines gen n s m pins b p (rows b p)
  let C : PositiveContinuation id gen n pub routines s m pins used limit :=
    ⟨fun b p => (existsRows b p).choose,fun b p => (existsRows b p).choose_spec.2.2,window⟩
  exact ⟨C,fun b p => ⟨(existsRows b p).choose_spec.1,(existsRows b p).choose_spec.2.1⟩⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTaskMatrices

/-! # Real preparatory report tapes indexed by finite scalar matrices

Every owned cell supplies all field-label digits in the bit-major order
read by the actual scalar routine. Splitting at the stored cell lengths
identifies this family of matrices with the full native report tape.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open FiniteScalarRounds
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0429B (shape bits_rebit capacity_cons)

variable (F : Type*) [Fintype F] (d : ℕ)

/-- A bit for every owned row, field label and binary place. -/
abbrev Matrices (rows : List Reports.Row) := Fin rows.length → Index F → Fin d → Bool

private def encodeRows (rows : List Reports.Row) (c : Matrices F d rows) : List Bool :=
  (List.ofFn fun i => stream F (c i)).flatten

private theorem fields_read (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : ∀ i : Fin rows.length,
      ((Reports.rebit rows (encodeRows F d rows c))[i.val]'(by simp)).bits = stream F (c i) := by
  induction rows with
  | nil => exact fun i => Fin.elim0 i
  | cons r rs ih =>
    let rest : Matrices F d rs := fun j => c j.succ
    have head : r.bits.length=(stream F (c 0)).length := (sized 0).trans (stream_length F (c 0)).symm
    have code : encodeRows F d (r::rs) c=stream F (c 0) ++ encodeRows F d rs rest := by
      unfold encodeRows
      rw [List.ofFn_succ,List.flatten_cons]
    have tail := ih (fun i => sized i.succ) rest
    intro i
    rw [code]
    simp only [Reports.rebit,head,List.take_left,List.drop_left]
    exact Fin.cases rfl (fun j => tail j) i

private theorem encode_length (rows : List Reports.Row) (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F)
    (c : Matrices F d rows) : (encodeRows F d rows c).length=Reports.capacity rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    have head := sized 0
    have rest := ih (fun i => sized i.succ) (fun j => c j.succ)
    change r.bits.length = d*Fintype.card F at head
    rw [capacity_cons]
    unfold encodeRows
    rw [List.ofFn_succ,List.flatten_cons,List.length_append,stream_length,head]
    exact congrArg (d*Fintype.card F+·) rest

/-- Every tuple of field report matrices has one chronological tape and every
legal tape comes from exactly one such tuple. -/
noncomputable def matrixEquiv (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) :
    Matrices F d rows ≃ ReportTape rows := by
  let pack (c : Matrices F d rows) : ReportTape rows := ⟨encodeRows F d rows c,encode_length F d rows sized c⟩
  apply Equiv.ofBijective pack
  constructor
  · intro a b same
    have bits : encodeRows F d rows a=encodeRows F d rows b := congrArg Subtype.val same
    funext i
    have w := fields_read F d rows sized a i
    rw [bits,fields_read F d rows sized b i] at w
    obtain ⟨c,_,unique⟩ := Reports.decode_unique F d (stream F (a i)) (stream_length ..)
    exact (unique _ rfl).trans (unique _ w).symm
  · intro bs
    let source := Reports.rebit rows bs.val
    have len : source.length=rows.length := Reports.rebit_length ..
    let values (i : Fin rows.length) := (source[i.val]'(by rw [len]; exact i.isLt)).bits
    have right (i : Fin rows.length) : (values i).length=d*Fintype.card F :=
      (shape rows bs.val bs.property.symm.le i).2.2.2.symm.trans (sized i)
    let c : Matrices F d rows := fun i => (Reports.decode_unique F d (values i) (right i)).exists.choose
    have live (i : Fin rows.length) : stream F (c i)=values i := (Reports.decode_unique F d (values i) (right i)).exists.choose_spec
    refine ⟨c,Subtype.ext ?_⟩
    change (List.ofFn fun i => stream F (c i)).flatten=bs.val
    have maps : (List.ofFn values)=source.map Reports.Row.bits := by
      apply List.ext_getElem (by simp [len])
      intro j hj hk
      simp only [List.getElem_ofFn,List.getElem_map,values]
    simp_rw [live]
    rw [maps,← List.flatMap_def,show source=Reports.rebit rows bs.val from rfl,bits_rebit,List.take_of_length_le bs.property.le]

/-- Reading the corresponding row in the physical tape recovers the supplied
matrix in the exact order seen by the scalar routine. -/
theorem matrixEquiv_read (rows : List Reports.Row)
    (sized : ∀ i : Fin rows.length, rows[i].bits.length=d*Fintype.card F) (c : Matrices F d rows) (i : Fin rows.length) :
    ((Reports.rebit rows (matrixEquiv F d rows sized c).val)[i.val]'(by simp)).bits=stream F (c i) :=
  fields_read F d rows sized c i

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPublicFiber

/-! # Accepted transmissions over a fixed common broadcast

Fixing the declaration and the complete selector-bearing shared rows leaves
exactly the native private packet choices. The words in this fiber record
each team's private bits in physical chronological order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube Cube.Physical Cube.Scatter Cube.Scatter.Assignment
open Physical.NativeAssignments FiniteEvaluator
open scoped Classical BigOperators

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
  {F : Type*} [Field F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
  (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)

local notation "owners" => V.owners R
local notation "obs" => Assignment.Routed.encode owners (Prod.fst raw)
local notation "sel" => Sigma.fst (Prod.fst raw)
local notation "axis" => chosen L.bitWidth L.supply sel
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply sel axis (owners sel)

/-- Checked public words whose declaration and shared lists are precisely
the observed transmission. Their private lists are unconstrained except
for the real decoder's length checks. -/
abbrev PublicFiber := {z : V.Public R // z.val.declaration=(obs).declaration ∧ z.val.shared=(obs).shared}

private theorem shared_eq (f : CubeTriple.Fiber raw.1.2) :
    (Assignment.Routed.encode owners (V.withPrivate R raw f).1).shared=(obs).shared := by
  funext p
  change commonSelectors sel axis p ++ ((enc f.val).1 p).val =
    commonSelectors sel axis p ++ ((enc raw.1.2).1 p).val
  rw [f.property]

/-- The observed packet fiber emits a checked triple of declaration, shared
lists and team-private lists. -/
noncomputable def publicOnFiber (f : CubeTriple.Fiber raw.1.2) : V.PublicFiber R raw :=
  ⟨(Assignment.Routed.wordsEquiv owners L.bitWidth L.supply) (V.withPrivate R raw f).1,
    rfl,V.shared_eq R raw f⟩

/-- Every checked choice of chronological team words over the observed
declaration and common lists decodes to exactly one actual private assignment. -/
noncomputable def publicFiberEquiv : CubeTriple.Fiber raw.1.2 ≃ V.PublicFiber R raw := by
  apply Equiv.ofBijective (V.publicOnFiber R raw)
  constructor
  · intro f g h
    have eq : (V.withPrivate R raw f).1 = (V.withPrivate R raw g).1 :=
      (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).injective (congrArg Subtype.val h)
    exact Subtype.ext (eq_of_heq (Sigma.mk.inj eq).2)
  · rintro ⟨⟨⟨decl,common,tapes⟩,accepted⟩,hd,hc⟩
    change decl=(obs).declaration at hd
    change common=(obs).shared at hc
    subst decl
    subst common
    let a := Assignment.Routed.physicalShared owners raw.1
    let privateWords : TeamPrivateWords L.bitWidth L.supply sel axis (owners sel) :=
      fun t => ⟨tapes t,accepted.sizes a (Assignment.Routed.encode_shared owners raw.1).symm t⟩
    let f := (enc).symm ((enc raw.1.2).1,privateWords)
    have hf : enc f=((enc raw.1.2).1,privateWords) := (enc).apply_symm_apply _
    let choice : CubeTriple.Fiber raw.1.2 := ⟨f,by simpa only using (congrArg Prod.fst hf)⟩
    refine ⟨choice,Subtype.ext (Subtype.ext (Assignment.Routed.Words.ext rfl (V.shared_eq R raw choice) ?_))⟩
    funext t
    change ((enc f).2 t).val=tapes t
    rw [hf]

/-- Decoding each accepted word fiber returns the same selectors and
the actual underlying distributed choices of its inverse. -/
theorem readPublic_fiber (f : CubeTriple.Fiber raw.1.2) :
    V.readPublic R (V.publicFiberEquiv R raw f).val=(V.withPrivate R raw f).1 :=
  (Assignment.Routed.wordsEquiv owners L.bitWidth L.supply).symm_apply_apply _

/-- An exact finite reindexing for the private work of one fixed routed
broadcast, including when a private list has length zero. -/
theorem sum_publicFiber [Fintype (CubeTriple.Fiber raw.1.2)] [Fintype (V.PublicFiber R raw)]
    (work : CubeTriple.Fiber raw.1.2 → F) :
    ∑ f, work f=∑ z, work ((V.publicFiberEquiv R raw).symm z) :=
  Fintype.sum_equiv (V.publicFiberEquiv R raw) _ _ fun _ => by rw [Equiv.symm_apply_apply]

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeArenaDictionary

/-! # The native cube lookup on every history in a physical field arena

Actual decoder words and received strict-row buffers instantiate the team
setup. The same fixed field deck serves the whole private fiber. Each native
return carries the prepared lookup at its actual memory endpoint, including
the source separation needed for the intervening private cell routines.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldRawLayout

open Crossing BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.Tally
open BorderVNP.Cube.TeamRows FiniteEvaluator RoutingISA VPVNP.BurstRAM DiagonalTallyPacketEmit
open scoped BigOperators Classical

variable {D w : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {N : Network D P bits}
variable {F : Type*} [Field F] [Fintype F] {T : N.Tables F} {L : FieldPacketPlan N F} {S : FieldSiteDirectory N T}
variable (V : FieldRawLayout L S) (R : ℕ) (raw : V.Raw R)
variable (header profile cells cables maxRows stride : ℕ)
variable (table : TableEntry L.dimension L.bitWidth L.copies L.alternatives L.supply → F)
variable (B : DiagonalTallyAllocation.Bounds) (task : Fin (R+1) → TypedTaskBuilder.Layout) (sw bw : ℕ)
variable (pub : Fin (R+1) → Arg → Word w) (mac : Fin (R+1) → TeamOpcode.Macros w 8)
variable (regs : Fin (R+1) → Bank w) (initial : Fin (R+1) → Memory w)

local notation "arena" => planArena L R header profile cells cables maxRows stride
local notation "axis" => chosen L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "number" => Fin.val ∘ V.owners R (Sigma.fst (Prod.fst raw))
local notation "decl" => Assignment.Routed.trueDeclaration L.bitWidth L.supply (Sigma.fst (Prod.fst raw))
local notation "enc" => nativeWordsEquiv L.bitWidth L.supply (Sigma.fst (Prod.fst raw)) axis (V.owners R (Sigma.fst (Prod.fst raw)))
local notation "packet" => CubeHeaderInstall.Inputs.packetBase (CubeArena.Layout.header arena)
local notation "single" => CubeArena.Layout.singleBank arena
local notation "vbase" => CubeArena.Layout.vertexBase arena
local notation "stop" => CubeArena.Layout.publicBase arena
local notation "power" => CubeArena.Layout.powerBase arena
local notation "fresh" => CubeArena.Layout.stop arena
local notation "ptr" => CubeConstants.idBase fresh L.dimension L.bitWidth L.copies L.alternatives L.supply
local notation "srcRows" => sharedWords decl (Assignment.Routed.physicalShared (V.owners R) (Prod.fst raw))

/-- The native cube lookup inputs as allocated in the true team frame,
including its published visit count and actual selected-word destination. -/
noncomputable def allocatedInputs (t : Fin (R+1)) :=
  let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
  let dst := (CubeAllocation.after arena table B (task t) sw bw).ids
  V.cubeInputs R raw t packet f rfl table fresh dst

/-- Budget of the physically scheduled group traversal at its actual team frame. -/
noncomputable def ownedTicks (t : Fin (R+1)) :=
  let l := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  4+(ticks l (wordOwner number) (physicalCostAt l L.blocks L.bitWidth L.copies L.alternatives L.supply axis)+11)

/-- All returning group histories, in both directions, produce the actual field
lookup inputs. Only real scanner words, received buffers, boot table and numeric
allocation bounds are required. -/
theorem arena_dictionary
    (room : ∀ t, (arena).ReplayRoom w (readings (pub t) 0))
    (scanner : ∀ t, (arena).ScannerWords (readings (pub t) 0) t.val (axis).val number (readings (pub t)) (readings (initial t)) (Prod.snd decl))
    (received : ∀ t, (arena).RawViews (readings (pub t) 0) t.val (axis).val number srcRows (initial t))
    (boot : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      CubeDeck.At table f fresh (readings (initial t)))
    (frameWords : ∀ t, let f := CubeAllocation.frame arena table B (task t) sw bw (V.teamPairs R raw t).length
      Frame.resident {f with count:=readings (initial t) ((pub t 0).val+46)} (readings (pub t)) (readings (initial t)))
    (tableWord : ∀ t, readings (initial t) ((pub t 0).val+47)=ptr)
    (dstWord : ∀ t, readings (initial t) ((pub t 0).val+71)=(CubeAllocation.after arena table B (task t) sw bw).ids)
    (word : ∀ t, (CubeAllocation.after arena table B (task t) sw bw).packed ≤ 2^w)
    (fixed : ∀ p, L.table p=table) :
    ∃ E : CubeTriple.Fiber raw.1.2 ≃ CubeTriple.Histories pub mac regs initial L.dimension L.bitWidth L.copies L.alternatives L.supply,
      ∀ f, let next := V.withPrivate R raw f
        let Y := V.allocatedInputs R next header profile cells cables maxRows stride table B task sw bw
        (∀ t, let out := E f t
          DiagonalResidueRAM.TraceOK out.val.1 (((enc f.val).2 t).val) out.val.1.length ∧
            traceCost out.val.1 ≤ V.ownedTicks R raw header profile cells cables maxRows stride pub t ∧
            CubePacket.Prepared (Y t) (pub t) out.val.2.2 ∧
            CubePacket.Sources (Y t) (CubeAllocation.tasks arena table B (task t) sw bw)) ∧
          (∏ t, ∏ i, (Y t).scalar i) = cubeTermWeight L.table (fun _ _ => 1) (V.read R next).2.2 := by
  let scan (t : Fin (R+1)) := (arena).scanner (readings (pub t) 0) t.val (axis).val (arena).rowSelectorBits
  let A := V.bankData R raw packet single
  let actual := (arena).header.header+13
  let claim := (arena).header.header+13+(arena).header.entries
  have setup (t : Fin (R+1)) : PhysicalSetup (l := scan t) A number power vbase stop actual claim (decl).2 (pub t) (initial t) :=
    (arena).replaySetup (V.owners R) Fin.valEmbedding raw.1 t (pub t) (initial t) decl srcRows rfl rfl
      (room t) (scanner t) (received t)
  obtain ⟨E,cert⟩ := V.native_owned_dictionary R raw scan (fun _ => packet) (fun _ => single) (fun _ => power)
    (fun _ => vbase) (fun _ => stop) (fun _ => actual) (fun _ => claim) (decl).2 pub mac regs initial setup
  refine ⟨E,fun f => ?_⟩
  let next := V.withPrivate R raw f
  obtain ⟨vis,product⟩ := cert f
  constructor
  · intro t
    obtain ⟨bits,cost,h,_⟩ := vis t
    have ready := V.cube_ready_of_readback R next t header profile cells cables maxRows stride table B (task t) sw bw
      (pub t) (initial t) (E f t).val.2.2 h (boot t) (frameWords t) (tableWord t) (dstWord t) (room t).primary (word t)
    exact ⟨bits,cost,ready⟩
  · refine (Finset.prod_congr rfl fun t _ => ?_).trans product
    exact V.cubeInputs_product R next t packet _ rfl table fresh _ fixed

end FiniteDiagonal.FieldRawLayout

end BorderVNP
end Computability
end OAI

end
