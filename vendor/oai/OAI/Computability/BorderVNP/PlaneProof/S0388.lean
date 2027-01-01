module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0338
public import OAI.Computability.BorderVNP.PlaneProof.S0374
public import OAI.Computability.BorderVNP.PlaneProof.S0294
public import OAI.Computability.BorderVNP.PlaneProof.S0379
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0371
public import OAI.Computability.BorderVNP.PlaneProof.S0380
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0375
public import OAI.Computability.BorderVNP.PlaneProof.S0368
public import OAI.Computability.BorderVNP.PlaneProof.S0364
public import OAI.Computability.BorderVNP.PlaneProof.S0255

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterTransmissionRouted

/-! # The complete native transmission and private tapes of a routed cube

The received data includes one checked declaration and the selector prefix
and crossing suffix of every strict row. Those prefixes fix the tuple of
selectors, hence also its greedy owners and the lengths of all their private
tapes. Every accepted collection of words has one routed physical assignment.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter.Assignment.Routed

open Physical Physical.NativeAssignments

variable {n d blocks b h K s : ℕ} {Team : Type*} [DecidableEq Team]
variable (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)

/-- The three physically observable components of a routed execution. -/
@[ext] structure Words (n d : ℕ) (Team : Type*) where
  /-- Public grouping coordinate and all claimed directional widths. -/
  declaration : LengthDeclaration n d
  /-- Each entire shared raw list, including its selector prefix. -/
  shared : Symbols d → List Bool
  /-- The private chronological bits of each executing team. -/
  tapes : Team → List Bool

/-- The true public lengths and least minimizing grouping coordinate of this selector tuple. -/
def trueDeclaration (b s : ℕ) (u : Packet n d blocks → Selector n K h) : LengthDeclaration n d :=
  (chosen b s u,subtotals itemRow (crossCount b s u) (chosen b s u))

/-- Encoding the full declaration, selector-bearing shared transmission and
all chronological team tapes of one routed assignment. -/
noncomputable def encode (q : NativeAssignments.Routed (b := b) (s := s) owners) : Words n d Team :=
  let i := chosen b s q.1
  let words := nativeWordsEquiv b s q.1 i (owners q.1) q.2
  ⟨trueDeclaration b s q.1,fun pair => commonSelectors q.1 i pair ++ (words.1 pair).val,
    fun t => (words.2 t).val⟩

/-- The mathematical payload read from the native declaration and full shared words. -/
def physicalShared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    DeclaredShared blocks b h K s (trueDeclaration b s q.1) :=
  ⟨⟨q.1,(passesLengths_iff ..).mpr rfl⟩,fun _ => rowCrossValue (supplies q.2) (fun z => lookup q.2 (.inl z))⟩

/-- Encoding uses exactly the physical selector and active crossing bits in every received row. -/
theorem encode_shared (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    (encode owners q).shared = sharedWords (trueDeclaration b s q.1) (physicalShared owners q) := by
  funext pair
  exact congrArg (commonSelectors q.1 (chosen b s q.1) pair ++ ·)
    ((nativeWordsEquiv_shared q.2 pair).trans (commonCrossings_eq_keys ..))

/-- Checking the widths of the private words takes place after decoding the entire selector-bearing common input. -/
structure Accepts (b s : ℕ) (owners : (Packet n d blocks → Selector n K h) → Fin d → Team)
    (words : Words n d Team) : Prop where
  /-- Native selector bounds, row lengths and declaration checks on all shared words. -/
  common : AcceptsShared blocks b h K s words.declaration words.shared
  /-- Actual private tape lengths in the dispatcher order of the unique decoded selectors. -/
  sizes : ∀ a : DeclaredShared blocks b h K s words.declaration, sharedWords words.declaration a = words.shared →
    ∀ t, (words.tapes t).length = (teamPrivateKeys b s a.1.val words.declaration.1 (owners a.1.val) t).length

/-- Physical encoding passes the real decoder and the team-tape length checks. -/
theorem encode_accepts (q : NativeAssignments.Routed (b := b) (s := s) owners) :
    Accepts b s owners (encode owners q) := by
  have he := encode_shared owners q
  have pass := sharedWords_accept _ (physicalShared owners q)
  constructor
  · exact he ▸ pass
  · intro a ha t
    have unique := (sharedWords_iff _ _).mp pass
    have eq := unique.unique (ha.trans he) (show sharedWords _ (physicalShared owners q) = _ from rfl)
    subst a
    exact (((nativeWordsEquiv b s q.1 (chosen b s q.1) (owners q.1)) q.2).2 t).property

private theorem native_injective : Function.Injective (encode (b := b) (s := s) owners) := by
  rintro ⟨u,f⟩ ⟨v,g⟩ eq
  have hd : trueDeclaration b s u = trueDeclaration b s v := congrArg Words.declaration eq
  have hi := congrArg Prod.fst hd
  change chosen b s u = chosen b s v at hi
  have raw := congrArg Words.shared eq
  have prefixes (pair : Symbols d) : commonSelectors u (chosen b s u) pair = commonSelectors v (chosen b s u) pair := by
    let width := rowSelectorBits n d blocks K h (chosen b s u) (Sym2.mk pair.val.1 pair.val.2)
    have left : (commonSelectors u (chosen b s u) pair).length = width := commonSelectors_length ..
    have right : (commonSelectors v (chosen b s v) pair).length = width := by rw [← hi]; exact commonSelectors_length ..
    have bits := congrArg (List.take width) (congrFun raw pair)
    change (commonSelectors u (chosen b s u) pair ++ _).take width =
      (commonSelectors v (chosen b s v) pair ++ _).take width at bits
    have take {x y : List Bool} (hx : x.length = width) : (x++y).take width = x := hx ▸ List.take_append_length
    exact (take left).symm.trans (bits.trans ((take right).trans (congrArg (fun j => commonSelectors v j pair) hi.symm)))
  have uv := commonSelectors_injective (chosen b s u) prefixes
  subst v
  congr 1
  apply (nativeWordsEquiv b s u (chosen b s u) (owners u)).injective
  apply Prod.ext
  · funext pair
    apply Subtype.ext
    exact List.append_cancel_left (congrFun raw pair)
  · funext t
    exact Subtype.ext (congrFun (congrArg Words.tapes eq) t)

/-- A valid declaration with complete native lists and arbitrary proper-length
private tapes decodes to exactly one routed assignment, with the correct
selector-dependent owners even when both sides of a row are co-owned. -/
theorem accepts_iff_existsUnique (words : Words n d Team) :
    Accepts b s owners words ↔ ∃! q : NativeAssignments.Routed (b := b) (s := s) owners, encode owners q = words := by
  constructor
  · rcases words with ⟨decl,raw,tapes⟩
    intro ok
    obtain ⟨⟨⟨u,pass⟩,pay⟩,emit,_⟩ := (sharedWords_iff _ _).mp ok.common
    have canonical : decl = trueDeclaration b s u := (passesLengths_iff ..).mp pass
    subst decl
    let i := chosen b s u
    let cross : StrictCrossWords b s u i := fun p => rowCrossEquiv b s u i p (pay p)
    let localWords : TeamPrivateWords b s u i (owners u) :=
      fun t => ⟨tapes t,ok.sizes ⟨⟨u,pass⟩,pay⟩ emit t⟩
    let e := nativeWordsEquiv b s u i (owners u)
    let f := e.symm (cross,localWords)
    have ef : e f = (cross,localWords) := e.apply_symm_apply _
    have enc : encode owners (⟨u,f⟩ : NativeAssignments.Routed owners) =
        (⟨trueDeclaration b s u,raw,tapes⟩ : Words n d Team) := by
      apply Words.ext
      · rfl
      · funext p
        change commonSelectors u i p ++ ((e f).1 p).val = raw p
        rw [ef]
        exact congrFun emit p
      · funext t
        change ((e f).2 t).val = tapes t
        rw [ef]
    exact ⟨⟨u,f⟩,enc,fun q hq => native_injective owners (hq.trans enc.symm)⟩
  · rintro ⟨q,rfl,_⟩
    exact encode_accepts owners q

/-- Exact replacement of the routed first coordinate of the native cell evaluator
by the actual valid common transmissions and independent team tapes. -/
noncomputable def wordsEquiv (b s : ℕ) :
    NativeAssignments.Routed (b := b) (s := s) owners ≃ {z : Words n d Team // Accepts b s owners z} := by
  apply Equiv.ofBijective (fun q => ⟨encode owners q,encode_accepts owners q⟩)
  constructor
  · exact fun _ _ he => native_injective owners (congrArg Subtype.val he)
  · intro z
    obtain ⟨q,eq,_⟩ := (accepts_iff_existsUnique owners z.val).mp z.property
    exact ⟨q,Subtype.ext eq⟩

end Cube.Scatter.Assignment.Routed

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAScheduleClockTypedInput

/-! # Physical typed directory sources after sparse exterior encoding -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.ScheduleClock

open VPVNP.BurstRAM CellDispatch CompactMachine CellSparse CellPacket CellPacketEncode

/-- The live frame, seven-word sources and argument allocation at the typed
initializer. The stored cell input here uses the physical exterior encoding. -/
structure TypedDirectoryInput {w : ℕ} (pub : Arg → Word w) (m : Memory w) (table count n : ℕ)
    (tasks : ℕ → TypedBatch.Task) (cells : ℕ → CellInput) : Prop where
  /-- The last frame operand fits in a word. -/
  frame : (pub 0).val+90 < 2^w
  /-- The published width is this machine's word width. -/
  width : (m ((pub 0).val+30)).val=w
  /-- The native task table starts at the specified base. -/
  base : (m ((pub 0).val+89)).val=table
  /-- The native table contains exactly the specified owned rows. -/
  length : (m ((pub 0).val+90)).val=count
  /-- Each of the seven source words of each task is addressable. -/
  space : table+7*count ≤ 2^w
  /-- Every typed task has disjoint argument and publication regions. -/
  allocated : TypedBatch.Allocated w table count tasks
  /-- Both its header and its variable argument sections occur at the input addresses. -/
  stored : ∀ i < count, (tasks i).Stored m table i ∧ (tasks i).cell.Stored m
  /-- The call and compact data addresses fit. -/
  room : ∀ i < count, (tasks i).callRow+2 < 2^w ∧ (tasks i).cell.Room w
  /-- Each selected row names its actual physical payload and fits the burst cap. -/
  placed : TypedBatch.PlacedRows pub m tasks count n cells
  /-- Owner words and directory frame survive typed publication. -/
  control : TypedBatch.ControlLayout pub m tasks count

/-- The actual sparse writer image supplies each rewritten typed row and its
encoded payload. The root frame and original owner words survive, so the
same compact row witnesses apply at the private call directory. -/
theorem typedDirectory_of_sparseImage {w n : ℕ} (pub : Arg → Word w) (m mt : Memory w)
    (l : SparseExterior.Layout) (owned : ℕ → SparseExterior.Owned) (original : ℕ → TypedBatch.Task)
    (D : ℕ → Directory) (privateWires : ℕ → ℕ) (external : ℕ → SparseExterior.Field)
    (fp : (pub 0).val=l.frame) (loaded : l.Loaded (readings m)) (frame : l.frame+92 < 2^w)
    (post : readings mt=SparseExterior.written l owned (readings m) l.count)
    (clearRows : SparseExterior.Protected l owned original) (width : readings m (l.frame+30)=w)
    (prior : ∀ i < l.count, (original i).Stored m l.tasks i ∧
      WordsAt (readings m) (original i).cell.descriptorBase (descriptors (original i).cell.chunks) ∧
      ∀ c ∈ (original i).cell.chunks, c.Stored (readings m))
    (registers : ∀ i < l.count, ∀ k ∈ [0,14,15,30,89,90], (owned i).Outside l i (l.frame+k))
    (owners : ∀ i < l.count, ∀ j < (Frame.ofMemory pub m).count, (owned i).Outside l i ((Frame.ofMemory pub m).address j)) :
    let tasks := fun i => (owned i).typed l (original i)
    let f := Frame.ofMemory pub m
    l.tasks+7*l.count ≤ 2^w → TypedBatch.Allocated w l.tasks l.count tasks →
    (∀ j < l.count, (tasks j).callRow+2 < 2^w ∧ (tasks j).cell.Room w) → TypedBatch.ControlLayout pub m tasks l.count →
    (∀ i < f.count, readings m (f.address i)=f.team → ∃ j < l.count, (original j).callRow=f.address i ∧
      (original j).cell.packet=Packet.bits (D i) (privateWires i) ∧ (owned j).field=external i) →
    (∀ j < l.count, ((tasks j).cell.burst w).length ≤ TeamScales.width n (1/2)) →
    TypedDirectoryInput pub mt l.tasks l.count n tasks (fun i => ⟨D i,privateWires i,(external i).bytes⟩) ∧
      Frame.ofMemory pub mt=f ∧ (∀ i < f.count, mt (f.address i)=m (f.address i)) := by
  intro tasks f space allocation room control ordinals cap
  have unchanged (a : ℕ) (clear : ∀ i < l.count, (owned i).Outside l i a) : mt a=m a := by
    apply Fin.ext
    change readings mt a = readings m a
    rw [post]
    exact SparseExterior.written_preserve l owned (readings m) (i:=0) (Nat.zero_le _) a (fun j _ hj => clear j hj)
  have fld (k : ℕ) (hk : k ∈ [0,14,15,30,89,90]) : mt ((pub 0).val+k)=m ((pub 0).val+k) :=
    unchanged _ (fun i hi => fp ▸ registers i hi k hk)
  have ff : Frame.ofMemory pub mt=f := by
    simp only [f,Frame.ofMemory,show mt (pub 0).val=m (pub 0).val from fld 0 (by decide),fld 14 (by decide),fld 15 (by decide)]
  have own (i : ℕ) (hi : i < f.count) : mt (f.address i)=m (f.address i) :=
    unchanged _ fun j hj => owners j hj i hi
  have live : ∀ i < l.count, (tasks i).Stored mt l.tasks i ∧ (tasks i).cell.Stored mt := by
    intro i hi
    obtain ⟨row,desc,chunks⟩ := prior i hi
    exact SparseExterior.stored_after l owned original m mt post clearRows i hi row desc chunks
  have ctl : TypedBatch.ControlLayout pub mt tasks l.count := ⟨control.frame,fun j hj i hi => by
    rw [ff] at hi ⊢; exact control.owners j hj i hi⟩
  have placed : TypedBatch.PlacedRows pub mt tasks l.count n (fun i => ⟨D i,privateWires i,(external i).bytes⟩) := by
    refine ⟨?_,cap⟩
    intro i hi belongs
    rw [ff] at hi belongs ⊢
    rw [own i hi] at belongs
    obtain ⟨j,hj,address,packet,field⟩ := ordinals i hi belongs
    refine ⟨j,hj,address,?_⟩
    rw [←field]
    exact (owned j).typed_payload l (original j) (D i) (privateWires i) packet
  refine ⟨⟨by rw [fp]; omega,?_,?_,?_,space,allocation,live,room,placed,ctl⟩,ff,own⟩
  · rw [fld 30 (by decide),fp]; exact width
  · rw [fld 89 (by decide),fp]; exact loaded.tasks
  · rw [fld 90 (by decide),fp]; exact loaded.count

end RoutingISA.Evaluator.ScheduleClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorBoundedReassociation

/-! # Moving a sequence boundary in a compiled field evaluator

Rebracketing a list of stages preserves each real event history, both returned
states, the three charged limits and every field scalar. Each side fetches
private calls from its own emitted program counter table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator

open VPVNP.BurstRAM RoutingISA TeamContraction
open scoped BigOperators Classical

variable {w m g : ℕ} {Q Γ : Type} {F : Type*} [Field F]
variable (pub : Arg → Word w) (lib : Fin 8 → TeamSite.Macro Q Γ m g) (ret : FieldProcessor.Returns Q Γ F m 8) (fuel : ℕ)

private theorem reassociate_run (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) {s mem es t mt} :
    Runs pub mac (stages.foldr Code.seq (.seq a b)) s mem es t mt ↔
      Runs pub mac (.seq (stages.foldr Code.seq a) b) s mem es t mt := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    constructor
    · intro r
      obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp r
      obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp (ih.mp rest)
      exact List.append_assoc .. ▸ (first.seq mid).seq last
    · intro r
      obtain ⟨v,mv,xs,ys,rfl,left,last⟩ := Runs.seq_iff.mp r
      obtain ⟨u,mu,fs,hs,rfl,first,mid⟩ := Runs.seq_iff.mp left
      exact (List.append_assoc ..).symm ▸ first.seq (ih.mpr (mid.seq last))

/-- On each physical returning run, moving the final sequence boundary retains
the fetched field product, including the individual private routine identifiers. -/
theorem reassociate_weight (stages : List Code) (a b : Code) {s mem es t mt}
    (run : Runs pub (TeamSiteEvents.macros lib fuel) (stages.foldr Code.seq (.seq a b)) s mem es t mt) :
    weight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s es =
      weight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s es := by
  induction stages generalizing s mem es t mt with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨u,mu,fs,gs,rfl,first,rest⟩ := Runs.seq_iff.mp run
    obtain ⟨v,mv,hs,ys,rfl,mid,last⟩ := Runs.seq_iff.mp ((reassociate_run pub (TeamSiteEvents.macros lib fuel) cs a b).mp rest)
    simp only [List.foldr_cons]
    rw [weight_seq pub lib ret fuel first rest,ih rest,weight_seq pub lib ret fuel mid last,
      ← List.append_assoc,weight_seq pub lib ret fuel (first.seq mid) last,weight_seq pub lib ret fuel first mid,mul_assoc]

/-- Changing a bracket in the physical stage sequence preserves each returning
history and its complete final state, also with the exact three cutoffs. -/
noncomputable def reassociateEquiv (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock ≃
      Evaluator.BoundedReturns (.seq (stages.foldr Code.seq a) b) pub mac s mem ticks burst clock := by
  let E : Evaluator.Returns (stages.foldr Code.seq (.seq a b)) pub mac s mem ≃
      Evaluator.Returns (.seq (stages.foldr Code.seq a) b) pub mac s mem :=
    Equiv.subtypeEquivRight fun _ => reassociate_run pub mac stages a b
  exact E.subtypeEquiv fun _ => Iff.rfl

/-- Every charged history retains all original events, registers and shared
memory under the sequence reassociation. -/
theorem reassociateEquiv_val (mac : TeamOpcode.Macros w 8) (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) (x : Evaluator.BoundedReturns (stages.foldr Code.seq (.seq a b)) pub mac s mem ticks burst clock) :
    (reassociateEquiv pub mac stages a b s mem ticks burst clock x).val.val = x.val.val := rfl

/-- Exact bounded sum equality for a finite list of linked source fragments, with
identical post-state and trace costs on both sides of the regrouping. -/
theorem reassociate_boundedWeight (stages : List Code) (a b : Code) (s : Bank w) (mem : Memory w)
    (ticks burst clock : ℕ) :
    boundedWeight pub lib ret fuel (stages.foldr Code.seq (.seq a b)) s mem ticks burst clock =
      boundedWeight pub lib ret fuel (.seq (stages.foldr Code.seq a) b) s mem ticks burst clock := by

  let left := stages.foldr Code.seq (.seq a b)
  let right := Code.seq (stages.foldr Code.seq a) b
  let mac := TeamSiteEvents.macros (w := w) lib fuel
  let charged := reassociateEquiv pub mac stages a b s mem ticks burst clock
  let := Fintype.ofFinite (Evaluator.BoundedReturns left pub mac s mem ticks burst clock)
  let := Fintype.ofFinite (Evaluator.BoundedReturns right pub mac s mem ticks burst clock)
  unfold boundedWeight
  apply Finset.sum_equiv charged (by simp)
  exact fun x _ => reassociate_weight pub lib ret fuel stages a b x.val.property

end FiniteEvaluator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCellsCubeNative

/-! # Charged field path sum of the sparse-cell and cube evaluator

The cube continuation consumes the true post-cell RAM image. The full wide
startup and positive dispatch retain their native cost and read both private
routines at the program counters of the assembled table.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.CellsCube

open VPVNP.BurstRAM RoutingISA RoutingISA.Pins TeamContraction FiniteDiagonal
open scoped BigOperators Classical

variable {w dim b h K d : ℕ} {F : Type*} [Field F] [Fintype F]
variable (X : Cells.Inputs F) (Y : CubePacket.Inputs dim b h K d F) (pub : Arg → Word w)

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared_for (codec : Cells.Codec) (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n codec) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F codec) (Cells.terminals F codec) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i := by
  obtain ⟨paths,accept,limits,val⟩ := prepared_value_for X Y codec pub bank mem n cells cube wide fuel oneWord
  apply Eq.trans (boundedWeight_eq_history_sum pub _ _ _ paths (by decide) accept _) val
  intro es he
  have q := limits es he
  exact ⟨q.cost.trans time,fun e hh => (q.length e hh).trans words,fun e hh => (q.choices e hh).trans choices⟩

/-- All real charged returns of the consecutive validator, report and cube stages
have total field value equal to the three corresponding products. -/
theorem bounded_prepared (bank : Bank w) (mem : Memory w) (n ticks burst clock : ℕ)
    (cells : Cells.Prepared X pub mem n) (cube : CubePacket.Prepared Y pub (X.post mem))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : X.validatorCost pub mem+X.scalarCost+Y.cost ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let f := CellDispatch.Frame.ofMemory pub mem
    boundedWeight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) code bank mem ticks burst clock =
      ((((f.ownedRows mem 0 f.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  bounded_prepared_for X Y pub .dense bank mem n ticks burst clock cells cube wide fuel oneWord time words choices

/-- Execute wide startup and the positive tag before the combined local evaluator.
The total tick limit charges the actual startup, broadcast, selector, sparse
validation, scalar readback and cube lookup. -/
theorem wide_prepared (n : ℕ) {L : Pins.Layout} (fields : ProcessorFields L) (f : BroadcastFrame)
    (bank : Bank w) {pre post after hs loaded mb}
    (startup : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) wideStartup bank
      (Evaluator.processorMemory fields w) pre post after)
    (header : Runs pub (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) readBroadcast post after hs loaded mb)
    (stable : f.Stable (readings loaded)) (positive : (mb f.dst).val ≠ 0)
    (ticks burst clock : ℕ) (cells : Cells.Prepared X pub mb n) (cube : CubePacket.Prepared Y pub (X.post mb))
    (wide : 2*Fintype.card F<w) (fuel : 2*Fintype.card F<CompactMachine.nativeClock n)
    (oneWord : 1≤TeamScales.width n (1/2))
    (time : pre.length+hs.length+2 + (X.validatorCost pub mb+X.scalarCost+Y.cost) ≤ ticks)
    (words : TeamScales.width n (1/2) ≤ burst) (choices : n^25 ≤ clock) :
    let M := Evaluator.processorMachine (dispatchTable wideStartup code) pub
      (TeamSiteEvents.macros (Cells.library F) (CompactMachine.nativeClock n)) bank fields
    letI := Fintype.ofFinite (NativePath M ticks burst clock)
    let localFrame := CellDispatch.Frame.ofMemory pub mb
    (∑ p : NativePath M ticks burst clock,
      weight pub (Cells.library F) (Cells.terminals F) (CompactMachine.nativeClock n) (dispatchTable wideStartup code) bank p.val) =
      ((((localFrame.ownedRows mb 0 localFrame.count).map (fun i => (X.cells i).weight)).prod : ℤ) : F) * X.outputs.prod * ∏ i, Y.scalar i :=
  (positive_native_sum pub _ _ _ code fields f bank startup header stable positive (by decide) _ _ _ (by omega)).trans
    (bounded_prepared X Y pub _ mb n _ _ _ cells cube wide fuel oneWord (by omega) words choices)

end FiniteEvaluator.CellsCube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorMergedValue

/-! # Complete staged field packets and their original owned-cell sums -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Merged

open Crossing Packing Packing.CellAddresses Packing.Inherited CellSparse
open FiniteDiagonal FiniteDiagonal.FieldSiteDirectory
open Cube.Physical Cube.Physical.NativeAssignments Cube.Scatter.Assignment
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0294 (privateWires_append privateStaging_append)

set_option synthInstance.maxSize 2048
set_option maxRecDepth 6000
set_option maxHeartbeats 800000

variable {D M np ns : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {C : Type} (cell : N.Site → C) (c : C) (siteID : N.Site ↪ Fin ns)
  (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np) (state : N.Site → Site)
  (hs : ∀ v, (state v).incoming = incoming N v) (loc : ∀ v, (state v).Local)
  (schema : ∀ v, (state v).Schema) (relative : ∀ v, (state v).RelativeBoxes)
  {F : Type*} [Field F] (values : ℕ → F)

private theorem bits_lookup {a b : ℕ} (u : Fin a → Bool) (v : Fin b → Bool) :
    Inherited.bits u v = lookup (List.ofFn u ++ List.ofFn v) := by
  rw [← List.ofFn_fin_append]
  funext i
  by_cases hi : i < a+b
  · simp only [Inherited.bits,dite_eq_left hi]
    exact (by simpa only [List.append_nil] using lookup_prefix (Fin.append u v) [] ⟨i,hi⟩ :
      lookup (List.ofFn (Fin.append u v)) i = Fin.append u v ⟨i,hi⟩).symm
  · simp [Inherited.bits,hi,CellSparse.lookup]

private theorem observation_guarded (s : Site) (w : ℕ → Bool) :
    (s.observe w).elim 0 (fieldWeight values) = MergeField.guarded values s.directory w := by
  change (if ∀ r ∈ s.rows, r.Valid s.boxes w then s.directory.observations w else none).elim 0 (fieldWeight values) =
    (if ∀ r ∈ s.rows, r.Valid s.boxes w then (s.directory.observations w).elim 0 (fieldWeight values) else 0)
  by_cases pass : ∀ r ∈ s.rows, r.Valid s.boxes w
  · rw [ite_eq_left pass,ite_eq_left pass]
  · rw [ite_eq_right pass,ite_eq_right pass]
    rfl

include hs loc schema relative in
private theorem guarded_product (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (fun v => (state v).size)) → Bool)
    (x : Fin (suppliedSize N cell c) → Bool) :
    let s := site N cell c siteID edgeID portID state
    (s.observe (Inherited.bits (Fin.append g a) x)).elim 0 (fieldWeight values) =
    ∏ v : {v : N.Site // cell v = c}, Placement.siteFactor N cell c siteID edgeID portID state
      (fun _ => fieldWeight values) (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x v a := by
  intro s
  rw [observation_guarded,show s.directory = _ from directory_eq N cell c siteID edgeID portID state,bits_lookup,List.ofFn_fin_append,List.append_assoc]
  let sites := Placement.orderedSites N cell c siteID
  let merged := Placement.cellBoxes N cell c siteID state
  let base := Placement.boxBase N cell c siteID state
  let fac := fun v => Placement.siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values) merged base g x v a
  unfold Placement.packet
  rw [MergeField.guarded_merge]
  have eq : (sites.map (fun v => MergeField.guarded values ⟨merged,
      Placement.siteRows N cell c siteID edgeID portID state base v,[]⟩
      (lookup (bank N cell c (fun u => (state u).size) g a x)))).prod = (sites.map fac).prod := by
    apply congrArg List.prod
    apply List.map_congr_left
    intro v _
    simpa only [List.append_nil] using Placement.guarded_siteRows N cell c siteID edgeID portID state hs g a x values merged base loc
      (fun u r hr => (schema u r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
      (fun u => (relative u.val).reachable _) v []
  have nodup : sites.Nodup := by apply Finset.sort_nodup
  have whole : sites.toFinset = Finset.univ := by apply Finset.sort_toFinset
  exact eq.trans ((List.prod_toFinset fac nodup).symm.trans (congrArg (Finset.prod · fac) whole))

include hs loc schema relative in
/-- The physical private vector includes all incoming copies and bindings.
Eliminating those forced staging lanes gives the product of the original
site tables, at the real incoming words and the guessed inside cables. -/
theorem value_factors (T : N.Tables F)
    (models : ∀ v, (state v).Models N edgeID portID v (hs v) (fieldWeight values) T)
    (x : Fin (suppliedSize N cell c) → Bool) :
    (site N cell c siteID edgeID portID state).value (fieldWeight values) x =
    ∑ g, CellAddresses.factor N cell c edgeID portID T g x := by
  let s := site N cell c siteID edgeID portID state
  let score := fun (b : Fin s.work → Bool) => (s.observe (Inherited.bits b x)).elim 0 (fieldWeight values)
  change (∑ b : Fin s.work → Bool, score b) = _
  refine ((Fin.appendEquiv (α := Bool) (guessedSize N cell c) (siteSize N cell c (fun v => (state v).size))).sum_comp score).symm.trans ?_
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro g _
  refine (Finset.sum_congr rfl (fun a _ => guarded_product N cell c siteID edgeID portID state hs loc schema relative values g a x)).trans ?_
  exact Placement.sum_siteFactor N cell c siteID edgeID portID state (fun _ => fieldWeight values)
    (Placement.cellBoxes N cell c siteID state) (Placement.boxBase N cell c siteID state) g x hs loc
    (fun v r hr => (schema v r hr).1) (Placement.boxBase_fits N cell c siteID state) (Placement.boxBase_read N cell c siteID state)
    (fun v => (relative v.val).reachable _) T models

end FiniteEvaluator.Merged

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalBottomBundleAlive

/-! # Survival of the original physically grouped tile on its independent copies -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.CellEntries.Tracked

open Crossing Packing.Inherited

/-- Transport of a local table when just the external attachment map is rewritten. -/
theorem cast_attach_read {D exp : ℕ} {Team Param Gadget P : Type} [Fintype Team] [Fintype Param]
    {bits : P → ℕ} (N : Network D P bits) (f : P → N.Site) (eq : N.attach=f)
    (t : Tracked Team Param Gadget exp N) (v : N.Site)
    (a : ∀ e : Incident N v, Fin (N.width e.val) → Bool)
    (x : ∀ p : {p : P // f p=v}, Fin (bits p.val) → Bool) :
    (t.castLayout (M:={N with attach:=f}) (by subst f; rfl)).tags v a x =
      t.tags v a (fun p => x ⟨p.val,(congrFun eq p.val).symm.trans p.property⟩) := by
  subst f
  rfl

end Diagonal.CellEntries.Tracked

namespace Packing.DeckGrid.WiredWitness

open Crossing Inherited GridBoxes GridPlacement BottomGridBank CellAddresses Cover TeamContraction
open Diagonal.CellEntries Diagonal.ExternalSew ParseBatch.Prewire
open scoped BigOperators Classical

set_option maxHeartbeats 1800000
variable {R r t pins link inner n g : ℕ} {Edge : Type} [Fintype Edge]
    {G : Wiring R r t pins link inner n Edge} {d : Fin n} {D q depth : ℕ}
    {order : Fin (Fintype.card (Fin q → Deck (depth+2))) ≃ (Fin q → Deck (depth+2))} {state : Fin g}
    (W : WiredWitness G d D q depth order state)
    (position : (Fin q → Deck (depth+2)) → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1})
    {Gadget : Type} (c : Fin q → Deck (depth+2)) {copies : ℕ}

/-- Use the finite-site equality of the actual routed seed table. -/
noncomputable local instance seedDeckEq : DecidableEq (Fin q → Deck (depth+2)) := Classical.decEq _
local notation "width₀" => fun _ : Fin (GridHosts.tileCount q depth) => GridHosts.inputBlockWidth r n q depth
local notation "lane₀" => GridHosts.wiredLane G (GridHosts.tileCount q depth) Fintype.card_pos
local notation "G₀" => W.seedGrouped position
local notation "N₀" => W.routedFine position
local notation "cell₀" => cell position W.route
local notation "H₀" => seedChannelWidth n r q depth

/-- A genuine bundled table is nonzero exactly when every copy passes on
its original private fine wires and the addressed slices of the actual supplied word. -/
theorem bundle_alive_compact (z : Fin copies → W.Hidden position)
    (a : Incident (BottomRepeat.wide G₀ copies) c → Fin (copies*H₀) → Bool)
    (x : ∀ p : Attached (BottomRepeat.wide G₀ copies) c, Fin (copies*width₀ p.val) → Bool) :
    (W.bundle (Gadget := Gadget) position copies z).tags c a x ≠ 0 ↔
      ∀ i : Fin copies, W.seedTags (Gadget := Gadget) position (z i) c (fun e k => a e (finProdFinEquiv (i,k)))
        (argumentWords N₀ cell₀ width₀ order lane₀ (W.seedLane_aligned position) c (fun p k => x p (finProdFinEquiv (i,k)))) ≠ 0 := by
  let attached := (wiredGrid G q depth order position).attach
  have attach_eq : (W.seedGrid position).attach=attached :=
    funext fun p => (W.seedLane_aligned position p).symm
  let part := fun i : Fin copies => (W.seed (Gadget := Gadget) position (z i)).tags c
    (fun e k => a e (finProdFinEquiv (i,k)))
    (fun p _ => x ⟨(lane₀ p.val).1,(GridHosts.wired_aligned G q depth order position p.val).trans p.property⟩
      (finProdFinEquiv (i,(lane₀ p.val).2)))
  change (∏ i, part i) ≠ 0 ↔ _
  simp only [Finset.prod_ne_zero_iff, Finset.mem_univ, forall_const]
  apply forall_congr' fun i => ?_
  apply Iff.of_eq
  apply congrArg (· ≠ 0)
  exact Tracked.cast_attach_read (W.seedGrid position) attached attach_eq
    ⟨W.seedTags (Gadget := Gadget) position (z i),W.seedWords position (z i)⟩ c _ _

end Packing.DeckGrid.WiredWitness

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedOuterInstalledModels

/-! # Field factors on each actual routed subdivision

Both ends of an original cable are staged in the true physical incidence
order. New intermediate sites impose their equality guard. The prior field
models are transported through the original pack and saved placement equalities.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Site.Programs

open Crossing Shortening

variable {D ne np : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} {K : Type*} [Field K]
    (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K)

/-- Equal capacities and occupied ordinals preserve every field model in the new naming. -/
theorem FieldModels.renumber {nf nq : ℕ} (model : FieldModels p edge port s values)
    (next : p.layout.Edge ↪ Fin nf) (ports : P ↪ Fin nq) (cap : nf = ne) (pcap : nq = np)
    (hc : ∀ z, (next z).val = (edge z).val) (hp : ∀ z, (ports z).val = (port z).val) :
    FieldModels p next ports s values := by
  subst nf; subst nq
  obtain rfl : next = edge := DFunLike.ext _ _ fun z => Fin.ext (hc z)
  obtain rfl : ports = port := DFunLike.ext _ _ fun z => Fin.ext (hp z)
  exact model

/-- Reconcile the finite enumeration of nested ports with the enumeration at the outer boundary. -/
theorem FieldModels.changePrivate {D ne np : ℕ} {P : Type} {bits : P → ℕ} {K : Type} [Field K]
    (f g : Fintype P) (p : Pack D P bits K) (edge : p.layout.Edge ↪ Fin ne) (port : P ↪ Fin np)
    (programs : @Site.Programs D P f bits p.layout) (values : ℕ → K)
    (model : @FieldModels D ne np K _ P f bits p edge port programs values) :
    @FieldModels D ne np K _ P g bits p edge port
      (BorderVNP.PackedHistoryCircuit.Normalized.EnrichedOuter.changePrivateInstance p.layout programs) values := by
  obtain rfl : g = f := Subsingleton.elim _ _
  exact model

/-- The genuine subdivision field model follows from the current programs' locality,
even if their initial private fibers have many successful guesses. -/
theorem FieldModels.subdivide {nf : ℕ} (route : p.layout.WireRoutes) (next : (p.layout.subdivide route).Edge ↪ Fin nf)
    (model : FieldModels p edge port s values) :
    let out : Pack D P bits K := ⟨p.layout.subdivide route,p.layout.subdivideTables route p.table⟩
    FieldModels out next port (Subdivision.subdividePrivatePrograms p.layout route edge next port s) values := by
  intro out v
  rcases v with v | j
  · exact ⟨(s v).program.local_retain (model v).1 _ _ ((Subdivision.covers p.layout route v edge next port).castOld (s v).size),
      Subdivision.original_models p.layout route v edge next port p.table (s v).program (s v).size (model v).1
        (fieldWeight values) (model v).2⟩
  · exact ⟨Subdivision.relay_local p.layout route next port j,Subdivision.relay_models p.layout route next port j
      (fieldWeight values) (by simp [fieldWeight]) p.table⟩

end Packing.Inherited.Site.Programs

namespace PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

open Diagonal.ExternalSew Crossing Cover BorderVNP.Epoch BorderVNP.Epoch.Round Shortening Shortening.Adaptive Packing Packing.Inherited PublicCapacity
open scoped Classical BorderVNP.Epoch.Cube
attribute [local instance] portFintype
set_option maxHeartbeats 2000000
set_option maxRecDepth 3000

private theorem model_same {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} {K : Type} [Field K]
    {sh : Shape} {np : ℕ} {p q : Pack D P bits K} (h : p = q) (old : Rows sh p.layout) (port : P ↪ Fin np)
    (s : Site.Programs p.layout) (values : ℕ → K) (model : Site.Programs.FieldModels p old.edge port s values) :
    Site.Programs.FieldModels q (RowTrace.sameRows (congrArg Pack.layout h) old).edge port
      (samePrivatePrograms (congrArg Pack.layout h) s) values := by
  subst q
  exact model

universe u
variable {D m start T : ℕ} [NeZero D] {K P : Type} [Field K] [Fintype P]
    {bits : P → ℕ} {e : PaidIdentity K D m} {S : Normalized.SiteSchedule e} {shape : ℕ → Shape}
    {W : ℕ → Type} [∀ t, Fintype (W t)] {good : ∀ t, State S start P bits shape W t → Prop}
    {deep : S.floor+1+S.drop*T ≤ start} {t : ℕ} {ht : t<T} {V : ℕ → Type} [∀ j, Fintype (V j)] {w : ℕ → ℕ}
    (E : Epoch.{u} deep ht good V w) (rows : E.F.SiteRows)
    {oldCap newCap : ℕ} (oldPort : Port (fan S) P t ↪ Fin oldCap)
    (nextPort : Port (fan S) P (t+1) ↪ Fin newCap) (fieldRows : E.FieldRows rows oldPort nextPort)
    (c : Fin (fan S) → Admissible good t) (old : ∀ j, Site.Programs (c j).val.pack.layout)
    (values : ℕ → K) (childModels : ∀ j, Site.Programs.FieldModels (c j).val.pack (c j).val.rows.edge oldPort (old j) values)

include childModels in
/-- The actual installed inner leaf programs realize the field-valued routed subdivision. -/
theorem installedPrivatePrograms_models (i : Fin (fan S)) :
    Site.Programs.FieldModels (E.view 0 ((E.run c).flat i)).pack (fieldRows.layout.edges 0 ((E.run c).flat i))
      (rows.ports 0) (E.installedPrivatePrograms rows c old i) values := by
  let run := E.run c
  let a := run.initialSites i
  let orig := congrArg Pack.layout (run.originalPack i).symm
  let raw := RowTrace.sameRows orig (c i).val.rows
  let new := raw.siteRoutes a.routes S.radius
  let prior := samePrivatePrograms orig (old i)
  let f₀ := portFintype (k := fan S) (P := P) (b := t)
  let f₁ := portFintype (k := S.fanIn) (P := Port (fan S) P t) (b := 0)
  let port₀ : Port (fan S) P t ↪ Fin (rows.nPort 0) := rows.ports 0
  let sub := Subdivision.subdividePrivatePrograms a.pack.layout (a.routes.routes S.radius) raw.edge new.edge (rows.ports 0)
    (changePrivateInstance _ prior)
  have base := Site.Programs.FieldModels.renumber (c i).val.pack (c i).val.rows.edge oldPort (old i) values
    (childModels i) (c i).val.rows.edge port₀ rfl fieldRows.inputPortCap (fun _ => rfl) fieldRows.inputPorts
  have ho := model_same (run.originalPack i).symm (c i).val.rows port₀ (old i) values base
  have changed := Site.Programs.FieldModels.changePrivate f₀ f₁ a.pack raw.edge port₀ prior values ho
  have hs := Site.Programs.FieldModels.subdivide a.pack raw.edge (rows.ports 0) (changePrivateInstance _ prior) values
    (a.routes.routes S.radius) new.edge changed
  have saved := model_same (congrArg PlacedPack.pack a.realizes.symm) new (rows.ports 0) sub values hs
  exact Site.Programs.FieldModels.renumber (E.view 0 (run.flat i)).pack (E.installedFieldRows c i).edge
    (rows.ports 0) (E.installedPrivatePrograms rows c old i) values saved _ _ (fieldRows.inputCap c) rfl
    (fieldRows.inputRows c i) (fun _ => rfl)

end PackedHistoryCircuit.Normalized.EnrichedOuter.Epoch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedFinalCellRetainedGuard

/-! # A placed guard recovers the birth work and the true incident words

The actual sparse row group contains the terminal site's translated records
and the final cable and port ties. At a fixed cell bank, its checked observations
recover the original site's work and every forced retained and incident lane.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Placement

open Crossing CellAddresses CellSparse
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0364 (site_checked)

variable {D M np ns : ℕ} {P : Type*} [Fintype P] {bits' : P → ℕ}
variable (N : Network D P bits') {Cell : Type} (cell : N.Site → Cell) (c : Cell)
variable (siteID : N.Site ↪ Fin ns) (edgeID : N.Edge ↪ Fin M) (portID : P ↪ Fin np)
variable (state : Site.Programs N)
private abbrev prog := fun v : N.Site => (state v).program
private abbrev sizes := fun v : N.Site => (state v).program.size

/-- A site's successful placed rows are equivalent to one birth work vector,
with the same observation list, whose forced extension and true local input
exactly occupy this site's slice of the original guessed cell bank. -/
theorem checked_site_birth_iff (g : Fin (guessedSize N cell c) → Bool)
    (a : Fin (siteSize N cell c (sizes N state)) → Bool) (x : Fin (suppliedSize N cell c) → Bool)
    (merged : List (List Factor)) (base : N.Site → ℕ) (v : {v : N.Site // cell v=c})
    (loc : (state v.val).birth.Local) (schema : (state v.val).program.Schema)
    (span : base v.val+(state v.val).program.boxes.length ≤ merged.length)
    (get : ∀ j < (state v.val).program.boxes.length, merged.getD (base v.val+j) [] = (state v.val).program.boxes.getD j [])
    (relative : (state v.val).program.RelativeBoxes) (os : List (Bool × Option ℕ)) :
    let L := state v.val
    let inputs := canonical N cell c edgeID portID v g x ∘ Fin.cast L.size
    let z := siteWords N cell c siteID (sizes N state) a v
    let dir := (⟨merged,siteRows N cell c siteID edgeID portID (prog N state) base v,[]⟩ : Directory)
    dir.guardedObservations (lookup (bank N cell c (sizes N state) g a x)) = some os ↔
      ∃ orig : Fin L.birth.work → Bool, L.birth.observe (bits orig (L.retention.readInput inputs)) = some os ∧
        z = Fin.append (L.retention.complete inputs orig) inputs := by
  intro L inputs z dir
  let program := prog N state
  let s := L.program
  let mem := lookup (bank N cell c (sizes N state) g a x)
  let shift := siteBase N cell c siteID (sizes N state) v
  let work : Fin s.work → Bool := fun j => z (Fin.castAdd s.incoming j)
  have tiesSpec : (∀ r ∈ ties N cell c siteID edgeID portID program v, r.Valid merged mem) ↔ z = Fin.append work inputs := by
    have both := ties_valid N cell c siteID edgeID portID program v L.size g a x merged
    constructor
    · intro all
      have same := both.mp all
      funext j
      refine Fin.addCases (fun k => ?_) (fun k => ?_) j
      · exact (Fin.append_left work inputs k).symm
      · rw [Fin.append_right]
        exact congrFun same (Fin.cast L.size k)
    · intro eq
      apply both.mpr
      funext j
      change z (Fin.natAdd s.work (Fin.cast L.size.symm j)) = _
      rw [eq,Fin.append_right]
      simp [inputs]
  have result (placed : z=Fin.append work inputs) :
      s.placedObserve merged shift (base v.val) mem = s.observe (bits work inputs) := by
    rw [s.placed_observe merged shift (base v.val) (fun r hr => (schema r hr).1) span get (relative.reachable shift)]
    apply L.retention.locality loc
    intro j hj
    change j < s.work+L.program.incoming at hj
    rw [bits,dite_eq_left hj]
    exact (site_at N cell c (sizes N state) siteID g a x v ⟨j,hj⟩).trans (congrFun placed ⟨j,hj⟩)
  change (⟨merged,siteRows N cell c siteID edgeID portID program base v,[]⟩ : Directory).guardedObservations mem = _ ↔ _
  rw [site_checked]
  by_cases hz : z=Fin.append work inputs
  · rw [ite_eq_left (tiesSpec.mpr hz)]
    change s.placedObserve merged shift (base v.val) mem = some os ↔ _
    rw [result hz,L.retention.observe_iff loc]
    constructor
    · rintro ⟨orig,birth,complete⟩
      exact ⟨orig,birth,complete ▸ hz⟩
    · rintro ⟨orig,birth,complete⟩
      refine ⟨orig,birth,funext fun j => ?_⟩
      exact (Fin.append_left _ _ j).symm.trans (congrFun complete (Fin.castAdd _ j)).symm
  · rw [ite_eq_right (mt tiesSpec.mp hz)]
    constructor
    · intro bad; cases bad
    · rintro ⟨orig,_,complete⟩
      apply hz.elim
      have eq : work = L.retention.complete inputs orig := funext fun j =>
        (congrFun complete (Fin.castAdd _ j)).trans (Fin.append_left _ _ j)
      exact eq.symm ▸ complete

end Packing.Inherited.Placement

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalStageSavedTags

/-! # The pointwise tagged fibers after a normalized stage's actual dense save -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.Normalized

open Cover Crossing Shortening Adaptive PublicParallel Packing Packing.Inherited Epoch.Round
open Diagonal.CellEntries Diagonal.ExternalSew Site.Programs
open scoped Classical
attribute [local instance] portFintype

set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

/-- Sort the true result cables and transport both the original work predicate and
the tag table to the physical stored state. -/
theorem carryPrivatePrograms_tagModels {D d ne nf np : ℕ} {K Q I Param Gadget : Type}
    [Fintype I] {fin fin' : Fintype Q} {bits : Q → ℕ}
    (p saved : PlacedPack D Q bits K I d) (edge : p.pack.layout.Edge ↪ Fin ne)
    (port : Q ↪ Fin np) (stored : saved = p.dense edge)
    (old : @Site.Programs D Q fin bits p.pack.layout)
    (tags : p.pack.layout.Tables (Entry Param Gadget)) (num : Gadget ↪ ℕ)
    (pred : p.pack.layout.Site → (ℕ → Bool) → Prop)
    (model : @TagModels D ne np Q fin bits Param Gadget p.pack.layout edge port old tags num pred)
    (dest : saved.pack.layout.Edge ↪ Fin nf) (cap : nf = ne)
    (names : HEq dest (CutCircuit.denseRows p.pack.layout edge)) :
    let storage := privateStorage p saved edge stored
    @TagModels D nf np Q fin' bits Param Gadget saved.pack.layout dest port
      (carryPrivatePrograms p saved edge stored (fin' := fin') old) (storage.tables tags) num
      (carryPred (Retains.store storage).site pred) := by
  subst saved
  subst nf
  have enum : fin' = fin := Subsingleton.elim _ _
  subst fin'
  obtain rfl := eq_of_heq names
  let _ := fin
  intro storage v
  let host := (Retains.store storage).site
  have agrees : carryPred host pred v = pred v := by
    funext g
    exact propext (carryPred_old host pred v g)
  rw [agrees]
  exact Site.Lineage.TagModel.dense (⟨p.pack.layout,tags⟩ : Pack D Q bits (Entry Param Gadget)) edge port v
    (old v) _ num (model v)

namespace Program

variable {D m k b exp : ℕ} [NeZero D] {K I P E Team Param Gadget : Type}
    [Field K] [Field E] [Fintype I] [Fintype P] [Fintype Team] [Fintype Param]
    {bits : P → ℕ} {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)] {depth : ℕ → ℕ}
    {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    {e : PaidIdentity K D m} (F : Program (B := B) e view) (store : F.SaveNames) (rows : F.SiteRows)
    (layout : F.SiteModelRows store rows) (y : e.Entry → E)
    (hy : ∀ f : MvPolynomial e.Entry ℤ, MvPolynomial.eval₂Hom (Int.castRingHom K) e.entry f = 0 →
      MvPolynomial.eval₂Hom (Int.castRingHom E) y f = 0) (pos : e.Entry → Gadget) (num : Gadget ↪ ℕ)

/-- Child tags indexed by the same enumeration of original teams as the public replay. -/
abbrev ReplayInput (n : ℕ) (x : A n) : Type := by
  letI : Fintype (Port k Team n) := Replay.batchFinite k Team n
  exact Tracked (Port k Team n) Param Gadget exp (view n x).pack.layout

/-- The public and private normalized updates use the same result histogram, row
injections and second sort. This includes the original work predicate at every retained host. -/
theorem savePrivatePrograms_tagModels (i : Fin b) (c : Fin k → A i.val) (q : (F.stage i c).Index e)
    (input : ∀ j, ReplayInput (k := k) (Team := Team) (Param := Param) (Gadget := Gadget) (exp := exp) (view := view) i.val (c j))
    (old : ∀ j, Site.Programs (view i.val (c j)).pack.layout)
    (pred : ∀ j, (view i.val (c j)).pack.layout.Site → (ℕ → Bool) → Prop)
    (models : ∀ j, TagModels (view i.val (c j)).pack.layout (layout.edges i.val (c j)) (rows.ports i.val)
      (old j) (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team i.val) _ _ _ (input j)) num (pred j)) :
    let st := F.stage i c
    let state := F.advance i c q
    let save := namesStorage F store
    TagModels (view (i.val+1) state).pack.layout (layout.edges (i.val+1) state) (rows.ports (i.val+1))
      (F.savePrivatePrograms store rows (num ∘ pos) i c q old)
      (@Tracked.tags _ _ _ _ _ _ (Replay.batchFinite k Team (i.val+1)) _ _ _
        (DenseReplay.move F y hy pos save i.val i.isLt c input q)) num
      (carryPred ((normalizedStage e st q).trans (Retains.store (save i c q))).site (fun v => pred v.1 v.2)) := by
  intro st state save
  let _ : Fintype (Port k Team i.val) := Replay.batchFinite k Team i.val
  let edge := store.number i c q
  let outPort := rows.ports (i.val+1)
  let fresh := st.privatePrograms e q old (rows.sites i c q) edge outPort (rows.seeds i) (num ∘ pos)
  let atStage := DenseReplay.stageOutput st input e y hy pos q
  let test := carryPred (normalizedStage e st q).site (fun v => pred v.1 v.2)
  have ports {nf : ℕ} (dest : (Fin k × Port k P i.val) ↪ Fin nf)
      (cap : nf = k*rows.nPort i.val)
      (ids : ∀ u, (dest u).val = (Parallel.portRows k (rows.ports i.val) u).val) :
      TagModels (st.result e q).pack.layout edge dest
        (st.privatePrograms e q old (rows.sites i c q) edge dest (rows.seeds i) (num ∘ pos)) atStage.tags num test := by
    subst nf
    obtain rfl : dest = Parallel.portRows k (rows.ports i.val) := DFunLike.ext _ _ fun u => Fin.ext (ids u)
    exact DenseReplay.stage_tagModels st input e y hy pos num q old (rows.sites i c q) edge
      (rows.ports i.val) (rows.seeds i) (fun j => layout.edges i.val (c j)) (layout.inputCap i c)
      (layout.inputRows i c) pred models
  have h := ports outPort (layout.portCap i) (layout.portRows i)
  have saved := carryPrivatePrograms_tagModels (fin' := portFintype (k := k) (P := P) (b := i.val+1)) (st.result e q) (view (i.val+1) state) edge outPort
    (store.stored i c q) fresh atStage.tags num test h (layout.edges _ state) (layout.savedCap i c q)
    (layout.savedRows i c q)
  dsimp only [test] at saved
  rw [carryPred_trans] at saved
  exact saved

end Program
end PackedHistoryCircuit.Normalized

end BorderVNP
end Computability
end OAI

end
