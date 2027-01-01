module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0408B
public import OAI.Computability.BorderVNP.PlaneProof.S0276
public import OAI.Computability.BorderVNP.PlaneProof.S0221
public import OAI.Computability.BorderVNP.PlaneProof.S0406
public import OAI.Computability.BorderVNP.PlaneProof.S0319
public import OAI.Computability.BorderVNP.PlaneProof.S0352
public import OAI.Computability.BorderVNP.PlaneProof.S0140

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalPositiveHeaderSyntax

/-! # Parsing the full physical positive header at its exact reserved width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction.JointHeader

open VPVNP.BurstRAM Cube.Physical Cube.DeclarationBits

/-- The three fields after the positive tag. The cube declaration uses only its
actual upper-triangle spelling. The final bank has one word per team and tally coordinate. -/
@[ext] structure PositiveFields (reserve axes groups cap teams dim tally : ℕ) where
  /-- Padded profile bank read by the geometry guard. -/
  profile : Fin reserve → Bool
  /-- Raw coordinate and all compact row declarations, before semantic checks. -/
  cube : Broadcast axes groups cap
  /-- All transmitted little-endian subtotal bits in row-major order. -/
  subtotals : Fin (teams*dim*tally) → Bool

namespace PositiveFields

variable {reserve axes groups cap teams dim tally : ℕ}
local notation "Fields" => PositiveFields reserve axes groups cap teams dim tally

/-- Full positive-header length including its single branch bit. -/
def width (reserve axes groups cap teams dim tally : ℕ) :=
  1+reserve+Cube.DeclarationBits.length axes groups cap+teams*dim*tally

/-- Raw input bits of this header, before evaluating any guessed field. -/
def bits (p : Fields) : List Bool :=
  true :: (List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals))

theorem bits_length (p : Fields) : p.bits.length = width reserve axes groups cap teams dim tally := by
  simp only [bits,List.length_cons,List.length_append,List.length_ofFn,Cube.DeclarationBits.spelling_length,width]
  omega

private def listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) (j : Fin width) : Bool :=
  xs[j.val]'(j.isLt.trans_eq h.symm)

private theorem ofFn_listWord {width : ℕ} (xs : List Bool) (h : xs.length = width) : List.ofFn (listWord xs h) = xs := by
  subst width
  exact List.ofFn_get xs

private theorem ofFn_wordEquiv (c : Broadcast axes groups cap) :
    List.ofFn (Cube.DeclarationBits.wordEquiv axes groups cap c) = Cube.DeclarationBits.spelling c :=
  ofFn_listWord _ (Cube.DeclarationBits.spelling_length c)

/-- Equal complete physical headers have equal raw profile, cube fields and subtotal bits. -/
theorem bits_injective : Function.Injective (bits (reserve:=reserve) (axes:=axes) (groups:=groups) (cap:=cap)
    (teams:=teams) (dim:=dim) (tally:=tally)) := by
  intro p q h
  have eq := (List.cons.inj h).2
  have cut := List.append_inj eq (by simp)
  have rest := List.append_inj cut.2 (by simp [Cube.DeclarationBits.spelling_length])
  exact PositiveFields.ext (List.ofFn_inj.mp cut.1) (Cube.DeclarationBits.spelling_injective rest.1)
    (List.ofFn_inj.mp rest.2)

/-- Every positive physical header of exactly the specified length has precisely
one raw parse, even when its cube codes or tally numbers are invalid. -/
theorem unique_parse (raw : List Bool) (size : raw.length = width reserve axes groups cap teams dim tally)
    (tag : raw.head? = some true) : ∃! p : Fields, p.bits = raw := by
  cases raw with
  | nil => simp at tag
  | cons first rest =>
    obtain rfl : first = true := by simpa using tag
    let D := Cube.DeclarationBits.length axes groups cap
    let x := rest.take reserve
    let y := (rest.drop reserve).take D
    let z := (rest.drop reserve).drop D
    have len : rest.length = reserve + D + teams*dim*tally := by simp only [List.length_cons,width] at size; dsimp [D]; omega
    have hx : x.length = reserve := by simp [x,len]; omega
    have hy : y.length = D := by simp [y,len]; omega
    have hz : z.length = teams*dim*tally := by simp [z,len]
    let cube := (Cube.DeclarationBits.wordEquiv axes groups cap).symm (listWord y hy)
    let p : Fields := ⟨listWord x hx,cube,listWord z hz⟩
    have hc : Cube.DeclarationBits.spelling cube = y := by
      rw [← ofFn_wordEquiv cube]
      exact (congrArg List.ofFn ((Cube.DeclarationBits.wordEquiv axes groups cap).apply_symm_apply _)).trans
        (ofFn_listWord y hy)
    have whole : p.bits = true :: rest := by
      change true :: (List.ofFn (listWord x hx) ++ (Cube.DeclarationBits.spelling cube ++ List.ofFn (listWord z hz))) = _
      rw [ofFn_listWord,hc,ofFn_listWord]
      simp [x,y,z]
    exact ⟨p,whole,fun q h => bits_injective (h.trans whole.symm)⟩

/-- The actual row-major fields fed to the tally bit decoder. -/
def tallyWords (p : Fields) := splitFields tally (teams*dim) (List.ofFn p.subtotals)

theorem tallyWords_flatten (p : Fields) : p.tallyWords.flatten = List.ofFn p.subtotals :=
  splitFields_flatten tally (teams*dim) _ List.length_ofFn

theorem tallyWords_length (p : Fields) : p.tallyWords.length = teams*dim := by simp [tallyWords,splitFields]

theorem tallyWords_width (p : Fields) : ∀ xs ∈ p.tallyWords, xs.length = tally :=
  splitFields_width tally (teams*dim) _ List.length_ofFn

/-- Read all three fields at the real addresses written by the physical startup copy. -/
theorem copied {w : ℕ} (hw : 0<w) (p : Fields) {mem : Memory w} {dst : ℕ} (h : FlatAt mem dst p.bits) :
    PackedHistoryCircuit.profileRAM mem dst = p.profile ∧
      FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube) ∧
      DiagonalTallyBits.WordsAt mem (dst+1+reserve+Cube.DeclarationBits.length axes groups cap) p.tallyWords := by
  have tail := FlatAt.right (xs:=[true]) (ys:=List.ofFn p.profile ++ (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals)) h
  have dcl : FlatAt mem (dst+1+reserve) (Cube.DeclarationBits.spelling p.cube ++ List.ofFn p.subtotals) := by
    simpa only [List.length_ofFn,List.length_cons,List.length_nil] using tail.right
  refine ⟨?_,dcl.left,?_⟩
  · funext i
    have hi := tail.left ⟨i.val,by simp⟩
    change mem (dst+1+i.val) = DiagonalResidueRAM.word w (List.ofFn p.profile)[i.val].toNat at hi
    simp only [List.getElem_ofFn] at hi
    change decide ((mem (dst+1+i.val)).val=1) = p.profile i
    rw [hi,DiagonalResidueRAM.word_val _ _ ((Bool.toNat_lt _).trans_le (Nat.one_lt_two_pow hw.ne'))]
    cases p.profile i <;> rfl
  · apply fieldsFromFlat hw
    rw [tallyWords_flatten]
    simpa only [Cube.DeclarationBits.spelling_length] using dcl.right

end PositiveFields
end TeamContraction.JointHeader

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportWrites

/-! # Persistent reads from the actual chronological report writes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM RoutingISA DiagonalTallyPacketEmit Packing.BottomReports

/-- One physically contiguous block of report words written by the owner. -/
structure ReportWrite where
  /-- Absolute destination. -/
  address : ℕ
  /-- The actual successive natural scalar values. -/
  data : List ℕ

/-- Consecutive native stores as a numerical memory update. -/
def ReportWrite.apply (s : ReportWrite) (m : ℕ → ℕ) := Writer.write m s.address s.data

/-- Chronological execution of a list of compact write intervals. -/
def applyWrites (m : ℕ → ℕ) (ss : List ReportWrite) := ss.foldl (fun x s => s.apply x) m

/-- The two destination intervals have no shared word. -/
def ReportWrite.apart (s t : ReportWrite) :=
  s.address+s.data.length ≤ t.address ∨ t.address+t.data.length ≤ s.address

/-- Words outside every written range survive the whole report traversal. -/
theorem writes_outside (m : ℕ → ℕ) (ss : List ReportWrite) (a : ℕ)
    (no : ∀ t∈ss, a<t.address ∨ t.address+t.data.length ≤ a) : applyWrites m ss a=m a := by
  induction ss generalizing m with
  | nil => rfl
  | cons t ts ih =>
    change applyWrites (t.apply m) ts a=m a
    rw [ih _ (fun z hz => no z (.tail _ hz))]
    exact Writer.write_outside _ _ _ _ (no _ List.mem_cons_self)

/-- Every block is read back exactly after the whole write plan on disjoint physical intervals. -/
theorem writes_readback (m : ℕ → ℕ) (ss : List ReportWrite) (apart : ss.Pairwise ReportWrite.apart)
    (s : ReportWrite) (mem : s∈ss) :
    CellPacket.WordsAt (applyWrites m ss) s.address s.data := by
  induction ss generalizing m with
  | nil => simp at mem
  | cons t ts ih =>
    obtain ⟨dis,tail⟩ := List.pairwise_cons.mp apart
    rcases List.mem_cons.mp mem with rfl | ht
    · intro i
      change applyWrites (s.apply m) ts (s.address+i.val)=_
      rw [writes_outside _ _ _ (by
        intro u hu
        have h := dis u hu
        have hi := i.isLt
        rcases h with a | b <;> omega)]
      exact Writer.write_read _ _ _ i
    · exact ih (t.apply m) tail ht

private theorem written_as_words (base : ℕ) (values m : ℕ → ℕ) (len : ℕ) :
    written base values m len=Writer.write m base (List.ofFn fun i : Fin len => values i.val) := by
  funext p
  by_cases h : base ≤ p ∧ p<base+len
  · let i : Fin len := ⟨p-base,by omega⟩
    let j : Fin (List.ofFn fun k : Fin len => values k.val).length := ⟨i.val,by simp⟩
    have eq : p=base+i.val := by dsimp [i]; omega
    rw [eq,written_at _ _ _ i.isLt,show base+i.val=base+j.val by rfl,Writer.write_read]
    simp [j]
  · rw [written,ite_eq_right (by omega),Writer.write_outside _ _ _ _ (by simp; omega)]

/-- The actual bit-reference block and the five-word descriptor block of one writer. -/
def operandWrites (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind) : List ReportWrite :=
  [⟨f.refs,List.ofFn fun i : Fin (f.nrefs k) => f.refValue k i.val⟩,
   ⟨f.descriptors,List.ofFn fun i : Fin (5*f.nrows k) => f.field k i.val⟩]

theorem operandWrites_image (f : DiagonalTallyOperandArray.Frame) (k : DiagonalTallyOperandArray.Kind)
    (m : ℕ → ℕ) : f.image k m=applyWrites m (operandWrites f k) := by
  simp only [DiagonalTallyOperandArray.Frame.image,written_as_words,operandWrites,applyWrites,
    List.foldl_cons,List.foldl_nil,ReportWrite.apply]

/-- Chronological outputs for one original retained site. -/
def ReportBundle.writes (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) :=
  [⟨q.packed,TallySidecar.fields b.positions⟩,⟨q.supplement,(b.rows q).flatMap CellSparse.Packet.record⟩] ++
    operandWrites (b.frame l q.toReportCursor q.external) .unary

theorem ReportBundle.writes_image (b : ReportBundle) (l : ReportLayout) (q : LocalReportCursor) (m : ℕ → ℕ) :
    b.image l q m=applyWrites m (b.writes l q) := by
  rw [image,operandWrites_image,writes]
  rfl

/-- The compact memory writes of all bundles in their stable physical order. -/
def bundleWrites (l : ReportLayout) : List ReportBundle → LocalReportCursor → List ReportWrite
  | [],_ => []
  | b::bs,q => b.writes l q ++ bundleWrites l bs (q.advance b)

theorem bundleWrites_image (l : ReportLayout) (bs : List ReportBundle) (q : LocalReportCursor) (m : ℕ → ℕ) :
    bundleImages l bs q m=applyWrites m (bundleWrites l bs q) := by
  induction bs generalizing q m with
  | nil => rfl
  | cons b bs ih =>
    rw [bundleImages,ih,b.writes_image,bundleWrites]
    simp only [applyWrites,List.foldl_append]

/-- Per-cell counter, width and sampled report words after emitting the physical bindings. -/
def ReportCell.finalWrites {l : ReportLayout} (c : ReportCell l) (endCursor : LocalReportCursor) :
    List ReportWrite :=
  [⟨l.counters+2*c.number,[endCursor.previousRows,endCursor.supplement-(l.supplement+c.number*l.supplementStride)]⟩,
   ⟨l.tailWidths+c.number,[endCursor.external-(c.external+c.supplied)]⟩,
   ⟨c.external+c.supplied,c.bits.map Bool.toNat⟩]

/-- True compact layout of the entire cell, including the scalar words in the typed task input. -/
def ReportCell.writes {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) :=
  operandWrites (c.countFrame q) .count ++ bundleWrites l c.bundles (c.localStart q) ++
    c.finalWrites (c.localEnd q)

theorem ReportCell.writes_image {l : ReportLayout} (c : ReportCell l) (q : ReportCursor) (m : ℕ → ℕ) :
    c.image q m=applyWrites m (c.writes q) := by
  simp only [image,finalImage,publishImage,prefixImage,bundleWrites_image,operandWrites_image,
    writes,finalWrites,applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply]
  rfl

/-- Complete chronological plan for the true owned headers. -/
def cellWrites {l : ReportLayout} : List (ReportCell l) → ReportCursor → List ReportWrite
  | [],_ => []
  | c::cs,q => c.writes q ++ cellWrites cs (c.after q)

theorem cellWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    cellImages cs q m=applyWrites m (cellWrites cs q) := by
  induction cs generalizing q m with
  | nil => rfl
  | cons c cs ih =>
    rw [cellImages,ih,c.writes_image,cellWrites]
    simp only [applyWrites,List.foldl_append]

/-- Final dynamic count in the real frame word, after all owned-cell writes. -/
def prepareWrites {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) :=
  cellWrites cs q ++ [⟨l.frame+35,[(cellOperands cs q).length]⟩]

theorem prepareWrites_image {l : ReportLayout} (cs : List (ReportCell l)) (q : ReportCursor) (m : ℕ → ℕ) :
    Function.update (cellImages cs q m) (l.frame+35) (cellOperands cs q).length =
      applyWrites m (prepareWrites cs q) := by
  rw [cellWrites_image,prepareWrites]
  simp only [applyWrites,List.foldl_append,List.foldl_cons,List.foldl_nil,ReportWrite.apply,Writer.write]

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellTeamPreparedPaths

/-! # Live operand words and charged histories through the native private-cell stage -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellPacket.Supplement.Batch

open VPVNP.BurstRAM CellDispatch CompactMachine

variable {w count : ℕ} {Site : Type}

/-- The typed-task producer writes only its compact rows, the global call owner
column and its returned row count. -/
theorem task_published_outside (l : TypedTaskBuilder.Layout) (m : ℕ → ℕ) (a : ℕ) (clear : ¬ l.outputAt a) :
    l.published m a = m a := by
  have frame : a ≠ l.frame+90 := fun h => clear (.inr (.inr h))
  rw [TypedTaskBuilder.Layout.published,Function.update_of_ne frame,l.image_outside m l.cells le_rfl a clear]

/-- Read back any genuine live descriptor, reference, source field or guessed bit
that lies outside all three mutation regions. This holds for every private signed
call outcome and includes every intermediate store of the packet preparation. -/
theorem preserved_after_calls {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    (l : TypedTaskBuilder.Layout) (m m₁ : Memory w) (owned : ℕ → Owned Site)
    (published : readings m₁=l.published (readings m)) (a : ℕ) (clear : ¬ l.outputAt a)
    (outside : ∀ i < count, (owned i).cell.Outside a ∧ (owned i).typed.Outside w a) :
    let patched := written m₁ (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched (fun i => (owned i).typed) count
    (pub 0).val+15 < 2^w →
    (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w →
    ∀ {s es t mf}, Runs pub mac callOwnedCells s mt es t mf → mf a=m a := by
  intro patched mt frame room s es t mf run
  obtain ⟨_,_,_,_,_,done⟩ := directory_decode frame room run
  rw [done]
  have typed : mt a=patched a :=
    TypedBatch.preserve patched (fun i => (owned i).typed) (i:=0) (Nat.zero_le count) a
      (fun i _ hi => (outside i hi).2)
  have patch : patched a=m₁ a :=
    preserve m₁ (fun i => (owned i).cell) (i:=0) (Nat.zero_le count) a (fun i _ hi => (outside i hi).1)
  rw [typed,patch]
  apply Fin.ext
  change readings m₁ a=readings m a
  rw [published,task_published_outside l _ a clear]

/-- Accepted histories of the combined supplemental prepass, real typed initializer
and signed directory calls fit the actual accumulated sparse charge. The private
tape clock and probe width apply separately to every instruction. -/
theorem within_prepared {table controls n : ℕ} {pub : Arg → Word w}
    (routines : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) (owned : ℕ → Owned Site)
    (cells : ℕ → CellInput) (frame : (pub 0).val+92 < 2^w) (pointer : readings m ((pub 0).val+92)+11 < 2^w)
    (width : readings m ((pub 0).val+30)=w) (len : readings m ((pub 0).val+90)=count)
    (base : readings m ((pub 0).val+89)=table) (ctrl : readings m (readings m ((pub 0).val+92)+11)=controls)
    (taskFit : table+7*count ≤ 2^w) (controlFit : controls+4*count ≤ 2^w)
    (init : ∀ i < count, Initial (owned i) table controls i m)
    (alloc : Allocation (pub 0).val table controls count w owned) :
    let rows := fun i => (owned i).typed
    let patched := written m (fun i => (owned i).cell) count
    let mt := TypedBatch.written patched rows count
    let f := Frame.ofMemory pub patched
    let mac := install TypedBatch.cellDriver n routines
    TypedBatch.PlacedRows pub patched rows count n cells → TypedBatch.ControlLayout pub patched rows count →
    f.base+3*f.count ≤ 2^w →
    ∀ bits es, TeamRAM.execute ((prepareArguments.seq callOwnedCells).program.fetch pub mac) ⟨0,s⟩ m bits = some es →
      TeamContraction.Within (nativeCharge owned f mt count) (TeamScales.width n (1/2)) (n^25) es := by
  intro rows patched mt f mac placed control space bits es returned
  obtain ⟨pre,t,prep,cost,flags,_⟩ := prepareArguments_run (pub:=pub) (mac:=mac) s m owned frame pointer width len
    base ctrl taskFit controlFit init alloc
  have ff : Frame.ofMemory pub mt=f := control.survives.1
  have fit : (Frame.ofMemory pub mt).base+3*(Frame.ofMemory pub mt).count ≤ 2^w := ff ▸ space
  have mem := ((CompactBatch.mem_prepared_iff_of (by decide) (by decide) prep
    (mem_choices TypedBatch.cellDriver n routines) (by omega) fit).mp returned).1
  rw [ff] at mem
  obtain ⟨post,hpost,rfl⟩ := Finset.mem_map.mp mem
  have bounded := TypedBatch.directory_within TypedBatch.cellDriver routines placed alloc.typed
    (fun i hi => (init i hi).typedRoom.2) control post hpost
  have ordinary (e : TeamRAM.Event w) (he : e ∈ pre) : e.action.extra ≤ TeamScales.width n (1/2) ∧ e.choices.length ≤ n^25 := by
    have zero := prep.deterministic_extra (by decide) e he
    rw [(flags e he).1]
    exact ⟨by omega,Nat.zero_le _⟩
  change TeamContraction.Within _ _ _ (pre++post)
  refine ⟨?_,fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).1) (bounded.length e),
    fun e he => (List.mem_append.mp he).elim (fun hp => (ordinary e hp).2) (bounded.choices e)⟩
  rw [VPVNP.RAMBuckets.cost_append]
  exact Nat.add_le_add cost bounded.cost

end RoutingISA.CellPacket.Supplement.Batch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingMetadata

/-! # Preserving the actual width, owner and three-word directory images

The native scheduler writes its weights, team totals and owners after the width
array. Cell-bank setup writes at or above the host directory. The three packet
fields sit between the owner array and that directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding

open RoutingISA Tally

/-- Exactly the three ranges read by the metadata stages of the native padding guard. -/
def Pointers.Metadata (P : Pointers) (n d a : ℕ) : Prop :=
  (P.owners ≤ a ∧ a < P.owners+d) ∨
  (P.widths ≤ a ∧ a < P.widths+d^(n+1)*d^(n+1)) ∨
  (P.triples ≤ a ∧ a < P.triples+3*(d^(n+1)*d^(n+1)))

/-- Transfer the three actual native producer readouts through an arbitrary later pass
that leaves these addresses intact. -/
theorem TableReadback.transfer {P : Pointers} {d n : ℕ} {before after sched widths triples : ℕ → ℕ}
    {teams : TeamNative.Layout} {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout}
    (initial : TableReadback P d n before teams sched interval widths pair triples)
    (preserved : ∀ a, P.Metadata n d a → after a = before a) :
    TableReadback P d n after teams sched interval widths pair triples := by
  constructor
  · intro g
    exact (preserved _ (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left g.isLt _⟩)).trans (initial.owner g)
  · intro k hk
    exact (preserved _ (Or.inr (Or.inl ⟨Nat.le_add_right ..,Nat.add_lt_add_left hk _⟩))).trans (initial.width k hk)
  · intro k hk f hf
    exact (preserved _ (Or.inr (Or.inr ⟨by omega,by omega⟩))).trans (initial.fields k hk f hf)

/-- Every addressed padding metadata word precedes the true transmission directory
and lies outside both packet and singleton output reservations. -/
theorem arena_metadata_range (L : CubeArena.Layout) (a : ℕ)
    (hit : (arenaPointers L).Metadata L.n L.header.d a) :
    L.vertexBase ≤ a ∧ a < L.records := by
  have cut : L.vertexBase ≤ L.widthBase := by
    unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
      CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
    omega
  rcases hit with h | h | h
  all_goals
    dsimp only [arenaPointers,CubeArena.Layout.records,CubeArena.Layout.hostDirectory,CubeArena.Layout.pairDirectory,
      CubeArena.Layout.ownerBase,CubeArena.Layout.teamTotals,CubeArena.Layout.groupWeights,
      CubeArena.Layout.powerBase,CubeArena.Layout.ordinalBase,CubeArena.Layout.alphabet] at h ⊢
    simp only [pow_two] at h ⊢
    omega

/-- After real group-weight scheduling, cell-bank installation and packet-directory
construction, all three original readouts coexist at the actual arena addresses. -/
theorem tableReadback_after_pair (L : CubeArena.Layout) {weights : GroupWeights.Layout} {teams : TeamNative.Layout}
    {interval : NativeIntervals.Layout} {pair : PairDirectory.Layout} {cellBanks : CellBanks.Layout}
    {before scheduled directed table : ℕ → ℕ} (count : ℕ)
    (aligned : weights.groups = L.header.d ∧ weights.weights = L.groupWeights ∧ teams.totals = L.teamTotals ∧
      teams.owners = L.ownerBase ∧ interval.widths = L.widthBase ∧ cellBanks.dest = L.hostDirectory ∧ pair.table = L.pairDirectory)
    (widthsKept : ∀ k < L.alphabet^2, before (L.widthBase+k) = directed (interval.widths+k))
    (schedule : GroupWeights.ScheduleResult weights teams before scheduled)
    (image : PairDirectory.Image pair (cellBanks.written scheduled count) pair.count table) :
    TableReadback (arenaPointers L) L.header.d L.n table teams scheduled interval directed pair table := by
  obtain ⟨groups,ws,totals,os,_,cs,ps⟩ := aligned
  have widthsEnd : L.widthBase+L.alphabet^2 ≤ L.groupWeights := by
    unfold CubeArena.Layout.groupWeights CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  have mid : L.groupWeights ≤ L.teamTotals ∧ L.teamTotals ≤ L.ownerBase := by
    dsimp only [CubeArena.Layout.teamTotals,CubeArena.Layout.ownerBase]; omega
  have oh : L.ownerBase+L.header.d ≤ L.pairDirectory := le_rfl
  have ph : L.pairDirectory ≤ L.hostDirectory := Nat.le_add_right ..
  have kept (a : ℕ) (low : a < L.pairDirectory) : table a = scheduled a :=
    (image.outside a (Or.inl (ps ▸ low))).trans
      (cellBanks.written_outside scheduled count a (Or.inl (cs ▸ low.trans_le ph)))
  constructor
  · intro g
    change table (L.ownerBase+g.val) = _
    rw [os]
    exact kept _ ((Nat.add_lt_add_left g.isLt _).trans_le oh)
  · intro k hk
    change table (L.widthBase+k) = _
    change k < L.alphabet*L.alphabet at hk
    rw [← pow_two] at hk
    have low := (Nat.add_lt_add_left hk L.widthBase).trans_le widthsEnd
    rw [kept _ (low.trans_le (mid.1.trans (mid.2.trans ((Nat.le_add_right _ _).trans oh))))]
    apply (schedule.other _ ?_ ?_ ?_).trans (widthsKept k hk)
    · intro u _; rw [ws]; omega
    · intro j; rw [totals]; omega
    · intro u _; rw [os]; omega
  · intro k _ f _
    rw [ps]; rfl

/-- Between the native directed-interval return and the greedy scheduler, the powers
install and both declaration stages leave all occupied-width words intact. -/
theorem widths_after_prepare (L : CubeArena.Layout) (directed : ℕ → ℕ) (broadcast k : ℕ)
    (hk : k < L.alphabet^2) :
    (L.header.decoder broadcast).finalImage
      (L.header.image L.n (selectorWidth L.n L.K L.h)
        (CubePowers.image L.header.d L.powerBase (L.n+1) directed)) (L.widthBase+k) = directed (L.widthBase+k) := by
  have start : L.header.packetBase ≤ L.widthBase := by
    have packet : L.header.packetBase ≤ L.packetEnd := Nat.le_add_right ..
    have single : L.packetEnd ≤ L.singleBank := by unfold CubeArena.Layout.singleBank; omega
    have pub : L.vertexBase ≤ L.widthBase := by
      unfold CubeArena.Layout.widthBase CubeArena.Layout.dataMean CubeArena.Layout.cableMean
        CubeArena.Layout.demands CubeArena.Layout.nodes CubeArena.Layout.heads CubeArena.Layout.publicBase
      omega
    exact packet.trans (single.trans (L.separated.2.1.trans pub))
  change L.header.header+13+2*L.header.entries+L.header.a ≤ L.widthBase at start
  rw [HeaderDecode.Layout.finalOutside _ _ (by change _ ≠ L.header.header+5; omega)
    (Or.inr (by change L.header.header+13+L.header.entries+(L.header.decoder broadcast).entries ≤ _;
                 have eq : (L.header.decoder broadcast).entries=L.header.entries := rfl; rw [eq]; omega))
    (Or.inr (by change L.header.header+13+2*L.header.entries+L.header.a ≤ _; omega))]
  have upper : L.widthBase+k < L.powerBase := by unfold CubeArena.Layout.powerBase CubeArena.Layout.ordinalBase; omega
  simp [CubeHeaderInstall.Inputs.image,CubePowers.image,show ¬L.widthBase+k < L.header.header+13 by omega,upper.not_ge]

end Cube.Padding

end BorderVNP
end Computability
end OAI

end
