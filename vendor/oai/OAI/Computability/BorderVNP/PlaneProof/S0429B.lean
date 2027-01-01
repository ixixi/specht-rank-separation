module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0412
public import OAI.Computability.BorderVNP.PlaneProof.S0370
public import OAI.Computability.BorderVNP.PlaneProof.S0423B
public import OAI.Computability.BorderVNP.PlaneProof.S0299
public import OAI.Computability.BorderVNP.PlaneProof.S0270
public import OAI.Computability.BorderVNP.PlaneProof.S0284
public import OAI.Computability.BorderVNP.PlaneProof.S0361
public import OAI.Computability.BorderVNP.PlaneProof.S0320

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeScatterRawPayload

/-! # Recovering the common payload from raw received prefixes and native returns -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP BurstRAM MotifBase Diagonal.Layout RoutingISA RoutingISA.Transmission Routing
open BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Scatter BorderVNP.Cube.TeamRows

variable {R r t d link inner n w : ℕ} {Edge : Type} {G : Wiring R r t d link inner n Edge}
variable {pin : Fin d → Bool} {ext : Exterior R r link → Bool} {L : WireLayout (R+1) r link}
variable {D : Packing.Directory.Layout} {pp lp : ℕ → ℕ × ℕ} {owner : ℕ → Fin (R+1)} {origin stride : ℕ}
variable {H : Fin (R+1) → TeamHistory w} {pins : Fin (R+1) → Pins.Layout}
variable {a q blocks K h b s : ℕ}
variable {f : ReturnedDelivery G pin ext L D pp lp owner origin stride H pins} {g : SharedRows.Layout}
variable {src : Fin (R+1) → ℕ → ℕ} {decl : LengthDeclaration a q} {group : Fin q → Fin (R+1)} {anchor : Fin (R+1)}

/-- The actual lower-owner visits identify all selector words. Their declaration checkers and
native column/minimum instructions then force a unique interpretation of the raw deliveries,
including all rows with two groups on one team. No selector tuple is an input. -/
theorem SharedWriters.decode_raw_scheduled (writer : SharedWriters f g src)
    (frame : SymbolFrame g (src anchor) blocks K h decl group)
    {pub : Fin (R+1) → Arg → Word w} {mac : Fin (R+1) → TeamOpcode.Macros w 8}
    (scans : RawScans group pub mac decl (fun sym => (f.receivedRows g group sym).take
      (rowSelectorBits a q blocks K h decl.1 (Sym2.mk sym.val.1 sym.val.2))) blocks b h K s) (labels : q^(a+1) ≤ 2^w)
    (packets : Cube.Physical.Owned.packetTrials a q blocks*(h*s) < 2^w) (cap : declarationCap a q blocks b h s < 2^w)
    (dyn : HeaderDecode.Layout) {p : Arg → Word w} {mc : TeamOpcode.Macros w 8}
    {reg : Bank w} {m : Memory w} {es u mu fs t' mt}
    (decode : Runs p mc HeaderDecode.program reg m es u mu) (minimum : Runs p mc CubeLengths.minimum u mu fs t' mt)
    (fits : HeaderDecode.Fits dyn w) (atFrame : HeaderDecode.AtFrame dyn (readings p) (readings m))
    (primary : readings p 0+63 < 2^w) (header : dyn.header+12 < 2^w) (totalsRoom : dyn.totals+dyn.a ≤ 2^w)
    (separate : dyn.dense+dyn.entries ≤ dyn.totals ∨ dyn.totals+dyn.a ≤ dyn.dense)
    (sumRoom : dyn.d*dyn.d*dyn.cap < 2^w) (radix : dyn.d = q) (axes : dyn.a = a+1) :
    let l := CubeLengths.layout (readings p) (readings mu)
    CubeLengths.Fits w (readings p) (readings mu) → l.claimed = dyn.dense → l.totals = dyn.totals →
      l.coordinates = dyn.a → l.chosen = decl.1.val → CubeLengths.StoredRows (readings mu) l.claimed decl.2 →
      (∃! x : DeclaredShared blocks b h K s decl, sharedWords decl x = f.receivedRows g group) ∧
        ∀ j : Fin (a+1), readings mu (l.totals+j.val) = ∑ row, decl.2 row j := by
  obtain ⟨select,⟨words,⟨checked⟩⟩,_⟩ := scans.recover
  exact writer.decode_scheduled frame select words checked labels packets cap dyn decode minimum fits atFrame
    primary header totalsRoom separate sumRoom radix axes

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorTaskReadback

/-! # Finite cube words across the three physical task writers

The report counters follow the immutable cube deck. Report guesses occupy
the cell input banks, and supplemental descriptor patches occupy the earlier
sorted geometry. The typed task table follows the deck and publishes its
count at primary word 90. These addresses give exact readback of the earlier
cube operands after all three writes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.TaskReadback

open VPVNP.BurstRAM RoutingISA
open CellPacket.Supplement

variable {w n b h K s : ℕ} {F : Type*} [Fintype F]
variable (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)

/-- The three possible address regions of a lookup input in the actual allocation. -/
def located (frame packet cell deck stop addr : ℕ) : Prop :=
  (∃ j ∈ CubePacket.frameWords, addr=frame+j) ∨
  (packet ≤ addr ∧ addr < cell) ∨ (deck ≤ addr ∧ addr < stop)

/-- The task writers occupy the sorted geometry, received cell suffixes, and
post-deck work space at their actual source and output addresses. -/
structure Placement (pub : Arg → Word w) (Y : CubePacket.Inputs n b h K s F)
    (reports : Reports.Layout) (rows : List Reports.Row) (tasks : TypedTaskBuilder.Layout)
    (supp : ℕ → Batch.Cell) (count packet cell deck stop : ℕ) : Prop where
  frame : tasks.frame=(pub 0).val
  ordered : (pub 0).val+112 ≤ packet ∧ packet ≤ cell ∧ cell ≤ deck ∧ deck ≤ stop
  operands : ∀ a, CubePacket.ReadAt Y pub a → located (pub 0).val packet cell deck stop a
  reportCounts : stop ≤ reports.tails ∧ stop ≤ reports.counters
  reportBits : ∀ row∈rows, cell ≤ row.start ∧ row.start+row.bits.length ≤ deck
  outputs : stop ≤ tasks.calls ∧ stop ≤ tasks.tasks
  patch : ∀ i < count, (pub 0).val+112 ≤ (supp i).layout.tail ∧ (supp i).layout.tail+12 ≤ packet ∧ stop ≤ (supp i).layout.merged

variable {reports : Reports.Layout} {rows : List Reports.Row} {tasks : TypedTaskBuilder.Layout}
variable {supp : ℕ → Batch.Cell} {count packet cell deck stop : ℕ}
variable (placed : Placement pub Y reports rows tasks supp count packet cell deck stop)

omit [Fintype F] in
include placed in
/-- Every actual input word avoids the three report counters, the guessed tail,
the task writer, and all supplemental patches. -/
theorem outside (a : ℕ) (read : CubePacket.ReadAt Y pub a) :
    (∀ row∈rows, row.Outside reports a) ∧ ¬tasks.outputAt a ∧ (∀ i < count, (supp i).Outside a) := by
  obtain ⟨frameBefore,packetBefore,cellBefore,deckBefore⟩ := placed.ordered
  obtain ⟨tails,counters⟩ := placed.reportCounts
  obtain ⟨calls,taskStart⟩ := placed.outputs
  have address := placed.operands a read
  have facts : a < stop ∧ a≠tasks.frame+90 ∧ (a < cell ∨ deck ≤ a) ∧
      (a < (pub 0).val+112 ∨ packet ≤ a) := by
    rw [placed.frame]
    rcases address with ⟨j,hj,rfl⟩|⟨lo,hi⟩|⟨lo,hi⟩
    · simp only [CubePacket.frameWords,List.mem_cons,List.not_mem_nil,or_false] at hj
      omega
    · omega
    · omega
  refine ⟨?_,?_,?_⟩
  · intro row inRows
    obtain ⟨lo,hi⟩ := placed.reportBits row inRows
    unfold Reports.Row.Outside
    omega
  · rintro (⟨lo,_⟩|⟨i,hi,ha⟩|ha)
    · omega
    · dsimp only [TypedTaskBuilder.Layout.call] at ha
      omega
    · exact facts.2.1 ha
  · intro i hi
    obtain ⟨lo,upper,merged⟩ := placed.patch i hi
    unfold Batch.Cell.Outside Outside
    omega

include placed in
/-- The three actual output memories preserve every dynamic lookup precondition,
including selector-indexed recipes, after the native task preparations. -/
theorem prepared {m first second : Memory w} (original : CubePacket.Prepared Y pub m)
    (bits : readings first=Reports.image reports rows (readings m))
    (built : readings second=tasks.published (readings first)) :
    CubePacket.Prepared Y pub (Batch.written second supp count) := by
  apply CubePacket.Prepared.transfer Y original
  intro a read
  obtain ⟨re,ta,su⟩ := outside pub Y placed a read
  rw [Batch.preserve second supp (i:=0) (Nat.zero_le _) a (fun i _ hi => su i hi)]
  apply Fin.ext
  change readings second a=readings m a
  rw [built,TypedTaskBuilder.Layout.published,Function.update_of_ne (fun eq => ta (Or.inr (Or.inr eq))),
    tasks.image_outside _ _ le_rfl _ ta,bits,Reports.image_outside _ _ _ re]

end FiniteEvaluator.TaskReadback

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsInverse

/-! # Recovering every actual finite report-preparation branch

Replay an arbitrary observed tape with trailing padding. The deterministic
clocked traversal consumes exactly the declared scalar positions and ends at
the same memory and bank. The physical bit-major matrix is uniquely readable
from those bits, including the empty case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA DiagonalResidueRAM TeamRAM

/-- Required number of fresh bits in all the owned rows. -/
def capacity (rows : List Row) := (rows.flatMap Row.bits).length

/-- Split a chronological choice stream at the actual row boundaries. -/
def rebit : List Row → List Bool → List Row
  | [],_ => []
  | r::rs,t => {r with bits := t.take r.bits.length} :: rebit rs (t.drop r.bits.length)

@[simp] theorem rebit_length (rows : List Row) (t : List Bool) : (rebit rows t).length=rows.length := by
  induction rows generalizing t <;> simp [rebit, *]

/-- Shapes and addresses of two row records coincide. -/
def Row.SameShape (a b : Row) :=
  a.number=b.number ∧ a.base=b.base ∧ a.canonical=b.canonical ∧ a.bits.length=b.bits.length

private theorem capacity_cons (r : Row) (rs : List Row) : capacity (r::rs)=r.bits.length+capacity rs := by
  simp [capacity]

/-- All physical report cost is constant per row plus six ticks per supplied bit. -/
theorem ticks_eq (rows : List Row) :
    ticks rows=1+rows.length*(beginCell.slots+publish.slots+7)+6*capacity rows := by
  induction rows with
  | nil => simp [ticks,capacity]
  | cons r rs ih => rw [ticks,ih,capacity_cons,List.length_cons]; ring

private theorem shape (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length)
    (i : Fin rs.length) : rs[i].SameShape ((rebit rs t)[i.val]'(by simp)) := by
  induction rs generalizing t with
  | nil => exact Fin.elim0 i
  | cons r rs ih =>
    rw [capacity_cons] at room
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rebit,Row.SameShape,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    · exact ih (t.drop r.bits.length) (by simp [List.length_drop]; omega) j

private theorem bits_rebit (rs : List Row) (t : List Bool) :
    (rebit rs t).flatMap Row.bits = t.take (capacity rs) := by
  induction rs generalizing t with
  | nil => simp [rebit,capacity]
  | cons r rs ih => simp only [rebit,List.flatMap_cons,capacity_cons,ih,List.take_add]

private theorem shape_ticks {rs : List Row} {t : List Bool} (room : capacity rs ≤ t.length) :
    ticks (rebit rs t)=ticks rs := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    simp only [rebit,ticks,List.length_take_of_le (by omega : r.bits.length ≤ t.length)]
    rw [ih (by simp [List.length_drop]; omega)]

private theorem rebit_exact (rs : List Row) (t : List Bool) (room : capacity rs ≤ t.length) :
    rebit rs ((rebit rs t).flatMap Row.bits) = rebit rs t := by
  induction rs generalizing t with
  | nil => rfl
  | cons r rs ih =>
    rw [capacity_cons] at room
    let first := t.take r.bits.length
    let rest := t.drop r.bits.length
    let bs := (rebit rs rest).flatMap Row.bits
    have len : first.length=r.bits.length := List.length_take_of_le (by omega)
    have tk : (first++bs).take r.bits.length=first := by simpa only [len] using (List.take_left (l₁:=first) (l₂:=bs))
    have dr : (first++bs).drop r.bits.length=bs := by simpa only [len] using (List.drop_left (l₁:=first) (l₂:=bs))
    change {r with bits := (first++bs).take r.bits.length}::rebit rs ((first++bs).drop r.bits.length) = _
    rw [tk,dr,ih (t:=rest) (by simp [rest,List.length_drop]; omega)]
    rfl

private theorem rebit_inputs {w : ℕ} (l : Layout) (p : ℕ) (rows : List Row) (m : ℕ → ℕ) (t : List Bool)
    (long : capacity rows ≤ t.length) (headers : ∀ i : Fin rows.length, rows[i].Stored (p+6*i.val) m)
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (p+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (p+6*j.val+k.val)) :
    Inputs l w (rebit rows t) p m := by
  apply inputs_from_stored
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,_⟩ := shape rows t long j
    have hr := headers j
    exact ⟨hr.1.trans hn,hr.2.1.trans hb,hr.2.2.trans hc⟩
  · intro i
    let j : Fin rows.length := Fin.cast (rebit_length rows t) i
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long j
    have hr := room j
    change (rebit rows t)[j.val].Fits l w (p+6*j.val)
    simpa only [Row.Fits,Row.start,← hn,← hb,← hc,← hl] using hr
  · intro i j lt k
    let a := Fin.cast (rebit_length rows t) i
    let b := Fin.cast (rebit_length rows t) j
    obtain ⟨hn,hb,hc,hl⟩ := shape rows t long a
    have old := apart a b lt k
    change (rebit rows t)[a.val].Outside l (p+6*b.val+k.val)
    simpa only [Row.Outside,Row.start,← hn,← hb,← hc,← hl] using old

/-- Exhaustive inverse for any real report-preparation run. Both the physical
memory image and native trace cost are forced by its exact observed choice
string. Only initial headers, numerical bounds and actual write separation
are needed. -/
theorem prepare_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (l : Layout) (rows : List Row) (ptr : (pub 0).val=l.frame) (seed : l.Seed rows.length (readings m))
    (frame : l.frame+92 < 2^w) (control : l.control+27 < 2^w) (space : l.headers+6*rows.length < 2^w)
    (headers : ∀ i : Fin rows.length, rows[i].Stored (l.headers+6*i.val) (readings m))
    (room : ∀ i : Fin rows.length, rows[i].Fits l w (l.headers+6*i.val))
    (apart : ∀ i j : Fin rows.length, i<j → ∀ k : Fin 3, rows[i].Outside l (l.headers+6*j.val+k.val))
    {es u mu} (run : Runs pub mac prepareReports s m es u mu) :
    let choices := es.flatMap Event.choices
    choices.length=capacity rows ∧ TraceOK es choices es.length ∧ traceCost es ≤ setup.slots+ticks rows ∧
      readings mu=image l (rebit rows choices) (readings m) := by
  intro choices
  let t := choices++List.replicate (capacity rows) false
  have long : capacity rows ≤ t.length := by simp [t]
  let fresh := rebit rows t
  have length : fresh.length=rows.length := rebit_length ..
  have input := rebit_inputs l l.headers rows (readings m) t long headers room apart
  obtain ⟨fs,v,mv,rr,tr,cost,mem⟩ := prepare_run pub mac s m l fresh ptr (length ▸ seed) frame control (length ▸ space) input
  have tape : choices++List.replicate (capacity rows) false=(fs.flatMap Event.choices)++t.drop (capacity rows) := by
    rw [tr.2.1,bits_rebit]
    exact (List.take_append_drop _ t).symm
  obtain ⟨rfl,rfl,rfl⟩ := unique_returns (c:=prepareReports) (by decide) run rr tape
  have chosen : choices=fresh.flatMap Row.bits := tr.2.1
  refine ⟨?_,?_,?_,?_⟩
  · rw [chosen,bits_rebit,List.length_take_of_le long]
  · exact ⟨rfl,rfl,tr.2.2⟩
  · exact cost.trans_eq (congrArg (setup.slots+·) (shape_ticks long))
  · rw [chosen,rebit_exact rows t long]
    exact mem

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0284 (reportBits_eq)

/-- Every physical bit stream of the prescribed length is the bit-major encoding
of exactly one field report matrix, even at zero width. -/
theorem decode_unique (F : Type*) [Fintype F] (digits : ℕ) (bs : List Bool) (hlen : bs.length=digits*Fintype.card F) :
    ∃! c : Fin (Fintype.card F) → Fin digits → Bool, FiniteScalarRounds.stream F c=bs := by
  let get := fun j : Fin (digits*Fintype.card F) => bs[j.val]'(by rw [hlen]; exact j.isLt)
  let c := fun (v : Fin (Fintype.card F)) (i : Fin digits) => get (finProdFinEquiv (i,v))
  have formula (r : Fin (Fintype.card F) → Fin digits → Bool) :
      FiniteScalarRounds.stream F r = List.ofFn fun j : Fin (digits*Fintype.card F) =>
        r (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1 := reportBits_eq r
  have read (r : Fin (Fintype.card F) → Fin digits → Bool) (h : FiniteScalarRounds.stream F r=bs) :
      ∀ i v, r v i=c v i := by
    rw [formula] at h
    intro i v
    let j := finProdFinEquiv (i,v)
    have hj := congrArg (fun l : List Bool => l[j.val]?) h
    rw [List.getElem?_ofFn,dite_eq_left j.isLt,List.getElem?_eq_getElem (by rw [hlen]; exact j.isLt)] at hj
    exact (congrArg (fun p : Fin digits × Fin (Fintype.card F) => r p.2 p.1) (finProdFinEquiv.symm_apply_apply (i,v))).symm.trans
      (Option.some.inj hj)
  refine ⟨c,?_,fun r h => funext fun v => funext fun i => read r h i v⟩
  change FiniteScalarRounds.stream F c=bs
  rw [formula]
  have eq : (fun j : Fin (digits*Fintype.card F) => c (finProdFinEquiv.symm j).2 (finProdFinEquiv.symm j).1)=get := by
    funext j
    exact congrArg get (finProdFinEquiv.apply_symm_apply j)
  rw [eq]
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ h₂
  rw [List.getElem_ofFn]

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorPrepareReportsReady

/-! # Constructing the finite-cell evaluator input after the real supplemental splice

The physical seven-word task rows and four-word controls select the owned
packets. The splice rewrites their descriptor intervals. Its counter inputs
are zero on finite-only cells. The proof obtains source storage and ownership
from these physical rows and uses the same chronological supplied scalar bits
for the validator and scalar stages.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteEvaluator.Reports

open VPVNP.BurstRAM RoutingISA RoutingISA.CompactMachine RoutingISA.TypedTaskBuilder
open RoutingISA.CellPacket RoutingISA.CellPacket.Supplement TeamRAM
open scoped Classical

variable {Site : Type} {F : Type*} [Fintype F]

/-- The concrete evaluator inputs obtained from the owned packet table and
the actual scalar report matrices. A global cell selects its packet by its
true local rank in the ownership scan. -/
noncomputable def inputs (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool) :
    Cells.Inputs F where
  layout := l
  publicMem := raw
  rows i := ⟨(owned i).typed,globalCell l raw i,supplied i,FiniteScalarRounds.stream F (claims i)⟩
  cells i := TypedBatch.cellInput (owned (l.before raw i)).placed
  digits := digits
  claim := claims

/-- The sparse splice only touches its own merged-count and descriptor words.
These public frame, control, tail and call addresses must survive it. -/
def MetaOutside (l : TypedTaskBuilder.Layout) (count : ℕ) (owned : ℕ → Supplement.Batch.Owned Site) : Prop :=
  ∀ j < count,
    (∀ k < 112, (owned j).cell.Outside (l.frame+k)) ∧
    (∀ k < 8, (owned j).cell.Outside (l.control+k)) ∧
    (∀ k < l.cells, (owned j).cell.Outside (l.tails+k) ∧ (owned j).cell.Outside (l.call k))

/-- All conditions of the actual two-call finite cell program after the
supplemental initializer. The true task and source storage conditions follow
from its proved physical readback, and each globally owned call is matched to
its task through the ownership scan. -/
theorem prepared_after_splice {w n controls : ℕ} (pub : Arg → Word w) (m : Memory w)
    (l : TypedTaskBuilder.Layout) (raw : ℕ → ℕ) (owned : ℕ → Supplement.Batch.Owned Site)
    (supplied : ℕ → List Bool) (digits : ℕ → ℕ) (claims : ∀ i, FiniteScalarRounds.Index F → Fin (digits i) → Bool)
    (ptr : (pub 0).val=l.frame) (fields : l.Fields (readings m))
    (width : (m (l.frame+30)).val=w) (num : (m (l.frame+90)).val=l.before raw l.cells)
    (room : l.Room raw w) (arena : l.Arenas raw w (fun i => (owned i).typed))
    (control : l.SourceRange l.control 8) (tails : l.SourceRange l.tails l.cells)
    (initial : ∀ i < l.before raw l.cells, Supplement.Batch.Initial (owned i) l.tasks controls i m)
    (alloc : Supplement.Batch.Allocation l.frame l.tasks controls (l.before raw l.cells) w owned)
    (apart : MetaOutside l (l.before raw l.cells) owned)
    (owner : ∀ c < l.cells, (m (l.call c)).val=l.owner raw c)
    (call : ∀ i < l.before raw l.cells, (owned i).callRow=l.call (globalCell l raw i))
    (zero : ∀ i < l.before raw l.cells, (owned i).extra=[])
    (bank : ∀ i < l.before raw l.cells, (owned i).placed.external=supplied i++FiniteScalarRounds.stream F (claims i))
    (tail : ∀ i < l.before raw l.cells, (m (l.tails+globalCell l raw i)).val=(FiniteScalarRounds.stream F (claims i)).length)
    (scalar : ∀ i < l.before raw l.cells, 2*digits i*Fintype.card F < nativeClock n)
    (cap : ∀ i < l.before raw l.cells, ((owned i).typed.cell.burst w).length ≤ TeamScales.width n (1/2))
    (legal : ∀ i < l.before raw l.cells, (owned i).placed.directory.ProfileWidths ∧
      TypedBatch.cellClock w (TypedBatch.cellInput (owned i).placed) ≤ n^25) :
    Cells.Prepared (inputs l raw owned supplied digits claims) pub
      (Supplement.Batch.written m (fun i => (owned i).cell) (l.before raw l.cells)) n := by
  let count := l.before raw l.cells
  let cs := fun i => (owned i).cell
  let mt := Supplement.Batch.written m cs count
  have keep (a : ℕ) (h : ∀ j < count, (owned j).cell.Outside a) : (mt a).val=(m a).val :=
    congrArg Fin.val (Supplement.Batch.preserve m cs (i:=0) (Nat.zero_le _) a (fun j _ hj => h j hj))
  have outer (j : ℕ) (h : j < 112) := keep (l.frame+j) (fun i hi => (apart i hi).1 j h)
  have inner (j : ℕ) (h : j < 8) := keep (l.control+j) (fun i hi => (apart i hi).2.1 j h)
  have frame : l.Fields (readings mt) := by
    constructor
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.outer
      exact ⟨(outer 0 (by decide)).trans a,(outer 7 (by decide)).trans b,(outer 14 (by decide)).trans c,
        (outer 15 (by decide)).trans d,(outer 72 (by decide)).trans e,(outer 87 (by decide)).trans f,
        (outer 89 (by decide)).trans g,(outer 92 (by decide)).trans h⟩
    · obtain ⟨a,b,c,d,e,f,g,h⟩ := fields.header
      exact ⟨(inner 0 (by decide)).trans a,(inner 1 (by decide)).trans b,(inner 2 (by decide)).trans c,
        (inner 3 (by decide)).trans d,(inner 4 (by decide)).trans e,(inner 5 (by decide)).trans f,
        (inner 6 (by decide)).trans g,(inner 7 (by decide)).trans h⟩
  have dispatch : CellDispatch.Frame.ofMemory pub mt=⟨l.team,l.calls,l.cells⟩ := by
    unfold CellDispatch.Frame.ofMemory
    rw [ptr]
    congr 1
    · exact frame.outer.1
    · exact frame.outer.2.2.1
    · exact frame.outer.2.2.2.1
  have cellAddr (i : ℕ) : (CellDispatch.Frame.ofMemory pub mt).address i=l.call i := by
    rw [dispatch]
    simp [CellDispatch.Frame.address,TypedTaskBuilder.Layout.call,Nat.mul_comm,Nat.add_comm]
  have owns (i : ℕ) (hi : i < l.cells) (hm : (mt (l.call i)).val=l.team) : l.owner raw i=l.team :=
    (owner i hi).symm.trans ((keep (l.call i) (fun j hj => ((apart j hj).2.2 i hi).2)).symm.trans hm)
  change Cells.Prepared (inputs l raw owned supplied digits claims) pub mt n
  refine ⟨ptr,frame,(outer 30 (by decide)).trans width,(outer 90 (by decide)).trans num,
    room,arena,control,tails,fun _ _ => rfl,?_,?_,bank,?_,fun _ _ => rfl,scalar,?_,?_⟩
  · intro i hi
    exact Supplement.Batch.task_row m cs (owned i).typed (initial i hi).taskRow (fun k hk j hj => alloc.taskRows i hi k hk j hj)
  · intro i hi
    have init := initial i hi
    apply Supplement.Batch.typed_stored m cs hi (owned i).placed (owned i).geometry (owned i).callRow
      (owned i).extra rfl init.report init.prefixEnd init.stored init.mergeRoom init.original init.separateCount
    · exact alloc.originals i hi
    · exact alloc.patched i hi
  · intro i hi
    have bound := (global_spec l raw hi).1
    exact (keep _ (fun j hj => ((apart j hj).2.2 _ bound).1)).trans (tail i hi)
  · refine ⟨?_,cap⟩
    intro i hi hm
    rw [cellAddr] at hm ⊢
    rw [dispatch] at hi hm
    have own := owns i hi hm
    let rank := l.before raw i
    have rk : rank < count := l.before_strict raw hi own
    refine ⟨rank,rk,(call rank rk).trans (congrArg l.call (global_at l raw hi own)),?_⟩
    change (Supplement.task (owned rank).layout (owned rank).placed (owned rank).geometry (owned rank).extra).payload =
      CellSparse.Packet.input (owned rank).placed.directory (owned rank).placed.privateWires (owned rank).placed.external
    rw [Supplement.payload_eq,zero rank rk,List.append_nil]
    rfl
  · intro i hi hm
    rw [cellAddr] at hm
    rw [dispatch] at hi hm
    exact legal (l.before raw i) (l.before_strict raw hi (owns i hi hm))

end FiniteEvaluator.Reports

end BorderVNP
end Computability
end OAI

end
