module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0167
public import OAI.Computability.BorderVNP.PlaneProof.S0159
public import OAI.Computability.BorderVNP.PlaneProof.S0131
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0168
public import OAI.Computability.BorderVNP.PlaneProof.S0151
public import OAI.Computability.BorderVNP.PlaneProof.S0169
public import OAI.Computability.BorderVNP.PlaneProof.S0098

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.LabelIndexChooserSpace

/-! # Static words of the indexed label chooser at every cell and bin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

/-- Completed cell decisions alter only cache words and the labels already assigned. -/
theorem Frame.prefix_off (p : Frame) (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ)
    (cache : ∀ i < p.Z^2+p.Z, a ≠ p.cacheAddr i) (lab : ∀ j < c, a ≠ p.labels+j) :
    p.prefix z rows m c a = m a := by
  induction c with
  | zero => rfl
  | succ c ih =>
    rw [Frame.prefix,Function.update_of_ne (lab c (Nat.lt_succ_self _))]
    unfold Frame.updated
    rw [PassBins.image_off _ _ _ a cache]
    exact ih fun j hj => lab j (Nat.lt_succ_of_lt hj)

private theorem sums_congr (q : Query) (m n : ℕ → ℕ) (es : List Incident)
    (labels : ∀ e ∈ es, m (q.labels+e.other) = n (q.labels+e.other)) : q.sums m es = q.sums n es := by
  have eq : es.map (q.weights m) = es.map (q.weights n) := List.map_congr_left fun e he =>
    by simp only [Query.weights,labels e he]
  simpa only [Query.sums,List.map_map,Function.comp_def] using congrArg (fun xs : List (ℕ×ℕ) =>
    ((xs.map Prod.fst).sum,(xs.map Prod.snd).sum)) eq

/-- Numerators are functions only of the incident endpoint labels and the cell's own demand. -/
theorem Frame.incident_congr (p : Frame) (c v i : ℕ) (m n : ℕ → ℕ) (es : List Incident)
    (labs : ∀ e ∈ es, m (p.labels+e.other) = n (p.labels+e.other))
    (data : m (p.demands+c) = n (p.demands+c)) :
    p.incident c v i m es = p.incident c v i n es := by
  unfold incident
  split
  · exact sums_congr _ m n es labs
  · rw [data]

end RoutingISA.LabelTrial

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- A cache word always belongs to one of the two allocated bin segments. -/
theorem cache_between (l : Layout) (al : Allocated l) (lab i : ℕ) (hi : i < l.labels^2+l.labels) :
    l.cableMean ≤ (l.trialFrame lab).cacheAddr i ∧ (l.trialFrame lab).cacheAddr i < l.dataMean+l.labels := by
  have sep := al.cableMean
  rw [← pow_two] at sep
  change l.cableMean ≤ (if i < l.labels^2 then l.cableMean+i else l.dataMean+(i-l.labels^2)) ∧ _
  dsimp only [Layout.trialFrame,Frame.cacheAddr]
  split <;> omega

/-- The output label array can be placed before the heads or after the final cache. -/
def LabelSegment (l : Layout) (lab : ℕ) : Prop :=
  lab+l.cells ≤ l.heads ∨ l.dataMean+l.labels ≤ lab

/-- The endpoint label of any real cell is outside the whole bin cache. -/
theorem LabelSegment.off_cache {l : Layout} {lab : ℕ} (placement : LabelSegment l lab)
    (al : Allocated l) {c i : ℕ} (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    lab+c ≠ (l.trialFrame lab).cacheAddr i := by
  have bounds := cache_between l al lab i hi
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  unfold LabelSegment at placement
  omega

/-- Words between the heads and the first cache survive every completed cell. -/
theorem prefix_directory {l : Layout} (al : Allocated l) {lab : ℕ} (placement : LabelSegment l lab)
    (z : ℕ) (rows : ℕ → List Incident) (m : ℕ → ℕ) (c a : ℕ) (hc : c ≤ l.cells)
    (lo : l.heads ≤ a) (hi : a < l.cableMean) :
    (l.trialFrame lab).prefix z rows m c a = m a := by
  apply Frame.prefix_off
  · intro i h
    have bounds := cache_between l al lab i h
    omega
  · intro j hj
    change a ≠ lab+j
    have sep := al.cableMean
    unfold LabelSegment at placement
    omega

/-- Public word bounds for the source directory and its cable and demand sums. -/
structure ChooserSpace (l : Layout) (m : ℕ → ℕ) (lab w : ℕ) : Prop where
  /-- The final cache segment fits in the word address space. -/
  endAddr : l.dataMean+l.labels ≤ 2^w
  /-- All label words fit in the same address space. -/
  labelAddr : lab+l.cells ≤ 2^w
  /-- All cable subtotals, scaled by the common denominator, fit. -/
  cableCap : sumWidth (Cable.width ∘ cableAt l m) l.cableCount*l.labels^2 < 2^w
  /-- All scaled demand subtotals fit. -/
  dataCap : sumWidth (Prod.snd ∘ deliveryAt l m) l.deliveryCount*l.labels^2 < 2^w

/-- Native scan guards and numerators on a partially written bin pass agree with those on
the current prefix. The addresses come from the initialized sparse directory. -/
theorem indexed_pass_space {l : Layout} {m : ℕ → ℕ} {a : Acc}
    (view : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels)
    (al : Allocated l) (ep : Endpoints l m) {lab w : ℕ} (placement : LabelSegment l lab)
    (space : ChooserSpace l m lab w) (z c v i : ℕ) (commit : Bool)
    (hz : 0 < l.labels) (hc : c < l.cells) (hi : i < l.labels^2+l.labels) :
    let p := l.trialFrame lab
    let rows := fun j => incidents (cableAt l m) j l.cableCount
    let t := p.prefix z rows a.mem c
    let cur := (p.bins c v t (rows c)).memory commit t i
    p.room w c v i cur (rows c) ∧ p.incident c v i cur (rows c) = p.incident c v i t (rows c) := by
  intro p rows t cur
  have untouched (x : ℕ) (off : ∀ j < i, x ≠ p.cacheAddr j) : cur x = t x := by
    cases commit with
    | false => rfl
    | true => exact (p.bins c v t (rows c)).image_off t i x off
  have prev (x : ℕ) (lo : l.heads ≤ x) (high : x < l.cableMean) : cur x = a.mem x := by
    rw [untouched x (fun j hj eq => by have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)]
    exact prefix_directory al placement z rows a.mem c x hc.le lo high
  have heads := al.heads
  have nodes := al.nodes
  have data := al.data
  have de := untouched (l.data+c) (fun j hj eq => by
    have hlow : l.cableMean ≤ p.cacheAddr j := (cache_between l al lab j (hj.trans hi)).1; omega)
  refine ⟨frame_room view al ep cur lab w c v i hz hc hi (prev _ (by omega) (by omega))
    (fun x lo high => prev x (by omega) (by omega)) (prev _ (by omega) (by omega))
    space.endAddr space.labelAddr space.cableCap space.dataCap, p.incident_congr c v i cur t (rows c) ?_ de⟩
  intro e he
  have hb := (incidents_bounded l m ep c le_rfl).1 e he
  exact untouched _ (fun j hj => placement.off_cache al hb (hj.trans hi))

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRowSetupSingle

/-! # Native setup for the two orientations of an owned singleton row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedRowSetup

open VPVNP.BurstRAM Cube.Physical.Owned

/-- Shared-frame reads compute the grouping place, number of trials and scalar width. -/
theorem prepare_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (loaded : l.Loaded n (readings pub) (readings m))
    (fit : l.Fits w n (readings pub 0)) (h0 : readings s 0 = 0) (h1 : readings s 1 = 1)
    (axis : readings s 4 = i.val) : BoundedRun pub mac single s m single.slots (fun z =>
      Prepared l n i.val z.reg ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  obtain ⟨d,axes,bc,power,header,blocks,bank,powers⟩ := loaded
  simp only [frameField] at d axes bc power header
  have pi := powers i.val (Nat.le_of_lt_succ i.isLt)
  have pn := powers n le_rfl
  have frame (dst : Reg) (f : Word 8) (st : NatState) (h : f.val ≤ 63) :
      (readFrame dst 62 63 f).fixedSafe w (readings pub) st := readFrame_fixedSafe _ _ _ _ _
        ((Nat.add_le_add_left h _).trans_lt fit.primary)
  have room : single.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [single,Code.block,Code.fixedSafe,Code.safeReadOnly,Code.fixedEval,
      Code.evalNat,addressOp,addressOpFits,readFrame_fixedEval,NatState.ofWords,d,axes,bc,power,header,
      blocks,bank,pn,axis,h1,fit.header,fit.powers,fit.endpoints,fit.single,
      frame _ _ _ (by decide : (59 : Word 8).val ≤ 63),frame _ _ _ (by decide : (60 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (61 : Word 8).val ≤ 63),frame _ _ _ (by decide : (62 : Word 8).val ≤ 63),
      frame _ _ _ (by decide : (63 : Word 8).val ≤ 63)]
    have hi := i.isLt
    have hh := fit.header
    have hp := fit.powers
    omega
  apply (Code.runFixed single pub mac s m room).mono le_rfl
  rintro _ rfl
  refine ⟨?_,?_,?_⟩
  · constructor <;> simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,
      Code.evalNat,addressOp,NatState.ofWords,d,axes,bc,power,header,blocks,bank,pi,pn,axis,h0,h1,singlePairTrials]
  · intro j hj
    simp only [Held,List.mem_cons,List.mem_nil_iff,or_false] at hj
    rcases hj with h|h|h|h|h|h|h|h|h|h|h <;> subst j <;>
      simp (config := {decide := true}) [single,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,NatState.ofWords]
  · simp [single,Code.block,readFrame_fixedEval,Code.fixedEval,NatState.ofWords]

/-- Singleton row setup supplies the full iterator contract and the endpoint scalar-bit count. -/
theorem single_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w)
    (m : Memory w) (l : Layout) (i : Fin (n+1)) (a b : Fin l.d)
    (loaded : l.Loaded n (readings pub) (readings m)) (fit : l.Fits w n (readings pub 0))
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (axis : readings s 4 = i.val)
    (ha : readings s 14 = a.val) (hb : readings s 15 = b.val) :
    BoundedRun pub mac single s m single.slots (fun z => Owned.singleReady i a b 0 z ∧ z.reg 5 = n ∧
      z.reg 21 = l.blocks*l.bc ∧ (∀ j, Held j → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (prepare_run pub mac s m l i loaded fit h0 h1 axis).mono le_rfl
  rintro z ⟨p,keep,mem⟩
  exact ⟨⟨(keep _ (by decide)).trans h0,(keep _ (by decide)).trans h1,p.radix,p.labels,p.place,
    (keep _ (by decide)).trans ha,(keep _ (by decide)).trans hb,p.cursor,p.trials⟩,p.dim,p.bits,keep,mem⟩

/-- Reverse the two endpoint symbols for the second orientation. -/
def swap : Code := .block [.copy 54 14,.copy 14 15,.copy 15 54]

/-- The reversed row has exactly the interchanged endpoint symbols, with memory, trial
cursor and every other caller register preserved. -/
theorem swap_run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w) :
    BoundedRun pub mac swap s m 3 (fun z => z.reg 14 = readings s 15 ∧ z.reg 15 = readings s 14 ∧
      (∀ j : Reg, j ≠ 14 → j ≠ 15 → j ≠ 54 → z.reg j = readings s j) ∧ z.mem = readings m) := by
  apply (Code.runFixed swap pub mac s m (by exact ⟨trivial,trivial,trivial⟩)).mono le_rfl
  rintro _ rfl
  simp (config := {decide := true}) [swap,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords]
  intro j h14 h15 h54
  simp [h14,h15,h54]

/-- Both singleton setup and symbol reversal are deterministic. -/
theorem single_swap_deterministic : single.deterministic = true ∧ swap.deterministic = true := by decide

end RoutingISA.OwnedRowSetup

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterSingleton

/-! # Native scatter from a classified singleton row

The chosen symbol row is diagonal precisely when its singleton bits are
private to one group. Otherwise the shared suffix supplies the bits. A row
contains the runtime block count times the fixed block width, and the native
setup calculates its destination from the two actual label codes.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Scatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM DiagonalResidueRAM

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- The endpoint label codes occupy registers 24 and 25, and 21 holds the interval length.
The product alphabet and singleton bank are read from their physical frame positions. -/
def startSingle : Code := .block [
  readFrame 55 62 63 56,readFrame 56 62 63 88,.constant 59 1,
  .binary .mul 38 24 55,.binary .add 38 38 25,.binary .mul 38 38 21,
  .binary .add 38 38 56,.binary .add 57 38 21]

/-- Row-major destination of the entire singleton family. -/
def singleBase (bank alphabet len u v : ℕ) := bank+(u*alphabet+v)*len

private theorem frame_safe (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState)
    (w : ℕ) (hf : pub 0+f.val < 2^w) :
    (readFrame d 62 63 f).fixedSafe w pub st := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedSafe,Code.fixedEval,
    Code.safeReadOnly,Code.evalNat,addressOpFits,hf]
  omega

private theorem frame_eval (d : Reg) (f : Word 8) (pub : Arg → ℕ) (st : NatState) :
    (readFrame d 62 63 f).fixedEval pub st = ⟨Function.update
      (Function.update (Function.update st.reg 63 f.val) 62 (pub 0+f.val)) d
        (st.mem (pub 0+f.val)), st.mem⟩ := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.fixedEval,Code.evalNat,addressOp,
    Function.update_comm (show (62 : Reg) ≠ 63 by decide)]

/-- The concrete frame reads and mixed-radix multiplication produce the exact start/end sentinels. -/
theorem startSingle_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (r : Bank w) (m : Memory w)
    (bank alphabet len u v : ℕ) (ru : readings r 24 = u) (rv : readings r 25 = v) (rl : readings r 21 = len)
    (alphabetAt : readings m ((pub 0).val+56) = alphabet) (bankAt : readings m ((pub 0).val+88) = bank)
    (frameFit : (pub 0).val+88 < 2^w) (keyFit : u*alphabet+v < 2^w)
    (destFit : singleBase bank alphabet len u v+len < 2^w) :
    ∃ es t, Runs pub mac startSingle r m es t m ∧ traceCost es ≤ startSingle.slots ∧
      t 38 = word w (singleBase bank alphabet len u v) ∧
      t 57 = word w (singleBase bank alphabet len u v+len) ∧ t 59 = 1 ∧
      ∀ j : Reg, j ∉ ([38,55,56,57,59,62,63] : List Reg) → t j = r j := by
  let st := NatState.ofWords r m
  have hz : readings m (readings pub 0 + 56) = alphabet := alphabetAt
  have hb : readings m (readings pub 0 + 88) = bank := bankAt
  have ha (z : NatState) := frame_safe (55 : Reg) (56 : Word 8) (readings pub) z w (by change (pub 0).val+56 < _; omega)
  have ha' (z : NatState) := frame_safe (56 : Reg) (88 : Word 8) (readings pub) z w frameFit
  have hdest : bank+(u*alphabet+v)*len+len < 2^w := destFit
  have safe : startSingle.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedSafe,Code.fixedEval,
      Code.evalNat,Code.safeReadOnly,addressOpFits,addressOp,ha,ha',frame_eval,st,NatState.ofWords,hz,hb,
      ru,rv,rl]
    have small : w ≠ 0 := by rintro rfl; simp at frameFit
    omega
  obtain ⟨es,t,mt,run,cost,post⟩ := startSingle.runFixed pub mac r m safe
  have out : readings mt = readings m := by
    have hm := congrArg NatState.mem post
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,frame_eval,NatState.ofWords] using hm
  have eq : mt = m := funext fun j => Fin.ext (congrFun out j)
  subst mt
  have bankRead (j : Reg) := congrArg (fun z : NatState => z.reg j) post
  have read38 : (t 38).val = singleBase bank alphabet len u v := by
    change readings t 38 = _
    have eq := bankRead 38
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read57 : (t 57).val = singleBase bank alphabet len u v+len := by
    change readings t 57 = _
    have eq := bankRead 57
    simp (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,
      frame_eval,addressOp,NatState.ofWords,hz,hb,ru,rv,rl] at eq
    simpa only [singleBase,Nat.add_comm bank] using eq
  have read59 : (t 59).val = 1 := by
    change readings t 59 = 1
    simpa (config := {decide := true}) [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,NatState.ofWords] using bankRead 59
  refine ⟨es,t,run,cost,Fin.ext (read38.trans (word_val _ _ (by omega)).symm),
    Fin.ext (read57.trans (word_val _ _ destFit).symm),Fin.ext (read59.trans (word_val _ 1 (by omega)).symm),?_⟩
  intro j hj
  simp at hj
  apply Fin.ext
  change readings t j = readings r j
  simpa [startSingle,Code.block,Code.fixedEval,Code.evalNat,frame_eval,Function.update,hj,NatState.ofWords] using bankRead j

/-- The native branch uses one private bit per singleton on a diagonal symbol row and
copies the crossing suffix in the same ordinal order on an off-diagonal row. -/
def singleBody : Code := .ifEq 14 15 (.whileLt 38 57 Mode.privateBit.code) (.whileLt 38 57 Mode.crossing.code)

/-- Scatter one classified singleton family into its actual bank interval. -/
def scatterSingle : Code := .seq startSingle singleBody

/-- Both the forward and reverse descriptions of the singleton family use the
same native chronological trace. The shared interval contributes no private choices. -/
theorem singleBody_iff (len start : ℕ) (r : Bank w) (m : Memory w)
    (one : r 59 = 1) (cur : r 38 = word w start) (stop : r 57 = word w (start+len))
    (fits : start+len < 2^w) {es t mt} :
    Runs pub mac singleBody r m es t mt ↔
      ∃ ds : List Digit, ds.map Digit.mode = List.replicate len
        (if r 14 = r 15 then Mode.privateBit else Mode.crossing) ∧
        es = tick w :: walkTrace ds r m ∧ t = (result ds r m).bank ∧ mt = (result ds r m).mem := by
  by_cases same : r 14 = r 15
  all_goals
    simp only [same,ite_true,ite_false]
    constructor
    · intro run
      cases run with
      | atom ha _ _ => cases ha
      | ifEq branch =>
        simp only [same,ite_true,ite_false] at branch
        obtain ⟨ds,hs,rfl,ht,hm⟩ := (walk_iff _ len start r m one cur stop fits).mp branch
        exact ⟨ds,hs,rfl,ht,hm⟩
    · rintro ⟨ds,hs,rfl,ht,hm⟩
      apply Runs.ifEq
      simp only [same,ite_true,ite_false]
      exact (walk_iff _ len start r m one cur stop fits).mpr ⟨ds,hs,rfl,ht,hm⟩

end Cube.Scatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeDirectedIntervalTables

/-! # Constructing the ordered physical intervals from the chooser's real cable table -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Physical Crossing MeanChoice

/-- Interval layout sharing the chooser's processed three-word table and alphabet. -/
def chooserLayout (t : LabelIndex.Layout) (frame labels widths ordinals : ℕ) : Layout :=
  ⟨frame,t.cables,t.cableCount,labels,t.labels,widths,ordinals⟩

/-- The product label's actual radix code in the public alphabet. -/
def productCode (n d z : ℕ) (h : d^(n+1) = z) : Label (n+1) d ↪ Fin z :=
  (finFunctionFinEquiv.trans (finCongr h)).toEmbedding

private theorem empty_iff (t : LabelIndex.Cable) : LabelIndex.liveWidth t = 0 ↔ t.src = t.dst ∨ t.width = 0 := by
  by_cases h : t.src = t.dst <;> simp [LabelIndex.liveWidth,h]

/-- Numbering the chooser's occupied cable rows in increasing address order
gives a physical interval directory for the actual mean-chosen labels. The
hypotheses describe the sparse traffic table and the resident chooser output. -/
theorem physicalRows_of_chooser {D n d : ℕ} {P : Type*} {bits : P → ℕ} {C : Type}
    [Fintype C] [DecidableEq C] {A : Type*} [Fintype A]
    (N : Network D P bits) (cell : N.Site → C) (recv : A → C) (dataWidth : A → ℕ)
    (t : LabelIndex.Layout) (before : ℕ → ℕ) (ep : LabelIndex.Endpoints t before)
    (cells : C ≃ Fin t.cells) (edges : N.CrossingEdge cell ↪ Fin t.cableCount)
    (data : A ↪ Fin t.deliveryCount) (hd : 0 < d) (hz : d^(n+1) = t.labels)
    (placement : RowPlacement (networkRows N cell recv dataWidth) (LabelIndex.fromTables t before ep)
      cells (edges.sumMap data)) (frame labels widths ordinals : ℕ)
    (assigned : ∀ c, before (labels+(cells c).val) = (tableCodes t before ep (d^(n+1)-1) (cells c)).val) :
    let l := chooserLayout t frame labels widths ordinals
    let cs := (List.finRange t.cells).map cells.symm
    ∃ (ord : N.CrossingEdge cell ≃ Fin (Fintype.card (N.CrossingEdge cell)))
      (row : Fin (Fintype.card (N.CrossingEdge cell)) ↪o Fin l.count),
      (∀ e, row (ord e) = edges e) ∧ PhysicalRows N cell l before ord row
        (cells.toEmbedding.trans Fin.valEmbedding) (meanPackedLabel N cell recv dataWidth cs n d hd)
        (productCode n d t.labels hz) := by
  classical
  obtain ⟨ord,row,loc⟩ := exists_ordered_rows edges
  refine ⟨ord,row,loc,?_,?_,?_⟩
  · intro i
    let e := ord.symm i
    have hi : row i = edges e := by simpa only [e,Equiv.apply_symm_apply] using loc e
    have hval : (row i).val = (edges e).val := congrArg Fin.val hi
    let r := LabelIndex.cableAt t before (edges e)
    have equiv := placement.live (.inl e)
    change rowEquivalent (.cable ⟨r.src,_⟩ ⟨r.dst,_⟩ (LabelIndex.liveWidth r))
      (.cable (cells (crossSrc N cell e)) (cells (crossDst N cell e)) (crossWidth N cell e)) at equiv
    change (before (t.cables+3*(row i).val) = _ ∧ before (t.cables+3*(row i).val+1) = _ ∧
      before (t.cables+3*(row i).val+2) = _) ∨
      ((before (t.cables+3*(row i).val) = before (t.cables+3*(row i).val+1) ∨
        before (t.cables+3*(row i).val+2) = 0) ∧ _)
    rw [hval,Nat.mul_comm 3]
    change (r.src = (cells (crossSrc N cell e)).val ∧ r.dst = (cells (crossDst N cell e)).val ∧
      r.width = crossWidth N cell e) ∨ ((r.src = r.dst ∨ r.width = 0) ∧ crossWidth N cell e = 0)
    rcases equiv with he | ⟨hr,hw⟩
    · obtain ⟨hs,ht,hw⟩ := Traffic.cable.inj he
      have a := congrArg (fun j : Fin t.cells => j.val) hs
      have b := congrArg (fun j : Fin t.cells => j.val) ht
      have distinct : r.src ≠ r.dst := by
        intro eq
        exact e.property (cells.injective (Fin.ext (a.symm.trans (eq.trans b))))
      exact Or.inl ⟨a,b,by simpa only [LabelIndex.liveWidth,ite_eq_right distinct] using hw⟩
    · exact Or.inr ⟨(empty_iff r).mp hr,hw⟩
  · intro c
    rw [← decoded_tableCodes N cell recv dataWidth t before ep cells placement n d hd c]
    change before (labels+(cells c).val) = (finFunctionFinEquiv (finFunctionFinEquiv.symm _)).val
    rw [Equiv.apply_symm_apply]
    exact assigned c
  · intro r hr
    have hx : Sum.inl r ∉ Set.range (edges.sumMap data) := by
      rintro ⟨e|a,he⟩
      · exact hr ⟨ord e,(loc e).trans (Sum.inl.inj he)⟩
      · cases he
    have hz := placement.unused (.inl r) hx
    change LabelIndex.liveWidth (LabelIndex.cableAt t before r) = 0 at hz
    simpa only [Layout.src,Layout.dst,Layout.width,chooserLayout,LabelIndex.cableAt,Nat.mul_comm 3]
      using (empty_iff _).mp hz

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCablePhysical

/-! # Cable triples on the final adaptive network

Each surviving nonlocal cable uses the physical ordinal of its edge in the
public sparse layout. Every other slot is exactly the zero triple, including
same-cell edges and unoccupied ordinals. Cell numbers in these tables are the
public ordinals consumed by the native cube chooser.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CableTriples

open Crossing CellAddressCircuit CellAddressPhysical Cube.LabelIndex Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0105 (srcKey dstKey)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) {x : σ → Bool}

/-- The embedding keeps each surviving cable in the original physical edge order. -/
def wireOrd : N.CrossingEdge cell ↪ Fin m := (Embedding.subtype _).trans edgeID

/-- All three words for an occupied sparse slot on the actual network. -/
theorem row_edge (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.Edge) :
    row F x (edgeID e) = if cell (N.src e) = cell (N.dst e) ∨ N.width e = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e)).val,(cell (N.dst e)).val,N.width e⟩ := by
  have he : (data F x).edge (edgeID e) = N.width e := h.edge e
  simp only [row,srcKey N cell aux siteID edgeID portID F h,dstKey N cell aux siteID edgeID portID F h,
    he,code,Fin.val_inj]

/-- A positive-width crossing row supplies the true endpoints and compressed width. -/
theorem row_crossing (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (e : N.CrossingEdge cell) :
    row F x (wireOrd N cell edgeID e) = if N.width e.val = 0 then ⟨0,0,0⟩
      else ⟨(cell (N.src e.val)).val,(cell (N.dst e.val)).val,N.width e.val⟩ := by
  simpa only [wireOrd,Embedding.trans_apply,Embedding.subtype_apply,e.property,false_or] using
    row_edge N cell aux siteID edgeID portID F h code e.val

/-- Vacant slots have zero width irrespective of the unresolved site pointer. -/
theorem row_hole (h : Represents N cell aux siteID edgeID portID F x)
    (i : Fin m) (hi : i ∉ Set.range edgeID) : row F x i = ⟨0,0,0⟩ := by
  exact ite_eq_left (Or.inr (h.edgeHole i hi))

/-- Every slot outside the crossing-edge embedding has three zero words. -/
theorem row_unused (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (i : Fin m) (hi : i ∉ Set.range (wireOrd N cell edgeID)) :
    row F x i = ⟨0,0,0⟩ := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    have same : cell (N.src e) = cell (N.dst e) := by
      by_contra ne
      exact hi ⟨⟨e,ne⟩,rfl⟩
    rw [row_edge N cell aux siteID edgeID portID F h code,ite_eq_left (Or.inl same)]
  · exact row_hole N cell aux siteID edgeID portID F h i occupied

/-- Every sparse cable row names legal cells, including the zero sentinel. -/
theorem row_endpoints (h : Represents N cell aux siteID edgeID portID F x)
    (code : ∀ c, (F.cells c).val = c.val) (pos : 0 < C) (i : Fin m) :
    (row F x i).src < C ∧ (row F x i).dst < C := by
  by_cases occupied : i ∈ Set.range edgeID
  · obtain ⟨e,rfl⟩ := occupied
    rw [row_edge N cell aux siteID edgeID portID F h code]
    split
    · exact ⟨pos,pos⟩
    · exact ⟨(cell _).isLt,(cell _).isLt⟩
  · rw [row_hole N cell aux siteID edgeID portID F h i occupied]
    exact ⟨pos,pos⟩

end Packing.CableTriples

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteLocalCellScan

/-! # Sparse finite-field scans on the actual one-cell network

The private wire bank contains exactly the internal cable words of this cell.
The crossing and original external words are supplied at its boundary. One
joint tuple of reported field multiplicities is summed for the whole bundle.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteLocalCell
open Crossing FieldDirectory
open scoped BigOperators Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
  {Cell : Type} [Fintype Cell] [DecidableEq Cell] (cell : N.Site → Cell) (c : Cell)

/-- The physical enumeration of every actual fine site inside this one public cell. -/
noncomputable def siteList : List (network N cell c).Site :=
  List.ofFn (Fintype.equivFin (network N cell c).Site).symm

omit [Fintype P] [Fintype Cell] in
/-- Site enumeration includes every local factor once, including when there are none. -/
theorem siteList_prod {A : Type*} [CommMonoid A] (f : (network N cell c).Site → A) :
    ((siteList N cell c).map f).prod = ∏ s, f s := by
  rw [siteList, List.map_ofFn, List.prod_ofFn]
  exact (Fintype.equivFin (network N cell c).Site).symm.prod_comp f

variable {F : Type*} [Field F] [Fintype F]
  (position : Cell → {v : EuclideanSpace ℝ (Fin D) // ‖v‖ ≤ 1}) (table : N.Tables F)

/-- At fixed boundary data, summing both the private wire assignments and the
literal finite-field report recovers the exact entry of the cell's tensor. -/
theorem sum_scan_cellTables (a : ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (sites.length + 1)
    (∑ z : (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      FieldDirectory.scan (network N cell c) sites (tables N cell c table) w z (ports N cell c a x) report) =
      N.cellTables cell position table c a x := by
  dsimp only
  rw [← value_eq_cellTables N cell c position table a x]
  unfold Network.value
  apply Finset.sum_congr (Finset.ext fun _ => by simp)
  intro z _
  exact (FieldDirectory.sum_scan _ _ _ _ (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)) z _).trans
    (siteList_prod N cell c _)

/-- Repeated copies share one physical directory and a single set of subtotal
words. Summing those words and all independent private assignments recovers
the product of the original cell entries on their supplied boundary data. -/
theorem sum_copies_scan_cellTables {copies : ℕ}
    (a : Fin copies → ∀ e : Boundary N cell c, Fin (N.width e.val.val) → Bool)
    (x : Fin copies → ∀ p : External N cell c, Fin (bits p.val) → Bool) :
    let sites := siteList N cell c
    let w := Nat.clog 2 (copies * sites.length + 1)
    (∑ z : Fin copies → (network N cell c).Assignment, ∑ report : Fin (Fintype.card F) → Fin w → Bool,
      Copies.scan (network N cell c) sites (tables N cell c table) w z
        (fun i => ports N cell c (a i) (x i)) report) =
      ∏ i : Fin copies, N.cellTables cell position table c (a i) (x i) := by
  dsimp only
  let M := network N cell c
  let T := tables N cell c table
  let X (i : Fin copies) := ports N cell c (a i) (x i)
  let f (i : Fin copies) (z : M.Assignment) := ∏ v : M.Site, M.read T z (X i) v
  calc
    _ = ∑ z : Fin copies → M.Assignment, ∏ i : Fin copies, f i (z i) := by
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      exact (Copies.sum_scan M _ T z X).trans (Finset.prod_congr rfl fun i _ => siteList_prod N cell c _)
    _ = ∏ i : Fin copies, ∑ z : M.Assignment, f i z := (Fintype.prod_sum f).symm
    _ = _ := by
      apply Finset.prod_congr rfl
      intro i _
      rw [← value_eq_cellTables N cell c position table (a i) (x i)]
      unfold Network.value
      apply Finset.sum_congr (Finset.ext fun _ => by simp)
      intro z _
      apply Finset.prod_congr (Finset.ext fun _ => by simp)
      intro v _
      rfl

end FiniteLocalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPublicMinimumReturn

/-! # Recovering the advertised minimum and every total from a public return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA RoutingISA.CubeLengths Cube.Physical VPVNP.BurstRAM

/-- A returned public verifier forces the advertised first minimum and the exact sum
in each physical totals cell, including when the incoming totals were untrusted. -/
theorem publicMinimum_return {w n d : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {r : Bank w} {m : Memory w} {es t mt} (decl : LengthDeclaration n d)
    (run : Runs pub mac publicMinimum r m es t mt) (fit : Fits w (readings pub) (readings m))
    (shape : (layout (readings pub) (readings m)).entries = d*d*(n+1))
    (dim : (layout (readings pub) (readings m)).coordinates = n+1)
    (index : (layout (readings pub) (readings m)).chosen = decl.1.val)
    (table : StoredRows (readings m) (layout (readings pub) (readings m)).claimed decl.2) :
    decl.1 = firstMinimum (fun j => ∑ row, decl.2 row j) ∧
      ∀ j : Fin (n+1), readings m ((layout (readings pub) (readings m)).totals+j.val) = ∑ row, decl.2 row j := by
  have checked := ((publicMinimum_run (mac := mac) r m fit (d*d) (by rw [dim,shape])
    (by rw [dim]; omega)).sound run).1
  exact ((public_iff table dim index).mp checked).symm

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDirectoryOccupiedRun

/-! # Native publication using the occupied private and live placement words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory.ISA

open RoutingISA VPVNP.BurstRAM
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0168 (limitedSizes)

/-- Publish the compact seven-word directory starting from the actual native frame and
occupied placements. Word fit is needed only for meaningful entries. The unused terminal
live slices can read any word at all. -/
theorem occupied_program_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (d : Layout) (base pb lb extent : ℕ) (bound : d.DestinationBounds)
    (teams : 0 < d.teams) (fields : 0 < d.fields) (sites : d.processors ≤ d.sites)
    (originals : d.entries ≤ d.teams*d.sites)
    (shape : frameLayout (readings pub) (readings m) = d)
    (starts : frameField (readings pub) (readings m) 8 = base ∧
      frameField (readings pub) (readings m) 64 = pb ∧ frameField (readings pub) (readings m) 65 = lb)
    (privateRoom : ∀ j < d.entries, (placement (readings m) pb j).2 ≤ extent)
    (liveRoom : ∀ a < d.teams*d.sites, (placement (readings m) lb a).2 ≤ extent)
    (room : wordBound (placementBound d pb lb extent) < 2^w)
    (before : (pub 0).val+70 < base) (arrays : base+7*d.candidates ≤ pb ∧ base+7*d.candidates ≤ lb) :
    let pp := placement (readings m) pb
    let lp := placement (readings m) lb
    let rows := d.directory pp lp
    ∃ es t, Runs pub mac program s m es t (publish m (pub 0).val base rows) ∧
      traceCost es ≤ setup.slots+(candidate.slots+19)*(8*(d.teams*d.sites))+8 := by
  intro pp lp rows
  let B := placementBound d pb lb extent
  have ss := limitedSizes d pb lb extent pp lp privateRoom liveRoom
  have scale : B ≤ wordBound B := by unfold wordBound; nlinarith [Nat.zero_le (B^4),Nat.zero_le (B^3),Nat.zero_le (B^2)]
  have fits := occupied_candidates_fit pp lp bound fields privateRoom liveRoom
    (fun a => (m (lb+a*2+1)).isLt) room
  have begin := program_runs pub mac s m
  dsimp only at begin
  rw [shape,starts.1,starts.2.1,starts.2.2] at begin
  have slots : d.processors*d.literal ≤ d.sites*d.block :=
    (Nat.mul_le_mul_left _ (by
      change d.literal ≤ d.fields*d.literal+(d.teams-1)*d.link
      exact (Nat.le_mul_of_pos_left _ fields).trans (Nat.le_add_right ..))).trans bound.room
  obtain ⟨es,t,run,ticks⟩ := begin teams bound.processors bound.block before (ss.stride.trans_lt (scale.trans_lt room))
    (arrays.1.trans_lt (ss.bases.1.trans_lt (scale.trans_lt room))) arrays.1 arrays.2 fits
  have nc := d.candidates_le bound.block bound.fields slots sites originals
  exact ⟨es,t,run,ticks.trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ nc) _) _)⟩

end Packing.Directory.ISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeMeanPlan

/-! # The finite-field packet plan produced by the actual native mean-label scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal.FieldPacketPlan

open Crossing Cube Cube.Physical Diagonal
open scoped Classical

variable {D m d : ℕ} {P : Type*} {bits : P → ℕ} {F : Type*} [Field F]
  {Cell A : Type} [Fintype Cell] [DecidableEq Cell] [Fintype A]
  (N : Network D P bits) (cell : N.Site → Cell)
  (recv : A → Cell) (dataWidth : A → ℕ) (ord : N.CrossingEdge cell ≃ Fin m)
  (cs : List Cell) (distinct : cs.Nodup) (cover : cs.toFinset = Finset.univ)
  (cube : FixedCube F) (hd : 0 < d) {W : ℝ} {M : ℕ}
  (budget : PackedLabelBudget N cell recv dataWidth W M (d^(cube.pred+1)))

/-- Every padded slot, including those on entirely vacant pairs, belongs to
this physical field plan. The assignment sum uses one fixed table for each
packet selected by the native conditional-mean placement. -/
noncomputable def meanPlan : FieldPacketPlan N F where
  Cell := Cell
  finiteCell := inferInstance
  decEqCell := inferInstance
  cell := cell
  dimension := cube.pred
  alphabet := d
  blocks := blocksFor W (cube.h*cube.b) (d^(cube.pred+1))
  bitWidth := cube.b
  copies := cube.h
  alternatives := cube.copies
  supply := cube.width
  count := m
  order := ord
  label := meanPackedLabel N cell recv dataWidth cs cube.pred d hd
  capacity := load_le_blocks ord (crossSrc N cell) (crossDst N cell) (crossWidth N cell) _
    (fun e => e.property) ((Nat.cast_nonneg _).trans budget.dataVolume) cube.block_pos
    (pow_pos hd _) (meanPackedLoads N cell recv dataWidth cs distinct cover cube.pred d hd budget).1
  table := fun _ => cube.table
  valid := fun _ => cube.valid

/-- The native scatter and the finite-field expansion use the same slot
embedding of the original live crossing bits. -/
theorem meanPlan_slot :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).slot =
      meanPackedEmbedding N cell recv dataWidth ord cs distinct cover cube.pred d hd cube.block_pos budget := rfl

/-- Including a vacant padded packet opens its true scalar identity, with all
selector words retained in the physical field contraction. -/
theorem meanPlan_table (p : Packet cube.pred d (blocksFor W (cube.h*cube.b) (d^(cube.pred+1)))) :
    (meanPlan N cell recv dataWidth ord cs distinct cover cube hd budget).table p = cube.table := rfl

end FiniteDiagonal.FieldPacketPlan

end BorderVNP
end Computability
end OAI

end
