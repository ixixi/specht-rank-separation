module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0009
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import Mathlib.Algebra.BigOperators.Intervals
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0101
public import Mathlib.Data.Nat.Log
public import OAI.Computability.BorderVNP.PlaneProof.S0091

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.LabelIndex

/-! # Sparse incidence directories for the public label chooser (§8.1)

The input consists of three-word oriented cables and seven-word deliveries. Two
four-word incidence nodes are reserved per cable. A node stores the previous head,
orientation, opposite endpoint and full width. Zero is the empty list and node
ordinal `j` is referenced by `j+1`. Per-cell data demand is aggregated in one
word. Both mean tables use denominator `Z²`.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA VPVNP.BurstRAM

/-- Addressed input and output arrays of the chooser. -/
structure Layout where
  /-- Oriented cable triples. -/
  cables : ℕ
  /-- Cable count. -/
  cableCount : ℕ
  /-- Seven-word delivery rows. -/
  deliveries : ℕ
  /-- Delivery count. -/
  deliveryCount : ℕ
  /-- Number of cells in public order. -/
  cells : ℕ
  /-- Per-cell incidence heads. -/
  heads : ℕ
  /-- Four-word incidence nodes. -/
  nodes : ℕ
  /-- Per-cell total delivery width. -/
  data : ℕ
  /-- Ordered-pair cable mean numerators. -/
  cableMean : ℕ
  /-- Per-label data mean numerators. -/
  dataMean : ℕ
  /-- Number of labels. -/
  labels : ℕ

/-- Decode the words used by the reconstruction and chooser. -/
def layout (frame : ℕ) (m : ℕ → ℕ) : Layout :=
  let f j := m (frame+j)
  ⟨f 6,f 7,f 8,f 9,f 11,f 49,f 50,f 51,f 52,f 53,f 56⟩

/-- A persistent sparse-list insertion in the natural memory model. -/
def push (m : ℕ → ℕ) (heads nodes ordinal cell dir other width : ℕ) : ℕ → ℕ :=
  let b := nodes+ordinal*4
  let h := heads+cell
  Function.update (Function.update (Function.update (Function.update
    (Function.update m b (m h)) (b+1) dir) (b+2) other) (b+3) width) h (ordinal+1)

/-- Working memory and the two original total volumes. -/
structure Acc where
  /-- Sparse directory in ordinary addressed memory. -/
  mem : ℕ → ℕ
  /-- Cumulative cable volume. -/
  cableTotal : ℕ
  /-- Cumulative data volume. -/
  dataTotal : ℕ

/-- The five passes of the directory builder. -/
inductive Phase where
  | clear | cable | delivery | cableBins | dataBins
  deriving DecidableEq

/-- Number of rows scanned in each pass. -/
def Phase.count (l : Layout) : Phase → ℕ
  | .clear => l.cells
  | .cable => l.cableCount
  | .delivery => l.deliveryCount
  | .cableBins => l.labels*l.labels
  | .dataBins => l.labels

/-- One reference row, reading its actual input columns and writing only its
heads, nodes, demand, or initial means. -/
def Phase.step (p : Phase) (l : Layout) (i : ℕ) (a : Acc) : Acc :=
  let m := a.mem
  match p with
  | .clear => { a with mem := Function.update (Function.update m (l.heads+i) 0) (l.data+i) 0 }
  | .cable =>
    let b := l.cables+i*3
    let x := m b
    let y := m (b+1)
    let d := m (b+2)
    let m' := push m l.heads l.nodes (i*2) x 0 y d
    if x = y then a else { a with mem := push m' l.heads l.nodes (i*2+1) y 1 x d, cableTotal := a.cableTotal+d }
  | .delivery =>
    let b := l.deliveries+i*7
    let dest := l.data+m (b+4)
    let d := m (b+6)
    { a with mem := Function.update m dest (m dest+d), dataTotal := a.dataTotal+d }
  | .cableBins => { a with mem := Function.update m (l.cableMean+i) a.cableTotal }
  | .dataBins => { a with mem := Function.update m (l.dataMean+i) (a.dataTotal*l.labels) }

/-- Memory and volumes after a prefix of a pass. -/
def Phase.prefix (p : Phase) (l : Layout) (a : Acc) : ℕ → Acc
  | 0 => a
  | i+1 => p.step l i (p.prefix l a i)

/-- Full addressed result including preservation outside the written locations. -/
def image (l : Layout) (m : ℕ → ℕ) : Acc :=
  ([.clear,.cable,.delivery,.cableBins,.dataBins] : List Phase).foldl
    (fun a p => p.prefix l a (p.count l)) ⟨m,0,0⟩

/-- Registers 0–17 hold the constants, addresses and dimensions during all passes. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7
  | 6 => l.cables | 7 => l.cableCount | 8 => l.deliveries | 9 => l.deliveryCount
  | 10 => l.cells | 11 => l.heads | 12 => l.nodes | 13 => l.data
  | 14 => l.cableMean | 15 => l.dataMean | 16 => l.labels | 17 => l.labels*l.labels | _ => 0

/-- The physical registers and memory agree with the sparse directory and its totals. -/
def Ready (l : Layout) (a : Acc) (z : NatState) : Prop :=
  (∀ j : Reg, j.val < 18 → z.reg j = l.param j.val) ∧
    z.reg 18 = a.cableTotal ∧ z.reg 19 = a.dataTotal ∧ z.mem = a.mem

/-- Load the actual public frame and initialize both volumes. -/
def setup : Code := .block [
  .constant 0 0,.constant 1 1,.constant 2 2,.constant 3 3,.constant 4 4,.constant 5 7,
  readFrame 6 62 63 6,readFrame 7 62 63 7,readFrame 8 62 63 8,readFrame 9 62 63 9,
  readFrame 10 62 63 11,readFrame 11 62 63 49,readFrame 12 62 63 50,readFrame 13 62 63 51,
  readFrame 14 62 63 52,readFrame 15 62 63 53,readFrame 16 62 63 56,.binary .mul 17 16 16,
  .copy 18 0,.copy 19 0]

/-- Prepend the node with ordinal in register 25 to the incidence list of `cell`. -/
def insertNode (cell other dir : Reg) : Code := .block [
  .binary .add 26 11 cell,.load 27 26,.binary .mul 28 25 4,.binary .add 28 12 28,
  .store 28 27,.binary .add 28 28 1,.store 28 dir,.binary .add 28 28 1,.store 28 other,
  .binary .add 28 28 1,.store 28 24,.binary .add 29 25 1,.store 26 29]

/-- Native calculation for one compressed descriptor or initial bin. -/
def Phase.row : Phase → Code
  | .clear => .block [.binary .add 21 11 20,.store 21 0,.binary .add 21 13 20,.store 21 0]
  | .cable => .block [
    .binary .mul 21 20 3,.binary .add 21 6 21,.load 22 21,.binary .add 21 21 1,
    .load 23 21,.binary .add 21 21 1,.load 24 21,.ifEq 22 23 .nop (.block [.binary .mul 25 20 2,
      insertNode 22 23 0,.binary .add 25 25 1,insertNode 23 22 1,.binary .add 18 18 24])]
  | .delivery => .block [
    .binary .mul 21 20 5,.binary .add 21 8 21,.binary .add 21 21 4,.load 22 21,
    .binary .add 21 21 2,.load 24 21,.binary .add 26 13 22,.load 27 26,
    .binary .add 27 27 24,.store 26 27,.binary .add 19 19 24]
  | .cableBins => .block [.binary .add 21 14 20,.store 21 18]
  | .dataBins => .block [.binary .add 21 15 20,.binary .mul 24 19 16,.store 21 24]

/-- Register that holds a pass's length. -/
def Phase.boundReg : Phase → Reg
  | .clear => 10 | .cable => 7 | .delivery => 9 | .cableBins => 17 | .dataBins => 16

/-- One pass is a zero-initialized counted loop with a single cursor advance per row. -/
def Phase.scan (p : Phase) : Code := .seq (.constant 20 0)
  (.whileLt 20 p.boundReg (.seq p.row (.binary .add 20 20 1)))

/-- Fixed program that initializes the adjacency, per-cell loads and means. -/
def program : Code := .block [setup,Phase.clear.scan,Phase.cable.scan,Phase.delivery.scan,
  Phase.cableBins.scan,Phase.dataBins.scan]

/-- Initialization never branches nondeterministically or calls a private macro. -/
theorem program_deterministic : program.deterministic = true := by decide

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISANodes

/-! # The label chooser's sparse incident-cable lists

The first word of a node is a one-based link (zero terminates a list). Its remaining
three words store the orientation relative to this cell, the other cell and the width.
Both incident lists may refer to one cable, but each fixing step scans only its own list.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM

/-- Oriented incident cable, viewed from the cell being fixed. -/
structure Incident where
  /-- Zero for an outgoing cable, one for an incoming cable. -/
  dir : ℕ
  /-- Ordinal of the opposite cell. -/
  other : ℕ
  /-- Number of bit wires carried by this cable. -/
  width : ℕ
deriving DecidableEq

/-- Offset of the first word at a one-based node pointer. -/
def nodeAddr (base ptr : ℕ) := base + 4 * (ptr-1)

/-- The actual links and three payload words encode this list in memory. -/
inductive Chain (m : ℕ → ℕ) (base : ℕ) : ℕ → List Incident → Prop where
  | nil : Chain m base 0 []
  | cons {ptr : ℕ} {e : Incident} {es : List Incident}
      (live : 0 < ptr) (dir : m (nodeAddr base ptr+1) = e.dir)
      (other : m (nodeAddr base ptr+2) = e.other)
      (width : m (nodeAddr base ptr+3) = e.width)
      (tail : Chain m base (m (nodeAddr base ptr)) es) : Chain m base ptr (e :: es)

/-- Registers 24 and 25 are the linked-list cursor and address scratch. Each row
loads its successor before fetching its orientation, opposite endpoint and width. -/
def readNode : Code := .block [
  .binary .sub 25 24 20, .binary .mul 25 30 25, .binary .add 25 29 25,
  .load 24 25, .binary .add 25 25 20, .load 5 25,
  .binary .add 25 25 20, .load 6 25, .binary .add 25 25 20, .load 8 25,
  .binary .add 25 21 6, .load 7 25]

/-- Registers whose contents can be replaced in a row load. -/
def rowScratch (r : Reg) : Bool := [5,6,7,8,24,25].contains r

/-- Preservation for unsigned straight-line computations, including writes to memory. -/
theorem keeps_eval {r : Reg} (c : Code) (pub : Arg → ℕ) (z : NatState) (h : c.keeps r = true) :
    (c.fixedEval pub z).reg r = z.reg r := by
  induction c generalizing z with
  | seq a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    exact (ihb _ hb).trans (iha _ ha)
  | ifEq x y a b iha ihb | ifLt x y a b iha ihb =>
    obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp h
    simp only [Code.fixedEval]
    split <;> first | exact iha _ ha | exact ihb _ hb
  | constant | copy | binary | publicWord | load =>
    exact Function.update_of_ne (of_decide_eq_true h) ..
  | _ => rfl

/-- Reading one row returns its successor and all four cable inputs; the opposite
label is fetched at its public cell index. The row itself is read-only. -/
theorem readNode_eval (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) :
    let a := nodeAddr (z.reg 29) (z.reg 24)
    let out := readNode.fixedEval pub z
    out.reg 24 = z.mem a ∧ out.reg 5 = z.mem (a+1) ∧ out.reg 6 = z.mem (a+2) ∧
      out.reg 8 = z.mem (a+3) ∧ out.reg 7 = z.mem (z.reg 21 + z.mem (a+2)) ∧
      out.mem = z.mem ∧ ∀ r, rowScratch r = false → out.reg r = z.reg r := by
  dsimp only
  refine ⟨?_,?_,?_,?_,?_,rfl,?_⟩
  case refine_6 =>
    intro r hr
    exact keeps_eval _ _ _ ((show ∀ i, rowScratch i = false → readNode.keeps i = true by decide) r hr)
  all_goals try simp [readNode, Code.block, Code.fixedEval, Code.evalNat, addressOp, one, four,
    Function.update, nodeAddr, Nat.add_assoc]

/-- The link address, payload and label address suffice to prevent every overflow
and underflow in a physical row load. -/
theorem readNode_safe (w : ℕ) (pub : Arg → ℕ) (z : NatState)
    (one : z.reg 20 = 1) (four : z.reg 30 = 4) (live : 0 < z.reg 24)
    (row : nodeAddr (z.reg 29) (z.reg 24) + 3 < 2^w)
    (label : z.reg 21 + z.mem (nodeAddr (z.reg 29) (z.reg 24) + 2) < 2^w) :
    readNode.fixedSafe w pub z := by
  simp [readNode, Code.block, Code.fixedSafe, Code.fixedEval, Code.safeReadOnly,
    Code.evalNat, addressOp, addressOpFits, one, four, Function.update, Nat.add_assoc]
  simp only [nodeAddr,Nat.add_assoc] at row label
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAPass

/-! # Scoring and committing a label by traversing the physical bin directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- After a bin query, consume its old and new contributions in registers 26 and 27
and the cache address in register 31. Register 9 is scratch and 37 is the cursor. -/
def passUpdate : Bool → Code
  | false => .block [.load 9 31, .binary .mul 9 9 27, .binary .add 16 16 9,
      .binary .add 37 37 20]
  | true => .block [.load 9 31, .binary .sub 9 9 26, .binary .add 9 9 27,
      .store 31 9, .binary .add 37 37 20]

/-- Reset the bin ordinal and traverse exactly the directory size in register 39. -/
def pass (commit : Bool) (bin : Code) : Code := .seq (.constant 37 0)
  (.whileLt 37 39 (.seq bin (passUpdate commit)))

/-- Prefix memory is the input cache on a trial and the updated cache on a commit. -/
def PassBins.memory (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  if commit then b.image m i else m

/-- Register 16 accumulates the trial sum and is preserved during commit. -/
def PassBins.total (b : PassBins) (commit : Bool) (m : ℕ → ℕ) (score i : ℕ) : ℕ :=
  if commit then score else score + b.score m i

/-- Arithmetic requirements of the cache-update instructions at the current bin. -/
def PassBins.fits (b : PassBins) (commit : Bool) (w : ℕ) (m : ℕ → ℕ) (score i : ℕ) : Prop :=
  if commit then
    b.before i ≤ b.image m i (b.addr i) ∧
      b.image m i (b.addr i) - b.before i + b.after i < 2^w
  else score + b.score m i + m (b.addr i) * b.after i < 2^w

private theorem update_result (b : PassBins) (commit : Bool) (env : Arg → ℕ)
    (m : ℕ → ℕ) (z : NatState) (w score i : ℕ)
    (hm : z.mem = b.memory commit m i) (hs : z.reg 16 = b.total commit m score i)
    (hi : z.reg 37 = i) (ho : z.reg 20 = 1) (ha : z.reg 31 = b.addr i)
    (hb : z.reg 26 = b.before i) (hn : z.reg 27 = b.after i)
    (fit : b.fits commit w m score i) (inc : i+1 < 2^w) :
    (passUpdate commit).fixedSafe w env z ∧
    let out := (passUpdate commit).fixedEval env z
    out.reg 37 = i+1 ∧ out.reg 16 = b.total commit m score (i+1) ∧
      out.mem = b.memory commit m (i+1) := by
  cases commit <;> simp only [PassBins.fits, PassBins.total, PassBins.memory,
    Bool.false_eq_true, ite_false, ite_true] at hm hs fit ⊢
  · have prod : m (b.addr i) * b.after i < 2^w := by omega
    simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,fit,inc,
      prod,PassBins.score_succ,← Nat.add_assoc]
  · simp (config := {decide := true}) [passUpdate, Code.block, Code.fixedSafe, Code.fixedEval,
      Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, hm,hs,hi,ho,ha,hn,hb,
      fit.1,fit.2,inc,PassBins.image]

private theorem pass_kept (commit : Bool) (bin : Code) (k : Reg) (keep : (pass commit bin).keeps k) :
    k ≠ 37 ∧ bin.keeps k = true ∧ (passUpdate commit).keeps k = true := by
  simpa [pass,Code.keeps] using keep

/-- Register 20 supplies one and register 39 supplies the directory length. -/
theorem pass_control_keeps (commit : Bool) (bin : Code) (k : Reg)
    (which : k = 20 ∨ k = 39) (hb : bin.keeps k = true) : (pass commit bin).keeps k = true := by
  rcases which with rfl | rfl <;> cases commit <;> simp (config := {decide := true})
    [pass,passUpdate,Code.block,Code.keeps,hb]

/-- Execute the physical bin pass from a word bank. The bin evaluator is invoked only
with the actual memory image of the previously visited ordinals. -/
theorem pass_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (commit : Bool) (bin : Code) (b : PassBins) (s : Bank w) (m : Memory w)
    (G cost : ℕ) (bound : (s 39).val = G) (one : (s 20).val = 1)
    (control : ∀ k ∈ ([16,20,37,39] : List Reg), bin.keeps k = true)
    (kernel : ∀ i < G, ∀ (t : Bank w) (mt : Memory w),
      (∀ k, (pass commit bin).keeps k = true → t k = s k) →
      (t 37).val = i → readings mt = b.memory commit (readings m) i →
      ∃ es u, Runs pub macros bin t mt es u mt ∧ traceCost es ≤ cost ∧
        (u 26).val = b.before i ∧ (u 27).val = b.after i ∧ (u 31).val = b.addr i)
    (fit : ∀ i < G, b.fits commit w (readings m) (s 16).val i) :
    ∃ es t mt, Runs pub macros (pass commit bin) s m es t mt ∧
      traceCost es ≤ G*(cost+6)+2 ∧ (t 37).val = G ∧
      (t 16).val = b.total commit (readings m) (s 16).val G ∧
      readings mt = b.memory commit (readings m) G := by
  let P i (z : NatState) := (∀ k, (pass commit bin).keeps k = true → z.reg k = (s k).val) ∧
    z.reg 37 = i ∧ z.reg 16 = b.total commit (readings m) (s 16).val i ∧
    z.mem = b.memory commit (readings m) i
  have regs i z (h : P i z) : z.reg 37 = i ∧ z.reg 39 = G :=
    ⟨h.2.1,(h.1 39 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans bound⟩
  let body := Code.seq bin (passUpdate commit)
  have step (i : ℕ) (hi : i < G) (t : Bank w) (mt : Memory w) (h : P i (.ofWords t mt)) :
      BoundedRun pub macros body t mt (cost+5) (P (i+1)) := by
    obtain ⟨es,u,ru,cu,ub,un,ua⟩ := kernel i hi t mt (fun k hk => Fin.ext (h.1 k hk)) h.2.1 h.2.2.2
    have kept (k : Reg) (hk : k ∈ ([16,20,37,39] : List Reg)) : u k = t k :=
      ru.keepsReg (control k hk)
    have tOne := (h.1 20 (pass_control_keeps commit bin _ (by simp) (control _ (by decide)))).trans one
    have inc : i+1 < 2^w := (Nat.succ_le_of_lt hi).trans_lt (bound ▸ (s 39).isLt)
    obtain ⟨safe,next⟩ := update_result b commit (readings pub) (readings m) (.ofWords u mt) w (s 16).val i
      h.2.2.2 ((congrArg Fin.val (kept 16 (by decide))).trans h.2.2.1)
      ((congrArg Fin.val (kept 37 (by decide))).trans h.2.1)
      ((congrArg Fin.val (kept 20 (by decide))).trans tOne) ua ub un (fit i hi) inc
    obtain ⟨fs,v,mv,rv,cv,ev⟩ := (passUpdate commit).runFixed pub macros u mt safe
    have rr : Runs pub macros body t mt (es++fs) v mv := ru.seq rv
    refine ⟨_,v,mv,rr,?_,?_,?_⟩
    · have slots : (passUpdate commit).slots ≤ 5 := by cases commit <;> decide
      exact (VPVNP.RAMBuckets.cost_append ..).trans_le (Nat.add_le_add cu (cv.trans slots))
    · intro k hk
      have keep := pass_kept commit bin k hk
      exact (congrArg Fin.val (rr.keepsReg (Bool.and_eq_true_iff.mpr keep.2))).trans (h.1 k hk)
    · rw [ev]
      exact next
  let init := Function.update s (37 : Reg) (0 : Word w)
  have initRun : Runs pub macros (.constant 37 0) s m [tick w] init m := Runs.localStep m rfl rfl
  have initState : P 0 (.ofWords init m) := by
    refine ⟨fun k hk => congrArg Fin.val (Function.update_of_ne (pass_kept commit bin k hk).1 ..),?_,?_,?_⟩
    · simp [init,NatState.ofWords,readings]
    · cases commit <;> simp (config := {decide := true})
        [init,NatState.ofWords,readings,PassBins.total,PassBins.score]
    · cases commit <;> rfl
  obtain ⟨es,t,mt,run,hc,h⟩ := run_counted_loop pub macros 37 39 body G (cost+5)
    P regs step 0 (Nat.zero_le _) init m initState
  refine ⟨_,t,mt,initRun.seq run,?_,h.2⟩
  change 1 + traceCost es ≤ _
  simp only [Nat.sub_zero] at hc
  change traceCost es ≤ G*(cost+6)+1 at hc
  omega

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAProgram

/-! # Traversal and memory readback of the native cube-label program

Each cell first scans every label. It commits the winning trial's bin numerators,
stores the winning word at the cell's own address, and advances its ordinal.
Per-cell costs are summed over the remaining public ordinals, allowing the work
to depend on the individual incidence-list lengths.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

private def storeLabel : Code := .block [
  .binary .add 22 21 1, .store 22 17, .binary .add 1 1 20]

/-- Select the first minimum, commit its bin cache, and write the label to memory. -/
def step (candidate commit : Code) : Code :=
  .block [select candidate,.copy 2 17,commit,storeLabel]

/-- Iterate from the current cell ordinal in register 1 to the exclusive bound in 19. -/
def assign (candidate commit : Code) : Code := .whileLt 1 19 (step candidate commit)

/-- The surrounding cell traversal adds writes to the cell counter, address
scratch, cursor, and incumbents of the label selector. -/
theorem assign_keeps {a b : Code} {r : Reg} (ha : a.keeps r = true) (hb : b.keeps r = true)
    (h₁ : r ≠ 1) (h₂ : r ≠ 2) (h₁₇ : r ≠ 17) (h₁₈ : r ≠ 18) (h₂₂ : r ≠ 22) :
    (assign a b).keeps r = true := by
  simp [assign,step,storeLabel,Code.block,Code.keeps,select_keeps ha h₂ h₁₇ h₁₈,hb,h₁,h₂,h₂₂]

/-- Deterministic trial and commit code give a deterministic cell traversal. -/
theorem assign_deterministic {a b : Code} (ha : a.deterministic = true)
    (hb : b.deterministic = true) : (assign a b).deterministic = true := by
  simp [assign,step,storeLabel,Code.block,Code.deterministic,select_deterministic ha,hb]

variable {w z cells base : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
  {a b : Code} {trialCost commitCost : ℕ → ℕ} {f : ℕ → Fin (z+1) → ℕ}
  {Ready : Bank w → Prop} {Image Committed : ℕ → Memory w → Prop}

/-- Interface between the cell loop and the fitted scoring and cache fragments.
The two memory images describe the state before a cell and immediately after
committing its cache. Writing its selected label links the latter to the next cell. -/
structure AssignmentPass (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (a b : Code) (cells base : ℕ) (trialCost commitCost : ℕ → ℕ) (f : ℕ → Fin (z+1) → ℕ)
    (Ready : Bank w → Prop) (Image Committed : ℕ → Memory w → Prop) : Prop where
  /-- Fixed bound, unit increment and base address of the label array. -/
  values : ∀ s, Ready s → (s 19).val = cells ∧ (s 20).val = 1 ∧ (s 21).val = base
  /-- Scratch assignments of the outer loop preserve the static parameters. -/
  write : ∀ s, Ready s → ∀ r : Reg, r = 1 ∨ r = 2 ∨ r = 22 → ∀ v, Ready (Function.update s r v)
  /-- Each label store fits in the word-addressed array. -/
  room : ∀ c < cells, base+c < 2^w
  /-- Every trial at the current physical cache computes the corresponding score. -/
  trial : ∀ c < cells, ∀ m, Image c m →
    SelectionTrial pub macros m a (trialCost c) (f c) (fun s => Ready s ∧ (s 1).val = c)
  /-- The bin commit leaves the current ordinal and winning label in place. -/
  keeps : b.keeps 1 = true ∧ b.keeps 17 = true
  /-- Committing the winner updates the cache and preserves already assigned label words. -/
  commit : ∀ c < cells, ∀ s m, Ready s → (s 1).val = c → Image c m →
    (s 2).val = (Cube.firstMinimum (f c)).val →
    ∃ es t mt, Runs pub macros b s m es t mt ∧ traceCost es ≤ commitCost c ∧
      Ready t ∧ Committed c mt ∧ ∀ j < c, mt (base+j) = m (base+j)
  /-- The single label store produces the next mathematical prefix and cache image. -/
  advance : ∀ c < cells, ∀ m, Committed c m → ∀ v : Word w, v.val = (Cube.firstMinimum (f c)).val →
    Image (c+1) (Function.update m (base+c) v)

/-- Prefix of the public labels already realized at their true word addresses. -/
def Prefix (base : ℕ) (f : ℕ → Fin (z+1) → ℕ) (c : ℕ) (m : Memory w) : Prop :=
  ∀ j < c, (m (base+j)).val = (Cube.firstMinimum (f j)).val

private theorem append_prefix {m m' : Memory w} {c : ℕ} (h : Prefix base f c m)
    (old : ∀ j < c, m' (base+j) = m (base+j)) {v : Word w}
    (hv : v.val = (Cube.firstMinimum (f c)).val) :
    Prefix base f (c+1) (Function.update m' (base+c) v) := by
  intro j hj
  by_cases he : j = c
  · simpa [he] using hv
  · have hl : j < c := by omega
    rw [Function.update_of_ne (show base+j ≠ base+c by omega),old j hl]
    exact h j hl

private theorem store_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) :
    ∃ es t, Runs pub macros storeLabel s m es t (Function.update m (base+c) (s 17)) ∧
      traceCost es = 3 ∧ Ready t ∧ (t 1).val = c+1 := by
  let addr := s 21 + s 1
  let u := Function.update s 22 addr
  have rv : Runs pub macros (.binary .add 22 21 1) s m [tick w] u m := Runs.localStep m rfl rfl
  have hu : Ready u := ctx.write _ hr 22 (by simp) _
  have huaddr : (u 22).val = base+c := by
    simp only [u,Function.update_self,addr,Fin.val_add,(ctx.values s hr).2.2,h₁,
      Nat.mod_eq_of_lt (ctx.room c hc)]
  have huword : u 17 = s 17 := Function.update_of_ne (by decide) ..
  have sw := Runs.store pub macros 22 17 u m
  rw [huaddr,huword] at sw
  let t := Function.update u 1 (u 1 + u 20)
  let m' := Function.update m (base+c) (s 17)
  have inc : Runs pub macros (.binary .add 1 1 20) u m' [tick w] t m' := Runs.localStep m' rfl rfl
  have hu₁ : (u 1).val = c := by simpa (config := {decide := true}) [u] using h₁
  have fit : cells < 2^w := (ctx.values s hr).1 ▸ (s 19).isLt
  refine ⟨_,t,rv.seq (sw.seq inc),rfl,ctx.write _ hu 1 (by simp) _,?_⟩
  simp only [t,Function.update_self,Fin.val_add,hu₁,(ctx.values u hu).2.1,
    Nat.mod_eq_of_lt (show c+1 < 2^w by omega)]

/-- Tick allowance of one cell, including its loop guard. Only the incidence
costs for the current cell enter this expression. -/
def cellTicks (z : ℕ) (trialCost commitCost : ℕ → ℕ) (c : ℕ) : ℕ :=
  (z+1)*(trialCost c+5)+4 + commitCost c + 5

/-- One cell's native trace establishes the next cache image and the extended
prefix of least-minimum labels. The allowance includes its enclosing loop guard. -/
theorem step_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c < cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (step a b) s m es t mt ∧
      1+traceCost es ≤ cellTicks z trialCost commitCost c ∧ Ready t ∧
      (t 1).val = c+1 ∧ Image (c+1) mt ∧ Prefix base f (c+1) mt := by
  obtain ⟨es,u,sel,et,⟨hu,hu₁⟩,hwin,_⟩ := select_run (ctx.trial c hc m image) s ⟨hr,h₁⟩
  let v := Function.update u 2 (u 17)
  have copy : Runs pub macros (.copy 2 17) u m [tick w] v m := Runs.localStep m rfl rfl
  have hv := ctx.write u hu 2 (by simp) (u 17)
  have hv₁ : (v 1).val = c := by simpa (config := {decide := true}) [v] using hu₁
  have hv₂ : (v 2).val = (Cube.firstMinimum (f c)).val := by simpa [v] using hwin
  obtain ⟨fs,p,mp,com,ft,hp,im',old⟩ := ctx.commit c hc v m hv hv₁ image hv₂
  have hp₁ := (congrArg Fin.val (com.keepsReg ctx.keeps.1)).trans hv₁
  have hp₁₇ : (p 17).val = (Cube.firstMinimum (f c)).val := by
    rw [com.keepsReg ctx.keeps.2]
    simpa (config := {decide := true}) [v] using hwin
  obtain ⟨gs,t,st,gt,ht,ht₁⟩ := store_run ctx hc p mp hp hp₁
  refine ⟨_,t,_,sel.seq (copy.seq (com.seq st)),?_,ht,ht₁,ctx.advance c hc mp im' _ hp₁₇,
    append_prefix pre old hp₁₇⟩
  simp only [traceCost,VPVNP.RAMBuckets.cost_append]
  change 1+(traceCost es + (1+(traceCost fs + traceCost gs))) ≤ _
  unfold cellTicks
  omega

/-- The outer program returns after the last cell. Readback at each address is
exactly the first minimizing label for that stage's score, with the final cache
image present in the same memory. Its total work is the sum of the actual
per-cell allowances and the terminating guard. -/
theorem assign_run (ctx : AssignmentPass pub macros a b cells base trialCost commitCost f Ready Image Committed)
    {c : ℕ} (hc : c ≤ cells) (s : Bank w) (m : Memory w) (hr : Ready s)
    (h₁ : (s 1).val = c) (image : Image c m) (pre : Prefix base f c m) :
    ∃ es t mt, Runs pub macros (assign a b) s m es t mt ∧
      traceCost es ≤ (∑ j ∈ Finset.Ico c cells, cellTicks z trialCost commitCost j)+1 ∧
      Ready t ∧ (t 1).val = cells ∧ Image cells mt ∧ Prefix base f cells mt := by
  by_cases live : c < cells
  · have guard : s 1 < s 19 := Fin.lt_def.mpr (by simpa only [h₁,(ctx.values s hr).1] using live)
    obtain ⟨es,u,mu,one,et,hu,hu₁,im',pre'⟩ := step_run ctx live s m hr h₁ image pre
    obtain ⟨fs,t,mt,rest,ft,ht,ht₁,im'',pre''⟩ := assign_run ctx live u mu hu hu₁ im' pre'
    refine ⟨_,t,mt,Runs.whileStep guard one rest,?_,ht,ht₁,im'',pre''⟩
    change 1+traceCost (es++fs) ≤ _
    simp only [traceCost,VPVNP.RAMBuckets.cost_append,Finset.sum_eq_sum_Ico_succ_bot live]
    change 1+(traceCost es + traceCost fs) ≤ _
    change traceCost fs ≤ (∑ j ∈ Finset.Ico (c+1) cells, cellTicks z trialCost commitCost j)+1 at ft
    omega
  · obtain rfl : c = cells := by omega
    have guard : ¬ s 1 < s 19 := by simp only [Fin.lt_def,h₁,(ctx.values s hr).1,lt_self_iff_false,not_false_eq_true]
    exact ⟨_,s,m,Runs.whileDone guard,by simp; rfl,hr,h₁,image,pre⟩
termination_by cells-c

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderInstallWidth

/-! # Native binary widths for the cube declaration header

The width of a field with `n` choices is the number of bits in `n - 1`.
The loop counts successive unsigned divisions by two, including when the
original input occupies the entire word.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderInstall

open VPVNP.BurstRAM

private def widthSetup : Code := .block [
  .constant 46 0, .constant 47 0, .constant 48 1, .constant 49 2,
  .ifLt 47 45 (.binary .sub 45 45 48) .nop]

private def widthStep : Code := .seq (.binary .div 45 45 49) (.binary .add 46 46 48)

/-- Read the field cardinality from register 45 and return its ceiling binary
logarithm in register 46. Registers 47 through 49 hold zero, one and two. -/
def width : Code := .seq widthSetup (.whileLt 47 45 widthStep)

/-- The width calculation executes only ordinary deterministic instructions. -/
theorem width_deterministic : width.deterministic = true := by decide

private theorem atom_length {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt} (run : Runs pub mac c s m es t mt) (atomic : c.isAtom = true) :
    es.length = 1 := by
  cases run <;> first | rfl | cases atomic

private theorem setup_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthSetup s m es t mt) : traceCost es = 6 := by
  rw [run.deterministic_cost (by decide)]
  simp only [widthSetup, Code.block, Runs.seq_iff] at run
  rcases run with ⟨_, _, _, _, rfl, r₁, _, _, _, _, rfl, r₂, _, _, _, _, rfl, r₃,
    _, _, _, fs, rfl, r₄, guard⟩
  have tail : fs.length = 2 := by
    cases guard with
    | atom h _ _ => cases h
    | ifLt branch =>
      split at branch <;> simp [atom_length branch rfl]
  simp [atom_length r₁ rfl, atom_length r₂ rfl, atom_length r₃ rfl, atom_length r₄ rfl, tail]

private theorem step_cost {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}
    {s m es t mt} (run : Runs pub mac widthStep s m es t mt) : traceCost es = 2 := by
  rw [run.deterministic_cost (by decide)]
  obtain ⟨_, _, _, _, rfl, halve, inc⟩ := Runs.seq_iff.mp run
  simp [atom_length halve rfl, atom_length inc rfl]

private theorem half_clog {n : ℕ} (hn : 0 < n) :
    Nat.clog 2 (n + 1) = Nat.clog 2 (n / 2 + 1) + 1 := by
  rw [Nat.clog_of_one_lt (by decide : 1 < 2) (by omega : 1 < n + 1)]
  congr 2
  omega

private theorem width_loop {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (n k : ℕ) (s : Bank w) (m : Memory w)
    (hn : readings s 45 = n) (hk : readings s 46 = k)
    (hz : readings s 47 = 0) (ho : readings s 48 = 1) (ht : readings s 49 = 2)
    (fit : k + Nat.clog 2 (n + 1) < 2 ^ w) :
    ∃ es t, Runs pub macros (.whileLt 47 45 widthStep) s m es t m ∧
      traceCost es = 1 + 3 * Nat.clog 2 (n + 1) ∧
      readings t 46 = k + Nat.clog 2 (n + 1) := by
  by_cases pos : 0 < n
  · have halves := half_clog pos
    have inc : k + 1 < 2 ^ w := by omega
    have safe : widthStep.safeReadOnly w (readings pub) (readings m) (readings s) := by
      simp (config := {decide := true}) [widthStep, Code.safeReadOnly, Code.evalNat,
        addressOpFits, hk, ho, ht, inc]
    obtain ⟨es,t,r,_,eq⟩ := widthStep.runReadOnly pub macros m s safe
    have next (j : Reg) := congrFun eq j
    obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n / 2) (k + 1) t m
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hn, ht]
        using next 45)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, addressOp, hk, ho]
        using next 46)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, hz] using next 47)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ho] using next 48)
      (by simpa (config := {decide := true}) [widthStep, Code.evalNat, ht] using next 49)
      (by omega)
    have guard : s 47 < s 45 := show readings s 47 < readings s 45 by omega
    refine ⟨_,u,.whileStep guard r loop,?_,by omega⟩
    change 1 + traceCost (es ++ fs) = _
    rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
      VPVNP.RAMBuckets.cost_append ..]
    rw [step_cost r, cl, halves]
    omega
  · have zero : n = 0 := by omega
    have guard : ¬ s 47 < s 45 := show ¬ readings s 47 < readings s 45 by omega
    exact ⟨_,s,.whileDone guard,by change 1 = _; simp [zero],by simp [zero,hk]⟩
termination_by n
decreasing_by omega

private theorem width_keeps (j : Reg) (hj : j.val < 45 ∨ 50 < j.val) : width.keeps j = true := by
  have ne (k : Reg) (h : 45 ≤ k.val ∧ k.val ≤ 50) : j ≠ k := by
    rintro rfl
    omega
  simp [width,widthSetup,widthStep,Code.block,Code.keeps,ne 45 (by decide),
    ne 46 (by decide),ne 47 (by decide),ne 48 (by decide),ne 49 (by decide)]

/-- The returned width and the exact trace cost of the deterministic calculation. -/
theorem width_exact {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    ∃ es t, Runs pub macros width s m es t m ∧
      traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) ∧
      readings t 46 = Nat.clog 2 (readings s 45) := by
  let n := readings s 45
  have safe : widthSetup.safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [widthSetup, Code.block, Code.safeReadOnly, Code.evalNat,
      addressOpFits]
    exact ⟨fun h => by simp [h] at hw, hw, fun h => h⟩
  obtain ⟨es,t,first,_,eq⟩ := widthSetup.runReadOnly pub macros m s safe
  have setup : readings t 45 = n - 1 ∧ readings t 46 = 0 ∧ readings t 47 = 0 ∧
      readings t 48 = 1 ∧ readings t 49 = 2 := by
    rw [eq]
    by_cases hp : 0 < readings s 45
    · simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,addressOp,hp]
    · have z : readings s 45 = 0 := by omega
      simp (config := {decide := true}) [n,widthSetup,Code.block,Code.evalNat,z]
  obtain ⟨pred,zero,h47,h48,h49⟩ := setup
  have log : Nat.clog 2 ((n - 1) + 1) = Nat.clog 2 n := by cases n <;> simp
  have bound : Nat.clog 2 n ≤ w := Nat.clog_le_of_le_pow (s 45).isLt.le
  obtain ⟨fs,u,loop,cl,ret⟩ := width_loop pub macros (n - 1) 0 t m pred zero h47 h48 h49
    (by rw [log, Nat.zero_add]; exact bound.trans_lt Nat.lt_two_pow_self)
  refine ⟨_, u, first.seq loop, ?_, by simpa [log,n] using ret⟩
  change traceCost (es ++ fs) = 7 + 3 * Nat.clog 2 n
  rw [show traceCost (es ++ fs) = traceCost es + traceCost fs from
    VPVNP.RAMBuckets.cost_append .., setup_cost first, cl, log]
  omega

/-- Four constants and a guarded decrement take six ticks, each halving takes
three ticks including the loop guard, and the final guard takes one tick. -/
theorem width_ticks {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} (hw : 2 < 2 ^ w) (run : Runs pub macros width s m es t mt) :
    traceCost es = 7 + 3 * Nat.clog 2 (readings s 45) := by
  obtain ⟨_, _, witness, cost, _⟩ := width_exact pub macros s m hw
  rw [(run.unique_of_deterministic width_deterministic witness).1, cost]

/-- The fixed machine computes the ceiling binary logarithm within a linear
number of ticks in the resulting field width. Its memory and the caller's
registers outside the reserved scratch interval retain their exact readings. -/
theorem width_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (hw : 2 < 2 ^ w) :
    BoundedRun pub macros width s m (12 + 4 * Nat.clog 2 (readings s 45))
      (fun z => z.reg 46 = Nat.clog 2 (readings s 45) ∧ z.mem = readings m ∧
        ∀ j : Reg, (j.val < 45 ∨ 50 < j.val) → z.reg j = readings s j) := by
  obtain ⟨es,t,run,cost,ret⟩ := width_exact pub macros s m hw
  refine ⟨es, t, m, run, by omega, ret, rfl, ?_⟩
  intro j hj
  exact congrArg Fin.val (run.keepsReg (width_keeps j hj))

end RoutingISA.HeaderInstall

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAHeaderDecodeTotals

/-! # Native construction of the cube declaration's column totals

The two counted loops sum the actual claimed row words and store one total
per coordinate. A column accumulator occupies one register; the claimed
row array is preserved. These totals subsequently undergo the least-minimum
check and are derived entirely from the decoded common declaration.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.HeaderTotals

open VPVNP.BurstRAM Finset

/-- Prefix of the `j`-th column in the row-major claimed table. -/
def sumAt (mem : ℕ → ℕ) (base dim j k : ℕ) : ℕ :=
  ∑ l ∈ range k, mem (base+l*dim+j)

/-- Shared memory after storing the first `columns` totals. -/
def image (mem : ℕ → ℕ) (base target dim rows columns : ℕ) (x : ℕ) :=
  if target ≤ x ∧ x < target+columns then sumAt mem base dim (x-target) rows else mem x

private theorem store_image (mem : ℕ → ℕ) (base target dim rows j : ℕ) :
    Function.update (image mem base target dim rows j) (target+j) (sumAt mem base dim j rows) =
      image mem base target dim rows (j+1) := by
  funext x
  by_cases he : x = target+j
  · subst x
    simp [image]
  · rw [Function.update_of_ne he]
    have same : (target ≤ x ∧ x < target+j) ↔ (target ≤ x ∧ x < target+(j+1)) := by omega
    simp only [image, same]

/-- Setup for scanning the dense table in column order. -/
def init : Code := .block [.constant 36 1, .constant 37 0]

/-- Reset the row cursor and the column accumulator. -/
def beginColumn : Code := .block [.constant 38 0, .constant 39 0]

/-- Read a single claimed row word and add it to the running column sum. -/
def entry : Code := .block [.binary .mul 40 38 32, .binary .add 40 30 40,
  .binary .add 40 40 37, .load 41 40, .binary .add 39 39 41, .binary .add 38 38 36]

/-- Write a completed column and advance the coordinate cursor. -/
def endColumn : Code := .block [.binary .add 40 31 37, .store 40 39, .binary .add 37 37 36]

/-- One column visits exactly the row count stored in register 33. -/
def column : Code := .seq beginColumn (.seq (.whileLt 38 33 entry) endColumn)

/-- Native table pass, given claimed and total bases in 30 and 31, dimension in
32, and row count in 33. -/
def program : Code := .seq init (.whileLt 37 32 column)

/-- The exact upper bound from the loop guards, arithmetic, probes, and stores. -/
def cost (dim rows : ℕ) : ℕ := 3+dim*(7*rows+7)

private def ready (base target dim rows : ℕ) (z : NatState) :=
  z.reg 30 = base ∧ z.reg 31 = target ∧ z.reg 32 = dim ∧ z.reg 33 = rows ∧ z.reg 36 = 1

private theorem ready_keep {base target dim rows : ℕ} {z : NatState} {c : Code} (env : Arg → ℕ)
    (h : ready base target dim rows z) (pr : c.protects 37 = true) :
    ready base target dim rows (c.fixedEval env z) :=
  ⟨(c.fixedEval_protected _ z pr 30 (by decide)).trans h.1,
    (c.fixedEval_protected _ z pr 31 (by decide)).trans h.2.1,
    (c.fixedEval_protected _ z pr 32 (by decide)).trans h.2.2.1,
    (c.fixedEval_protected _ z pr 33 (by decide)).trans h.2.2.2.1,
    (c.fixedEval_protected _ z pr 36 (by decide)).trans h.2.2.2.2⟩

/-- Execute the complete sparse public header pass. Every claimed word is
read exactly once and each returned total is the corresponding mathematical
column sum, including when the column or row count is zero. -/
theorem run {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (base target dim rows cap : ℕ)
    (rb : (r 30).val = base) (rt : (r 31).val = target) (rd : (r 32).val = dim)
    (rr : (r 33).val = rows) (one : 1 < 2^w)
    (srcRoom : base+rows*dim ≤ 2^w) (dstRoom : target+dim ≤ 2^w)
    (sep : base+rows*dim ≤ target ∨ target+dim ≤ base)
    (wordRoom : rows*cap < 2^w)
    (bounded : ∀ j < dim, ∀ k < rows, readings m (base+k*dim+j) ≤ cap) :
    BoundedRun pub mac program r m (cost dim rows) fun z =>
      z.mem = image (readings m) base target dim rows dim := by
  let sums := sumAt (readings m) base dim
  let img := image (readings m) base target dim rows
  let P j z := ready base target dim rows z ∧ z.reg 37 = j ∧ z.mem = img j
  have preg j z (h : P j z) : z.reg 37 = j ∧ z.reg 32 = dim := ⟨h.2.1,h.1.2.2.1⟩
  have pstep j (hj : j < dim) (u : Bank w) (mm : Memory w) (hz : P j (.ofWords u mm)) :
      BoundedRun pub mac column u mm (7*rows+6) (P (j+1)) := by
    let Q k z := P j z ∧ z.reg 38 = k ∧ z.reg 39 = sums j k
    have qreg k z (h : Q k z) : z.reg 38 = k ∧ z.reg 33 = rows := ⟨h.2.1,h.1.1.2.2.2.1⟩
    have qstep k (hk : k < rows) (v : Bank w) (mv : Memory w) (hq : Q k (.ofWords v mv)) :
        BoundedRun pub mac entry v mv 6 (Q (k+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,h38,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have stride : k*dim+j < rows*dim :=
        (Nat.add_lt_add_left hj _).trans_le (by simpa only [Nat.succ_mul] using Nat.mul_le_mul_right dim hk)
      have addr : base+k*dim+j < 2^w := by omega
      have keep : img j (base+k*dim+j) = readings m (base+k*dim+j) := by
        unfold img image
        rw [ite_eq_right (by omega)]
      have load : (NatState.ofWords v mv).mem (base+k*dim+j) = readings m (base+k*dim+j) := (congrFun hm _).trans keep
      have next : sums j (k+1) = sums j k + readings m (base+k*dim+j) := sum_range_succ ..
      have sumFit : sums j (k+1) < 2^w := by
        calc
          _ ≤ ∑ _ ∈ range (k+1), cap :=
            sum_le_sum fun l hl => bounded j hj l ((mem_range.mp hl).trans_le hk)
          _ = (k+1)*cap := by simp
          _ ≤ rows*cap := Nat.mul_le_mul_right cap hk
          _ < _ := wordRoom
      have safe : entry.fixedSafe w (readings pub) z := by
        have vfit : k+1 < 2^w := Nat.lt_of_le_of_lt hk (rr ▸ (r 33).isLt)
        simp (config := {decide := true}) [entry,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h30,h32,h36,h37,h38,h39,load]
        omega
      apply (entry.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),
        (entry.fixedEval_protected _ z (by decide : entry.protects 38 = true) 37 (by decide)).trans h37,hm⟩,?_,?_⟩ <;>
        simp (config := {decide := true}) [entry,Code.block,Code.fixedEval,Code.evalNat,addressOp,
          h30,h32,h36,h37,h38,h39,load,next]
    have start := beginColumn.runFixed pub mac u mm (by
      simp [beginColumn,Code.block,Code.fixedSafe,Code.safeReadOnly])
    have initQ (v : Bank w) (mv : Memory w) (h : NatState.ofWords v mv =
        beginColumn.fixedEval (readings pub) (.ofWords u mm)) : Q 0 (.ofWords v mv) := by
      rw [h]
      refine ⟨⟨ready_keep _ hz.1 (by decide),
        (beginColumn.fixedEval_protected _ _ (by decide : beginColumn.protects 38 = true) 37 (by decide)).trans hz.2.1,
        hz.2.2⟩,?_,?_⟩ <;> simp (config := {decide := true}) [beginColumn,Code.block,Code.fixedEval,Code.evalNat,sums,sumAt]
    have finish (v : Bank w) (mv : Memory w) (hq : Q rows (.ofWords v mv)) :
        BoundedRun pub mac endColumn v mv 3 (P (j+1)) := by
      let z := NatState.ofWords v mv
      obtain ⟨⟨hr,h37,hm⟩,_,h39⟩ := hq
      obtain ⟨h30,h31,h32,h33,h36⟩ := hr
      have safe : endColumn.fixedSafe w (readings pub) z := by
        have inc : j+1 < 2^w := Nat.lt_of_le_of_lt hj (rd ▸ (r 32).isLt)
        simp (config := {decide := true}) [endColumn,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
          Code.safeReadOnly,addressOpFits,addressOp,z,h31,h36,h37]
        omega
      apply (endColumn.runFixed pub mac v mv safe).mono le_rfl
      rintro y rfl
      refine ⟨ready_keep _ (z := z) ⟨h30,h31,h32,h33,h36⟩ (by decide),?_,?_⟩
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h36,h37]
      · simp (config := {decide := true}) [endColumn,Code.block,Code.fixedEval,Code.evalNat,addressOp,h31,h37,h39,hm,
          img,sums,store_image]
    have stage := start.seq fun v mv hh => (run_counted_loop pub mac 38 33 entry rows 6 Q qreg qstep 0
      (Nat.zero_le _) v mv (initQ v mv hh)).seq finish
    exact stage.mono (by change 2+((rows-0)*(6+1)+1+3) ≤ _; omega) fun _ h => h
  have initial := init.runFixed pub mac r m (by
    change 1 < 2^w ∧ 0 < 2^w
    omega)
  have p0 (u : Bank w) (mm : Memory w) (he : NatState.ofWords u mm = init.fixedEval (readings pub) (.ofWords r m)) :
      P 0 (.ofWords u mm) := by
    rw [he]
    refine ⟨?_,?_,?_⟩
    · simp (config := {decide := true}) [ready,init,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,readings,rb,rt,rd,rr]
    · simp (config := {decide := true}) [init,Code.block,Code.fixedEval,Code.evalNat]
    · funext x
      simp [init,Code.block,Code.fixedEval,Code.evalNat,img,image,NatState.ofWords]
  have stage := initial.seq fun u mm he => run_counted_loop pub mac 37 32 column dim (7*rows+6) P
    preg pstep 0 (Nat.zero_le _) u mm (p0 u mm he)
  exact stage.mono (by unfold cost; change 2+((dim-0)*(7*rows+6+1)+1) ≤ _; rw [Nat.sub_zero]; exact le_of_eq (by ring)) fun _ h => h.2.2

end RoutingISA.HeaderTotals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubePairDirectoryModel

/-! # Numeric fields of the ordered label-pair directory

The cube rank uses digits in radix `d²` and the orientation uses the first
coordinate. The remaining comparison bits form the vertex ordinal. All label
digits are read least significant first.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.PairDirectory

open Finset RoutingISA

/-- Symbol at coordinate `i` of the packed product label. -/
def digit (d x i : ℕ) := x / d^i % d

/-- Rank of the increasing pair of symbols at one coordinate. -/
def pairDigit (d u v i : ℕ) := min (digit d u i) (digit d v i)*d + max (digit d u i) (digit d v i)

/-- One bit recording whether the source symbol is the larger symbol. -/
def flip (d u v i : ℕ) := (decide (digit d v i < digit d u i)).toNat

/-- Rank of the prefix of the sorted symbol pairs. -/
def cubeRank (d u v k : ℕ) := ∑ i ∈ range k, pairDigit d u v i * (d*d)^i

/-- Binary ordinal of the vertex on coordinates beyond the first. -/
def vertexNo (d u v k : ℕ) := ∑ i ∈ range k, if i=0 then 0 else flip d u v i*2^(i-1)

/-- Orientation of the nonempty prefix. -/
def orientation (d u v k : ℕ) := if k=0 then 0 else flip d u v 0

/-- The prefix is a packet precisely if its two labels differ at every scanned symbol. -/
def kind (d u v : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => if digit d u i = digit d v i then 0 else kind d u v i

/-- The numeric kind discriminates full pairs from retained singletons. -/
theorem kind_one_iff (d u v k : ℕ) : kind d u v k = 1 ↔ ∀ i < k, digit d u i ≠ digit d v i := by
  induction k with
  | zero => simp [kind]
  | succ k ih => rw [kind, Nat.forall_lt_succ_right, ← ih]; split <;> simp_all

/-- Bank ordinal of block zero of this oriented packet. -/
def firstPacketIndex (d u v k blocks : ℕ) := (cubeRank d u v k*2 + orientation d u v k)*blocks

/-- The pair rank is a genuine radix-`d²` digit. -/
theorem pairDigit_lt (d u v i : ℕ) (hd : 0 < d) : pairDigit d u v i < d*d := by
  have hu : digit d u i < d := Nat.mod_lt _ hd
  have hv : digit d v i < d := Nat.mod_lt _ hd
  have hlo : min (digit d u i) (digit d v i) + 1 ≤ d := (min_le_left ..).trans_lt hu
  have hhi : max (digit d u i) (digit d v i) < d := max_lt hu hv
  have h := Nat.mul_le_mul_right d hlo
  rw [Nat.succ_mul] at h
  unfold pairDigit
  omega

/-- The accumulated prefix fits the corresponding radix power. -/
theorem cubeRank_lt (d u v k : ℕ) (hd : 0 < d) : cubeRank d u v k < (d*d)^k := by
  induction k with
  | zero => simp [cubeRank]
  | succ k ih =>
    have h := Nat.mul_le_mul_left ((d*d)^k) (Nat.succ_le_of_lt (pairDigit_lt d u v k hd))
    rw [Nat.mul_succ] at h
    simp only [cubeRank, Finset.sum_range_succ, pow_succ]
    change cubeRank d u v k + _ < _
    rw [Nat.mul_comm (pairDigit d u v k)]
    omega

/-- The accumulated vertex ordinal fits in the binary digit bound. -/
theorem vertexNo_lt (d u v k : ℕ) : vertexNo d u v k < 2^k := by
  induction k with
  | zero => simp [vertexNo]
  | succ k ih =>
    have hb : flip d u v k ≤ 1 := Bool.toNat_le _
    have hp : 2^(k-1) ≤ 2^k := Nat.pow_le_pow_right (by decide) (by omega)
    have hm := Nat.mul_le_mul_right (2^(k-1)) hb
    simp only [Nat.one_mul] at hm
    simp only [vertexNo, Finset.sum_range_succ, pow_succ]
    change vertexNo d u v k + _ < _
    split <;> omega

/-- Layout loaded from the common frame and declaration header. -/
structure Layout where
  /-- Native frame base. -/
  frame : ℕ
  /-- Declaration-header address from frame word 63. -/
  header : ℕ
  /-- Symbol count per coordinate. -/
  d : ℕ
  /-- Number of product coordinates. -/
  axes : ℕ
  /-- Blocks in each ordered pair. -/
  blocks : ℕ
  /-- First word of the three-field directory. -/
  table : ℕ

/-- Number of product labels. -/
def Layout.Z (l : Layout) := l.d^l.axes

/-- Number of ordered label pairs. -/
def Layout.count (l : Layout) := l.Z*l.Z

/-- Register ABI for the outer pair loop. Register 9 is its counter. -/
def Layout.param (l : Layout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.d | 4 => l.axes | 5 => l.Z
  | 6 => l.blocks | 7 => l.table | 8 => l.count | 10 => l.d*l.d | _ => 0

/-- Registers fixed throughout both counted loops. -/
def Layout.Ready (l : Layout) (z : NatState) := ∀ j : Reg, j.val ≤ 10 → j.val ≠ 9 → z.reg j = l.param j.val

/-- Runtime capacities for the actual addresses and ordinary numeric intermediates. -/
structure Layout.Fits (l : Layout) (w : ℕ) : Prop where
  positive : 0 < l.d
  axes : l.axes < 2^w
  radix : l.d*l.d < 2^w
  vertices : 2^l.axes < 2^w
  /-- Includes the unscaled oriented ordinal even if the number of blocks is zero. -/
  packets : 2*l.count*(l.blocks+1) < 2^w
  directory : l.table + 3*l.count < 2^w
  frame : l.frame+91 < 2^w
  header : l.header+7 < 2^w

/-- The radix-square width and the ordered-pair table have identical capacity. -/
theorem Layout.radixPower (l : Layout) : (l.d*l.d)^l.axes = l.count := by rw [mul_pow]; rfl

/-- Directory field at an absolute linear index. -/
def Layout.entry (l : Layout) (q f : ℕ) : ℕ :=
  let u := q/l.Z
  let v := q%l.Z
  match f with
  | 0 => kind l.d u v l.axes
  | 1 => firstPacketIndex l.d u v l.axes l.blocks
  | _ => vertexNo l.d u v l.axes

/-- Prefix image of the actual directory in shared word memory. -/
structure Image (l : Layout) (orig : ℕ → ℕ) (q : ℕ) (mem : ℕ → ℕ) : Prop where
  fields : ∀ i < q, ∀ f < 3, mem (l.table+3*i+f) = l.entry i f
  outside : ∀ a, (a < l.table ∨ l.table+3*q ≤ a) → mem a = orig a

end Cube.PairDirectory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeLabelISAEdgeRows

/-! # Identifying native cable contributions with the public mean numerators -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LabelTrial

open Cube.MeanChoice

/-- The width descriptor viewed from its source (direction zero) or its destination. -/
def orientedCable {C : Type*} (dir : ℕ) (c other : C) (width : ℕ) : Traffic C :=
  if dir = 0 then .cable c other width else .cable other c width

/-- The two integers computed by the native edge fragment are the scaled
conditional bin means before and after the trial. The old prefix fixes the
opposite endpoint exactly when its ordinal precedes the current cell. -/
theorem edgeContrib_rows {n z : ℕ} (s : Finset (Fin n)) (x : Fin n → Fin (z+1))
    (c other : Fin n) (v u j : Fin (z+1)) (dir width : ℕ) (hc : c ∉ s)
    (hne : other ≠ c) (hprefix : other ∈ s ↔ other < c) :
    let own := if dir = 0 then u.val else j.val
    let opp := if dir = 0 then j.val else u.val
    let b := edgeBefore (z+1) c.val other.val (x other).val opp width
    let row := orientedCable dir c other width
    b = rowNat s x (.inl (u,j)) row ∧
      edgeAfter (z+1) v.val own b =
        rowNat (insert c s) (Function.update x c v) (.inl (u,j)) row := by
  dsimp only
  by_cases hd : dir = 0 <;> by_cases ho : other < c
  all_goals
    have hm : other ∈ s ↔ other.val < c.val := hprefix
    simp only [hd,ite_true,ite_false,orientedCable,rowNat,edgeBefore,edgeAfter,factor,
      hc,Finset.mem_insert,Function.update_self,Function.update_of_ne hne,hne,
      hm,Fin.ext_iff,← Fin.lt_def,ho,false_or,or_false]
  all_goals split_ifs <;> simp_all

end RoutingISA.LabelTrial

end BorderVNP
end Computability
end OAI

end
