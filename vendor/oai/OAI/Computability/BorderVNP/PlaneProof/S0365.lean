module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0216
public import OAI.Computability.BorderVNP.PlaneProof.S0356
public import OAI.Computability.BorderVNP.PlaneProof.S0337
public import OAI.Computability.BorderVNP.PlaneProof.S0317
public import OAI.Computability.BorderVNP.PlaneProof.S0347
public import OAI.Computability.BorderVNP.PlaneProof.S0328
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0348
public import OAI.Computability.BorderVNP.PlaneProof.S0338
public import OAI.Computability.BorderVNP.PlaneProof.S0224

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeTeamOwnedGroups

/-! # The concrete owned-group program in the signed evaluator

The row-role scan scatters the incident packet and singleton streams, writes
one triple per owned vertex, recomputes the declared row and checks it. The
directory's frame-46 count is obtained from its final word cursor.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRows

open RoutingISA

/-- A strict role scatters its half cube and both singleton orientations, appends
its owned vertex triples, then checks the freshly recomputed declaration row. -/
def strictRole (n b h K s : ℕ) : Code :=
  (OwnedStages.strictSide n b h K s).seq (LocalRow.strictChecked n b h K s)

/-- A repeated-symbol role handles its one singleton orientation and checks
its declared directional lengths. -/
def diagonalRole (n b h K s : ℕ) : Code :=
  (OwnedStages.diagonalSide n).seq (LocalRow.diagonalChecked n b h K s)

/-- Start appending three-word vertex records at the directory pointer in field 78. -/
def startVertices : Code := readFrame 7 62 63 78

/-- Convert the advanced word cursor into a vertex count and publish it in frame 46. -/
def finishVertices : Code := .block [readFrame 54 62 63 78,.binary .sub 55 7 54,
  .constant 56 3,.binary .div 55 55 56,writeFrame 55 62 63 46]

/-- Complete finite native group-stage bytecode used before emitting packet-call identifiers. -/
def ownedGroups (n b h K s : ℕ) : Code := .block [startVertices,
  scan (strictRole n b h K s) (diagonalRole n b h K s),finishVertices]

end Cube.TeamRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamRowClockStages

/-! # Identification of the accepted row clock with the assembled native stages -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamRowClock

open RoutingISA RoutingISA.OwnedStages Physical

variable {n d blocks b h K s : ℕ}

/-- Charged ticks of the concrete local strict-row check, including the swap
which restores the sorted endpoint registers. -/
def strictCheckTicks (i : Fin (n+1)) (sym : Symbols d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) + DeclaredRow.strictCost i sym blocks b K h +
    3 + LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

/-- The diagonal check has one ordered scalar pass and leaves the symbol pair in place. -/
def diagonalCheckTicks (i : Fin (n+1)) (u : Fin d) (blocks b h K s : ℕ) :=
  (LocalRow.setup n b h K s).slots + (4*(n+1)+1) +
    (4+SingleTally.rowCost i u u (blocks*(h*b))) +
    LocalRow.finish.slots + ((n+1)*(CubeLengths.rowBody.slots+1)+1)

private theorem singleStage_ticks (D : Scatter.SingleRowData n d (blocks*(h*b))) :
    singleStageCost D = OwnedRowSetup.single.slots + singleTicks blocks (h*b) D.axis D.left D.right := rfl

/-- Both local sides of a strict pair have the cost of the actual packet stage,
the two initialized singleton stages with their swaps, the vertex stage, and the
local strict declaration check. -/
theorem strict_stage_cost (i : Fin (n+1)) (sym : Symbols d)
    (first second : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : first.axis = i ∧ second.axis = i) (left : first.left = sym.val.1 ∧ second.left = sym.val.2)
    (right : first.right = sym.val.2 ∧ second.right = sym.val.1) :
    let ticks := (packetStageCost n d blocks b h K s +
      (singleStageCost first + (3+(singleStageCost second+3))) + vertexStageCost n d blocks b h K s) +
      strictCheckTicks i sym blocks b h K s
    physicalRoleTicks blocks b h K s i sym.val.1 sym.val.2 = ticks ∧
      physicalRoleTicks blocks b h K s i sym.val.2 sym.val.1 = ticks := by
  dsimp only
  have pk : packetStageCost n d blocks b h K s =
      (OwnedRowSetup.packet n b h K s).slots + packetTicks n d blocks b h K s := rfl
  have vertex : vertexStageCost n d blocks b h K s = (OwnedRowSetup.packet n b h K s).slots +
      packetScan n d blocks (2+OwnedVertex.emitPacketCost n (Tally.selectorWidth n K h)) := rfl
  rw [pk,vertex,singleStage_ticks first,singleStage_ticks second,axis.1,axis.2,left.1,left.2,right.1,right.2]
  obtain ⟨t1,t2⟩ := tallyTicks_strict blocks b h K i sym
  simp only [physicalRoleTicks,checkedRoleTicks,strictSetupSlots,scatterRoleTicks,vertexTicks,
    strictCheckTicks,sym.property.ne,sym.property.ne',ite_false,t1,t2]
  constructor <;> omega

/-- A repeated-symbol pair has one initialized singleton stage and one local
diagonal declaration check, independent of the unvisited packet directory. -/
theorem diagonal_stage_cost (i : Fin (n+1)) (u : Fin d) (row : Scatter.SingleRowData n d (blocks*(h*b)))
    (axis : row.axis = i) (left : row.left = u) (right : row.right = u) :
    physicalRoleTicks blocks b h K s i u u = singleStageCost row + diagonalCheckTicks i u blocks b h K s := by
  rw [singleStage_ticks,axis,left,right]
  simp only [physicalRoleTicks,checkedRoleTicks,scatterRoleTicks,tallyTicks,vertexTicks,diagonalCheckTicks,ite_true]
  omega

end Cube.TeamRowClock

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedStrictSide

/-! # Full execution of an incident strict symbol row

The RAM reads the same delivered selector and crossing lists for either
incident group. It guesses that group's physical private bits, stores the
two ordered singleton families, and writes the exact three-word directory
records obtained by reading the packet bank that this execution produced.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Scatter Physical Physical.Owned Cube.Tally VPVNP.BurstRAM DiagonalResidueRAM Owned

variable {w n d blocks b h K s : ℕ}

/-- Physical addresses and singleton bits for an incident strict row. -/
structure SideData (n d blocks b h : ℕ) where
  /-- Address of the consecutive public powers of the alphabet size. -/
  power : ℕ
  /-- Address of the installed secondary header. -/
  header : ℕ
  /-- Start of the separate ordered singleton banks. -/
  bank : ℕ
  /-- Current append position in the vertex directory. -/
  out : ℕ
  /-- Actual routed singleton values for both orientations. -/
  value : Label (n+1) d × Label (n+1) d → Fin (blocks*(h*b)) → Bool

variable (D : PacketRowData n d blocks b h K s) (A : SideData n d blocks b h)

/-- The three physical memory updates before writing the directory. -/
def scattered (m : Memory w) : Memory w :=
  let p := D.before m (packetTrials n d blocks)
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank p.sel p.cross A.value
  let e := a.before p.mem (singlePairTrials n d)
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank p.sel e.1 A.value
  (c.before e.2 (singlePairTrials n d)).2

/-- Number of native instructions needed for the packet and ordered singleton
scatters, both orientation swaps, and the directory traversal. -/
def sideCost : ℕ :=
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank 0 0 A.value
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank 0 0 A.value
  packetStageCost n d blocks b h K s + (singleStageCost a+(3+(singleStageCost c+3))) +
    vertexStageCost n d blocks b h K s

/-- All real words, operands and disjoint addressed ranges needed by the native program. -/
structure SideReady (pub : Arg → Word w) (src : Set ℕ) (r : Bank w) (m : Memory w) : Prop where
  entry : Entry D.axis D.pair.val.1 D.pair.val.2 r
  group : readings r 3 = (if D.high then D.pair.val.2 else D.pair.val.1).val
  sel : r 36 = word w D.selector
  cross : r 37 = word w D.crossing
  output : readings r 7 = A.out
  stride : D.stride = bankWidth n b h K s
  loaded : (layout D A.power A.header).Loaded n (readings pub) (readings m)
  fit : PacketRoom (layout D A.power A.header) w n b h K s (pub 0).val
  singleFit : SingleRoom w n d (blocks*(h*b)) (pub 0).val A.bank
  protect : Protected (layout D A.power A.header) n (pub 0).val src
  frameZ : (pub 0).val+56 ∈ src
  frameBank : (pub 0).val+88 ∈ src
  zAt : readings m ((pub 0).val+56) = d^(n+1)
  bankAt : readings m ((pub 0).val+88) = A.bank
  sels : Resident src m D.selector (commonSelectors D.select D.axis D.pair)
  crosses : Resident src m D.crossing (commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2))
  packetDest : ∀ p : Packet n d blocks, p.1.1 D.axis = D.pair → ∀ j < bankWidth n b h K s,
    OwnedVertex.bankAt D.base D.stride p+j ∉ src ∧ OwnedVertex.bankAt D.base D.stride p+j < 2^w
  singleDest : ∀ u v : Label (n+1) d, ∀ j < blocks*(h*b),
    let addr := singleBase A.bank (d^(n+1)) (blocks*(h*b)) (finFunctionFinEquiv u).val (finFunctionFinEquiv v).val+j
    addr ∉ src ∧ addr < 2^w
  packetsBeforeSingletons : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank
  singletonsBeforeDirectory : A.bank+d^(n+1)*d^(n+1)*(blocks*(h*b)) ≤ A.out
  directoryRoom : A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) < 2^w

/-- Exact outer control registers, two stream cursors, dense directory append
position and the full memory, including all previous directory words. -/
structure SideResult (src : Set ℕ) (r : Bank w) (m : Memory w) (t : Bank w) (mt : Memory w) : Prop where
  keep : ∀ j, Control j → j ≠ 7 → t j = r j
  selector : t 36 = word w (D.selector+(commonSelectors D.select D.axis D.pair).length)
  crossing : t 37 = word w (D.crossing+(commonCrossings b D.axis D.pair D.select D.supply (fun z => A.value z.1.val z.2)).length)
  output : readings t 7 = A.out+(2*blocks*(d.choose 2)^n)*(3*2^n)
  image : readings mt = (OwnedVertex.rowImage (blocks := blocks) D.axis D.pair D.high D.base D.stride
    (selectorWidth n K h) A.out (readings (scattered D A m)) (packetTrials n d blocks)).2
  source : ∀ j ∈ src, j < A.out → mt j = m j
  above : ∀ j ∈ src, A.out+(2*blocks*(d.choose 2)^n)*(3*2^n) ≤ j → mt j = m j

/-- All packet selector words survive both later singleton passes. -/
theorem scattered_stored (m : Memory w) (positive : 1 < 2^w) (stride : bankWidth n b h K s ≤ D.stride)
    (separate : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.bank) (p : Packet n d blocks) (hp : p.1.1 D.axis = D.pair) :
    SelectorRead.Stored (readings (scattered D A m)) (OwnedVertex.bankAt D.base D.stride p) (D.select p) := by
  let t := (packetRowEquiv D.axis D.pair).symm ⟨p,hp⟩
  have he : (packetRowEquiv D.axis D.pair t).val = p := congrArg Subtype.val (Equiv.apply_symm_apply ..)
  have idx := trialPacketIndex_lt D.axis D.pair t.val
  rw [trialPacketIndex_eq D.axis D.pair t,he] at idx
  have step := Nat.mul_le_mul_right D.stride idx
  change (packetIndex p+1)*D.stride ≤ _ at step
  rw [Nat.add_mul,one_mul] at step
  have width : selectorWidth n K h ≤ D.stride := by unfold bankWidth supplyBase at stride; omega
  intro j
  have below : OwnedVertex.bankAt D.base D.stride p+j.val < A.bank := by
    unfold OwnedVertex.bankAt
    have bound := j.isLt
    omega
  unfold scattered readings
  rw [SingleRowData.before_below_bank _ _ _ _ below,SingleRowData.before_below_bank _ _ _ _ below]
  exact D.final_stored m positive stride p hp j

/-- On each incident side, the native row realizes the prescribed physical
private choices and appends the records for exactly its owned half-cubes. -/
theorem strictSide_run (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (src : Set ℕ)
    (r : Bank w) (m : Memory w) (ready : SideReady D A pub src r m) :
    TraceRun pub mac (strictSide n b h K s) r m (rowChoices packetTrialValid D.choices) (sideCost D A)
      (SideResult D A src r m) := by
  let np := packetTrials n d blocks
  let ns := singlePairTrials n d
  let ep := D.before m np
  let a := D.singletonRow D.pair.val.1 D.pair.val.2 A.bank ep.sel ep.cross A.value
  let ea := a.before ep.mem ns
  let c := D.singletonRow D.pair.val.2 D.pair.val.1 A.bank ep.sel ea.1 A.value
  let ec := c.before ea.2 ns
  let l := layout D A.power A.header
  have start := strictScatter_run D pub mac src r m A.power A.header A.bank A.value ready.entry ready.group
    ready.sel ready.cross ready.stride ready.loaded ready.fit ready.singleFit ready.protect ready.frameZ ready.frameBank
    ready.zAt ready.bankAt ready.sels ready.crosses ready.packetDest ready.singleDest
  change TraceRun pub mac (strictScatter n b h K s) r m
    (rowChoices packetTrialValid D.choices ++ (rowChoices a.selected a.localBits ++ rowChoices c.selected c.localBits)) _ _ at start
  rw [strictChoices a D.pair.property.ne,strictChoices c D.pair.property.ne',List.append_nil,List.append_nil] at start
  have run := start.seq (Q := SideResult D A src r m) (fun u mu ⟨keep,hs,hc,hm,ending,unchanged⟩ => by
    have hu : mu = scattered D A m := hm
    have positive : 1 < 2^w := by have := ready.fit.layout.primary; omega
    have stored := scattered_stored D A m positive ready.stride.ge ready.packetsBeforeSingletons
    have bound : D.base+(d*d)^(n+1)*2*blocks*D.stride ≤ A.out :=
      ready.packetsBeforeSingletons.trans ((Nat.le_add_right ..).trans ready.singletonsBeforeDirectory)
    apply (vertexStage_run l D pub mac u mu A.out (ready.entry.keep keep) ((congrArg Fin.val (keep 3 (by decide))).trans ready.group)
      (ready.protect.loaded ready.loaded unchanged) ready.fit rfl ready.stride ((congrArg Fin.val (keep 7 (by decide))).trans ready.output)
      bound ready.directoryRoom (hu ▸ stored)).mono le_rfl
    rintro t mt ⟨rest,h36,h37,output,image⟩
    have low := (OwnedVertex.rowImage_frame (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np).2
    have high := OwnedVertex.rowImage_above (blocks := blocks) D.axis D.pair D.high D.base D.stride
      (selectorWidth n K h) A.out (readings mu) np
    dsimp only at high
    rw [OwnedVertex.rowImage_cursor,OwnedVertex.selectedPrefix_end] at high
    exact ⟨fun j hj h7 => (rest j hj h7).trans (keep j hj),
      h36.trans (hs.trans (congrArg (word w) (D.final_cursors m).1)),
      h37.trans (hc.trans (congrArg (word w) ending)),output,hu ▸ image,
      fun j hj hlow => Fin.ext (((congrFun image j).trans (low j hlow)).trans (congrArg Fin.val (unchanged j hj))),
      fun j hj hhigh => Fin.ext (((congrFun image j).trans (high j hhigh)).trans (congrArg Fin.val (unchanged j hj)))⟩)
  have ticks : packetStageCost n d blocks b h K s +
      (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s = sideCost D A := rfl
  change TraceRun pub mac (strictSide n b h K s) r m (_ ++ []) (packetStageCost n d blocks b h K s +
    (singleStageCost a+(3+(singleStageCost c+3))) + vertexStageCost n l.d l.blocks b h K s) _ at run
  rwa [List.append_nil,ticks] at run

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeScatterPaddingBanksRow

/-! # Concrete three-pass and diagonal updates of the physical view banks -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.Padding.Banks

open Physical Physical.Owned Physical.VertexIndex Scatter RoutingISA VPVNP.BurstRAM Tally

variable {n d blocks b h K s w : ℕ} (A : Data n d blocks b h K s)

/-- The packet scatter, then the two singleton orientations, using each preceding
stage's actual returned selector and crossing cursors and its complete memory. -/
def Data.strictMem (pair : Symbols d) (high : Bool) (sel cross : ℕ) (m : Memory w) : Memory w :=
  let D := A.packet pair high sel cross
  let endP := D.before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  (second.before endA.2 (singlePairTrials n d)).2

/-- Scatter update at one actual ordered endpoint view; the diagonal has only one
singleton family, and the lower and upper rows visit the two sides of each packet. -/
def Data.rowMem (left right : Fin d) (sel cross : ℕ) (m : Memory w) : Memory w :=
  if lt : left < right then A.strictMem ⟨(left,right),lt⟩ false sel cross m
  else if gt : right < left then A.strictMem ⟨(right,left),gt⟩ true sel cross m
  else ((A.single left right sel cross).before m (singlePairTrials n d)).2

/-- All three stages of a strict endpoint view retain every previously correct local input. -/
theorem Data.strict_keeps (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool)
    (sel cross : ℕ) (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.strictMem pair high sel cross m) x :=
  A.single_keeps sep _ _ _ _ _ x (A.single_keeps sep _ _ _ _ _ x (A.packet_keeps sep hw pair high sel cross m x old))

/-- The memory returned by either kind of native row retains all earlier reads. -/
theorem Data.row_keeps (sep : A.Separate) (hw : 0 < w) (left right : Fin d) (sel cross : ℕ)
    (m : Memory w) (x : View n d blocks (h*b)) (old : A.Holds m x) :
    A.Holds (A.rowMem left right sel cross m) x := by
  unfold Data.rowMem
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  split
  · exact A.strict_keeps sep hw _ _ _ _ _ _ old
  · exact A.single_keeps sep _ _ _ _ _ _ old

private theorem strict_single (sep : A.Separate) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (q : SingleSlot n d blocks (h*b)) (side : Bool)
    (hit : (q.1.val.1 A.axis = pair.val.1 ∧ q.1.val.2 A.axis = pair.val.2) ∨
      (q.1.val.1 A.axis = pair.val.2 ∧ q.1.val.2 A.axis = pair.val.1)) :
    A.Holds (A.strictMem pair high sel cross m) (.single q side) := by
  let endP := (A.packet pair high sel cross).before m (packetTrials n d blocks)
  let first := A.single pair.val.1 pair.val.2 endP.sel endP.cross
  let endA := first.before endP.mem (singlePairTrials n d)
  let second := A.single pair.val.2 pair.val.1 endP.sel endA.1
  rcases hit with ab | ba
  · apply A.single_keeps sep pair.val.2 pair.val.1 endP.sel endA.1 endA.2 (.single q side)
    exact first.final_slot endP.mem q ab.1 ab.2
  · exact second.final_slot endA.2 q ba.1 ba.2

private theorem strict_vertex (sep : A.Separate) (hw : 0 < w) (pair : Symbols d) (high : Bool) (sel cross : ℕ)
    (m : Memory w) (p : Packet n d blocks) (v : Vertex (n+1))
    (inRow : p.1.1 A.axis = pair) (own : vertexLabel p v A.axis = groupSymbol p A.axis high) :
    A.Holds (A.strictMem pair high sel cross m) (.vertex p v) := by
  let D := A.packet pair high sel cross
  exact A.single_keeps sep _ _ _ _ _ _ (A.single_keeps sep _ _ _ _ _ _
    (D.final_vertexAt m hw le_rfl p inRow v own))

/-- A complete native iteration supplies every physical view designated by its ordered
row, even when the two ends of a singleton share the chosen coordinate symbol. -/
theorem Data.row_hits (sep : A.Separate) (hw : 0 < w) (sel cross : ℕ) (m : Memory w)
    (x : View n d blocks (h*b)) : A.Holds (A.rowMem (x.row A.axis).1 (x.row A.axis).2 sel cross m) x := by
  cases x with
  | single q side =>
    let u := q.1.val.1 A.axis
    let v := q.1.val.2 A.axis
    rcases lt_trichotomy u v with lt | eq | gt
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inl ⟨rfl,rfl⟩)
    · have same (sd : Bool) : A.Holds (A.rowMem u u sel cross m) (.single q sd) := by
        rw [Data.rowMem,dite_eq_right (lt_irrefl _),dite_eq_right (lt_irrefl _)]
        exact (A.single u u sel cross).final_slot m q rfl eq.symm
      cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [← eq]; exact same _
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [← eq]; exact same _
    · cases side
      · change A.Holds (A.rowMem u v _ _ _) _
        rw [Data.rowMem,dite_eq_right gt.not_gt,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
      · change A.Holds (A.rowMem v u _ _ _) _
        rw [Data.rowMem,dite_eq_left gt]
        exact strict_single A sep _ _ _ _ _ _ _ (Or.inr ⟨rfl,rfl⟩)
  | vertex p v =>
    have lt : (p.1.1 A.axis).val.1 < (p.1.1 A.axis).val.2 := (p.1.1 A.axis).property
    cases bit : cornerBits p v A.axis
    · change A.Holds (A.rowMem (((View.vertex p v : View n d blocks (h*b)).row A.axis).1) _ _ _ _) _
      simp only [View.row,bit,Bool.false_eq_true,ite_false,Data.rowMem,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]
    · simp only [View.row,bit,ite_true,Data.rowMem,dite_eq_right lt.not_gt,dite_eq_left lt]
      apply strict_vertex A sep hw _ _ _ _ _ _ _ rfl
      simp [vertexLabel,bit,groupSymbol]

end Cube.Padding.Banks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowSpace

/-! # Address separation and arithmetic bounds for the physical per-role tally -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical BorderVNP.Cube.Physical.Owned
open BorderVNP.Cube.Tally OwnedRowSetup

variable {l : Layout} {w n b h K s frame actual claimed : ℕ}

/-- The descriptor starts at the exclusive end of the global packet allocation. -/
theorem head_eq (l : Layout) (n b h K s : ℕ) : head l n b h K s =
    l.bank + (l.d*l.d)^(n+1)*2*l.blocks*bankWidth n b h K s := by
  unfold head metadataHead packetTrials
  rw [pow_succ]
  ring

/-- A legal selector prefix fits its physical packet's reservation. -/
theorem selector_room (n b h K s : ℕ) : selectorWidth n K h ≤ bankWidth n b h K s := by
  unfold bankWidth supplyBase
  omega

/-- Every packet ordinal occupies a position in the reserved oriented rectangular bank. -/
theorem index_lt {d blocks : ℕ} (p : Packet n d blocks) : packetIndex p < (d*d)^(n+1)*2*blocks := by
  let x := finFunctionFinEquiv (fun j => finProdFinEquiv (p.1.1 j).val)
  have hx : x.val < (d*d)^(n+1) := x.isLt
  have hb := Bool.toNat_le p.1.2
  have up : x.val*2+p.1.2.toNat+1 ≤ (d*d)^(n+1)*2 := by omega
  have mul := Nat.mul_le_mul_right blocks up
  rw [Nat.add_mul,one_mul] at mul
  change (x.val*2+p.1.2.toNat)*blocks+p.2.val < _
  have := p.2.isLt
  omega

/-- Every actual selector bit lies after the shared declaration array and before
the temporary native descriptor. -/
theorem packetWord_between (p : Packet n l.d l.blocks) (j : Fin (selectorWidth n K h)) :
    let x := l.bank+packetIndex p*bankWidth n b h K s+j.val
    l.bank ≤ x ∧ x < head l n b h K s := by
  intro x
  have hp := Nat.mul_le_mul_right (bankWidth n b h K s) (index_lt p)
  rw [Nat.succ_mul] at hp
  have hj := j.isLt.trans_le (selector_room n b h K s)
  dsimp only [x]
  rw [head_eq]
  omega

/-- Actual nonoverlapping reservations furnish all packet-tallier room and
preservation facts, including its full metadata and rectangular bank. -/
theorem packetRooms (space : Space l w n b h K s frame actual claimed) :
    PacketTally.Rooms w n l.d l.blocks K h actual (head l n b h K s+8) (head l n b h K s)
      l.bank (bankWidth n b h K s) := by
  have bound := space.endRoom
  have bank := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have cl := space.beforeBank
  refine ⟨by omega,space.trials,space.positive,selector_room ..,(head_eq l n b h K s) ▸ (by omega),
    by omega,by omega,.inr (by omega),?_,?_⟩
  · intro k hk
    exact ⟨.inr (by omega),.inl (by omega)⟩
  · intro a left right
    rw [← head_eq] at right
    exact ⟨.inr (by omega),.inl (by omega)⟩

/-- Claims are protected from the local subtotal and the packet decoder's digit writes. -/
theorem claimOutside (space : Space l w n b h K s frame actual claimed) (lo hi : Fin l.d)
    (j : Fin (n+1)) :
    PacketTally.Outside n h actual (head l n b h K s+8) (atPair claimed l.d n lo.val hi.val+j.val) := by
  have bank := row_before_bank space lo hi
  have bankEnd := bank_le_head l n b h K s
  have ac := space.beforeClaim
  have start : claimed ≤ atPair claimed l.d n lo.val hi.val := by simp [atPair]
  have hi := j.isLt
  exact ⟨.inr (by omega),.inl (by omega)⟩

/-- The numerical declaration cap bounds every recomputed incident subtotal at
every grouping coordinate, even before the least-coordinate check. -/
theorem subtotal_le_cap {d blocks : ℕ} (select : Packet n d blocks → Selector n K h)
    (i j : Fin (n+1)) (pair : Sym2 (Fin d)) :
    subtotals itemRow (crossCount b s select) i pair j ≤ declarationCap n d blocks b h s := by
  apply le_trans _ (cutWidth_le_cap b s select j)
  rw [← sum_pair_lengths b s select i j]
  exact Finset.single_le_sum (f := fun row => subtotals itemRow (crossCount b s select) i row j)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ pair)

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISALocalRowSetup

/-! # Complete physical setup for verifying one owned cube declaration row -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.LocalRow

open VPVNP.BurstRAM BorderVNP.Cube BorderVNP.Cube.Physical.Owned BorderVNP.Cube.Tally OwnedRowSetup

/-- Shape registers, real temporary descriptor and addressed declaration produced
by local setup. The strict iterator is available precisely for distinct endpoints. -/
structure Ready (l : Layout) {n : ℕ} (b h K s actual claim vertex : ℕ) (i : Fin (n+1))
    (lo hi : Fin l.d) (z : NatState) : Prop where
  cfg : SingleTally.Config i lo hi actual (l.blocks*l.bc) z
  packet : ∀ eqn : lo < hi, Owned.packetReady (blocks := l.blocks) i ⟨(lo,hi),eqn⟩ (bankWidth n b h K s) l.bank 0 z
  descriptor : z.reg 8 = head l n b h K s
  header : PacketTally.Header z.mem (head l n b h K s) n K h actual (head l n b h K s+8) s
  zero : z.reg 56 = 0
  dim : z.reg 57 = n+1
  base : z.reg 58 = actual
  declared : z.reg 59 = claim
  saved : z.reg 61 = vertex

/-- The native setup produces the full addressed input for tallying and leaves
every other memory word, including all claims and packet bits, unchanged. -/
theorem setup_run {w n : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (r : Bank w) (m : Memory w) (l : Layout) (i : Fin (n+1)) (lo hi : Fin l.d)
    (b h K s actual claimed : ℕ)
    (loaded : l.Loaded n (readings pub) (readings m)) (A : readings m l.header = actual)
    (D : readings m (l.header+1) = claimed) (space : Space l w n b h K s (readings pub 0) actual claimed)
    (h0 : readings r 0 = 0) (h1 : readings r 1 = 1) (axis : readings r 4 = i.val)
    (left : readings r 14 = lo.val) (right : readings r 15 = hi.val) :
    let hd := head l n b h K s
    let claim := atPair claimed l.d n lo.val hi.val
    BoundedRun pub mac (setup n b h K s) r m (setup n b h K s).slots (fun z =>
      Ready l b h K s actual claim (readings r 7) i lo hi z ∧
      ∀ x, x < hd ∨ hd+8 ≤ x → z.mem x = readings m x) := by
  intro hd claim
  have bank := bank_le_head l n b h K s
  have fr := space.beforeHeader
  have hA := space.beforeActual
  have hD := space.beforeClaim
  have hB := space.beforeBank
  have small := space.endRoom
  have H : l.header+8 < hd := by dsimp only [hd]; omega
  have F : (pub 0).val+63 < hd := by change readings pub 0+63 < hd; omega
  have lim := row_before_bank space lo hi
  have stride := space.positive
  have prod : packetTrials n l.d l.blocks*(l.d*l.d) < 2^w := by
    let k := packetTrials n l.d l.blocks*(l.d*l.d)
    have hk : k ≤ k * bankWidth n b h K s := by simpa only [Nat.mul_one] using Nat.mul_le_mul_left k stride
    change l.bank + k*bankWidth n b h K s + 8 + h < 2^w at small
    change k < 2^w
    omega
  apply (prime_run pub mac r m l i lo hi b h K s loaded space.frameFit space.trials space.width
    space.count space.stride h0 h1 axis left right).seq
  rintro u mu ⟨pr,pm⟩
  change readings mu = readings m at pm
  have pH : readings mu ((pub 0).val+63) = l.header := by rw [pm]; exact loaded.header
  have aH : readings mu l.header = actual := by rw [pm,A]
  apply (metadata_run pub mac u mu n K h s l.bank (packetTrials n l.d l.blocks) (l.d*l.d)
    (bankWidth n b h K s) l.header actual pr.one pr.dim pr.width pr.count pr.square pr.stride
    pr.bank pr.trials pr.literalOne pH aH F (by omega : l.header < hd) prod space.endRoom
    space.edges space.dimension space.edgeWidth).seq
  rintro v mv ⟨vr8,vr9,desc,mem,regs⟩
  have pH' : frameField (readings pub) (readings mv) 63 = l.header :=
    (mem ((pub 0).val+63) (.inl F)).trans pH
  have dH' : readings mv (l.header+1) = claimed :=
    (mem _ (.inl (by omega : l.header+1 < hd))).trans ((congrFun pm _).trans D)
  have value (j : Reg) (hj : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : readings v j = readings u j :=
    regs j hj
  apply (rowAddress_run pub mac v mv l.d actual claimed l.header lo hi
    ((value 0 (by decide)).trans pr.zero) ((value 1 (by decide)).trans pr.one) ((value 5 (by decide)).trans pr.dim)
    vr9 ((value 10 (by decide)).trans pr.radix) ((value 14 (by decide)).trans pr.left)
    ((value 15 (by decide)).trans pr.right) pH' dH' space.frameFit.primary (by have := space.frameFit.header; omega)
    space.dimension (by omega)).mono le_rfl
  rintro z ⟨start,dim,base,declared,zm,keep⟩
  have preserved (j : Reg) (hj : rowAddress.keeps j = true)
      (j' : j ∉ ([8,9,50,51,53,58,62,63] : List Reg)) : z.reg j = readings u j := (keep j hj).trans (value j j')
  refine ⟨⟨?_,?_,(keep 8 (by decide)).trans vr8,zm ▸ desc,start,dim,base,declared,
    (preserved 61 (by decide) (by decide)).trans pr.saved⟩,fun x hx => (congrFun zm x).trans
    ((mem x hx).trans (congrFun pm x))⟩
  · constructor
    all_goals first | exact (keep 9 (by decide)).trans vr9 | apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.dim | exact pr.tail | exact pr.place | exact pr.radix
                    | exact pr.left | exact pr.right | exact pr.bits
  · intro good
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
    all_goals apply (preserved _ (by decide) (by decide)).trans
    all_goals first | exact pr.zero | exact pr.one | exact pr.two | exact pr.radix | exact pr.square
                    | exact pr.squarePlace | exact pr.blocks | exact pr.left | exact pr.right
                    | exact pr.stride | exact pr.bank | exact pr.cursor | exact pr.trials

end RoutingISA.LocalRow

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamPrivateKeysNative

/-! # Equality with the private tape of the actual symbol-row dispatcher

Each strict side consumes the packet row's private choices. Both singleton
orientations of a strict pair use the shared stream. The diagonal program
consumes the selected singleton digits. The outer dispatcher concatenates
these words exactly in the public square-counter order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube

open Physical Physical.Owned Scatter RoutingISA.Owned

variable {n d blocks b h K s : ℕ} {Team : Type*} {select : Packet n d blocks → Selector n K h}
variable {i : Fin (n+1)} {owner : Fin d → Team}

/-- The ordinary row-data constructors receive the payload lookup of the actual
distributed assignment. The two physical bank addresses are supplied at entry. -/
def Scatter.Assignment.bankData (f : Assignment.Choices b s select i owner) (packetBase singleBase : ℕ) :
    Padding.Banks.Data n d blocks b h K s :=
  ⟨i,packetBase,singleBase,select,Assignment.demands f,Assignment.supplies f,
    SingleRowData.extendSlots (fun z => Assignment.lookup f (.inl z))⟩

/-- Private bits of the native role executed on this directed view, at its real
selector and crossing addresses. -/
def Padding.Banks.Data.privateRowBits (A : Padding.Banks.Data n d blocks b h K s)
    (v : Fin d × Fin d) (sel cross : ℕ) : List Bool :=
  if lo : v.1 < v.2 then rowChoices packetTrialValid (A.packet ⟨v,lo⟩ false sel cross).choices
  else if hi : v.2 < v.1 then rowChoices packetTrialValid (A.packet ⟨v.swap,hi⟩ true sel cross).choices
  else
    let D := A.single v.1 v.2 sel cross
    rowChoices D.selected D.localBits

/-- The strict packet stage consumes exactly its ordered key values. -/
theorem Scatter.Assignment.strictRow_bits (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (pair : Symbols d) (high : Bool) (sel cross : ℕ) :
    rowChoices packetTrialValid ((Assignment.bankData f packetBase singleBase).packet pair high sel cross).choices =
      (strictPrivateKeys select i b s pair high).map (Assignment.lookup f) := by
  rw [PacketRowData.rowChoices_eq_visits,strictPrivateKeys,List.map_flatMap]
  apply List.flatMap_congr
  intro p _
  exact packetPrivateKeys_choices b s select i p high f

/-- Raw private bits on any directed view are obtained by reading its genuine
physical keys. All invalid packet and singleton trials contribute zero bits. -/
theorem Scatter.Assignment.privateRowBits_eq (f : Assignment.Choices b s select i owner)
    (packetBase singleBase : ℕ) (v : Fin d × Fin d) (sel cross : ℕ) :
    (Assignment.bankData f packetBase singleBase).privateRowBits v sel cross =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
  unfold Padding.Banks.Data.privateRowBits rowPrivateKeys
  by_cases lo : v.1 < v.2
  · rw [dite_eq_left lo,dite_eq_left lo]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right lo,dite_eq_right lo]
  by_cases hi : v.2 < v.1
  · rw [dite_eq_left hi,dite_eq_left hi]
    exact Assignment.strictRow_bits f _ _ _ _ _ _
  rw [dite_eq_right hi,dite_eq_right hi,SingleRowData.rowChoices_eq_visits]
  have same : v.1 = v.2 := (le_of_not_gt hi).antisymm (le_of_not_gt lo)
  simp only [Padding.Banks.Data.single,Scatter.Assignment.bankData,same,ite_true,List.map_map]
  apply List.map_congr_left
  intro z _
  exact SingleRowData.extendSlots_apply (fun key => Assignment.lookup f (.inl key)) z

/-- The bit callback indexed by the native outer counter. Out-of-range values
are immaterial to the finite scan. -/
def Padding.Banks.Data.privateTapeAt (A : Padding.Banks.Data n d blocks b h K s)
    (l : TeamRowPrepare.Layout) (q : ℕ) : List Bool :=
  if hq : q < d*d then A.privateRowBits (TeamRows.pairAt d ⟨q,hq⟩) (l.view q) (l.crossing q) else []

private theorem range_val (m : ℕ) : List.range m = (List.finRange m).map Fin.val := by
  apply List.ext_getElem <;> simp

/-- The bijection's raw word for each actual team equals the precise trace-bit
sequence used by the ordinary dispatcher and its native packet/singleton roles. -/
theorem Scatter.nativeWordsEquiv_teamRows [DecidableEq Team] (code : Team ↪ ℕ)
    (f : Assignment.Choices b s select i owner) (team : Team) (l : TeamRowPrepare.Layout)
    (dimension : l.d = d) (id : l.teamID = code team) (packetBase singleBase : ℕ) :
    (((nativeWordsEquiv b s select i owner) f).2 team).val =
      TeamRows.choices l (TeamRows.wordOwner (code ∘ owner))
        ((Assignment.bankData f packetBase singleBase).privateTapeAt l) := by
  rw [nativeWordsEquiv_private,teamPrivateKeys,List.map_flatMap,TeamRows.choices,dimension,range_val,List.flatMap_map]
  apply List.flatMap_congr
  intro q _
  let v := finProdFinEquiv.symm q
  have hw : TeamRows.wordOwner (code ∘ owner) (q.val/d) = code (owner v.1) := by
    have h : q.val/d < d := v.1.isLt
    rw [TeamRows.wordOwner,dite_eq_left h]
    rfl
  have ht : (Assignment.bankData f packetBase singleBase).privateTapeAt l q.val =
      (rowPrivateKeys select i b s v).map (Assignment.lookup f) := by
    rw [Padding.Banks.Data.privateTapeAt,dite_eq_left q.isLt]
    exact Assignment.privateRowBits_eq f ..
  change (teamBlock b s select i owner team q).map (Assignment.lookup f) =
    if TeamRows.wordOwner (code ∘ owner) (q.val/d) = l.teamID then _ else []
  simp only [hw,id,code.injective.eq_iff]
  by_cases ho : owner v.1 = team
  · rw [ite_eq_left ho,ht]
    exact congrArg (List.map (Assignment.lookup f)) (ite_eq_left ho)
  · rw [ite_eq_right ho]
    change (if owner v.1 = team then _ else []).map _ = []
    rw [ite_eq_right ho,List.map_nil]

end Cube

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeISAOwnedRawDoubleStage

/-! # Two addressed singleton orientations on unvalidated crossing words -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.OwnedStages

open Cube Cube.Physical.Owned Cube.Scatter VPVNP.BurstRAM Owned CellDispatch
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0317 (Reversed Reversed.keep swapTrace reverseEntry reverse_twice)

variable {w n : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- An actual addressed singleton stage has the row's write confinement, preserves the
outer control bank, and does not move the routed selector cursor. -/
theorem singleStage_raw_frame (l : OwnedRowSetup.Layout) (D : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry D.axis D.left D.right r)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = D.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val D.bank)
    (protect : ∀ k : Fin (singlePairTrials n l.d), D.selected k → ∀ x ∈ src,
      x < D.address k ∨ D.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (singleStage n) r m es t mt) :
    Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,u,mu,_,_,setup,loop⟩ := seq_split path
  obtain ⟨ready,_,width,held,im⟩ := ((OwnedRowSetup.single_run pub mac r m l D.axis D.left D.right loaded fits
    entry.zero entry.one entry.axis entry.left entry.right).asTest (by decide) |>.sound setup).2
  have hm : mu = m := funext fun a => Fin.ext (congrFun im a)
  subst mu
  obtain ⟨low,old,sel⟩ := singleLoop_raw_frame D src u m ready width frameZ frameB zAt bankAt room protect loop
  exact ⟨keeps_setup_loop held low,sel.trans (Fin.ext (held _ (by decide))),old⟩

private theorem swap_return {r : Bank w} {m : Memory w} {es t mt} (path : Runs pub mac OwnedRowSetup.swap r m es t mt) :
    Reversed r t ∧ mt = m := by
  obtain ⟨_,_,_,canonical,_,_,post⟩ := swapTrace pub mac r m
  obtain ⟨_,rfl,rfl⟩ := canonical.unique_of_deterministic (by decide) path
  exact post

/-- Both singleton orientations and the two real swaps keep every separated selector or
source cell intact. This statement allows arbitrary values throughout the crossing stream. -/
theorem doubleStage_raw_frame (l : OwnedRowSetup.Layout) (A B : SingleRowData n l.d (l.blocks*l.bc))
    (src : Set ℕ) {r : Bank w} {m : Memory w} {es t mt} (entry : Entry A.axis A.left A.right r)
    (axis : B.axis = A.axis) (left : B.left = A.right) (right : B.right = A.left) (sameBank : B.bank = A.bank)
    (loaded : l.Loaded n (readings pub) (readings m)) (fits : l.Fits w n (readings pub 0))
    (pframe : Protected l n (pub 0).val src) (frameZ : (pub 0).val+56 ∈ src) (frameB : (pub 0).val+88 ∈ src)
    (zAt : readings m ((pub 0).val+56) = l.d^(n+1)) (bankAt : readings m ((pub 0).val+88) = A.bank)
    (room : SingleRoom w n l.d (l.blocks*l.bc) (pub 0).val A.bank)
    (protectA : ∀ k : Fin (singlePairTrials n l.d), A.selected k → ∀ x ∈ src,
      x < A.address k ∨ A.address k+l.blocks*l.bc ≤ x)
    (protectB : ∀ k : Fin (singlePairTrials n l.d), B.selected k → ∀ x ∈ src,
      x < B.address k ∨ B.address k+l.blocks*l.bc ≤ x)
    (path : Runs pub mac (doubleStage n) r m es t mt) : Keeps r t ∧ t 36 = r 36 ∧ ∀ x ∈ src, mt x = m x := by
  obtain ⟨_,a,ma,_,_,runA,afterA⟩ := seq_split path
  obtain ⟨_,c,mc,_,_,flipA,afterFlip⟩ := seq_split afterA
  obtain ⟨_,z,mz,_,_,runB,flipB⟩ := seq_split afterFlip
  obtain ⟨keepA,selA,oldA⟩ := singleStage_raw_frame l A src entry loaded fits frameZ frameB zAt bankAt room protectA runA
  obtain ⟨swapA,memA⟩ := swap_return flipA
  subst mc
  have eb : Entry B.axis B.left B.right c := axis ▸ left ▸ right ▸ reverseEntry (entry.keep keepA) swapA
  have zA := (congrArg Fin.val (oldA _ frameZ)).trans zAt
  have bA := (congrArg Fin.val (oldA _ frameB)).trans (bankAt.trans sameBank.symm)
  obtain ⟨keepB,selB,oldB⟩ := singleStage_raw_frame l B src eb (pframe.loaded loaded oldA) fits
    frameZ frameB zA bA (sameBank ▸ room) protectB runB
  obtain ⟨swapB,memB⟩ := swap_return flipB
  have controls := reverse_twice keepA swapA keepB swapB
  obtain ⟨_,_,stableA⟩ := swapA
  obtain ⟨_,_,stableB⟩ := swapB
  exact ⟨controls,
    (stableB 36 (by decide) (by decide) (by decide)).trans
      (selB.trans ((stableA 36 (by decide) (by decide) (by decide)).trans selA)),
    fun x hx => (congrFun memB x).trans ((oldB x hx).trans (oldA x hx))⟩

end RoutingISA.OwnedStages

end BorderVNP
end Computability
end OAI

end
