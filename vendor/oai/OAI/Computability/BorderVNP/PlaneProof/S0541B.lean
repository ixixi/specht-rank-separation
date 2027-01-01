module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0430B
public import OAI.Computability.BorderVNP.PlaneProof.S0532
public import OAI.Computability.BorderVNP.PlaneProof.S0411B
public import OAI.Computability.BorderVNP.PlaneProof.S0396
public import OAI.Computability.BorderVNP.PlaneProof.S0532B
public import OAI.Computability.BorderVNP.PlaneProof.S0477B
public import OAI.Computability.BorderVNP.PlaneProof.S0404B
public import OAI.Computability.BorderVNP.PlaneProof.S0533
public import OAI.Computability.BorderVNP.PlaneProof.S0529
public import OAI.Computability.BorderVNP.PlaneProof.S0534
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalSignedMeasuredField

/-! # Measured native fields of an arbitrary owned signed call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.FragmentRows

open VPVNP.BurstRAM SparseExterior TypedTaskBuilder Diagonal.ExternalSew.Fragments

variable {w : ℕ} {a : SignedTaskArena.Layout} {f : FragmentRows.Layout} {orig : Memory w}
    {fit : f.Fits w (readings orig)} {cells : a.fragments.cells=f.cells}
    (e : SparseEmission a f orig fit cells) {team frame offsets ctl live ports : ℕ} {data : ℕ → ℕ → Bool}
set_option quotPrecheck false
local notation "R" => a.controlRows team frame offsets ctl live ports
local notation "raw" => readings e.output
local notation "num" => (R).before (readings e.output) (R).cells
local notation "idx" => globalCell (R).toLayout (readings e.output)
variable (rows : (i : Fin ((a.controlRows team frame offsets ctl live ports).toLayout.before (readings e.output) a.cube.cells)) →
    SparseCell a f orig data i.val)
    (ownerOrder : ∀ i, (rows i).number.val=globalCell (a.controlRows team frame offsets ctl live ports).toLayout (readings e.output) i.val)
local notation "owned" => e.globalCells (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows

include ownerOrder in
/-- At each true global owned cell the physical compressed field reads the
scanner's supplied-width scalar and the actual selected report tail. Each
span has a positive bit extent before any private generator has run. -/
theorem SparseEmission.measuredField (c : Fin a.cube.cells) (mine : (R).owner raw c.val=(R).team) :
    ∃ i : Fin num, (rows i).number=c ∧
    let field := (owned c.val).field
    field.width=readings orig (f.supplied+c.val) ∧ field.tail=(rows i).tail ∧
      Ordered field.width 0 field.spans ∧ ∀ span∈field.spans, 0<span.bits.length := by
  let i : Fin num := ⟨(R).before raw c.val,(R).toLayout.before_strict raw c.isLt mine⟩
  have found : idx i.val=c.val := global_at (R).toLayout raw c.isLt mine
  have number : (rows i).number=c := Fin.ext ((ownerOrder i).trans found)
  have cellRow := e.globalCells_at (team:=team) (frame:=frame) (offsets:=offsets) (ctl:=ctl) (live:=live) (ports:=ports) rows i
  rw [found] at cellRow
  refine ⟨i,number,?_⟩
  dsimp only
  rw [cellRow]
  refine ⟨?_,rfl,(rows i).ordered,fun s hs => stream_positive _ _ _ _ _ _ _ hs⟩
  change readings orig (f.supplied+(rows i).number.val)=_
  rw [number]

end RoutingISA.FragmentRows

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalPublishedSparseCell

/-! # Source intervals of the sparse call on a published signed report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open VPVNP.BurstRAM Crossing Packing Packing.Directory Packing.CellAddresses Packing.Inherited
open RoutingISA RoutingISA.SparseExterior RoutingISA.CompactMachine Cube.Physical
open scoped Classical

variable {D R r literalWidth link V g m C entries desc w : ℕ}
    (N : Network D (FreeBlock R V) (fun _ => g)) (cell : N.Site → Fin C) (edgeID : N.Edge ↪ Fin m)
    (head base : ℕ) (old returned : Memory w) (actual : Fin C → Memory w)
    (hg : 0<g) (room : r*(2*literalWidth+R*link) ≤ V*g)
    (pp lp : ℕ → ℕ × ℕ) (origin stride : ℕ)
    (place : LivePlacement N cell edgeID finProdFinEquiv.toEmbedding lp)
    (input : FreePort R r literalWidth → Bool) (ends : Bool → LiveBit N cell → Bool)
local notation3 (prettyPrint := false) "mem" => readings returned
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings returned)
local notation3 (prettyPrint := false) "supplied" => fun c : ℕ => (readings returned) ((f).supplied+c)
local notation3 (prettyPrint := false) "bank" => fillFree hg room input (fun _ => false)
local notation3 (prettyPrint := false) "data" => endData N cell edgeID finProdFinEquiv.toEmbedding bank ends
local notation3 (prettyPrint := false) "dir" => freeDirectory R r literalWidth link V g entries desc
local notation3 (prettyPrint := false) "published" =>
  readings (Directory.ISA.publish old head base (Packing.Directory.Layout.directory dir pp lp))

include place in
/-- The actual sparse emitter reads pairwise ordered logical intervals and their
true physical payloads at the selected recipient. The encoded-word bound uses
their actual span count, occupied bit count, and the report's literal tail. -/
theorem published_report_spans (c : Fin C) (tail : List Bool)
    (rows : CableRows N cell edgeID finProdFinEquiv.toEmbedding (f).host mem)
    (counts : ∀ v : Fin C, supplied v.val=suppliedSize N cell v)
    (privateAfter : ∀ j : Fin entries, supplied (pp j.val).1 ≤ (pp j.val).2)
    (bases : ∀ v : Fin C, mem ((f).host.cells+2*v.val+1)=origin+v.val*stride)
    (read : SourceWords N cell edgeID finProdFinEquiv.toEmbedding hg room lp origin stride input ends
      (fun v => readings (actual v)))
    (original : readings old (head+8)=base) (apart : head+9<base)
    (length : ((dir).directory pp lp).length<2^w)
    (words : ∀ i : Fin ((dir).directory pp lp).length, ∀ x∈((dir).directory pp lp)[i.val].words, x<2^w)
    (ptr : mem (head+8)=published (head+8)) (num : mem (head+9)=published (head+9))
    (kept : ∀ addr, base≤addr → addr<base+7*((dir).directory pp lp).length → mem addr=published addr) :
    let ss := spans ((f).stream mem) data c.val
    Ordered (supplied c.val) 0 ss ∧ (∀ span ∈ ss, span.Reads (actual c)) ∧
      (encode (supplied c.val) tail 0 ss).length ≤ (2*w+4)*(ss.length+1)+2*(ss.map (fun u => u.bits.length)).sum+
        tail.length := by
  intro ss
  have written := FragmentRows.stream_from_published old head base dir pp lp mem original apart length words ptr num kept
  have order : Ordered (supplied c.val) 0 ss := by
    dsimp only [ss]
    have width : readings returned ((f).supplied+c.val)=suppliedSize N cell c := counts c
    rw [written,width]
    exact physical_spans_ordered (entries:=entries) (desc:=desc) N cell edgeID pp lp place supplied counts
      privateAfter hg room rows data c
  refine ⟨order,?_,encode_length tail ss order (returned ((f).supplied+c.val)).isLt⟩
  exact published_span_reads (entries:=entries) (desc:=desc) N cell edgeID finProdFinEquiv.toEmbedding head base old mem
    actual hg room pp lp origin stride place input ends c rows counts privateAfter bases read original apart length words
    ptr num kept

end Diagonal.ExternalSew.Fragments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorOpenedHostWords

/-! # Real post-host supplied words across the remaining finite opening passes -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM RoutingISA.Evaluator FiniteEvaluator Packing BorderVNP.Cube
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0483B (host_order)

/-- The true bundle and control writer preserve each word from the host
scatter inside the selected cell deck, including both crossing endpoints
and the original free-port operands. -/
theorem Layout.opened_host_word (a : Layout) {w : ℕ} {pub : Arg → Word w} {entry : Memory w}
    {regs : Bank w} {mac : TeamOpcode.Macros w 8} (H : OpenSuffix.Inputs)
    (ready : OpenSuffix.Ready H (pub 0).val (readings entry) w)
    (placed : OpenSuffix.Placement H a.cube a.before (pub 0).val (readings entry))
    (first : (pub 0).val+112 ≤ a.cube.header.header)
    (opened : Returns OpenSuffix.code pub mac regs entry) (c : Fin a.cube.cells)
    (j : Fin a.cube.cellStride) :
    let k := a.cube.cellBank+c.val*a.cube.cellStride+j.val
    readings opened.val.2.2 k=OpenSuffix.hostImage (pub 0).val (readings entry) k := by
  intro k
  have past : a.cube.stop ≤ a.before.start := by
    apply le_trans _ a.constants_le_before
    unfold CubeConstants.arenaEnd CubeConstants.idBase
    omega
  have deck := OpenSuffix.afterDeck_of_allocation H a.before past placed.ranges placed.bundles placed.four placed.six
  have below : k<a.cube.stop := by
    have limit := Nat.mul_le_mul_right a.cube.cellStride c.isLt
    rw [Nat.succ_mul] at limit
    change a.cube.cellBank+c.val*a.cube.cellStride+j.val<a.cube.cellBank+a.cube.cells*a.cube.cellStride
    have := j.isLt
    omega
  apply HostScatter.read_host_after_controls H ready opened.property k
  · exact Or.inl (below.trans_le deck.ranges)
  · exact Or.inl (below.trans_le deck.bundles)
  · have start := first.trans (host_order a.cube).1
    have four := deck.four
    have six := deck.six
    simp only [CellControlRows.Layout.outputs,ready.controlBase]
    dsimp only [k] at *
    omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellPacketGeometryOriginalReceiver

/-! # Cell ownership in the directory of original inputs -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellPacketGeometry.History

/-- An original site description appears exactly in the cell named by its
embedded source row. This statement also covers cells with no private box. -/
theorem OriginalGeometry.original_receiver {entries cells : ℕ} (g : OriginalGeometry entries cells)
    (c : Fin cells) (j : Fin entries) :
    Sum.inr j ∈ g.directory.cellBoxes c.castSucc ↔ g.originCell (g.inputEntry j)=c :=
  directory_original_owner g.oldSchema g.tieSchema (originalBoxes g.inputEntry g.known) g.oldCap g.tieCap
    g.privateArgs g.reportArgs g.geometryArg g.oldPins g.tiePins g.originCell g.oldOff g.oldBox
    g.inputEntry g.known rfl c j

end CellPacketGeometry.History

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalEmittedReceivedNumber

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # The original global number of every received compact ordinal -/

namespace Cube.Physical.NativeAssignments

open DiagonalTallyCellReports

/-- Reindexing an emitted array by its true length recovers the received row number at the
same natural ordinal. -/
theorem ReceivedRows.emittedNumber {T C n : ℕ} {layout : Fin T → ReportLayout} (R : ReceivedRows layout C)
    (u : Fin T) (size : n=(R.cells u).length) (number : Fin n → Fin C) (global : ℕ → ℕ)
    (read : ∀ j, (number j).val=global j.val)
    (scheduled : ∀ j, number j=R.order ⟨u,Fin.cast size j⟩) :
    ∀ i : Fin (R.cells u).length, (R.cells u)[i].number=global i.val := by
  intro i
  let j := Fin.cast size.symm i
  have ij : Fin.cast size j=i := Fin.ext rfl
  have row := scheduled j
  rw [ij] at row
  exact (R.number u i).trans ((congrArg Fin.val row).symm.trans (read j))

end Cube.Physical.NativeAssignments

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReindexedOpeningWriter

/-! # The original slotted writer at the physical cable width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM Packing RoutingOutputs NativeDemands Crossing
open Lean Meta Elab Term

/-- The private and live addresses of a canonical writer are preserved when the
embedding of its network cables is transported along an equality of widths. -/
def SlottedWriter.reindexCanonicalCables {w D ne np : ℕ} {P : Type} {I : Type*} [Fintype P] [Fintype I]
    {nb : P → ℕ} {N : Network D P nb} {ar : CubeArena.Layout} {dir : Directory.Layout}
    {cell : N.Site → Fin ar.cells} {edge : N.Edge ↪ Fin ne} {port : P ↪ Fin np}
    {old : Fin dir.entries ↪ N.Site} {live : (Fin dir.teams × Fin dir.sites) ↪ P} {gap : ℕ}
    {pins : Pins.Layout} {pub : Arg → Word w} {after : Memory w} {base : ℕ}
    {resides : I → Fin ar.cells} {key : I ↪ ℕ} {size : I → ℕ}
    (writer : SlottedWriter ar dir (privatePair N cell edge port dir old live gap)
      (livePair N cell edge port dir old live gap) pins pub after base resides key size)
    (he : ne = ar.cables) :
    SlottedWriter ar dir (privatePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap)
      (livePair N cell (edge.trans (finCongr he).toEmbedding) port dir old live gap)
      pins pub after base resides key size := by
  simpa only [privatePair_cast_cables, livePair_cast_cables] using writer

private def nativeSlotParameters (args : Array Expr) (actual : Array Expr) : Array (FVarId × Expr) :=
  (args.zip actual).filterMap fun (arg,val) => if arg.isFVar then some (arg.fvarId!,val) else none

/-- Recover the exact network and address parameters of the issued writer and apply
the cable reindexing theorem to them. -/
elab (name := writerAcrossCables) "writerAcrossCables% " previous:ident cableEq:ident : term => do
  let writer ← getFVarFromUserName previous.getId
  let equality ← getFVarFromUserName cableEq.getId
  addTermInfo' previous writer
  addTermInfo' cableEq equality
  let some source ← whnfUntil (← inferType writer) ``SlottedWriter | throwError "missing the issued slotted writer"
  let rule ← mkConstWithFreshMVarLevels ``SlottedWriter.reindexCanonicalCables
  forallTelescope (← inferType rule) fun args _ => do
    let names ← args.mapM (fun a => a.fvarId!.getUserName)
    let some i := names.idxOf? `writer | throwError "missing input writer in cable reindexing rule"
    let some formal ← whnfUntil (← inferType args[i]!) ``SlottedWriter | throwError "unexpected original writer"
    unless ← isDefEq formal.getAppFn source.getAppFn do throwError "different writer universe"
    let mut inputs := nativeSlotParameters formal.getAppArgs source.getAppArgs
    for template in formal.getAppArgs, value in source.getAppArgs do
      if template.getAppFn.isConstOf ``privatePair then
        let some concrete ← whnfUntil value ``privatePair | throwError "issued private slots do not come from the original demand rows"
        inputs := inputs ++ nativeSlotParameters template.getAppArgs concrete.getAppArgs
    let result ← args.mapM fun field => do
      let n ← field.fvarId!.getUserName
      if n == `writer then return writer
      if n == `he then return equality
      let some (_,result) := inputs.find? (·.1 == field.fvarId!) | throwError "writer and original demand do not supply {n}"
      return result
    return mkAppN rule result

/-- Restore the original frame address of the private placement written on the middle memory. -/
theorem actualPrivateImageOnFrame {old head origin cables cells entries desc gap slots : ℕ}
    {before after : ℕ → ℕ} (agree : old = head)
    (observed : (privateLayout old origin cables cells entries desc gap).Image before slots after) :
    (privateLayout head origin cables cells entries desc gap).Image before slots after := by
  subst head
  exact observed

/-- The actual table-fit proof is retained on replacing its frame by an equal original address. -/
theorem actualPrivateFitOnFrame {old head origin cables cells entries desc gap w : ℕ}
    {before : ℕ → ℕ} (agree : old = head)
    (observed : (privateLayout old origin cables cells entries desc gap).Fits w before) :
    (privateLayout head origin cables cells entries desc gap).Fits w before := by
  subst head
  exact observed

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
