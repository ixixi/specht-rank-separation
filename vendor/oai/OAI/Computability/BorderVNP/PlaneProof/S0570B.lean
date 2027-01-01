module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0564
public import OAI.Computability.BorderVNP.PlaneProof.S0561B
public import OAI.Computability.BorderVNP.PlaneProof.S0545B
public meta import OAI.Computability.BorderVNP.PlaneProof.S0564B
public import OAI.Computability.BorderVNP.PlaneProof.S0527B
public import OAI.Computability.BorderVNP.PlaneProof.S0531B
public import OAI.Computability.BorderVNP.PlaneProof.S0316
public import OAI.Computability.BorderVNP.PlaneProof.S0504B
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportSlottedPublication

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Raw retained directory words used by a proposed report before its typed argument call -/

namespace RoutingISA.SignedTaskArena

open VPVNP.BurstRAM Packing

variable {w frame raw : ℕ} {a : Layout} {placed : Memory w} {written out : ℕ → ℕ} {signed : Bool}
    (D : Directory.Layout) (pp lp : ℕ → ℕ × ℕ)
local notation3 (prettyPrint := false) "rs" => D.directory pp lp
local notation3 (prettyPrint := false) "initial" => readings (Directory.ISA.publish placed frame raw (D.directory pp lp))
local notation3 (prettyPrint := false) "layout" => FragmentRows.Layout.fromFrame frame out

/-- The native slotted writer and the report's actual frame preserve the
directory pointer, count and every occupied word of the original raw table. -/
theorem ReportWords.slottedPublication (h : ReportWords a frame initial written out signed)
    {I : Type*} [Fintype I] {cell : I → Fin a.cube.cells} {id : I ↪ ℕ} {width : I → ℕ}
    {pub : Arg → Word w} {pins : Pins.Layout}
    (P : Evaluator.SlottedWriter a.cube D pp lp pins pub placed raw cell id width)
    (frameAt : (pub 0).val=frame) (arenaFit : a.cube.stop<2^w) :
    readings placed (frame+8)=raw ∧ frame+9<raw ∧ (rs).length<2^w ∧
      (∀ i : Fin (rs).length, ∀ x∈(rs)[i.val].words, x<2^w) ∧
      out (frame+8)=initial (frame+8) ∧ out (frame+9)=initial (frame+9) ∧
      ∀ x, raw≤x → x<raw+7*(rs).length → out x=initial x := by
  subst frame
  have lo := P.rawStart
  have hi : raw+7*(rs).length ≤ a.cube.header.header := by simpa only [Nat.mul_comm 7] using P.rawEnd
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,h₆,limit⟩ := a.cube.writer_order
  refine ⟨P.pointers.1,by omega,by omega,P.source_words arenaFit,?_,?_,?_⟩
  · exact h.frame_word 8 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · exact h.frame_word 9 (by decide) (by decide) (by decide) (by decide) (fun _ => by decide)
  · intro x xl xh
    exact h.geometry x (by omega) (xh.trans_le hi)

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportEmissionOwners

namespace OAI
namespace Computability
namespace BorderVNP

set_option autoImplicit false

/-! # Ownership after a fragment emission on a report-only suffix -/

namespace RoutingISA.Evaluator.SignedPrep

open VPVNP.BurstRAM DiagonalTallyAllocation DiagonalTallyCellReports FiniteEvaluator
open TeamContraction.ProcessorSlots FragmentRows TeamContraction BorderVNP.Cube TypedTaskBuilder

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8} {s : Bank w} {m : Memory w}
    (a : SignedTaskArena.Layout) {team offsets ctl live ports bundles b description : ℕ}
    (V : ReportsThrough pub mac s m) (owner : Fin bundles → Fin a.cube.cells)
    (header : Fin bundles → Packing.BottomReports.BundleHeader)
    {l : ReportLayout} {q : ReportCursor} {cs : List (ReportCell l)}
local notation3 (prettyPrint := false) "head" => (pub 0).val
local notation3 (prettyPrint := false) "H" => a.openInputs team head offsets ctl live ports bundles b owner header
local notation3 (prettyPrint := false) "f" => FragmentRows.Layout.fromFrame head (readings V.reports.val.2.2)
local notation3 (prettyPrint := false) "cols" => a.controlRows team head offsets ctl live ports

/-- The original schedule's owner number remains in the real cell-control row
through report sampling and the stable bucket. No typed task output is used. -/
theorem ReportsThrough.owners_at_emission (axis : Fin (a.cube.n+1))
    (room : a.OpenRoom head offsets ctl live ports bundles (2^b) w)
    (position : OpenSuffix.Placement H a.cube a.before head (readings m))
    (ready : OpenSuffix.Ready H head (readings m) w)
    (seed : PreparedReportInput pub V.controls.val.2.2 cs q description)
    (alloc : ReportAllocation a.before a.after (a.cube.cellWriter head ctl axis) l cs q)
    {fit : (f).Fits w (readings V.reports.val.2.2)} {cells : a.fragments.cells=(f).cells}
    (e : SparseEmission a f V.reports.val.2.2 fit cells) (ptr : readings V.reports.val.2.2 (head+92)=ctl)
    (who : ℕ → ℕ) (source : ∀ c : Fin a.cube.cells,readings m (a.cube.hostDirectory+2*c.val)=who c.val) :
    ∀ c : Fin a.cube.cells, (cols).owner (readings e.output) c.val=who c.val := by
  intro c
  let x := a.cube.hostDirectory+2*c.val
  obtain ⟨hh,lab,gw,ow,pair,host,_,_⟩ := a.cube.writer_order
  have lt := c.isLt
  have bankEnd := a.open_table_order.2.1
  have floor := room.primary
  have above := room.controlEnd
  have inside : x<a.cube.cellBank := by dsimp only [x]; omega
  have order := a.sparse_order room.cells
  have cover : (f).control=ctl := ptr
  have cut := e.original x (by rw [cover]; dsimp only [x]; omega) (.inl (inside.trans_le (order.1.trans order.2.1)))
  have frame : l.frame=head := seed.framePointer.symm
  have reports := ScheduleClock.report_return_before_cells seed alloc V.reports (x:=x) inside (by dsimp only [x]; omega)
  have image : readings V.controls.val.2.2=(H).image head (readings m) :=
    ((OpenSuffix.run (H) ready).sound V.controls.property).2
  have clear := a.open_image_low owner header position x inside (by dsimp only [x]; omega)
  exact cut.trans ((congrArg Fin.val reports).trans ((congrFun image x).trans (clear.trans (source c))))

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportSourcePlacement

/-! # Reading the same source and report from equal occupied placement rows -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.Fragments

open Crossing Packing Packing.CellAddresses BorderVNP.Cube Cube.Physical
open scoped Classical

variable {D R r w link V g C m n entries desc : ℕ}
    {N : Network D (FreeBlock R V) (fun _ => g)} {cell : N.Site → Fin C}
    {edgeID : N.Edge ↪ Fin m} {portID : FreeBlock R V ↪ Fin n} {hg : 0<g}
    {room : r*(2*w+R*link)≤V*g} {origin stride : ℕ} {input : FreePort R r w → Bool}
    {ends : Bool → LiveBit N cell → Bool} {mem : Fin C → ℕ → ℕ}
    {pp lp pp' lp' : ℕ → ℕ × ℕ}
local notation3 (prettyPrint := false) "D₀" => freeDirectory R r w link V g entries desc

/-- Each actual literal uses one finite live destination. Agreement at the
directory's occupied keys therefore transports the entire physical source. -/
theorem SourceWords.withKeyPlacements
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends mem)
    (keys : ∀ k,(D₀).keyPlacement pp lp k=(D₀).keyPlacement pp' lp' k) :
    SourceWords N cell edgeID portID hg room lp' origin stride input ends mem := by
  refine ⟨words.crossing,?_⟩
  intro z a c
  have key : lp (a.1.1.val*V+a.1.2.val)=lp' (a.1.1.val*V+a.1.2.val) :=
    keys (.inr a.1)
  have address : laneAddress lp' a=laneAddress lp a := by
    unfold laneAddress
    rw [key]
  rw [address]
  exact words.free z

/-- Read on the same native owner even when one index was reconstructed by
inverting the compact roster and the other by the original public selector. -/
theorem SourceWords.reindexOwners {T : Type*} (read : T → ℕ → ℕ) {left right : Fin C → T}
    (words : SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (left c)))
    (same : ∀ c,left c=right c) :
    SourceWords N cell edgeID portID hg room lp origin stride input ends (fun c => read (right c)) := by
  rw [←funext same]
  exact words

end Diagonal.ExternalSew.Fragments

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equality on the native directory's finite keys suffices to keep the
publication and every downstream retained report word at the same memory. -/
theorem ReportWords.withKeyPlacements {w head base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written result : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp lp))) written result signed)
    (bounds : D.DestinationBounds) (keys : ∀ k,D.keyPlacement pp lp k=D.keyPlacement pp' lp' k) :
    ReportWords a head (readings (Directory.ISA.publish m head base (D.directory pp' lp'))) written result signed := by
  rwa [←D.directory_congr_keys pp lp pp' lp' bounds keys]

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalMatchedHostScanTerm

/-! # Reading the registered route on the rows actually returned by the writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace TeamContraction

open VPVNP.BurstRAM RoutingISA RoutingISA.Evaluator RoutingISA.Evaluator.SignedPrep
open BorderVNP.Cube Cube.Physical Cube.Physical.NativeAssignments

/-- The shared row equality restores the first matching predicate on the actual output.
The owner equality then reindexes the same assignment and its physical observation together. -/
theorem registeredHostScanAtReturnedRows {R w : ℕ} {ar : CubeArena.Layout}
    {registered resident : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {decl : LengthDeclaration ar.n ar.header.d} {actual original : Symbols ar.header.d → List Bool}
    {group : Fin ar.header.d → Fin (R+1)} {owned : TeamRows.Returns (Fin (R+1)) ar w}
    (names : registered=resident) (received : Matching ar resident decl original)
    (rows : actual=original) (seen : ObservedOwned ar decl group owned resident actual received.val)
    {claim : Routed (b:=ar.b) (s:=ar.s) registered → Prop}
    (read : ∀ mat : Matching ar registered decl actual, ObservedOwned ar decl group owned registered actual mat.val →
      claim mat.val) : claim (received.val.atRegisteredOwner names) :=
  let matched : Matching ar resident decl actual := ⟨received.val, received.property.1, received.property.2.trans rows.symm⟩
  registeredHostScan (claim:=claim) names matched seen read

open Lean Meta Elab Term
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0564B (replayParameters replayParameter)

/-- Specialize the route transport to the owner, arena, original row and returned row carried
by the native observation. The remaining argument is the reader on the registered assignment. -/
elab "actualRegisteredHostScan% " owner:term:max received:term:max equal:term:max report:term:max : term => do
  let names ← elabTerm owner none
  let old ← elabTerm received none
  let rows ← elabTerm equal none
  let seen ← elabTerm report none
  let some owners ← whnfUntil (← inferType names) ``Eq | throwError "expected the original owner equality"
  let some same ← whnfUntil (← inferType rows) ``Eq | throwError "expected the returned row equality"
  let fields ← replayParameters seen ``ObservedOwned
  let parameters := #[← replayParameter fields `R, ← replayParameter fields `w, ← replayParameter fields `ar,
    owners.getAppArgs[1]!, owners.getAppArgs[2]!, ← replayParameter fields `decl,
    same.getAppArgs[1]!, same.getAppArgs[2]!, ← replayParameter fields `group, ← replayParameter fields `F,
    names, old, rows, seen]
  return mkAppN (Lean.mkConst ``registeredHostScanAtReturnedRows) parameters

end TeamContraction

end BorderVNP
end Computability
end OAI

end
