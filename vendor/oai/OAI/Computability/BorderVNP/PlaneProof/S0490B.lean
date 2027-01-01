module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0485
public import Mathlib.Order.Preorder.Finite
public import OAI.Computability.BorderVNP.PlaneProof.S0436
public import OAI.Computability.BorderVNP.PlaneProof.S0481B
public import OAI.Computability.BorderVNP.PlaneProof.S0482
public import OAI.Computability.BorderVNP.PlaneProof.S0480B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentCommonRows

/-! # The common physical rank of a crossing edge in every native team's scan -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

/-- Every increasing enumeration of the same physical addresses gives the
same dense rank to each occupied edge, including the empty rectangle. -/
theorem ordered_rows_unique {E : Type*} {M K : ℕ} (o p : E ≃ Fin M) (r s : Fin M ↪o Fin K)
    (atEdge : ∀ e, r (o e) = s (p e)) : o = p ∧ r = s := by
  let f := o.symm.trans p
  have atRank (i : Fin M) : r i = s (f i) := by simpa [f] using atEdge (o.symm i)
  have mono : StrictMono f := fun i j h => s.lt_iff_lt.mp ((atRank i).symm ▸ (atRank j).symm ▸ r.strictMono h)
  have same := mono.eq_id
  constructor
  · apply Equiv.ext
    intro e
    have hit := congrFun same (o e)
    simpa [f] using hit.symm
  · apply RelEmbedding.ext
    intro i
    simpa only [congrFun same i, id_eq] using atRank i

/-- Use one chosen increasing physical numbering in all team-specific native
host readbacks, preserving every team's individual intermediate memory. -/
theorem common_ordered_rows {E Team : Type*} [Fintype E] {K : ℕ} (addr : E ↪ Fin K)
    (check : Team → (E ≃ Fin (Fintype.card E)) → (Fin (Fintype.card E) ↪o Fin K) → Prop)
    (found : ∀ t, ∃ o r, (∀ e, r (o e) = addr e) ∧ check t o r) :
    ∃ o r, (∀ e, r (o e) = addr e) ∧ ∀ t, check t o r := by
  obtain ⟨o,r,hr⟩ := exists_ordered_rows addr
  refine ⟨o,r,hr,?_⟩
  intro t
  obtain ⟨p,s,hs,checked⟩ := found t
  obtain ⟨rfl,rfl⟩ := ordered_rows_unique o p r s fun e => (hr e).trans (hs e).symm
  exact checked

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedScheduledPlacedCall

/-! # Resource bounds for the actually placed sparse call -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.FinalCell

open Filter Crossing Shortening CellSparse CellAddresses InheritedBank TeamScales BottomReports
open RoutingISA RoutingISA.CompactMachine RoutingISA.TypedBatch VPVNP.BurstRAM
open scoped Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0343 (load)

/-- The native task that restored this augmented logical cell satisfies both
the word bound on the physical burst and the interpreter's time bound
on every sampled digit. -/
theorem scheduled_placed_call {order r M E w Z high T H B j R k : ℕ}
    (scheduled : Diagonal.SparseCellBudgetAt 3076 T (B+10) (j+1) H R k order r)
    (hn : 1 ≤ order) (hr : 1 ≤ r) (hH : 9 ≤ H) (hM : M ≤ TeamScales.width order (1/5))
    (hE : E ≤ TeamScales.width order (1/4)) (hw : 0<w) (hwn : w≤order)
    (hhigh : high.size+1 ≤ B*(logWidth r order+1)^j) (hz : 3*M+Z ≤ 4*(M+E+1)^3)
    {D s m p : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → ℕ) (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m)
    (portID : P ↪ Fin p) (owner : Fin s → ℕ) (state : N.Site → Site) (c gadgets digits : ℕ)
    (field : SparseExterior.Field)
    (howner : ∀ v, owner (siteID v)=cell v) (hin : ∀ v, (state v).incoming=incoming N v)
    (hschema : ∀ v, (state v).Schema) (hpub : load N cell state c false ≤ M) (hexp : load N cell state c true ≤ M)
    (hg : gadgets ≤ M+1) (hd : digits ≤ M+1) (hdigits : digits ≤ R*(logWidth r order+1)^k)
    (hord : SparseExterior.Ordered field.width 0 field.spans) (hpos : ∀ span ∈ field.spans, 0 < span.bits.length)
    (hscalar : ∀ v ∈ sites siteID owner c, (state v).ScalarBound Z)
    (hrows : ∀ v ∈ sites siteID owner c, (state v).RowBound H) (htables : ∀ v, (state v).TableBound T)
    (hfactors : ∀ v, (state v).SplitFields (4*(M+E+1)^3) high)
    (bundles : List Bundle) (hsum : (bundles.map (fun x => count x.factors)).sum+bundles.length ≤ 2*(M+1))
    (supplied : field.width = suppliedSize N cell c) (tail : field.tail.length = gadgets*digits+(bundles.map Bundle.useBits).sum)
    (extent : field.width+field.tail.length ≤ E) (hboxes : ∀ x ∈ bundles,
      count x.factors ≤ x.header.cap ∧ x.header.copies ≤ 4*(M+E+1)^3 ∧ x.header.boxBase+x.header.orig+x.header.cap ≤ 4*(M+E+1)^3)
    {Origin : Type} (placed : CellPacket.Placed Origin) (extra : List Record)
    (read : SparseExterior.logicalCell placed extra field =
      withWiring (cellInput N cell siteID edgeID portID owner state c gadgets digits field.values)
        (supplements (countBase N cell state c+gadgets*digits) bundles)) :
    let input := SparseExterior.logicalCell placed extra field
    (CompactFrame.pack w (Packet.input input.directory input.privateWires field.bytes)).length ≤ TeamScales.width order (1/2) ∧
      input.directory.ProfileWidths ∧ SparseExterior.clock w input.directory input.privateWires field ≤ order^25 := by
  intro input
  have bound := scheduled_sparse_cell scheduled hn hr hH hM hE hw hwn hhigh hz N cell siteID edgeID portID owner state
    c gadgets digits field howner hin hschema hpub hexp hg hd hdigits hord hpos hscalar hrows htables hfactors
    bundles hsum supplied tail extent hboxes
  have base := directory_profileWidths owner N cell siteID edgeID portID state c
    (DiagonalTallyCellReports.countFields (countBase N cell state c) gadgets digits) (fun v _ => hschema v)
  dsimp only [input]
  rw [read]
  refine ⟨bound.1,?_,bound.2.1⟩
  intro row hr
  rcases List.mem_append.mp hr with rowOld | rowNew
  · exact base row rowOld
  · exact wiring_profile (supplements_wiring _ bundles row rowNew)

end Packing.Inherited.FinalCell

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedEntryPlacement

/-! # Transporting a returned placement to the observed public frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term FiniteEvaluator

private theorem atRecordedFrame {H : OpenSuffix.Inputs} {a : RoutingISA.CubeArena.Layout}
    {before : DiagonalTallyAllocation.BeforeTasks} {base actual : ℕ} {memory : ℕ → ℕ}
    (frame : actual=base) (placement : OpenSuffix.Placement H a before base memory) :
    OpenSuffix.Placement H a before actual memory := by
  cases frame
  exact placement

/-- Transport the actual placement of an issued entry to the observed public
frame, keeping its original arena, control stage, report tables, and memory. -/
elab "originalPaidPlacement%" source:term:max : term => do
  let entry ← elabTerm source none
  let frame ← mkProjection entry `frame
  let stored ← mkProjection entry `placement
  let some eq ← whnfUntil (← inferType frame) ``Eq | throwError "expected the opened frame equality"
  let some p ← whnfUntil (← inferType stored) ``OpenSuffix.Placement | throwError "expected a stored placement"
  let #[section_,arena,tables,base,memory] := p.getAppArgs | throwError "unexpected placement operands"
  return mkAppN (Lean.mkConst ``atRecordedFrame) #[section_,arena,tables,base,eq.getAppArgs[1]!,memory,frame,stored]
end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteEvaluatorCubeStopWord

/-! # The cube's last address in a fitted evaluator -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

/-- A word which holds the signed evaluator's end address also holds every
address up to the end of its cube. The constant deck precedes the task arena. -/
theorem Layout.cube_stop_lt_word (t : Layout) {w u v k : ℕ}
    (fit : t.endAddress w u v k < 2^w) : t.cube.stop < 2^w := by
  apply lt_of_le_of_lt _ ((t.before_limit_le_endAddress w u v k).trans_lt fit)
  apply le_trans _ (show t.before.start ≤ t.before.limit by rw [t.before.footprint]; omega)
  apply le_trans _ t.constants_le_before
  unfold CubeConstants.arenaEnd CubeConstants.idBase
  omega

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReturnedHostDelivery

/-! # Reading a returned bundle at its observed host frame -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term FiniteEvaluator DiagonalTallyCellReports

private theorem atReturnedHost (P : ℕ → Prop) {base actual : ℕ}
    (frame : actual = base) (stored : P base) : P actual := by
  cases frame
  exact stored

/-- Keep the reports, bundle table, bit widths and room proof, changing only the
frame used by the cable copy to read the delivered bundle. -/
private def hostAtReturnedEntry (entry stored : Expr) : MetaM Expr := do
  let frame ← mkProjection entry `frame
  let some frameEq ← whnfUntil (← inferType frame) ``Eq
    | throwError "expected the returned control entry's frame equation"
  let #[_, actual, base] := frameEq.getAppArgs | throwError "unexpected frame equation"
  forallBoundedTelescope (← inferType stored) (some 2) fun js result => do
    unless js.size = 2 do throwError "expected the bundle and its presence"
    let some parts ← whnfUntil result ``And | throwError "expected delivery and site room"
    let #[words, room] := parts.getAppArgs | throwError "unexpected delivery and room"
    let some delivered ← whnfUntil words ``ReportBundle.delivered
      | throwError "expected the delivered bundle"
    let #[bundle, layout, description, image] := delivered.getAppArgs
      | throwError "unexpected bundle receipt"
    let some host ← whnfUntil image ``OpenSuffix.hostImage
      | throwError "expected the recorded host memory"
    let #[_, memory] := host.getAppArgs | throwError "unexpected host memory"
    let motive ← withLocalDeclD `cursor (mkConst ``Nat) fun cursor => do
      let imageAt := mkApp2 host.getAppFn cursor memory
      let received := mkAppN delivered.getAppFn #[bundle,layout,description,imageAt]
      let visits ← mkForallFVars js (mkApp2 parts.getAppFn received room)
      mkLambdaFVars #[cursor] visits
    return mkAppN (Lean.mkConst ``atReturnedHost) #[motive,base,actual,frame,stored]

/-- Read the registered bundle at the actual frame of its returned control entry. -/
elab "originalHostedAtEntry%" entry:term:max stored:term:max : term => do
  hostAtReturnedEntry (← elabTerm entry none) (← elabTerm stored none)

end Diagonal

end BorderVNP
end Computability
end OAI

end
