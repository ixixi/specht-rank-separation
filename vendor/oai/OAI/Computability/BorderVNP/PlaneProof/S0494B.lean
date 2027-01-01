module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0490B
public import OAI.Computability.BorderVNP.PlaneProof.S0336
public import OAI.Computability.BorderVNP.PlaneProof.S0487
public meta import Lean

set_option compiler.relaxedMetaCheck true

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalFragmentWidthAgreement

/-! # The same native pair-width column at every original team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.NativeIntervals

open Crossing Physical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0168 (pairCode_eq)

/-- Each numeric word of the full native width rectangle is the address
of a true pair of product labels, including the zero-width bins. -/
theorem product_pair_exists {dim d z k : ℕ} (hz : d^(dim+1)=z) (hk : k<z^2) :
    ∃ u, pairCode (productCode dim d z hz) u = k := by
  let key : Fin (z*z) := ⟨k,by rwa [←pow_two]⟩
  let p : Fin z × Fin z := finProdFinEquiv.symm key
  let code : Label (dim+1) d ≃ Fin z := finFunctionFinEquiv.trans (finCongr hz)
  refine ⟨(code.symm p.1, code.symm p.2),?_⟩
  rw [pairCode_eq]
  change (finProdFinEquiv (code (code.symm p.1),code (code.symm p.2))).val = k
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply]
  exact congrArg Fin.val (finProdFinEquiv.apply_symm_apply key)

/-- Two native scans with the same physical edge ranks and labels agree
throughout the complete numeric width array, even when their intermediate
memories and sparse row directories differ. -/
theorem PhysicalRows.same_widths {D M dim d : ℕ} {P : Type*} {bits : P → ℕ} {Cell : Type}
    {N : Network D P bits} {cell : N.Site → Cell} {l : Layout} {ord : N.CrossingEdge cell ≃ Fin M}
    {r s : Fin M ↪o Fin l.count} {ca cb : Cell ↪ ℕ} {label : Cell → Label (dim+1) d}
    {hz : d^(dim+1)=l.alphabet} {before before' after after' : ℕ → ℕ}
    (a : PhysicalRows N cell l before ord r ca label (productCode dim d l.alphabet hz))
    (b : PhysicalRows N cell l before' ord s cb label (productCode dim d l.alphabet hz))
    (im : l.Image before l.count after) (im' : l.Image before' l.count after')
    (k : ℕ) (hk : k<l.alphabet^2) : after (l.widths+k) = after' (l.widths+k) := by
  obtain ⟨u,rfl⟩ := product_pair_exists hz hk
  exact (a.image_load im u).trans (b.image_load im' u).symm

end Cube.NativeIntervals

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedOwnerReindex

/-! # Original ownership on the native report's reindexed cable directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical

variable {D C ne ne' np n d blocks K h : ℕ} {P : Type} [Fintype P] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (edge : N.Edge ↪ Fin ne) (he : ne=ne')
    (port : P ↪ Fin np) (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P) (gap : ℕ) (bounds : dir.DestinationBounds)

local notation3 (prettyPrint := false) "castEdge" => edge.trans (finCongr he).toEmbedding
local notation3 (prettyPrint := false) "recv[" e "]" => receiver N cell e port dir old live gap bounds
local notation3 (prettyPrint := false) "width[" e "]" => fun i : Fin (rows N cell e port dir old live gap).length =>
  (rows N cell e port dir old live gap)[i.val].width

/-- Reindexing the padded cable rectangle preserves the whole greedy
allocation. Both the incoming volumes and their receiver indices change
together with the dependent row list. -/
theorem greedyOwner_cast_cables (R b s : ℕ) (label : Fin C → Label (n+1) d) :
    greedyOwner (blocks:=blocks) (K:=K) (h:=h) R b s label recv[castEdge] width[castEdge] =
      greedyOwner R b s label recv[edge] width[edge] := by
  subst ne'
  rfl

end Packing.RoutingOutputs.NativeDemands

namespace TeamContraction

open _root_.OAI.Computability.BorderVNP.Cube _root_.OAI.Computability.BorderVNP.Cube.Physical _root_.OAI.Computability.BorderVNP.Cube.Scatter _root_.OAI.Computability.BorderVNP.Cube.Scatter.Assignment RoutingISA

/-- Transport the actual recorded route and its host-table read together.
The new assignment has precisely the selectors of the original assignment. -/
theorem reindexIssuedOwner {R w : ℕ} {ar : CubeArena.Layout}
    {decl : LengthDeclaration ar.n ar.header.d} {group : Fin ar.header.d → Fin (R+1)}
    {family : TeamRows.Returns (Fin (R+1)) ar w} {raw : Symbols ar.header.d → List Bool}
    {registered native : (Packet ar.n ar.header.d ar.header.blocks → Selector ar.n ar.K ar.h) →
      Fin ar.header.d → Fin (R+1)}
    {q : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) registered}
    {Cell : Type*} {oldLabel label : Cell → Label (ar.n+1) ar.header.d} {word : Cell → ℕ}
    (owners : registered=native) (labels : oldLabel=label)
    (original : ObservedOwned ar decl group family registered raw q)
    (read : ∀ c, word c=(registered q.1 (oldLabel c (chosen ar.b ar.s q.1))).val) :
    ∃ assigned : NativeAssignments.Routed (b:=ar.b) (s:=ar.s) native,
      assigned.1=q.1 ∧ ObservedOwned ar decl group family native raw assigned ∧
      ∀ c, word c=(native assigned.1 (label c (chosen ar.b ar.s assigned.1))).val := by
  subst native label
  exact ⟨q,rfl,original,read⟩

end TeamContraction

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalReportedEndAddressTerm

/-! # Using the dimensions of a returned evaluator's address bound -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Lean Meta Elab Term

/-- Recover the evaluator, word width and three dimensions from a proof
that its end address fits in a word. -/
def reportedEndAddressOperands (bounded : Expr) : MetaM (Array Expr) := do
  let some comparison ← whnfUntil (← inferType bounded) ``LT.lt
    | throwError "expected a strict address bound"
  let #[_, _, left, _] := comparison.getAppArgs | throwError "unexpected address comparison"
  let some address ← whnfUntil left ``RoutingISA.SignedTaskArena.Layout.endAddress
    | throwError "expected the evaluator's end address"
  let parameters := address.getAppArgs
  unless parameters.size == 5 do
    throwError "expected the evaluator, word width and three address dimensions"
  return parameters

/-- Apply the cube's address bound with the dimensions stored in the return. -/
elab "cubeStopAtReportedEnd% " measured:term:max : term => do
  let bounded ← elabTerm measured none
  let parameters ← reportedEndAddressOperands bounded
  return mkAppN (mkConst ``RoutingISA.SignedTaskArena.Layout.cube_stop_lt_word) (parameters.push bounded)

end Diagonal

end BorderVNP
end Computability
end OAI

end
