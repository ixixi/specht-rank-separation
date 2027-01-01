module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0454B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeReportSlot

/-! # The native cube report uses the selected history's directed crossing slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.RoutingOutputs.NativeDemands

open Crossing Diagonal Diagonal.CellEntries BorderVNP.Cube Cube.Physical NativeAssignments Packing.Inherited
open scoped Classical

variable {D C sv ne np r : ℕ} {P K : Type} [Fintype P] [Field K] {bits : P → ℕ}
    (N : Network D P bits) (cell : N.Site → Fin C) (site : N.Site ↪ Fin sv)
    (edge : N.Edge ↪ Fin ne) (port : P ↪ Fin np) (state : Site.Programs N)
    (dir : Directory.Layout) (old : Fin dir.entries ↪ N.Site)
    (live : (Fin dir.teams × Fin dir.sites) ↪ P)
    (gap : ℕ) (bounds : dir.DestinationBounds) (cube : FixedCube K)
    {d : ℕ} (hd : 0<d) {volume : ℝ} {cap : ℕ}

local notation "list" => rows N cell edge port dir old live gap
local notation "recv" => receiver N cell edge port dir old live gap bounds
local notation3 (prettyPrint := false) "cost" => fun i : Fin (list).length => (list)[i.val].width

/-- A physical host table can prove the cable capacity independently. The resulting
within-bin addresses are exactly the bits used by the native signed packet. -/
theorem checkedDirectory_host_slot (budget : PackedLabelBudget N cell recv cost volume cap (d^(cube.pred+1)))
    (size : ∀ j, load (cablePair (cableOrder N cell edge) (crossSrc N cell) (crossDst N cell)
      (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd))
      (crossWidth N cell ∘ (cableOrder N cell edge).symm) j ≤
        blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))*(cube.h*cube.b)) :
    packedSlotEmbedding N cell (cableOrder N cell edge)
      (meanPackedLabel N cell recv cost (List.finRange C) cube.pred d hd)
      (blocksFor volume (cube.h*cube.b) (d^(cube.pred+1))) (cube.h*cube.b) size =
    (checkedDirectory (r:=r) N cell site edge port state dir old live gap bounds cube hd budget).slot := by
  unfold checkedDirectory meanPackedEmbedding balancedPackedEmbedding
  rfl

end Packing.RoutingOutputs.NativeDemands

end BorderVNP
end Computability
end OAI

end
