module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0704
public meta import OAI.Computability.BorderVNP.PlaneProof.S0704
public import OAI.Computability.BorderVNP.PlaneProof.S0710
public import OAI.Computability.BorderVNP.PlaneProof.S0712
public import OAI.Computability.BorderVNP.PlaneProof.S0710B

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalCalendarExecutionOnStoredOriginalReports

/-! # Native execution on the original funded reports of one calendar pin -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal
open Lean Meta Elab Term

set_option maxHeartbeats 9000000
set_option maxRecDepth 24000
set_option cleanup.letToHave false

local elab "storedPhysicalProgram%" : term => do
  return ← SignedCalendarAt.checkedOriginalReportProgram
    ``SignedCalendarAt.siteDataOnStoredReportsAtOriginalInputs
    ``SignedCalendarAt.requestsOnOriginalStoredReports
    ``SignedCalendarAt.runsOnOriginalStoredReports true

set_option Elab.async false in
private noncomputable def storedProgram : (Result : Type 1) ×' Result := storedPhysicalProgram%

/-- The original raw reports and one family of funded returns on that pin yield the complete
native execution. The site, its paid writer and its measured run use those same returns. -/
noncomputable def SignedCalendarAt.executionOnStoredOriginalReports : storedProgram.1 :=
  storedProgram.2

end Diagonal

end BorderVNP
end Computability
end OAI

end
