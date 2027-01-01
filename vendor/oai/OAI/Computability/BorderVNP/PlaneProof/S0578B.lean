module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0570B
public import OAI.Computability.BorderVNP.PlaneProof.S0569B
public import OAI.Computability.BorderVNP.PlaneProof.S0423
public import OAI.Computability.BorderVNP.PlaneProof.S0354
public import OAI.Computability.BorderVNP.PlaneProof.S0487

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.DiagonalFundedReportWordPlacement

/-! # Transport the original report along the same placements as the funded writer -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.SignedTaskArena

open Packing VPVNP.BurstRAM

/-- Equal private and live placement functions name the same published directory
at the same RAM, frame, owned output, and signed report. -/
theorem ReportWords.withEqualPlacements {w frame first base : ℕ} {a : Layout} {D : Directory.Layout}
    {m : Memory w} {pp lp pp' lp' : ℕ → ℕ × ℕ} {written out : ℕ → ℕ} {signed : Bool}
    (ret : ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp lp))) written out signed)
    (placements : pp=pp' ∧ lp=lp') :
    ReportWords a frame (readings (Directory.ISA.publish m first base (D.directory pp' lp'))) written out signed := by
  obtain ⟨rfl,rfl⟩ := placements
  exact ret

end RoutingISA.SignedTaskArena

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalMatchedOriginalBundles

/-! # Original deliveries retained by a matching report -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator.SignedPrep

open Packing.BottomReports DiagonalTallyCellReports DiagonalTallyAllocation

/-- Transfer the delivered original words and their room from the actual
sampled report to matching owner rows, including rows restored from the
packet's cell labels. -/
theorem SameReportCells.originalBundles {C sites w description : ℕ}
    {observed chosen : ReportLayout} {cells : List (ReportCell observed)} {reports : List (ReportCell chosen)}
    {host : Fin sites → Fin C} {header : Fin sites → BundleHeader}
    {payload factors : Fin sites → List CellSparse.Factor} {bits : Fin sites → ℕ → Bool} {ram : ℕ → ℕ}
    (same : SameReportCells cells reports)
    (received : ∀ j, (∃ c∈cells, (host j).val=c.number) →
      (physicalBundle (header j) (payload j) (factors j) (bits j)).delivered observed description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (bits j)).SiteRoom observed w description) :
    ∀ j, (∃ c∈reports, c.number=(host j).val) →
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).delivered chosen description ram ∧
      (physicalBundle (header j) (payload j) (factors j) (fun _ => false)).SiteRoom chosen w description := by
  obtain ⟨layout,rows⟩ := same
  subst chosen
  intro j visited
  have actual := (show SameReportCells cells reports from ⟨rfl,rows⟩).originalVisit _ visited
  obtain ⟨word,room⟩ := received j actual
  exact ⟨word,room.body,room.descriptionRoom,room.values,room.marked,room.padding,room.translated⟩

end RoutingISA.Evaluator.SignedPrep

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalSlottedReturnedReport

/-! # The slotted row and the held report on one owner return -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Evaluator

open VPVNP.BurstRAM BorderVNP.Cube SignedTaskArena Packing

/-- The earlier slotted writer and the retained report refer to the same
published memory once the owner return identifies the public registers. -/
def SlottedWriter.onReportReturn {w base : ℕ} {a : Layout} {d : Directory.Layout}
    {pp lp : ℕ → ℕ × ℕ} {pins : Pins.Layout} {pub active : Arg → Word w}
    {slotted output : Memory w} {I : Type*} [Fintype I]
    {cell : I → Fin a.cube.cells} {key : I ↪ ℕ} {width : I → ℕ}
    (writer : SlottedWriter a.cube d pp lp pins pub slotted base cell key width)
    (publicEq : active=pub)
    (stored : output=Directory.ISA.publish slotted (pub 0).val base (d.directory pp lp))
    {written result : ℕ → ℕ}
    (held : ReportWords a (active 0).val (readings output) written result true) :
    (SlottedWriter a.cube d pp lp pins active slotted base cell key width) ×'
      (ReportWords a (active 0).val (readings (Directory.ISA.publish slotted (active 0).val base (d.directory pp lp)))
        written result true) := by
  subst active
  subst output
  exact ⟨writer,held⟩

end RoutingISA.Evaluator

end BorderVNP
end Computability
end OAI

end
