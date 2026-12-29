module
public import SpechtRankSeparation.BlockPrice
/-! A certified finite restriction and its logarithmic price before the residual factor. -/
@[expose] public section
noncomputable section
open Real
namespace SpechtRankSeparation.Strong

def Supply (m j : ℕ) (w : ℝ) : Prop :=
  ∃ (L W I : Type) (_ : Fintype L) (_ : Fintype W) (_ : Fintype I),
    ActiveMinor m j L W I ∧ 0 < Fintype.card L ∧ 0 < Fintype.card W ∧ 0 < Fintype.card I ∧
    w ≤ log (Fintype.card L) + 9/4 * log (Fintype.card W) - log (Fintype.card I)

theorem Supply.lower {m : ℕ} {w : ℝ} {R : Entry → ℝ} (φ : MatrixPoint R)
    (e : Entry) (h : Supply m e.J w) (hf : e.Fits m) :
    w + log ((e.N-m).choose (e.t-2*e.J)) - log 25 ≤ log (R e) := by
  obtain ⟨L,W,I,hL,hW,hI,h,hl,hw,hi,hprice⟩ := h
  linarith [minor_log φ e h hf hl hw hi]

theorem Supply.pad {m j J : ℕ} {w : ℝ} (h : Supply m j w) (hj : j ≤ J) :
    Supply (m + 6*(J-j)) J w := by
  obtain ⟨L,W,I,hL,hW,hI,h,rest⟩ := h
  exact ⟨L,W,I,hL,hW,hI,active_pad h rfl hj,rest⟩

theorem Supply.weaken {m j : ℕ} {w w' : ℝ} (h : Supply m j w) (hw : w' ≤ w) :
    Supply m j w' := by
  obtain ⟨L,W,I,hL,hW,hI,h,hl,hW',hi,hprice⟩ := h
  exact ⟨L,W,I,hL,hW,hI,h,hl,hW',hi,hw.trans hprice⟩
end SpechtRankSeparation.Strong
