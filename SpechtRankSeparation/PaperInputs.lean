module
public import SpechtRankSeparation.BoundaryConclusion
public import SpechtRankSeparation.SpectralInterfaces
public import SpechtRankSeparation.SpectralCredit

/-! Known equal-shape multiplicities and the known fixed-site bound for
unsigned partitions. The remaining spectral input is the value on MM₂. -/
@[expose] public section
noncomputable section
open Real Module Finset
namespace SpechtRankSeparation.Paper
open BoundaryWork

def Rosas : Prop :=
  ∀ N t : ℕ, 2*t ≤ N → Module.rank ℂ (Invariants N t) =
    (((t+2)/2 - ((3*t-N+1)/2) : ℕ) : Cardinal)

theorem Rosas.length (h : Rosas) {N t : ℕ} (hn : 2*t ≤ N) :
    Module.rank ℂ (Invariants N t) = Outside.length N t := by
  rw [h N t hn,Outside.length,show (t+2)/2=t/2+1 by omega]

theorem Rosas.stable (h : Rosas) {N t : ℕ} (hn : 3*t ≤ N) :
    finrank ℂ (Invariants N t) = t/2+1 := by
  have hd := h.length (N := N) (t := t) (by omega)
  rw [Outside.stable hn] at hd
  simpa [finrank] using congrArg Cardinal.toNat hd

abbrev Sets (m : ℕ) := Bidir.Points (3*m) m

open scoped Classical in
def unsigned (m : ℕ) : Array3 (Sets m) :=
  fun x y z => if separate x.val y.val z.val then 1 else 0

def LiuSites (φ : Point) : Prop :=
  ∀ m : ℕ, 1 ≤ m → 0 < φ.val (unsigned m) ∧
    3*((m:ℝ)-logb 2 ((m+2).choose 2)) ≤ logb 2 (φ.val (unsigned m))

def unit {m : ℕ} (a : Sets m) : Layer (3*m) m :=
  ⟨Bidir.atom a.val,fun s hs => ite_eq_right (fun he : s = a.val => hs (he.symm ▸ a.property))⟩

theorem unsigned_eq {m : ℕ} (a b c : Sets m) :
    B m (unit a) (unit b) (unit c) = unsigned m a b c := by
  simp only [B,unit,part,Bidir.atom,ite_mul,mul_ite,one_mul,zero_mul,mul_zero]
  rw [sum_eq_single a.val]
  · rw [sum_eq_single b.val]
    · rw [sum_eq_single c.val]
      · simp [unsigned]
      · intro d _ hd
        simp [hd]
      · simp
    · intro d _ hd
      simp [hd]
    · simp
  · intro d _ hd
    simp [hd]
  · simp

theorem LiuSites.toLiu {φ : Point} (h : LiuSites φ) : Liu φ := by
  intro m hm
  obtain ⟨hp,hl⟩ := h m hm
  apply liu_price
  refine ⟨Sets m,Sets m,Sets m,inferInstance,inferInstance,inferInstance,
    unit,unit,unit,?_⟩
  rw [show (fun a b c : Sets m => B m (unit a) (unit b) (unit c)) = unsigned m by
        funext a b c; exact unsigned_eq a b c,← le_log_iff_exp_le hp]
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  simp only [logb] at hl
  field_simp at hl
  linarith

theorem LiuSites.price {φ : Point} (h : LiuSites φ) (m : ℕ) (hm : 1 ≤ m) :
    φ.AtLeast (B m) (exp (3*m*log 2 - 6*log (m+1))) :=
  h.toLiu m hm

end SpechtRankSeparation.Paper
