module
public import SpechtRankSeparation.BoundaryConclusion
public import SpechtRankSeparation.Polytabloid
public import SpechtRankSeparation.EqualShapes
public import SpechtRankSeparation.OutsideRelations
public import SpechtRankSeparation.SpectralInterfaces
public import SpechtRankSeparation.SpectralCredit

/-! The invariant basis and the fixed-site estimate for unsigned partitions. -/
@[expose] public section
noncomputable section
open Real Module Finset
namespace SpechtRankSeparation.Paper
open BoundaryWork

def Rosas : Prop :=
  ∀ N t : ℕ, 2*t ≤ N → Module.rank ℂ (Invariants N t) =
    (((t+2)/2 - ((3*t-N+1)/2) : ℕ) : Cardinal)

theorem equal_multiplicity : Rosas := by
  intro N t hn
  rw [OrbitFlag.equal_shape hn,Outside.length,show (t+2)/2=t/2+1 by omega]

theorem Rosas.length (h : Rosas) {N t : ℕ} (hn : 2*t ≤ N) :
    Module.rank ℂ (Invariants N t) = Outside.length N t := by
  rw [h N t hn,Outside.length,show (t+2)/2=t/2+1 by omega]

theorem Rosas.stable (h : Rosas) {N t : ℕ} (hn : 3*t ≤ N) :
    finrank ℂ (Invariants N t) = t/2+1 := by
  have hd := h.length (N := N) (t := t) (by omega)
  rw [Outside.stable hn] at hd
  simpa [finrank] using congrArg Cardinal.toNat hd

theorem stable_basis {N t : ℕ} (hn : 3*t ≤ N) :
    LinearIndependent ℂ (invariantF N t) ∧
    Submodule.span ℂ (Set.range (invariantF N t)) = ⊤ :=
  ⟨flag_independent hn,flag_complete hn (equal_multiplicity.stable hn)⟩

theorem reduced_basis {N t : ℕ} (hn : 2*t ≤ N) :
    LinearIndependent ℂ (Outside.basisTerm N t) ∧
    Submodule.span ℂ (Set.range (Outside.basisTerm N t)) = ⊤ :=
  ⟨Outside.flag_independent,Outside.flag_complete (OrbitFlag.equal_shape hn)⟩

open Polynomial Outside in
theorem relations {N t : ℕ} (hn : 2*t ≤ N) (L : Dual ℂ ℂ[X]) :
    (∀ x y z : Harmonic N t, L (series x y z) = 0) ↔
    ∀ i < length N t, L (factor ((3*t-N+1)/2) * X^(t-2*((3*t-N+1)/2)-2*i)) = 0 :=
  Outside.relations (OrbitFlag.equal_shape hn) L

theorem divisible {N t : ℕ} (hn : 2*t ≤ N) (x y z : Harmonic N t) :
    Outside.factor ((3*t-N+1)/2) ∣ Outside.series x y z :=
  Outside.divisible (OrbitFlag.equal_shape hn) x y z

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

theorem unsigned_price (φ : Point) (m : ℕ) :
    φ.AtLeast (B m) (φ.val (unsigned m)) := by
  refine ⟨Sets m,Sets m,Sets m,inferInstance,inferInstance,inferInstance,
    unit,unit,unit,?_⟩
  simp only [unsigned_eq,le_refl]

theorem unsigned_component (φ : Point) (m : ℕ) :
    ∃ i j k, i ≤ m ∧ j ≤ m ∧ k ≤ m ∧
      φ.AtLeast (component (3*m) m i j k) (φ.val (unsigned m)/(m+1:ℝ)^3) :=
  extract φ m _ (unsigned_price φ m)

theorem LiuSites.toLiu {φ : Point} (h : LiuSites φ) : Liu φ := by
  intro m hm
  obtain ⟨hp,hl⟩ := h m hm
  apply liu_price
  apply (unsigned_price φ m).mono
  rw [← le_log_iff_exp_le hp]
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  simp only [logb] at hl
  field_simp at hl
  linarith

theorem LiuSites.price {φ : Point} (h : LiuSites φ) (m : ℕ) (hm : 1 ≤ m) :
    φ.AtLeast (B m) (exp (3*m*log 2 - 6*log (m+1))) :=
  h.toLiu m hm

end SpechtRankSeparation.Paper
