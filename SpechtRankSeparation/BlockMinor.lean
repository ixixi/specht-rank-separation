module

public import SpechtRankSeparation.BlockPivot
public import SpechtRankSeparation.ActivePad
public import SpechtRankSeparation.BlockRate

/-! Integer weights and finite copy maps for degenerations to direct sums of
matrix products. We use one input vector per coordinate and one scalar per copy. -/
@[expose] public section
noncomputable section
open Finset Real
namespace SpechtRankSeparation

abbrev Site (L W : Type) := L × W × W

variable {L W I : Type} [Fintype I]

def Matches (x y z : Site L W) : Prop :=
  x.1 = y.1 ∧ y.1 = z.1 ∧ x.2.1 = z.2.2 ∧ x.2.2 = y.2.1 ∧ y.2.2 = z.2.1

/-- An entry of Laurent weight w and coefficient c specializes to the
indicator of P. A vanishing coefficient is allowed at any weight. -/
def Lead (P : Prop) (w : ℤ) (c : ℂ) : Prop :=
  (P → w = 0 ∧ c = 1) ∧ (c ≠ 0 → w ≤ 0 → P)

theorem Lead.nonneg {P : Prop} {w : ℤ} {c : ℂ} (h : Lead P w c) (hc : c ≠ 0) : 0 ≤ w := by
  by_contra! hn
  exact hn.ne (h.1 (h.2 hc hn.le)).1

theorem Lead.mul {P Q S : Prop} {w v : ℤ} {c d : ℂ}
    (h : Lead P w c) (k : Lead Q v d) (he : S ↔ P ∧ Q) : Lead S (w+v) (c*d) := by
  constructor
  · intro hs
    obtain ⟨hp,hq⟩ := he.mp hs
    simp [(h.1 hp).1,(h.1 hp).2,(k.1 hq).1,(k.1 hq).2]
  · intro hc hs
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hc
    have hw := h.nonneg h₁
    have hv := k.nonneg h₂
    exact he.mpr ⟨h.2 h₁ (by omega), k.2 h₂ (by omega)⟩

def filterCoeff (f g h : I → ℂ) := ∑ i, f i * (g i * h i)

structure Wire (E I : Type) where
  val : E
  weight : ℤ
  phase : I → ℂ

def Minor {E : Type} (t : E → E → E → ℂ) (L W I : Type) [Fintype I] : Prop :=
  ∃ X Y Z : Site L W → Wire E I, ∀ x y z,
    Lead (Matches x y z) ((X x).weight + (Y y).weight + (Z z).weight)
      (filterCoeff (X x).phase (Y y).phase (Z z).phase * t (X x).val (Y y).val (Z z).val)

def ActiveMinor (n j : ℕ) (L W I : Type) [Fintype I] : Prop :=
  ∃ X Y Z : Site L W → Wire (Harmonic n (2*j)) I,
    (∀ i < j, ∀ x y z, F n (2*j) i (X x).val (Y y).val (Z z).val = 0) ∧
    ∀ x y z, Lead (Matches x y z) ((X x).weight + (Y y).weight + (Z z).weight)
      (filterCoeff (X x).phase (Y y).phase (Z z).phase *
        F n (2*j) j (X x).val (Y y).val (Z z).val)

theorem active_pad {n j m J : ℕ} (h : ActiveMinor n j L W I)
    (hm : m = n + 6*(J-j)) (hJ : j ≤ J) : ActiveMinor m J L W I := by
  obtain ⟨X,Y,Z,hlo,hhi⟩ := h
  obtain ⟨x,y,z,hl,hh⟩ := Active.pad_restriction (fun a => (X a).val)
    (fun a => (Y a).val) (fun a => (Z a).val) hlo hm hJ
  refine ⟨fun a => ⟨x a,(X a).weight,(X a).phase⟩, fun a => ⟨y a,(Y a).weight,(Y a).phase⟩,
    fun a => ⟨z a,(Z a).weight,(Z a).phase⟩,hl,?_⟩
  intro a b c
  simp only [hh]
  exact hhi a b c

theorem pair_active {u j : ℕ} (hj : 1 ≤ j) (hu : 2*j ≤ u) :
    ActiveMinor (3*u) j Unit (Fin (d u j)) Unit := by
  obtain ⟨X,Y,Z,hzero,hmm⟩ := three_pools hj hu
  refine ⟨fun x => ⟨X x.2,0,fun _ => 1⟩, fun y => ⟨Y y.2,0,fun _ => 1⟩,
    fun z => ⟨Z z.2,0,fun _ => 1⟩,fun i hi x y z => hzero i hi x.2 y.2 z.2,?_⟩
  intro x y z
  simp only [hmm,filterCoeff,Matches,Lead,MM]
  split <;> simp_all

theorem pivot_lead {n r k : ℕ} {f : Fin k → ℤ} {X Y : Fin k → Harmonic n r}
    (hinj : Function.Injective f) (hdiag : ∀ i, F n r 0 (X i) (Y i) (X i) = 1)
    (htri : ∀ i j l, F n r 0 (X i) (Y j) (X l) ≠ 0 → f i ≤ f j ∧ f l ≤ f j)
    (i j l : Fin k) :
    Lead (i = j ∧ j = l) (-f i + 2*f j + -f l) (F n r 0 (X i) (Y j) (X l)) := by
  constructor
  · rintro ⟨rfl,rfl⟩
    exact ⟨by ring,hdiag _⟩
  · intro hne hle
    obtain ⟨h₁,h₂⟩ := htri i j l hne
    exact ⟨hinj (by omega),hinj (by omega)⟩

theorem extend_minor (e : Entry) {m : ℕ} (hf : e.Fits m) (h : ActiveMinor m e.J L W I) :
    ∃ k, (e.N-m).choose (e.t-2*e.J) ≤ 25*k ∧
      Minor (T e.N e.t e.J e.c) (L × Fin k) W I := by
  let n := e.N-m
  let r := e.t-2*e.J
  let σ : Fin e.N ≃ Fin m ⊕ Fin n :=
    (finCongr (show e.N = m+n by unfold n; have := hf.1; omega)).trans finSumFinEquiv.symm
  have ht : e.t = 2*e.J+r := (Nat.add_sub_of_le e.hj).symm
  obtain ⟨k,f,U,V,hk,hinj,hdiag,htri⟩ := Pivot.triangular hf.2
  obtain ⟨X,Y,Z,hzero,hlead⟩ := h
  let proj : Site (L × Fin k) W → Site L W := fun p => (p.1.1,p.2)
  refine ⟨k,hk,
    fun p => ⟨Split.join σ ht (X (proj p)).val (U p.1.2),
      (X (proj p)).weight - f p.1.2, fun i => (e.c e.J)⁻¹ * (X (proj p)).phase i⟩,
    fun p => ⟨Split.join σ ht (Y (proj p)).val (V p.1.2),
      (Y (proj p)).weight + 2*f p.1.2, (Y (proj p)).phase⟩,
    fun p => ⟨Split.join σ ht (Z (proj p)).val (U p.1.2),
      (Z (proj p)).weight - f p.1.2, (Z (proj p)).phase⟩,?_⟩
  intro a b c
  have he : Matches a b c ↔ Matches (proj a) (proj b) (proj c) ∧ a.1.2=b.1.2 ∧ b.1.2=c.1.2 := by
    simp only [Matches,proj,Prod.ext_iff]
    tauto
  have hm := (hlead (proj a) (proj b) (proj c)).mul
    (pivot_lead hinj hdiag htri a.1.2 b.1.2 c.1.2) he
  have hlo := fun i hi => hzero i hi (proj a) (proj b) (proj c)
  dsimp only
  rw [Split.join_T σ ht _ _ _ _ _ _ e.c hlo]
  have hscale : ∀ u v w : I → ℂ,
      filterCoeff (fun i => (e.c e.J)⁻¹ * u i) v w = (e.c e.J)⁻¹ * filterCoeff u v w := by
    intro u v w
    simp only [filterCoeff, mul_sum, mul_assoc]
  rw [hscale]
  convert hm using 1
  · ring
  · have := e.top
    field_simp
    rfl

end SpechtRankSeparation
