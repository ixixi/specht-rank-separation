module

public import SpechtRankSeparation.ActivePair

/-! Six-point padding, including zero padding. The normalization is made
once for a single edge triple and then repeated by disjoint union. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Active
open Split Pools

theorem pad_unit :
    ∃ x y z : Harmonic 6 (2*1), ∀ i, F 6 (2*1) i x y z = if i = 1 then 1 else 0 := by
  obtain ⟨X,Y,Z,hzero,hmm⟩ := three_pools (u := 2) (J := 1) le_rfl le_rfl
  let p : Fin (d 2 1) × Fin (d 2 1) := (⟨0, by decide⟩,⟨0, by decide⟩)
  refine ⟨X p,Y p,Z p,?_⟩
  intro i
  rcases lt_trichotomy i 1 with h|h|h
  · simp only [hzero i h p p p,h.ne,↓reduceIte]
  · subst i
    simpa [MM,p] using hmm p p p
  · simp [F_above (X p) (Y p) (Z p) (j := i) (by omega),h.ne']

theorem extend (k j : ℕ) {n : ℕ} (x y z : Harmonic n (2*j))
    (h : ∀ i, F n (2*j) i x y z = if i = j then F n (2*j) j x y z else 0)
    {m J : ℕ} (hm : m = n + 6*k) (hJ : J = j+k)
    (u v w : Harmonic (6*k) (2*k))
    (hpad : ∀ i, F (6*k) (2*k) i u v w = if i = k then 1 else 0) :
    let e := (finCongr hm).trans finSumFinEquiv.symm
    let ht : 2*J = 2*j+2*k := by omega
    ∀ i, F m (2*J) i (join e ht x u) (join e ht y v) (join e ht z w) =
      if i = J then F n (2*j) j x y z else 0 := by
  intro e ht i
  rw [join_F]
  by_cases hi : j ≤ i
  · rw [sum_eq_single_of_mem j (mem_range.mpr (Nat.lt_succ_of_le hi)),hpad]
    · by_cases he : i = J
      · simp [he,hJ]
      · simp [he,show i-j ≠ k by omega]
    intro a _ ha
    rw [h a]
    simp [ha]
  · rw [sum_eq_zero]
    · simp [show i ≠ J by omega]
    intro a ha
    have := mem_range.mp ha
    rw [h a]
    simp [show a ≠ j by omega]

theorem padding (k : ℕ) :
    ∃ x y z : Harmonic (6*k) (2*k), ∀ i, F (6*k) (2*k) i x y z = if i = k then 1 else 0 := by
  induction k with
  | zero =>
    refine ⟨vac 0,vac 0,vac 0,?_⟩
    intro i
    rw [only_top _ _ _ (vac_12 _ _).1, (vac_12 _ _).2]
    simp [Cube.dot,vac,show (default : Finset (Fin 0)) = ∅ from rfl]
  | succ k ih =>
    obtain ⟨x,y,z,h⟩ := ih
    obtain ⟨u,v,w,hpad⟩ := pad_unit
    have h₀ := h k
    simp only [↓reduceIte] at h₀
    have hh := extend 1 k x y z (by simpa only [h₀] using h)
      (m := 6*(k+1)) (J := k+1) (by omega) rfl u v w hpad
    simp only [h₀] at hh
    exact ⟨_,_,_,hh⟩

theorem pad_restriction {n j m J : ℕ} {α β γ : Type}
    (X : α → Harmonic n (2*j)) (Y : β → Harmonic n (2*j)) (Z : γ → Harmonic n (2*j))
    (h : ∀ i < j, ∀ a b c, F n (2*j) i (X a) (Y b) (Z c) = 0)
    (hm : m = n + 6*(J-j)) (hJ : j ≤ J) :
    ∃ X' : α → Harmonic m (2*J), ∃ Y' : β → Harmonic m (2*J), ∃ Z' : γ → Harmonic m (2*J),
      (∀ i < J, ∀ a b c, F m (2*J) i (X' a) (Y' b) (Z' c) = 0) ∧
      ∀ a b c, F m (2*J) J (X' a) (Y' b) (Z' c) = F n (2*j) j (X a) (Y b) (Z c) := by
  obtain ⟨u,v,w,hpad⟩ := padding (J-j)
  let e := (finCongr hm).trans finSumFinEquiv.symm
  have ht : 2*J = 2*j+2*(J-j) := by omega
  have he a b c := extend (J-j) j (X a) (Y b) (Z c) (by
    intro i
    rcases lt_trichotomy i j with hi | hi | hi
    · simp [h i hi,hi.ne]
    · simp [hi]
    · simp [F_above (X a) (Y b) (Z c) (j := i) (by omega),hi.ne']) hm (J := J) (by omega) u v w hpad
  refine ⟨fun a => join e ht (X a) u,fun b => join e ht (Y b) v,fun c => join e ht (Z c) w,?_,?_⟩
  · intro i hi a b c
    simpa only [hi.ne,↓reduceIte] using he a b c i
  · intro a b c
    simpa only [↓reduceIte] using he a b c J

end SpechtRankSeparation.Active
