module
public import SpechtRankSeparation.BoundaryFactor
public import SpechtRankSeparation.BoundarySeries

/-! A partition saturates both pools, so no shifted term of a harmonic
lift can contribute. -/
@[expose] public section
noncomputable section
open Finset Real
namespace SpechtRankSeparation.BoundaryWork
open Split Pools Bernoulli Bidir
variable {n N m l b i j k : ℕ}

def triples (e : Fin N ≃ Fin m ⊕ Fin n) : Triple N ≃ Triple m × Triple n where
  toFun p := (((split e p.1).1,(split e p.2.1).1,(split e p.2.2).1),
              ((split e p.1).2,(split e p.2.1).2,(split e p.2.2).2))
  invFun p := ((split e).symm (p.1.1,p.2.1),(split e).symm (p.1.2.1,p.2.2.1),
      (split e).symm (p.1.2.2,p.2.2.2))
  left_inv p := by simp
  right_inv p := by simp

theorem split_three (e : Fin N ≃ Fin m ⊕ Fin n)
    (f : Triple N → ℂ) (g : Triple m → ℂ) (h : Triple n → ℂ)
    (he : ∀ a b c, f (a,b,c) =
      g ((split e a).1,(split e b).1,(split e c).1) *
      h ((split e a).2,(split e b).2,(split e c).2)) :
    (∑ a, ∑ b, ∑ c, f (a,b,c)) =
      (∑ a, ∑ b, ∑ c, g (a,b,c)) * (∑ a, ∑ b, ∑ c, h (a,b,c)) := by
  have he' (p : Triple N) : f p = g (triples e p).1 * h (triples e p).2 :=
    he p.1 p.2.1 p.2.2
  have h₁ : ∑ p, f p = (∑ p, g p)*(∑ p, h p) := by
    simp_rw [he']
    rw [(triples e).sum_comp (fun q => g q.1 * h q.2),Fintype.sum_prod_type,sum_mul]
    simp only [mul_sum]
  simpa only [Fintype.sum_prod_type] using h₁

theorem sep_split (e : Fin N ≃ Fin m ⊕ Fin n) (a b c : Finset (Fin N)) :
    separate a b c ↔ separate (split e a).1 (split e b).1 (split e c).1 ∧
        separate (split e a).2 (split e b).2 (split e c).2 := by
  simp only [separate,split_disjoint e,split_union e]
  tauto

open scoped Classical in
def disjTerm (x y z : Input n) (p : Triple n) : ℂ :=
  if separate p.1 p.2.1 p.2.2 then x p.1 * y p.2.1 * z p.2.2 else 0

theorem part_prod (e : Fin N ≃ Fin m ⊕ Fin n) (x y z : Input m) (u v w : Input n) :
    part (Pools.prod e x u) (Pools.prod e y v) (Pools.prod e z w) =
      part x y z * part u v w := by
  classical
  apply split_three e (disjTerm _ _ _) (disjTerm x y z) (disjTerm u v w)
  intro a b c
  simp only [disjTerm,sep_split e a b c,Pools.prod,combine]
  split_ifs <;> first | ring1 | tauto

theorem W_eval (b : ℕ) :
    ∃ x : Harmonic (3*b) b, W b x x x = (-12:ℂ)^b := by
  induction b with
  | zero =>
    refine ⟨vac _,?_⟩
    rw [W_series]
    simp [Outside.series,F,vac]
  | succ b ih =>
    obtain ⟨x,hx⟩ := ih
    let e := (finCongr (by omega : 3*(b+1) = 3*b+3)).trans finSumFinEquiv.symm
    have ht : W 1 threeVector threeVector threeVector = -12 := by
      rw [W_series]
      norm_num [Outside.series,Complex.I_pow_three]
      rw [show F (3*1) 1 0 threeVector threeVector threeVector = -6 from three_eval]
      linear_combination (-12 : ℂ) * Complex.I_sq
    refine ⟨join e rfl x threeVector,?_⟩
    rw [pow_succ,← hx,← ht]
    exact part_prod e x.val x.val x.val threeVector.val threeVector.val threeVector.val

theorem W_unit (φ : Point) (b : ℕ) : φ.AtLeast (W b) 1 := by
  obtain ⟨x,hx⟩ := W_eval b
  exact φ.nonzero (show W b x x x ≠ 0 from hx.symm ▸ pow_ne_zero _ (by norm_num : (-12:ℂ) ≠ 0))

def bridge (hb : b=m+l) := (finCongr (by omega : 3*b=3*m+3*l)).trans finSumFinEquiv.symm

def liftPair (hb : b=m+l) (hi : i ≤ m) (hl : i ≤ l)
    (x : ↥(Harmonic (3*m) (m-i)) × ↥(Harmonic (3*l) l)) : Harmonic (3*b) b :=
  ⟨(liftLeg (bridge hb) x.1 (by omega) i (by omega : m-i+i=m) hl x.2).val,by
    subst b; exact (liftLeg (bridge rfl) x.1 (by omega) i (by omega : m-i+i=m) hl x.2).property⟩

theorem restore (hb : b=m+l) (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m)
    (hil : i ≤ l) (hjl : j ≤ l) (hkl : k ≤ l)
    (x : ↥(Harmonic (3*m) (m-i)) × ↥(Harmonic (3*l) l))
    (y : ↥(Harmonic (3*m) (m-j)) × ↥(Harmonic (3*l) l))
    (z : ↥(Harmonic (3*m) (m-k)) × ↥(Harmonic (3*l) l)) :
    component (3*m) m i j k x.1 y.1 z.1 * W l x.2 y.2 z.2 =
      W b (liftPair hb hi hil x) (liftPair hb hj hjl y) (liftPair hb hk hkl z) := by
  classical
  let e := bridge hb
  unfold component W Q
  rw [← part_prod e]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro c _
  split
  · rename_i h
    have hsum := sep_le ((sep_split e _ _ _).mp h).2
    have ha := split_card e a
    have hd := split_card e d
    have hc := split_card e c
    by_cases hm : (split e a).1.card=m ∧ (split e d).1.card=m ∧ (split e c).1.card=m
    · unfold liftPair
      rw [lift_base _ _ _ _ _ _ _ a hm.1,lift_base _ _ _ _ _ _ _ d hm.2.1,
        lift_base _ _ _ _ _ _ _ c hm.2.2]
    have hl₁ := Active.raise_support x.1.property.1 i
    have hl₂ := Active.raise_support y.1.property.1 j
    have hl₃ := Active.raise_support z.1.property.1 k
    apply Eq.trans (b:=0)
    · by_contra hn
      simp only [mul_ne_zero_iff] at hn
      have := Hom.exact hl₁ (prod_ne hn.1.1).1
      have := Hom.exact hl₂ (prod_ne hn.1.2).1
      have := Hom.exact hl₃ (prod_ne hn.2).1
      omega
    · symm
      by_contra hn
      simp only [mul_ne_zero_iff] at hn
      have := Hom.exact (liftPair hb hi hil x).property.1 hn.1.1
      have := Hom.exact (liftPair hb hj hjl y).property.1 hn.1.2
      have := Hom.exact (liftPair hb hk hkl z).property.1 hn.2
      have h₁ : (split e a).1.card ≤ m := lift_le e x.1 (by omega) i (by omega) hil x.2 a hn.1.1
      have h₂ : (split e d).1.card ≤ m := lift_le e y.1 (by omega) j (by omega) hjl y.2 d hn.1.2
      have h₃ : (split e c).1.card ≤ m := lift_le e z.1 (by omega) k (by omega) hkl z.2 c hn.2
      omega
  · rfl

end SpechtRankSeparation.BoundaryWork
