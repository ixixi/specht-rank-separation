module
public import SpechtRankSeparation.Spectral
public import SpechtRankSeparation.OutsideRank

/-! Evaluation on an arbitrary basis, powers, and the asymptotic-rank bound. -/
@[expose] public section
noncomputable section
open Finset Module Real
namespace SpechtRankSeparation.Point
variable {I J K A : Type} [Fintype I] [Fintype J] [Fintype K]
variable {n t j : ℕ} {c : ℕ → ℂ}

theorem expand (B : Basis I ℂ (Harmonic n t)) (x y z : Harmonic n t) :
    T n t j c x y z =
      ∑ a, ∑ b, ∑ d, B.repr x a * B.repr y b * B.repr z d * T n t j c (B a) (B b) (B d) := by
  have first (u v w : Harmonic n t) :
      T n t j c u v w = ∑ a, B.repr u a * T n t j c v w (B a) := by
    have he := congrArg (firstLeg n t j c) (B.sum_repr u)
    rw [map_sum] at he
    have h := congrFun (congrFun he v) w
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at h
    refine h.symm.trans ?_
    apply sum_congr rfl
    intro a _
    change B.repr u a * T n t j c (B a) v w = _
    apply congrArg (B.repr u a * ·)
    unfold T
    apply sum_congr rfl
    intro i _
    rw [F_cyclic i (B a) v w]
  rw [first]
  apply sum_congr rfl
  intro a _
  rw [first,mul_sum]
  apply sum_congr rfl
  intro b _
  rw [first,mul_sum,mul_sum]
  simp only [mul_assoc]

theorem basis_upper (φ : Point) (B : Basis I ℂ (Harmonic n t)) :
    φ.AtMost (T n t j c) (φ.val (fun a b d => T n t j c (B a) (B b) (B d))) := by
  intro L M N _ _ _ x y z
  have h := φ.map (fun a b d => T n t j c (B a) (B b) (B d))
    (fun l a => B.repr (x l) a) (fun m b => B.repr (y m) b) (fun p d => B.repr (z p) d)
  simpa only [← expand] using h

def price (φ : Point) (n t : ℕ) (f : Array3 (Harmonic n t)) : ℝ :=
  let B := finBasis ℂ (Harmonic n t)
  φ.val (fun i j k => f (B i) (B j) (B k))

theorem realizes (φ : Point) (f : Array3 (Harmonic n t)) :
    φ.AtLeast f (φ.price n t f) :=
  ⟨_,_,_,inferInstance,inferInstance,inferInstance,finBasis ℂ _,finBasis ℂ _,finBasis ℂ _,le_rfl⟩

theorem price_upper (φ : Point) :
    φ.AtMost (T n t j c) (φ.price n t (T n t j c)) := φ.basis_upper (finBasis ℂ _)

theorem price_basis (φ : Point) (B : Basis I ℂ (Harmonic n t)) :
    φ.val (fun a b d => T n t j c (B a) (B b) (B d)) = φ.price n t (T n t j c) :=
  le_antisymm (φ.price_upper B B B) ((φ.realizes _).le (φ.basis_upper B))

def value (φ : Point) (e : Entry) := φ.price e.N e.t (T e.N e.t e.J e.c)

def powArray (f : Array3 I) (k : ℕ) : Array3 (Fin k → I) :=
  fun a b c => ∏ j, f (a j) (b j) (c j)

theorem reindex (φ : Point) (f : Array3 I) (e : J ≃ I) :
    φ.val (fun x y z => f (e x) (e y) (e z)) = φ.val f := by
  apply le_antisymm (φ.restrict f e e e)
  simpa using φ.restrict (fun x y z => f (e x) (e y) (e z)) e.symm e.symm e.symm

theorem pow_val (φ : Point) (f : Array3 I) (k : ℕ) :
    φ.val (powArray f k) = (φ.val f)^k := by
  induction k with
  | zero =>
    have h := φ.reindex (fun _ _ _ : Unit => (1:ℂ))
      (Equiv.ofUnique (Fin 0 → I) Unit)
    rw [show powArray f 0 = fun (_ _ _ : Fin 0 → I) => 1 by funext a b c; simp [powArray]]
    simpa [unit] using h
  | succ k ih =>
    rw [← φ.reindex _ (Fin.consEquiv (fun _ : Fin (k+1) => I)),pow_succ',← ih,
      ← φ.tensor]
    congr 1
    funext a b c
    simp [powArray,Fin.prod_univ_succ,Fin.consEquiv_apply]

theorem pow_bound (φ : Point) {k r : ℕ} (hk : 0 < k)
    (x y z : Fin r → MultilinearMap ℂ (fun _ : Fin k => ↥(Harmonic n t)) ℂ)
    (he : ∀ a b d : Fin k → ↥(Harmonic n t),
      (∏ i, T n t j c (a i) (b i) (d i)) = ∑ i, x i a * y i b * z i d) :
    φ.price n t (T n t j c) ≤ (r:ℝ)^(1/(k:ℝ)) := by
  let B := finBasis ℂ (Harmonic n t)
  let f := fun a b d => T n t j c (B a) (B b) (B d)
  have h : (φ.val f)^k ≤ r := by
    rw [← φ.pow_val]
    have h' : φ.AtMost (powArray f k) (Fintype.card (Fin r)) :=
      φ.decomposes (fun i a => x i (B ∘ a)) (fun i b => y i (B ∘ b))
        (fun i d => z i (B ∘ d)) (fun a b d => he (B ∘ a) (B ∘ b) (B ∘ d))
    rw [Fintype.card_fin] at h'
    exact (φ.lower _).le h'
  have hp := φ.nonneg f
  have hh := Real.rpow_le_rpow (pow_nonneg hp _) h (show 0 ≤ 1/(k:ℝ) by positivity)
  rw [← Real.rpow_natCast_mul hp,mul_one_div_cancel (by positivity),Real.rpow_one] at hh
  exact hh

theorem arank_bound (φ : Point) (e : Entry) : φ.value e ≤ arank e := by
  obtain ⟨x,hx⟩ := cube_expansion (Bernoulli.triangle e.hN) e.hj e.c
  refine le_csInf ⟨_,first_power e ⟨x,x,x,hx⟩⟩ ?_
  rintro _ ⟨k,n,hk,⟨u,v,w,h⟩,rfl⟩
  exact φ.pow_bound hk u v w h

theorem outside_bound (φ : Point) (e : Outside.Data) :
    φ.price e.N e.t (T e.N e.t e.J e.c) ≤ Outside.arank e := by
  obtain ⟨x,hx⟩ := cube_expansion (Bernoulli.triangle_all e.N e.t) e.hj e.c
  refine le_csInf ⟨_,Outside.first_power e ⟨x,x,x,hx⟩⟩ ?_
  rintro _ ⟨k,n,hk,⟨u,v,w,h⟩,rfl⟩
  exact φ.pow_bound hk u v w h

end SpechtRankSeparation.Point
