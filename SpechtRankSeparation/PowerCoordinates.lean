module
public import SpechtRankSeparation.ArrayDuality
public import SpechtRankSeparation.SpectralBasis

/-! Restriction to basis tuples and extension to multilinear maps give
the same costs for every tensor power of a flag form. -/
@[expose] public section
noncomputable section
open Module Finset Filter Topology
namespace SpechtRankSeparation.PowerCoordinates
variable {N t J k r : ℕ} {c : ℕ → ℂ} {I : Type} [Fintype I]
  (B : Basis I ℂ (Harmonic N t))

def extend (u : (Fin k → I) → ℂ) :
    MultilinearMap ℂ (fun _ : Fin k => ↥(Harmonic N t)) ℂ :=
  ∑ f : Fin k → I, u f •
    ((MultilinearMap.mkPiRing ℂ (Fin k) (1:ℂ)).compLinearMap fun i => B.coord (f i))

lemma extend_apply (u : (Fin k → I) → ℂ) (a : Fin k → ↥(Harmonic N t)) :
    extend B u a = ∑ f, u f * ∏ i, B.repr (a i) (f i) := by
  simp [extend]

lemma cycle (a b d : Fin k → ↥(Harmonic N t)) :
    ∏ i, T N t J c (a i) (b i) (d i) = ∏ i, T N t J c (b i) (d i) (a i) := by
  apply prod_congr rfl
  intro i _
  unfold T
  apply sum_congr rfl
  intro j _
  rw [F_cyclic j]

lemma lift (x : Fin r → (Fin k → I) → ℂ) (y z : Fin r → ℂ)
    (a b d : Fin k → ↥(Harmonic N t))
    (h : ∀ f : Fin k → I,
      ∏ i, T N t J c (B (f i)) (b i) (d i) = ∑ l, x l f * y l * z l) :
    ∏ i, T N t J c (a i) (b i) (d i) = ∑ l, extend B (x l) a * y l * z l := by
  have hx (i : Fin k) : T N t J c (a i) (b i) (d i) =
      ∑ j, B.repr (a i) j * T N t J c (B j) (b i) (d i) := by
    have he := congrArg (firstLeg N t J c) (B.sum_repr (a i))
    rw [map_sum] at he
    have hh := congrFun (congrFun he (b i)) (d i)
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul] at hh
    exact hh.symm
  simp_rw [hx]
  rw [Fintype.prod_sum]
  simp_rw [prod_mul_distrib,h,mul_sum,extend_apply,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro f _
  ring

theorem power_iff :
    ArrayDuality.cost (fun i j l => T N t J c (B i) (B j) (B l)) k ≤ r ↔
    ∃ x y z : Fin r → MultilinearMap ℂ (fun _ : Fin k => ↥(Harmonic N t)) ℂ,
      ∀ a b d : Fin k → ↥(Harmonic N t),
        (∏ i, T N t J c (a i) (b i) (d i)) = ∑ l, x l a * y l b * z l d := by
  rw [ArrayDuality.cost_le_iff]
  constructor
  · rintro ⟨x,y,z,h⟩
    refine ⟨extend B ∘ x,extend B ∘ y,extend B ∘ z,?_⟩
    intro a b d
    apply lift B x (fun l => extend B (y l) b) (fun l => extend B (z l) d)
    intro f
    rw [cycle]
    refine (lift B y (fun l => extend B (z l) d) (fun l => x l f)
      b d (B ∘ f) ?_).trans (sum_congr rfl (fun l _ => by ring))
    intro g
    rw [cycle]
    refine (lift B z (fun l => x l f) (fun l => y l g)
      d (B ∘ f) (B ∘ g) ?_).trans (sum_congr rfl (fun l _ => by ring))
    intro p
    rw [cycle]
    exact (h f g p).trans (sum_congr rfl (fun l _ => by ring))
  rintro ⟨x,y,z,h⟩
  exact ⟨fun l f => x l (B ∘ f),fun l g => y l (B ∘ g),fun l p => z l (B ∘ p),
    fun f g p => h (B ∘ f) (B ∘ g) (B ∘ p)⟩

/-- The coordinate limit is the infimum over all multilinear decompositions. -/
theorem asymptotic_eq :
    ArrayDuality.asymptotic (fun i j l => T N t J c (B i) (B j) (B l)) =
      sInf {v | ∃ k r : ℕ, 0 < k ∧
        (∃ x y z : Fin r → MultilinearMap ℂ (fun _ : Fin k => ↥(Harmonic N t)) ℂ,
          ∀ a b d : Fin k → ↥(Harmonic N t),
            (∏ i, T N t J c (a i) (b i) (d i)) = ∑ l, x l a * y l b * z l d) ∧
        v = (r:ℝ)^(1/(k:ℝ))} := by
  let X := fun i j l => T N t J c (B i) (B j) (B l)
  simp_rw [← power_iff B]
  refine le_antisymm (le_csInf ⟨_,1,ArrayDuality.cost X 1,by decide,le_rfl,rfl⟩ ?_) ?_
  · rintro _ ⟨k,r,hk,hr,rfl⟩
    rw [one_div]
    apply ((ArrayDuality.submultiplicative X).lim_le_rpow
      (fun n => Nat.cast_nonneg _) hk.ne').trans
    exact Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.mpr hr) (by positivity)
  refine le_csInf ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨k,hk,rfl⟩
  refine csInf_le ⟨0,?_⟩ ⟨k,ArrayDuality.cost X k,hk,le_rfl,?_⟩
  · rintro _ ⟨n,r,_,_,rfl⟩
    positivity
  simp only [X,one_div]

theorem duality (e : Entry) :
    IsGreatest {v | ∃ φ : Point, φ.DirectSum ∧ φ.value e = v} (arank e) := by
  let B := finBasis ℂ e.space
  have h := ArrayDuality.maximum (fun i j l => T e.N e.t e.J e.c (B i) (B j) (B l))
  rw [asymptotic_eq B] at h
  exact h

theorem outside_duality (e : Outside.Data) :
    IsGreatest {v | ∃ φ : Point, φ.DirectSum ∧
      φ.price e.N e.t (T e.N e.t e.J e.c) = v} (Outside.arank e) := by
  let B := finBasis ℂ e.space
  have h := ArrayDuality.maximum (fun i j l => T e.N e.t e.J e.c (B i) (B j) (B l))
  rw [asymptotic_eq B] at h
  exact h

theorem limit (e : Entry) :
    Tendsto (fun n => (↑(sInf {r | PowerDecomposition e n r} : ℕ) : ℝ) ^ (1/(n:ℝ)))
      atTop (𝓝 (arank e)) := by
  let B := finBasis ℂ e.space
  let X := fun i j l => T e.N e.t e.J e.c (B i) (B j) (B l)
  have h := ArrayDuality.limit (fun i j l => T e.N e.t e.J e.c (B i) (B j) (B l))
  rw [asymptotic_eq B] at h
  have he (n : ℕ) : sInf {r | PowerDecomposition e n r} = ArrayDuality.cost X n := by
    change sInf {r | ∃ x y z : Fin r → MultilinearMap ℂ (fun _ : Fin n => e.space) ℂ,
      ∀ a b d : Fin n → e.space, (∏ i, T e.N e.t e.J e.c (a i) (b i) (d i)) =
        ∑ l, x l a * y l b * z l d} = _
    simp_rw [← power_iff B]
    exact csInf_Ici
  simp_rw [he]
  exact h

end SpechtRankSeparation.PowerCoordinates
