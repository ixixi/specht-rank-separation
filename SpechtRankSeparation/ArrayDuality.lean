module
public import SpechtRankSeparation.DirectSum
public import Mathlib.Analysis.Subadditive

/-! The limit and the maximum formulas for arbitrary finite arrays,
including zero tensors and arrays with an empty leg. -/
@[expose] public section
noncomputable section
open SpechtRankExponents.Duality Filter Topology
open scoped Classical
namespace SpechtRankSeparation.ArrayDuality

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  (X : I → J → K → ℂ)

def cost (n : ℕ) : ℕ := sInf {r : ℕ | restrict (ofArray X ^ n) r}

theorem minimum (n : ℕ) : restrict (ofArray X ^ n) (cost X n) :=
  Nat.sInf_mem (s:={r : ℕ | restrict (ofArray X ^ n) r}) (restrict_upper _)

theorem cost_le_iff (n r : ℕ) :
    cost X n ≤ r ↔ ∃ (a : Fin r → (Fin n → I) → ℂ) (b : Fin r → (Fin n → J) → ℂ)
      (c : Fin r → (Fin n → K) → ℂ), ∀ x y z,
      ∏ k, X (x k) (y k) (z k) = ∑ l, a l x * b l y * c l z := by
  change _ ↔ ∃ (a : Fin r → (Fin n → I) → ℂ) (b : Fin r → (Fin n → J) → ℂ)
    (c : Fin r → (Fin n → K) → ℂ), ∀ x y z, powerArray X n x y z = ∑ l, a l x * b l y * c l z
  rw [← restrict_nat,ofArray_power]
  exact ⟨fun h => restrict_trans (minimum X n) (restrict_good.nat h),
    fun h => Nat.sInf_le (s:={r : ℕ | restrict (ofArray X ^ n) r}) h⟩

theorem submultiplicative : Submultiplicative (fun n => (cost X n : ℝ)) := by
  intro m n
  rw [← Nat.cast_mul,Nat.cast_le]
  apply Nat.sInf_le (s:={r : ℕ | restrict (ofArray X ^ (m+n)) r})
  change restrict (ofArray X ^ (m+n)) ((cost X m * cost X n : ℕ) : S)
  rw [pow_add,Nat.cast_mul]
  exact restrict_mul (minimum X m) (minimum X n)

def asymptotic : ℝ := (submultiplicative X).lim

theorem limit :
    Tendsto (fun n => (cost X n : ℝ) ^ (1/(n:ℝ))) atTop (𝓝 (asymptotic X)) := by
  simpa only [asymptotic,one_div] using (submultiplicative X).tendsto_lim (fun n => Nat.cast_nonneg _)

theorem power_price (φ : Point) (n : ℕ) : φ.val (powerArray X n) = φ.val X ^ n := by
  induction n with
  | zero =>
    rw [pow_zero,show powerArray X 0 = fun _ _ _ => 1 by funext x y z; simp [powerArray]]
    apply le_antisymm
    · simpa only [φ.unit] using φ.restrict (fun (_ _ _ : Unit) => (1:ℂ))
        (fun _ : Fin 0 → I => ()) (fun _ : Fin 0 → J => ()) (fun _ : Fin 0 → K => ())
    simpa only [φ.unit] using φ.restrict
      (fun (_ : Fin 0 → I) (_ : Fin 0 → J) (_ : Fin 0 → K) => (1:ℂ))
      (fun _ : Unit => Fin.elim0) (fun _ : Unit => Fin.elim0) (fun _ : Unit => Fin.elim0)
  | succ n ih =>
    rw [pow_succ',← ih,← φ.tensor]
    let a := Fin.consEquiv (fun _ : Fin (n+1) => I)
    let b := Fin.consEquiv (fun _ : Fin (n+1) => J)
    let c := Fin.consEquiv (fun _ : Fin (n+1) => K)
    have h : (fun i j k => powerArray X (n+1) (a i) (b j) (c k)) =
        fun i j k => X i.1 j.1 k.1 * powerArray X n i.2 j.2 k.2 := by
      funext i j k
      simp [powerArray,Fin.prod_univ_succ,a,b,c,Fin.consEquiv_apply]
    rw [← h]
    apply le_antisymm _ (φ.restrict _ a b c)
    simpa using φ.restrict (fun i j k => powerArray X (n+1) (a i) (b j) (c k))
      a.symm b.symm c.symm

theorem upper (φ : Point) : φ.val X ≤ asymptotic X := by
  refine le_csInf ⟨_,1,Set.mem_Ici.mpr le_rfl,rfl⟩ ?_
  rintro _ ⟨n,hn,rfl⟩
  have hn' : 0 < n := hn
  obtain ⟨a,b,c,h⟩ := (cost_le_iff X n _).mp le_rfl
  have h' : φ.AtMost (powerArray X n) (Fintype.card (Fin (cost X n))) :=
    φ.decomposes a b c h
  have hle := (φ.lower _).le h'
  rw [power_price,Fintype.card_fin] at hle
  have hp := φ.nonneg X
  have hr := Real.rpow_le_rpow (pow_nonneg hp _) hle (show 0 ≤ (n : ℝ)⁻¹ by positivity)
  rwa [← Real.rpow_natCast_mul hp,mul_inv_cancel₀ (by positivity),Real.rpow_one] at hr

theorem unit_point : ∃ φ : Point, φ.DirectSum := by
  obtain ⟨φ,hφ,_⟩ := Point.exists_directSum (fun (_ _ _ : Unit) => (1:ℂ)) le_rfl
    (by
      intro n r hn a b c h
      cases r with
      | zero => simpa using h (fun _ => ()) (fun _ => ()) (fun _ => ())
      | succ r => simp)
  exact ⟨φ,hφ⟩

theorem maximum : IsGreatest {v | ∃ φ : Point, φ.DirectSum ∧ φ.val X = v} (asymptotic X) := by
  refine ⟨?_,?_⟩
  · obtain ⟨ψ,hψ⟩ := unit_point
    by_cases hz : ∀ x y z, X x y z = 0
    · refine ⟨ψ,hψ,le_antisymm (upper X ψ) ?_⟩
      have hc : cost X 1 = 0 := Nat.eq_zero_of_le_zero ((cost_le_iff X 1 0).mpr
        ⟨0,0,0,by intro x y z; simp [hz]⟩)
      have hl := (submultiplicative X).lim_le_rpow (fun n => Nat.cast_nonneg _) one_ne_zero
      rw [hc,Nat.cast_zero,Nat.cast_one,inv_one,Real.rpow_one] at hl
      exact hl.trans (ψ.nonneg X)
    push Not at hz
    obtain ⟨i,j,k,h⟩ := hz
    have h₁ : 1 ≤ asymptotic X := ((ψ.nonzero h).le (ψ.upper X)).trans (upper X ψ)
    suffices H : ∃ φ : Point, φ.DirectSum ∧ asymptotic X ≤ φ.val X by
      obtain ⟨φ,hφ,hv⟩ := H
      exact ⟨φ,hφ,le_antisymm (upper X φ) hv⟩
    apply Point.exists_directSum X h₁
    intro n r hn a b c he
    have hh := (submultiplicative X).lim_le_rpow (fun n => Nat.cast_nonneg _) hn.ne'
    have hp := pow_le_pow_left₀ (zero_le_one.trans h₁) hh n
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _),inv_mul_cancel₀ (by positivity),
      Real.rpow_one] at hp
    exact hp.trans (Nat.cast_le.mpr ((cost_le_iff X n r).mpr ⟨a,b,c,he⟩))
  rintro _ ⟨φ,_,rfl⟩
  exact upper X φ

end SpechtRankSeparation.ArrayDuality
