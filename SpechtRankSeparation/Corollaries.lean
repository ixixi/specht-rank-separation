module

public import SpechtRankSeparation.Block

/-! Consequences of the uniform logarithmic inequalities. The same entries
work for every choice of normalized rank satisfying the inequalities. -/

@[expose] public section
noncomputable section

namespace SpechtRankSeparation
open Real Filter Topology

def RatioBounds (ρ : Entry → ℝ) : Prop :=
  ∃ C : ℝ, ∀ e : Entry, e.scale/17 - C ≤ Real.log (ρ e) ∧
    Real.log (ρ e) ≤ e.scale + Real.log 2

theorem ratio_bounded_iff {ρ : Entry → ℝ} (hpos : ∀ e, 0 < ρ e) (hmain : RatioBounds ρ)
    (x : ℕ → Entry) :
    BddAbove (Set.range fun n => ρ (x n)) ↔ BddAbove (Set.range fun n => (x n).scale) := by
  obtain ⟨C,hC⟩ := hmain
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨17 * (log M + C),?_⟩
    rintro _ ⟨n,rfl⟩
    have hm := Real.log_le_log (hpos (x n)) (hM (Set.mem_range_self n))
    linarith [(hC (x n)).1]
  · rintro ⟨M,hM⟩
    refine ⟨exp (M + log 2),?_⟩
    rintro _ ⟨n,rfl⟩
    apply (Real.log_le_iff_le_exp (hpos (x n))).mp
    exact (hC (x n)).2.trans (add_le_add_left (hM (Set.mem_range_self n)) _)

theorem ratio_tends_iff {ρ : Entry → ℝ} (hpos : ∀ e, 0 < ρ e) (hmain : RatioBounds ρ)
    (x : ℕ → Entry) :
    Tendsto (fun n => ρ (x n)) atTop atTop ↔
      Tendsto (fun n => (x n).scale) atTop atTop := by
  obtain ⟨C,hC⟩ := hmain
  constructor
  · intro ht
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (M + log 2))]
      with n hn
    simp only [Function.comp_apply] at hn
    linarith [(hC (x n)).2]
  · intro ht
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [ht.eventually (eventually_ge_atTop (17 * (log (max 1 M) + C)))] with n hn
    refine (le_max_right 1 M).trans ?_
    exact (Real.log_le_log_iff (by positivity : 0 < max 1 M) (hpos (x n))).mp
      (by linarith [(hC (x n)).1])

/-- Arbitrarily slow separation at any prescribed positive limiting density.
The universal quantifier over normalized ranks occurs after the choice of x. -/
theorem slow_separation {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (B : ℕ → ℝ)
    (hB : Tendsto B atTop atTop) :
    ∃ x : ℕ → Entry,
      (∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = ⌊a*n⌋₊ ∧
        ∀ j, (x n).c j = if j = (x n).J then 1 else 0) ∧
      Tendsto (fun n => (x n).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n).J) atTop atTop ∧
      Tendsto (fun n => ((x n).J:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ ρ : Entry → ℝ, (∀ e, 0 < ρ e) → RatioBounds ρ →
         Tendsto (fun n => ρ (x n)) atTop atTop ∧ ∀ᶠ n in atTop, ρ (x n) ≤ B n := by
  let t (n : ℕ) := ⌊a*n⌋₊
  let A (n : ℕ) := (t n:ℝ) / (n:ℝ)
  let L (n : ℕ) := log (1 / A n)
  let J (n : ℕ) := min ⌊√(n:ℝ)⌋₊ ⌊(log (B n) - log 2) / L n⌋₊
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have ht : Tendsto t atTop atTop := tendsto_nat_floor_atTop.comp (hn.const_mul_atTop ha)
  have hA : Tendsto A atTop (𝓝 a) := (tendsto_nat_floor_mul_div_atTop ha.le).comp hn
  have hL : Tendsto L atTop (𝓝 (log (1/a))) :=
    ((tendsto_const_nhds.div hA ha.ne').log (by positivity))
  have hp : 0 < log (1/a) := log_pos ((one_lt_div ha).mpr (by linarith))
  have hs := Real.tendsto_sqrt_atTop.comp hn
  have hsn : Tendsto (fun n : ℕ => √(n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    apply (hs.const_div_atTop 1).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn'
    change 1 / √(n:ℝ) = _
    have hn'' : 0 < (n:ℝ) := by positivity
    field_simp
    rw [Real.sq_sqrt hn''.le]
  have hB' : Tendsto (fun n => log (B n) - log 2) atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(tendsto_log_atTop.comp hB).eventually (eventually_ge_atTop (M + log 2))]
      with n h
    exact le_sub_iff_add_le.mpr h
  have hQ : Tendsto (fun n => (log (B n) - log 2) / L n) atTop atTop := by
    simp_rw [div_eq_mul_inv (log _ - _)]
    exact hB'.atTop_mul_pos (inv_pos.mpr hp) (hL.inv₀ hp.ne')
  have hJ : Tendsto J atTop atTop := by
    apply tendsto_atTop.mpr
    intro M
    filter_upwards [(tendsto_nat_floor_atTop.comp hs).eventually (eventually_ge_atTop M),
      (tendsto_nat_floor_atTop.comp hQ).eventually (eventually_ge_atTop M)] with n h₁ h₂
    exact le_min h₁ h₂
  have hJs : Tendsto (fun n => (J n:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) ?_ hsn
    intro n
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hfit : ∀ᶠ n in atTop, 1 ≤ t n ∧ 3*t n ≤ n ∧ 2*J n ≤ t n := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1),eventually_ge_atTop 1,
      (hJs.const_mul 2).eventually_lt hA (by simpa using ha)] with n ht' hn' hj
    refine ⟨ht',?_,?_⟩
    · have hl : (t n:ℝ) ≤ a*n := Nat.floor_le (by positivity)
      exact_mod_cast (show (3:ℝ)*t n ≤ n by nlinarith [Nat.cast_nonneg (α:=ℝ) n])
    · unfold A at hj
      rw [← mul_div_assoc] at hj
      exact_mod_cast ((div_lt_div_iff_of_pos_right (by positivity : 0 < (n:ℝ))).mp hj).le
  let x : ℕ → Entry := fun n =>
    if h : 1 ≤ t n ∧ 3*t n ≤ n ∧ 2*J n ≤ t n then
      ⟨n, t n, J n, fun j => if j = J n then 1 else 0, h.1,h.2.1,h.2.2,by simp⟩
    else ⟨3,1,0,fun _ => 1,by decide,by decide,by decide,one_ne_zero⟩
  have he : ∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = t n ∧ (x n).J = J n ∧
       ∀ j, (x n).c j = if j = (x n).J then 1 else 0 := by
    filter_upwards [hfit] with n h
    simp [x,h]
  have hxa : ∀ᶠ n in atTop, (x n).a = A n := by
    filter_upwards [he] with n h
    rw [Entry.a,h.1,h.2.1]
  refine ⟨x, he.mono (fun _ h => ⟨h.1,h.2.1,h.2.2.2⟩), hA.congr' (hxa.mono (fun _ h => h.symm)),
    hJ.congr' (he.mono (fun _ h => h.2.2.1.symm)),
    hJs.congr' (he.mono (fun _ h => by dsimp; rw [h.2.2.1])),?_⟩
  intro ρ hpos hm
  constructor
  · apply (ratio_tends_iff hpos hm x).mpr
    apply (tendsto_natCast_atTop_iff.mpr hJ |>.atTop_mul_pos hp hL).congr'
    filter_upwards [he,hxa] with n h h'
    rw [Entry.scale,h.2.2.1,h']
  · obtain ⟨C,hC⟩ := hm
    filter_upwards [he,hxa,hL.eventually (lt_mem_nhds hp),hB.eventually (eventually_gt_atTop 0),
      hQ.eventually (eventually_ge_atTop 0)] with n h h' hln hbn hq
    apply (Real.log_le_log_iff (hpos (x n)) hbn).mp
    refine (hC _).2.trans ?_
    rw [Entry.scale,h.2.2.1,h']
    have hJ' : (J n:ℝ) ≤ (log (B n) - log 2)/L n :=
      (Nat.cast_le.mpr (min_le_right _ _)).trans (Nat.floor_le hq)
    exact (le_sub_iff_add_le.mp ((le_div_iff₀ hln).mp hJ'))
end SpechtRankSeparation
