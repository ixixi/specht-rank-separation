module
public import SpechtRankSeparation.PaperInputs
public import SpechtRankSeparation.Appendix
public import SpechtRankSeparation.EndpointMargins
public import SpechtRankSeparation.LabelBounds

/-! The conclusions as applied to general spectral points. Only the
expansion of an arbitrary invariant needs the external dimension formula. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Paper
variable {φ ψ : Point}

def Bounds (φ : Point) (v : ℝ) (e : Entry) : Prop :=
  ThreeInjective (T e.N e.t e.J e.c) ∧
  v ≤ logb 2 (φ.value e / e.dim) ∧
  logb 2 (φ.value e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
  logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
  logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
  logb 2 (symRank e / e.dim) ≤ scale₂ e + 1

theorem separation :
    ∃ C : ℝ, ∀ φ : Point, φ.MatrixTwo → ∀ e : Entry,
      Bounds φ (5/72 * scale₂ e - C) e := by
  obtain ⟨C,hC⟩ := Strong.separation
  exact ⟨C,fun _ h => hC _ (Point.fixed h)⟩

theorem mixed :
    ∃ C : ℝ, ∀ φ : Point, φ.MatrixTwo →
      (∀ e : Entry, Bounds φ (5/72 * scale₂ e - C) e) ∧
      (∀ (q : ℕ) (l : List Entry),
        Strong.mixedFloor C q l ≤ (Strong.Packet.mixedArray q l).asymptotic) := by
  obtain ⟨C,hC⟩ := separation
  obtain ⟨D,hD⟩ := Strong.mixed
  refine ⟨max C D,?_⟩
  intro φ h
  constructor
  · intro e
    obtain ⟨h₁,h₂,h₃⟩ := hC φ h e
    exact ⟨h₁,(sub_le_sub_left (le_max_left C D) _).trans h₂,h₃⟩
  intro q l
  apply le_trans _ (hD _ (Point.matrixPoint h) (Point.multiplicative h) q l)
  have hd : 0 ≤ (l.map fun e => (e.dim:ℝ)).prod := by
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons,List.prod_cons]
      exact mul_nonneg e.dim_pos.le ih
  unfold Strong.mixedFloor
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right C D) (Nat.cast_nonneg _)) _))
    (mul_nonneg (by positivity) hd)

theorem separation_invariant (hd : Rosas) :
    ∃ C : ℝ, ∀ φ : Point, φ.MatrixTwo → ∀ {N t : ℕ}, 1 ≤ t → 3*t ≤ N →
    ∀ f : Invariants N t, f ≠ 0 → ∃ e : Entry,
      e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      5/72 * scale₂ e - C ≤ logb 2 (φ.value e / e.dim) ∧
      logb 2 (φ.value e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
      logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
      logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
      logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 := by
  obtain ⟨C,hC⟩ := Strong.separation_invariant
  exact ⟨C,fun _ h _ _ ht hn => hC _ (Point.fixed h) ht hn (hd.stable hn)⟩

theorem ratio_scales (h : φ.MatrixTwo)
    (R : Entry → ℝ) (hr : ∀ e, φ.value e ≤ R e ∧ R e ≤ symRank e) (x : ℕ → Entry) :
    (BddAbove (Set.range fun n => ratio R (x n)) ↔
      BddAbove (Set.range fun n => scale₂ (x n))) ∧
    (Tendsto (fun n => ratio R (x n)) atTop atTop ↔
      Tendsto (fun n => scale₂ (x n)) atTop atTop) :=
  Strong.ratio_scales (Point.fixed h) R hr x

theorem slow (hφ : φ.MatrixTwo)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) (B : ℕ → ℝ) (h : Tendsto B atTop atTop) :
    ∃ x : ℕ → Entry,
      (∀ᶠ n in atTop, (x n).N = n ∧ (x n).t = ⌊a*n⌋₊ ∧
        ∀ j, (x n).c j = if j = (x n).J then 1 else 0) ∧
      Tendsto (fun n => (x n).a) atTop (𝓝 a) ∧
      Tendsto (fun n => (x n).J) atTop atTop ∧
      Tendsto (fun n => ((x n).J:ℝ)/(n:ℝ)) atTop (𝓝 0) ∧
      ∀ R : Entry → ℝ, (∀ e, φ.value e ≤ R e ∧ R e ≤ symRank e) →
        Tendsto (fun n => ratio R (x n)) atTop atTop ∧
          ∀ᶠ n in atTop, ratio R (x n) ≤ B n :=
  Strong.slow_all (Point.fixed hφ) ha ha' B h

theorem effective (h : φ.MatrixTwo) (e : Entry) :
    Bounds φ (scale₂ e / 17 - 1000) e :=
  Effective.separation (Point.orderPoint h) φ.arank_bound e

theorem effective_invariant (hd : Rosas) (h : φ.MatrixTwo)
    {N t : ℕ} (ht : 1 ≤ t) (hn : 3*t ≤ N) (f : Invariants N t) (hf : f ≠ 0) :
    ∃ e : Entry, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
    scale₂ e / 17 - 1000 ≤ logb 2 (φ.value e / e.dim) ∧
    logb 2 (φ.value e / e.dim) ≤ logb 2 (arank e / e.dim) ∧
    logb 2 (arank e / e.dim) ≤ logb 2 (rank e / e.dim) ∧
    logb 2 (rank e / e.dim) ≤ logb 2 (symRank e / e.dim) ∧
    logb 2 (symRank e / e.dim) ≤ scale₂ e + 1 :=
  Effective.separation_invariant (Point.orderPoint h) φ.arank_bound ht hn (hd.stable hn) f hf

theorem sharp (hl : LiuSites ψ) :
    ∃ C : ℝ, ∀ e : Entry, e.N = 6*e.J →
      6*e.J - C*√(e.J*logb 2 (e.J+1)) ≤ logb 2 (arank e) ∧
      logb 2 (arank e) ≤ logb 2 (rank e) ∧ logb 2 (rank e) ≤ logb 2 (symRank e) ∧
      logb 2 (symRank e) ≤ 6*e.J := by
  obtain ⟨C,hC⟩ := BoundaryWork.last hl.toLiu
  have hp := log_pos (show (1:ℝ) < 2 by norm_num)
  have hs := Real.sqrt_pos_of_pos hp
  refine ⟨C * √(log 2) / log 2,?_⟩
  intro e hn
  obtain ⟨h₁,h₂,h₃,h₄⟩ := hC e hn
  simp only [logb]
  refine ⟨?_,div_le_div_of_nonneg_right h₂ hp.le,div_le_div_of_nonneg_right h₃ hp.le,
    (div_le_iff₀ hp).mpr h₄⟩
  rw [← mul_div_assoc,Real.sqrt_div (mul_nonneg (Nat.cast_nonneg _)
    (log_nonneg (by simp))),le_div_iff₀ hp]
  field_simp
  linarith

/-- The intermediate estimate of Theorem 10.3 in bits. The active
restriction and its threshold are independent of the chosen point. -/
theorem middle :
    ∃ j : ℕ, ∀ φ : Point, φ.MatrixTwo → ∀ e : Outside.Data, j ≤ e.J →
      e.N ≤ 3*e.t → 50*(6*e.J) ≤ 47*e.N →
      0 < φ.price e.N e.t (T e.N e.t e.J e.c) ∧
      6*e.J*(binEntropy (1/3)/log 2 + 5/432*logb 2 3) +
        (e.N-6*e.J:ℝ)*(binEntropy (((e.t:ℝ)-2*e.J)/(e.N-6*e.J))/log 2) -
        e.N*(binEntropy ((e.t:ℝ)/e.N)/log 2) - (4/log 2 + 1800) ≤
        logb 2 (φ.price e.N e.t (T e.N e.t e.J e.c) / e.dim) := by
  obtain ⟨j,hj⟩ := eventually_atTop.1 Strong.endpoint
  refine ⟨j,?_⟩
  intro φ h e he ha hu
  obtain ⟨hp,hl⟩ := Point.outside_middle h e ha hu (hj e.J he)
  have h₂ := log_pos (show (1:ℝ)<2 by norm_num)
  refine ⟨hp,?_⟩
  rw [← log_div_log,← log_div_log,log_div hp.ne' e.dim_pos.ne']
  field_simp
  rw [mul_comm (e.J:ℝ) 2]
  linarith

theorem extended (h : φ.MatrixTwo) (hl : LiuSites ψ) :
    ∃ C : ℝ, ∀ e : Outside.Data,
      ThreeInjective (T e.N e.t e.J e.c) ∧
      Outside.scale₂ e / 17 - C ≤ logb 2 (Outside.arank e / e.dim) ∧
      logb 2 (Outside.arank e / e.dim) ≤ logb 2 (Outside.rank e / e.dim) ∧
      logb 2 (Outside.rank e / e.dim) ≤ logb 2 (Outside.symRank e / e.dim) ∧
      logb 2 (Outside.symRank e / e.dim) ≤ Outside.scale₂ e + logb 2 (33/16) :=
  Outside.separation (Point.outside h) (BoundaryWork.input hl.toLiu)

theorem extended_invariant (hd : Rosas) (h : φ.MatrixTwo) (hl : LiuSites ψ) :
    ∃ C : ℝ, ∀ {N t : ℕ}, 1 ≤ t → 50*t ≤ 17*N →
      ∀ f : Invariants N t, f ≠ 0 →
      ∃ e : Outside.Data, e.N = N ∧ e.t = t ∧ T N t e.J e.c = f.val ∧ ThreeInjective f.val ∧
      Outside.scale₂ e / 17 - C ≤ logb 2 (Outside.arank e / e.dim) ∧
      logb 2 (Outside.arank e / e.dim) ≤ logb 2 (Outside.rank e / e.dim) ∧
      logb 2 (Outside.rank e / e.dim) ≤ logb 2 (Outside.symRank e / e.dim) ∧
      logb 2 (Outside.symRank e / e.dim) ≤ Outside.scale₂ e + logb 2 (33/16) := by
  obtain ⟨C,hC⟩ := Outside.separation_invariant (Point.outside h) (BoundaryWork.input hl.toLiu)
  refine ⟨C,?_⟩
  intro N t ht hn
  exact hC ht hn (hd.length (by omega))

theorem extended_scales (h : φ.MatrixTwo) (hl : LiuSites ψ) (R : Outside.Data → ℝ)
    (hr : R = Outside.arank ∨ R = Outside.rank ∨ R = Outside.symRank) (x : ℕ → Outside.Data) :
    (BddAbove (Set.range fun n => Outside.normRatio R (x n)) ↔
      BddAbove (Set.range fun n => Outside.scale₂ (x n))) ∧
    (Tendsto (fun n => Outside.normRatio R (x n)) atTop atTop ↔
      Tendsto (fun n => Outside.scale₂ (x n)) atTop atTop) :=
  Outside.ratio_scales (Point.outside h) (BoundaryWork.input hl.toLiu) R hr x

end SpechtRankSeparation.Paper
