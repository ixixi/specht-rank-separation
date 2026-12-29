module
public import SpechtRankSeparation.OrderLift
public import SpechtRankSeparation.BlockPrice

/-! The averaged local tensor retains its multiplicities. For each
candidate label its sender can invert the known diagonal multiplicity. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.Order
open Bidir Pools Active Split Pivot Cube Fourier Vacant

variable {n r H b l m d k : ℕ}

def lower (w : ℤ) (c t : ℂ) := (c ≠ 0 → 0 ≤ w) ∧ (if w = 0 then c else 0) = t

theorem lower_mul {w v : ℤ} {a b x y : ℂ} (h : lower w a x) (g : lower v b y) :
    lower (w+v) (a*b) (x*y) := by
  rw [← h.2,← g.2]
  by_cases ha : a = 0
  · simp [ha,lower]
  by_cases hb : b = 0
  · simp [hb,lower]
  have := h.1 ha
  have := g.1 hb
  refine ⟨fun _ => by omega,?_⟩
  split_ifs <;> first | omega | simp

theorem lower_scale {w : ℤ} {a x : ℂ} (h : lower w a x) (c : ℂ) :
    lower w (c*a) (c*x) := by
  refine ⟨fun hh => h.1 (mul_ne_zero_iff.mp hh).2,?_⟩
  rw [← h.2]
  split <;> simp

open scoped Classical in
theorem lower_lead {w : ℤ} {a : ℂ} {P : Prop} [Decidable P] (h : Lead P w a) :
    lower w a (if P then 1 else 0) := by
  refine ⟨h.nonneg,?_⟩
  by_cases hp : P
  · simp [hp,(h.1 hp).1,(h.1 hp).2]
  rw [ite_eq_right hp]
  split
  · exact by_contra fun ha => hp (h.2 ha (by omega))
  · rfl

structure Map (E : Type) where
  val : E
  wt : ℤ

structure Local (n t m d k : ℕ) where
  X : Fin k → Row m d → Map (Harmonic n (2*t))
  Y : Fin k → Row m d → Map (Harmonic n t)
  Z : Fin k → Row m d → Map (Harmonic n t)
  T : Fin k → Row m d → Row m d → Row m d → ℂ
  norm : Row m d → ℂ
  lead : ∀ i a b c, lower ((X i a).wt+(Y i b).wt+(Z i c).wt)
    (total (X i a).val.val (Y i b).val.val (Z i c).val.val) (T i a b c)
  off : ∀ a b c, b.1.1 ≠ c.1.1 → ∀ i, T i a b c = 0
  on : ∀ a b c, a.1.1 = b.1.1 → b.1.1 = c.1.1 →
    norm a * ∑ i, T i a b c =
      if a.2.2.2.1 = b.2.1.2.1 ∧ a.2.1.2.2 = c.2.2.2.2 then 1 else 0

open scoped Classical in
theorem local_of_sets (S U V : Row m d → Blk n)
    (hu : ∀ a, (U a).card = r) (hv : ∀ a, (V a).card = r)
    (off : ∀ a b c, compatible (S a) (U b) (V c) → b.1.1 = c.1.1)
    (on : ∀ a b c, a.1.1 = b.1.1 → b.1.1 = c.1.1 →
      (compatible (S a) (U b) (V c) ↔ a.2.2.2.1 = b.2.1.2.1 ∧ a.2.1.2.2 = c.2.2.2.2))
    (U₀ V₀ : Row m d → Blk n)
    (data : ∀ a, (U₀ a).card = r ∧ (V₀ a).card = r ∧ compatible (S a) (U₀ a) (V₀ a))
    (eq : ∀ a b c, a.1.1 = b.1.1 → b.1.1 = c.1.1 → compatible (S a) (U b) (V c) →
      U b = U₀ a ∧ V c = V₀ a)
    (hn : 4*r ≤ n) (hp : 4*(n+1) ≤ 3^(2*H)*(n-4*r+1)) :
    Nonempty (Local (n+4*H) (r+H) m d (length n)) := by
  obtain ⟨f,hf⟩ := cover hn hp
  obtain ⟨A,B,C,hbuf⟩ := buffer H
  let move := fun i (W : Blk n) => W.map (f i).toEmbedding
  choose x hx using fun i a => top_left (move i (S a)) (2*r)
  choose y hy dy gy using fun i a => top_right (move i (U a)) r H
  choose z hz dz gz using fun i a => top_right (move i (V a)) r H
  let e : Fin (n+4*H) ≃ Fin n ⊕ Fin (4*H) := finSumFinEquiv.symm
  let ok := fun i a b c => compatible (S a) (U b) (V c) ∧ f i ∈ good r H (U b,V c)
  let M := fun a => univ.filter fun i => f i ∈ good r H (U₀ a,V₀ a)
  refine ⟨⟨fun i a => ⟨join e (by omega) (x i a) A, -weight (move i (S a))⟩,
    fun i b => ⟨correct e (hy i b) (dy i b) B (by omega),weight (move i (U b))⟩,
    fun i c => ⟨correct e (hz i c) (dz i c) C (by omega),weight (move i (V c))⟩,
    fun i a b c => if ok i a b c then 1 else 0,fun a => (↑(M a).card:ℂ)⁻¹,?_,?_,?_⟩⟩
  · intro i a b c
    have hh := Order.triangular (x i a).property.1 (hy i b) (hz i c) (hx i a) (gy i b)
      (gz i c) (by simp [move,hu]) (by simp [move,hv])
    have he : ok i a b c ↔ compatible (move i (S a)) (move i (U b)) (move i (V c)) ∧
        move i (S a) ∈ pivots (2*r) weight ∧
        move i (U b) ∈ reversePts n r (2*H) ∧ move i (V c) ∈ reversePts n r (2*H) := by
      have hcompat : compatible (move i (S a)) (move i (U b)) (move i (V c)) ↔
          compatible (S a) (U b) (V c) := by
        simp only [compatible,move,← map_union,disjoint_map,(map_injective _).eq_iff]
      rw [hcompat]
      simp only [ok,good,mem_inter,accepts,mem_filter,mem_univ,true_and,move,Vacant.center]
      apply and_congr_right
      intro h
      rw [h.1]
      exact and_congr ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩ Iff.rfl
    dsimp only [e]
    rw [adjust _ (hy i b) (hz i c) (dy i b) (dz i c) A B C hbuf]
    rw [← he] at hh
    exact lower_lead hh
  · intro a b c h i
    exact ite_eq_right fun h' => h (off a b c h'.1)
  intro a b c h₁ h₂
  have hon := on a b c h₁ h₂
  by_cases h : compatible (S a) (U b) (V c)
  · have he := eq a b c h₁ h₂ h
    have hp : 0 < (M a).card := by
      obtain ⟨i,hi⟩ := hf (U₀ a,V₀ a) (mem_pairs.mpr
        ⟨(data a).1,(data a).2.1,(data a).2.2.2⟩)
      exact card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    have heq (i) : (if ok i a b c then (1:ℂ) else 0) =
        if f i ∈ good r H (U₀ a,V₀ a) then 1 else 0 := by
      have he' : ok i a b c ↔ f i ∈ good r H (U₀ a,V₀ a) := by
        rw [← he.1,← he.2]; exact and_iff_right h
      exact if_congr he' rfl rfl
    rw [ite_eq_left (hon.mp h),sum_congr rfl (fun i _ => heq i),sum_boole]
    exact inv_mul_cancel₀ (show (↑(M a).card:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr hp.ne')
  · rw [ite_eq_right (mt hon.mpr h),sum_eq_zero (fun i _ => ite_eq_right
      (show ¬ ok i a b c from fun hc => h hc.1)),mul_zero]

end SpechtRankSeparation.Order
