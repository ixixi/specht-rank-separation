module
public import SpechtRankSeparation.BoundaryLift
public import SpechtRankSeparation.BoundaryPartition
public import SpechtRankSeparation.Spectral

/-! Harmonic projections on a layer. We peel off the component furthest
from the kernel by applying the highest non-vanishing lowering power. -/
@[expose] public section
noncomputable section
open Finset
namespace SpechtRankSeparation.BoundaryWork
open Cube Bidir Pools
variable {m n r : ℕ}

abbrev Ladder (n m : ℕ) := ∀ d : ℕ, ↥(Harmonic n (m-d))

def stepVec (v : Ladder n m) (i : ℕ) := up^[i] (v i).val

theorem lowered (hn : 2*m ≤ n) (hr : r ≤ m) (x : Harmonic n (m-r)) :
    down^[r] (up^[r] x.val) = fall n (m-r) r r • x.val := by
  rw [fall_eq x (by omega) r le_rfl,Nat.sub_self,Function.iterate_zero_apply]

theorem resolve (hn : 2*m ≤ n) (hr : r ≤ m) (x : Input n)
    (hx : Hom m x) (hd : down^[r+1] x = 0) :
    ∃ v : Ladder n m, x = ∑ i ∈ range (r+1), stepVec v i := by
  induction r generalizing x with
  | zero =>
    exact ⟨fun i => if h : i = 0 then ⟨x, by subst i; exact ⟨hx,hd⟩⟩ else 0,
      by simp [stepVec]⟩
  | succ r ih =>
    let a := fall n (m-(r+1)) (r+1) (r+1)
    have ha : a ≠ 0 := fall_ne _ le_rfl (by omega)
    let y : Harmonic n (m-(r+1)) := ⟨down^[r+1] x, by
      refine ⟨fun s hs => Active.lower_support hx _ _ (by omega), ?_⟩
      rw [Function.iterate_succ_apply'] at hd
      exact hd⟩
    let z := a⁻¹ • y
    let f := up^[r+1] z.val
    have h₁ : Hom m (x-f) := by
      intro s hs
      rw [Pi.sub_apply,hx s hs,show f s = 0 from Active.raise_support z.property.1 _ _ (by omega),
        sub_zero]
    have h₂ : down^[r+1] (x-f) = 0 := by
      change (⇑(lower (α := Fin n)))^[r+1] (x-f) = 0
      rw [← Module.End.pow_apply]
      rw [map_sub,Module.End.pow_apply,Module.End.pow_apply]
      change down^[r+1] x - down^[r+1] (up^[r+1] z.val) = 0
      rw [lowered hn hr]
      change y.val - a • (a⁻¹ • y.val) = 0
      rw [smul_inv_smul₀ ha,sub_self]
    obtain ⟨v,hv⟩ := ih (by omega) (x-f) h₁ h₂
    let v' : Ladder n m := Function.update v (r+1) z
    refine ⟨v',?_⟩
    rw [sum_range_succ,show stepVec v' (r+1) = f by simp [stepVec,v',f],← sub_eq_iff_eq_add,hv]
    exact sum_congr rfl fun i hi => by
      simp only [stepVec,v',Function.update_of_ne (mem_range.mp hi).ne]

theorem ladder_unique (hn : 2*m ≤ n) (hr : r ≤ m) (v : Ladder n m)
    (hv : ∑ i ∈ range (r+1), stepVec v i = 0) :
    ∀ i ≤ r, v i = 0 := by
  induction r with
  | zero =>
    simp [stepVec] at hv
    intro i hi
    obtain rfl : i = 0 := by omega
    exact hv
  | succ r ih =>
    have h : ((lower (α:=Fin n))^(r+1)) (∑ i ∈ range (r+1), stepVec v i) = 0 := by
      rw [map_sum]
      apply sum_eq_zero
      intro i hi
      have := mem_range.mp hi
      rw [Module.End.pow_apply]
      change down^[r+1] (up^[i] (v i).val) = 0
      rw [show r+1 = r-i+(i+1) by omega,Function.iterate_add_apply,
        down_after_raise (v i) (by omega)]
      exact Function.iterate_fixed (f := down) (by funext s; simp [down]) (r-i)
    rw [sum_range_succ] at hv
    have h' := congrArg ((lower (α:=Fin n))^(r+1)) hv
    rw [map_add,h,zero_add,map_zero,Module.End.pow_apply] at h'
    change down^[r+1] (up^[r+1] (v (r+1)).val) = 0 at h'
    rw [lowered hn hr] at h'
    have hz : v (r+1) = 0 := Subtype.ext ((smul_eq_zero.mp h').resolve_left
      (fall_ne _ le_rfl (by omega)))
    have hs : stepVec v (r+1) = 0 := by
      unfold stepVec
      rw [hz]
      exact Function.iterate_fixed (f := up) (by funext s; simp [up]) (r+1)
    rw [hs,add_zero] at hv
    intro i hi
    rcases hi.eq_or_lt with rfl|hlt
    · exact hz
    exact ih (by omega) hv _ (by omega)

def project (hn : 2*m ≤ n) (x : Layer n m) : Ladder n m :=
  (resolve hn le_rfl x.val (layer_hom x) (full_down (layer_hom x))).choose

theorem project_eq (hn : 2*m ≤ n) (x : Layer n m) :
    x.val = ∑ d : Fin (m+1), stepVec (project hn x) d.val := by
  rw [Fin.sum_univ_eq_sum_range]
  exact (resolve hn le_rfl x.val (layer_hom x) (full_down (layer_hom x))).choose_spec

def component (n m i j k : ℕ)
    (x : Harmonic n (m-i)) (y : Harmonic n (m-j)) (z : Harmonic n (m-k)) :=
  part (up^[i] x.val) (up^[j] y.val) (up^[k] z.val)

theorem component_sum (m : ℕ) (x y z : Layer (3*m) m) :
    B m x y z = ∑ p : Fin (m+1) × Fin (m+1) × Fin (m+1),
      component (3*m) m p.1 p.2.1 p.2.2
        (project (by omega) x p.1) (project (by omega) y p.2.1) (project (by omega) z p.2.2) := by
  classical
  rw [B,project_eq (by omega) x,project_eq (by omega) y,project_eq (by omega) z]
  have h {I : Type} [Fintype I] (f : I → Input (3*m)) (a b : Input (3*m)) :
      part (∑ i, f i) a b = ∑ i, part (f i) a b := by
    simp only [part,Finset.sum_apply,sum_mul,ite_sum_zero]
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro s _
    conv_rhs => rw [sum_comm]
    apply sum_congr rfl
    intro d _
    rw [sum_comm]
  rw [h]
  simp only [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [part_cycle,h]
  apply sum_congr rfl
  intro j _
  rw [part_cycle,h]
  apply sum_congr rfl
  intro k _
  rw [part_cycle]
  rfl

theorem extract (φ : Point) (m : ℕ) (w : ℝ) (h : φ.AtLeast (B m) w) :
    ∃ i j k, i ≤ m ∧ j ≤ m ∧ k ≤ m ∧ φ.AtLeast (component (3*m) m i j k) (w/(m+1:ℝ)^3) := by
  obtain ⟨⟨i,j,k⟩,hp⟩ := h.some_le _ (component_sum m)
  refine ⟨i,j,k,by omega,by omega,by omega,?_⟩
  have hc : (Fintype.card (Fin (m+1) × Fin (m+1) × Fin (m+1)):ℝ) = (m+1:ℝ)^3 := by
    simp; ring
  rw [hc] at hp
  exact hp.restrict (fun x => project (by omega) x i) (fun y => project (by omega) y j)
    (fun z => project (by omega) z k) (fun _ _ _ => rfl)

end SpechtRankSeparation.BoundaryWork
