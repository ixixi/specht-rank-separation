module
public import SpechtRankSeparation.BoundaryComponent
public import SpechtRankSeparation.BoundaryK
public import SpechtRankSeparation.BoundaryRank

/-! Each raising contributes the number of free locations. -/
@[expose] public section
noncomputable section
open Finset Real
namespace SpechtRankSeparation.BoundaryWork
open Cube Bidir Pools
variable {n u v w i j k : ℕ}

open scoped Classical in
theorem free_count (a b c : Finset (Fin n)) (z : ℂ) :
    down (fun s => if separate s b c then z else 0) a =
      if separate a b c then (↑(n-(a.card+b.card+c.card)):ℂ) * z else 0 := by
  have he (p : Fin n) : separate (insert p a) b c ↔ separate a b c ∧ p ∉ b ∧ p ∉ c := by
    simp [separate,disjoint_union_left,disjoint_insert_left,and_assoc,and_left_comm,and_comm]
  simp only [down,he]
  by_cases h : separate a b c
  · simp only [h,true_and,↓reduceIte,← sum_filter]
    rw [show aᶜ.filter (fun p => p ∉ b ∧ p ∉ c) = (a ∪ b ∪ c)ᶜ by
      ext; simp,sum_const,card_compl,Fintype.card_fin,sep_size.mp h,nsmul_eq_mul]
  · simp [h]

theorem part_up {x y z : Input n} (hx : Hom u x) (hy : Hom v y) (hz : Hom w z) :
    part (up x) y z = (↑(n-(u+v+w)):ℂ) * part x y z := by
  classical
  rw [part_cycle,part_cycle x y z]
  simp only [part,mul_sum]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  by_cases hb : y b = 0
  · simp [hb]
  by_cases hc : z c = 0
  · simp [hc]
  let f := fun s => if separate s b c then y b * z c else 0
  have he (a : Finset (Fin n)) : separate b c a ↔ separate a b c := by
    simp [separate,disjoint_union_left,disjoint_comm (a := b) (b := a),
      disjoint_comm (a := c) (b := a),and_comm,and_left_comm]
  simp only [he]
  calc
    _ = ∑ a, f a * up x a := by simp only [f,ite_mul,zero_mul]
    _ = _ := by
      rw [← adjoint]
      apply sum_congr rfl
      intro a _
      unfold f
      rw [free_count]
      by_cases ha : x a = 0
      · simp [ha]
      rw [hx.exact ha,hy.exact hb,hz.exact hc]
      split <;> ring

theorem raises_aux (x : Harmonic n u) (y : Harmonic n v) (z : Harmonic n w)
    (h : u+v+w+(i+j+k) ≤ n) :
    part (up^[i] x.val) (up^[j] y.val) (up^[k] z.val) =
      ((n-(u+v+w)).descFactorial (i+j+k):ℂ) * Q n u v w x y z := by
  have hx (d : ℕ) : Hom (u+d) (up^[d] x.val) := Active.raise_support x.property.1 d
  have hy (d : ℕ) : Hom (v+d) (up^[d] y.val) := Active.raise_support y.property.1 d
  have hz (d : ℕ) : Hom (w+d) (up^[d] z.val) := Active.raise_support z.property.1 d
  induction i generalizing j k with
  | succ i ih =>
    rw [Function.iterate_succ_apply',part_up (hx i) (hy j) (hz k),ih (by omega),
      show n-(u+i+(v+j)+(w+k)) = n-(u+v+w)-(i+j+k) by omega,show i+1+j+k=i+j+k+1 by omega,
      Nat.descFactorial_succ,Nat.cast_mul,mul_assoc]
  | zero =>
    induction j generalizing k with
    | succ j ih =>
      rw [part_cycle,Function.iterate_succ_apply',part_up (hy j) (hz k) (hx 0),part_cycle,
        part_cycle (up^[k] z.val),ih (by omega),
        show n-(v+j+(w+k)+(u+0))=n-(u+v+w)-(0+j+k) by omega,show 0+(j+1)+k=0+j+k+1 by omega,
        Nat.descFactorial_succ,Nat.cast_mul,mul_assoc]
    | zero =>
      induction k with
      | zero => simp [Q]
      | succ k ih =>
        rw [part_cycle,part_cycle (up^[0] y.val),Function.iterate_succ_apply',
          part_up (hz k) (hx 0) (hy 0),part_cycle,ih (by omega),
          show n-(w+k+(u+0)+(v+0))=n-(u+v+w)-(0+0+k) by omega,show 0+0+(k+1)=0+0+k+1 by omega,
          Nat.descFactorial_succ,Nat.cast_mul,mul_assoc]

theorem component_parameter {m : ℕ} (hm : 1 ≤ m)
    (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) :
    m-i+(m-j)+(m-k) = 3*m-(i+j+k) ∧
    (↑(m-i+(m-j)+(m-k)):ℝ)/(2*(3*m:ℝ)) = 1/2 - (↑(i+j+k):ℝ)/(6*m) := by
  refine ⟨by omega,?_⟩
  rw [show m-i+(m-j)+(m-k) = 3*m-(i+j+k) by omega,Nat.cast_sub (by omega)]
  have hp : 0 < (m:ℝ) := by exact_mod_cast hm
  push_cast
  field_simp
  ring

theorem component_price (φ : Point) {m : ℕ} (hi : i ≤ m) (hj : j ≤ m) (hk : k ≤ m) :
    φ.AtMost (component (3*m) m i j k)
      (exp (3*m*log 2 - (↑(i+j+k):ℝ)^2/(6*m))) := by
  have h : φ.AtMost (fun x y z => ((i+j+k).factorial:ℂ)*Q (3*m) (m-i) (m-j) (m-k) x y z)
      (exp (↑(3*m:ℕ)*log 2 - (↑(i+j+k):ℝ)^2/(2*↑(3*m:ℕ)))) := Point.AtMost.smul (Q_deficit φ (n:=3*m) (u:=m-i) (v:=m-j) (w:=m-k)
    (d:=i+j+k) (by omega)) ((i+j+k).factorial:ℂ)
  have he : component (3*m) m i j k =
      fun x y z => ((i+j+k).factorial:ℂ)*Q (3*m) (m-i) (m-j) (m-k) x y z := by
    funext x y z
    rw [component,raises_aux x y z (by omega),show 3*m-(m-i+(m-j)+(m-k))=i+j+k by omega,
      Nat.descFactorial_self]
  rw [he,show 6*(m:ℝ)=2*↑(3*m:ℕ) by push_cast; ring,show 3*(m:ℝ)=↑(3*m:ℕ) by push_cast; rfl]
  exact @h

/-- Equation (6) on full, unsigned ordered partitions. -/
def Liu (φ : Point) : Prop :=
  ∀ m : ℕ, 1 ≤ m → φ.AtLeast (B m) (exp (3*m*log 2 - 6*log (m+1)))

theorem liu_price {φ : Point} {m : ℕ}
    (h : φ.AtLeast (B m) (exp (3*((m:ℝ)*log 2 - log ((m+2).choose 2))))) :
    φ.AtLeast (B m) (exp (3*m*log 2 - 6*log (m+1))) := by
  have hc : (m+2).choose 2 ≤ (m+1)^2 := by
    rw [Nat.choose_two_right]
    rw [Nat.div_le_iff_le_mul_add_pred (by decide : 0 < 2)]
    rw [show m+2-1=m+1 by omega]
    nlinarith
  have hp : 0 < ((m+2).choose 2:ℝ) := by exact_mod_cast Nat.choose_pos (by omega : 2 ≤ m+2)
  have hh := log_le_log hp (show ((m+2).choose 2:ℝ) ≤ (m+1:ℝ)^2 by exact_mod_cast hc)
  rw [log_pow] at hh
  apply h.mono
  rw [exp_le_exp]
  push_cast at hh
  linarith

theorem large_component {φ : Point} (h : Liu φ) (m : ℕ) (hm : 1 ≤ m) :
    ∃ i j k, i ≤ m ∧ j ≤ m ∧ k ≤ m ∧
      (↑(i+j+k):ℝ)^2 ≤ 54*m*log (m+1) ∧
      φ.AtLeast (component (3*m) m i j k) (exp (3*m*log 2 - 9*log (m+1))) := by
  obtain ⟨i,j,k,hi,hj,hk,hc⟩ := extract φ m _ (h m hm)
  have he : 3*(m:ℝ)*log 2 - 9*log (m+1) =
      3*m*log 2 - 6*log (m+1) - log ((m+1:ℝ)^3) := by rw [log_pow]; push_cast; ring
  have hl : φ.AtLeast (component (3*m) m i j k) (exp (3*m*log 2 - 9*log (m+1))) := by
    rw [he,exp_sub,exp_log (by positivity)]
    exact hc
  refine ⟨i,j,k,hi,hj,hk,?_,hl⟩
  exact cost_sq (by exact_mod_cast hm) le_rfl
    (exp_le_exp.mp (hl.le (component_price φ hi hj hk)))

end SpechtRankSeparation.BoundaryWork
