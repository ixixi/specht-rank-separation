module
public import SpechtRankSeparation.StrongLayout
public import SpechtRankSeparation.StrongNum
/-! A common integer allocation for all block sizes. K = 2s-2 middle layers
give exactly J₀ = 4sr, so the usual rounding lemma applies unchanged. -/
@[expose] public section
noncomputable section
open Real Filter Topology
namespace SpechtRankSeparation.Strong
open Active

def A (b : ℕ) (γ : ℝ) := 75*γ*b
def mu (b : ℕ) (γ : ℝ) := 3*(γ / κ b)*b/2
def alloc (b : ℕ) (γ : ℝ) (s j : ℕ) :=
  3*((2*s-2)*(100*s*b)+8*R (A b γ) s) + 6*(j-J (A b γ) s)
def wage (b : ℕ) (γ : ℝ) (s : ℕ) :=
  ((2*s-2:ℕ):ℝ)*(225*s*offset b - loss s +
    9/2*log (blockCount b (c b*s) (R (A b γ) s))) - log 125

lemma cpos (b : ℕ) : 1 ≤ c b := by unfold c; split <;> omega

lemma mu_eq (b : ℕ) (γ : ℝ) : mu b γ * c b = A b γ := by
  have h : 0 < c b := cpos b
  unfold mu A κ
  push_cast
  field_simp
  ring

lemma A_ge {b : ℕ} {γ : ℝ} (h : 1 < 3*γ*b/2) : 1 ≤ A b γ := by unfold A; linarith

lemma R_eq (b s : ℕ) (γ : ℝ) : R (A b γ) s = R (mu b γ) (c b*s) := by
  unfold R
  rw [Nat.cast_mul,← mul_assoc,mu_eq]

lemma mu_lt {b : ℕ} (hb : 3 ≤ b) {γ : ℝ} (hg : γ ≤ 1/3) : mu b γ < b := by
  have hp : 0 < (b:ℝ) := by positivity
  have hk := κ_pos b
  have h : γ / κ b < 2/3 := by rw [div_lt_iff₀ hk]; linarith [(κ_range b).1]
  unfold mu
  nlinarith

lemma feasible {b s : ℕ} {γ : ℝ} (hg : γ ≤ 1/3) :
    4*R (A b γ) s ≤ 100*s*b := by
  have hh : A b γ*s ≤ ((25*s*b:ℕ):ℝ) := by
    push_cast
    unfold A
    nlinarith only [mul_le_mul_of_nonneg_right hg (show 0 ≤ (s:ℝ)*b by positivity)]
  have h : R (A b γ) s ≤ 25*s*b := Nat.floor_le_of_le hh
  rw [show 100*s*b = 4*(25*s*b) by ring]
  omega

lemma exact_end (b s j : ℕ) (hs : 1 ≤ s) (hj : J (A b (1/3)) s ≤ j) :
    alloc b (1/3) s j = 6*j := by
  have hr : R (A b (1/3)) s = 25*s*b := by
    unfold R
    rw [show A b (1/3)*s = ((25*s*b:ℕ):ℝ) by unfold A; push_cast; ring,Nat.floor_natCast]
  unfold alloc
  rw [Nat.mul_sub_left_distrib, Nat.sub_mul,hr]
  unfold J at *
  rw [hr] at hj ⊢
  have h₁ : 2*(100*s*b) ≤ 2*s*(100*s*b) :=
    Nat.mul_le_mul_right _ (by omega)
  have h₂ : 6*(4*s*(25*s*b)) + 3*(2*(100*s*b)) =
      3*(2*s*(100*s*b)+8*(25*s*b)) := by ring
  omega

lemma alloc_limit {b : ℕ} {γ : ℝ} (hm : 1 < 3*γ*b/2) {s : ℕ → ℕ}
    (h : ∀ j, J (A b γ) (s j) ≤ j ∧ j < J (A b γ) (s j+1)) :
    Tendsto (fun j => (alloc b γ (s j) j:ℝ)/j) atTop (𝓝 (2/γ)) := by
  obtain ⟨hs,hj⟩ := round_limits (A_ge hm) h
  have hp : 0 < A b γ := by linarith [A_ge hm]
  have hr := ((R_ratio (A_ge hm)).div_atTop natCast_grows).comp hs
  have hk := ((natCast_grows.const_div_atTop 2).const_sub 2).comp hs
  have ht := (((hk.mul_const (100*(b:ℝ))).add (hr.const_mul 8)).const_mul 3).add
    ((hj.sub ((J_ratio (A_ge hm)).comp hs)).const_mul 6)
  have hlim := ht.div hj (by positivity)
  simp only [mul_zero, sub_self, add_zero,sub_zero] at hlim
  have hb : (b:ℝ) ≠ 0 := by intro hz; rw [hz] at hm; linarith
  rw [show 2/γ = 3*(2*(100*b))/(4*A b γ) by unfold A; field_simp; ring]
  apply hlim.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with j hsj
  have hlp : 0 < (s j:ℝ) := by positivity
  simp only [Function.comp_def, Pi.div_apply, alloc, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_sub (h j).1,Nat.cast_sub (show 2 ≤ 2*s j by omega)]
  field_simp

lemma wage_limit {b : ℕ} {γ : ℝ} (hb : 3 ≤ b) (hg : 0 < γ) (hg' : γ ≤ 1/3)
    (hm : 1 < 3*γ*b/2) {s : ℕ → ℕ}
    (h : ∀ j, J (A b γ) (s j) ≤ j ∧ j < J (A b γ) (s j+1)) :
    Tendsto (fun j => wage b γ (s j)/j) atTop (𝓝 (2/γ * curve b γ)) := by
  obtain ⟨hs,hj⟩ := round_limits (A_ge hm) h
  have hp : 0 < A b γ := by linarith [A_ge hm]
  have hc : 0 < c b := cpos b
  have ht : Tendsto (fun j => c b*s j) atTop atTop :=
    tendsto_atTop_mono (fun j => Nat.le_mul_of_pos_left _ hc) hs
  have hd := ((count_limit hb (middle_lt hm hg) (end_lt hb hg') (mu_lt hb hg')).comp ht).mul_const
    (9/2*(c b:ℝ))
  have hk := ((natCast_grows.const_div_atTop 2).const_sub 2).comp hs
  have hw := (hk.mul (((loss_limit.comp hs).const_sub (225*offset b)).add hd)).sub
    (((natCast_grows.const_div_atTop (log 125)).div_atTop natCast_grows).comp hs)
  have hh := hw.div hj (by positivity)
  simp only [sub_zero] at hh
  have hb' : b ≠ 0 := by omega
  have he : 2/γ * curve b γ =
      2*(225*offset b + cost b (mu b γ) (Num.saddle b (mu b γ)) * (9/2*c b)) / (4*A b γ) := by
    unfold curve rate
    rw [ite_eq_right hb']
    change 2/γ*(3/(4*(b:ℝ))*(offset b + (κ b:ℝ)*cost b (mu b γ) (Num.saddle b (mu b γ)))) = _
    unfold A κ
    push_cast
    field_simp
    ring
  rw [he]
  apply hh.congr'
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with j hsj
  have hlp : 0 < (s j:ℝ) := by positivity
  simp only [Function.comp_def, Pi.div_apply, wage, Nat.cast_mul,
    Nat.cast_ofNat,Nat.cast_sub (show 2 ≤ 2*s j by omega),R_eq,mu]
  field_simp

def Scheme (γ L : ℝ) := Family (fun m j w => Supply m j w ∧ (γ = 1/3 → m = 6*j)) γ L

theorem block_scheme (hL : Rich) {b : ℕ} {γ : ℝ} (hb : 3 ≤ b) (hg : 0 < γ)
    (hg' : γ ≤ 1/3) (hm : 1 < 3*γ*b/2) : Scheme γ (curve b γ) := by
  choose s h using round_exists (A_ge hm)
  refine ⟨fun j => alloc b γ (s j) j, fun j => wage b γ (s j),alloc_limit hm h,
    wage_limit hb hg hg' hm h,?_⟩
  have hs := (round_limits (A_ge hm) h).1
  filter_upwards [hs.eventually (eventually_ge_atTop 1)] with j hsj
  constructor
  · obtain ⟨P,Q,hp,hq,ht,hpq⟩ := label_price hL b (s j) hsj
    have hd : 0 < blockCount b (c b*s j) (R (A b γ) (s j)) := by
      rw [R_eq]
      have hu : R (mu b γ) (c b*s j) ≤ c b*s j*b := by
        apply Nat.floor_le_of_le
        push_cast
        rw [mul_comm (mu b γ)]
        exact mul_le_mul_of_nonneg_left (mu_lt hb hg').le (by positivity)
      exact_mod_cast count_pos (by omega : 1 ≤ b) (R_ge (middle_lt hm hg).le _) hu
    have hh := assigned_price (K:=2*s j-2) (feasible hg') ht hp hq hd
    rw [show 2*(R (A b γ) (s j)*(2*s j-2+2)) = J (A b γ) (s j) by
      rw [Nat.sub_add_cancel (show 2 ≤ 2*s j by omega),J];ring] at hh
    apply (hh.pad (h j).1).weaken
    unfold wage
    refine sub_le_sub (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)) le_rfl
    linarith
  rintro rfl
  exact exact_end b (s j) j hsj (h j).1

end SpechtRankSeparation.Strong
