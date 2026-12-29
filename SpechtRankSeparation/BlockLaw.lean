module

public import SpechtRankSeparation.BlockPlan

/-! A lattice local limit theorem in generating function form, and its application
to the difference of two counts of block-hitting subsets. -/
@[expose] public section
noncomputable section
open Real Finset Filter Topology

namespace SpechtRankSeparation
namespace Active

/-- The two central probabilities share one positive leading constant.
A probability generating function with adjacent atoms has span one.
The upper support bound is b. The derivative at one is the mean. -/
def LatticeLocalLimit : Prop :=
  ∀ (b : ℕ) (p : ℕ → ℕ → ℝ) (G : ℝ → ℝ) (μ : ℝ),
    (∀ n k, 0 ≤ p n k) → (∀ n k, n*b < k → p n k = 0) →
    (∀ n y, (∑ k ∈ range (n*b+1), p n k * y^k) = G y ^ n) →
    G 1 = 1 → HasDerivAt G μ 1 → (∃ k, 0 < p 1 k ∧ 0 < p 1 (k+1)) →
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun n : ℕ => √(n:ℝ) * p n ⌊μ*n⌋₊) atTop (𝓝 c) ∧
      Tendsto (fun n : ℕ => √(n:ℝ) * p n (⌊μ*n⌋₊-1)) atTop (𝓝 c)

def positiveSets (b : ℕ) := (univ : Finset (Fin b)).powerset.erase ∅

variable {b l : ℕ}

theorem sum_positive (b : ℕ) (x : ℝ) :
    ∑ s ∈ positiveSets b, x^s.card = (1+x)^b-1 := by
  have h := sum_erase_add _ (fun s : Finset (Fin b) => x^s.card) (empty_mem_powerset univ)
  have h' := sum_pow_mul_eq_add_pow x 1 (univ : Finset (Fin b))
  simp only [card_univ, Fintype.card_fin, one_pow, mul_one, add_comm x 1] at h'
  simp only [card_empty, pow_zero, h'] at h
  exact eq_sub_iff_add_eq.mpr h

def split (s : Finset (Fin l × Fin b)) (i : Fin l) := univ.filter fun j => (i,j) ∈ s
def join (f : Fin l → Finset (Fin b)) := univ.filter fun p : Fin l × Fin b => p.2 ∈ f p.1

theorem count_split (s : Finset (Fin l × Fin b)) :
    ∑ i, (split s i).card = s.card := by
  have h := sum_fiberwise_of_maps_to (s := s) (t := univ) (g := Prod.fst)
    (fun _ _ => mem_univ _) (fun _ => (1:ℕ))
  simp only [sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  refine sum_congr rfl fun i _ => card_bij (fun j _ => (i,j)) ?_ ?_ ?_
  · simp [split]
  · simp
  · rintro ⟨u,v⟩ hv
    simp only [mem_filter] at hv
    exact ⟨v, by simp [split,← hv.2,hv.1], by simp [hv.2]⟩

theorem block_power (b l : ℕ) (x : ℝ) :
    ∑ r ∈ range (l*b+1), (blockCount b l r : ℝ) * x^r = ((1+x)^b-1)^l := by
  classical
  have hs : ∑ i ∈ (univ : Finset (Fin l × Fin b)).powerset with Hits i, x^i.card =
      ∑ r ∈ range (l*b+1), (blockCount b l r : ℝ) * x^r := by
    rw [sum_filter, sum_powerset]
    simp only [card_univ, Fintype.card_prod, Fintype.card_fin]
    refine sum_congr rfl fun r _ => ?_
    rw [← sum_filter]
    have h : ∀ s ∈ ((univ : Finset (Fin l × Fin b)).powersetCard r).filter Hits,
          x^s.card = x^r := fun _ h => by rw [(mem_powersetCard.mp (mem_filter.mp h).1).2]
    rw [sum_congr rfl h, sum_const, nsmul_eq_mul]
    rfl
  have hp := prod_univ_sum (fun _ : Fin l => positiveSets b)
    (fun _ : Fin l => fun s : Finset (Fin b) => x^s.card)
  simp only [sum_positive, prod_const, card_univ, Fintype.card_fin, prod_pow_eq_pow_sum] at hp
  rw [← hs, hp]
  refine sum_nbij' split join ?_ ?_ ?_ ?_ ?_
  · intro s hs
    apply Fintype.mem_piFinset.mpr
    intro i
    obtain ⟨j,hj⟩ := (mem_filter.mp hs).2 i
    exact mem_erase.mpr ⟨nonempty_iff_ne_empty.mp ⟨j, by simp [split,hj]⟩,
      mem_powerset.mpr (subset_univ _)⟩
  · intro f hf
    refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), fun i => ?_⟩
    obtain ⟨j,hj⟩ := nonempty_iff_ne_empty.mpr (mem_erase.mp (Fintype.mem_piFinset.mp hf i)).1
    exact ⟨j, by simp [join,hj]⟩
  · intro s _
    ext p
    simp [split,join]
  · intro f _
    funext i
    ext j
    simp [split,join]
  · intro s _
    rw [count_split]

def prob (b : ℕ) (x : ℝ) (l r : ℕ) : ℝ :=
  (blockCount b l r : ℝ) * x^r / ((1+x)^b-1)^l

def pgf (b : ℕ) (x y : ℝ) := ((1+x*y)^b-1) / ((1+x)^b-1)

theorem prob_power (b l : ℕ) (x y : ℝ) :
    ∑ k ∈ range (l*b+1), prob b x l k * y^k = pgf b x y ^ l := by
  rw [pgf, div_pow, ← block_power, sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [prob, mul_pow]
  ring

theorem over_support (b l k : ℕ) (x : ℝ) (h : l*b < k) : prob b x l k = 0 := by
  classical
  have hh : blockCount b l k = 0 := by
    unfold blockCount
    rw [card_eq_zero]
    ext s
    simp only [mem_filter, mem_powersetCard, notMem_empty, iff_false]
    have h' := card_le_univ s
    simp only [Fintype.card_prod, Fintype.card_fin] at h'
    omega
  simp [prob, hh]

theorem adjacent (hb : 3 ≤ b) {x : ℝ} (hx : 0 < x) (hp : 0 < (1+x)^b-1) :
    0 < prob b x 1 1 ∧ 0 < prob b x 1 2 := by
  classical
  let i : Fin b := ⟨0, by omega⟩
  let j : Fin b := ⟨1, by omega⟩
  have hne : i ≠ j := by simp [i,j]
  have h₁ : 0 < blockCount b 1 1 := by
    apply card_pos.mpr
    exact ⟨{(0,i)}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp⟩,
      fun u => ⟨i, by simp [Subsingleton.elim u 0]⟩⟩⟩
  have h₂ : 0 < blockCount b 1 2 := by
    apply card_pos.mpr
    exact ⟨{(0,i),(0,j)}, mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [hne]⟩,
      fun u => ⟨i, by simp [Subsingleton.elim u 0]⟩⟩⟩
  unfold prob
  constructor <;> positivity

theorem local_limits (h : LatticeLocalLimit) (hb : 3 ≤ b) {x μ : ℝ}
    (hx : 0 < x) (hp : 0 < (1+x)^b-1)
    (hm : b*x*(1+x)^(b-1) = μ*((1+x)^b-1)) :
    ∃ c : ℝ, 0 < c ∧
      Tendsto (fun l : ℕ => √(l:ℝ) * prob b x l (R μ l)) atTop (𝓝 c) ∧
      Tendsto (fun l : ℕ => √(l:ℝ) * prob b x l (R μ l-1)) atTop (𝓝 c) := by
  apply h b (prob b x) (pgf b x) μ
  · intro n k
    unfold prob
    positivity
  · exact fun n k => over_support b n k x
  · exact fun n y => prob_power b n x y
  · simp [pgf,div_self hp.ne']
  · have hd := (((((hasDerivAt_id' (1:ℝ)).const_mul x).const_add 1).pow b).sub_const 1).div_const
        ((1+x)^b-1)
    convert hd using 1
    · rfl
    simp only [mul_one]
    rw [eq_div_iff hp.ne', ← hm]
    ring
  · exact ⟨1, adjacent hb hx hp⟩

def scaledDifference (b : ℕ) (x μ : ℝ) (l : ℕ) :=
  √(l:ℝ) * prob b x l (R μ l) - x * (√(l:ℝ) * prob b x l (R μ l-1))

theorem difference_eq {x μ : ℝ} (hx : 0 < x) (hp : 0 < (1+x)^b-1)
    (hm : 1 ≤ μ) (hl : 1 ≤ l) (hd : 0 < scaledDifference b x μ l) :
    0 < D b l (R μ l) ∧
    log (scaledDifference b x μ l) = log l / 2 + log (D b l (R μ l)) +
        R μ l * log x - l * log ((1+x)^b-1) := by
  have hlp : 0 < (l:ℝ) := by positivity
  have he : scaledDifference b x μ l =
      √(l:ℝ) * ((blockCount b l (R μ l):ℝ) - blockCount b l (R μ l-1)) *
        x^(R μ l) / ((1+x)^b-1)^l := by
    have hh : x^(R μ l-1)*x = x^(R μ l) := by
      rw [← pow_succ, Nat.sub_add_cancel (hl.trans (R_ge hm l))]
    unfold scaledDifference prob
    rw [← hh]
    ring
  have h' : (blockCount b l (R μ l-1):ℝ) < blockCount b l (R μ l) := by
    by_contra! he'
    rw [he] at hd
    exact (not_le_of_gt hd) (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
        (by positivity) (sub_nonpos.mpr he')) (by positivity)) (by positivity))
  have hnat : blockCount b l (R μ l-1) < blockCount b l (R μ l) := by exact_mod_cast h'
  have hD : 0 < D b l (R μ l) := Nat.sub_pos_of_lt hnat
  have hD' : (D b l (R μ l):ℝ) = (blockCount b l (R μ l):ℝ) - blockCount b l (R μ l-1) :=
    Nat.cast_sub hnat.le
  refine ⟨hD,?_⟩
  rw [he, ← hD', log_div (by positivity) (by positivity), log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_sqrt hlp.le, log_pow, log_pow]

theorem difference_limit (h : LatticeLocalLimit) (hb : 3 ≤ b) {x μ : ℝ}
    (hx : 0 < x) (hx' : x < 1) (hp : 0 < (1+x)^b-1)
    (hm : 1 ≤ μ) (he : b*x*(1+x)^(b-1) = μ*((1+x)^b-1)) :
    (∀ᶠ l in atTop, 0 < D b l (R μ l)) ∧
    Tendsto (fun l : ℕ => log (D b l (R μ l)) / l) atTop (𝓝 (log ((1+x)^b-1) - μ*log x)) := by
  obtain ⟨c,hc,h₁,h₂⟩ := local_limits h hb hx hp he
  have ht : Tendsto (scaledDifference b x μ) atTop (𝓝 (c - x*c)) := h₁.sub (h₂.const_mul x)
  have hpos : 0 < c-x*c := by nlinarith
  have hev := ht.eventually (lt_mem_nhds hpos)
  constructor
  · filter_upwards [eventually_ge_atTop 1, hev] with l hl hd using (difference_eq hx hp hm hl hd).1
  · have hh := ((((ht.log hpos.ne').div_atTop natCast_grows).sub (log_nat_small.div_const 2)).add
        (tendsto_const_nhds (x := log ((1+x)^b-1)))).sub ((R_ratio hm).mul_const (log x))
    simp only [zero_div, sub_zero, zero_add] at hh
    apply hh.congr'
    filter_upwards [eventually_ge_atTop 1, hev] with l hl hd
    have hlp : 0 < (l:ℝ) := by positivity
    rw [(difference_eq hx hp hm hl hd).2]
    field_simp
    ring

end Active
end SpechtRankSeparation
