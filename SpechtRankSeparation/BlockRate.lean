module

public import SpechtRankSeparation.BlockLaw
public import SpechtRankSeparation.Num

/-! The finite block price and its limiting rate. -/
@[expose] public section
noncomputable section
open Real Filter Topology

namespace SpechtRankSeparation.Active

def price (b l r : ℕ) :=
  9/4 * (2*l * log ((2*l).choose l) + 4*l * log (D b l r))

def BlockCredit (e : Entry) (V : ℝ) : Prop :=
  ∀ b l r : ℕ, 3 ≤ b → 1 ≤ l → l ≤ r → 2*r ≤ l*b-b → 0 < D b l r → 4*l*r ≤ e.J →
    e.Credit V (12*b*l^2 + 6*r + 6*(e.J-4*l*r)) (price b l r)

theorem room {μ : ℝ} {b : ℕ} (hm : 1 ≤ μ) (hm' : 2*μ < b) :
    ∀ᶠ l in atTop, 2*R μ l ≤ l*b-b := by
  have hh := ((R_ratio hm).const_mul 2).add (natCast_grows.const_div_atTop b)
  filter_upwards [eventually_ge_atTop 1,
    hh.eventually (gt_mem_nhds (show 2*μ + 0 < b by linarith))] with l hl hh'
  have hp : 0 < (l:ℝ) := by positivity
  field_simp at hh'
  have h : 2*R μ l + b < l*b := by
    exact_mod_cast show 2*(R μ l:ℝ) + b < l*b by linarith
  omega

theorem price_ratio {b : ℕ} {μ F : ℝ}
    (hD : Tendsto (fun l : ℕ => log (D b l (R μ l)) / l) atTop (𝓝 F)) :
    Tendsto (fun l : ℕ => price b l (R μ l) / (l:ℝ)^2)
      atTop (𝓝 (9*(log 2 + F))) := by
  have h := ((central_binomial.const_mul 2).add (hD.const_mul 4)).const_mul (9/4)
  rw [show 9 * (log 2 + F) = 9/4 * (2*(2*log 2) + 4*F) by ring]
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with l hl
  have hp : 0 < (l:ℝ) := by positivity
  unfold price
  field_simp

theorem block_family {Q : ℕ → ℕ → ℝ → Prop} (hlaw : LatticeLocalLimit)
    (h : ∀ b l r j : ℕ, 3 ≤ b → 1 ≤ l → l ≤ r → 2*r ≤ l*b-b → 0 < D b l r → 4*l*r ≤ j →
      Q (12*b*l^2 + 6*r + 6*(j-4*l*r)) j (price b l r))
    {γ x : ℝ} {b : ℕ} (hb : 3 ≤ b)
    (hg : 0 < γ) (hg' : γ < 1/3) (hm : 1 < 3*γ*b/2) (hx : Num.tilt b γ x) :
    Family Q γ (Num.rate b γ x) := by
  let μ := 3*γ*b/2
  have hb' : 0 < b := by omega
  have hbp : (0:ℝ) < b := by positivity
  have hm' : 2*μ < b := by unfold μ; nlinarith
  have hmp : 0 < μ := by unfold μ; positivity
  have hx' : x < 1 := by
    apply lt_of_le_of_ne hx.2.1
    rintro rfl
    linarith [Num.tilt_mean hb' hx, Num.end_lt hb hg'.le]
  obtain ⟨hD,hd⟩ := difference_limit hlaw hb hx.1 hx' (Num.poly_pos hb' hx.1) hm.le hx.2.2
  choose l hr using round_exists hm.le
  obtain ⟨hl,hj⟩ := round_limits hm.le hr
  refine ⟨fun j => padded b μ (l j) j, fun j => price b (l j) (R μ (l j)), ?_, ?_, ?_⟩
  · rw [show 2/γ = 12*b/(4*μ) by unfold μ; field_simp; ring]
    exact padded_ratio b hm.le hr
  · have hq := ((price_ratio hd).comp hl).div hj (by positivity)
    rw [Num.rate, ite_eq_right hb'.ne']
    rw [show 2/γ * (3/(4*(b:ℝ)) * (log 2 + log ((1+x)^b-1) - 3*γ*b/2*log x)) =
        9 * (log 2 + (log ((1+x)^b-1) - 3*γ*b/2*log x)) / (4*(3*γ*b/2)) by
      field_simp; ring]
    apply hq.congr'
    filter_upwards [hl.eventually (eventually_ge_atTop 1)] with j hlj
    have hlp : 0 < (l j:ℝ) := by positivity
    simp only [Function.comp_def, Pi.div_apply]
    field_simp
    rfl
  · filter_upwards [hl.eventually (eventually_ge_atTop 1), hl.eventually hD,
      hl.eventually (room hm.le hm')] with j hlj hD' hroom
    exact h b (l j) (R μ (l j)) j hb hlj (R_ge hm.le _) hroom hD' (hr j).1

theorem block_plan {V : Entry → ℝ} (hlaw : LatticeLocalLimit)
    (h : ∀ e, BlockCredit e (V e)) {γ x : ℝ} {b : ℕ} (hb : 3 ≤ b)
    (hg : 0 < γ) (hg' : γ < 1/3) (hm : 1 < 3*γ*b/2) (hx : Num.tilt b γ x) :
    Plan V γ (Num.rate b γ x) := by
  unfold Plan
  refine block_family hlaw ?_ hb hg hg' hm hx
  intro b l r j hb hl hlr hbr hd hj e he
  subst j
  exact h e b l r hb hl hlr hbr hd hj

theorem local_plan {V : Entry → ℝ} (hlaw : LatticeLocalLimit)
    (hp : ∀ e, PairCredit e (V e)) (hb : ∀ e, BlockCredit e (V e))
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1/3) :
    ∃ g : ℝ → ℝ, Num.target a < g a ∧ ContinuousAt g a ∧
      ∀ᶠ γ in 𝓝 a, 0 < γ → γ < 1/3 → Plan V γ (g γ) := by
  obtain ⟨b,g,hb',hg,hgc,hγ⟩ := Num.certified ha ha'
  refine ⟨g,hg,hgc,?_⟩
  rcases hb' with ⟨rfl,ha₀⟩ | ⟨hb',hm⟩
  · filter_upwards [hγ, gt_mem_nhds (show a < 1/9 by linarith)] with γ hγ' hlim hpos _
    obtain ⟨x,_,he⟩ := hγ'
    rw [he,Num.rate,ite_eq_left rfl]
    exact pair_plan hp hpos hlim
  · have hc : ContinuousAt (fun γ : ℝ => 3*γ*b/2) a := by fun_prop
    filter_upwards [hγ, hc.eventually (lt_mem_nhds hm)] with γ hγ' hm' hpos hlim
    obtain ⟨x,hx,he⟩ := hγ'
    rw [he]
    exact block_plan hlaw hb hb' hpos hlim hm' (hx.resolve_left (by omega))

end SpechtRankSeparation.Active
