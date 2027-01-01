module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0083

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeMeanBudget

/-! # Uniform load bounds of the public mean-increment labeling -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.MeanChoice

open Finset Balancing
open scoped BigOperators

variable {C E A : Type*} [Fintype C] [DecidableEq C] [Fintype E] [Fintype A] {z : ℕ}

private def cableInc (src dst : E → C) (c : C) : ℕ := (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card

private def dataInc (recv : A → C) (c : C) : ℕ := (univ.filter fun a => c = recv a).card

private theorem cable_total (src dst : E → C) (hne : ∀ e, src e ≠ dst e) :
    ∑ c, cableInc src dst c = 2*Fintype.card E := by
  simp only [cableInc,card_filter]
  rw [sum_comm]
  have each (e : E) : (∑ c : C, if c ∈ ({src e,dst e} : Finset C) then 1 else 0 : ℕ) = 2 := by
    rw [Fintype.sum_ite_mem, Finset.sum_const, Finset.card_pair (hne e)]
    rfl
  simp only [each, sum_const, card_univ, smul_eq_mul]; omega

private theorem data_total (recv : A → C) : ∑ c, dataInc recv c = Fintype.card A := by
  simp only [dataInc,card_filter]
  rw [sum_comm]; simp

omit [DecidableEq C] in
private theorem charge_le (inc : C → ℕ) (M : ℕ) (h : ∀ c, inc c ≤ M) :
    (∑ c, (inc c : ℝ)^2) ≤ (M : ℝ)*(∑ c, inc c : ℕ) := by
  rw [Nat.cast_sum,mul_sum]
  apply sum_le_sum; intro c _
  rw [sq]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast h c) (Nat.cast_nonneg _)

/-- The full squared-incidence charge uses each endpoint of each cable and exactly one
receiving cell for each delivered bit. -/
theorem incidence_budget (src dst : E → C) (recv : A → C) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M) :
    (∑ c, ∑ j : Bins z, (limits src dst recv c j)^2) ≤
      (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) := by
  have hE := charge_le (cableInc src dst) M hm
  have hA := charge_le (dataInc recv) M hd
  rw [cable_total src dst hne, Nat.cast_mul, Nat.cast_ofNat] at hE
  rw [data_total recv] at hA
  have ec : (∑ c, (cableInc src dst c : ℝ)^2) ≤ 4*W*M := calc
    _ ≤ (M:ℝ)*(2*Fintype.card E) := hE
    _ ≤ (M:ℝ)*(2*(2*W)) := by gcongr
    _ = _ := by ring
  have ac : (∑ c, (dataInc recv c : ℝ)^2) ≤ W*M := calc
    _ ≤ (M:ℝ)*Fintype.card A := hA
    _ ≤ (M:ℝ)*W := by gcongr
    _ = _ := mul_comm _ _
  have hrow (c : C) : (∑ j : Bins z, (limits src dst recv c j)^2) =
      (z+1 : ℝ)^2*(cableInc src dst c : ℝ)^2+(z+1 : ℝ)*(dataInc recv c : ℝ)^2 := by
    rw [Fintype.sum_sum_type]
    simp [limits, cableInc, dataInc, sq]
  simp_rw [hrow]
  rw [sum_add_distrib, ← mul_sum, ← mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left ec (sq_nonneg _))
    (mul_le_mul_of_nonneg_left ac (by positivity))

/-- The mean-increment algorithm satisfies Lemma 8.2 on any duplicate-free visiting order
covering the cells, with precisely the manuscript's volume and variance slack. -/
theorem balanced (src dst : E → C) (recv : A → C) (cs : List C) (nodup : cs.Nodup)
    (cover : cs.toFinset = univ) (W : ℝ) (M : ℕ)
    (hne : ∀ e, src e ≠ dst e) (he : (Fintype.card E : ℝ) ≤ 2*W) (ha : (Fintype.card A : ℝ) ≤ W)
    (hm : ∀ c, (univ.filter fun e => c ∈ ({src e,dst e} : Finset C)).card ≤ M)
    (hd : ∀ c, (univ.filter fun a => c = recv a).card ≤ M)
    (slack : (z+1 : ℝ)^2*(4*W*M)+(z+1 : ℝ)*(W*M) ≤ (W/(z+1 : ℝ)^2)^2) :
    let label := follow (loads (z := z) src dst recv) cs ∅ (fun _ => 0)
    (∀ u v, Balancing.load (cable src dst u v) label ≤ 4*W/(z+1 : ℝ)^2) ∧
      ∀ u, Balancing.load (datum recv u) label ≤ 4*W/(z+1 : ℝ) := by
  intro label
  have hW : 0 ≤ W := (Nat.cast_nonneg _).trans ha
  have hr := follow_le (loads (z := z) src dst recv) cs ∅ (fun _ => 0) (target E A z)
    (limits src dst recv) (conserve src dst recv hne) (mean_jump src dst recv)
  rw [← List.sum_toFinset _ nodup,cover,union_empty,mean_univ,mean_empty src dst recv hne] at hr
  have budget := incidence_budget (z:=z) src dst recv W M hne he ha hm hd
  have herr : energy (fun j => loads src dst recv j label) (target E A z) ≤ (W/(z+1 : ℝ)^2)^2 := by
    have hz : energy (target E A z) (target E A z) = 0 := by simp [energy]
    rw [hz,zero_add] at hr
    exact hr.trans (budget.trans slack)
  have one (j : Bins z) : loads src dst recv j label ≤ target E A z j + W/(z+1 : ℝ)^2 := by
    have hs := Finset.single_le_sum (f := fun k => (loads src dst recv k label-target E A z k)^2)
      (fun k _ => sq_nonneg _) (mem_univ j)
    have hsq := hs.trans herr
    have habs : |loads src dst recv j label-target E A z j| ≤ W/(z+1 : ℝ)^2 :=
      (sq_le_sq₀ (abs_nonneg _) (div_nonneg hW (sq_nonneg _))).mp (by simpa using hsq)
    linarith only [le_abs_self (loads src dst recv j label-target E A z j), habs]
  constructor
  · intro u v
    have h := one (.inl (u,v))
    change Balancing.load (cable src dst u v) label ≤ Fintype.card E/(z+1 : ℝ)^2 + W/(z+1 : ℝ)^2 at h
    have hdiv := div_le_div_of_nonneg_right he (sq_nonneg (z+1:ℝ))
    rw [mul_div_assoc] at hdiv ⊢
    linarith only [h,hdiv,div_nonneg hW (sq_nonneg (z+1:ℝ))]
  · intro u
    have h := one (.inr u)
    change Balancing.load (datum recv u) label ≤ Fintype.card A/(z+1 : ℝ)+W/(z+1 : ℝ)^2 at h
    have hz : 1 ≤ (z+1:ℝ) := by linarith only [Nat.cast_nonneg (α:=ℝ) z]
    have hzpos : 0 < (z+1:ℝ) := by positivity
    have hdiv := div_le_div_of_nonneg_right ha hzpos.le
    have hw : W/(z+1 : ℝ)^2 ≤ W/(z+1:ℝ) := div_le_div_of_nonneg_left hW hzpos
      (by nlinarith only [hz,mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1) hz])
    rw [mul_div_assoc]
    linarith only [h,hdiv,hw,div_nonneg hW hzpos.le]

end Cube.MeanChoice

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionDataPlacement

/-! # Concrete two-word private and live placement tables for cell data slots -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Directory

open Function

/-- At a private-site index the table stores its owner and the start of that description's
input word. All out-of-range lookups take the same unused value. -/
def Layout.privatePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.entries then place (.inl ⟨i,h⟩) else (0,0)

/-- At flat team/site index the table stores the owner and the start of the block
receiving this site's genuine live argument fields. -/
def Layout.livePlacements (d : Layout) (place : d.DestinationKey → ℕ × ℕ) (i : ℕ) : ℕ × ℕ :=
  if h : i < d.teams*d.sites then place (.inr (finProdFinEquiv.symm ⟨i,h⟩)) else (0,0)

/-- The two physical lookup domains partition the typed word keys, even when a team
has zero sites or when there are no private descriptions. -/
theorem Layout.keyPlacement_tabulate (d : Layout) (place : d.DestinationKey → ℕ × ℕ)
    (k : d.DestinationKey) :
    d.keyPlacement (d.privatePlacements place) (d.livePlacements place) k = place k := by
  cases k with
  | inl j => simp [Layout.keyPlacement,Layout.privatePlacements]
  | inr ts =>
    obtain ⟨t,s⟩ := ts
    have index : (finProdFinEquiv (t,s)).val = t.val*d.sites+s.val := by
      simp only [finProdFinEquiv_apply_val, Nat.mul_comm d.sites t.val, Nat.add_comm]
    have fit : t.val*d.sites+s.val < d.teams*d.sites := index ▸ (finProdFinEquiv (t,s)).isLt
    change d.livePlacements place (t.val*d.sites+s.val) = place (.inr (t,s))
    simp only [Layout.livePlacements,dite_eq_left fit]
    rw [show (⟨t.val*d.sites+s.val,fit⟩ : Fin (d.teams*d.sites)) = finProdFinEquiv (t,s) from Fin.ext index.symm,
      Equiv.symm_apply_apply]

/-- Place both kinds of input in one compact bank per cell. The injection into the
full word directory may reserve distinct sections for private metadata and actual
algebraic input ports. There is no requirement that metadata be a tensor argument. -/
noncomputable def BankPlacement.tabulate (d : Layout) {A : Type*} [Fintype A] {cells : ℕ}
    (cell : A → Fin cells) (id : A ↪ ℕ) (width : A → ℕ) (key : d.DestinationKey ↪ A)
    (wordWidths : ∀ k, width (key k) = d.keyWidth k) :
    let place := fun k => ((cell (key k)).val, DataSlabs.base cell id width (key k))
    BankPlacement d (d.privatePlacements place) (d.livePlacements place) A cell id width :=
  ⟨key,wordWidths,fun k => d.keyPlacement_tabulate _ k⟩

end Packing.Directory

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FiniteDiagonalCubeTerms

/-! # The scalar field sum of all genuine cube packet assignments

The independent selectors name one finite cube network per packet. Its internal
edge words and its two external endpoint words are separate indices before the
sum. The antipodal identity collapses them to one common word for each pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FiniteDiagonal

open Cube Crossing MvPolynomial
open scoped BigOperators Classical
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0083 (commonEnds sum_ends)

/-- One full cube expansion term in Section 8.3, retaining the shared singleton
bits, both endpoint words, the selector of each packet and its genuine cable words. -/
abbrev CubeTerm (I Sing : Type*) (n b h K s D : ℕ) :=
  (Sing → Bool) × (I → Ends n → Fin (h*b) → Bool) ×
    ((u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment)

variable {I Sing F : Type*} [Fintype I] [CommRing F] {n b h K s D : ℕ}

/-- The assigned host factor times the actual cube table entry at each packet vertex. -/
noncomputable def cubeTermWeight (table : I → TableEntry n b h K s → F)
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (a : CubeTerm I Sing n b h K s D) : F :=
  host a.1 a.2.1 * ∏ i, ∏ v : (packetNetwork D b s (a.2.2.1 i)).Site,
    (packetNetwork D b s (a.2.2.1 i)).read (packetTables (table i) D (a.2.2.1 i))
      (a.2.2.2 i) (a.2.1 i) v

/-- Summation over the entire unfiltered scalar term type gives exactly the host
sum with each antipodal pair using a single common word. -/
theorem sum_cubeTermWeight [Fintype Sing] (table : I → TableEntry n b h K s → F)
    (valid : ∀ i, ValidTables (table i))
    (host : (Sing → Bool) → (I → Ends n → Fin (h*b) → Bool) → F) (D : ℕ) :
    (∑ a : CubeTerm I Sing n b h K s D, cubeTermWeight table host a) =
      ∑ w : Sing → Bool, ∑ y : I → Vertex n → Fin (h*b) → Bool, host w (fun i e => y i e.1) := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  rw [Fintype.sum_prod_type]
  let row (x : I → Ends n → Fin (h*b) → Bool) (i : I) (u : Selector n K h)
      (z : (packetNetwork D b s u).Assignment) : F :=
    ∏ v : (packetNetwork D b s u).Site, (packetNetwork D b s u).read (packetTables (table i) D u) z (x i) v
  have contract (x : I → Ends n → Fin (h*b) → Bool) :
      (∑ q : (u : I → Selector n K h) × ∀ i, (packetNetwork D b s (u i)).Assignment,
        cubeTermWeight table host (w,x,q)) = host w x * ∏ i, ∏ e : Vertex n,
          if x i (e,false) = x i (e,true) then 1 else 0 := by
    rw [Fintype.sum_sigma]
    change (∑ u : I → Selector n K h, ∑ z : ∀ i, (packetNetwork D b s (u i)).Assignment, host w x * ∏ i, row x i (u i) (z i)) = _
    simp_rw [← Finset.mul_sum]
    congr 1
    calc
      _ = ∑ u : I → Selector n K h, ∏ i, ∑ z, row x i (u i) z :=
        Finset.sum_congr rfl fun u _ => (Fintype.prod_sum fun i z => row x i (u i) z).symm
      _ = ∏ i, ∑ u, ∑ z, row x i u z := (Fintype.prod_sum fun i u => ∑ z, row x i u z).symm
      _ = _ := Finset.prod_congr rfl fun i _ => packet_sum (table i) (valid i) D (x i)
  simp_rw [contract]
  have common := sum_ends (I := I) (n := n) (b := b) (h := h) (Param := Unit) (fun x => C (host w x))
  have result := congrArg (eval (fun _ : Unit => (0:F))) common
  simp only [map_sum,map_mul,map_prod,eval_C,apply_ite,map_one,map_zero] at result
  exact result

end FiniteDiagonal

end BorderVNP
end Computability
end OAI

end
