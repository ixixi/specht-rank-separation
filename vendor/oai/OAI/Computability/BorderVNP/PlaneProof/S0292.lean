module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0279
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0281
public import OAI.Computability.BorderVNP.PlaneProof.S0272
public import OAI.Computability.BorderVNP.PlaneProof.S0277
public import OAI.Computability.BorderVNP.PlaneProof.S0237
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0037
public import OAI.Computability.BorderVNP.PlaneProof.S0076
public import OAI.Computability.BorderVNP.PlaneProof.S0266
public import OAI.Computability.BorderVNP.PlaneProof.S0280

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedTerminalArgmin

/-! # Selecting a terminal rounding by its actual active cable width

Each candidate has a complete physical route directory. Masking the width of
each cable by its charge bit gives the rounded nonlocal width, even when a
live cable has width zero. The padded binary sum is exact on every input.
One first-minimum selector chooses all fields of the winning directory.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit.TerminalArgmin

open RouteRows PackedDeckScore ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

variable {Move : Type*} {q d V E w m : ℕ}

/-- Total width of the cables marked active in a candidate route directory. -/
def score (x : Pins Move q d V E w → Bool) : ℕ :=
  ∑ i : Fin E, if x (.inr (.inl i)) then
    value (fun j => x (.inr (.inr (.inr (i,.inl j))))) else 0

private def masked (ij : Fin E × Fin w) : Expr (Pins Move q d V E w) :=
  .and (.input (.inr (.inl ij.1))) (.input (.inr (.inr (.inr (ij.1,.inl ij.2)))))

/-- Compute the full-width score from the active bit and the width bits of each row. -/
noncomputable def scoreFrame (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Frame (Pins Move q d V E w) (Fin (sumBits (Fin E) w)) :=
  (sumFrame (Fin E) w).subst ((Frame.initial id).step masked)

openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0107 (zeros)

/-- Masking and summation count each active width once, including for an empty directory. -/
theorem scoreFrame_value [Fintype Move] (x : Pins Move q d V E w → Bool) :
    value ((scoreFrame Move q d V E w).eval x) = score x := by
  let mask := (Frame.initial id).step (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
  have he : (scoreFrame Move q d V E w).eval x = (sumFrame (Fin E) w).eval (mask.eval x) :=
    funext fun i => Frame.subst_eval _ _ _ _
  rw [he,sumFrame_value,score]
  apply Finset.sum_congr rfl
  intro i _
  cases h : x (.inr (.inl i)) <;>
    simp [mask,masked,StatementCircuit.Expr.eval,h,zeros]

/-- Per-candidate cost for masking and summing all cable widths. -/
def scoreCost (E w : ℕ) : ℕ :=
  E*w*3 + 300*(E+1)*(2*Nat.clog 2 (E+1)+w+1)^3

theorem scoreFrame_size (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    (scoreFrame Move q d V E w).size ≤ scoreCost E w := by
  let b := Nat.clog 2 (E+1)
  have mask := Frame.step_size_le (Frame.initial id) (masked : Fin E × Fin w → Expr (Pins Move q d V E w))
    3 (fun _ => le_rfl)
  have pad : 2^b ≤ 2*(E+1) := (TeamSorting.padding_lt_twice (by omega : 0 < E+1)).le
  have hs := (sumFrame_size (Fin E) w).trans (queryCost_le ..)
  simp only [batchBits,sumBits,Fintype.card_fin,Fintype.card_unit,Nat.add_zero] at hs
  change (sumFrame (Fin E) w).size ≤ 2^b * (150*(b+(w+b)+1)^3) at hs
  have hs' : (sumFrame (Fin E) w).size ≤ 300*(E+1)*(2*b+w+1)^3 := by
    apply (hs.trans (Nat.mul_le_mul_right _ pad)).trans_eq
    ring
  simpa only [scoreFrame,Frame.subst_size,scoreCost,Frame.initial_size,zero_add,
    Fintype.card_prod,Fintype.card_fin,b] using Nat.add_le_add mask hs'

/-- All output bits, including vacant rows and stable endpoint pointers, are dispatched. -/
theorem pins_card (Move : Type*) [Fintype Move] (q d V E w : ℕ) :
    Fintype.card (Pins Move q d V E w) =
      E*(1+Fintype.card Move) + E + V*q*(90*(d+1)) + E*(3*w) := by
  simp [RouteRows.Pins,Shortening.PublicSegments.Raw,Shortening.PublicEndpoints.Inputs,
    Cover.AddressCircuit.ProductSlots,Cover.AddressCircuit.width,StackFrame.Slots]
  ring

/-- Selection cost on already generated candidate directories. It is linear
in the site and cable counts up to powers of the address and word widths. -/
def cost (Move : Type*) [Fintype Move] (m q d V E w : ℕ) : ℕ :=
  1 + m*scoreCost E w + m*((15*sumBits (Fin E) w+3)*m+1) +
    (m + Fintype.card (Pins Move q d V E w))*(4*m+1)

/-- The selector flags are exactly the first minimizing ordinal. The returned
directory is that same candidate on every wire. -/
theorem exists_frame (Move : Type*) [Fintype Move] (m q d V E w : ℕ) :
    ∃ f : Frame (Fin m × Pins Move q d V E w) (Fin m ⊕ Pins Move q d V E w),
      f.size ≤ cost Move m q d V E w ∧
      ∀ (x : Fin m × Pins Move q d V E w → Bool),
        let best := (List.finRange m).argmin (fun i => score (fun j => x (i,j)))
        (∀ i, f.eval x (.inl i) = true ↔ best = some i) ∧
        ∀ i, best = some i → ∀ j, f.eval x (.inr j) = x (i,j) := by
  let R := Pins Move q d V E w
  let W := sumBits (Fin E) w
  let lane (i : Fin m) : Frame (Fin m × R) (Fin W) :=
    (scoreFrame Move q d V E w).subst (Frame.initial (fun j => (i,j)))
  obtain ⟨p,hsize,heval⟩ := Crossing.exists_parallelFrames (out := fun _ : Fin m => Fin W) lane
  let scores := p.select (fun ij : Fin m × Fin W => ⟨ij.1,ij.2⟩)
  let chosen := (PackedDeckChoice.firstMin m W).subst scores
  let emit : Fin m ⊕ R → Expr ((Fin m × R) ⊕ Fin m) := Sum.elim
    (fun i => .input (.inr i)) (fun j => PackedChoiceMux.read Sum.inr (fun i => .inl (i,j)))
  refine ⟨chosen.withInput.step emit,?_,?_⟩
  · have hl (i : Fin m) : (lane i).size ≤ scoreCost E w := by
      simpa [lane] using scoreFrame_size Move q d V E w
    have hp : p.size ≤ 1 + m*scoreCost E w := hsize.trans (Nat.add_le_add_left
      (by simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)) _)
    have hc := Nat.add_le_add hp (PackedDeckChoice.firstMin_size m W)
    have hout := Frame.step_size_le chosen.withInput emit (4*m+1) (fun j => by
      cases j with
      | inl i => simp [emit,StatementCircuit.Expr.size]
      | inr j => exact PackedChoiceMux.read_size ..)
    simp only [Frame.withInput_size,chosen,Frame.subst_size,scores,Frame.select_size,
      Fintype.card_sum,Fintype.card_fin] at hout
    exact hout.trans (Nat.add_le_add_right hc _)
  · intro x best
    have hscore (i : Fin m) : value (fun j => scores.eval x (i,j)) = score (fun j => x (i,j)) := by
      have h := scoreFrame_value (fun j => x (i,j))
      apply Eq.trans _ h
      apply congrArg value
      funext j
      simp only [scores,Frame.select_eval,heval,lane,Frame.subst_eval]
      congr 1
      funext k
      exact Frame.initial_eval _ _ _
    have hchoice (i : Fin m) : chosen.eval x i = true ↔ best = some i := by
      simp only [chosen,Frame.subst_eval,PackedDeckChoice.firstMin_eval,funext hscore,best]
    refine ⟨fun i => by simpa [emit,StatementCircuit.Expr.eval] using hchoice i,?_⟩
    intro i hi j
    have unique (a : Fin m) : chosen.withInput.eval x (.inr a) = true ↔ a=i := by
      simp only [Frame.withInput_eval_inr,hchoice,hi,Option.some.injEq,eq_comm]
    simpa [emit] using PackedChoiceMux.read_eval Sum.inr (fun a : Fin m => Sum.inl (a,j))
      (chosen.withInput.eval x) i unique

/-- A positive candidate count always supplies a minimizing candidate and its
score is bounded by that of each competing directory. -/
theorem exists_minimum (hm : 0 < m) (x : Fin m × Pins Move q d V E w → Bool) :
    ∃ i : Fin m, (List.finRange m).argmin (fun a => score (fun j => x (a,j))) = some i ∧
      ∀ a, score (fun j => x (i,j)) ≤ score (fun j => x (a,j)) := by
  cases h : (List.finRange m).argmin (fun a => score (fun j => x (a,j))) with
  | none =>
    have z := congrArg List.length (List.argmin_eq_none.mp h)
    simp at z
    omega
  | some i =>
    exact ⟨i,rfl,fun a => (List.argmin_eq_some_iff.mp h).2.1 a (List.mem_finRange a)⟩

/-- Including the generation of every candidate's site, endpoint and move
rows, terminal rounding has linear gate count in the physical rows times a
fixed polynomial in the cover level, word width and row address width. -/
theorem whole_cost_le (Move : Type*) [Fintype Move] (N q Cs ks Cm km : ℕ) :
    ∃ G k : ℕ, ∀ d V E w : ℕ,
      1 + N*(1+V*Cs*(d+3)^ks +
        300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
        (1+E*Cm*(d+3)^km)) + cost Move N q (d+2) V E w ≤
      (V+E+1)*G*(d+w+Nat.clog 2 (V+2*E+1)+3)^k := by
  let A := 2+Cs+600*(90*q+1)^3+Cm
  let H := 1+N*2403+N*(18*N+1)+(N+(1+Fintype.card Move)+1+90*q+3)*(4*N+1)
  let k := max 3 (max ks km)
  refine ⟨1+N*A+H,k,?_⟩
  intro d V E w
  let S := V+E+1
  let W := d+w+Nat.clog 2 (V+2*E+1)+3
  let B := W^k
  let U := S*B
  have hp : 0 < W := by dsimp [W]; omega
  have hS : 0 < S := by dsimp [S]; omega
  have hB : 0 < B := Nat.pow_pos hp
  have hu : 1 ≤ U := Nat.mul_pos hS hB
  have su : S ≤ U := Nat.le_mul_of_pos_right _ hB
  have bu : B ≤ U := Nat.le_mul_of_pos_left _ hS
  have wb : W ≤ B := Nat.le_self_pow (by dsimp [k]; omega) _
  have leB {a h : ℕ} (ha : a ≤ W) (hh : h ≤ k) : a^h ≤ B :=
    (Nat.pow_le_pow_left ha _).trans (Nat.pow_le_pow_right hp hh)
  have hd : d+3 ≤ W := by dsimp [W]; omega
  have hw : w ≤ W := by dsimp [W]; omega
  have hv : V ≤ S := by dsimp [S]; omega
  have he : E ≤ S := by dsimp [S]; omega
  have he1 : E+1 ≤ S := by dsimp [S]; omega
  have hrect : V+2*E+1 ≤ 2*S := by dsimp [S]; omega
  have logV := Nat.clog_mono_right 2 (show V+2*E ≤ V+2*E+1 by omega)
  have logE := Nat.clog_mono_right 2 (show E+1 ≤ V+2*E+1 by omega)
  have cubic {z c : ℕ} (h : z ≤ c*W) : z^3 ≤ c^3*B :=
    (Nat.pow_le_pow_left h 3).trans (by rw [mul_pow]; exact Nat.mul_le_mul_left _ (leB le_rfl (le_max_left ..)))
  have large : Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1 ≤ (90*q+1)*W := by
    have hz : Nat.clog 2 (V+2*E)+w+1 ≤ W := by dsimp [W]; omega
    have hq := Nat.mul_le_mul_left (90*q) hd
    rw [Nat.add_mul,one_mul]
    omega
  have candidate : 1+V*Cs*(d+3)^ks +
      300*(V+2*E+1)*(Nat.clog 2 (V+2*E)+w+90*q*(d+3)+1)^3 +
      (1+E*Cm*(d+3)^km) ≤ U*A := by
    have hs := leB hd ((le_max_left ks km).trans (le_max_right ..))
    have hm := leB hd ((le_max_right ks km).trans (le_max_right ..))
    calc
      _ ≤ U+S*Cs*B + 300*(2*S)*((90*q+1)^3*B) + (U+S*Cm*B) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ hv) hs))
          (Nat.mul_le_mul (Nat.mul_le_mul_left _ hrect) (cubic large)))
          (Nat.add_le_add hu (Nat.mul_le_mul (Nat.mul_le_mul_right _ he) hm))
      _ = _ := by dsimp [U,A]; ring
  have small : 2*Nat.clog 2 (E+1)+w+1 ≤ 2*W := by dsimp [W]; omega
  have sc : scoreCost E w ≤ U*2403 := by
    calc
      _ ≤ U*3 + 300*S*(2^3*B) := Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb)))
        (Nat.mul_le_mul (Nat.mul_le_mul_left _ he1) (cubic small))
      _ = _ := by dsimp [U]; ring
  have word : sumBits (Fin E) w ≤ U := by
    apply (le_trans _ (wb.trans bu))
    simp only [sumBits,Fintype.card_fin,W]
    omega
  have pick : N*((15*sumBits (Fin E) w+3)*N+1) ≤ U*(N*(18*N+1)) := by
    calc
      _ ≤ N*((15*U+3*U)*N+U) := Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.mul_le_mul_right _ (Nat.add_le_add (Nat.mul_le_mul_left _ word) (Nat.le_mul_of_pos_right _ hu))) hu)
      _ = _ := by ring
  have cardBound : N + Fintype.card (Pins Move q (d+2) V E w) ≤
      U*(N+(1+Fintype.card Move)+1+90*q+3) := by
    rw [pins_card]
    have sites : V*q*(90*(d+2+1)) ≤ U*(90*q) := by
      calc
        _ = V*(d+3)*(90*q) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul hv (hd.trans wb))
    have widths : E*(3*w) ≤ U*3 := by
      calc
        _ = E*w*3 := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul he (hw.trans wb))
    calc
      _ ≤ N*U + (U*(1+Fintype.card Move)+U+U*(90*q)+U*3) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hu) (Nat.add_le_add
          (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ (he.trans su)) (he.trans su)) sites) widths)
      _ = _ := by ring
  have chosen : cost Move N q (d+2) V E w ≤ U*H := by
    calc
      _ ≤ U + N*(U*2403) + U*(N*(18*N+1)) + (U*(N+(1+Fintype.card Move)+1+90*q+3))*(4*N+1) :=
        Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ sc)) pick)
          (Nat.mul_le_mul_right _ cardBound)
      _ = _ := by dsimp [H]; ring
  calc
    _ ≤ U+N*(U*A)+U*H := Nat.add_le_add (Nat.add_le_add hu (Nat.mul_le_mul_left _ candidate)) chosen
    _ = _ := by change S*B+N*(S*B*A)+S*B*H = S*(1+N*A+H)*B; ring

end PackedHistoryCircuit.TerminalArgmin

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedSeedResourceRate

/-!
# Actual one-copy resource scales for a private verifier grid

The common congestion width covers each input interval and bounds the fine
site capacity. On the rounded initial cover, its magnitude is the per-site
verifier volume times the cubic word-length routing cost.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.DeckGrid

open Cover GridPlacement CoverScale TeamScales Filter Diagonal.ExternalSew
open scoped Classical

/-- The width installed on every directed neighbor channel of the wired grid. -/
noncomputable def seedChannelWidth (n r q depth : ℕ) :=
  cableWidth (Fin q → Deck (depth+2)) (endpointBudget (r*n) (batchVolume n r) (GridHosts.tileCount q depth))
    (q*(1+3*depth^3))

/-- Both fine-site occupancy terms and the true grouped input width fit in
the actual common channel budget. -/
theorem seed_capacity_le (n r q depth : ℕ) :
    GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
    seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  let V := GridHosts.tileCount q depth
  let g := blockWidth (r*n) V
  let s := blockWidth (batchVolume n r) V
  let h := q*(1+3*depth^3)
  have hs : g+s ≤ 8*(3*(g+s))*(h+1) := by nlinarith
  change g ≤ 8*(3*(g+s))*(h+1)+Nat.clog 2 V ∧
    g+s+(8*(3*(g+s))*(h+1)+Nat.clog 2 V) ≤ 2*(8*(3*(g+s))*(h+1)+Nat.clog 2 V)
  omega

/-- The explicit ParseBatch verifier volume obeys the paper's input budget
uniformly over processor counts in the stated subexponential range. -/
theorem eventually_batch_volume {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      (batchVolume n r : ℝ) ≤ volume τ r n := by
  obtain ⟨ω,hω,hpoly⟩ := exists_polylog_budget 3 (show 0 < τ/40 by positivity)
  refine ⟨ω,hω,?_⟩
  filter_upwards [hpoly,eventually_rpow_gap (show τ/40 < τ/20 by linarith) (180000000*64),
    eventually_ge_atTop 1] with n hp hc hn
  intro r hr hmax
  let L := logWidth r n
  have hlen : L = Nat.clog 2 (2*n*r) := Shortening.PublicCapacity.public_logWidth n r
  have hL : 1 ≤ L := hlen ▸ ((by decide : 1 ≤ Nat.clog 2 2).trans (Nat.clog_mono_right 2 (by nlinarith : 2 ≤ 2*n*r)))
  have hlog : Nat.clog 2 (2*n*r)+3 ≤ 4*L := by omega
  have hcube : (((Nat.clog 2 (2*n*r)+3)^3 : ℕ) : ℝ) ≤ 64*(L:ℝ)^3 := by
    have h := Nat.pow_le_pow_left hlog 3
    rw [mul_pow] at h
    exact_mod_cast h
  have hterm : 180000000*((Nat.clog 2 (2*n*r)+3)^3 : ℕ) ≤ (n:ℝ)^(τ/20) := by
    calc
      _ ≤ (180000000*64:ℝ)*(L:ℝ)^3 := by linarith
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hp r hr hmax) (by positivity)).trans hc
  unfold batchVolume volume
  push_cast
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  rw [Real.rpow_add hn',Real.rpow_one]
  convert! mul_le_mul_of_nonneg_left hterm (show 0 ≤ (r:ℝ)*n by positivity) using 1 <;> push_cast <;> ring

private theorem site_count (q depth : ℕ) : sites (Fin q) (depth+1) = GridHosts.tileCount q depth := by
  unfold sites GridHosts.tileCount
  simp only [← Nat.card_eq_fintype_card]

set_option maxHeartbeats 1500000 in
/-- The actual fixed channel width on the chosen initial cover. The level and
both rounding operations are preserved. The constant is uniform in n and r. -/
theorem seedChannelWidth_le {q n r depth : ℕ} [NeZero q] {τ : ℝ}
    (hn : 1 ≤ n) (hr : 1 ≤ r) (ht : 0 ≤ τ)
    (small : (GridHosts.tileCount q depth : ℝ) ≤ r*(n : ℝ)^(9/10:ℝ))
    (large : (r : ℝ)*(n : ℝ)^(9/10:ℝ)/factor (Fin q) < GridHosts.tileCount q depth)
    (volumeBound : (batchVolume n r : ℝ) ≤ volume τ r n) :
    (seedChannelWidth n r q depth : ℝ) ≤
      ((96*(4*q+1)+1 : ℝ)*factor (Fin q)) * (n:ℝ)^(1/10+τ/20) * (logWidth r n : ℝ)^3 := by
  let V := GridHosts.tileCount q depth
  let H := seedChannelWidth n r q depth
  let L := (logWidth r n : ℝ)
  let A := (96*(4*q+1)+1 : ℝ)
  let B := (factor (Fin q) : ℝ)
  have hV : (sites (Fin q) (depth+1) : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) := by rw [site_count]; exact small
  have hraw := grid_width_budget (Fin q) (q := q) (d := depth) hn hr ht hV volumeBound
  dsimp only at hraw
  rw [site_count] at hraw
  have hraw' : (V:ℝ)*H ≤ A*volume τ r n*L^3 := by
    simpa only [V,H,A,L,seedChannelWidth,GridPlacement.cableWidth,← Nat.card_eq_fintype_card] using hraw
  have hB : 0 < B := by
    change 0 < (factor (Fin q) : ℝ)
    exact_mod_cast (Nat.zero_lt_of_lt (one_lt_factor (Fin q)))
  have hv : (r:ℝ)*(n:ℝ)^(9/10:ℝ) ≤ V*B := (div_lt_iff₀ hB).mp large |>.le
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0<n by omega)
  have hr' : 0 < (r:ℝ) := by exact_mod_cast (show 0<r by omega)
  have hp : 0 < (r:ℝ)*(n:ℝ)^(9/10:ℝ) := mul_pos hr' (Real.rpow_pos_of_pos hn' _)
  apply (le_of_mul_le_mul_left _ hp)
  calc
    (r:ℝ)*(n:ℝ)^(9/10:ℝ)*H ≤ (V*B)*H := mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg _)
    _ = B*((V:ℝ)*H) := by ring
    _ ≤ B*(A*volume τ r n*L^3) := mul_le_mul_of_nonneg_left hraw' hB.le
    _ = (r:ℝ)*(n:ℝ)^(9/10:ℝ)*(A*B*(n:ℝ)^(1/10+τ/20)*L^3) := by
      rw [volume,show (1:ℝ)+τ/20 = 9/10+(1/10+τ/20) by ring,Real.rpow_add hn']; ring

/-- Eventual one-copy capacities for the level actually selected from the
initial scale, with no choices depending on the private witness. -/
theorem eventually_seed_capacity (q : ℕ) [NeZero q] {τ : ℝ} (ht : 0 < τ) :
    ∃ ω : ℝ, 0 < ω ∧ ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      ∀ depth : ℕ, depth+1 = initialDepth (Fin q) r n →
      (seedChannelWidth n r q depth : ℝ) ≤
        ((96*(4*q+1)+1:ℝ)*factor (Fin q))*(n:ℝ)^(1/10+τ/20)*(logWidth r n : ℝ)^3 ∧
      GridHosts.inputBlockWidth r n q depth ≤ seedChannelWidth n r q depth ∧
      seedSiteCapacity n r q depth ≤ 2*seedChannelWidth n r q depth := by
  obtain ⟨ω,hω,hbatch⟩ := eventually_batch_volume ht
  refine ⟨ω,hω,?_⟩
  filter_upwards [hbatch,eventually_rpow_gap (show (0:ℝ)<9/10 by norm_num) (sites (Fin q) 1),
    eventually_ge_atTop 1] with n hB hcover hn
  intro r hr hmax depth hd
  have hR : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hcover' : (sites (Fin q) 1 : ℝ) ≤ r*(n:ℝ)^(9/10:ℝ) :=
    (by simpa only [Real.rpow_zero,mul_one] using hcover : (sites (Fin q) 1 : ℝ) ≤ (n:ℝ)^(9/10:ℝ)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (Nat.cast_nonneg _) _) hR)
  have h := initial_sites (Fin q) hcover'
  rw [← hd,site_count] at h
  exact ⟨seedChannelWidth_le hn hr ht.le h.2 h.1 (hB r hr hmax),seed_capacity_le ..⟩

end Packing.DeckGrid

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedBottomBankWitness

/-! # Free original wire choices and forced auxiliary bits at the bottom

Each copy's free private assignment consists precisely of its original
within-cell wires. Once the public incidence words and compact use guesses
are supplied, every other bit of the work slab is determined. The explicit
bijection permits summing the private guesses in the physical order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.BottomReports

open scoped Classical

/-- Public and private lengths of one bottom copy. -/
structure Slab where
  /-- Actual private fine wire bits. -/
  guessed : ℕ
  /-- Actual fine external bits (crossing edges and live argument bits). -/
  supplied : ℕ
  /-- Public capacity for both of these regions. -/
  capFine : ℕ
  /-- Full public cable and grouped-port incidence bits per copy. -/
  incoming : ℕ
  /-- Number of private weighted sources. -/
  used : ℕ
  /-- Fixed number of report staging lanes per copy. -/
  capReport : ℕ
  /-- The actual private topology fits the common fine-bit reservation. -/
  fineFits : guessed+supplied ≤ capFine
  /-- The immutable sidecar fits the common report reservation. -/
  reportFits : used ≤ capReport

/-- One-copy storage used before the report staging interval. -/
def Slab.orig (s : Slab) := s.capFine+s.incoming

/-- The physical stride for every copy of the original site's immutable private box. -/
def Slab.stride (s : Slab) := bottomStride s.orig s.capReport

/-- Old fine guesses, old supplied values, zero padding, public incidence, and
reported unary uses in the actual order of the padded private work slab. -/
def Slab.complete (s : Slab) (guess : Fin s.guessed → Bool) (supplied : Fin s.supplied → Bool)
    (input : Fin s.incoming → Bool) (use : Fin s.used → Bool) (k : Fin s.stride) : Bool :=
  if h : k.val < s.guessed then guess ⟨k,h⟩
  else if h : k.val < s.guessed+s.supplied then supplied ⟨k.val-s.guessed,by omega⟩
  else if h : k.val < s.capFine then false
  else if h : k.val < s.capFine+s.incoming then input ⟨k.val-s.capFine,by omega⟩
  else if h : k.val < s.capFine+s.incoming+s.used then use ⟨k.val-(s.capFine+s.incoming),by omega⟩
  else false

/-- Read an independent fine wire choice directly from its physical copy. -/
def Slab.extractGuess (s : Slab) (bank : Fin s.stride → Bool) (j : Fin s.guessed) : Bool :=
  bank ⟨j.val,by have := s.fineFits; have := j.isLt; simp only [stride,orig,bottomStride]; omega⟩

/-- The forced region begins exactly after the original fine wire guesses. -/
def Slab.Forced (s : Slab) (supplied : Fin s.supplied → Bool) (input : Fin s.incoming → Bool)
    (use : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  ∀ k : Fin s.stride, s.guessed ≤ k.val →
    bank k = s.complete (fun _ => false) supplied input use k

/-- The added forced lanes cannot change any of the free original fine bits. -/
@[simp] theorem Slab.extract_complete (s : Slab) (g : Fin s.guessed → Bool) (u i r) :
    s.extractGuess (s.complete g u i r) = g := by
  funext k
  simp only [extractGuess,complete,k.isLt,dite_true]

/-- The genuine auxiliary assignments form one copy of the original fine guess space. -/
def Slab.guessEquiv (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) : (Fin s.guessed → Bool) ≃ {b : Fin s.stride → Bool // s.Forced u i r b} where
  toFun g := ⟨s.complete g u i r,fun k hk => by simp [complete,Nat.not_lt.mpr hk]⟩
  invFun b := s.extractGuess b.val
  left_inv g := s.extract_complete g u i r
  right_inv b := by
    apply Subtype.ext
    funext k
    by_cases h : k.val < s.guessed
    · simp only [complete,h,dite_true,extractGuess]
    · rw [b.property k (Nat.le_of_not_lt h)]
      simp [complete,h]

/-- The inputs appearing in the physical equalities, separately from all padding. -/
def Slab.Lanes (s : Slab) (u : Fin s.supplied → Bool) (i : Fin s.incoming → Bool)
    (r : Fin s.used → Bool) (bank : Fin s.stride → Bool) : Prop :=
  (∀ (k : Fin s.stride) (j : Fin s.supplied), k.val = s.guessed+j.val → bank k = u j) ∧
  (∀ k : Fin s.stride, s.guessed+s.supplied ≤ k.val → k.val < s.capFine → bank k = false) ∧
  (∀ (k : Fin s.stride) (j : Fin s.incoming), k.val = s.capFine+j.val → bank k = i j) ∧
  (∀ (k : Fin s.stride) (j : Fin s.used), k.val = s.orig+j.val → bank k = r j) ∧
  ∀ k : Fin s.stride, s.orig+s.used ≤ k.val → bank k = false

/-- Satisfaction of the actual five address ranges is equivalent to having the
unique extension of one's own free fine-wire guess. -/
theorem Slab.forced_iff_lanes (s : Slab) (u i r) (bank : Fin s.stride → Bool) :
    s.Forced u i r bank ↔ s.Lanes u i r bank := by
  have hfit := s.fineFits
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro k j hk
      have hj := j.isLt
      have hn : ¬ k.val < s.guessed := by omega
      have hy : k.val < s.guessed+s.supplied := by omega
      simp only [h k (by omega),complete,hn,dite_false,hy,dite_true]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hl hr
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),Nat.not_lt.mpr hl,hr]
    · intro k j hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        dite_false,dite_eq_left (by omega : k.val < s.capFine+s.incoming)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k j hk
      dsimp only [orig] at hk
      have hj := j.isLt
      simp only [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),dite_false,
        dite_eq_left (by omega : k.val < s.capFine+s.incoming+s.used)]
      congr 1
      exact Fin.ext (by dsimp only; omega)
    · intro k hk
      dsimp only [orig] at hk
      simp [h k (by omega),complete,Nat.not_lt.mpr (by omega : s.guessed ≤ k.val),
        Nat.not_lt.mpr (by omega : s.guessed+s.supplied ≤ k.val),Nat.not_lt.mpr (by omega : s.capFine ≤ k.val),
        Nat.not_lt.mpr (by omega : s.capFine+s.incoming ≤ k.val),Nat.not_lt.mpr hk]
  · rintro ⟨hu,hz,hi,hr,ht⟩ k hk
    unfold complete
    split
    · omega
    split
    · exact hu _ _ (by dsimp only; omega)
    split
    · exact hz _ (by omega) (by assumption)
    split
    · exact hi _ _ (by dsimp only; omega)
    split
    · exact hr _ _ (by dsimp only [orig]; omega)
    · exact ht _ (by dsimp only [orig]; omega)

/-- One free fine guess per copy is equivalent to the physical work slab conditioned
on the exact supplied and reported values. -/
noncomputable def Slab.bundleGuessEquiv (s : Slab) (b : ℕ)
    (u : Fin b → Fin s.supplied → Bool) (i : Fin b → Fin s.incoming → Bool) (r : Fin b → Fin s.used → Bool) :
    (Fin b → Fin s.guessed → Bool) ≃
      {bank : Fin (b*s.stride) → Bool // ∀ c : Fin b, s.Lanes (u c) (i c) (r c)
        (fun j => bank (finProdFinEquiv (c,j)))} where
  toFun g := ⟨fun k => s.complete (g (finProdFinEquiv.symm k).1) (u (finProdFinEquiv.symm k).1)
    (i (finProdFinEquiv.symm k).1) (r (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2,by
    intro c
    simp only [Equiv.symm_apply_apply]
    exact (s.forced_iff_lanes ..).mp ((s.guessEquiv (u c) (i c) (r c)) (g c)).property⟩
  invFun bank c := s.extractGuess (fun j => bank.val (finProdFinEquiv (c,j)))
  left_inv g := by
    funext c
    simp only [Equiv.symm_apply_apply,extract_complete]
  right_inv bank := by
    apply Subtype.ext
    funext k
    obtain ⟨⟨c,j⟩,rfl⟩ := finProdFinEquiv.surjective k
    simp only [Equiv.symm_apply_apply]
    let row : {z // s.Forced (u c) (i c) (r c) z} :=
      ⟨fun t => bank.val (finProdFinEquiv (c,t)), (s.forced_iff_lanes ..).mpr (bank.property c)⟩
    exact congrFun (congrArg Subtype.val ((s.guessEquiv (u c) (i c) (r c)).apply_symm_apply row)) j

end Packing.BottomReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalExternalSewFields

/-! # Boolean fields of the sewn and grouped terminal pack

Each possible exterior interval has three columns in the stable rectangle. Both
endpoint words name original grid sites through their retained public identifiers.
One grouped port of width `g` is used per original team and grid site. The pointer
and width bits of these parameter-only columns select two shared constant gates.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.FieldExport

open Crossing Packing.CellAddressCircuit ParseBatchSort VPVNP.VerifierNetwork
open BinPackingGames.Foundations.Complexity.CookLevin (StatementCircuit.Expr)

/-- Sparse ABI parameters of the exterior fields. -/
structure Params where
  /-- One fewer than the number of teams. -/
  R : ℕ
  /-- Processors per team. -/
  processors : ℕ
  /-- Number of bits in one literal or pinned field. -/
  literal : ℕ
  /-- Width of the pair field. -/
  link : ℕ
  /-- Initial site-block width. -/
  g : ℕ
  /-- Number of initial grid sites. -/
  sites : ℕ

/-- Size of the four-slot rectangle appended after the internal cable rows. -/
def Params.slots (p : Params) := 4*(p.R+1)*p.sites

/-- Physical probe address for one candidate ordinal. -/
def Params.key (p : Params) (j : Fin p.slots) := (FourSlot.slotOrdinal (p.R+1) p.sites).symm j

/-- Parameter-only arithmetic for the actual clipped candidate. -/
def Params.record (p : Params) (j : Fin p.slots) : FourSlot.Row :=
  let x := p.key j
  FourSlot.row p.R p.processors p.literal (2*p.literal+p.R*p.link) p.link p.g
    x.1.val x.2.1.val x.2.2.1 x.2.2.2

/-- The raw public site pointer. A dead slot has a canonical zero word. -/
def Params.pointer (p : Params) (name : ℕ → ℕ → ℕ) (j : Fin p.slots) (high : Bool) :=
  let r := p.record j
  if r.live then
    if high then name r.partner r.remote else name (p.key j).1.val (p.key j).2.1.val
  else 0

/-- No unused exterior candidate contributes any cable bits. -/
def Params.width (p : Params) (j : Fin p.slots) :=
  let r := p.record j
  if r.live then r.width else 0

/-- One shared false and one shared true output, along with every input wire. -/
noncomputable def constants (σ : Type*) [Fintype σ] : Frame σ (σ ⊕ Bool) :=
  ((Frame.initial (id : σ → σ)).step (fun b : Bool => (.const b : Expr σ))).withInput

/-- Live input wire or the constant selected by the fixed public geometry bit. -/
theorem constants_eval {σ : Type*} [Fintype σ] (x : σ → Bool) :
    (constants σ).eval x = Sum.elim x id := by
  funext i
  cases i <;> simp [constants,StatementCircuit.Expr.eval]

/-- The shared constant stage has at most two Boolean gates. -/
theorem constants_size (σ : Type*) [Fintype σ] : (constants σ).size ≤ 2 := by
  unfold constants
  rw [Frame.withInput_size]
  simpa using (Frame.initial (id : σ → σ)).step_size_le (fun b : Bool => (.const b : Expr σ)) 1 (fun _ => le_rfl)

/-- Fixed most-significant-first bit projections of a word from the shared constants. -/
def constPins {σ : Type*} (w a : ℕ) (i : Fin w) : σ ⊕ Bool := .inr (a.testBit (w-1-i.val))

/-- Recover a constant word from its public pins. -/
theorem constPins_value {σ : Type*} [Fintype σ] (x : σ → Bool) (w a : ℕ) (fit : a < 2^w) :
    value ((constants σ).eval x ∘ constPins w a) = a := by
  rw [constants_eval]
  exact (ParseRecords.bigValue_testBit w a).trans (Nat.mod_eq_of_lt fit)

variable {σ : Type*} {s old n C d k w : ℕ} (F : Fields s old n C d k w σ)

/-- Append the sparse exterior columns, retain the true dynamic internal cable and
site columns, and expose exactly one compressed free block per team and site. -/
def fields (p : Params) (name : ℕ → ℕ → ℕ) :
    Fields s (old+p.slots) ((p.R+1)*p.sites) C d k w (σ ⊕ Bool) where
  sites := F.sites
  cells := F.cells
  owner v j := .inl (F.owner v j)
  auxWidth v j := .inl (F.auxWidth v j)
  ptr
    | .inl (.inl i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inl u)) j))
        (fun u => constPins d (p.pointer name u false)) (finSumFinEquiv.symm i)
    | .inl (.inr i) => Sum.elim (fun u j => .inl (F.ptr (.inl (.inr u)) j))
        (fun u => constPins d (p.pointer name u true)) (finSumFinEquiv.symm i)
    | .inr i => let a : Fin (p.R+1) × Fin p.sites := finProdFinEquiv.symm i
                constPins d (name a.1.val a.2.val)
  edgeWidth i := Sum.elim (fun u j => .inl (F.edgeWidth u j)) (fun u => constPins w (p.width u))
    (finSumFinEquiv.symm i)
  portWidth _ := constPins w p.g

end Diagonal.ExternalSew.FieldExport

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalOriginalRowStages

/-! # Original site numbers in the actual old-row and seed-row rectangles

The stable serializer numbers children in disjoint rectangles, appends the
paid seed template, and retains the same site rows on a dense cable save.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal.ExternalSew.RowTrace

open Cover Crossing Shortening Adaptive Packing CellEntries PublicParallel StaticRows
open scoped Classical BorderVNP.Epoch.Cube

variable {D : ℕ} {P : Type} {bits : P → ℕ}

/-- Numeric site rows follow the physical renumbering on save. -/
def carry {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) :
    M.Site ↪ Fin n := s.site.symm.toEmbedding.trans row

/-- The saved address of any external port is its actual prior site row. -/
theorem carry_attach {N M : Network D P bits} (s : Storage N M) {n : ℕ} (row : N.Site ↪ Fin n) (p : P) :
    carry s row (M.attach p) = row (N.attach p) := by
  change row (s.site.symm (M.attach p)) = _
  rw [s.attach,s.site.symm_apply_apply]

variable {m k b : ℕ} [NeZero D] {K : Type} [Field K] (e : PaidIdentity K D m)

/-- Public site-row capacities at every inner step of one physical epoch. -/
noncomputable def capacities (k base : ℕ) (seeds : ℕ → ℕ) : ℕ → ℕ
  | 0 => base
  | n+1 => siteCapacity e (k*capacities k base seeds n) (seeds n)

variable {I : Type} [Fintype I] {A : ℕ → Type*} {B : Fin b → Type} [∀ i, Fintype (B i)]
    {depth : ℕ → ℕ} {view : ∀ n, A n → PlacedPack D (Port k P n) (width bits k n) K I (depth n)}
    (base : ℕ) (seeds : ℕ → ℕ)
    (seed : ∀ i : Fin b, ((I → Deck (depth (i.val+1)+1)) × B i) ↪ Fin (seeds i.val))

/-- Replay the actual ordinary combining step's site directory at every
physical histogram, starting from its true child row embeddings. -/
noncomputable def placed (F : Adaptive.Program (B := B) e view) (save : ProgramStorage F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (parallelPacks fun j => (view n (c j)).pack)
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

/-- Replay the public stable row operations of a normalized stage, using
the true dense input before appending the fixed seed site rectangle. -/
noncomputable def normalized (F : PackedHistoryCircuit.Normalized.Program (B := B) e view)
    (save : DenseReplay.Saved F) :
    Step F.system (fun n a => (view n a).pack.layout) (capacities e k base seeds)
      (fun n j => j.val * capacities e k base seeds n) where
  emit n hn c ids q :=
    carry (save ⟨n,hn⟩ c q) (siteRows e (F.stage ⟨n,hn⟩ c).input
      (parallelName ids) (seed ⟨n,hn⟩))
  atPort n hn c ids q j p := by
    refine (congrArg Fin.val (carry_attach (save ⟨n,hn⟩ c q) _ (j,p))).trans ?_
    change (ids j ((view n (c j)).pack.layout.attach p)).val + capacities e k base seeds n*j.val =
      j.val*capacities e k base seeds n + (ids j ((view n (c j)).pack.layout.attach p)).val
    ac_rfl

section Directory

open PackedHistoryCircuit.Normalized

variable {d d' s ne : ℕ} {Bin : Type} [Fintype Bin] {child : Fin k → PlacedPack D P bits K (Epoch.Cube D) d}
    (stage : Stage m Bin d' child) (ids : ∀ j, (child j).pack.layout.Site ↪ Fin s)
    (seedID : ((Epoch.Cube D → Deck (d'+1)) × Bin) ↪ Fin ne)
    (dummy : Fin (edgeCapacity e stage.rowCount ne) → SiteShape e stage.input ((Epoch.Cube D → Deck (d'+1)) × Bin))

/-- These are definitionally the site IDs produced by the public sparse
directory and preserved by its next dense save. -/
theorem directory_rows (q : stage.Index e) :
    (stage.directory e (parallelName ids) seedID dummy q).dense.sites =
      siteRows e stage.input (parallelName ids) seedID := rfl

end Directory

end Diagonal.ExternalSew.RowTrace

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedVirtualRead

/-! # Reading intrinsic site bits through a virtual physical cell

Slicing any finite prefix of a bit bank into the virtual cell's three regions
provides a concrete physical cell assignment. At a site without internal
wires, its canonical cable and work reads therefore recover precisely the
intrinsic input and work vectors.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.InheritedProfile

open Crossing Inherited BankSite CellAddresses CellSparse
open scoped Classical

variable {D : ℕ} {P : Type} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (v : N.Site) (aux : N.Site → ℕ) {ns ne np : ℕ} (siteID : N.Site ↪ Fin ns)
variable (edgeID : N.Edge ↪ Fin ne) (portID : P ↪ Fin np)

/-- Slice a bit stream at the actual local region boundaries of every virtual cell. -/
noncomputable def cellView (bank : ℕ → Bool) : CellBanks N id aux where
  guessed _ i := bank i.val
  staged c i := bank (guessedSize N id c+i.val)
  supplied c i := bank (guessedSize N id c+siteSize N id c aux+i.val)

/-- Slicing the bit stream and reassembling its three blocks agrees on its full allocated extent. -/
theorem view_read (bank : ℕ → Bool) {k : ℕ} (hk : k < aux v + incoming N v) :
    (cellView N aux bank).read v k = bank k := by
  let g := guessedSize N id v
  let a := siteSize N id v aux
  let n := suppliedSize N id v
  let W := cellView N aux bank
  have ht : k < g+a+n := by
    have h := singleton_size N v aux
    change k < aux v + (g+n) at hk
    change a = aux v at h
    omega
  change lookup (List.ofFn (W.guessed v) ++ (List.ofFn (W.staged v) ++ List.ofFn (W.supplied v))) k = _
  by_cases hg : k < g
  · exact lookup_prefix _ _ (⟨k,hg⟩ : Fin g)
  have hga : k = g+(k-g) := by omega
  rw [hga,lookup_after_prefix]
  by_cases ha : k-g < a
  · exact lookup_prefix _ _ (⟨k-g,ha⟩ : Fin a)
  have hab : k-g = a+(k-g-a) := by omega
  rw [hab,lookup_after_prefix]
  have hread := lookup_prefix (W.supplied v) [] (⟨k-g-a,by omega⟩ : Fin n)
  simpa only [List.append_nil,cellView,W,Nat.add_assoc] using hread

/-- On a virtual singleton without an internal wire, its staged word reads the initial prefix. -/
theorem view_stage (empty : guessedSize N id v = 0) (bank : ℕ → Bool) (i : Fin (aux v)) :
    siteWords N id v siteID aux ((cellView N aux bank).staged v) ⟨v,rfl⟩ i = bank i.val := by
  let W := cellView N aux bank
  have h := site_at N id v aux siteID (W.guessed v) (W.staged v) (W.supplied v) ⟨v,rfl⟩ i
  rw [singleton_start N v aux siteID empty,zero_add] at h
  exact h.symm.trans (view_read N v aux bank (i.isLt.trans_le (Nat.le_add_right _ _)))

/-- The virtual cell reads the physical cable on its canonical lane, after the work prefix. -/
theorem view_cable (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val) (bank : ℕ → Bool)
    (z : Incident N v) (k : Fin (N.width z.val)) :
    (cellView N aux bank).wires edgeID portID v z.val k =
      bank (aux v+(sourceOrder N edgeID portID v (.inl ⟨z,k⟩)).val) := by
  let W := cellView N aux bank
  let idx := sourceOrder N edgeID portID v (.inl ⟨z,k⟩)
  have h := assignment_at N id v edgeID portID aux (W.guessed v) (W.staged v) (W.supplied v) ⟨v,rfl⟩ z k
  rw [singleton_wire N v aux edgeID portID noLoop z,Nat.add_assoc,← wireOrdinal] at h
  exact h.symm.trans (view_read N v aux bank (Nat.add_lt_add_left idx.isLt _))

/-- A complete input to the physical site table reads only its own incident cable values. -/
theorem view_wires_eq (noLoop : ∀ z : Incident N v, N.src z.val ≠ N.dst z.val)
    (b c : ℕ → Bool) (h : ∀ i : Fin (incoming N v), b (aux v+i.val) = c (aux v+i.val)) :
    (cellView N aux b).wires edgeID portID v = (cellView N aux c).wires edgeID portID v := by
  funext z k
  by_cases hv : N.src z = v ∨ N.dst z = v
  · exact (view_cable N v aux edgeID portID noLoop b ⟨z,hv⟩ k).trans
      ((h _).trans (view_cable N v aux edgeID portID noLoop c ⟨z,hv⟩ k).symm)
  · have hn : ¬(N.src z = v ∧ N.dst z = v) := fun h => hv (.inl h.1)
    simp [CellBanks.wires,assignment,hv,hn]

end Packing.InheritedProfile

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedEndpointViews

/-! # Site-incidence scans before persistent work widths are known

Singleton-cell scans use only endpoint names and live widths. Their output
therefore computes the new incoming sizes from which the actual stage widths
are subsequently formed.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Views

open Crossing CellAddresses CellAddressCircuit CellAddressPhysical CellAddressViews
open ParseBatchSort ParseBatchCounts VPVNP.VerifierNetwork
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0150 (literals eval_literals capacity)
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0098 (zero_value)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} {bits : P → ℕ} (N : Network D P bits)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ)
variable (siteID : N.Site ↪ Fin s) (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)

/-- The physical endpoint pins, including zero-width holes. All site staging and
placement columns are ignored by this virtual scan. -/
structure EndpointData (x : σ → Bool) : Prop where
  /-- The named source of a present cable. -/
  src : ∀ z, value (x ∘ F.ptr (.inl (.inl (edgeID z)))) = (F.sites (siteID (N.src z))).val
  /-- The named destination of a present cable. -/
  dst : ∀ z, value (x ∘ F.ptr (.inl (.inr (edgeID z)))) = (F.sites (siteID (N.dst z))).val
  /-- The site to which an exterior port is attached. -/
  attach : ∀ p, value (x ∘ F.ptr (.inr (portID p))) = (F.sites (siteID (N.attach p))).val
  /-- Cable word width. -/
  edge : ∀ z, value (x ∘ F.edgeWidth (edgeID z)) = N.width z
  /-- Exterior argument width. -/
  port : ∀ p, value (x ∘ F.portWidth (portID p)) = bits p
  /-- Unoccupied old cable slots contribute no lanes. -/
  edgeHole : ∀ i, i ∉ Set.range edgeID → value (x ∘ F.edgeWidth i) = 0
  /-- Unoccupied exterior port slots contribute no lanes. -/
  portHole : ∀ i, i ∉ Set.range portID → value (x ∘ F.portWidth i) = 0

omit [Fintype σ] in
/-- A complete physical directory supplies every field consumed by the virtual scan. -/
theorem EndpointData.of_rep {cell : N.Site → Fin C} {aux : N.Site → ℕ} {x : σ → Bool}
    (h : Represents N cell aux siteID edgeID portID F x) : EndpointData N F siteID edgeID portID x :=
  ⟨h.src,h.dst,h.attach,h.edge,h.port,h.edgeHole,h.portHole⟩

variable {x : σ → Bool} (h : EndpointData N F siteID edgeID portID x)

include h in
private theorem virtual_rep : Represents N siteID (fun _ => 0) siteID edgeID portID (fields F) (literals.eval x) := by
  constructor
  · intro v
    simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using value_encode (F.sites (siteID v))
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.src e
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.dst e
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.attach p
  · intro e; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edge e
  · intro _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro p; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.port p
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.edgeHole i hi
  · intro i _; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inr,id_eq] using zero_value w
  · intro i hi; simpa only [Function.comp_def,fields,eval_literals,Sum.elim_inl] using h.portHole i hi

variable [Fintype P] (fit : ∀ v, incoming N v < 2^w)
include h fit

/-- Read the exact beginning of any incident word, selecting the source for a loop. -/
theorem incident_value (v : N.Site) (z : Incident N v) :
    value (fun j => (Views.frame F).eval x (.inl (Layer.edgeEnd (edgeID z.val) (decide (N.src z.val = v))),j)) =
    wireStart N edgeID portID v z := by
  obtain ⟨z,hz⟩ := z
  have hv := virtual_rep N F siteID edgeID portID h
  by_cases hs : N.src z = v
  · subst v
    simp only [decide_true,Layer.edgeEnd,ite_true,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.source_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)
  · have hd := hz.resolve_left hs
    subst v
    simp only [hs,decide_false,Layer.edgeEnd,Views.frame,Frame.subst_eval]
    exact (CellAddressViews.dest_value N siteID (fun _ => 0) siteID edgeID portID (fields F) hv
      (capacity N siteID fit) z).trans (wire_relabel N siteID edgeID portID _ _)

/-- Every exterior port can be read directly from the endpoint directory. -/
theorem attached_value (v : N.Site) (p : Attached N v) :
    value (fun j => (Views.frame F).eval x (.inl (.inr (portID p.val)),j)) = portStart N edgeID portID v p := by
  obtain ⟨p,rfl⟩ := p
  simp only [Views.frame,Frame.subst_eval]
  exact (CellAddressViews.port_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) p).trans (port_relabel N siteID edgeID portID _ _)

/-- The exact incoming width is available before any per-site auxiliary width has been installed. -/
theorem input_size (v : N.Site) :
    value (fun j => (Views.frame F).eval x (.inr (.inr (2,siteID v)),j)) = incoming N v := by
  have hv := CellAddressViews.marker_value N siteID (fun _ => 0) siteID edgeID portID (fields F)
    (virtual_rep N F siteID edgeID portID h) (capacity N siteID fit) (siteID v) 2
  simpa [Views.frame,incoming,siteSize,guessed_relabel,supplied_relabel] using hv

end Packing.Inherited.Views

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedObservationFiber

/-! # Exact fibers of inherited sparse observations

The interval rows stage the prior incident words uniquely for each old private
guess. This gives a bijection of accepting guesses for every fixed list of
observed entries, without specializing any scalar in the field.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited

open Crossing Shortening Shortening.CombiningStep
open scoped Classical

/-- The private guesses at a fixed site input that produce the specified complete
sequence of observed signs and gadget identifiers. -/
abbrev Site.Fiber (s : Site) (input : Fin s.incoming → Bool) (obs : List (Bool × Option ℕ)) :=
  {g : Fin s.work → Bool // s.observe (bits g input) = some obs}

variable (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))

/-- Append the forced former cable and port words to each old successful guess. -/
def extendFiber (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ))
    (g : s.Fiber (input ∘ read) obs) : (s.retain n cuts).Fiber input obs :=
  ⟨Fin.append g.val (input ∘ read),by
    exact (observe_layer s loc cuts read cover g.val (input ∘ read) input).trans
      ((ite_eq_left rfl).trans g.property)⟩

/-- Retention gives a bijection on each individual observation fiber. Every valid
new guess arises by appending exactly the forced input to its unique old work prefix. -/
noncomputable def retainFiberEquiv (s : Site) (loc : s.Local) {n : ℕ} (cuts : List Slice) (read : Fin s.incoming → Fin n)
    (cover : Covers s.incoming n cuts read) (input : Fin n → Bool) (obs : List (Bool × Option ℕ)) : s.Fiber (input ∘ read) obs ≃ (s.retain n cuts).Fiber input obs := by
  apply Equiv.ofBijective (extendFiber s loc cuts read cover input obs)
  constructor
  · intro x y he
    apply Subtype.ext
    funext i
    have h := congrArg (fun u : (s.retain n cuts).Fiber input obs => u.val (i.castAdd s.incoming)) he
    exact (Fin.append_left x.val (input ∘ read) i).symm.trans (h.trans (Fin.append_left y.val (input ∘ read) i))
  · intro u
    obtain ⟨⟨g,old⟩,h⟩ := (Fin.appendEquiv (α := Bool) s.work s.incoming).surjective u.val
    change Fin.append g old = u.val at h
    have hu := (observe_layer s loc cuts read cover g old input).symm.trans
      ((congrArg (fun w : Fin (s.work+s.incoming) → Bool => (s.retain n cuts).observe (bits w input)) h).trans u.property)
    by_cases ho : old = input ∘ read
    · subst old
      rw [ite_eq_left rfl] at hu
      exact ⟨⟨g,hu⟩,Subtype.ext h⟩
    · rw [ite_eq_right ho] at hu
      contradiction

/-- The bijection preserves every original guessed bit at its original index. -/
theorem retainFiber_prefix (g : s.Fiber (input ∘ read) obs) (i : Fin s.work) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.castAdd s.incoming) = g.val i :=
  Fin.append_left g.val _ i

/-- Its appended suffix is the forced input, including lanes at either kind of cut hook. -/
theorem retainFiber_suffix (g : s.Fiber (input ∘ read) obs) (i : Fin s.incoming) :
    (retainFiberEquiv s loc cuts read cover input obs g).val (i.natAdd s.work) = input (read i) :=
  Fin.append_right g.val _ i

variable {D m old next np : ℕ} [NeZero D] {K : Type*} [Field K] (e : PaidIdentity K D m)
    {P : Type*} [Fintype P] {bits : P → ℕ} (p : Pack D P bits K)
    {A : Type} [Fintype A] (bin : p.layout.Edge → Option A) (perm : Fin D → Equiv.Perm A)
    (name : A → ℕ) (positive : p.layout.Edge → Bool) (first : Fin D × Bool) (q : Counts e p bin perm)
    (v : p.layout.Site) (oldID : p.layout.Edge ↪ Fin old)
    (nextID : (output e p bin perm positive first q).layout.Edge ↪ Fin next) (portID : P ↪ Fin np)
    (hs : s.incoming = incoming p.layout v)
    (y : (output e p bin perm positive first q).layout.Assignment) (x : Ports bits)

/-- Observation fibers of the concrete sewn site are equivalent to the former site's
fibers on the physically reconstructed whole cable and port words. -/
noncomputable def retainedObservationFiber (s : Site) (hs : s.incoming = incoming p.layout v) (loc : s.Local) :
    s.Fiber (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) obs ≃
    (retained e p bin perm name positive first q v oldID nextID portID s).Fiber
      (successorInput e p bin perm positive first q v nextID portID y x) obs := by
  let new := successorInput e p bin perm positive first q v nextID portID y x
  let projection := layerRead e p bin perm positive first q v oldID nextID portID ∘ Fin.cast hs
  have h : new ∘ projection = (fun k => inputWords p.layout oldID portID v
      (oldWireWords e p bin perm positive first q y v) (oldPortWords p x v) (Fin.cast hs k)) := by
    funext k
    exact congrFun (layerRead_inputs e p bin perm positive first q v oldID nextID portID y x) (Fin.cast hs k)
  rw [← h]
  exact retainFiberEquiv s loc _ projection ((layer_covers e p bin perm name positive first q v oldID nextID portID).castOld hs) new obs

end Packing.Inherited

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedInheritedLayerEmit

/-! # Freezing the nine scalar words of an inherited sparse tie

The row is emitted with site-local addresses. Its two address positions are
tagged for the eventual cell prefix. Other positions carry their final values.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.Inherited.Layer

open CellSparse ParseBatchSort VPVNP.VerifierNetwork Word
open scoped Classical

/-- Static relocation tags of an inherited record in the physical packet ABI. -/
def kind : Fin 9 → Kind := ![.plain,.plain,.plain,.bitAddress,.plain,.plain,.bitAddress,.plain,.plain]

private def add (a b : WidthExpr Arg) := WidthExpr.binary .add a b

/-- Scalar expression of each field of the compact one-copy interval command. -/
def field : Fin 9 → WidthExpr Arg :=
  ![.const 1,.const 1,.field .width,add (.field .work) (add (.field .oldBase) (.field .clip)),
    .const 0,.const 1,add (.field .extent) (.field .newBase),.const 0,.const 1]

/-- A local absolute-address tie read from the actual public operands. -/
def command (x : Arg → ℕ) : Record :=
  .equal 1 (x .width) ⟨x .work+(x .oldBase+x .clip),0,1⟩ ⟨x .extent+x .newBase,0,1⟩

/-- The nine emitted fields and their tags are exactly the annotated canonical record. -/
theorem fields_command (x : Arg → ℕ) :
    List.ofFn (fun i => (kind i,(field i).eval x)) = marked (command x) := rfl

private theorem field_nodes (i : Fin 9) : (field i).nodes ≤ 5 := by fin_cases i <;> decide

/-- A single local arithmetic pass adds the old and successor starts to their actual
staging prefixes. It preserves the computed owner and enable bit. -/
theorem emit {R σ : Type*} [Fintype R] [Fintype σ] (d w : ℕ)
    (src : Frame σ (R × Column d w)) :
    ∃ f : Frame σ (R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))),
      f.size ≤ src.size + 1 + Fintype.card R * (4500*(w+1)^2) ∧
      (∀ x r, f.eval x (r,.inl ()) = src.eval x (r,.inl ())) ∧
      (∀ x r j, f.eval x (r,.inr (.inl j)) = src.eval x (r,.inr (.inl j))) ∧
      ∀ (x : σ → Bool) (r : R),
        let vals := fun a => value (fun j => src.eval x (r,.inr (.inr (a,j))))
        1 < 2^w → vals .work + (vals .oldBase + vals .clip) < 2^w →
        vals .extent + vals .newBase < 2^w →
        List.ofFn (fun i => (kind i,value (fun j => f.eval x (r,.inr (.inr (i,j)))))) = marked (command vals) := by
  let leaf (q : R × Fin 9) : Frame (R × Column d w) (Fin w) :=
    ((field q.2).frame w).subst (Frame.initial fun i : Arg × Fin w => (q.1,.inr (.inr i)))
  obtain ⟨joint,hsize,eval⟩ := Crossing.exists_parallelFrames leaf
  let names (q : R × (Unit ⊕ (Fin d ⊕ Fin 9 × Fin w))) :
      (R × Column d w) ⊕ (Σ _ : R × Fin 9, Fin w) :=
    match q.2 with
    | .inl () => .inl (q.1,.inl ())
    | .inr (.inl j) => .inl (q.1,.inr (.inl j))
    | .inr (.inr (i,j)) => .inr ⟨(q.1,i),j⟩
  let result := (joint.withInput.select names).subst src
  refine ⟨result,?_,?_,?_,?_⟩
  · have bound (q : R × Fin 9) : (leaf q).size ≤ 500*(w+1)^2 := by
      have h := ((field q.2).frame_size w).trans (Nat.mul_le_mul_right _ (field_nodes q.2))
      simpa [leaf,← Nat.mul_assoc] using h
    have hs := Finset.sum_le_sum (s := Finset.univ) (fun q _ => bound q)
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_prod,Fintype.card_fin,nsmul_eq_mul] at hs
    simp only [result,Frame.subst_size,Frame.select_size,Frame.withInput_size]
    calc
      _ ≤ src.size + (1 + Fintype.card R*9*(500*(w+1)^2)) := Nat.add_le_add_left
        (hsize.trans (Nat.add_le_add_left hs 1)) _
      _ = _ := by ring
  · intro x r; simp [result,names]
  · intro x r j; simp [result,names]
  · intro x r vals one oldRoom newRoom
    have wordRoom (a : Arg) : vals a < 2^w := value_lt _
    have mid : vals .oldBase + vals .clip < 2^w := by omega
    have fit (i : Fin 9) : (field i).Fits w vals := by
      fin_cases i <;> first
        | exact one
        | exact Nat.two_pow_pos _
        | exact wordRoom _
        | exact ⟨wordRoom .work,⟨wordRoom .oldBase,wordRoom .clip,mid⟩,oldRoom⟩
        | exact ⟨wordRoom _,wordRoom _,newRoom⟩
    have hword (i : Fin 9) : value (fun j => result.eval x (r,.inr (.inr (i,j)))) = (field i).eval vals := by
      let z := fun u : Arg × Fin w => src.eval x (r,.inr (.inr u))
      have hfun : (fun j => result.eval x (r,.inr (.inr (i,j)))) = ((field i).frame w).eval z := by
        funext j
        simp only [result,Frame.subst_eval,Frame.select_eval,names,Frame.withInput_eval_inr,eval,leaf]
        congr 1
        funext u
        simp [z]
      rw [hfun]
      exact (field i).frame_value w z (fit i)
    simpa only [hword] using fields_command vals

end Packing.Inherited.Layer

end BorderVNP
end Computability
end OAI

end
