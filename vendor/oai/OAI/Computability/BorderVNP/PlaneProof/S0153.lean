module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0144
public import OAI.Computability.BorderVNP.PlaneProof.S0132
public import OAI.Computability.BorderVNP.PlaneProof.S0006
public import OAI.Computability.BorderVNP.PlaneProof.S0143

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedDeckWeightedChoice

/-!
# Finite motion choice with its actual rational mean

The finite motion candidates are averaged with their rational probabilities
and the subsequent deck translation is uniform. The Boolean frame updates
the running bin means before scoring the candidates. Its output exposes the
updated banks and the ordinal of the first minimizing candidate.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open PackedDeckCandidate PackedDeckScore
open VPVNP.VerifierNetwork (Frame)

/-- All gates in the mean update and finite-motion choice at one pack. -/
def candidateCost (B G : Type*) [Fintype B] [Fintype G] (m w U t C e M z : ℕ) :=
  (1 + Fintype.card B * meanCost G m w U t) + (1 + m*2*channelCost B G w C e M z +
    m*m*(sumBits B w+1)*(16*(sumBits B w+1)+22) + m*((15*(sumBits B w+1)+3)*m+1))

/-- Positive common-denominator weights specialize the mean updater and
score network to the given distribution. The gate constants are independent
of the finite index types, weights, cover size, and working width. -/
theorem weightedChoice_frames :
    ∃ U t C e M z : ℕ, ∀ (m : ℕ) (prob : Fin m → ℚ) (_ : ∀ c, 0 ≤ prob c) (_ : ∑ c, prob c = 1),
      ∃ P : ℕ, 0 < P ∧ ∀ (B G : Type) [Fintype B] [Fintype G] [Group G] (w : ℕ), P < 2^w →
      ∃ f : Frame (Input B G m w) (Input B G m w ⊕ Fin m),
        f.size ≤ candidateCost B G m w U t C e M z ∧
        (∀ x j, f.eval x (.inl (.inl j)) = x (.inl j)) ∧
        ∀ (x : Input B G m w → Bool) (base : B → ℚ) (K A : ℕ),
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * base b = meanNumerator x b) →
          (∀ b, meanNumerator x b ≤ A) →
          (∀ s b g, inputCounts x s b g ≤ K) →
          choiceBits (Fintype.card G) (P * Fintype.card G) K (A+P*(Fintype.card G*K)) ≤ w →
          let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
          (∀ b, ((P * Fintype.card G : ℕ) : ℚ) * (base b + μ b) =
            meanNumerator (f.eval x ∘ Sum.inl) b) ∧
          ∀ i, f.eval x (.inr i) = true ↔ (List.finRange m).argmin
            (fun j => uniformScore (inputCounts x none) (inputCounts x (some j)) base μ) = some i := by
  obtain ⟨U,t,makeUpdate⟩ := updateFrames
  obtain ⟨C,e,M,z,makeChoice⟩ := exists_choice
  refine ⟨U,t,C,e,M,z,?_⟩
  intro m prob hn hsum
  obtain ⟨P,pnum,hP,hnum,hprob,hmax⟩ := common_probability_denominator prob hn hsum
  refine ⟨P,hP,?_⟩
  intro B G instB instG groupG w hwidth
  have hw : 0 < w := by cases w with | zero => simp at hwidth; omega | succ _ => omega
  let n := Fintype.card G
  let D := P*n
  have hD : 0 < D := Nat.mul_pos hP Fintype.card_pos
  obtain ⟨upd,hu,bank,hup⟩ := makeUpdate B G m w hw pnum (fun c => (hmax c).trans_lt hwidth)
  obtain ⟨select,hs,hselect⟩ := makeChoice B G m w D hD
  let f := select.withInput.subst upd
  refine ⟨f,by simpa [f,candidateCost] using Nat.add_le_add hu hs,?_,?_⟩
  · intro x j
    simp [f,bank]
  · intro x base K A hbase hold hcount hbits
    let μ := fun b => mean prob (fun c => inputCounts x (some c)) b 1
    let L := A+P*(n*K)
    let y := upd.eval x
    have hcounts (s : Option (Fin m)) : inputCounts y s = inputCounts x s := by
      funext b g
      simp [y,inputCounts,bank]
    have htotal (c : Fin m) (b : B) : ∑ g, inputCounts x (some c) b g ≤ n*K := by
      simpa [n] using Finset.sum_le_sum (s := Finset.univ) (fun g _ => hcount (some c) b g)
    have hnext (b : B) : nextNumerator pnum x b ≤ L := by
      apply Nat.add_le_add (hold b)
      simpa [hnum] using weighted_le pnum (fun c => inputCounts x (some c)) b (fun c => htotal c b)
    have hfit : L < 2^w := (fields_fit n D K L).2.trans_le (Nat.pow_le_pow_right (by decide) hbits)
    have hnum' (b : B) : meanNumerator y b = nextNumerator pnum x b := hup x b ((hnext b).trans_lt hfit)
    have hscale (b : B) : (D : ℚ)*(base b+μ b) = meanNumerator y b := by
      rw [hnum']
      exact scaled_update hP hprob (fun c => inputCounts x (some c)) (meanNumerator x) base hbase b 1
    have hcharge : ∀ i neg b, charge D y i neg b < 2^w :=
      charge_fits D K L y (fun s b g => by rw [hcounts]; exact hcount s b g)
        (fun b => (hnum' b).le.trans (hnext b)) hbits
    have hfirst : f.eval x ∘ Sum.inl = y := by funext i; simp [f,y]
    refine ⟨fun b => by rw [hfirst]; exact hscale b,?_⟩
    intro i
    simpa [f,y,hcounts] using hselect y base μ hscale hcharge i

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckDigitFrames

/-!
# Boolean circuits for a complete conditional deck-digit choice

The only variable inputs are the two physical count arrays and the current
product tile. Relative-bin means cancel in the comparisons, so one circuit
works for all rational centering constants. Its output is the child chosen
by the exact rational routine in the manuscript.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open VPVNP.VerifierNetwork (Frame)

/-- Prior and candidate physical count arrays on the full cover. -/
abbrev CountBits (B : Type*) (q l w : ℕ) := Bool × B × (Fin q → Deck l) × Fin w

/-- A nonnegative bin count represented by ordinary most-significant-first wires. -/
def physicalCount {B : Type*} {q l w : ℕ} (z : CountBits B q l w → Bool)
    (s : Bool) (b : B) (g : Fin q → Deck l) : ℕ :=
  ParseBatchSort.value fun j => z (s,b,g,j)

/-- The complete deterministic digit circuit and its explicit gate bound,
uniform in the number of factors, full depth, digit position and word width. -/
theorem digit_frames :
    ∃ U t C e : ℕ, ∀ (B : Type) [Fintype B] (q d l w : ℕ) (hle : d+1 ≤ l),
      ∃ f : Frame (CountBits B q l w ⊕ Fin (keyWidth q d)) (Fin (keyWidth q (d+1))),
        f.size ≤ digitCost B q d l w U t C e ∧
        ∀ (z : CountBits B q l w → Bool) (u : Fin q → Deck d) (base mean : B → ℚ),
          (∀ s b, (∑ g, physicalCount z s b g) < 2^w) →
          ∃ v, CoverDeck.chooseResidue (CoverDeck.conditionalScore (productReduction q hle)
            (fun b g => (physicalCount z false b g : ℚ) - base b)
            (fun b g => (physicalCount z true b g : ℚ)) mean) (digitChildren q d u) = some v ∧
            f.eval (Sum.elim z (keyWord q d u)) = keyWord q (d+1) v := by
  obtain ⟨U,t,makeRequest⟩ := childRequests_frames
  obtain ⟨C,e,makeChoice⟩ := PackedDeckChoice.exists_choices
  refine ⟨U,t,C,e,?_⟩
  intro B instB q d l w hle
  let m := childCount q d
  let k := keyWidth q (d+1)
  let Raw := CountBits B q l w
  let Parent := Fin (keyWidth q d)
  let Children := Fin m × Fin k
  let Reads := Fin m × (Fin q → Deck (d+1)) × Fin k
  let Src := Raw ⊕ Parent
  let Mid := Src ⊕ (Children ⊕ Reads)
  let π := productReduction q hle
  obtain ⟨req,hr,child,translate⟩ := makeRequest q d
  obtain ⟨decide,hs,choice⟩ := makeChoice B (Fin q → Deck l) (Fin q → Deck (d+1))
    m k w π (productReduction_surjective q hle) (productKey q (d+1))
  let moved : Frame Src (Children ⊕ Reads) := req.subst (Frame.initial Sum.inr)
  let before : Frame Src Mid := moved.withInput
  let inputs : Frame Mid (Raw ⊕ Reads) :=
    Frame.initial (Sum.elim (fun b => .inl (.inl b)) (fun r => .inr (.inr r)))
  let view : Frame Mid (Children ⊕ Fin m) := (decide.subst inputs).withInput.select
    (Sum.elim (fun c => .inl (.inr (.inl c))) Sum.inr)
  let f := (readFlagged m k).subst (view.subst before)
  refine ⟨f,?_,?_⟩
  · have h := Nat.add_le_add (Nat.add_le_add hr hs) (readFlagged_size m k)
    have hb : before.size = req.size := (Frame.withInput_size moved).trans (by simp [moved])
    simpa [f,view,inputs,hb,digitCost,m,k] using h
  · intro z u base mean fits
    let kids := childAt q d u
    let a : Src → Bool := Sum.elim z (keyWord q d u)
    let ch : Children → Bool := fun p => keyWord q (d+1) (kids p.1) p.2
    let read : Reads → Bool := fun p => keyWord q (d+1) (kids p.1 * p.2.1) p.2.2
    let mid : Mid → Bool := Sum.elim a (Sum.elim ch read)
    let x : Raw ⊕ Reads → Bool := Sum.elim z read
    have hparent : (Frame.initial (Sum.inr : Parent → Src)).eval a = keyWord q d u := by
      funext b
      simp [a]
    have hmoved : moved.eval a = req.eval (keyWord q d u) := by
      funext p; simp only [moved,Frame.subst_eval,hparent]
    have hbefore : before.eval a = mid := by
      funext j
      rcases j with j | (j | j)
      · exact Frame.withInput_eval_inl moved a j
      · exact (Frame.withInput_eval_inr moved a (.inl j)).trans
          ((congrFun hmoved (.inl j)).trans (child u j.1 j.2))
      · exact (Frame.withInput_eval_inr moved a (.inr j)).trans
          ((congrFun hmoved (.inr j)).trans (translate u j.1 j.2.1 j.2.2))
    have hx : inputs.eval mid = x := by funext j; cases j <;> simp [inputs,mid,a,x]
    let score := CoverDeck.conditionalScore π
      (fun b g => (physicalCount z false b g : ℚ) - base b)
      (fun b g => (physicalCount z true b g : ℚ)) mean
    have haddr (i : Fin m) (v : Fin q → Deck (d+1)) :
        PackedDeckScore.translated x i v = (productKey q (d+1) (kids i * v)).val := rfl
    have hfit s b v : CoverDeck.histogram π (PackedDeckScore.counts x s b) v < 2^w :=
      (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (fits s b)
    have hflags (i : Fin m) : decide.eval x i = true ↔
        (List.finRange m).argmin (score ∘ kids) = some i :=
      choice x kids base mean haddr hfit i
    obtain ⟨j,hj⟩ : ∃ j, (List.finRange m).argmin (score ∘ kids) = some j := by
      cases h : (List.finRange m).argmin (score ∘ kids) with
      | some i => exact ⟨i,rfl⟩
      | none =>
        have hl := congrArg List.length (List.argmin_eq_none.mp h)
        have hp := childCount_pos q d
        simp [m] at hl
        omega
    refine ⟨kids j,?_,?_⟩
    · simpa only [kids,childAt_list] using PackedDeckChoice.chosen_child kids score hj
    · have winner (i : Fin m) : view.eval mid (.inr i) = true ↔ i = j := by
        simp only [view,Frame.select_eval,Sum.elim_inr,Frame.withInput_eval_inr,Frame.subst_eval,hx]
        rw [hflags i,hj,Option.some.injEq]
        exact eq_comm
      have selected (b : Fin k) : view.eval mid (.inl (j,b)) = keyWord q (d+1) (kids j) b := by
        simp [view,mid,ch]
      funext b
      simp only [f,Frame.subst_eval]
      change (readFlagged m k).eval ((view.subst before).eval a) b = _
      have hv : (view.subst before).eval a = view.eval mid := by
        funext i; simp [hbefore]
      rw [hv]
      exact (readFlagged_eval m k (view.eval mid) j winner b).trans (selected b)

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CoverDeckDigitCost

/-!
# Bit costs of conditional digit selection on the product cover

The sparse key embedding bounds the logarithms in the histogram circuit.
Surjective reduction bounds each intermediate volume by the number of
full-depth product tiles. These two bounds give a single linear volume
factor for the entire search.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cover.AddressCircuit

open PackedDeckScore

private abbrev Tiles (q l : ℕ) := Fin q → Deck l

private theorem card_mono (q : ℕ) {d l : ℕ} (h : d ≤ l) :
    Fintype.card (Tiles q d) ≤ Fintype.card (Tiles q l) :=
  Fintype.card_le_of_surjective _ (productReduction_surjective q h)

private theorem key_width (q : ℕ) {d l w : ℕ} (h : d ≤ l) :
    keyWidth q d ≤ (90*q)*(l+w+1) := by
  change q*(30*(d+1)*3) ≤ _
  calc
    _ = (90*q)*(d+1) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

private def widthFactor (b q : ℕ) := 270*q+b+5

private theorem digitWidths (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l) (w : ℕ) :
    workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ≤
      widthFactor (Fintype.card B) q * (l+w+1) ∧
    scoreBits B (Tiles q d) w ≤ widthFactor (Fintype.card B) q * (l+w+1) := by
  let b := Fintype.card B
  let K := keyWidth q l
  let S := l+w+1
  have hG : Fintype.card (Tiles q l) ≤ 2^K := by
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ (productKey q l).injective
  have hH := (card_mono q h).trans hG
  have a : batchBits (Tiles q l) (Tiles q d) ≤ K+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    omega
  have b' : batchBits (B × Tiles q d) Unit ≤ b+K := by
    apply Nat.clog_le_of_le_pow
    rw [Fintype.card_prod,Fintype.card_unit,pow_add]
    change b * _ + 1 ≤ _
    calc
      _ ≤ b * 2^K + 2^K := Nat.add_le_add (Nat.mul_le_mul_left _ hH) Nat.one_le_two_pow
      _ = (b+1)*2^K := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ b.lt_two_pow_self
  have hl : K ≤ 90*q*S := key_width q (le_refl l)
  have hd : keyWidth q d ≤ 90*q*S := key_width q h
  have h270 : 270*q*S = 3*(90*q*S) := by ring
  have hw : w+1 ≤ S := by dsimp [S]; omega
  have hb : b ≤ b*S := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change _ ≤ widthFactor b q * S ∧ _ ≤ widthFactor b q * S
  constructor
  · unfold workBits widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega
  · have hs : scoreBits B (Tiles q d) w = 2*w+batchBits (B × Tiles q d) Unit := by
      simp [sumBits,batchBits]
    rw [hs]
    unfold widthFactor
    rw [Nat.add_mul, Nat.add_mul]
    omega

private def childFactor (b A C : ℕ) :=
  2 + 1800*b*A^3 + b*C + 2400*(b+2)*A^3

private theorem child_cost_bound (B : Type*) [Fintype B] (q : ℕ) {d l : ℕ} (h : d ≤ l)
    (w C e p : ℕ) (he : e ≤ p) (hp : 3 ≤ p) :
    childCost B (Tiles q l) (Tiles q d) (keyWidth q d) w C e ≤
      Fintype.card (Tiles q l) * childFactor (Fintype.card B) (widthFactor (Fintype.card B) q) C *
        (l+w+1)^p := by
  let V := Fintype.card (Tiles q l)
  let b := Fintype.card B
  let A := widthFactor b q
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hP : 1 ≤ P := Nat.pow_pos (Nat.succ_pos _)
  have hH : Fintype.card (Tiles q d) ≤ V := card_mono q h
  have hc : Fintype.card (Tiles q l)+Fintype.card (Tiles q d)+1 ≤ 3*V := by
    change V+_+1 ≤ _; omega
  have hb : b*Fintype.card (Tiles q d)+2 ≤ (b+2)*V := by
    rw [add_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hH) (by omega)
  have hx : workBits B (Tiles q l) (Tiles q d) (keyWidth q d) w ^3 ≤ A^3*P := by
    apply (Nat.pow_le_pow_left (digitWidths B q h w).1 3).trans
    rw [mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos _) hp)
  have hw : (w+1)^e ≤ P :=
    (Nat.pow_le_pow_left (show w+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right (Nat.succ_pos _) he)
  have hvp : 1 ≤ V*P := Nat.mul_pos hV hP
  apply (childCost_le B (Tiles q l) (Tiles q d) _ w C e).trans
  calc
    _ ≤ 2*(V*P) + 600*b*(3*V)*(A^3*P) + b*V*C*P + 2400*((b+2)*V)*(A^3*P) := by
      change 2 + 600*b*_ * _ + b*_ * C * _ + 2400*(b*_+2)*_ ≤ _
      gcongr
      · omega
    _ = V * childFactor b A C * P := by unfold childFactor; ring

/-- All levels of the tower use a common gate bound linear in the full
product-cover volume and polynomial in the depth and numerical bit width. -/
theorem digitCost_uniform (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w d : ℕ, 1 ≤ d → d+1 ≤ l →
      digitCost B q d l w U t C e ≤ Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  let b := Fintype.card B
  let K := 90*q
  let M := 7^(3*q)
  let A := widthFactor b q
  let E := childFactor b A C
  let p := t+e+3
  let D := 3*K+1+5*M*K+1+M*q*(90+U)+(1+M*E+M*((15*A+3)*M+1))+K*(4*M+1)
  refine ⟨D,p,?_⟩
  intro l w d hd hl
  let V := Fintype.card (Tiles q l)
  let S := l+w+1
  let P := S^p
  have hV : 1 ≤ V := Fintype.card_pos
  have hS : 1 ≤ S := Nat.succ_pos _
  have hP : S ≤ P := by
    simpa only [pow_one] using Nat.pow_le_pow_right hS (show 1 ≤ p by dsimp [p]; omega)
  have h1 : 1 ≤ P := hS.trans hP
  have hVP : 1 ≤ V*P := Nat.mul_pos hV h1
  have hPV : P ≤ V*P := Nat.le_mul_of_pos_left _ hV
  have hH : Fintype.card (Tiles q (d+1)) ≤ V := card_mono q hl
  have hF : Fintype.card (Tiles q d) ≤ V := card_mono q (by omega)
  have hM : childCount q d ≤ M := childCount_le q d hd
  have hkd : keyWidth q d ≤ K*P :=
    (key_width q (show d ≤ l by omega)).trans (Nat.mul_le_mul_left _ hP)
  have hk : keyWidth q (d+1) ≤ K*P :=
    (key_width q hl).trans (Nat.mul_le_mul_left _ hP)
  have hku : keyWidth q (d+1) ≤ K*(V*P) := hk.trans (Nat.mul_le_mul_left _ hPV)
  have hW : width (d+1) ≤ 30*P :=
    Nat.mul_le_mul_left _ ((show d+1+1 ≤ S by dsimp [S]; omega).trans hP)
  have ht : (d+1+1)^t ≤ P :=
    (Nat.pow_le_pow_left (show d+1+1 ≤ S by dsimp [S]; omega) _).trans
      (Nat.pow_le_pow_right hS (show t ≤ p by dsimp [p]; omega))
  have hscore : scoreBits B (Tiles q (d+1)) w ≤ A*(V*P) :=
    (digitWidths B q hl w).2.trans (Nat.mul_le_mul_left _ (hP.trans hPV))
  have hchild : childCost B (Tiles q l) (Tiles q (d+1)) (keyWidth q (d+1)) w C e ≤ V*E*P :=
    child_cost_bound B q hl w C e p (by dsimp [p]; omega) (by dsimp [p]; omega)
  have hf : (childrenFrame q d).size ≤ V*(3*(K*P)+P)+(M*(K*P))*(V*4+V) := by
    apply (childrenFrame_size q d).trans
    gcongr
  unfold digitCost
  calc
    _ ≤ (V*(3*(K*P)+P)+(M*(K*P))*(V*4+V)) + (V*P) +
        (M*(V*q))*(3*(30*P)+U*P) +
        (V*P+M*(V*E*P)+M*((15*(A*(V*P))+3*(V*P))*M+(V*P))) +
        (K*(V*P))*(4*M+1) := by
      gcongr
      · omega
    _ = V*D*P := by unfold D; ring

/-- Summing the valid digit budgets through level `l` preserves one volume
factor, with one extra power of the common depth/bit-width bound. -/
theorem digitCost_sum (B : Type*) [Fintype B] (q U t C e : ℕ) :
    ∃ D p : ℕ, ∀ l w : ℕ,
      ∑ d ∈ (Finset.range l).filter (1 ≤ ·), digitCost B q d l w U t C e ≤
        Fintype.card (Fin q → Deck l) * D * (l+w+1)^p := by
  obtain ⟨D,p,h⟩ := digitCost_uniform B q U t C e
  refine ⟨D,p+1,?_⟩
  intro l w
  let budget := Fintype.card (Tiles q l) * D * (l+w+1)^p
  calc
    _ ≤ ∑ _d ∈ (Finset.range l).filter (1 ≤ ·), budget := by
      apply Finset.sum_le_sum
      intro d hd
      obtain ⟨hdl,hd⟩ := Finset.mem_filter.mp hd
      exact h l w d hd (Finset.mem_range.mp hdl)
    _ ≤ l * budget := by
      simp only [Finset.sum_const,nsmul_eq_mul]
      apply Nat.mul_le_mul_right
      exact (Finset.card_filter_le ..).trans_eq (Finset.card_range _)
    _ ≤ (l+w+1)*budget := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by unfold budget; rw [pow_succ]; ring

end Cover.AddressCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckCandidateCost

/-! # Linear-in-volume gate bound for the initial finite motion comparison -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckCandidate

open PackedDeckScore

/-- Combined word and address width for the per-candidate moment, bin, and final sum stages. -/
def workBits (B G : Type*) [Fintype B] [Fintype G] (w : ℕ) :=
  batchBits B Unit + batchBits G Unit + w + 1

private theorem sumCost_le (U : Type*) [Fintype U] (s L : ℕ)
    (hl : batchBits U Unit + sumBits U s + 1 ≤ 2*L) :
    queryCost (batchBits U Unit) 0 (sumBits U s) ≤ 2400*(Fintype.card U+2)*L^3 := by
  have hp := PackedHistogram.layout_size U Unit (by simp)
  have hb : 2^batchBits U Unit ≤ 2*(Fintype.card U+2) := by
    change 2^(Nat.clog 2 (Fintype.card U + Fintype.card Unit)) ≤ _
    simp only [Fintype.card_unit] at hp ⊢
    omega
  calc
    _ ≤ 2^batchBits U Unit * (150*(batchBits U Unit+0+sumBits U s+1)^3) := queryCost_le ..
    _ ≤ (2*(Fintype.card U+2)) * (150*(2*L)^3) :=
      Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by simpa using hl) _))
    _ = _ := by ring

/-- The per-channel gate count is linear in tile volume times a polynomial in count width and
logarithmic index width, for fixed relative bin count. -/
theorem channelCost_le (B G : Type*) [Fintype B] [Fintype G] (w C e M z : ℕ) :
    let L := workBits B G w
    channelCost B G w C e M z ≤
      1 + Fintype.card B * (2 + 7200*(Fintype.card G+2)*L^3 + Fintype.card G*(C*(w+1)^e) +
        9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by
  intro L
  have hg (s : ℕ) (hs : s ≤ 2*w) : batchBits G Unit + sumBits G s + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have hb : batchBits B Unit + sumBits B w + 1 ≤ 2*L := by
    simp only [sumBits, batchBits, Fintype.card_unit, L, workBits]
    omega
  have h₁ := sumCost_le G w L (hg w (by omega))
  have h₂ := sumCost_le G (2*w) L (hg _ le_rfl)
  have h₃ := sumCost_le B w L hb
  unfold channelCost scalarCost momentCost
  calc
    _ ≤ 1 + Fintype.card B * (2 + 2*(2400*(Fintype.card G+2)*L^3) + Fintype.card G*(C*(w+1)^e) +
        2400*(Fintype.card G+2)*L^3 + 9*(M*(w+1)^z+w*(16*w+22)+1)) + 2400*(Fintype.card B+2)*L^3 := by gcongr
    _ = _ := by ring

end PackedDeckCandidate

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedDeckMeanSamples

/-! # Clearing the actual finite Hecke candidate law

The motion-word tuple and permutation have a rational distribution fixed
before the deck depth. A full pack sample adds an independently uniform
deck translation. Integerizing the nondeck distribution therefore introduces
only one depth-independent denominator in addition to the product deck order.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedDeckMean

open BorderVNP.Cover BorderVNP.Hecke
open scoped Classical

variable {G I : Type*} [Group G] (Γ : Subgroup G) (z : G)
variable [Fintype (Cosets (intersection Γ z))] [Fintype I]

/-- The finite pack candidate before any deck translation is chosen. -/
abbrev MotionCandidate (I : Type*) (n : ℕ) := Equiv.Perm I × ProductSample Γ z I n

/-- Exact probability of the candidate's uniform permutation and independently
sampled Hecke words. -/
noncomputable def motionProbability {n : ℕ} (c : MotionCandidate Γ z I n) : ℚ :=
  productWeight Γ z n c.2 / Fintype.card (Equiv.Perm I)

/-- Every actual permutation and word tuple has positive rational probability. -/
theorem motionProbability_pos {n : ℕ} (c : MotionCandidate Γ z I n) : 0 < motionProbability Γ z c :=
  div_pos (productWeight_pos Γ z n _) (by positivity)

/-- The nondeck candidate weights alone sum to one. -/
theorem sum_motionProbability (n : ℕ) :
    ∑ c : MotionCandidate Γ z I n, motionProbability Γ z c = 1 := by
  simp only [motionProbability,Fintype.sum_prod_type,← Finset.sum_div,sum_productWeight,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hp : (Fintype.card (Equiv.Perm I) : ℚ) ≠ 0 := by positivity
  field_simp

/-- The pack law is the product of the finite nondeck probability and the
uniform probability of the specified product deck translation. -/
theorem packWeight_factor {d n : ℕ} (s : PackSample Γ z I d n) :
    packWeight Γ z s = motionProbability Γ z (s.1,s.2.1) / Fintype.card (I → Deck d) := by
  simp only [packWeight,motionProbability,div_eq_mul_inv,mul_inv_rev]
  ring

/-- The actual uniform posttranslation moves old tile `h⁻¹*x` into tile `x`.
Averaging all pack samples gives the exact rational mean used by the scan. -/
theorem pack_mean_eq {B : Type*} {d n : ℕ}
    (counts : MotionCandidate Γ z I n → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (s.1,s.2.1) b (s.2.2⁻¹*x) : ℚ)) =
      mean (motionProbability Γ z) counts b x := by
  simp only [packWeight_factor,mean,Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro π _
  apply Finset.sum_congr rfl
  intro w _
  let c : MotionCandidate Γ z I n := (π,w)
  have hi : (∑ h : I → Deck d, (counts c b (h⁻¹*x) : ℚ)) =
      ∑ h : I → Deck d, (counts c b (h*x) : ℚ) :=
    Equiv.sum_comp (Equiv.inv _) (fun h => (counts c b (h*x) : ℚ))
  change (∑ h : I → Deck d, (motionProbability Γ z c / _) * (counts c b (h⁻¹*x) : ℚ)) = _
  rw [← Finset.mul_sum,hi]
  ring

/-- The actual pack expectation after enumerating the finite nondeck catalog
by physical row indices. -/
theorem indexed_pack_mean_eq {B : Type*} {d n m : ℕ}
    (index : Fin m ≃ MotionCandidate Γ z I n)
    (counts : Fin m → B → (I → Deck d) → ℕ) (b : B) (x : I → Deck d) :
    (∑ s : PackSample Γ z I d n, packWeight Γ z s *
      (counts (index.symm (s.1,s.2.1)) b (s.2.2⁻¹*x) : ℚ)) =
      mean (fun j => motionProbability Γ z (index j)) counts b x := by
  rw [pack_mean_eq Γ z (fun c => counts (index.symm c))]
  unfold mean
  simpa only [index.symm_apply_apply] using (Equiv.sum_comp index (fun c =>
    motionProbability Γ z c * ((∑ h, (counts (index.symm c) b (h*x) : ℚ)) / Fintype.card (I → Deck d)))).symm

/-- Reindex the quaternion pack candidates by the finite array used by the
Boolean circuit. The same natural numerators and denominator work at every
depth, including in the full pack probability. -/
theorem quaternion_candidate_numerators {n m : ℕ}
    (index : Fin m ≃ MotionCandidate (Cover.Frame.lattice 1) Cover.Frame.elliptic I n) :
    ∃ (P : ℕ) (pnum : Fin m → ℕ), 0 < P ∧ ∑ j, pnum j = P ∧
      (∀ j, pnum j ≤ P) ∧
      (∀ j, motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j) = (pnum j : ℚ)/P) ∧
      ∀ (d : ℕ) (j : Fin m) (h : I → Deck d),
        packWeight (Cover.Frame.lattice 1) Cover.Frame.elliptic ((index j).1,(index j).2,h) =
          (pnum j : ℚ) / (P * Fintype.card (I → Deck d) : ℕ) := by
  let prob (j : Fin m) := motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic (index j)
  have hs : ∑ j, prob j = 1 :=
    (Equiv.sum_comp index _).trans (sum_motionProbability (Cover.Frame.lattice 1) Cover.Frame.elliptic n)
  obtain ⟨P,pnum,hP,hS,he,hbound⟩ := common_probability_denominator prob
    (fun j => (motionProbability_pos _ _ (index j)).le) hs
  refine ⟨P,pnum,hP,hS,hbound,he,?_⟩
  intro d j h
  rw [packWeight_factor]
  change prob j / _ = _
  rw [he,Nat.cast_mul,div_div]

end PackedDeckMean

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellBranchPrimitives

/-! # Nondestructive empty-stack dispatch for cell fragments

A caller can clear a port or select a returning fragment by testing its
emptiness. On a nonempty port the test restores the popped bit before
the selected fragment starts, preserving all the caller's input words.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Fragment
open VPVNP.RAMTape
open Structured
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0099 (test test_empty test_false test_true)

variable {K : Type} [DecidableEq K]

/-- Discard the entire bit word in a caller stack. -/
abbrev clearStack (k : K) : Fragment K := erase k

/-- The checked clearing loop costs at most four instructions per bit and two at termination. -/
theorem clearStack_run (k : K) (s : Stacks K) :
    ∃ t ≤ 4*(s k).length+2, (clearStack k).Runs t s (Function.update s k []) := by
  obtain ⟨t, ht, run⟩ := erase_run k s
  exact ⟨t, by omega, run⟩

/-- Test emptiness of a public stack and enter one of two fragments with disjoint scratch registers. -/
def ifEmpty (k : K) (zero nonzero : Fragment K) : Fragment K where
  Scratch := zero.Scratch ⊕ nonzero.Scratch
  body := test (.inl k) (zero.body.onPorts (Sum.map id Sum.inl))
    (nonzero.body.onPorts (Sum.map id Sum.inr)) (nonzero.body.onPorts (Sum.map id Sum.inr))

/-- The empty branch begins with the original bank, costing only the test instruction. -/
theorem ifEmpty_empty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k = []) (h : zero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+1) s u := by
  apply test_empty (s := (ifEmpty k zero nonzero).bank s) (v := (ifEmpty k zero nonzero).bank u)
    (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = [] from hs)
  apply zero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inl_injective⟩) h
  · intro i; cases i <;> rfl
  · intro i; cases i <;> rfl
  · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl

/-- Testing a nonempty stack costs the pop and its restoring push; the called
fragment sees exactly the original state regardless of the leading bit. -/
theorem ifEmpty_nonempty {k : K} {zero nonzero : Fragment K} {s u : Stacks K} {t : ℕ}
    (hs : s k ≠ []) (h : nonzero.Runs t s u) : (ifEmpty k zero nonzero).Runs (t+2) s u := by
  obtain ⟨bit, rest, hb⟩ := List.exists_cons_of_ne_nil hs
  have branch : (nonzero.body.onPorts (Sum.map id Sum.inr)).Runs t
      ((ifEmpty k zero nonzero).bank s) ((ifEmpty k zero nonzero).bank u) := by
    apply nonzero.body.runs_onPorts_framed (Sum.map_injective.mpr ⟨Function.injective_id, Sum.inr_injective⟩) h
    · intro i; cases i <;> rfl
    · intro i; cases i <;> rfl
    · intro i hn; cases i with | inl j => exact (hn (.inl j) rfl).elim | inr _ => rfl
  rw [show t+2 = 1+t+1 by omega]
  cases bit with
  | false => exact test_false (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = false :: rest from hb) branch
  | true => exact test_true (k := Sum.inl k) (show (ifEmpty k zero nonzero).bank s (.inl k) = true :: rest from hb) branch

end CellMacro.Generator.Fragment

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellExpressionCall

/-! # Calling binary address procedures with an enclosing loop environment

The caller frames the row, copies the environment, and runs a fixed procedure in its own
register bank. Returning its binary result to the row preserves the environment and every
previously emitted bit. This also applies when the procedure uses the same register for its
input and output.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator

open RationalHitting RationalHitting.StackLanguage VPVNP.RAMTape

variable {A B C : Type} {ca : A → List Bool} {cb : B → List Bool} {cc : C → List Bool}
  {f : A × B → C}

/-- Call a clean pair-input procedure on the row and environment and place its result on the row. -/
def pairCall (p : Procedure (pairCode ca cb) cc f) : Fragment IO :=
  let copyEnv := Fragment.copyWord (.inl IO.env) (.inr p.input)
  let packRow := Fragment.prepend (.inl IO.row) (.inr p.input)
  let call := (Fragment.plain (Structured.lower p.program)).mount (Sum.inr (α := IO))
  let ret := Fragment.moveWord (.inr p.output) (.inl IO.row)
  (copyEnv.seq (packRow.seq (call.seq ret))).hide

/-- A polynomial in the framed input length bounds the call, including register transfers. -/
def pairClock (p : Procedure (pairCode ca cb) cc f) : TimeBound :=
  32 * .variable + 32 + 10 * p.bound

private theorem io_set_row (row env out newRow : List Bool) :
    Function.update (io row env out) IO.row newRow = io newRow env out := by
  funext k; cases k <;> rfl

private theorem single_set {K : Type} [DecidableEq K] (k : K) (xs ys : List Bool) :
    Function.update (single k xs) k ys = single k ys := Function.update_idem ..

/-- Actual elementary steps, with empty private registers on both ends of the call. -/
theorem pairCall_run (p : Procedure (pairCode ca cb) cc f) (a : A) (b : B) (out : List Bool) :
    ∃ t ≤ (pairClock p).eval ((pairCode ca cb (a,b)).length+1),
      (pairCall p).Runs t (io (ca a) (cb b) out) (io (cc (f (a,b))) (cb b) out) := by
  let s₀ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (fun _ => [])
  let s₁ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (ca a) (cb b) out) (single p.input (cb b))
  let s₂ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.input (pairCode ca cb (a,b)))
  let s₃ : Stacks (IO ⊕ p.Registers) := Sum.elim (io [] (cb b) out) (single p.output (cc (f (a,b))))
  let s₄ : Stacks (IO ⊕ p.Registers) := Sum.elim (io (cc (f (a,b))) (cb b) out) (fun _ => [])
  obtain ⟨t₁, ht₁, h₁⟩ := Fragment.copyWord_run (src := Sum.inl IO.env) (dst := Sum.inr p.input)
    (by simp) s₀
  have e₁ : Function.update s₀ (.inr p.input) (s₀ (.inl .env)) = s₁ := Fragment.update_right ..
  rw [e₁] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := Fragment.prepend_run (src := Sum.inl IO.row) (dst := Sum.inr p.input)
    (by simp) s₁
  have e₂ : Function.update (Function.update s₁ (.inl .row) []) (.inr p.input)
      (codeWord (s₁ (.inl .row)) ++ s₁ (.inr p.input)) = s₂ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (codeWord (ca a) ++ single p.input (cb b) p.input) = _
    rw [Fragment.update_left, io_set_row, Fragment.update_right, single_self, single_set]
    rfl
  rw [e₂] at h₂
  obtain ⟨v, hv, h⟩ := p.correct (a,b)
  obtain ⟨t₃, ht₃, h₃⟩ := Structured.run h
  let call := Fragment.plain (Structured.lower p.program)
  have hcall : (call.mount Sum.inr).Runs t₃ s₂ s₃ := by
    apply Fragment.runs_mount _ Sum.inr_injective (Fragment.runs_plain h₃)
    · intro i; rfl
    · intro i; rfl
    · rintro (i|i) hi
      · rfl
      · exact (hi i rfl).elim
  obtain ⟨t₄, ht₄, h₄⟩ := Fragment.moveWord_run (src := Sum.inr p.output) (dst := Sum.inl IO.row)
    (by simp) s₃ rfl
  have e₄ : Function.update (Function.update s₃ (.inr p.output) []) (.inl .row) (s₃ (.inr p.output)) = s₄ := by
    change Function.update (Function.update (Sum.elim _ _) _ _) _ (single p.output (cc (f (a,b))) p.output) = _
    rw [Fragment.update_right, single_set, single_nil, Fragment.update_left, single_self, io_set_row]
  rw [e₄] at h₄
  refine ⟨t₁+(t₂+(t₃+t₄)), ?_, Fragment.runs_hide (Fragment.runs_seq _ _ h₁
    (Fragment.runs_seq _ _ h₂ (Fragment.runs_seq _ _ hcall h₄)))⟩
  change t₁ ≤ 2*(7*(cb b).length+2*0+7) at ht₁
  change t₂ ≤ 2*(6*(ca a).length+5) at ht₂
  change t₄ ≤ 2*(4*(single p.output (cc (f (a,b))) p.output).length+3) at ht₄
  rw [single_self] at ht₄
  have hsize := p.size (a,b)
  simp only [pairClock, TimeBound.eval_add, TimeBound.eval_mul, TimeBound.eval_variable,
    TimeBound.eval_numeral, pairCode_length] at *
  omega

/-- Fixed-depth private expression evaluator, with binary result on the row register. -/
noncomputable def eval (d : ℕ) : Fragment IO := pairCall (Address.machine d).choose

/-- The time bound depends only on the fixed expression depth and the encoded input length. -/
noncomputable def evalClock (d : ℕ) : TimeBound := pairClock (Address.machine d).choose

/-- Evaluate the packed syntax tree in its original lexical environment. -/
theorem eval_run (d : ℕ) (e : CellSparse.NatExpr) (env : List ℕ) (out : List Bool)
    (hd : Address.depth e ≤ d) :
    ∃ t ≤ (evalClock d).eval ((Coding.code (Address.pack d e,env)).length+1),
      (eval d).Runs t (io (Coding.code (Address.pack d e)) (Coding.code env) out)
        (io (e.eval env).bits (Coding.code env) out) := by
  have h := pairCall_run (Address.machine d).choose (Address.pack d e) env out
  rw [Address.eval_pack e env hd] at h
  exact h

end CellMacro.Generator

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CellLoopIteration

/-! # Executing one repetition of a sparse private command block

The body stays in one persistent private stack. The current binary index is prepended to
a working copy of the enclosing environment, and the child sees only the copied body,
its extended environment, and the shared reverse-output stack.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace CellMacro.Generator.Loop

open VPVNP.RAMTape RationalHitting.StackLanguage

/-- Private registers of one active loop, independent of its trip count. -/
inductive Aux where
  | limit | remaining | index | callRow | callEnv | temp
  deriving DecidableEq

instance : Fintype Aux := derive_fintype% _

/-- Local and enclosing ports used by a loop dispatch. -/
abbrev Ports := IO ⊕ Aux

/-- Stack contents at boundaries inside a repeated invocation. -/
structure Frame where
  /-- Compact repeated command body. -/
  row : List Bool
  /-- Encoded enclosing counter list. -/
  env : List Bool
  /-- Emitted instructions in reverse bit order. -/
  out : List Bool
  /-- Expression staging register. -/
  limit : List Bool := []
  /-- Number of outstanding copies, in unary. -/
  remaining : List Bool := []
  /-- Binary ordinal of the current copy. -/
  index : List Bool := []
  /-- Body copy passed to the child. -/
  callRow : List Bool := []
  /-- Lexical environment passed to the child. -/
  callEnv : List Bool := []
  /-- Temporary copy of the index to frame. -/
  temp : List Bool := []

/-- Port interpretation at an actual loop boundary. -/
def Frame.store (f : Frame) : Stacks Ports
  | .inl .row => f.row
  | .inl .env => f.env
  | .inl .out => f.out
  | .inr .limit => f.limit
  | .inr .remaining => f.remaining
  | .inr .index => f.index
  | .inr .callRow => f.callRow
  | .inr .callEnv => f.callEnv
  | .inr .temp => f.temp

/-- Change one named stack, with the remaining contents kept verbatim. -/
def Frame.set (f : Frame) (k : Ports) (w : List Bool) : Frame :=
  match k with
  | .inl .row => {f with row := w}
  | .inl .env => {f with env := w}
  | .inl .out => {f with out := w}
  | .inr .limit => {f with limit := w}
  | .inr .remaining => {f with remaining := w}
  | .inr .index => {f with index := w}
  | .inr .callRow => {f with callRow := w}
  | .inr .callEnv => {f with callEnv := w}
  | .inr .temp => {f with temp := w}

theorem Frame.update_store (f : Frame) (k : Ports) (w : List Bool) :
    Function.update f.store k w = (f.set k w).store := by
  funext i
  rcases k with k | k <;> rcases i with i | i <;> cases k <;> cases i <;> simp [store,set]

/-- Child port routing at a loop iteration. -/
def childPorts : IO → Ports
  | .row => .inr .callRow
  | .env => .inr .callEnv
  | .out => .inl .out

private theorem childPorts_inj : Function.Injective childPorts := by
  intro i j h; cases i <;> cases j <;> simp_all [childPorts]

/-- A complete repeat body, down to deterministic stack instructions. -/
def iteration (child : Fragment IO) : Fragment Ports :=
  (Fragment.copyWord (.inl .row) (.inr .callRow)).seq <|
  (Fragment.copyWord (.inl .env) (.inr .callEnv)).seq <|
  (Fragment.copyWord (.inr .index) (.inr .temp)).seq <|
  (Fragment.prepend (.inr .temp) (.inr .callEnv)).seq <|
  (child.mount childPorts).seq <|
  (Fragment.erase (.inr .callEnv)).seq (Fragment.advance (.inr .index))

/-- The repeat body adds a linear allowance in the copied fields and binary index. -/
def overhead (body env : List Bool) (i : ℕ) : ℕ := 120*(body.length+env.length+i.bits.length+1)+120

/-- One iteration runs its child on the current index and leaves the next canonical index,
including at a binary carry. The saved body and all remaining iteration markers survive. -/
theorem iteration_run (child : Fragment IO) (body env out newOut remain : List Bool)
    (i : ℕ) {t : ℕ} (hchild : child.Runs t (io body (codeWord i.bits ++ env) out)
      (io [] (codeWord i.bits ++ env) newOut)) :
    let f : Frame := {row := body,env := env,out := out,remaining := remain,index := i.bits}
    ∃ d ≤ overhead body env i + t,
      (iteration child).Runs d f.store ({f with out := newOut, index := (i+1).bits}).store := by
  intro f
  let f₁ : Frame := {f with callRow := body}
  let f₂ : Frame := {f₁ with callEnv := env}
  let f₃ : Frame := {f₂ with temp := i.bits}
  let f₄ : Frame := {f₃ with temp := [], callEnv := codeWord i.bits ++ env}
  let f₅ : Frame := {f₄ with callRow := [], out := newOut}
  let f₆ : Frame := {f₅ with callEnv := []}
  obtain ⟨a,ha,ra⟩ := Fragment.copyWord_run (src := (Sum.inl IO.row : Ports)) (dst := .inr .callRow) (by simp) f.store
  rw [Frame.update_store] at ra
  obtain ⟨b,hb,rb⟩ := Fragment.copyWord_run (src := (Sum.inl IO.env : Ports)) (dst := .inr .callEnv) (by simp) f₁.store
  rw [Frame.update_store] at rb
  obtain ⟨c,hc,rc⟩ := Fragment.copyWord_run (src := (Sum.inr Aux.index : Ports)) (dst := .inr .temp) (by simp) f₂.store
  rw [Frame.update_store] at rc
  obtain ⟨d,hd,rd⟩ := Fragment.prepend_run (src := (Sum.inr Aux.temp : Ports)) (dst := .inr .callEnv) (by simp) f₃.store
  rw [Frame.update_store,Frame.update_store] at rd
  have re : (child.mount childPorts).Runs t f₄.store f₅.store := by
    apply child.runs_mount childPorts_inj hchild
    · intro k; cases k <;> rfl
    · intro k; cases k <;> rfl
    · intro k hk
      rcases k with k|k <;> cases k <;> first | rfl | exact (hk .out rfl).elim | exact (hk .row rfl).elim
  obtain ⟨g,hg,rg⟩ := Fragment.erase_run (.inr .callEnv) f₅.store
  rw [Frame.update_store] at rg
  obtain ⟨j,hj,rj⟩ := Fragment.advance_run (.inr .index) f₆.store i rfl
  rw [Frame.update_store] at rj
  refine ⟨a+(b+(c+(d+(t+(g+j))))), ?_, ?_⟩
  · simp only [Frame.store, f, f₁, f₂, f₃, f₄, f₅, List.length_nil, mul_zero, add_zero,
      List.length_append, codeWord_length] at ha hb hc hd hg
    unfold overhead
    omega
  · exact Fragment.runs_seq _ _ ra (Fragment.runs_seq _ _ rb (Fragment.runs_seq _ _ rc
      (Fragment.runs_seq _ _ rd (Fragment.runs_seq _ _ re (Fragment.runs_seq _ _ rg rj)))))

end CellMacro.Generator.Loop

end BorderVNP
end Computability
end OAI

end
