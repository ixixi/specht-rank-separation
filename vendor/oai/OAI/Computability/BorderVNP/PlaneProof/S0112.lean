module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports and adapted proofs for Lean 4.35.0. -/
public import OAI.Lean435GroupedPrivate
public import OAI.Computability.BorderVNP.PlaneProof.S0103
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0091
public import OAI.Computability.BorderVNP.PlaneProof.S0102
public import OAI.Computability.BorderVNP.PlaneProof.S0008
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0105
public import OAI.Computability.BorderVNP.PlaneProof.S0052

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.PackedHistoryBudget

/-! # Gate and guess budget for the compiled full Boolean history

Both the frame and its actual static input type are charged. The bound remains
uniform in the team count, in the computed leaf frames, and in the state
and profile bank formats at each height.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace PackedHistoryCircuit

open Filter Packing Shortening.Adaptive TeamScales VPVNP.VerifierNetwork

/-- Eventual strict cost bound on the actual compiled frame and its static profile pins. -/
def CompiledBudget (k b D Q : ℕ) (α τ growth γ : ℝ) : Prop :=
    ∃ ω : ℝ, 0 < ω ∧ ∀ A : ℝ, 0 ≤ A →
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, 1 ≤ r → (r : ℝ) ≤ 2^((n : ℝ)^ω) →
      let T := epochs τ n
      let cap := A * (r * (n : ℝ)^(9/10 : ℝ)) * (growth^T * width n α) * (logWidth r n : ℝ)^D
      ∀ (σ : Type) [Fintype σ] (W G : ℕ → Type) [∀ j, Fintype (W j)] [∀ j, Fintype (G j)]
        (step : Steps k (b*T) W G) (fs : Leaves k (Frame σ (W 0)) (b*T)) (L M U : ℕ),
        ((L+1 : ℕ) : ℝ) ≤ cap → (M : ℝ) ≤ cap → (U : ℝ) ≤ cap →
        everyLeaf (fun f : Frame σ (W 0) => f.size ≤ L) (b*T) fs →
        (∀ j (hj : j<b*T), (step j hj).size + (2*k+4) ≤ M) →
        (∀ j < b*T, Fintype.card (G j) ≤ U) →
        ((Q*(compile step (b*T) le_rfl fs).size + Fintype.card (Slot k G (b*T)) : ℕ) : ℝ) <
          r * (n : ℝ)^γ

/-- Any strictly larger exponent than the sparse resource exponent absorbs a fixed gate
serialization factor and the entire profile-word bank. -/
theorem eventually_compiled_history_below {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) (γ : ℝ)
    (hγ : 2*α+9/10+1/100+τ/2000 < γ) : CompiledBudget k b D Q α τ growth γ := by
  let β := (2*α+9/10+1/100+τ/2000+γ)/2
  have hβ : 2*α+9/10+1/100+τ/2000 < β := by dsimp [β]; linarith
  have hβγ : β < γ := by dsimp [β]; linarith
  obtain ⟨ω,hω,work⟩ := eventually_historyTreeCost_below b D hα hτ hτ' hk hteams hg hgrowth β hβ
  refine ⟨ω,hω,fun A hA => ?_⟩
  filter_upwards [work A hA, eventually_rpow_gap hβγ (Q+1)] with n htree hgap
  intro r hr hmax T cap σ _ W G _ _ step fs L M U hL hM hU hf hm hu
  have hs := compile_size step (b*T) le_rfl fs L M hf hm
  have hc := slot_card_le k G (b*T) U hu
  have hx : ((compile step (b*T) le_rfl fs).size : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hs : ((compile step (b*T) le_rfl fs).size : ℝ) ≤ historyTreeCost k (L+1) M (b*T)).trans_lt
      (htree r hr hmax (L+1) M hL hM)
  have hy : (Fintype.card (Slot k G (b*T)) : ℝ) < r*(n:ℝ)^β :=
    (by exact_mod_cast hc : (Fintype.card (Slot k G (b*T)) : ℝ) ≤ historyTreeCost k 0 U (b*T)).trans_lt
      (htree r hr hmax 0 U (by simpa using (Nat.cast_nonneg (L+1)).trans hL) hU)
  push_cast
  calc
    _ < (Q:ℝ)*(r*(n:ℝ)^β) + r*(n:ℝ)^β :=
      add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hx.le (Nat.cast_nonneg _)) hy
    _ = r*((Q+1)*(n:ℝ)^β) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hgap (Nat.cast_nonneg _)

/-- The public frame and all guessed count bits fit below exponent 0.92, leaving room for the native traversal in Proposition 7.2(ii). -/
theorem eventually_compiled_history_92 {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (92/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

/-- The compiled history also fits the block scheduler allowance at exponent 0.95. -/
theorem eventually_compiled_history {α τ growth : ℝ} {k : ℕ} (b D Q : ℕ)
    (hα : α < 1/1000) (hτ : 0 < τ) (hτ' : τ < α/100) (hk : 0 < k)
    (hteams : τ * Real.logb 2 (k^b : ℕ) ≤ α) (hg : 1 ≤ growth)
    (hgrowth : τ * Real.logb 2 growth ≤ α/10) : CompiledBudget k b D Q α τ growth (95/100) :=
  eventually_compiled_history_below b D Q hα hτ hτ' hk hteams hg hgrowth _ (by linarith)

end PackedHistoryCircuit

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAAddressFit

/-! # Arithmetic fit at the physical routing addresses

These tests refer to the sizes of the public tables and the physical memory
positions, and do not quantify over machine traces.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

private theorem readFrameSafe {w : ℕ} (d : Reg) (f : Word 8) (pub : Arg → ℕ) (mem : ℕ → ℕ)
    (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w pub mem s ↔ pub 0 + f.val < 2^w := by
  simp (config := { decide := true }) [readFrame, Code.block, Code.safeReadOnly, Code.evalNat,
    addressOpFits]
  omega

/-- Fitting the stride, the frame, and the final physical address suffices for
every intermediate arithmetic operation and the positive link divisor. -/
theorem physicalAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (frameRoom : pub 0 + 4 < 2^w) (teamsPos : 0 < frameField pub mem 1)
    (linkPos : 0 < frameField pub mem 4) (distinct : s 30 ≠ frameField pub mem 0)
    (strideRoom : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w)
    (addrRoom : physicalBitAddress (frameField pub mem 0) (frameField pub mem 1) (frameField pub mem 3)
      (frameField pub mem 4) (s 30) (s 31) < 2^w) :
    physicalAddress.safeReadOnly w pub mem s := by
  have nonzero : w ≠ 0 := by rintro rfl; simp at frameRoom
  by_cases side : s 30 < frameField pub mem 0 <;>
    simp (config := { decide := true }) [physicalAddress, Code.block, Code.safeReadOnly, readFrameSafe,
      readFrameFixed, Code.evalNat, addressOp, addressOpFits, side] <;>
    simp only [physicalBitAddress, side, ite_true, ite_false] at addrRoom <;>
    rw [Nat.mul_comm 2, Nat.add_comm (frameField pub mem 3 * 2)] at strideRoom addrRoom <;>
    omega

/-- Physical word-space assumptions for a single two-hop table lookup. -/
structure LegRoom (w : ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop where
  /-- The frame contains the ordered-leg total directory field. -/
  frame : pub 0 + 18 < 2^w
  /-- At least one team. -/
  teamsPos : 0 < frameField pub mem 1
  /-- Positive processor exterior width. -/
  linkPos : 0 < frameField pub mem 4
  /-- The partner computed for this call differs from the local team. -/
  distinct : (if frameField pub mem 0 = u then v else u) ≠ frameField pub mem 0
  /-- The two literal-width fields and all exterior fields fit in one word. -/
  stride : 2 * frameField pub mem 3 + (frameField pub mem 1 - 1) * frameField pub mem 4 < 2^w
  /-- Address of the accessed prefix table entry. -/
  triple : tripleIndex (frameField pub mem 17) (frameField pub mem 1) u v y < 2^w
  /-- Address of the accessed reverse total if this is the reverse orientation. -/
  pair : v < u → pairIndex (frameField pub mem 18) (frameField pub mem 1) v u < 2^w
  /-- The bit offset including broadcast, direction and preceding partners. -/
  position : legPosition pub mem u v y q < 2^w
  /-- The final word address in actual processor initialization memory. -/
  address : routedAddress pub mem u v y q < 2^w

/-- Physical array space, the fitted block position and fitted final address give
all no-wrap and division checks in the compiled leg address program. -/
theorem legAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (room : LegRoom w pub mem (s 32) (s 33) (s 34) (s 35)) :
    legAddress.safeReadOnly w pub mem s := by
  obtain ⟨frame,teamsPos,linkPos,distinct,stride,triple,pair,position,address⟩ := room
  have mulBound : s 32 * frameField pub mem 1 + s 33 ≤
      (s 32 * frameField pub mem 1 + s 33) * frameField pub mem 1 :=
    Nat.le_mul_of_pos_right _ teamsPos
  by_cases reverse : s 33 < s 32 <;> by_cases localEnd : frameField pub mem 0 = s 32 <;>
    simp (config := { decide := true }) [legAddress, Code.block, readFrameSafe, readFrameFixed,
      Code.safeReadOnly, Code.evalNat, pairAddress, tripleAddress, addressOpFits, addressOp, reverse, localEnd] <;>
    simp only [tripleIndex, pairIndex, legPosition, routedAddress, reverse, localEnd, ite_true, ite_false,
      add_zero, true_implies, false_implies] at distinct triple pair position address
  all_goals repeat' first | apply physicalAddress_safe | apply And.intro
  all_goals first | assumption | omega | (simp (config := { decide := true }); first | assumption | rwa [localEnd])

/-- The positive relay period and fitted team count keep the quotient and both
ordinal skips in range. The selected leg then satisfies its own space checks. -/
theorem endpointAddress_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (teams : 2 < frameField pub mem 1) (fits : frameField pub mem 1 < 2^w)
    (room : LegRoom w pub mem (frameField pub mem 0)
      (endpointRelay (frameField pub mem 1) (frameField pub mem 0) (s 30) (s 31)) (s 30)
      (s 31 / (frameField pub mem 1 - 2))) :
    endpointAddress.safeReadOnly w pub mem s := by
  have frame := room.frame
  have nonzero : w ≠ 0 := by rintro rfl; simp at frame
  have modBound := Nat.mod_lt (s 31) (by omega : 0 < frameField pub mem 1 - 2)
  by_cases side : frameField pub mem 0 < s 30
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < frameField pub mem 0 <;>
      by_cases second : Routing.skip (frameField pub mem 0) (s 31 % (frameField pub mem 1 - 2)) < s 30 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_left side.le, max_eq_right side.le, Routing.skip, first, second,
        ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room
  · by_cases first : s 31 % (frameField pub mem 1 - 2) < s 30 <;>
      by_cases second : Routing.skip (s 30) (s 31 % (frameField pub mem 1 - 2)) < frameField pub mem 0 <;>
      simp only [Routing.skip, first, ite_true, ite_false] at second <;>
      simp (config := { decide := true }) [endpointAddress, Code.block, readFrameSafe, readFrameFixed,
        Code.evalNat, Code.safeReadOnly, skipRegister, addressOp, addressOpFits, side, first, second] <;>
      simp only [endpointRelay, min_eq_right (le_of_not_gt side), max_eq_left (le_of_not_gt side), Routing.skip,
        first, second, ite_true, ite_false] at room
    all_goals repeat' first | apply legAddress_safe | apply And.intro
    all_goals first | omega | simpa (config := { decide := true }) using room

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPartnerLoop

/-! # Checking all incident partners in the native routing program

Each outer iteration skips the local team, runs the supplied check on any other team, and
increments the physical partner register. The forward estimate and the converse below apply to
the same instruction loop, even when a partner's check rejects. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Completeness, time, and soundness of the check at one incident partner. -/
structure PartnerCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (teams team cost : ℕ) (c : Code) (Inv : Bank w → Prop) (ok : ℕ → Prop) : Prop where
  /-- A valid block passes within the declared allowance. -/
  complete : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ok i →
    ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ cost ∧ Inv t ∧ t 11 = s 11
  /-- A returning block has passed the test on its actual physical input. -/
  sound : ∀ i < teams, i ≠ team → ∀ s, Inv s → (s 11).val = i → ∀ {es t mt},
    Runs pub macros c s m es t mt → mt = m ∧ Inv t ∧ t 11 = s 11 ∧ ok i

/-- The partner counter is independent of the persistent setup registers. -/
structure PartnerRegs (teams team : ℕ) (Inv : Bank w → Prop) : Prop where
  /-- Increment register, local team and total team count. -/
  values : ∀ s, Inv s → (s 1).val = 1 ∧ (s 2).val = team ∧ (s 3).val = teams
  /-- Overwriting the loop counter preserves the persistent setup. -/
  counter : ∀ s, Inv s → ∀ v, Inv (Function.update s 11 v)

/-- The literal outer loop, including the branch which skips the caller. -/
def partnerLoop (other : Code) : Code :=
  .whileLt 11 3 (.seq (.ifEq 11 2 .nop other) (.binary .add 11 11 1))

/-- Recover the actual branch of a register equality test. -/
theorem Runs.splitEq {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {x y : Reg} {a b : Code} {s m es t mt} (r : Runs pub macros (.ifEq x y a b) s m es t mt) :
    ∃ fs, es = tick w :: fs ∧ Runs pub macros (if s x = s y then a else b) s m fs t mt := by
  cases r with
  | atom ha _ _ => cases ha
  | ifEq h => exact ⟨_,rfl,h⟩

variable {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
  {R u cost : ℕ} {Inv : Bank w → Prop} {ok : ℕ → Prop} {c : Code}

private theorem increment_partner (ctx : PartnerRegs R u Inv) {s : Bank w} (hs : Inv s)
    (hlt : (s 11).val < R) :
    ∃ t, Runs pub macros (.binary .add 11 11 1) s m [tick w] t m ∧ Inv t ∧
      (t 11).val = (s 11).val + 1 := by
  let t := Function.update s 11 (PrivateRAM.BinaryOp.eval .add (s 11) (s 1))
  have hv := ctx.values s hs
  have hR : R < 2^w := hv.2.2 ▸ (s 3).isLt
  refine ⟨t,Runs.localStep m rfl rfl,ctx.counter s hs _,?_⟩
  simp only [t, Function.update_self, PrivateRAM.BinaryOp.eval, Fin.val_add, hv.1]
  exact Nat.mod_eq_of_lt (by omega)

/-- Every valid incident block gives a returning native loop with a linear per-partner budget. -/
theorem partnerLoop_complete (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    (good : ∀ i < R, i ≠ u → ok i) (s : Bank w) (hs : Inv s) (hle : (s 11).val ≤ R) :
    ∃ es t, Runs pub macros (partnerLoop c) s m es t m ∧
      traceCost es ≤ (R-(s 11).val)*(cost+4)+1 ∧ Inv t ∧ (t 11).val = R := by
  have hv := ctx.values s hs
  by_cases hlt : (s 11).val < R
  · have hlt' : s 11 < s 3 := show (s 11).val < (s 3).val by omega
    have branch : ∃ es t, Runs pub macros (.ifEq 11 2 .nop c) s m es t m ∧
        traceCost es ≤ cost+2 ∧ Inv t ∧ t 11 = s 11 := by
      by_cases he : s 11 = s 2
      · have hn : Runs pub macros .nop s m [tick w] s m := Runs.localStep m rfl rfl
        refine ⟨_,s,Runs.ifEq (by simpa [he] using hn),?_,hs,rfl⟩
        change 2 ≤ cost+2
        omega
      · have hu : (s 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨es,t,r,hb,ht,hc⟩ := check.complete _ hlt hu s hs rfl (good _ hlt hu)
        refine ⟨_,t,Runs.ifEq (by simpa [he] using r),?_,ht,hc⟩
        change 1 + traceCost es ≤ cost+2
        omega
    obtain ⟨bs,v,b,hb,hv',hc⟩ := branch
    obtain ⟨z,r,hz,he⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx hv' (hc ▸ hlt)
    rw [hc] at he
    obtain ⟨fs,t,rr,hr,ht,ho⟩ := partnerLoop_complete ctx check good z hz (by omega)
    refine ⟨_,t,Runs.whileStep hlt' (b.seq r) rr,?_,ht,ho⟩
    change 1 + traceCost ((bs ++ [tick w]) ++ fs) ≤ _
    simp only [traceCost, VPVNP.RAMBuckets.cost_append] at *
    have hn : R-(s 11).val = R-(z 11).val+1 := by omega
    rw [hn,Nat.add_mul,one_mul]
    change 1 + (_ + 1 + _) ≤ _
    omega
  · exact ⟨_,s,Runs.whileDone (show ¬ (s 11).val < (s 3).val by omega),
      by change 1 ≤ _; omega,hs,by omega⟩
termination_by R-(s 11).val
decreasing_by have := congrArg Fin.val hc; omega

/-- At normal return every incident partner was checked, including the last one. -/
theorem partnerLoop_sound (ctx : PartnerRegs R u Inv)
    (check : PartnerCheck pub macros m R u cost c Inv ok)
    {s : Bank w} (hs : Inv s) (start : (s 11).val = 0) {es t mt}
    (run : Runs pub macros (partnerLoop c) s m es t mt) :
    mt = m ∧ Inv t ∧ (t 11).val = R ∧ ∀ i < R, i ≠ u → ok i := by
  let Acc (z : Bank w) (mz : Memory w) := mz = m ∧ Inv z ∧ (z 11).val ≤ R ∧
    ∀ i < (z 11).val, i ≠ u → ok i
  have step : ∀ {z mz es z' mz'}, Acc z mz → z 11 < z 3 →
      Runs pub macros (.seq (.ifEq 11 2 .nop c) (.binary .add 11 11 1)) z mz es z' mz' →
      Acc z' mz' := by
    rintro z mz bs z' mz' ⟨hm,hi,hmax,hprev⟩ hlt body
    subst mz
    have hv := ctx.values z hi
    have hj : (z 11).val < R := hv.2.2 ▸ hlt
    obtain ⟨v,mv,a,b,_,r₁,r₂⟩ := Runs.seq_iff.mp body
    obtain ⟨fs,_,branch⟩ := r₁.splitEq
    have done : mv = m ∧ Inv v ∧ v 11 = z 11 ∧ ((z 11).val ≠ u → ok (z 11).val) := by
      by_cases he : z 11 = z 2
      · rw [ite_eq_left he] at branch
        have hn : Runs pub macros .nop z m [tick w] z m := Runs.localStep m rfl rfl
        obtain ⟨_,hv₁,hm₁⟩ := branch.unique_of_deterministic rfl hn
        subst v
        subst mv
        exact ⟨rfl,hi,rfl,fun h => (h ((congrArg Fin.val he).trans hv.2.1)).elim⟩
      · rw [ite_eq_right he] at branch
        have hu : (z 11).val ≠ u := fun h => he (Fin.ext (h.trans hv.2.1.symm))
        obtain ⟨hm,ht,hc,hok⟩ := check.sound _ hj hu z hi rfl branch
        exact ⟨hm,ht,hc,fun _ => hok⟩
    obtain ⟨hmv,ht,hc,hok⟩ := done
    subst mv
    obtain ⟨v',inc,hv',hnext⟩ := increment_partner (pub := pub) (macros := macros) (m := m)
      ctx ht (hc ▸ hj)
    obtain ⟨_,hz',hmz'⟩ := r₂.unique_of_deterministic rfl inc
    subst z'
    subst mz'
    rw [hc] at hnext
    refine ⟨rfl,hv',by omega,?_⟩
    intro i hil hu
    by_cases he : i = (z 11).val
    · subst i; exact hok hu
    · exact hprev i (by omega) hu
  obtain ⟨⟨hm,hv,hmax,all⟩,exit⟩ := run.while_invariant 11 3 _ Acc step rfl
    ⟨rfl,hs,by omega,by simp [start]⟩
  have hr := (ctx.values t hv).2.2
  have hn : (t 11).val = R := by change ¬ (t 11).val < (t 3).val at exit; omega
  exact ⟨hm,hv,hn,hn ▸ all⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingOffsets

/-! # The first unused position of an incident routing block

The padding scan begins after the broadcast header and the two directed legs.
Its initialization reads the occupied lengths from two row-major table entries.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- The ten statements preceding the inner padding scan in the non-self branch. -/
def paddingStartSteps : List Code := [
  pairAddress 13 2 11 3 19, .load 16 13, pairAddress 13 11 2 3 19, .load 17 13,
  .binary .add 10 6 16, .ifLt 10 6 .reject .nop,
  .binary .add 18 10 17, .ifLt 18 10 .reject .nop, .copy 10 18, .ifLt 7 10 .reject .nop]

/-- Execute the two table reads and all three capacity checks. -/
def paddingStartBlock : Code := .block paddingStartSteps

/-- Header length followed by the forward and reverse leg lengths at this partner. -/
def paddingOffset (mem : ℕ → ℕ) (s : Reg → ℕ) : ℕ :=
  s 6 + mem (pairIndex (s 19) (s 3) (s 2) (s 11)) +
    mem (pairIndex (s 19) (s 3) (s 11) (s 2))

/-- The table lookups and arithmetic all fit in the word, and every rejection
test falls through, when the two legs fit in the incident block. -/
theorem paddingStart_safe {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (forwardRoom : pairIndex (s 19) (s 3) (s 2) (s 11) < 2^w)
    (reverseRoom : pairIndex (s 19) (s 3) (s 11) (s 2) < 2^w)
    (fits : paddingOffset mem s ≤ s 7) (blockRoom : s 7 < 2^w) :
    paddingStartBlock.safeReadOnly w pub mem s := by
  simp only [paddingOffset, pairIndex] at forwardRoom reverseRoom fits
  simp (config := { decide := true }) [paddingStartBlock, paddingStartSteps, Code.block, pairAddress,
    Code.safeReadOnly, Code.evalNat, addressOp, addressOpFits]
  omega

private theorem guard_eval (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (a b : Reg) :
    (Code.ifLt a b .reject .nop).evalNat pub mem s = s := by
  by_cases h : s a < s b <;> simp [Code.evalNat, h]

/-- The resulting cursor points to the first position outside the header and both legs. -/
theorem paddingStart_cursor (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    paddingStartBlock.evalNat pub mem s 10 = paddingOffset mem s := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, addressOp, paddingOffset, pairIndex]

/-- Every register other than the address, two loaded widths, cursor, and temporary
sum retains its incoming value. -/
theorem paddingStart_preserves (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg)
    (h10 : i ≠ 10) (h13 : i ≠ 13) (h16 : i ≠ 16) (h17 : i ≠ 17) (h18 : i ≠ 18) :
    paddingStartBlock.evalNat pub mem s i = s i := by
  simp only [paddingStartBlock, paddingStartSteps, Code.block, pairAddress, Code.evalNat.eq_7, guard_eval]
  simp (config := { decide := true }) [Code.evalNat, h10, h13, h16, h17, h18]

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableModel

/-! # Allocated arrays and their mathematical scheduling image

The input frame names all six disjoint address intervals. Transmission records use seven
words. The scheduler reads their kind, endpoints, and width. The remaining fields describe
payload locations and are left untouched. The output width table is upper triangular and
the ordinal of a record is the prefix width of its endpoint pair.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- Memory intervals occupied by the scheduler. -/
inductive TableArray where
  | frame | records | widths | offsets | used | ordinals
  deriving DecidableEq

/-- Addresses and dimensions carried by the packed scheduling frame. -/
structure TableLayout where
  /-- Base of the public frame. -/
  frame : ℕ
  /-- Number of physical teams. -/
  teams : ℕ
  /-- Number of transmission records. -/
  count : ℕ
  /-- Base of the array of seven-word transmission records. -/
  records : ℕ
  /-- Base of the square table of pair widths. -/
  widths : ℕ
  /-- Base of the cubic table of partner offsets. -/
  offsets : ℕ
  /-- Base of the square table of oriented leg totals. -/
  used : ℕ
  /-- Base of the transmission record prefix ordinals. -/
  ordinals : ℕ

/-- Initial address of an allocated interval. -/
def TableLayout.base (l : TableLayout) : TableArray → ℕ
  | .frame => l.frame
  | .records => l.records
  | .widths => l.widths
  | .offsets => l.offsets
  | .used => l.used
  | .ordinals => l.ordinals

/-- Number of words occupied by the corresponding interval. -/
def TableLayout.length (l : TableLayout) : TableArray → ℕ
  | .frame => 21
  | .records => 7*l.count
  | .widths | .used => l.teams^2
  | .offsets => l.teams^3
  | .ordinals => l.count

/-- Membership in the allocated half-open interval, using ordinary word addresses. -/
def TableLayout.contains (l : TableLayout) (a : TableArray) (i : ℕ) : Prop :=
  l.base a ≤ i ∧ i < l.base a+l.length a

/-- The six intervals are disjoint and addressable, including the square loop bound
stored as a word and the positive relay period `teams-2`. -/
structure TableLayout.Allocated (l : TableLayout) (w : ℕ) : Prop where
  /-- At least three teams are available. -/
  teamCount : 2 < l.teams
  /-- The squared team count itself fits a register. -/
  square : l.teams^2 < 2^w
  /-- Every occupied address fits an unsigned word. -/
  fits : ∀ a, l.base a + l.length a ≤ 2^w
  /-- Distinct arrays occupy disjoint intervals. -/
  separate : ∀ a b i, a ≠ b → l.contains a i → ¬ l.contains b i

/-- Public transmission columns accessed during schedule construction. -/
structure TableRow where
  /-- Kind zero or one. -/
  kind : ℕ
  /-- First team endpoint. -/
  first : ℕ
  /-- Second team endpoint. -/
  second : ℕ
  /-- The number of wire bits carried by this record. -/
  width : ℕ

/-- Register values shared by the setup and the scheduling loops. -/
def TableLayout.regValue (l : TableLayout) : ℕ → ℕ
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => l.teams | 4 => l.teams*l.teams | 5 => l.teams-2
  | 6 => l.records | 7 => l.count | 8 => l.widths | 9 => l.offsets | 10 => l.used
  | 11 => l.ordinals | 12 => 7 | _ => 0

/-- The thirteen persistent configuration registers have their declared contents. -/
def TableLayout.ready (l : TableLayout) (s : NatState) : Prop :=
  ∀ j : Reg, j.val ≤ 12 → s.reg j = l.regValue j.val

/-- Straight-line code writing only scratch registers preserves the scheduling configuration. -/
theorem TableLayout.ready_fixed {l : TableLayout} {z : NatState} (h : l.ready z)
    {c : Code} (hc : c.protects 13 = true) (pub : Arg → ℕ) : l.ready (c.fixedEval pub z) := by
  intro j hj
  exact (c.fixedEval_protected pub z hc j (by omega)).trans (h j hj)

/-- The frame slot values loaded by the scheduler. -/
def TableLayout.frameFields (l : TableLayout) (mem : ℕ → ℕ) : Prop :=
  mem (l.frame+1) = l.teams ∧ mem (l.frame+12) = l.records ∧ mem (l.frame+13) = l.count ∧
  mem (l.frame+16) = l.widths ∧ mem (l.frame+17) = l.offsets ∧ mem (l.frame+18) = l.used ∧
  mem (l.frame+20) = l.ordinals

/-- Contents of the four columns of the transmission record used by the public pass. -/
def TableLayout.recordsMatch (l : TableLayout) (row : ℕ → TableRow) (mem : ℕ → ℕ) : Prop :=
  ∀ i < l.count, let b := 7*i+l.records
    mem b = (row i).kind ∧ mem (b+1) = (row i).first ∧
      mem (b+2) = (row i).second ∧ mem (b+3) = (row i).width

/-- Row-major unordered pair key, always in the upper triangle. -/
def TableLayout.pairKey (l : TableLayout) (u v : ℕ) : ℕ := min u v*l.teams+max u v

/-- Width contributed to a specific pair by a prefix of the descriptor table. -/
def TableLayout.pairWidth (l : TableLayout) (row : ℕ → TableRow) (i key : ℕ) : ℕ :=
  ∑ j ∈ range i, if (row j).first ≠ (row j).second ∧ l.pairKey (row j).first (row j).second = key
    then (row j).width else 0

/-- The starting ordinal assigned to a transmission interval by the public pass. -/
def TableLayout.ordinal (l : TableLayout) (row : ℕ → TableRow) (i : ℕ) : ℕ :=
  if (row i).first = (row i).second then 0 else l.pairWidth row i (l.pairKey (row i).first (row i).second)

/-- One partner's length on an oriented leg, from the actual round-robin schedule. -/
def TableLayout.partnerLength (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  if h : u < l.teams ∧ v < l.teams ∧ j < l.teams then
    Routing.scheduledLength ⟨u,h.1⟩ ⟨j,h.2.2⟩ ⟨v,h.2.1⟩ (l.pairWidth row l.count (l.pairKey u j))
  else 0

/-- Offset of partner `j`, or total length at the terminal index `j=teams`. -/
def TableLayout.legPrefix (l : TableLayout) (row : ℕ → TableRow) (u v j : ℕ) : ℕ :=
  ∑ k ∈ range j, l.partnerLength row u v k

/-- Well-formed public endpoint descriptors with addressable total widths. -/
structure TableLayout.RowsFit (l : TableLayout) (w : ℕ) (row : ℕ → TableRow) : Prop where
  /-- All records have a valid kind and two in-range endpoints. -/
  labels : ∀ i < l.count, (row i).kind < 2 ∧ (row i).first < l.teams ∧ (row i).second < l.teams
  /-- Sum of every recorded width fits in one word. -/
  widths : (∑ i ∈ range l.count, (row i).width) < 2^w

/-- A stored index has the form base plus an offset within the corresponding array. -/
theorem TableLayout.contains_offset (l : TableLayout) {a : TableArray} {i : ℕ} (hi : i < l.length a) :
    l.contains a (l.base a+i) := ⟨Nat.le_add_right .., Nat.add_lt_add_left hi _⟩

/-- Prefix pair width is at most the sum of the original widths, independent of the number
of represented bits. -/
theorem TableLayout.pairWidth_le_sum (l : TableLayout) (row : ℕ → TableRow) {i : ℕ}
    (hi : i ≤ l.count) (key : ℕ) : l.pairWidth row i key ≤ ∑ j ∈ range l.count, (row j).width :=
  (Finset.sum_le_sum fun j _ => by split <;> omega).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hi) fun _ _ _ => Nat.zero_le _)

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueSignedBranch

/-!
# The boundary row for the signed family at a nonsingular arithmetic place

The power and nonzero pin are chosen at the branch before the physical
layouts, literals, and input pins. A place above the prescribed full table
coefficients supplies the Laurent specialization of every row.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Diagonal

open Residue ResidueBox ResiduePins Residue.JetRing Branch Module MvPolynomial IsLocalRing
open scoped Classical BigOperators

variable {Pin Wire Proc β E K : Type*} [Fintype Wire] [Fintype Proc] [Fintype β]
  [Field E] [Fintype E] [Field K] [Algebra E K] [Algebra (Polynomial E) K]
  [IsScalarTower E (Polynomial E) K] [Algebra (FractionRing (Polynomial E)) K]
  [IsScalarTower (Polynomial E) (FractionRing (Polynomial E)) K]
  (V : ValuationSubring K) [IsDiscreteValuationRing V] (p : ℕ) [Fact p.Prime]
  [CharP V p] [CharP (ResidueField V) p] [Finite (ResidueField V)]
  [CharP E p] [Algebra (ZMod p) E] [Algebra (ZMod p) K]

/-- Prime-field scalar action used to read the finite residue field. -/
noncomputable local instance residueScalars : Algebra (ZMod p) (ResidueField V) := ZMod.algebra _ _

/-- Quantitative residue action on the signed physical contraction, using the actual
finite-field chart equations and the original regularity/nonunit conditions at the place. -/
theorem signed_branch_rows (π : V) (hπ : Irreducible π) (t : Kˣ)
    (ht : (t : K) = algebraMap (Polynomial E) K Polynomial.X) (h0 : (t : K) ∈ V.nonunits)
    (k s : ℕ) (e : Fin (k+1) × Bool ≃ Fin (2*(k+1))) (x : Fin (parameterCount (2*(k+1)) k s) → K)
    (hgen : IntermediateField.adjoin (FractionRing (Polynomial E)) (Set.range x) = ⊤)
    (g : Fin (parameterCount (2*(k+1)) k s) →
      MvPolynomial (Option (Fin (parameterCount (2*(k+1)) k s))) E)
    (hg : ∀ i, eval₂Hom (algebraMap E K) (fun j => j.elim (t : K) x) (g i) = 0)
    (hJ : (chartJacobian (algebraMap E K) (fun j => j.elim (t : K) x) g).det ≠ 0)
    (B : Basis β (ZMod p) E) (L : ℕ) (hL : Fintype.card Proc * (2*k+1) ≤ L)
    (hy : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) ∈ V)
    (hc : ∀ a, eval₂ (algebraMap E K) x (numberedTable E _ k s a) -
      algebraMap (ZMod p) K (coeffVector (k+1)
        (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1)))) a) ∈ V.nonunits) :
    let h := parameterCount (2*(k+1)) k s
    let S := ∑ j, (g j).totalDegree
    let H := radius L S
    ∃ u > 0, p^u ≤ Fintype.card E * max (chartBoxPoleBudget h H S) 1 ∧ (∀ a : E, a ^ (p^u) = a) ∧
      ∃ Ω : Index β (Fin h) H → ZMod p, (∃ j, Ω j ≠ 0) ∧
        ∀ (layout : Proc → Fin (k+1) → InputSlot Pin Wire) (pins : Pin → Bool) (i : Index β (Fin h) H),
        ∑ j, pinEntry (entryWeight p B H (p^u) (pow_pos (Fact.out : p.Prime).pos u) g)
          i j (numberedSubstituted E k s e layout pins) * Ω j =
          (signedContraction layout pins : ZMod p) * Ω i := by
  intro h S H
  let ρ := branchLaurentExpansion p π hπ K
  let φ := ρ.comp (algebraMap E K)
  let v := ρ ∘ x
  let c := coeffVector (k+1) (map (Int.castRingHom (ZMod p)) (rename e (Pstar (k+1))))
  have hout (a) : 0 ≤ (eval₂Hom φ v (numberedTable E _ k s a)).order ∧
      (eval₂Hom φ v (numberedTable E _ k s a)).coeff 0 = algebraMap (ZMod p) (ResidueField V) (c a) := by
    have ha := completed_prime_output V p π hπ (c a) (hy a) (hc a)
    have hm := map_eval₂Hom (algebraMap E K) x ρ (numberedTable E _ k s a)
    change 0 ≤ (ρ (eval₂Hom (algebraMap E K) x _)).order ∧
      (ρ (eval₂Hom (algebraMap E K) x _)).coeff 0 = _ at ha
    rw [hm] at ha
    exact ha
  obtain ⟨_, u, hu, _, hbound, hfix, hΩ, ha⟩ := quantitative_residue_pins V p π hπ t ht h0 x hgen g hg hJ B L
  refine ⟨u, hu, hbound, hfix, _, hΩ, ?_⟩
  intro layout pins i
  exact numbered_signed_pinRow p k s e φ v B H L (p^u) (pow_pos (Fact.out : p.Prime).pos u)
    g _ ha layout pins hL (fun a => (hout a).1) (fun a => (hout a).2) i

end Diagonal

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.BranchCurveEvaluation

/-!
# The affine equations on the constructed function field

The same parameter in the base field and in the evaluated affine coordinates
gives the original polynomial equations and their Jacobian on the branch.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open MvPolynomial Residue.JetRing

variable {K L σ : Type*} [Field K] [Field L]

/-- The generic row is the coefficient embedding of the equation with its
distinguished variable transferred to the univariate coefficient ring. -/
theorem genericRow_parameter (p : MvPolynomial (Option σ) K) :
    genericRow p = map (algebraMap (Polynomial K) (DeformationField K)) (optionEquivRight K σ p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simp only [genericRow, eval₂Hom_C, RingHom.comp_apply, optionEquivRight_C, map_C]
    exact congrArg C (IsScalarTower.algebraMap_apply K (Polynomial K) (DeformationField K) c)
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    rw [map_mul, hp, map_mul, map_mul]
    cases j <;> simp only [genericRow, eval₂Hom_X', optionEquivRight_X_none,
      optionEquivRight_X_some, Option.elim_some, Option.elim_none, map_X, map_C]

/-- Evaluating a generic row in any extension of the rational parameter field
agrees with ordinary evaluation of the full affine equation. -/
theorem genericRow_eval [Algebra (DeformationField K) L] (x : σ → L) (p : MvPolynomial (Option σ) K) :
    let φ := (algebraMap (DeformationField K) L).comp (algebraMap (Polynomial K) (DeformationField K))
    aeval x (genericRow p) = eval₂Hom (φ.comp Polynomial.C) (fun i => i.elim (φ Polynomial.X) x) p := by
  intro φ
  rw [genericRow_parameter, aeval_def, eval₂_map]
  exact eval_parameter_coefficients φ x p

/-- The chart parameter and original affine parameters satisfy the equations
with invertible Jacobian in the function field of the constructed branch. -/
theorem branch_affine_equations {h : ℕ} {I : Type*} {Y : I → MvPolynomial (Fin h) K}
    {c : I → K} {g : Fin h → MvPolynomial (Option (Fin h)) K}
    (B : GeometricBranch Y c (fun i => genericRow (g i))) :
    let φ := (algebraMap (DeformationField K) B.L).comp (algebraMap (Polynomial K) (DeformationField K))
    let v := eval₂Hom (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x)
    (∀ i, v (g i) = 0) ∧ v (boxJacobian g) ≠ 0 := by
  intro φ v
  have ev (p : MvPolynomial (Option (Fin h)) K) : aeval B.x (genericRow p) = v p :=
    genericRow_eval B.x p
  refine ⟨fun i => (ev _).symm.trans (B.root i), ?_⟩
  change eval₂Hom _ _ (boxJacobian g) ≠ 0
  rw [eval_boxJacobian]
  have mat : chartJacobian (φ.comp Polynomial.C) (fun i : Option (Fin h) => i.elim (φ Polynomial.X) B.x) g =
      Matrix.of fun i j => aeval B.x (pderiv j (genericRow (g i))) := by
    ext i j
    change v (pderiv (some j) (g i)) = aeval B.x (pderiv j (genericRow (g i)))
    rw [← ev, genericRow_parameter, genericRow_parameter, pderiv_map, parameter_pderiv]
  rw [mat]
  exact B.jacobian

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.PackedCellAddressStarts

/-! # Public prefix words are the compact absolute bank addresses -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Packing.CellAddressPhysical

open Crossing CellAddresses CellAddressCircuit ParseBatchSort Function
openGroupedPrivate OAI.Computability.BorderVNP.PlaneProof.S0105 (row_key_width)
open scoped Classical

variable {D s m n C d k w : ℕ} {P : Type*} [Fintype P] {bits : P → ℕ} (N : Network D P bits)
variable (cell : N.Site → Fin C) (aux : N.Site → ℕ) (siteID : N.Site ↪ Fin s)
variable (edgeID : N.Edge ↪ Fin m) (portID : P ↪ Fin n)
variable {σ : Type*} [Fintype σ] (F : Fields s m n C d k w σ) (c : Fin C)

omit [Fintype P] in
private theorem guessOrd (e : N.InsideEdge cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inl e)))).val = (edgeID e.val).val := rfl

omit [Fintype P] in
private theorem siteOrd (v : {v : N.Site // cell v = c}) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inl (.inr v)))).val =
      (m+C)+(siteID v.val).val := rfl

omit [Fintype P] in
private theorem suppliedOrd (u : Supplied N cell c) :
    (order s m n C (localRow N cell siteID edgeID portID c (.inr u))).val =
      ((m+C)+(s+C)) + suppliedRow N cell c edgeID portID u := by cases u <;> rfl

/-- Canonical address of a private wire, site staging slab, or supplied word. -/
noncomputable def absolute : Local N cell c → ℕ :=
  Sum.elim (Sum.elim (CellSlabs.start (guessedRow N cell c edgeID) (fun e => N.width e.val))
    (siteBase N cell c siteID aux))
    (fun u => externalBase N cell c aux + CellSlabs.start (suppliedRow N cell c edgeID portID) (suppliedWidth N cell c) u)

private theorem prefix_eq (r : Row s m n C) :
    (∑ u : Local N cell c, if order s m n C (localRow N cell siteID edgeID portID c u) < order s m n C r
      then localWidth N cell aux c u else 0) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type]
  simp only [Fin.lt_def,guessOrd,siteOrd,suppliedOrd,localWidth,Sum.elim_inl,Sum.elim_inr]

private theorem prior (r : Row s m n C) {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
    (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)
    (hr : (data F x).address (fun v => (F.cells v).val) r = (F.cells c).val) :
    value (fun j => (frame F).eval x (r,j)) =
      (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < (order s m n C r).val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < (order s m n C r).val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (order s m n C r).val
        then suppliedWidth N cell c u else 0) :=
  (physical_prefix N cell aux siteID edgeID portID F c h fit r hr).trans (prefix_eq N cell aux siteID edgeID portID c r)

omit [Fintype P] in
private theorem supplyBound (u : Supplied N cell c) : suppliedRow N cell c edgeID portID u < (m+m)+n := by
  unfold suppliedRow
  exact Fin.isLt _

variable {x : σ → Bool} (h : Represents N cell aux siteID edgeID portID F x)
variable (fit : ∀ c, guessedSize N cell c + siteSize N cell c aux + suppliedSize N cell c < 2^w)

include h fit in
/-- Every live physical wire, site and port receives its exact absolute bank start. -/
theorem frame_absolute (u : Local N cell c) :
    value (fun j => (frame F).eval x (localRow N cell siteID edgeID portID c u,j)) =
      absolute N cell aux siteID edgeID portID c u := by
  rw [prior N cell aux siteID edgeID portID F c _ h fit (row_key_width N cell aux siteID edgeID portID F c h u).1]
  rcases u with (e|v)|p
  · rw [guessOrd]
    have noSite (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (edgeID e.val).val := by
      have := (edgeID e.val).isLt; omega
    simp only [noSite,noSup,ite_false,Finset.sum_const_zero,add_zero]
    rfl
  · rw [siteOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < (m+C)+(siteID v.val).val := by have := (edgeID e.val).isLt; omega
    have noSup (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < (m+C)+(siteID v.val).val := by
      have := (siteID v.val).isLt; omega
    simp only [old,ite_true,noSup,ite_false,Finset.sum_const_zero,add_zero,Nat.add_lt_add_iff_left]
    change _ = guessedSize N cell c + _
    congr 1
    · exact congrArg (fun t => Finset.sum t _) (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
    · unfold CellSlabs.start
      apply Finset.sum_congr (congrArg (@Finset.univ _) (Subsingleton.elim _ _))
      intro t _
      rfl
  · rw [suppliedOrd]
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < ((m+C)+(s+C))+suppliedRow N cell c edgeID portID p := by
      have := (siteID v.val).isLt; omega
    simp only [old,vs,ite_true,Nat.add_lt_add_iff_left,absolute,Sum.elim_inr,externalBase,CellSlabs.start,siteSize,guessedSize]
    congr 3 <;> exact congrArg (@Finset.univ _) (Subsingleton.elim _ _)

/-- Marker rows after the internal wires, after the private staging words, and after the supplied ports. -/
def marker : Fin 3 → Fin C → Row s m n C
  | 0, c => .inl (.inl (.inr c))
  | 1, c => .inl (.inr (.inr c))
  | 2, c => .inr (.inr c)

include h fit in
/-- The three returned region ends count actual live bits with no unused padding in the cell. -/
theorem frame_marker (j : Fin 3) :
    value (fun b => (frame F).eval x (marker j c,b)) =
      guessedSize N cell c + (if j = 0 then 0 else siteSize N cell c aux) +
        (if j = 2 then suppliedSize N cell c else 0) := by
  have hm : (data F x).address (fun v => (F.cells v).val) (marker (s := s) (m := m) (n := n) j c) = (F.cells c).val := by
    fin_cases j <;> rfl
  rw [prior N cell aux siteID edgeID portID F c _ h fit hm]
  fin_cases j
  · change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < m+c.val then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < m+c.val then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < m+c.val := by have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : ¬(m+C)+(siteID v.val).val < m+c.val := by have := c.isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < m+c.val := by have := c.isLt; omega
    simp [old,vs,us,guessedSize]
    congr 6; exact Subsingleton.elim _ _
  · let lim := (m+C)+(s+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ¬((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by dsimp [lim]; have := c.isLt; omega
    simp [old,vs,us,guessedSize,siteSize]
    congr 6 <;> exact Subsingleton.elim _ _
  · let lim := ((m+C)+(s+C))+(((m+m)+n)+c.val)
    change (∑ e : N.InsideEdge cell c, if (edgeID e.val).val < lim then N.width e.val else 0) +
      (∑ v : {v : N.Site // cell v = c}, if (m+C)+(siteID v.val).val < lim then aux v.val else 0) +
      (∑ u : Supplied N cell c, if ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim
        then suppliedWidth N cell c u else 0) = _
    have old (e : N.InsideEdge cell c) : (edgeID e.val).val < lim := by dsimp [lim]; have := (edgeID e.val).isLt; omega
    have vs (v : {v : N.Site // cell v = c}) : (m+C)+(siteID v.val).val < lim := by dsimp [lim]; have := (siteID v.val).isLt; omega
    have us (u : Supplied N cell c) : ((m+C)+(s+C))+suppliedRow N cell c edgeID portID u < lim := by
      dsimp [lim]; have := supplyBound N cell edgeID portID c u; omega
    simp [old,vs,us,guessedSize,siteSize,suppliedSize]
    congr 6 <;> exact Subsingleton.elim _ _

end Packing.CellAddressPhysical

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeCableHostScatter

/-! # The per-bit host scatter of a packed crossing cable -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.HostScatter

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Cached descriptor of one cable at one owned endpoint and its bank layout. -/
structure BitFields where
  /-- Width of this cable. -/
  width : ℕ
  /-- Directed bin index. -/
  key : ℕ
  /-- First physical ordinal of this cable in its bin. -/
  start : ℕ
  /-- Zero for a singleton bin, nonzero for a packet bin. -/
  kind : ℕ
  /-- First packet number of this oriented bin. -/
  first : ℕ
  /-- Cube vertex at this endpoint. -/
  vertex : ℕ
  /-- Zero or one for the selected port at this vertex. -/
  side : ℕ
  /-- First destination bit of this cable's incident port. -/
  dest : ℕ
  /-- Base of the singleton banks. -/
  singletonBase : ℕ
  /-- Base of the packet banks. -/
  packetBase : ℕ
  /-- Number of blocks in each bin. -/
  blocks : ℕ
  /-- Number of bits in one block. -/
  bc : ℕ
  /-- Width of one packet bank. -/
  bankWidth : ℕ
  /-- Size of the selector prefix of one packet bank. -/
  selectorWidth : ℕ

/-- Decode the actual cached words of the native row-stage ABI. -/
def BitFields.read (r : Reg → ℕ) : BitFields :=
  ⟨r 15,r 16,r 17,r 18,r 19,r 20,r 21,r 22,r 12,r 24,r 25,r 26,r 27,r 28⟩

/-- The two physical banks use the ordinal within the entire directed bin. -/
def BitFields.source (f : BitFields) (j : ℕ) : ℕ :=
  let ord := f.start+j
  if f.kind = 0 then f.singletonBase + f.key*(f.blocks*f.bc) + ord
  else f.packetBase + (f.first + ord/f.bc)*f.bankWidth + f.selectorWidth +
    (2*f.vertex+f.side)*f.bc + ord%f.bc

/-- The cached row fields and the three arithmetic constants have been loaded. -/
def BitFields.Ready (f : BitFields) (z : NatState) : Prop :=
  z.reg 0 = 0 ∧ z.reg 1 = 1 ∧ z.reg 2 = 2 ∧ read z.reg = f

/-- Physical word bounds needed by one cable's bit traversal. -/
structure BitFields.Fits (f : BitFields) (w : ℕ) : Prop where
  /-- The last actual within-bin ordinal fits. -/
  ordinals : f.start+f.width ≤ 2^w
  /-- The contiguous destination range fits. -/
  destination : f.dest+f.width ≤ 2^w
  /-- The singleton bin stride fits when the singleton branch runs. -/
  stride : f.kind = 0 → f.blocks*f.bc < 2^w
  /-- Every divisor on an executed packet branch is nonzero. -/
  divisor : f.kind ≠ 0 → 0 < f.width → 0 < f.bc
  /-- Every packet-number computation fits. -/
  packet : ∀ j < f.width, f.kind ≠ 0 → f.first+(f.start+j)/f.bc < 2^w
  /-- The doubled vertex and port index fit. -/
  port : f.kind ≠ 0 → 0 < f.width → 2*f.vertex+f.side < 2^w
  /-- Each actual bit source address fits. -/
  source : ∀ j < f.width, f.source j < 2^w

/-- All row and configuration registers, including the outer cable cursor, survive. -/
def Kept (r t : Reg → ℕ) := ∀ i : Reg, i.val < 30 → i ≠ 23 → t i = r i

/-- Contents after exactly the first `k` bits have been copied. -/
def BitFields.image (f : BitFields) (before : ℕ → ℕ) (k a : ℕ) :=
  if f.dest ≤ a ∧ a < f.dest+k then before (f.source (a-f.dest)) else before a

/-- Computing one singleton bit address uses the full directed-bin capacity. -/
def singletonSource : Code := .block [.binary .mul 31 25 26,.binary .mul 31 16 31,
  .binary .add 31 12 31,.binary .add 31 31 30]

/-- Compute the packet number, the endpoint's port and its lane within the block. -/
def packetSource : Code := .block [.binary .div 31 30 26,.binary .add 31 19 31,
  .binary .mul 31 31 27,.binary .add 31 24 31,.binary .add 31 31 28,
  .binary .mul 32 2 20,.binary .add 32 32 21,.binary .mul 32 32 26,
  .binary .add 31 31 32,.binary .mod 32 30 26,.binary .add 31 31 32]

/-- Read one source bit and write it to its cable-relative port position. -/
def copyBit : Code := .block [.binary .add 30 17 23,.ifEq 18 0 singletonSource packetSource,
  .load 32 31,.binary .add 33 22 23,.store 33 32]

/-- Advance only the within-cable cursor after the source read and destination store. -/
def scatterStep : Code := copyBit.seq (.binary .add 23 23 1)

/-- Scatter all real bits of this owned cable; zero-width cables only pay setup and the guard. -/
def scatterBits : Code := .seq (.copy 23 0) (.whileLt 23 15 scatterStep)

end Cube.HostScatter

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeMinimum

/-! # Native first-minimum scan of the team load array

Register 3 holds the number of teams and register 6 the base address of
their loads. The scan compares in increasing team order and changes its
incumbent exactly on a strict improvement. Registers below 9 and all
shared-memory words survive.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Initialize the incumbent at team zero. -/
def minimumStart : Code := .block [.copy 10 0, .load 11 6, .copy 9 1]

/-- Read one candidate, update the incumbent on a strict decrease and advance. -/
def minimumStep : Code := .block [
  .binary .add 12 6 9, .load 13 12,
  .ifLt 13 11 (.block [.copy 10 9, .copy 11 13]) .nop,
  .binary .add 9 9 1]

/-- Read the full team-load array, returning its first minimizer in 10
and the minimum itself in 11. -/
def teamMinimum : Code := minimumStart.seq (.whileLt 9 3 minimumStep)

private def PrefixBest {r : ℕ} (f : Fin (r+1) → ℕ) (i : ℕ) (b : Fin (r+1)) : Prop :=
  b.val < i ∧ ∀ j : Fin (r+1), j.val < i → f b ≤ f j ∧ (f j ≤ f b → b ≤ j)

private theorem prefix_step {r i : ℕ} (f : Fin (r+1) → ℕ) {b : Fin (r+1)}
    (hi : i < r+1) (h : PrefixBest f i b) :
    PrefixBest f (i+1) (if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b) := by
  by_cases hc : f ⟨i,hi⟩ < f b
  · rw [ite_eq_left hc]
    refine ⟨Nat.lt_succ_self _, fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_rfl, fun _ => le_rfl⟩
    · have hj' := (h.2 j (by omega)).1
      exact ⟨hc.le.trans hj',fun hz => False.elim (hc.not_ge (hj'.trans hz))⟩
  · rw [ite_eq_right hc]
    refine ⟨h.1.trans (Nat.lt_succ_self _), fun j hj => ?_⟩
    by_cases he : j.val = i
    · obtain rfl : j = ⟨i,hi⟩ := Fin.ext he
      exact ⟨le_of_not_gt hc, fun _ => h.1.le⟩
    · exact h.2 j (by omega)

/-- Exact native cost and output of the team minimum search. -/
theorem run_teamMinimum {w r : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (base : ℕ) (f : Fin (r+1) → ℕ)
    (h0 : readings s 0 = 0) (h1 : readings s 1 = 1) (h3 : readings s 3 = r+1)
    (h6 : readings s 6 = base) (hm : ∀ j, readings m (base+j.val) = f j)
    (hb : ∀ j : Fin (r+1), base+j.val < 2^w) :
    BoundedRun pub macros teamMinimum s m (12*(r+1)) (fun z =>
      (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧ z.mem = readings m ∧
        z.reg 10 = (firstMinimum f).val ∧ z.reg 11 = f (firstMinimum f)) := by
  let P (i : ℕ) (z : NatState) := (∀ j : Reg, j.val < 9 → z.reg j = readings s j) ∧
    z.mem = readings m ∧ z.reg 9 = i ∧ ∃ b : Fin (r+1),
      z.reg 10 = b.val ∧ z.reg 11 = f b ∧ PrefixBest f i b
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = r+1 :=
    ⟨h.2.2.1, (h.1 3 (by decide)).trans h3⟩
  have step (i : ℕ) (hi : i < r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros minimumStep u mu 9 (P (i+1)) := by
    let z := NatState.ofWords u mu
    obtain ⟨hs,hm',h9,b,h10,h11,hbest⟩ := h
    change z.reg 9 = i at h9
    change z.reg 10 = b.val at h10
    change z.reg 11 = f b at h11
    have h1' : z.reg 1 = 1 := (hs 1 (by decide)).trans h1
    have h6' : z.reg 6 = base := (hs 6 (by decide)).trans h6
    have hval : z.mem (base+i) = f ⟨i,hi⟩ := (congrFun hm' (base+i)).trans (hm ⟨i,hi⟩)
    have haddr : base+i < 2^w := hb ⟨i,hi⟩
    have hR : r+1 < 2^w := h3 ▸ (show readings s 3 < _ from (s 3).isLt)
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi hR
    have hsaf : minimumStep.fixedSafe w (readings pub) z := by
      by_cases hc : f ⟨i,hi⟩ < f b <;>
        simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedSafe, Code.fixedEval,
          Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp, h1', h6', h9,h11,
          haddr,hval,inc,hc]
    apply (minimumStep.runFixed pub macros u mu hsaf).mono (by decide)
    rintro y rfl
    refine ⟨fun j hj => (minimumStep.fixedEval_protected _ z (by decide) j hj).trans (hs j hj), ?_⟩
    refine ⟨?_,?_,(if f ⟨i,hi⟩ < f b then ⟨i,hi⟩ else b), ?_, ?_, prefix_step f hi hbest⟩ <;>
      by_cases hc : f ⟨i,hi⟩ < f b <;>
      simp (config := {decide := true}) [minimumStep, Code.block, Code.fixedEval, Code.evalNat,
        addressOp, ← show z = NatState.ofWords u mu from rfl, h9,h10,h11,h1',h6',hm ⟨i,hi⟩,hc,
        show z.mem = readings m from hm']
  have start := minimumStart.runFixed pub macros s m (by
    simp [minimumStart, Code.block, Code.fixedSafe, Code.safeReadOnly])
  have run := start.seq (b := .whileLt 9 3 minimumStep) (t := (r+1-1)*(9+1)+1)
    (Q := P (r+1)) (fun u mu hu => run_counted_loop pub macros 9 3 minimumStep (r+1) 9
      P regs step 1 (by omega) u mu (by
        rw [hu]
        refine ⟨fun j hj => minimumStart.fixedEval_protected _ _ (by decide) j hj, rfl, ?_, 0, ?_, ?_, ?_⟩
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h1]
        · simp (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h0]
        · simpa (config := {decide := true}) [minimumStart, Code.block, Code.fixedEval, Code.evalNat,
            NatState.ofWords, h6] using hm 0
        · refine ⟨by simp, fun j hj => ?_⟩
          obtain rfl : j = 0 := Fin.ext (by simpa using hj)
          exact ⟨le_rfl,fun _ => le_rfl⟩))
  apply run.mono (by change 3+(r+1-1)*(9+1)+1 ≤ 12*(r+1); omega)
  rintro z ⟨hs,hm',_,b,h10,h11,hb'⟩
  have he := (firstMinimum_eq_iff f b).2
    ⟨fun j => (hb'.2 j j.isLt).1, fun j => (hb'.2 j j.isLt).2⟩
  exact ⟨hs,hm',he.symm ▸ h10, he.symm ▸ h11⟩

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end
