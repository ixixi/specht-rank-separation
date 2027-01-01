module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0112
public import OAI.Computability.BorderVNP.PlaneProof.S0079
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0100
public import OAI.Computability.BorderVNP.PlaneProof.S0104
public import OAI.Computability.BorderVNP.PlaneProof.S0047
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0128
public import OAI.Computability.BorderVNP.PlaneProof.S0041
public import OAI.Computability.BorderVNP.PlaneProof.S0020
public import OAI.Computability.BorderVNP.PlaneProof.S0084
public import OAI.Computability.BorderVNP.PlaneProof.S0130

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingPartner

/-! # Checking the padding on one physical incident block

The non-self branch uses the two leg-total addresses in the initialized frame.
After both reads it scans the remaining interval through the native memory-load opcode.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- The literal non-self branch of the partner loop in `checkPadding`. -/
def paddingPartner : Code := .block (paddingStartSteps ++ [zeroScan])

private theorem paddingPartner_iff {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {s m es t mt} : Runs pub macros paddingPartner s m es t mt ↔
      Runs pub macros (.seq paddingStartBlock zeroScan) s m es t mt :=
  Runs.block_append_iff (a := paddingStartSteps) (b := [zeroScan])
    (List.cons_ne_nil _ _) (List.cons_ne_nil _ _)

private theorem scan_keeps {w : ℕ} {s t : Bank w} {f : BroadcastFrame} {base : ℕ}
    (inv : partnerInv f base s) (result : ZeroScanResult s t) :
    partnerInv f base t ∧ t 11 = s 11 := by
  refine ⟨partnerInv_of_preserves inv fun j hj => congrArg Fin.val (result.2 j ?_ ?_ ?_),
    result.2 11 (by decide) (by decide) (by decide)⟩
  · rcases hj with low | rfl | rfl
    · omega
    · decide
    · decide
  all_goals rintro rfl; revert hj; decide

/-- A normal native return of the padding branch is equivalent to all words in
the unoccupied suffix being zero. The time bound charges every probe and loop test. -/
theorem paddingPartner_check {w : ℕ} (f : BroadcastFrame) (base : ℕ)
    (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (m : Memory w)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val)
    (pairs : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (space : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    PartnerCheck pub macros m f.teams f.team
      (paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1) paddingPartner
      (partnerInv f base) (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  let ok := fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i
  let cost := paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
  have both (i : ℕ) (hi : i < f.teams) (hn : i ≠ f.team) (s : Bank w)
      (inv : partnerInv f base s) (partner : (s 11).val = i) :
      (ok i → ∃ es t, Runs pub macros paddingPartner s m es t m ∧ traceCost es ≤ cost ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros paddingPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ ok i) := by
    have fields := inv
    obtain ⟨⟨_,_,team,teams,_,_,head,cap,_,_,_⟩,baseReg⟩ := fields
    have tableBase : readings s 19 = base := baseReg
    have partner' : readings s 11 = i := partner
    have offset : paddingOffset (readings m) (readings s) = f.paddingFrom (readings m) base i := by
      simp only [paddingOffset, BroadcastFrame.paddingFrom, head, tableBase, teams, team, partner']
    obtain ⟨forward,reverse⟩ := pairs i hi hn
    have safe := paddingStart_safe (readings pub) (readings m) (readings s)
      (by simpa only [tableBase,teams,team,partner'] using forward)
      (by simpa only [tableBase,teams,team,partner'] using reverse)
      (by simpa only [offset,cap] using space i hi hn) (s 7).isLt
    obtain ⟨fs,u,first,cost₁,value⟩ := paddingStartBlock.runReadOnly pub macros m s safe
    have preserve (j : Reg) (h₁ : j ≠ 10) (h₂ : j ≠ 13) (h₃ : j ≠ 16)
        (h₄ : j ≠ 17) (h₅ : j ≠ 18) : u j = s j :=
      Fin.ext ((congrFun value j).trans (paddingStart_preserves _ _ _ j h₁ h₂ h₃ h₄ h₅))
    have mid : partnerInv f base u := by
      apply partnerInv_of_preserves inv
      intro j hj
      apply congrArg Fin.val (preserve j ?_ ?_ ?_ ?_ ?_)
      all_goals rintro rfl; revert hj; decide
    have p₁₁ := preserve 11 (by decide) (by decide) (by decide) (by decide) (by decide)
    have u₁₁ : (u 11).val = i := p₁₁ ▸ partner
    have u₇ : (u 7).val = f.capacity :=
      (congrArg Fin.val (preserve 7 (by decide) (by decide) (by decide) (by decide) (by decide))).trans cap
    have u₁₀ : (u 10).val = f.paddingFrom (readings m) base i :=
      (congrFun value 10).trans ((paddingStart_cursor _ _ _).trans offset)
    have bounds : (u 10).val ≤ (u 7).val := by simpa only [u₁₀,u₇] using space i hi hn
    have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
      rw [u₁₁,u₇]
      exact scanRoom image fit hi hn _
    have zeros : ok i ↔ ∀ j, (u 10).val ≤ j → j < (u 7).val →
        (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0 := by
      simp only [ok, BroadcastFrame.ZeroFrom, readings, u₁₁, u₁₀, u₇, scanAddr_eq image]
    constructor
    · intro good
      obtain ⟨gs,t,second,cost₂,result⟩ := zeroScan_run pub macros m u mid.1.1 mid.1.2.1
        bounds room (zeros.mp good)
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      refine ⟨_,t,paddingPartner_iff.mpr (first.seq second),?_,post,p₁₁'.trans p₁₁⟩
      rw [u₇] at cost₂
      have bound := Nat.mul_le_mul_right (zeroScanBody.slots + 1) (Nat.sub_le f.capacity (u 10).val)
      change traceCost (fs ++ gs) ≤ paddingStartBlock.slots + f.capacity * (zeroScanBody.slots + 1) + 1
      rw [traceCost, VPVNP.RAMBuckets.cost_append]
      change traceCost fs + traceCost gs ≤ _
      omega
    · intro es t mt run
      obtain ⟨v,mv,_,_,_,init,tail⟩ := Runs.seq_iff.mp (paddingPartner_iff.mp run)
      obtain ⟨_,hu,hm⟩ := first.unique_of_deterministic (by decide) init
      rw [← hu, ← hm] at tail
      obtain ⟨memory,result,good⟩ := zeroScan_sound pub macros m u mid.1.1 mid.1.2.1 bounds room tail
      obtain ⟨post,p₁₁'⟩ := scan_keeps mid result
      exact ⟨memory,post,p₁₁'.trans p₁₁,zeros.mpr good⟩
  exact ⟨fun i hi hn s inv h => (both i hi hn s inv h).1,
    fun i hi hn s inv h => (both i hi hn s inv h).2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAUnitPartner

/-! # Checking a complete zero block on the unit branch

The cursor is copied from the persistent zero register, so the scan includes
the first physical position as well as the entire remaining block.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- Initialize the position to zero and scan every physical word of this partner. -/
def unitPartner : Code := .seq (.copy 10 0) zeroScan

/-- The unit-branch check returns precisely on all-zero incident blocks, preserves
the setup registers and costs at most one cursor copy and one complete scan. -/
theorem unitPartner_check {w : ℕ} (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (base : ℕ)
    (image : f.At (readings pub) (readings m)) (fit : f.Fits w (pub 0).val) :
    PartnerCheck pub macros m f.teams f.team (1 + f.capacity * (zeroScanBody.slots + 1) + 1)
      unitPartner (partnerInv f base) (f.ZeroFrom (readings m) 0) := by
  suffices paths : ∀ i < f.teams, i ≠ f.team → ∀ s : Bank w,
      partnerInv f base s → (s 11).val = i →
      (f.ZeroFrom (readings m) 0 i → ∃ es t, Runs pub macros unitPartner s m es t m ∧
        traceCost es ≤ 1 + f.capacity * (zeroScanBody.slots + 1) + 1 ∧
        partnerInv f base t ∧ t 11 = s 11) ∧
      (∀ {es t mt}, Runs pub macros unitPartner s m es t mt →
        mt = m ∧ partnerInv f base t ∧ t 11 = s 11 ∧ f.ZeroFrom (readings m) 0 i) from
    ⟨fun i hi hd s hs h11 => (paths i hi hd s hs h11).1,
     fun i hi hd s hs h11 => (paths i hi hd s hs h11).2⟩
  intro i hi hd s hs h11
  let u := Function.update s (10 : Reg) (s 0)
  have copy : Runs pub macros (.copy 10 0) s m [tick w] u m := Runs.localStep m rfl rfl
  have inv : partnerInv f base u := partnerInv_of_preserves hs fun k hk => by
    have hne : k ≠ 10 := by
      rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    simp only [u, Function.update_of_ne hne]
  have start : (u 10).val = 0 := by simpa only [u, Function.update_self, readings] using hs.1.1
  have limit : (u 7).val = f.capacity := inv.1.2.2.2.2.2.2.2.1
  have partner : u 11 = s 11 := Function.update_of_ne (by decide) ..
  have index : (u 11).val = i := (congrArg Fin.val partner).trans h11
  have room : ZeroScanRoom w (readings pub) (readings m) (u 11).val (u 10).val (u 7).val := by
    rw [index, start, limit]
    exact scanRoom image fit hi hd 0
  have bounds : (u 10).val ≤ (u 7).val := start ▸ Nat.zero_le _
  have good : (∀ j, (u 10).val ≤ j → j < (u 7).val →
      (m (zeroScanAddr (readings pub) (readings m) (u 11).val j)).val = 0) ↔
      f.ZeroFrom (readings m) 0 i := by
    simp only [start, limit, index, scanAddr_eq image, BroadcastFrame.ZeroFrom, readings]
  have post {t : Bank w} (hr : ZeroScanResult u t) : partnerInv f base t ∧ t 11 = s 11 := by
    refine ⟨partnerInv_of_preserves inv fun k hk => congrArg Fin.val (hr.2 k ?_ ?_ ?_),
      (hr.2 11 (by decide) (by decide) (by decide)).trans partner⟩
    · rcases hk with hk | rfl | rfl
      · omega
      · decide
      · decide
    · rintro rfl
      exact (by decide : ¬ ((10 : Reg).val ≤ 9 ∨ (10 : Reg) = 14 ∨ (10 : Reg) = 19)) hk
    · rintro rfl
      exact (by decide : ¬ ((12 : Reg).val ≤ 9 ∨ (12 : Reg) = 14 ∨ (12 : Reg) = 19)) hk
  constructor
  · intro hz
    obtain ⟨es, t, run, cost, res⟩ :=
      zeroScan_run pub macros m u inv.1.1 inv.1.2.1 bounds room (good.mpr hz)
    refine ⟨_, t, copy.seq run, ?_, post res⟩
    change 1 + traceCost es ≤ _
    rw [start, limit, Nat.sub_zero] at cost
    omega
  · intro es t mt run
    obtain ⟨v, mv, _, _, _, init, tail⟩ := Runs.seq_iff.mp run
    obtain ⟨_, hv, hm⟩ := init.unique_of_deterministic rfl copy
    subst v
    subst mv
    obtain ⟨mem, res, hz⟩ := zeroScan_sound pub macros m u inv.1.1 inv.1.2.1 bounds room tail
    exact ⟨mem, (post res).1, (post res).2, good.mp hz⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingTicks

/-! # Linear time for all incident zero scans -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

/-- Guard and setup ticks for the outer loop and one complete physical scan per partner. -/
def BroadcastFrame.linkCheckTicks (f : BroadcastFrame) (setup extra : ℕ) : ℕ :=
  setup + f.teams * (extra + f.capacity * (zeroScanBody.slots + 1) + 5) + 1

/-- All partner scans together take time linear in the local physical input
length and the number of teams. The estimate charges even the skipped self block. -/
theorem BroadcastFrame.linkCheckTicks_le (f : BroadcastFrame) {w b : ℕ} (fit : f.Fits w b)
    (setup extra : ℕ) :
    f.linkCheckTicks setup extra ≤ (setup + extra + 2 * (zeroScanBody.slots + 1) + 6) *
      (f.processors * f.stride + f.teams + 1) := by
  let input := f.processors * f.stride
  let length := input + f.teams + 1
  let tickCost := zeroScanBody.slots + 1
  have partners : f.teams ≤ 2 * (f.teams - 1) := by have := fit.three; omega
  have exterior : (f.teams - 1) * f.link ≤ f.stride := Nat.le_add_left ..
  have capacity : f.teams * f.capacity ≤ 2 * input := by
    calc
      _ ≤ (2 * (f.teams - 1)) * f.capacity := Nat.mul_le_mul_right _ partners
      _ = 2 * (f.processors * ((f.teams - 1) * f.link)) := by unfold capacity; ring
      _ ≤ 2 * input := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ exterior)
  have one : setup + 1 ≤ (setup + 1) * length :=
    Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
  have perTeam : (extra + 5) * f.teams ≤ (extra + 5) * length :=
    Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  have scan : (f.teams * f.capacity) * tickCost ≤ (2 * tickCost) * length := by
    calc
      _ ≤ (2 * input) * tickCost := Nat.mul_le_mul_right _ capacity
      _ = (2 * tickCost) * input := by ring
      _ ≤ (2 * tickCost) * length := Nat.mul_le_mul_left _ (by dsimp [length]; omega)
  calc
    f.linkCheckTicks setup extra =
        (setup + 1) + (extra + 5) * f.teams + (f.teams * f.capacity) * tickCost := by
      unfold linkCheckTicks
      dsimp only [tickCost]
      ring
    _ ≤ (setup + 1) * length + (extra + 5) * length + (2 * tickCost) * length :=
      Nat.add_le_add (Nat.add_le_add one perTeam) scan
    _ = _ := by change _ = (setup + extra + 2 * tickCost + 6) * length; ring

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISARelayProof

/-! # Native comparison of the two legs at a relay -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

/-- One iteration of the actual compiled relay comparison. -/
def relayBody : Code := .block [
  .copy 32 21, .copy 33 22, .copy 34 23, .copy 35 16, legAddress, .load 17 48,
  .copy 32 23, .copy 33 22, .copy 34 21, .copy 35 16, legAddress, .load 14 48,
  requireEq 17 14, requireLt 17 2, .binary .add 16 16 1]

/-- At this physical quotient, both addressed copies of the transmission are
Boolean and agree. -/
def RelayWordAgrees (pub : Arg → ℕ) (mem : ℕ → ℕ) (u v y q : ℕ) : Prop :=
  let x := mem (routedAddress pub mem u v y q)
  x = mem (routedAddress pub mem y v u q) ∧ x < 2

private theorem legLow (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) (i : Reg) (hi : i.val < 30) :
    legAddress.evalNat pub mem s i = s i := legAddress.evalNat_protected _ _ _ (by decide) i hi

private theorem eval_requireEq (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat pub mem s = s := by simp [requireEq, Code.evalNat]
private theorem eval_requireLt (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).evalNat pub mem s = s := by simp [requireLt, Code.evalNat]

/-- An iteration increments the quotient and preserves every other low register
except for the two actual loaded words. -/
theorem relayBody_evalNat (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    relayBody.evalNat pub mem s 16 = s 16 + s 1 ∧
    ∀ i : Reg, i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → relayBody.evalNat pub mem s i = s i := by
  constructor
  · simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, legLow, addressOp]
  · intro i hi h14 h16 h17
    have hn (j : Reg) (hj : 30 ≤ j.val) : i ≠ j := fun he => by subst i; omega
    simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt,
      Code.evalNat, hi, legLow, h14, h16, h17, hn 32 (by decide), hn 33 (by decide),
      hn 34 (by decide), hn 35 (by decide)]

private theorem relaxLeg : legAddress.relaxReject = legAddress := rfl

private theorem safe_requireEq {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w pub mem s ↔ s x = s y := by simp [requireEq, Code.safeReadOnly]
private theorem safe_requireLt {w : ℕ} (x y : Reg) (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ) :
    (requireLt x y).safeReadOnly w pub mem s ↔ s x < s y := by simp [requireLt, Code.safeReadOnly]

private def relayReg (s : Reg → ℕ) (u v y q : ℕ) : Reg → ℕ :=
  Function.update (Function.update (Function.update (Function.update s 32 u) 33 v) 34 y) 35 q

private theorem legFit {w : ℕ} {pub : Arg → ℕ} {mem : ℕ → ℕ} (s : Reg → ℕ)
    {u v y q : ℕ} (room : LegRoom w pub mem u v y q) :
    legAddress.safeReadOnly w pub mem (relayReg s u v y q) := by
  apply legAddress_safe
  simpa (config := {decide := true}) [relayReg] using room

private theorem relayBody_safeIff {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (two : s 2 = 2) (inc : s 16 + s 1 < 2^w) :
    relayBody.safeReadOnly w pub mem s ↔ RelayWordAgrees pub mem (s 21) (s 22) (s 23) (s 16) := by
  simp (config := {decide := true}) [relayBody, Code.block, eval_requireEq, eval_requireLt, safe_requireEq,
    safe_requireLt, Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, legAddress_evalNat, inc, two,
    RelayWordAgrees]
  exact ⟨fun h => h.2.2, fun h => ⟨legFit _ a,legFit _ b,h⟩⟩

private theorem relayBody_room {w : ℕ} (pub : Arg → ℕ) (mem : ℕ → ℕ) (s : Reg → ℕ)
    (a : LegRoom w pub mem (s 21) (s 22) (s 23) (s 16))
    (b : LegRoom w pub mem (s 23) (s 22) (s 21) (s 16))
    (inc : s 16 + s 1 < 2^w) :
    relayBody.relaxReject.safeReadOnly w pub mem s := by
  have reqEq (t : Reg → ℕ) : (requireEq 17 14).relaxReject.safeReadOnly w pub mem t := by
    simp [requireEq, Code.relaxReject, Code.safeReadOnly]
  have reqLt (t : Reg → ℕ) : (requireLt 17 2).relaxReject.safeReadOnly w pub mem t := by
    simp [requireLt, Code.relaxReject, Code.safeReadOnly]
  simp (config := {decide := true}) [relayBody, Code.block, Code.relaxReject, relaxLeg,
    Code.evalNat_relaxReject, eval_requireEq, eval_requireLt, reqEq, reqLt,
    Code.evalNat, Code.safeReadOnly, addressOpFits, legLow, inc]
  exact ⟨legFit _ a,legFit _ b⟩

/-- The copy-check loop leaves its source table, low registers other than the
quotient and two loaded words, and the entire physical memory intact. -/
structure RelayScanState (bank : Reg → ℕ) (mem : ℕ → ℕ) (q : ℕ) (z : NatState) : Prop where
  /-- The two sides have been compared through every quotient smaller than the cursor. -/
  cursor : z.reg 16 = q
  /-- The shared memory has not been modified. -/
  memory : z.mem = mem
  /-- Registers used by the enclosing pair-table enumeration are preserved. -/
  keep (i : Reg) : i.val < 30 → i ≠ 14 → i ≠ 16 → i ≠ 17 → z.reg i = bank i

/-- Exact comparison and Booleanity test of every occupied position for this
endpoint pair and relay. The cost is constant per quotient, including both
nontrivial physical address calculations and the two loads. -/
theorem compareRelayPositions_test {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (zero : (s 0).val = 0) (one : (s 1).val = 1)
    (two : (s 2).val = 2)
    (room : ∀ q < (s 28).val,
      LegRoom w (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q ∧
      LegRoom w (readings pub) (readings m) (s 23).val (s 22).val (s 21).val q) :
    TestRun pub macros compareRelayPositions s m ((s 28).val * (relayBody.slots + 1) + 2)
      (∀ q < (s 28).val, RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q)
      (RelayScanState (readings s) (readings m) (s 28).val) := by
  let I := RelayScanState (readings s) (readings m)
  let good q := RelayWordAgrees (readings pub) (readings m) (s 21).val (s 22).val (s 23).val q
  have keep {i : ℕ} {z : NatState} (hz : I i z) (r : Reg) (h : r.val < 30) (h' : r ≠ 14)
      (h'' : r ≠ 16) (h''' : r ≠ 17) : z.reg r = (s r).val := hz.keep r h h' h'' h'''
  have regs : ∀ i z, I i z → z.reg 16 = i ∧ z.reg 28 = (s 28).val :=
    fun i z hz => ⟨hz.cursor,keep hz 28 (by decide) (by decide) (by decide) (by decide)⟩
  have step : ∀ i < (s 28).val, ∀ t mt, I i (.ofWords t mt) →
      TestRun pub macros relayBody t mt relayBody.slots (good i) (I (i+1)) := by
    intro i hi t mt h
    have mem : readings mt = readings m := h.memory
    have r16 : readings t 16 = i := h.cursor
    have r21 := keep h 21 (by decide) (by decide) (by decide) (by decide)
    have r22 := keep h 22 (by decide) (by decide) (by decide) (by decide)
    have r23 := keep h 23 (by decide) (by decide) (by decide) (by decide)
    change readings t 21 = (s 21).val at r21
    change readings t 22 = (s 22).val at r22
    change readings t 23 = (s 23).val at r23
    have r1 : readings t 1 = 1 := (keep h 1 (by decide) (by decide) (by decide) (by decide)).trans one
    have r2 : readings t 2 = 2 := (keep h 2 (by decide) (by decide) (by decide) (by decide)).trans two
    have inc : readings t 16 + readings t 1 < 2^w := by rw [r16,r1]; have := (s 28).isLt; omega
    have both := room i hi
    rw [← mem, ← r21, ← r22, ← r23, ← r16] at both
    have test : relayBody.safeReadOnly w (readings pub) (readings mt) (readings t) ↔ good i := by
      simpa only [good,mem,r16,r21,r22,r23] using relayBody_safeIff _ _ _ both.1 both.2 r2 inc
    have exec (hgood : good i) : BoundedRun pub macros relayBody t mt relayBody.slots (I (i+1)) := by
      obtain ⟨es,z,r,cap,vals⟩ := relayBody.runReadOnly pub macros mt t (test.mpr hgood)
      have ⟨cur,kept⟩ := relayBody_evalNat (readings pub) (readings mt) (readings t)
      refine ⟨_,z,mt,r,cap,⟨(congrFun vals 16).trans (cur.trans (by rw [r16,r1])),mem,?_⟩⟩
      intro k hlo h₁ h₂ h₃
      exact (congrFun vals k).trans ((kept k hlo h₁ h₂ h₃).trans (h.keep k hlo h₁ h₂ h₃))
    refine ⟨exec,?_⟩
    intro es z mz r
    have ok := test.mp (r.checked (by decide) (relayBody_room _ _ _ both.1 both.2 inc))
    exact ⟨ok,((exec ok).asTest (by decide)).sound r |>.2⟩
  let t := Function.update s (16 : Reg) (s 0)
  have copy : Runs pub macros (.copy 16 0) s m [tick w] t m := .localStep m rfl rfl
  have init : I 0 (.ofWords t m) := by
    refine ⟨by simpa [t, NatState.ofWords, readings] using zero,rfl,?_⟩
    intro i _ _ h _
    simp [t, NatState.ofWords, readings, h]
  have first : BoundedRun pub macros (.copy 16 0) s m 1 (I 0) := ⟨_,_,_,copy,le_rfl,init⟩
  have next t' mt (h : I 0 (.ofWords t' mt)) :=
    test_counted_loop 16 28 relayBody (s 28).val (fun _ => relayBody.slots) good I regs step
      0 (Nat.zero_le _) t' mt h
  apply ((first.asTest rfl).seq next).mono
  · simp [Finset.sum_const, Nat.add_comm]
    omega
  · simp [good]
  · exact fun _ h => h

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISAOffsetControl

/-! # Native cursor operations and the terminal store of an oriented leg -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {l : TableLayout} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)

private theorem ready_update (st : NatState) (hd : l.ready st) {d : Reg} (h : 12 < d.val)
    (v : ℕ) (mem : ℕ → ℕ) : l.ready ⟨Function.update st.reg d v, mem⟩ := by
  intro j hj
  have hne : j ≠ d := fun he => by subst j; omega
  exact (Function.update_of_ne hne ..).trans (hd j hj)

/-- Reset a loop cursor using the protected zero register. -/
theorem reset_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w)
    (h : l.ready (.ofWords s m)) :
    BoundedRun pub macros (.copy d 0) s m 1 (fun z =>
      l.ready z ∧ z.reg d = 0 ∧ (∀ i, i ≠ d → z.reg i = (readings s) i) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₀ : st.reg 0 = 0 := h 0 (by decide)
  apply ((Code.copy d 0).runFixed pub macros s m trivial).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans h₀,
    fun i hi => Function.update_of_ne hi .., rfl⟩

/-- Increment a loop cursor using the protected one register. -/
theorem advance_cursor (d : Reg) (hd : 12 < d.val) (s : Bank w) (m : Memory w) (i : ℕ)
    (h : l.ready (.ofWords s m)) (hi : (readings s) d = i) (hfit : i+1 < 2^w) :
    BoundedRun pub macros (.binary .add d d 1) s m 1 (fun z =>
      l.ready z ∧ z.reg d = i+1 ∧ (∀ j, j ≠ d → z.reg j = (readings s) j) ∧ z.mem = readings m) := by
  let st := NatState.ofWords s m
  have h₁ : st.reg 1 = 1 := h 1 (by decide)
  have hreg : st.reg d = i := hi
  have val : addressOp .add (st.reg d) (st.reg 1) = i+1 := by rw [hreg,h₁]; rfl
  have safe : (Code.binary .add d d 1).fixedSafe w (readings pub) st := by
    change st.reg d + st.reg 1 < 2^w
    simpa only [hreg,h₁] using hfit
  apply ((Code.binary .add d d 1).runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  exact ⟨ready_update st h hd _ _, (Function.update_self ..).trans val,
    fun j hj => Function.update_of_ne hj .., rfl⟩

/-- Compute the pair address, write the terminal prefix, and advance the relay cursor. -/
def legTail : Code := .block [pairAddress 25 21 22 3 10, .store 25 20, .binary .add 22 22 1]

/-- The terminal pair store of one complete partner scan. -/
theorem legTail_image (s : Bank w) (m : Memory w) {u v sum : ℕ}
    (h : l.ready (.ofWords s m)) (alloc : l.Allocated w) (hu : u < l.teams) (hv : v < l.teams)
    (h21 : (readings s) 21 = u) (h22 : (readings s) 22 = v) (h20 : (readings s) 20 = sum) :
    BoundedRun pub macros legTail s m legTail.slots (fun z =>
      l.ready z ∧ z.reg 21 = u ∧ z.reg 22 = v+1 ∧
        z.mem = Function.update (readings m) (pairIndex l.used l.teams u v) sum) := by
  let st := NatState.ofWords s m
  have h3 : st.reg 3 = l.teams := h 3 (by decide)
  have h10 : st.reg 10 = l.used := h 10 (by decide)
  have h1 : st.reg 1 = 1 := h 1 (by decide)
  have h₂₁ : st.reg 21 = u := h21
  have h₂₂ : st.reg 22 = v := h22
  have h₂₀ : st.reg 20 = sum := h20
  have hp := alloc.address (used_contains hu hv)
  change u*l.teams+v+l.used < 2^w at hp
  have hs : v+1 < 2^w := (show v+1 ≤ l.teams from hv).trans_lt alloc.teamsFit
  have safe : legTail.fixedSafe w (readings pub) st := by
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, Code.fixedSafe,
      Code.fixedEval, Code.safeReadOnly, Code.evalNat, addressOpFits, addressOp,
      h₂₁,h₂₂,h3,h10,h1]
    omega
  apply (legTail.runFixed pub macros s m safe).mono le_rfl
  intro z hz
  rw [hz]
  constructor
  · intro j hj
    have h₂₅ : j ≠ 25 := fun he => by subst j; norm_num at hj
    have h₂₂' : j ≠ 22 := fun he => by subst j; norm_num at hj
    simpa (config := {decide := true}) only [legTail, Code.block, pairAddress, Code.fixedEval, Code.evalNat,
      Function.update_of_ne h₂₅, Function.update_of_ne h₂₂'] using h j hj
  · change (legTail.fixedEval (readings pub) st).reg 21 = _ ∧
      (legTail.fixedEval (readings pub) st).reg 22 = _ ∧ (legTail.fixedEval (readings pub) st).mem = _
    simp (config := {decide := true}) [legTail, Code.block, pairAddress, pairIndex, Code.fixedEval,
      Code.evalNat, addressOp, h₂₁,h₂₂,h₂₀,h3,h10,h1,st]
    rfl

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalNativeSequence

/-!
# Factoring native returning paths at a sequence boundary

A full event records the complete choice tape consumed by its instruction, including a
private cell call. Hence two returns from the same machine state with compatible event
histories reach the same halt. This identifies the dependent sum of consecutive returns
with the returns of the sequenced program, including the sign of each private call.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Two halted prefixes of one event history agree, including the registers and memory
at the halt. The individual instructions may call private machines. -/
theorem NativePrefix.eq_of_shared_events {S : Type*} {P : S → TeamRAM.Instr w S}
    {s m es t mt fs z mz} (a : NativePrefix P s m es t mt) (ha : P t = .accept)
    (b : NativePrefix P s m fs z mz) (hb : P z = .accept)
    {tail tail' : List (TeamRAM.Event w)} (shared : es ++ tail = fs ++ tail') :
    es = fs ∧ t = z ∧ mt = mz := by
  induction a generalizing fs z mz tail tail' with
  | nil =>
    cases b with
    | nil => exact ⟨rfl,rfl,rfl⟩
    | cons h _ _ => simp [ha,TeamRAM.Instr.action] at h
  | @cons s m act bits next sign rs t mt actA stepA _ ih =>
    cases b with
    | nil => simp [hb,TeamRAM.Instr.action] at actA
    | @cons _ _ act' bits' next' sign' rs' _ _ actB stepB restB =>
      obtain rfl := Option.some.inj (actA.symm.trans actB)
      have headTail := List.cons.inj shared
      obtain rfl := congrArg TeamRAM.Event.choices headTail.1
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (stepA.symm.trans stepB))
      obtain ⟨rfl,rfl,rfl⟩ := ih ha restB hb headTail.2
      exact ⟨rfl,rfl,rfl⟩

/-- Two normal returns of the same structured fragment cannot give distinct prefixes
of a common event history. -/
theorem Runs.eq_of_shared_events {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m es t mt fs z mz} (a : Runs pub macros c s m es t mt)
    (b : Runs pub macros c s m fs z mz) {tail tail' : List (TeamRAM.Event w)}
    (shared : es ++ tail = fs ++ tail') : es = fs ∧ t = z ∧ mt = mz := by
  obtain ⟨he, hs, hm⟩ := (DiagonalResidueRAM.at_last a).eq_of_shared_events
    (c.fetch_finish pub macros t) (DiagonalResidueRAM.at_last b) (c.fetch_finish pub macros z) shared
  exact ⟨he,congrArg TeamOpcode.State.reg hs,hm⟩

namespace Evaluator

/-- Normal returning executions with their chronological events, final register bank
and final shared memory. -/
def Returns (c : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) :=
  {z : List (TeamRAM.Event w) × Bank w × Memory w // Runs pub macros c s m z.1 z.2.1 z.2.2}

variable (a b : Code) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)

private def join :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) →
    Returns (.seq a b) pub macros s m
  | ⟨x,y⟩ => ⟨⟨x.val.1 ++ y.val.1,y.val.2⟩,x.property.seq y.property⟩

/-- Joining successive runs is a bijection. The second run starts in exactly the
register bank and shared memory returned by the first. -/
noncomputable def seqReturnEquiv :
    (Σ x : Returns a pub macros s m, Returns b pub macros x.val.2.1 x.val.2.2) ≃
    Returns (.seq a b) pub macros s m := by
  apply Equiv.ofBijective (join a b pub macros s m)
  constructor
  · rintro ⟨⟨⟨es,t,mt⟩,ra⟩,⟨⟨fs,z,mz⟩,rb⟩⟩ ⟨⟨⟨es',t',mt'⟩,ra'⟩,⟨⟨fs',z',mz'⟩,rb'⟩⟩ h
    have he := congrArg Subtype.val h
    change (⟨es ++ fs,z,mz⟩ : List (TeamRAM.Event w) × Bank w × Memory w) = ⟨es' ++ fs',z',mz'⟩ at he
    obtain ⟨history,final⟩ := Prod.mk.inj he
    obtain ⟨rfl,rfl,rfl⟩ := ra.eq_of_shared_events ra' history
    obtain rfl := List.append_cancel_left history
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj final
    rfl
  · rintro ⟨⟨es,z,mz⟩,run⟩
    obtain ⟨t,mt,fs,gs,he,ra,rb⟩ := Runs.seq_iff.mp run
    exact ⟨⟨⟨⟨fs,t,mt⟩,ra⟩,⟨⟨gs,z,mz⟩,rb⟩⟩,Subtype.ext (Prod.ext he.symm rfl)⟩

/-- The chronological trace of a composed execution and both pieces of its final
state are the expected ones. -/
theorem seqReturnEquiv_val (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val = (x.val.1 ++ y.val.1,y.val.2) := rfl

/-- The integer weight of the joined execution multiplies the signed weights of its
stages, including the signs returned by private cell programs. -/
theorem seqReturnEquiv_weight (x : Returns a pub macros s m)
    (y : Returns b pub macros x.val.2.1 x.val.2.2) :
    TeamContraction.pathWeight (seqReturnEquiv a b pub macros s m ⟨x,y⟩).val.1 =
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  rw [seqReturnEquiv_val]
  simp [TeamContraction.pathWeight]

/-- The sum over a finite family of real sequenced returns is the iterated signed
sum over first-stage runs and the second-stage runs available in each resulting state. -/
theorem seqReturn_signed_sum [Fintype (Returns a pub macros s m)]
    [∀ x : Returns a pub macros s m, Fintype (Returns b pub macros x.val.2.1 x.val.2.2)]
    [Fintype (Returns (.seq a b) pub macros s m)] :
    (∑ p : Returns (.seq a b) pub macros s m, TeamContraction.pathWeight p.val.1) =
    ∑ x : Returns a pub macros s m, ∑ y : Returns b pub macros x.val.2.1 x.val.2.2,
      TeamContraction.pathWeight x.val.1 * TeamContraction.pathWeight y.val.1 := by
  classical
  rw [← (seqReturnEquiv a b pub macros s m).sum_comp, Fintype.sum_sigma]
  simp only [seqReturnEquiv_weight]

end Evaluator
end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsIdentityStep

/-! # The native one-bit equality test on the identity branch -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

variable {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}

private theorem afterDet {c d s m es t mt fs u mu}
    (first : Runs pub macros c s m es t mt) (det : c.deterministic = true)
    (both : Runs pub macros (.seq c d) s m fs u mu) :
    ∃ gs, Runs pub macros d t mt gs u mu := by
  cases both with
  | atom h => cases h
  | seq r tail =>
    obtain ⟨_, rfl, rfl⟩ := first.unique_of_deterministic det r
    exact ⟨_, tail⟩

private theorem requireEq_sound {i j s m es t mt} (r : Runs pub macros (requireEq i j) s m es t mt) :
    s i = s j := by
  by_contra hn
  cases r with
  | atom h => cases h
  | ifEq h =>
    rw [ite_eq_right hn] at h
    cases h with | atom h => cases h

/-- The physical comparison has the same truth value as the equality of the two
addressed memory words. On success the sole persistent register change is the increment. -/
private theorem compareOne (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) :
    ((∃ es t mt, Runs pub macros identityPinStep s m es t mt) →
      m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) ∧
    (m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) →
      ∃ es t, Runs pub macros identityPinStep s m es t m ∧ Ready L (x+1) t) := by
  obtain ⟨es, a, first, _, ready, read⟩ := fetchLivePin_run L x pub macros m s h hl ha
  let b := Function.update a (16 : Reg) (a 11 + a 6)
  let c := Function.update b (15 : Reg) (m (b 16).val)
  have add : Runs pub macros (.binary .add 16 11 6) a m [tick w] b m :=
    Runs.localStep m rfl rfl
  have load := Runs.load pub macros 15 16 b m
  have addr : (b 16).val = L.starbase + x := by
    change (Function.update a (16 : Reg) _ 16).val = _
    rw [Function.update_self, Fin.val_add]
    change (readings a 11 + readings a 6) % (2^w) = _
    rw [ready.starbase, ready.cursor, Nat.mod_eq_of_lt hb]
  have actual : c 14 = m (livePinAddress L.teams L.literal L.link x) := by
    simpa (config := { decide := true }) [c, b] using (Fin.ext read : a 14 = _)
  have refVal : c 15 = m (L.starbase+x) := by simp [c, addr]
  constructor
  · rintro ⟨fs, u, mu, both⟩
    obtain ⟨gs, tail⟩ := afterDet first (by decide) both
    obtain ⟨ks, tail⟩ := afterDet add (by decide) tail
    obtain ⟨js, tail⟩ := afterDet load (by decide) tail
    change Runs _ _ (.seq (requireEq 14 15) (.binary .add 6 6 1)) c m _ _ _ at tail
    cases tail with
    | atom hc => cases hc
    | seq chk _ => exact actual.symm.trans ((requireEq_sound chk).trans refVal)
  · intro eqWord
    have same : c 14 = c 15 := actual.trans (eqWord.trans refVal.symm)
    have chk : Runs pub macros (requireEq 14 15) c m [tick w, tick w] c m :=
      .ifEq (by rw [ite_eq_left same]; exact Runs.localStep _ rfl rfl)
    let t := Function.update c (6 : Reg) (c 6 + c 1)
    have inc : Runs pub macros (.binary .add 6 6 1) c m [tick w] t m := Runs.localStep _ rfl rfl
    refine ⟨_, t, first.seq (add.seq (load.seq (chk.seq inc))), ?_⟩
    have hcursor : (a 6).val = x := ready.cursor
    have hone : (a 1).val = 1 := ready.one
    cases ready
    constructor <;> simp_all (config := { decide := true }) [t, c, b, readings,
      Fin.val_add, Nat.mod_eq_of_lt hx]

/-- If the actual live pin equals the advised reference word, the native step returns
with the cursor advanced and its tick cost bounded by the fixed code size. -/
theorem identityPinStep_run (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w)
    (he : m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x)) :
    ∃ es t, Runs pub macros identityPinStep s m es t m ∧
      traceCost es ≤ identityPinStep.slots ∧ Ready L (x+1) t := by
  obtain ⟨es,t,r,post⟩ := (compareOne L x pub macros m s h hl ha hb hx).2 he
  exact ⟨es,t,r,r.cost_le_slots (by decide),post⟩

/-- Every returning comparison confirms equality at the actual addresses, preserves
all memory and advances the cursor exactly once within the same fixed tick bound. -/
theorem identityPinStep_sound (L : Layout) (x : ℕ) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (s : Bank w) (h : Ready L x s)
    (hl : 0 < L.literal) (ha : livePinAddress L.teams L.literal L.link x < 2^w)
    (hb : L.starbase+x < 2^w) (hx : x+1 < 2^w) {es t mt}
    (r : Runs pub macros identityPinStep s m es t mt) :
    m (livePinAddress L.teams L.literal L.link x) = m (L.starbase+x) ∧
      mt = m ∧ Ready L (x+1) t ∧ traceCost es ≤ identityPinStep.slots := by
  obtain ⟨necessity, sufficient⟩ := compareOne L x pub macros m s h hl ha hb hx
  have same := necessity ⟨_, _, _, r⟩
  obtain ⟨fs,u,rr,post⟩ := sufficient same
  obtain ⟨_,rfl,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨same, rfl, post, r.cost_le_slots (by decide)⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueAdviceCircuit

/-!
# Circuits for the actual branch equations

The polynomials used by the residue reader are the full cleared equations
produced by the chosen `CurveAdvice`. Their weighted sum of all degree-component
coordinates is computed by one shared grammar table. The coordinate pins and
affine deformation add only linearly many gates. This is a formal-polynomial
identity over the advice field, including when that field is finite.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable MvPolynomial
open scoped BigOperators Classical

variable {E : Type*} [Field E]

/-- Bound on the gate count of a selected full affine row, including its chart pins. -/
def adviceGateBudget (v k s : ℕ) :=
  tableGateBudget v (v+s+1) (k+1) + 2*(parameterCount v k s + 1) + 7

private theorem numbered_weightedTable (v k s : ℕ) (a : E)
    [Fintype (DegreeMonomial (Fin v) (k+1))] :
    (∑ i : DegreeMonomial (Fin v) (k+1), numberedTable E v k s i * C (a ^ digitExponent (k+2) i.val)) =
      weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
        (fun i => a^((k+2)^i.val)) (Fin.last k) 0 := by
  rw [weightedTable_eq_coordinateSum]
  let P := (universalGrammar (Fin v) (State (Fin v) s) (k+1)).eval (Fin.last k) 0
  have hh : P.IsHomogeneous (k+1) := (universalGrammar ..).eval_isHomogeneous (Fin.last k) 0
  let inc (i : P.support) : DegreeMonomial (Fin v) (k+1) :=
    ⟨i.val, Classical.byContradiction fun h => (mem_support_iff.mp i.property) (hh.coeff_eq_zero h)⟩
  have hin : Function.Injective inc := fun i j he => Subtype.ext (congrArg (fun a : DegreeMonomial (Fin v) (k+1) => a.val) he)
  change _ = ∑ i ∈ P.support, rename _ (map (Int.castRingHom E) (P.coeff i)) * C _
  rw [← Finset.sum_coe_sort P.support]
  symm
  apply Fintype.sum_of_injective inc hin
  · intro i hi
    have h : i.val ∉ P.support := fun hm => hi ⟨⟨i.val,hm⟩,Subtype.ext rfl⟩
    change rename _ (map (Int.castRingHom E) (P.coeff i.val)) * C _ = 0
    rw [notMem_support_iff.mp h, map_zero, map_zero, zero_mul]
  · intro i
    rfl

private theorem chartDen_size {h : ℕ} (k : Option (Fin h)) :
    circuitSize (affineChartDen (K := E) k) = 0 := by
  cases k with
  | none => exact circuitSize_C (σ := Fin h) (1 : E)
  | some j => exact circuitSize_X j

private theorem chartRename_size {h : ℕ} (a : MvPolynomial (Fin h) E) :
    circuitSize (rename some a) ≤ circuitSize a := by
  rw [rename_eq_aeval]
  exact circuitSize_projection_le (fun j => Sum.inl (some j)) a

/-- The circuit bound for the literal equation of Proposition 9.2, not just its
evaluation on the finite coefficient field. -/
theorem CurveAdvice.equations_circuitSize (v k s : ℕ) [Fintype (DegreeMonomial (Fin v) (k+1))]
    (advice : CurveAdvice E (parameterCount v k s)) (c : DegreeMonomial (Fin v) (k+1) → E)
    (B : ℕ) (i : Fin (parameterCount v k s)) :
    circuitSize (advice.equations (numberedTable E v k s) c
      (fun ν => digitExponent (k+2) ν.val) B i) ≤ adviceGateBudget v k s := by
  let h := parameterCount v k s
  let a := advice.scalar i
  let out := weightedTable v (Fintype.card (Fin v)+s+1) (k+1) (Fintype.equivFin _)
    (fun j => a^((k+2)^j.val)) (Fin.last k) 0
  let den : MvPolynomial (Fin h) E := affineChartDen advice.chart
  let num : MvPolynomial (Fin h) E := affineChartNum advice.chart i
  let e (ν : DegreeMonomial (Fin v) (k+1)) := digitExponent (k+2) ν.val
  let offset := weightedOffset c advice.pins advice.pinValue e B a
  let term (j : advice.pins) : MvPolynomial (Fin h) E :=
    affineChartDen ((_root_.finSuccEquiv h) j.val) * C (a ^ residualExponent e B advice.pins (.inr j))
  have hout : circuitSize out ≤ tableGateBudget v (v+s+1) (k+1) := by
    simpa only [Fintype.card_fin] using circuitSize_weightedTable
      (n := k+1) (h := Fintype.card (Fin v)+s+1) (Fintype.equivFin _) (fun j => a^((k+2)^j.val))
      (Fin.last k) 0
  have hd : circuitSize den = 0 := chartDen_size _
  have hn : circuitSize num = 0 := chartDen_size _
  have hb : circuitSize (∑ j, term j) ≤ (h+1)*2 := by
    refine (HittingSet.circuitSize_finsetSum_le Finset.univ term 1 (fun j _ => ?_)).trans ?_
    · dsimp only [term]
      exact (circuitSize_binOp_le .mul ..).trans (by rw [chartDen_size, circuitSize_C])
    · rw [Finset.card_univ, Fintype.card_coe]
      exact Nat.mul_le_mul_right 2 (by simpa only [Fintype.card_fin] using advice.pins.card_le_univ)
  have ho := circuitSize_binOp_le .sub out (C offset)
  have hdo := circuitSize_binOp_le .mul den (out - C offset)
  have hrow := (chartRename_size _).trans (circuitSize_binOp_le .add (den*(out-C offset)) (∑ j, term j))
  have ht := circuitSize_binOp_le .mul (C (advice.target i)) den
  have hsub := (chartRename_size _).trans (circuitSize_binOp_le .sub num (C (advice.target i)*den))
  have hp := circuitSize_binOp_le .mul (X (none : Option (Fin h)))
    (rename some (num - C (advice.target i) * den))
  have hsum := circuitSize_binOp_le .add (rename some (den*(out-C offset) + ∑ j, term j))
    (X none * rename some (num - C (advice.target i)*den))
  rw [CurveAdvice.equations, affineEquation, affineSlice_weighted, numbered_weightedTable]
  change circuitSize (rename some (den*(out-C offset) + ∑ j, term j) +
    X none * rename some (num - C (advice.target i)*den)) ≤ _
  simp only [BinOp.apply, circuitSize_C, circuitSize_X, hd, hn] at ho hdo hrow ht hsub hp hsum
  unfold adviceGateBudget
  dsimp only [h] at *
  omega

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.DiagonalTallyReportGuess

/-! # Exactly one native guess per actual supplemental report bit -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace DiagonalTallyCellReports

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM RoutingISA DiagonalResidueRAM

/-- The public length has already been computed from the owned cell's actual
weighted positions and fixed gadget fields. Registers 22 and 18 are its base and length. -/
def guessSetup : Code := .block [.copy 33 18,.constant 38 1,.constant 39 0,.copy 40 22,.constant 41 0]

/-- Guess the compact report bank once, before the cell's private macro reads it. -/
def guessReports : Code := .seq guessSetup (.whileLt 41 33 guessBody)

/-- Any prescribed sequence of raw report bits has one positive native run; only
its compact external interval is written. Registers below 33 remain caller-owned. -/
theorem guessReports_runs {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start : ℕ) (bs : List Bool) (hs : (s 22).val=start)
    (hn : (s 18).val=bs.length) (hspace : start+bs.length<2^w) :
    ∃ es z, Runs pub mac guessReports s m es z (putBits m start bs) ∧
      TraceOK es bs (6*bs.length+6) ∧ (∀ j : Reg, j.val<33 → z j=s j) := by
  let a := effect false s m guessSetup
  let d : Frame := ⟨(s 32).val,bs.length,(s 34).val,(s 35).val,(s 36).val,(s 37).val⟩
  have valword (x : Word w) : x=word w x.val := Fin.ext (word_val w x.val x.isLt).symm
  have header : d.stable a.bank ∧ a.bank 41=word w 0 ∧ a.bank 40=word w start ∧ a.mem=m ∧
      TraceOK a.trace [] 5 := by
    simp [a,d,guessSetup,Code.block,effect,Frame.stable,Frame.loaded,Function.update,TraceOK,tick,
      ← hn,← hs]
    exact ⟨⟨⟨valword _,valword _,valword _,valword _,valword _,valword _⟩,rfl⟩,valword _⟩
  obtain ⟨stable,i,cur,mem,tr⟩ := header
  obtain ⟨z,⟨es,rr,hr⟩,_,_⟩ := guess_loop pub mac d bs a.bank m 0 start
    stable i cur (by simp [d]) (by change bs.length<2^w; omega) hspace
  have first := effect_runs pub mac false s m guessSetup (by decide)
  change Runs pub mac guessSetup s m a.trace a.bank a.mem at first
  rw [mem] at first
  refine ⟨_,z,first.seq rr,?_,?_⟩
  · rw [show 6*bs.length+6=5+(6*bs.length+1) by omega]
    simpa only [List.nil_append] using tr.append hr
  intro j hj
  have keeps : ∀ r : Reg, r.val<33 → guessReports.keeps r=true := by decide
  exact (first.seq rr).keepsReg (keeps j hj)

/-- Every returning path guesses exactly the bits it wrote. This includes arbitrary
machine tapes, even if a caller supplies extra choices. -/
theorem guessReports_cover {w : ℕ} (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (start len : ℕ) (hs : (s 22).val=start) (hn : (s 18).val=len)
    (hspace : start+len<2^w) {es z mt} (run : Runs pub mac guessReports s m es z mt) :
    ∃ bs, bs.length=len ∧ TraceOK es bs (6*len+6) ∧ mt=putBits m start bs := by
  let stream := es.flatMap TeamRAM.Event.choices ++ List.replicate len false
  have hlen : len ≤ stream.length := by simp [stream]
  let bs := stream.take len
  have hb : bs.length=len := by simp [bs,hlen]
  obtain ⟨fs,t,r,tr,_⟩ := guessReports_runs pub mac s m start bs hs (hn.trans hb.symm) (hb ▸ hspace)
  have he : es.flatMap TeamRAM.Event.choices ++ List.replicate len false =
      fs.flatMap TeamRAM.Event.choices ++ stream.drop len := by rw [tr.2.1]; exact (List.take_append_drop ..).symm
  obtain ⟨rfl,_,hm⟩ := unique_returns (c := guessReports) (by decide) run r he
  exact ⟨bs,hb,hb ▸ tr,hm⟩

end DiagonalTallyCellReports

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableOrdinalEquiv

/-! # The physical ordinal table partitions each unordered demand list

Every bit of every nonlocal descriptor has exactly one position in its pair. Conversely,
every position below the stored pair width comes from one descriptor and one local bit.
Empty and co-located intervals contribute no positions.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open Finset

/-- A bit of a nonlocal descriptor for the specified unordered team pair. -/
abbrev TableLayout.RecordBit (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :=
  {x : Fin l.count × ℕ // (row x.1).first ≠ (row x.1).second ∧
    l.pairKey (row x.1).first (row x.1).second = key ∧ x.2 < (row x.1).width}

private theorem covers_prefix (l : TableLayout) (row : ℕ → TableRow) (key n q : ℕ)
    (hq : q < l.pairWidth row n key) :
    ∃ i < n, (row i).first ≠ (row i).second ∧ l.pairKey (row i).first (row i).second = key ∧
      l.ordinal row i ≤ q ∧ q < l.ordinal row i+(row i).width := by
  induction n with
  | zero => simp [TableLayout.pairWidth] at hq
  | succ n ih =>
    by_cases hprev : q < l.pairWidth row n key
    · obtain ⟨i,hi,hr⟩ := ih hprev
      exact ⟨i, hi.trans (Nat.lt_succ_self _), hr⟩
    · have he : l.pairWidth row (n+1) key = l.pairWidth row n key +
          if (row n).first ≠ (row n).second ∧ l.pairKey (row n).first (row n).second = key then (row n).width else 0 :=
        Finset.sum_range_succ ..
      rw [he] at hq
      split at hq
      next h =>
        have ho : l.ordinal row n = l.pairWidth row n key := by simp [TableLayout.ordinal, h.1, h.2]
        exact ⟨n,Nat.lt_succ_self n,h.1,h.2,ho ▸ Nat.le_of_not_gt hprev,ho ▸ hq⟩
      next => omega

/-- Add the prefix before a descriptor to its local bit number. -/
def TableLayout.recordBitOrdinal (l : TableLayout) (row : ℕ → TableRow) (key : ℕ)
    (b : l.RecordBit row key) : Fin (l.pairWidth row l.count key) :=
  ⟨l.ordinal row b.val.1+b.val.2, (Nat.add_lt_add_left b.property.2.2 _).trans_le
    ((l.ordinal_add_width_le row b.val.1.isLt b.property.1).trans_eq
      (congrArg (l.pairWidth row l.count) b.property.2.1))⟩

/-- The half-open intervals from distinct records of the same unordered pair are disjoint. -/
theorem TableLayout.recordBitOrdinal_injective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Injective (l.recordBitOrdinal row key) := by
  rintro ⟨⟨i,a⟩,hi⟩ ⟨⟨j,b⟩,hj⟩ eq
  have val := congrArg Fin.val eq
  change l.ordinal row i+a = l.ordinal row j+b at val
  have same : i = j := by
    rcases lt_trichotomy i j with h | h | h
    · have hsep := l.ordinal_order row h hi.1 hj.1 (hi.2.1.trans hj.2.1.symm)
      have ha : a < (row i).width := hi.2.2
      omega
    · exact h
    · have hsep := l.ordinal_order row h hj.1 hi.1 (hj.2.1.trans hi.2.1.symm)
      have hb : b < (row j).width := hj.2.2
      omega
  subst j
  exact Subtype.ext (Prod.ext rfl (Nat.add_left_cancel val))

/-- Every bit of a physically transmitted demand list belongs to an actual descriptor. -/
theorem TableLayout.recordBitOrdinal_surjective (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    Function.Surjective (l.recordBitOrdinal row key) := by
  intro q
  obtain ⟨i,hi,hne,hk,hle,hlt⟩ := covers_prefix l row key l.count q.val q.isLt
  refine ⟨⟨(⟨i,hi⟩,q.val-l.ordinal row i),hne,hk,by change q.val-l.ordinal row i < (row i).width; omega⟩,
    Fin.ext ?_⟩
  change l.ordinal row i + (q.val-l.ordinal row i) = q.val
  omega

/-- The exact bijection from nonlocal interval bits to the finite ordinal used for
round-robin relay assignment. Its forward map is the native prefix-plus-local-bit address. -/
noncomputable def TableLayout.recordBitsEquiv (l : TableLayout) (row : ℕ → TableRow) (key : ℕ) :
    l.RecordBit row key ≃ Fin (l.pairWidth row l.count key) :=
  Equiv.ofBijective (l.recordBitOrdinal row key) ⟨l.recordBitOrdinal_injective row key, l.recordBitOrdinal_surjective row key⟩

/-- In the final native table, reading a record's starting ordinal and adding its bit
offset gives the forward value of the descriptor bijection. -/
theorem TableLayout.Image.ordinal_read {l : TableLayout} {row : ℕ → TableRow} {before after : ℕ → ℕ}
    (image : l.Image row before after) (key : ℕ) (b : l.RecordBit row key) :
    after (l.ordinals+b.val.1)+b.val.2 = (l.recordBitsEquiv row key b).val :=
  congrArg (· + b.val.2) (image.ordinals _ b.val.1.isLt)

end RoutingISA

end BorderVNP
end Computability
end OAI

end
