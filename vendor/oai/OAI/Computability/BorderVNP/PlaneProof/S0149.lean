module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0140
public import OAI.Computability.BorderVNP.PlaneProof.S0121
public import OAI.Computability.BorderVNP.PlaneProof.S0062
public import OAI.Computability.BorderVNP.PlaneProof.S0108
public import OAI.Computability.BorderVNP.PlaneProof.S0141

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.CubeISALengthScan

/-! # Executing the read-only scans at finite word width -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CubeLengths

open VPVNP.BurstRAM Finset

variable {w : ℕ} {pub : Arg → Word w} {mac : TeamOpcode.Macros w 8}

/-- Reflect a fitted read-only guard, using its real execution and exact register image. -/
theorem readTest (c : Code) (s : Bank w) (m : Memory w)
    (ok : Prop) (P : NatState → Prop) (det : c.deterministic = true)
    (fit : c.relaxReject.safeReadOnly w (readings pub) (readings m) (readings s))
    (guard : c.safeReadOnly w (readings pub) (readings m) (readings s) ↔ ok)
    (out : P ⟨c.evalNat (readings pub) (readings m) (readings s), readings m⟩) :
    TestRun pub mac c s m c.slots ok P := by
  have run (good : ok) : BoundedRun pub mac c s m c.slots P := by
    obtain ⟨es,t,r,cap,eq⟩ := c.runReadOnly pub mac m s (guard.mpr good)
    exact ⟨es,t,m,r,cap,show P ⟨readings t,readings m⟩ by rw [eq]; exact out⟩
  refine ⟨run,fun r => ?_⟩
  have pass := guard.mp (r.checked det fit)
  exact ⟨pass,((run pass).asTest det).sound r |>.2⟩

/-- The cursor, exclusive bound, two loop operands, increment and pivot, together with
the caller-visible values retained after each visited position. -/
structure ScanState (regs : Reg → ℕ) (mem : ℕ → ℕ) (N A B V i : ℕ) (z : NatState) : Prop where
  /-- All words and low registers survive. -/
  kept : Kept regs mem z
  /-- Current flat ordinal or coordinate. -/
  cursor : z.reg 56 = i
  /-- The loop's exclusive bound. -/
  limit : z.reg 57 = N
  /-- Computed row or column-total base. -/
  left : z.reg 58 = A
  /-- Declared row base or candidate coordinate. -/
  right : z.reg 59 = B
  /-- Increment operand. -/
  one : z.reg 60 = 1
  /-- Width of the candidate, or zero during row verification. -/
  value : z.reg 61 = V

private theorem frameSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (readFrame d 62 63 f).safeReadOnly w p m s ↔ p 0+f.val < 2^w := by
  simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
  omega

/-- Both address additions of a secondary field read fit the runtime word. -/
theorem fieldSafe (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ)
    (hf : p 0+63 < 2^w) (hh : frameField p m 63+f.val < 2^w) :
    (field d f).safeReadOnly w p m s := by
  simp (config := {decide := true}) [field,Code.block,Code.safeReadOnly,frameSafe,readFrameFixed,
    Code.evalNat,addressOpFits,hf,hh]
  omega

/-- Natural register image of a secondary field read. -/
theorem fieldValue (d : Reg) (f : Word 8) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (field d f).evalNat p m s =
      Function.update (Function.update (Function.update s 63 f.val) 62 (frameField p m 63 + f.val)) d
        (m (frameField p m 63 + f.val)) := by
  simp (config := {decide := true}) [field,Code.block,Code.evalNat,readFrameFixed,addressOp,
    Function.update_comm (by decide : (63 : Reg) ≠ 62)]

/-- Read-only execution preserves caller-visible state if all destinations are scratch. -/
theorem keptEval {regs : Reg → ℕ} {mem : ℕ → ℕ} {s : Bank w} {m : Memory w}
    (c : Code) (p : Arg → ℕ) (hc : c.protects 56 = true) (hk : Kept regs mem (.ofWords s m)) :
    Kept regs mem ⟨c.evalNat p (readings m) (readings s),readings m⟩ :=
  ⟨hk.1,fun j hj => (c.evalNat_protected _ _ _ hc j hj).trans (hk.2 j hj)⟩

private theorem setup (forRows : Bool) (s : Bank w) (m : Memory w)
    (h : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    let c := if forRows then rowSetup else minSetup
    TestRun pub mac c s m c.slots True (ScanState (readings s) (readings m)
      (if forRows then l.entries else l.coordinates)
      (if forRows then l.actual else l.totals) (if forRows then l.claimed else l.chosen) 0 0) := by
  have ok (d : Reg) (f : Word 8) (hf : f.val ≤ 5) (z : Reg → ℕ) :=
    fieldSafe d f (readings pub) (readings m) z h.primary (by have := h.header; omega)
  have hw : 1 < 2^w := by have := h.primary; omega
  have zero : 0 < 2^w := Nat.two_pow_pos _
  have init : Kept (readings s) (readings m) (.ofWords s m) := ⟨rfl, fun _ _ => rfl⟩
  have fits0 := ok 58 0 (by decide)
  have fits1 := ok 59 1 (by decide)
  have fits2 := ok 57 2 (by decide)
  have fits3 := ok 58 3 (by decide)
  have fits4 := ok 57 4 (by decide)
  have fits5 := ok 59 5 (by decide)
  cases forRows <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    apply readTest _ s m True _ (by decide)
  all_goals first
    | change rowSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | change minSetup.safeReadOnly w (readings pub) (readings m) (readings s)
    | skip
  all_goals first
    | solve | simp (config := {decide := true}) [minSetup,rowSetup,Code.block,Code.safeReadOnly,
          fits0,fits1,fits2,fits3,fits4,fits5,hw,zero]
    | refine ⟨keptEval _ _ (by decide) init,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [layout,minSetup,rowSetup,Code.block,Code.evalNat,fieldValue]

private theorem evalReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).evalNat p m s = s := by simp [requireEq,Code.evalNat]

private theorem safeReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).safeReadOnly w p m s ↔ s x = s y := by simp [requireEq,Code.safeReadOnly]

private theorem fitReqEq (x y : Reg) (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    (requireEq x y).relaxReject.safeReadOnly w p m s := by
  simp [requireEq,Code.relaxReject,Code.safeReadOnly]

/-- Native row-equality scan, starting at the beginning of both arrays. -/
theorem rows_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac rows s m (rowSetup.slots + l.entries*(rowBody.slots+1)+1)
      (RowsAgree l (readings m)) (Kept (readings s) (readings m)) := by
  let p := readings pub
  let mem := readings m
  let l := layout p mem
  let I := ScanState (readings s) mem l.entries l.actual l.claimed 0
  let good i := mem (l.actual+i) = mem (l.claimed+i)
  have step (i : ℕ) (hi : i < l.entries) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac rowBody t mt rowBody.slots (good i) (I (i+1)) := by
    have a : l.actual+i < 2^w := by have := fit.actual; change l.actual + l.entries ≤ _ at this; omega
    have b : l.claimed+i < 2^w := by have := fit.claimed; change l.claimed + l.entries ≤ _ at this; omega
    have count : l.entries < 2^w := (m (frameField p mem 63+2)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.actual := hs.left
    have h59 : readings t 59 = l.claimed := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, .binary .add 63 59 56,
        .load 63 63, (requireEq 62 63).relaxReject, .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        evalReqEq,fitReqEq,Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,a,b,inc]
    · simp (config := {decide := true}) [rowBody,Code.block,safeReqEq,Code.safeReadOnly,evalReqEq,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,hm,a,b,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [rowBody,Code.block,evalReqEq,Code.evalNat,addressOp,
          h56,h58,h59,h60] <;> first | exact hs.limit | exact hs.value
  have init := setup (mac := mac) true s m fit
  apply (init.seq fun t mt hz => test_counted_loop 56 57 rowBody l.entries (fun _ => rowBody.slots)
      good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _) t mt hz).mono
  · simp [Finset.sum_const,Nat.add_assoc,l,mem,p]
  · simp [RowsAgree,good,l,mem,p]
  · exact fun _ hz => hz.kept

private theorem minGuard_eval (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.evalNat p m s = s := by simp [minGuard,requireLt,Code.evalNat]

private theorem minGuard_safe (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.safeReadOnly w p m s ↔ if s 56 < s 59 then s 61 < s 62 else s 61 ≤ s 62 := by
  by_cases h : s 56 < s 59 <;> simp [minGuard,requireLt,Code.safeReadOnly,h]

private theorem minGuard_fit (p : Arg → ℕ) (m : ℕ → ℕ) (s : Reg → ℕ) :
    minGuard.relaxReject.safeReadOnly w p m s := by
  simp [minGuard,requireLt,Code.relaxReject,Code.safeReadOnly]

private theorem ifLtReject {x y : Reg} {body : Code} {s : Bank w} {m : Memory w}
    {good : Prop} {P : NatState → Prop} {cost : ℕ}
    (next : s x < s y → TestRun pub mac body s m cost good P) :
    TestRun pub mac (.ifLt x y body .reject) s m (cost+1) (s x < s y ∧ good) P := by
  constructor
  · rintro ⟨lt,g⟩
    obtain ⟨es,t,mt,r,cap,post⟩ := (next lt).complete g
    exact ⟨_,t,mt,Runs.ifLt (by simpa [lt] using r),
      show 1+traceCost es ≤ cost+1 by omega,post⟩
  · intro es t mt r
    cases r with
    | atom atomic _ _ => cases atomic
    | ifLt run =>
      by_cases lt : s x < s y
      · rw [ite_eq_left lt] at run
        obtain ⟨ok,post⟩ := (next lt).sound run
        exact ⟨⟨lt,ok⟩,post⟩
      · rw [ite_eq_right lt] at run
        cases run with | atom ha _ _ => cases ha

/-- Range-check the raw coordinate and certify its least-minimizer property against
the actual loaded totals. A bad tie or a surplus coordinate has no returning path. -/
theorem minimum_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac minimum s m (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2)
      (Least l (readings m)) (Kept (readings s) (readings m)) := by
  let mem := readings m
  let p := readings pub
  let l := layout p mem
  let V := mem (l.totals+l.chosen)
  let I := ScanState (readings s) mem l.coordinates l.totals l.chosen V
  let good j := if j < l.chosen then V < mem (l.totals+j) else V ≤ mem (l.totals+j)
  have step (i : ℕ) (hi : i < l.coordinates) (t : Bank w) (mt : Memory w) (hs : I i (.ofWords t mt)) :
      TestRun pub mac minBody t mt minBody.slots (good i) (I (i+1)) := by
    have a : l.totals+i < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
    have count : l.coordinates < 2^w := (m (frameField p mem 63+4)).isLt
    have inc : i+1 < 2^w := by omega
    have h56 : readings t 56 = i := hs.cursor
    have h58 : readings t 58 = l.totals := hs.left
    have h59 : readings t 59 = l.chosen := hs.right
    have h60 : readings t 60 = 1 := hs.one
    have h61 : readings t 61 = V := hs.value
    have hm : readings mt = mem := hs.kept.1
    apply readTest _ t mt _ _ (by decide)
    · change (Code.block [.binary .add 62 58 56, .load 62 62, minGuard.relaxReject,
        .binary .add 56 56 60]).safeReadOnly _ _ _ _
      simp (config := {decide := true}) [Code.block,Code.safeReadOnly,Code.evalNat_relaxReject,
        minGuard_eval,minGuard_fit,Code.evalNat,addressOp,addressOpFits,h56,h58,h60,a,inc]
    · simp (config := {decide := true}) [minBody,Code.block,minGuard_safe,Code.safeReadOnly,minGuard_eval,
        Code.evalNat,addressOp,addressOpFits,h56,h58,h59,h60,h61,hm,a,inc,good]
    · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
        simp (config := {decide := true}) [minBody,Code.block,minGuard_eval,Code.evalNat,addressOp,
          h56,h58,h59,h60,h61]
      exact hs.limit
  have init := setup (mac := mac) false s m fit
  have tail (t : Bank w) (mt : Memory w)
      (hs : ScanState (readings s) mem l.coordinates l.totals l.chosen 0 0 (.ofWords t mt)) :
      TestRun pub mac (.ifLt 59 57 (.seq pivot (.whileLt 56 57 minBody)) .reject) t mt
        (pivot.slots+l.coordinates*(minBody.slots+1)+2)
        (Least l mem) (Kept (readings s) mem) := by
    have guard : t 59 < t 57 ↔ l.chosen < l.coordinates := by
      change readings t 59 < readings t 57 ↔ _
      rw [show readings t 59 = l.chosen from hs.right, show readings t 57 = l.coordinates from hs.limit]
    have next (valid : t 59 < t 57) :
        TestRun pub mac (.seq pivot (.whileLt 56 57 minBody)) t mt
          (pivot.slots + (l.coordinates*(minBody.slots+1)+1)) (∀ j < l.coordinates, good j)
          (Kept (readings s) mem) := by
      have range := guard.mp valid
      have a : l.totals+l.chosen < 2^w := by have := fit.totals; change l.totals+l.coordinates ≤ _ at this; omega
      have h58 : readings t 58 = l.totals := hs.left
      have h59 : readings t 59 = l.chosen := hs.right
      have hm : readings mt = mem := hs.kept.1
      have loadPivot : TestRun pub mac pivot t mt pivot.slots True (I 0) := by
        apply readTest _ t mt _ _ (by decide)
        · change pivot.safeReadOnly _ _ _ _
          simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · simp [pivot,Code.block,Code.safeReadOnly,addressOpFits,h58,h59,a]
        · refine ⟨keptEval _ _ (by decide) hs.kept,?_,?_,?_,?_,?_,?_⟩ <;>
            simp (config := {decide := true}) [pivot,Code.block,Code.evalNat,addressOp,h58,h59,hm,V] <;>
              first | exact hs.cursor | exact hs.limit | exact hs.one
      apply (loadPivot.seq fun z mz hz => test_counted_loop 56 57 minBody l.coordinates
          (fun _ => minBody.slots) good I (fun _ _ hz => ⟨hz.cursor,hz.limit⟩) step 0 (Nat.zero_le _)
          z mz hz).mono
      · simp
      · simp
      · exact fun _ hz => hz.kept
    exact (ifLtReject next).mono (by omega) (by rw [guard]; rfl) (fun _ hz => hz)
  apply (init.seq tail).mono (by simp [l,p,mem,Nat.add_assoc]) (by simp [l,p,mem]) (fun _ hz => hz)

/-- The fixed code returns exactly on matching row declarations and a correctly
tie-broken minimizing coordinate. Its cost is linear in the two scan lengths. -/
theorem check_run (s : Bank w) (m : Memory w) (fit : Fits w (readings pub) (readings m)) :
    let l := layout (readings pub) (readings m)
    TestRun pub mac check s m
      (rowSetup.slots + l.entries*(rowBody.slots+1)+1 +
       (minSetup.slots+pivot.slots+l.coordinates*(minBody.slots+1)+2))
      (RowsAgree l (readings m) ∧ Least l (readings m)) (Kept (readings s) (readings m)) := by
  have rowsPass := rows_run (mac := mac) s m fit
  apply rowsPass.seq
  intro t mt kept
  have hm : readings mt = readings m := kept.1
  have room : Fits w (readings pub) (readings mt) := hm ▸ fit
  have run := minimum_run (mac := mac) t mt room
  apply run.mono (by simp only [hm]; rfl) (by simp only [hm]) ?_
  intro z hz
  exact ⟨hz.1.trans hm,fun j hj => (hz.2 j hj).trans (kept.2 j hj)⟩

end RoutingISA.CubeLengths

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.CubeTeamNativeFrame

/-! # Native frame loading and team-total initialization -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.TeamNative

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Read the group count and its three arrays from fields 74–77.
Field 1 is the common physical team count. -/
def loadTeamLayout : Code := .block [
  .constant 0 0, .constant 1 1, readFrame 3 62 63 1, readFrame 4 62 63 74,
  readFrame 5 62 63 75, readFrame 6 62 63 76, readFrame 7 62 63 77]

/-- Numeric contents of the group-assignment frame. -/
structure Layout.Frame (l : Layout) (frame : ℕ) (mem : ℕ → ℕ) : Prop where
  teamCount : mem (frame+1) = l.r+1
  groupCount : mem (frame+74) = l.groups
  weightBase : mem (frame+75) = l.weights
  totalBase : mem (frame+76) = l.totals
  ownerBase : mem (frame+77) = l.owners

/-- Every parameter used by the scheduler is read from its physical frame. -/
theorem run_loadTeamLayout {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout)
    (fit : readings pub 0+77 < 2^w) (h : l.Frame (readings pub 0) (readings m)) :
    BoundedRun pub macros loadTeamLayout s m loadTeamLayout.slots
      (fun z => l.Ready z ∧ z.mem = readings m) := by
  have safe (d : Reg) (f : Word 8) (z : NatState) (hf : f.val ≤ 77) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ z w (by omega)
  apply (loadTeamLayout.runFixed pub macros s m ?_).mono le_rfl
  · rintro _ rfl
    refine ⟨⟨?_,?_,?_,?_,?_,?_,?_⟩,?_⟩ <;>
      simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedEval,
        readFrame_fixedEval,Code.evalNat,NatState.ofWords,h.teamCount,h.groupCount,
        h.weightBase,h.totalBase,h.ownerBase]
  · simp (config := {decide := true}) [loadTeamLayout,Code.block,Code.fixedSafe,Code.safeReadOnly,
      safe _ _ _ (by decide : (1 : Word 8).val ≤ 77), safe _ _ _ (by decide : (74 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (75 : Word 8).val ≤ 77), safe _ _ _ (by decide : (76 : Word 8).val ≤ 77),
      safe _ _ _ (by decide : (77 : Word 8).val ≤ 77)]
    by_contra he; subst w; simp at fit

/-- Initialize all team totals before the public traversal of the group table. -/
def clearTotals : Code := .seq (.copy 9 0) (.whileLt 9 3 (.block [
  .binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]))

/-- Initialization produces precisely the empty group prefix, preserving all
addresses outside the team-total array. -/
theorem run_clearTotals {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (l : Layout) (ws : ℕ → ℕ) (al : l.Allocated w)
    (ready : l.Ready (.ofWords s m)) :
    BoundedRun pub macros clearTotals s m (4*(l.r+1)+2)
      (fun z => l.Ready z ∧ Tables l ws (readings m) 0 z.mem) := by
  let b := Code.block [.binary .add 12 6 9, .store 12 0, .binary .add 9 9 1]
  let P (i : ℕ) (z : NatState) := l.Ready z ∧ z.reg 9 = i ∧
    z.mem = zeroPrefix l.totals i (readings m)
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 9 = i ∧ z.reg 3 = l.r+1 :=
    ⟨h.2.1,h.1.teamCount⟩
  have step (i : ℕ) (hi : i < l.r+1) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros b u mu 3 (P (i+1)) := by
    let z := NatState.ofWords u mu
    have h0 : z.reg 0 = 0 := h.1.zeroReg
    have h1 : z.reg 1 = 1 := h.1.oneReg
    have h6 : z.reg 6 = l.totals := h.1.totalBase
    have h9 : z.reg 9 = i := h.2.1
    have hf : l.totals+i < 2^w := al.totalsFit ⟨i,hi⟩
    have inc : i+1 < 2^w := Nat.lt_of_le_of_lt hi (h.1.teamCount ▸ (u 3).isLt)
    have safe : b.fixedSafe w (readings pub) z := by
      simp (config := {decide := true}) [b,Code.block,Code.fixedSafe,Code.fixedEval,Code.evalNat,
        Code.safeReadOnly,addressOpFits,h6,h9,h1,hf,inc]
    apply (b.runFixed pub macros u mu safe).mono (by decide)
    rintro y rfl
    refine ⟨h.1.congr (fun j hj => b.fixedEval_protected _ _ (by decide) j hj),?_,?_⟩
    · change (b.fixedEval _ z).reg 9 = i+1
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h9,h1]
    · change (b.fixedEval _ z).mem = _
      simp (config := {decide := true}) [b,Code.block,Code.fixedEval,Code.evalNat,addressOp,h6,h9,h0]
      rw [show z.mem = _ from h.2.2,extend_zeroPrefix]
  have run := ((Code.copy 9 0).runFixed pub macros s m trivial).seq (b := .whileLt 9 3 b)
    (t := (l.r+1-0)*(3+1)+1) (Q := P (l.r+1)) (fun u mu hu =>
    run_counted_loop pub macros 9 3 b (l.r+1) 3 P regs step 0 (by omega) u mu (by
      rw [hu]
      refine ⟨ready.congr (fun j hj => Code.fixedEval_protected _ _ _ (by decide) j hj),?_,?_⟩
      · simpa [Code.fixedEval,Code.evalNat] using ready.zeroReg
      · funext a
        simp [zeroPrefix,Code.fixedEval,NatState.ofWords]))
  apply run.mono (by change 1+(l.r+1-0)*(3+1)+1 ≤ 4*(l.r+1)+2; omega)
  rintro z ⟨hz,_,hm⟩
  rw [hm]
  refine ⟨hz,⟨?_,fun i hi => False.elim (Nat.not_lt_zero i hi),?_⟩⟩
  · intro j
    simp [zeroPrefix,loads,j.isLt]
  · intro a ht _
    have hn : ¬ (l.totals ≤ a ∧ a < l.totals+(l.r+1)) := by
      rintro ⟨hlo,hhi⟩
      exact ht ⟨a-l.totals,by omega⟩ (by dsimp; omega)
    simp [zeroPrefix,hn]

end Cube.TeamNative

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketPrefix

/-! # Executing stable counting-sort header construction in linear work -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clear and count the histogram, reset the accumulator, then prefix-scan the cells. -/
def prefixProgram : Code := (forEach 10 4 clearStep).seq ((forEach 10 3 countStep).seq
  ((Code.constant 15 0).seq (forEach 10 4 scanStep)))

private theorem reset_preserves {l : Layout} {before z : NatState} (p : l.Preserved before z)
    (pub : Arg → ℕ) {r : Reg} (hr : 8 ≤ r.val) :
    l.Preserved before ((Code.constant r 0).fixedEval pub z) :=
  preserved_fixed p _ _ (by simpa [Code.protects] using hr) (fun _ _ _ => rfl)

private theorem run_clear {l : Layout} {w : ℕ} (fit : l.Fits w)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    {before : NatState} (preserved : l.Preserved before (.ofWords s m)) :
    BoundedRun pub mac (forEach 10 4 clearStep) s m (2+l.cells*(clearStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = 0) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.countAddr c.val) = 0
  apply (forEach_run pub mac 10 4 clearStep l.cells clearStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => h.2.2 c c.isLt⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c hc => by omega⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.2.1⟩
  · intro c t mt h
    apply (clearStep_run fit c pub mac t mt h.1 h.2.1).mono le_rfl
    rintro z ⟨p, idx, mem⟩
    refine ⟨p,idx,fun d hd => ?_⟩
    by_cases same : d = c
    · subst d; rw [mem, Function.update_self]
    · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
      rw [mem, Function.update_of_ne (show l.countAddr d.val ≠ l.countAddr c.val by
        unfold Layout.countAddr; omega)]
      exact h.2.2 d (by omega)

private theorem run_count {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState}
    (input : ∀ i, before.mem (l.quads+4*i.val) = (tag i).val)
    (preserved : l.Preserved before (.ofWords s m))
    (cleared : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = 0) :
    BoundedRun pub mac (forEach 10 3 countStep) s m (2+l.rows*(countStep.slots+1)) (fun z =>
      l.Preserved before z ∧ ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧
    ∀ c : Fin l.cells, z.mem (l.countAddr c.val) = prior tag i c
  apply (forEach_run pub mac 10 3 countStep l.rows countStep.slots I s m ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1,fun c => (h.2.2 c).trans (prior_end tag c)⟩
  · refine ⟨reset_preserves preserved _ (by decide), ?_, fun c => (cleared c).trans (prior_zero tag c).symm⟩
    simp [Code.fixedEval, Code.evalNat]
  · intro i z h
    exact ⟨h.2.1,h.1.ready.2.1⟩
  · intro i t mt h
    have hcell : readings mt (l.quads+4*i.val) = (tag i).val := by
      have hi := i.isLt
      apply (h.1.frame _ ?_ ?_).trans (input i)
      · rcases fit.qp with hp|hp <;> omega
      · rcases fit.qc with hc|hc <;> omega
    apply (countStep_run fit tag i pub mac t mt h.1 h.2.1 hcell (h.2.2 _)).mono le_rfl
    rintro z ⟨p,idx,mem⟩
    refine ⟨p,idx,fun c => ?_⟩
    rw [prior_step, mem]
    by_cases same : tag i = c
    · subst c; simp
    · have ne : c.val ≠ (tag i).val := fun he => same (Fin.ext he.symm)
      rw [Function.update_of_ne (show l.countAddr c.val ≠ l.countAddr (tag i).val by
        unfold Layout.countAddr; omega), ite_eq_right same, Nat.add_zero]
      exact h.2.2 c

private theorem run_scan {l : Layout} {w : ℕ} (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) {before : NatState} (preserved : l.Preserved before (.ofWords s m))
    (counts : ∀ c : Fin l.cells, readings m (l.countAddr c.val) = count tag c) :
    BoundedRun pub mac ((Code.constant 15 0).seq (forEach 10 4 scanStep)) s m
      (1+(2+l.cells*(scanStep.slots+1))) (l.PrefixReady tag before) := by
  let I := fun (i : ℕ) (z : NatState) => l.Preserved before z ∧ z.reg 10 = i ∧ z.reg 15 = start tag i ∧
    (∀ c : Fin l.cells, z.mem (l.countAddr c.val) = count tag c) ∧
    ∀ c : Fin l.cells, c.val < i → z.mem (l.startAddr c.val) = start tag c.val ∧
      z.mem (l.cursors+c.val) = start tag c.val
  apply ((Code.constant 15 0).runFixed pub mac s m (by simp [Code.fixedSafe, Code.safeReadOnly])).seq
  intro t mt eq
  apply (forEach_run pub mac 10 4 scanStep l.cells scanStep.slots I t mt ?_ ?_ ?_).mono le_rfl
  · intro z h
    exact ⟨h.1, h.2.2.2.1, fun c => (h.2.2.2.2 c c.isLt).1, fun c => (h.2.2.2.2 c c.isLt).2⟩
  · rw [eq]
    refine ⟨reset_preserves (reset_preserves preserved _ (by decide)) _ (by decide), ?_, ?_, counts,
      fun c hc => by omega⟩
    · simp [Code.fixedEval, Code.evalNat]
    · simp (config := {decide := true}) [Code.fixedEval, Code.evalNat, start_zero]
  · intro i z h
    exact ⟨h.2.1, h.1.ready.2.2.1⟩
  · intro c u mu h
    apply (scanStep_run fit tag c pub mac u mu h.1 h.2.1 h.2.2.1 (h.2.2.2.1 c)).mono le_rfl
    rintro z ⟨p,idx,acc,mem⟩
    have hc := c.isLt
    refine ⟨p,idx,acc,?_,?_⟩
    · intro d
      have hd := d.isLt
      have apartC : l.countAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.countAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartC, Function.update_of_ne
        (show l.countAddr d.val ≠ l.startAddr c.val by unfold Layout.countAddr Layout.startAddr; omega)]
      exact h.2.2.2.1 d
    · intro d hd
      have lim := d.isLt
      have apartS : l.startAddr d.val ≠ l.cursors+c.val := by
        unfold Layout.startAddr
        rcases fit.pc with hh|hh <;> omega
      rw [mem, Function.update_of_ne apartS]
      by_cases same : d = c
      · subst d; simp
      · have ne : d.val ≠ c.val := fun he => same (Fin.ext he)
        have apartD : l.cursors+d.val ≠ l.startAddr c.val := by
          unfold Layout.startAddr
          rcases fit.pc with hh|hh <;> omega
        rw [Function.update_of_ne (show l.startAddr d.val ≠ l.startAddr c.val by unfold Layout.startAddr; omega),
          Function.update_of_ne (show l.cursors+d.val ≠ l.cursors+c.val by omega),
          Function.update_of_ne apartD]
        exact h.2.2.2.2 d (by omega)

/-- The three native passes initialize every directory pair and scatter cursor in linear work.
The source quadruples, output triple arena, and all other caller memory are preserved. -/
theorem prefixProgram_run {w : ℕ} (l : Layout) (fit : l.Fits w)
    (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)
    (pub : Arg → Word w) (mac : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (input : l.Input tag payload (readings m)) :
    BoundedRun pub mac prefixProgram s m (7+19*l.cells+13*l.rows)
      (l.PrefixReady tag (.ofWords s m)) := by
  let before := NatState.ofWords s m
  have p : l.Preserved before before := ⟨ready, rfl, fun _ _ _ => rfl⟩
  have hr := (run_clear fit pub mac s m p).seq (fun t mt h =>
    (run_count fit tag pub mac t mt input.cell h.1 h.2).seq (fun u mu h' =>
      run_scan fit tag pub mac u mu h'.1 h'.2))
  apply hr.mono _ (fun _ h => h)
  change (2+l.cells*(7+1))+((2+l.rows*(12+1))+(1+(2+l.cells*(10+1)))) ≤ _
  omega

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.FragmentBucketScatterStep

/-! # The fixed ordinary word-RAM scatter of one sparse interval triple -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace FragmentBucket

open RoutingISA VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Load the four source words before storing the three payload words. The cell
cursor is the next record index inside its stable bucket. -/
def scatterStep : Code := .block [
  .constant 24 4,.binary .mul 14 24 13,.binary .add 14 2 14,.load 15 14,
  .binary .add 16 7 15,.load 17 16,.constant 24 3,.binary .mul 18 24 17,.binary .add 18 6 18,
  .constant 11 1,.binary .add 14 14 11,.load 19 14,.binary .add 14 14 11,.load 20 14,
  .binary .add 14 14 11,.load 21 14,
  .store 18 19,.binary .add 18 18 11,.store 18 20,.binary .add 18 18 11,.store 18 21,
  .binary .add 17 17 11,.store 16 17,.binary .add 13 13 11]

/-- The complete shared memory image of one iteration. -/
def scatterWrites (mem : ℕ → ℕ) (base cursor next : ℕ) (p : Fin 3 → ℕ) : ℕ → ℕ :=
  Function.update (Function.update (Function.update (Function.update mem base (p 0))
    (base+1) (p 1)) (base+2) (p 2)) cursor next

private theorem fit_addresses {l : Layout} {w : ℕ} (fit : l.Fits w) (i next : Fin l.rows) (c : Fin l.cells) :
    l.quads+4*i.val+3 < 2^w ∧ l.triples+3*next.val+2 < 2^w ∧ l.cursors+c.val < 2^w := by
  have hi := i.isLt; have hn := next.isLt; have hc := c.isLt
  obtain ⟨_,_,_,q,_,t,u,_⟩ := fit
  omega

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
variable (l : Layout) (tag : Fin l.rows → Fin l.cells) (payload : Fin l.rows → Fin 3 → ℕ)

/-- Actual bounded native execution of one scatter row. All persistent registers
and all memory outside its four stores retain their previous values. -/
theorem scatterStep_run (fit : l.Fits w) (i : Fin l.rows) (s : Bank w) (m : Memory w)
    (ready : l.Ready (.ofWords s m)) (idx : (s 13).val = i.val)
    (input : l.Input tag payload (readings m))
    (cursor : readings m (l.cursors+(tag i).val) = (dest tag i).val) :
    BoundedRun pub macros scatterStep s m scatterStep.slots (fun z =>
      z.reg 13 = i.val+1 ∧ (∀ j : Reg, j.val < 10 → z.reg j = (s j).val) ∧
      z.mem = scatterWrites (readings m) (l.triples+3*(dest tag i).val) (l.cursors+(tag i).val)
        ((dest tag i).val+1) (payload i)) := by
  obtain ⟨hq,_,_,_,ht,hc⟩ := ready
  change readings s 2 = l.quads at hq
  change readings s 6 = l.triples at ht
  change readings s 7 = l.cursors at hc
  change readings s 13 = i.val at idx
  have tagRead := input.cell i
  have f0 : readings m (l.quads+(4*i.val+1)) = payload i 0 := by simpa [Nat.add_assoc] using input.field i 0
  have f1 : readings m (l.quads+(4*i.val+2)) = payload i 1 := by simpa [Nat.add_assoc] using input.field i 1
  have f2 : readings m (l.quads+(4*i.val+3)) = payload i 2 := by simpa [Nat.add_assoc] using input.field i 2
  obtain ⟨qin,tin,cin⟩ := fit_addresses fit i (dest tag i) (tag i)
  have rowFit := fit.rowCount
  have dw := (dest tag i).isLt
  have iw := i.isLt
  have cw := fit.literals
  have hw : w ≠ 0 := by rintro rfl; norm_num at cw
  have safe : scatterStep.fixedSafe w (readings pub) (.ofWords s m) := by
    simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,NatState.ofWords,addressOp,addressOpFits,hq,ht,hc,idx,tagRead,cursor,hw]
    repeat' apply And.intro <;> omega
  apply (scatterStep.runFixed pub macros s m safe).mono le_rfl
  rintro _ rfl
  refine ⟨?_,fun j hj => scatterStep.fixedEval_protected (readings pub) (.ofWords s m) (by decide : scatterStep.protects 10 = true) j hj,?_⟩
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,idx]
  · simp (config := {decide := true}) [scatterStep,Code.block,Code.fixedEval,Code.evalNat,NatState.ofWords,
      addressOp,hq,ht,hc,idx,tagRead,cursor,f0,f1,f2,scatterWrites,Nat.add_assoc]

end FragmentBucket

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISACellBankProof

/-! # Execution proof for the physical cell receiving directory -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.CellBanks

open VPVNP.BurstRAM

private theorem setup_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros setup s m setup.slots (fun z ↦ l.Ready z 0 ∧ z.mem = readings m) := by
  obtain ⟨cells,groups,labels,owners,dest,powers,header,controls,axis,place,start,stride⟩ := fields
  have next : l.controls+9+1 = l.controls+10 := by omega
  have fr := fit.frameRoom
  have hw : w ≠ 0 := by rintro rfl; simp at fr
  have fs (d : Reg) (f : Word 8) (z : NatState) (h : f.val ≤ 92) :
      (readFrame d 62 63 f).fixedSafe w (readings pub) z :=
    readFrame_fixedSafe d f _ _ _ (by rw [frame]; omega)
  apply (setup.runFixed pub macros s m ?_).mono le_rfl
  · rintro z rfl
    simp (config := {decide:=true}) [setup,Code.block,readFrame_fixedEval,Code.fixedEval,Code.evalNat,
      addressOp,requireLt,Layout.Ready,NatState.ofWords,frame,cells,groups,labels,owners,dest,
      powers,header,controls,axis,place,start,stride,next,fit.positive,fit.divisor]
  · have cr := fit.controlRoom
    have hh := fit.headerRoom
    have pow := fit.powerRoom
    simp (disch := decide) [setup,Code.block,Code.fixedSafe,readFrame_fixedEval,Code.fixedEval,
      Code.safeReadOnly,Code.evalNat,addressOpFits,addressOp,requireLt,fs,
      NatState.ofWords,frame,cells,groups,labels,owners,dest,powers,header,controls,
      axis,place,start,stride,next,fit.positive,fit.divisor]
    omega

private theorem step_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (orig : ℕ → ℕ) (fit : l.Fits w) {i : ℕ} (hi : i < l.cells)
    (s : Bank w) (m : Memory w) (ready : l.Ready (.ofWords s m) i)
    (memory : readings m = l.written orig i) :
    BoundedRun pub macros step s m step.slots
      (fun z ↦ l.Ready z (i+1) ∧ z.mem = l.written orig (i+1)) := by
  let z := NatState.ofWords s m
  change z.mem = l.written orig i at memory
  change l.Ready z i at ready
  obtain ⟨r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11⟩ := ready
  have g : l.group orig i < l.groups := Nat.mod_lt _ fit.positive
  have oldL : z.mem (l.labels+i) = orig (l.labels+i) := by
    rw [memory]
    apply l.written_outside
    obtain h | h := fit.labelsOff <;> omega
  have oldO : z.mem (l.owners+l.group orig i) = l.owner orig i := by
    rw [memory,Layout.owner]
    apply l.written_outside
    obtain h | h := fit.ownersOff <;> omega
  have gExpr : (orig (l.labels+i)/l.place)%l.groups = l.group orig i := rfl
  have imul : i*2 = 2*i := Nat.mul_comm ..
  have lab := fit.labelRoom
  have own := fit.ownerRoom
  have tab := fit.tableRoom
  have bank := fit.bankRoom
  have prod := Nat.mul_le_mul_right l.stride hi.le
  apply (step.runFixed pub macros s m ?_).mono le_rfl
  · rintro u rfl
    change l.Ready (step.fixedEval _ z) (i+1) ∧ (step.fixedEval _ z).mem = l.written orig (i+1)
    simp (config := {decide:=true}) [step,Code.block,Code.fixedEval,Code.evalNat,addressOp,
      Layout.Ready,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,oldO,imul]
    rw [memory,Layout.written]
    rfl
  · change step.fixedSafe w (readings pub) z
    simp (config := {decide:=true}) [step,Code.block,Code.fixedSafe,Code.fixedEval,Code.safeReadOnly,
      Code.evalNat,addressOpFits,addressOp,r1,r2,r4,r5,r6,r7,r8,r9,r10,r11,oldL,gExpr,imul,
      fit.divisor,fit.positive]
    omega

/-- The actual native code visits each cell once and installs its chosen owner
and bank address. The exact memory image includes preservation of every word
outside the two-word-per-cell table. -/
theorem install_run {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : Layout) (s : Bank w) (m : Memory w) (frame : readings pub 0 = l.frame)
    (fields : l.Fields (readings m)) (fit : l.Fits w) :
    BoundedRun pub macros install s m (setup.slots+l.cells*15+1)
      (fun z ↦ z.mem = l.written (readings m) l.cells) := by
  let I (i : ℕ) (z : NatState) := l.Ready z i ∧ z.mem = l.written (readings m) i
  have first := setup_run pub macros l s m frame fields fit
  have tail (t : Bank w) (mt : Memory w) (h : l.Ready (.ofWords t mt) 0 ∧ readings mt = readings m) :=
    run_counted_loop pub macros 11 3 step l.cells step.slots I
      (fun _ _ hz ↦ ⟨hz.1.2.2.2.2.2.2.2.2.2.2.2,hz.1.2.2.2.1⟩)
      (fun i hi u mu hu ↦ step_run pub macros l (readings m) fit hi u mu hu.1 hu.2)
      0 (Nat.zero_le _) t mt h
  exact (first.seq tail).mono (by change _ + ((l.cells-0)*15+1) ≤ _; omega) (fun _ h ↦ h.2)

end RoutingISA.CellBanks

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.LabelIndexVolumes

/-! # The per-cell demands and the initial scaled means of the native chooser -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Cube.LabelIndex

open RoutingISA.LabelTrial

/-- Writing beyond all heads and allocated nodes preserves their lists. -/
private theorem lists_above {l m a i d j k} (v : View l m a l.cells i d j k)
    (al : Allocated l) (hi : i ≤ l.cableCount) {addr : ℕ} (ha : l.data ≤ addr) (value c : ℕ)
    (hc : c < l.cells) :
    let mem := Function.update a.mem addr value
    Linked mem l.nodes (2*i) (mem (l.heads+c)) (incidents (cableAt l m) c i) := by
  have nn := al.nodes
  have hh := al.heads
  dsimp only
  rw [Function.update_of_ne (by omega)]
  apply (v.lists c hc).copy le_rfl
  intro x _ hx
  apply Function.update_of_ne
  omega

/-- Each delivery's width is added exactly once to its cell and the total. -/
theorem View.delivery {l m a i} (v : View l m a l.cells l.cableCount i 0 0)
    (al : Allocated l) (ep : Endpoints l m) (hi : i < l.deliveryCount) :
    View l m (Phase.delivery.step l i a) l.cells l.cableCount (i+1) 0 0 := by
  let d := deliveryAt l m i
  have he := v.input.delivery al hi
  have dest : a.mem (l.deliveries+i*7+4) = d.1 := congrArg Prod.fst he
  have width : a.mem (l.deliveries+i*7+6) = d.2 := congrArg Prod.snd he
  have hc : d.1 < l.cells := ep.deliveries i hi
  have hh := al.heads
  have hn := al.nodes
  simp only [Phase.step,dest,width]
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.data+d.1 by omega) ..).trans (v.input x hx)
  · exact fun c hc' => lists_above v al le_rfl (Nat.le_add_right ..) _ c hc'
  · intro c hc'
    simp only [sumWidth,show deliveryAt l m i = d from rfl]
    by_cases eq : d.1 = c
    · simp [eq,v.data c hc']
    · rw [ite_eq_right eq,Nat.add_zero,Function.update_of_ne (by omega)]
      exact v.data c hc'
  · exact v.cableTotal
  · simp only [sumWidth,Function.comp_apply,v.dataTotal]
    rfl
  · simp
  · simp

/-- Filling the next cable mean bin writes the original total as its numerator.
All cell demands and previously filled bins survive. -/
theorem View.cableBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount i 0)
    (al : Allocated l) : View l m (Phase.cableBins.step l i a)
      l.cells l.cableCount l.deliveryCount (i+1) 0 := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.cableMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.cableMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.cableMean+k ≠ l.cableMean+i by omega) ..).trans (v.pairs k (by omega))
  · simp

/-- Every data mean initially has numerator `Z * total` when scaled by `Z²`. -/
theorem View.dataBin {l m a i} (v : View l m a l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    (al : Allocated l) : View l m (Phase.dataBins.step l i a)
      l.cells l.cableCount l.deliveryCount (l.labels*l.labels) (i+1) := by
  have hh := al.heads
  have hn := al.nodes
  have hd := al.data
  have hb := al.cableMean
  constructor
  · intro x hx
    exact (Function.update_of_ne (show x ≠ l.dataMean+i by omega) ..).trans (v.input x hx)
  · exact fun c hc => lists_above v al le_rfl (by omega) _ c hc
  · intro c hc
    exact (Function.update_of_ne (show l.data+c ≠ l.dataMean+i by omega) ..).trans (v.data c hc)
  · exact v.cableTotal
  · exact v.dataTotal
  · intro k hk
    exact (Function.update_of_ne (show l.cableMean+k ≠ l.dataMean+i by omega) ..).trans (v.pairs k hk)
  · intro k hk
    by_cases eq : k = i
    · simp [eq,Phase.step]
    · exact (Function.update_of_ne (show l.dataMean+k ≠ l.dataMean+i by omega) ..).trans (v.bins k (by omega))

/-- Propagate an indexed invariant through an arbitrary prefix of a directory pass. -/
theorem Phase.prefix_view (p : Phase) (l : Layout) (a : Acc) (V : ℕ → Acc → Prop)
    (init : V 0 a) (step : ∀ i < p.count l, ∀ b, V i b → V (i+1) (p.step l i b))
    {j : ℕ} (hj : j ≤ p.count l) : V j (p.prefix l a j) := by
  induction j with
  | zero => exact init
  | succ j ih => exact step j hj _ (ih (Nat.le_of_succ_le hj))

/-- All list, width and scaled mean words in the final natural image match the
original cable and data rows, including tables with no cells or rows. -/
theorem image_view (l : Layout) (m : ℕ → ℕ) (al : Allocated l) (ep : Endpoints l m) :
    View l m (image l m) l.cells l.cableCount l.deliveryCount (l.labels*l.labels) l.labels := by
  let a : Acc := ⟨m,0,0⟩
  have v0 := Phase.clear.prefix_view l a (fun i b => View l m b i 0 0 0 0) (View.empty l m)
    (fun _ hi _ v => v.clear al hi) le_rfl
  have v1 := Phase.cable.prefix_view l _ (fun i b => View l m b l.cells i 0 0 0) v0
    (fun _ hi _ v => v.cable al ep hi) le_rfl
  have v2 := Phase.delivery.prefix_view l _ (fun i b => View l m b l.cells l.cableCount i 0 0) v1
    (fun _ hi _ v => v.delivery al ep hi) le_rfl
  have v3 := Phase.cableBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount i 0)
    v2 (fun _ _ _ v => v.cableBin al) le_rfl
  exact Phase.dataBins.prefix_view l _ (fun i b => View l m b l.cells l.cableCount l.deliveryCount (l.labels*l.labels) i)
    v3 (fun _ _ _ v => v.dataBin al) le_rfl

end Cube.LabelIndex

end BorderVNP
end Computability
end OAI

end
