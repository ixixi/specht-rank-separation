module
/- Adapted to the Lean 4.35.0 module system. See the vendor source index. -/
/- Modified for Lean 4.35.0. Grouped independent proofs and updated imports. -/
public import OAI.Computability.BorderVNP.PlaneProof.S0139
public import OAI.Computability.BorderVNP.PlaneProof.S0129
public import OAI.Computability.BorderVNP.PlaneProof.S0126
public import OAI.Computability.BorderVNP.PlaneProof.S0136
public import OAI.Computability.BorderVNP.PlaneProof.S0117
public import OAI.Computability.BorderVNP.PlaneProof.S0140

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

@[expose] public section

/- From OpenAI math 0364b3e06d1c3b91010358658966a9ae79491f15. See LICENSE.
   Independent files share the import list. Each file has its own section. -/

section
-- Source: OAI.Computability.BorderVNP.RoutingISAPaddingProof

/-! # Execution of the physical unit-link and padding checks

The complete physical input of each incident block is checked on the unit branch. On the
evaluation branch the loop starts after the prefix and both oriented scheduled leg loads.
Every returning execution reads zero at each required address, leaves memory unchanged, and
fits the native tick allowance. -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Native completeness and soundness of a read-only physical link check. -/
structure NativeLinkCheck (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (c : Code) (s : Bank w) (m : Memory w) (budget : ℕ) (condition : Prop) : Prop where
  /-- A valid physical image returns with unchanged memory within the tick bound. -/
  complete : condition → ∃ es t, Runs pub macros c s m es t m ∧ traceCost es ≤ budget
  /-- Every returning trace validates the image and preserves memory. -/
  sound : ∀ {es t mt}, Runs pub macros c s m es t mt → mt = m ∧ condition

/-- At the assembled program's actual accepting continuation, a physical check
accepts precisely the images satisfying the declared condition. -/
theorem NativeLinkCheck.execute_iff {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (fallThrough : c.withoutAccept = true) :
    (∃ bits es, TeamRAM.execute (c.program.fetch pub macros) ⟨0,s⟩ m bits = some es) ↔ condition := by
  constructor
  · rintro ⟨bits,es,he⟩
    obtain ⟨⟨t,mt,hr⟩,_⟩ := (Code.execute_iff_runs fallThrough).mp he
    exact (h.sound hr).2
  · intro hc
    obtain ⟨es,t,r,_⟩ := h.complete hc
    exact ⟨_,es,r.execute⟩

/-- All returning traces of the deterministic physical check obey the computed time bound. -/
theorem NativeLinkCheck.cost {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c : Code} {s m budget condition} (h : NativeLinkCheck pub macros c s m budget condition)
    (det : c.deterministic = true) {es t mt} (run : Runs pub macros c s m es t mt) :
    traceCost es ≤ budget := by
  obtain ⟨fs,u,r,hr⟩ := h.complete (h.sound run).2
  rw [(run.unique_of_deterministic det r).1]
  exact hr

private theorem checkAll {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8} {m : Memory w}
    (f : BroadcastFrame) (start : List Code) (hne : start ≠ []) (s : Bank w) (base extra : ℕ)
    (c : Code) (ok : ℕ → Prop) (det : (Code.block start).deterministic = true)
    (setup : ∃ es t, Runs pub macros (.block start) s m es t m ∧
      traceCost es ≤ (Code.block start).slots ∧ partnerInv f base t ∧ (t 11).val = 0)
    (check : PartnerCheck pub macros m f.teams f.team (extra+f.capacity*(zeroScanBody.slots+1)+1)
      c (partnerInv f base) ok) :
    NativeLinkCheck pub macros (.block (start ++ [partnerLoop c])) s m
      (f.linkCheckTicks (Code.block start).slots extra) (∀ i < f.teams, i ≠ f.team → ok i) := by
  obtain ⟨hs,t,init,hc,hinv,hzero⟩ := setup
  have split {es z mz} :
      Runs pub macros (.block (start ++ [partnerLoop c])) s m es z mz ↔
      Runs pub macros (.seq (.block start) (partnerLoop c)) s m es z mz :=
    Runs.block_append_iff hne (by simp)
  constructor
  · intro good
    obtain ⟨fs,z,rl,hl,_,_⟩ := partnerLoop_complete (partnerRegs f base) check good t hinv
      (by rw [hzero]; exact Nat.zero_le _)
    rw [hzero, Nat.sub_zero] at hl
    refine ⟨_,z,split.mpr (init.seq rl),?_⟩
    rw [show traceCost (hs ++ fs) = traceCost hs + traceCost fs from VPVNP.RAMBuckets.cost_append ..]
    unfold BroadcastFrame.linkCheckTicks
    change traceCost fs ≤ f.teams * (extra + f.capacity * (zeroScanBody.slots+1) + 5) + 1 at hl
    omega
  · intro es z mz r
    obtain ⟨v,mv,gs,fs,_,head,tail⟩ := Runs.seq_iff.mp (split.mp r)
    obtain ⟨_,ht,hm⟩ := head.unique_of_deterministic det init
    subst v
    subst mv
    obtain ⟨hm,_,_,ha⟩ := partnerLoop_sound (partnerRegs f base) check hinv hzero tail
    exact ⟨hm,ha⟩

private theorem initCounter {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    (f : BroadcastFrame) (m : Memory w) (base : ℕ) (s : Bank w) (h : partnerInv f base s) :
    ∃ t, Runs pub macros (.copy 11 0) s m [tick w] t m ∧ partnerInv f base t ∧ (t 11).val = 0 := by
  refine ⟨_,Runs.localStep m rfl rfl,(partnerRegs f base).counter s h (s 0),?_⟩
  simp only [Function.update_self]
  exact h.1.1

/-- On the unit branch, the exact instruction fragment checks every word in every incident
block, with a common time bound linear in the physical exterior and number of partners. -/
theorem unitLinks_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) :
    NativeLinkCheck pub macros unitLinks s m (f.linkCheckTicks (headerSetup.slots+1) 1)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) 0 i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  let base := (t 19).val
  obtain ⟨z,rc,hv,h0⟩ := initCounter (pub := pub) (macros := macros) f m base t ⟨st,rfl⟩
  apply checkAll f [headerSetup,.copy 11 0] (by decide) s base 1 unitPartner
    (f.ZeroFrom (readings m) 0) (by decide) _ (unitPartner_check f pub macros m base image fit)
  refine ⟨_,z,init.seq rc,?_,hv,h0⟩
  rw [show traceCost (es ++ [tick w]) = traceCost es + 1 from VPVNP.RAMBuckets.cost_append ..]
  exact Nat.add_le_add_right hi 1

/-- At the evaluation branch's padding pass, register 19 contains the base of the two-way
load table, as read from field 18. All low header registers survive that read. -/
private theorem loadPaddingBase (f : BroadcastFrame) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (s : Bank w) (m : Memory w)
    (hs : f.Stable (readings s)) (fit : f.Fits w (pub 0).val) :
    ∃ es t, Runs pub macros (readFrame 19 62 63 18) s m es t m ∧
      traceCost es ≤ (readFrame 19 62 63 18).slots ∧
      partnerInv f (frameField (readings pub) (readings m) 18) t := by
  have haddr : readings pub 0+18 < 2^w := by
    change (pub 0).val+18 < _
    have := fit.frame
    have := fit.out
    omega
  have safe : (readFrame 19 62 63 18).safeReadOnly w (readings pub) (readings m) (readings s) := by
    simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,addressOpFits]
    omega
  obtain ⟨es,t,r,hc,he⟩ := Code.runReadOnly _ pub macros m s safe
  rw [readFrameFixed] at he
  refine ⟨es,t,r,hc,?_,?_⟩
  · rcases hs with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14⟩
    simp (config := {decide := true}) [BroadcastFrame.Stable,he,h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h14]
  · change readings t 19 = _
    simp [he]

/-- The physical padding checker accepts exactly the zero suffixes after the common
header and the two actual table loads at every incident partner. -/
theorem checkPadding_check (f : BroadcastFrame) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (image : f.At (readings pub) (readings m))
    (fit : f.Fits w (pub 0).val) (base : ℕ) (field : frameField (readings pub) (readings m) 18 = base)
    (room : ∀ i < f.teams, i ≠ f.team →
      pairIndex base f.teams f.team i < 2^w ∧ pairIndex base f.teams i f.team < 2^w)
    (widths : ∀ i < f.teams, i ≠ f.team → f.paddingFrom (readings m) base i ≤ f.capacity) :
    NativeLinkCheck pub macros checkPadding s m
      (f.linkCheckTicks (headerSetup.slots+(readFrame 19 62 63 18).slots+1) paddingStartBlock.slots)
      (∀ i < f.teams, i ≠ f.team → f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) := by
  obtain ⟨es,t,init,hi,st⟩ := headerSetup_run f pub macros s m image fit
  obtain ⟨fs,v,read,hr,hv⟩ := loadPaddingBase f pub macros t m st fit
  rw [field] at hv
  obtain ⟨z,rc,hz,h0⟩ := initCounter (pub := pub) (macros := macros) f m base v hv
  have h := checkAll f [headerSetup, readFrame 19 62 63 18, .copy 11 0] (by decide) s base
    paddingStartBlock.slots paddingPartner
    (fun i => f.ZeroFrom (readings m) (f.paddingFrom (readings m) base i) i) (by decide) ?_
    (paddingPartner_check f base pub macros m image fit room widths)
  · exact h
  · refine ⟨_,z,init.seq (read.seq rc),?_,hz,h0⟩
    simp only [traceCost,VPVNP.RAMBuckets.cost_append]
    change traceCost es + (traceCost fs + 1) ≤ headerSetup.slots + ((readFrame 19 62 63 18).slots+1)
    omega

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISARelayLoops

/-! # The triangular enumeration of the physical relay program -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM Finset

/-- Registers and memory retained between adjacent endpoint pairs. -/
def RelayState (l : TableLayout) (mem : ℕ → ℕ) (relay u : ℕ) (z : NatState) : Prop :=
  l.ready z ∧ z.mem = mem ∧ z.reg 21 = u ∧ z.reg 22 = relay

/-- The positive natural length used for each local quotient loop is computed
by the fixed scheduler code on the caller's own public width table. -/
def RelayLengthRuns {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8) (l : TableLayout)
    (mem : ℕ → ℕ) (relay : ℕ) (len : ℕ → ℕ → ℕ) : Prop :=
  ∀ u < l.teams, ∀ y < l.teams, ∀ s m, RelayState l mem relay u (.ofWords s m) → readings s 23 = y →
    BoundedRun pub macros scheduledLengthWord s m scheduledLengthWord.slots
      (fun z => RelayState l mem relay u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y)

/-- Cost of one iteration at a pair of endpoints. -/
def relayPairCost (n : ℕ) : ℕ := scheduledLengthWord.slots + (n * (relayBody.slots+1) + 2) + 1

/-- Cost of processing all upper-triangular pairs with the same first endpoint. -/
def relayRowCost (R : ℕ) (len : ℕ → ℕ → ℕ) (u : ℕ) : ℕ :=
  1 + ((∑ y ∈ Ico (u+1) R, (relayPairCost (len u y) + 1)) + 1) + 1

/-- Physical trace allowance including setup, both endpoint counters, all loop
guards and the actual quotient comparisons. -/
def relayCheckCost (R : ℕ) (len : ℕ → ℕ → ℕ) : ℕ :=
  tableSetup.slots + 4 + 1 + ((∑ u ∈ Ico 0 R, (relayRowCost R len u + 1)) + 1)

/-- Occupied physical leg words of every unordered pair agree at this relay. -/
def RelayChecks (R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y, RelayWordAgrees pub mem u v y q

/-- Space for the two addresses actually accessed at each occupied quotient. -/
def RelayRooms (w R : ℕ) (len : ℕ → ℕ → ℕ) (pub : Arg → ℕ) (mem : ℕ → ℕ) (v : ℕ) : Prop :=
  ∀ u < R, ∀ y, u < y → y < R → ∀ q < len u y,
    LegRoom w pub mem u v y q ∧ LegRoom w pub mem y v u q

private def pairCheck : Code := .block [scheduledLengthWord,compareRelayPositions,.binary .add 23 23 1]
private def rowCheck : Code := .block [.binary .add 23 21 1,.whileLt 23 3 pairCheck,.binary .add 21 21 1]

variable {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    {l : TableLayout} (al : l.Allocated w) {mem : ℕ → ℕ} {v : ℕ} {len : ℕ → ℕ → ℕ}
    (lengths : RelayLengthRuns pub macros l mem v len) (room : RelayRooms w l.teams len (readings pub) mem v)

include al lengths room

private theorem pair_test {u y : ℕ} (hu : u < l.teams) (hy : y < l.teams) (huy : u < y)
    (s : Bank w) (m : Memory w) (h : RelayState l mem v u (.ofWords s m)) (cur : readings s 23 = y) :
    TestRun pub macros pairCheck s m (relayPairCost (len u y))
      (∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) := by
  let Q z := RelayState l mem v u z ∧ z.reg 23 = y ∧ z.reg 28 = len u y
  have first := (lengths u hu y hy s m h cur).asTest (by decide)
  have next (t : Bank w) (mt : Memory w) (hs : Q (.ofWords t mt)) := by
    have r21 : (t 21).val = u := hs.1.2.2.1
    have r22 : (t 22).val = v := hs.1.2.2.2
    have r23 : (t 23).val = y := hs.2.1
    have r28 : (t 28).val = len u y := hs.2.2
    have mm : readings mt = mem := hs.1.2.1
    have fit : ∀ q < (t 28).val,
        LegRoom w (readings pub) (readings mt) (t 21).val (t 22).val (t 23).val q ∧
        LegRoom w (readings pub) (readings mt) (t 23).val (t 22).val (t 21).val q := by
      rw [r21,r22,r23,r28,mm]; exact room u hu y huy hy
    have test := compareRelayPositions_test pub macros t mt (hs.1.1 0 (by decide))
      (hs.1.1 1 (by decide)) (hs.1.1 2 (by decide)) fit
    refine test.mono (cost' := len u y * (relayBody.slots+1)+2)
      (ok' := ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y) (by rw [r28]) (by rw [r28,r21,r22,r23,mm]) ?_
    intro z hz
    have unchanged (i : Reg) (hi : i.val ≤ 12) : z.reg i = readings t i := by
      apply hz.keep i (by omega) <;> rintro rfl <;> norm_num at hi
    exact ⟨⟨fun i hi => (unchanged i hi).trans (hs.1.1 i hi), hz.memory.trans mm,
      (hz.keep 21 (by decide) (by decide) (by decide) (by decide)).trans r21,
      (hz.keep 22 (by decide) (by decide) (by decide) (by decide)).trans r22⟩,
      (hz.keep 23 (by decide) (by decide) (by decide) (by decide)).trans r23⟩
  have inc (t : Bank w) (mt : Memory w) (hs : RelayState l mem v u (.ofWords t mt) ∧ readings t 23 = y) := by
    have step := (advance_cursor pub macros 23 (by decide) t mt y hs.1.1 hs.2 (Nat.lt_of_le_of_lt hy al.teamsFit)).asTest rfl
    refine step.mono (Q := fun z => RelayState l mem v u z ∧ z.reg 23 = y+1) le_rfl Iff.rfl ?_
    rintro z ⟨ready,cur,kept,hm⟩
    exact ⟨⟨ready,hm.trans hs.1.2.1,(kept 21 (by decide)).trans hs.1.2.2.1,
      (kept 22 (by decide)).trans hs.1.2.2.2⟩,cur⟩
  apply (first.seq fun t mt hp => (next t mt hp).seq inc).mono
  · simp [relayPairCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

private theorem row_test {u : ℕ} (hu : u < l.teams) (s : Bank w) (m : Memory w)
    (h : RelayState l mem v u (.ofWords s m)) :
    TestRun pub macros rowCheck s m (relayRowCost l.teams len u)
      (∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) mem u v y q)
      (RelayState l mem v (u+1)) := by
  let I (i : ℕ) (z : NatState) := (RelayState l mem v u z ∧ z.reg 23 = i) ∧ u < i
  let a := Code.binary .add 23 21 1
  have r21 : readings s 21 = u := h.2.2.1
  have r1 : readings s 1 = 1 := h.1 1 (by decide)
  have safe : a.safeReadOnly w (readings pub) (readings m) (readings s) := by
    change readings s 21 + readings s 1 < 2^w
    rw [r21,r1]; exact Nat.lt_of_le_of_lt hu al.teamsFit
  obtain ⟨es,t,run,cap,vals⟩ := a.runReadOnly pub macros m s safe
  have first : BoundedRun pub macros a s m 1 (I (u+1)) := by
    have out := congrFun vals
    have keep (j : Reg) (hj : j ≠ 23) : readings t j = readings s j := by
      simpa [a,Code.evalNat,hj] using out j
    refine ⟨es,t,m,run,cap,⟨⟨⟨fun j hj => (keep j (by rintro rfl; norm_num at hj)).trans (h.1 j hj),
      h.2.1,(keep 21 (by decide)).trans r21,(keep 22 (by decide)).trans h.2.2.2⟩,?_⟩,Nat.lt_succ_self _⟩⟩
    change readings t 23 = u+1
    simpa [a,Code.evalNat,addressOp,r21,r1] using out 23
  have loop (z : Bank w) (mz : Memory w) (init : I (u+1) (.ofWords z mz)) :=
    test_counted_loop 23 3 pairCheck l.teams (fun j => relayPairCost (len u j))
      (fun j => ∀ q < len u j, RelayWordAgrees (readings pub) mem u v j q) I
      (fun _ _ hz => ⟨hz.1.2,hz.1.1.1 3 (by decide)⟩)
      (fun i hi z mz hz => (pair_test pub macros al lengths room hu hi hz.2 z mz hz.1.1 hz.1.2).mono le_rfl Iff.rfl
        (fun _ h => ⟨h,Nat.lt_succ_of_lt hz.2⟩))
      (u+1) hu z mz init
  have inc (z : Bank w) (mz : Memory w) (hz : I l.teams (.ofWords z mz)) := by
    have step := (advance_cursor pub macros 21 (by decide) z mz u hz.1.1.1 hz.1.1.2.2.1
      (Nat.lt_of_le_of_lt hu al.teamsFit)).asTest rfl
    refine step.mono (Q := RelayState l mem v (u+1)) le_rfl Iff.rfl ?_
    rintro t ⟨ready,cur,kept,hm⟩
    exact ⟨ready,hm.trans hz.1.1.2.1,cur,(kept 22 (by decide)).trans hz.1.1.2.2.2⟩
  apply ((first.asTest rfl).seq fun z mz hz => (loop z mz hz).seq inc).mono
  · simp [relayRowCost, Nat.add_assoc]
  · simp
  · exact fun _ hp => hp

omit lengths room in
private theorem actualLengths (row : ℕ → TableRow) (fit : l.RowsFit w row) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, mem (l.widths+i) = l.pairWidth row l.count i) :
    RelayLengthRuns pub macros l mem v (fun u y => l.partnerLength row u v y) := by
  intro u hu y hy s m h cur
  have hm : readings m = mem := h.2.1
  obtain ⟨es,t,r,cap,ready,val,kept⟩ := scheduledLengthWord_run l row pub macros s m al fit h.1
    hu hv hy h.2.2.1 h.2.2.2 cur (by rwa [hm])
  exact ⟨es,t,m,r,cap,⟨ready,hm,(kept 21 (by decide)).trans h.2.2.1,
    (kept 22 (by decide)).trans h.2.2.2⟩,(kept 23 (by decide)).trans cur,val⟩

omit lengths room in
/-- The whole native relay test accepts exactly the physical comparisons for
all upper-triangular pairs. Its actual word-sized inner length is computed
from the real width array, before inspecting the two legs. -/
theorem checkRelays_test (row : ℕ → TableRow) (s : Bank w) (m : Memory w)
    (fit : l.RowsFit w row) (base : (pub 0).val = l.frame) (fields : l.frameFields (readings m))
    (localTeam : frameField (readings pub) (readings m) 0 = v) (hv : v < l.teams)
    (widths : ∀ i < l.teams^2, readings m (l.widths+i) = l.pairWidth row l.count i)
    (space : RelayRooms w l.teams (fun u y => l.partnerLength row u v y) (readings pub) (readings m) v) :
    let len := fun u y => l.partnerLength row u v y
    TestRun pub macros checkRelays s m (relayCheckCost l.teams len)
      (RelayChecks l.teams len (readings pub) (readings m) v) (RelayState l (readings m) v l.teams) := by
  let len := fun u y => l.partnerLength row u v y
  have length := actualLengths pub macros al row fit hv widths
  let I := RelayState l (readings m) v
  have setup := (run_tableSetup pub macros s m l al base fields).asTest (by decide)
  have frame (t : Bank w) (mt : Memory w) (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m) :
      BoundedRun pub macros (readFrame 22 62 63 0) t mt 4
        (fun z => l.ready z ∧ z.mem = readings m ∧ z.reg 22 = v) := by
    have hs : (readFrame 22 62 63 0).safeReadOnly w (readings pub) (readings mt) (readings t) := by
      have hb := (pub 0).isLt
      simp (config := {decide := true}) [readFrame,Code.block,Code.safeReadOnly,Code.evalNat,
        addressOpFits,readings,hb]
    obtain ⟨es,z,r,cap,out⟩ := (readFrame 22 62 63 0).runReadOnly pub macros mt t hs
    refine ⟨es,z,mt,r,cap,fun j hj => (congrFun out j).trans
      (((readFrame 22 62 63 0).evalNat_protected _ _ _ (lo := 13) (by decide) j (by omega)).trans
        (hp.1 j hj)),hp.2,?_⟩
    change readings z 22 = v
    rw [out,readFrameFixed,Function.update_self,hp.2]
    exact localTeam
  have init (t : Bank w) (mt : Memory w)
      (hp : l.ready (.ofWords t mt) ∧ readings mt = readings m ∧ readings t 22 = v) :
      BoundedRun pub macros (.copy 21 0) t mt 1 (I 0) := by
    apply (reset_cursor pub macros 21 (by decide) t mt hp.1).mono le_rfl
    rintro z ⟨ready,cur,kept,mm⟩
    exact ⟨ready,mm.trans hp.2.1,cur,(kept 22 (by decide)).trans hp.2.2⟩
  have loop (t : Bank w) (mt : Memory w) (hp : I 0 (.ofWords t mt)) :=
    test_counted_loop 21 3 rowCheck l.teams (relayRowCost l.teams len)
      (fun u => ∀ y, u < y → y < l.teams → ∀ q < len u y, RelayWordAgrees (readings pub) (readings m) u v y q)
      I (fun _ _ hz => ⟨hz.2.2.1,hz.1 3 (by decide)⟩)
      (fun i hi t mt hz => row_test pub macros al length space hi t mt hz)
      0 (Nat.zero_le _) t mt hp
  apply (setup.seq fun t mt hz => ((frame t mt hz).asTest (by decide)).seq fun z mz hz' =>
    ((init z mz hz').asTest rfl).seq loop).mono
  · simp [relayCheckCost,Nat.add_assoc,len]
    omega
  · simp [RelayChecks,len]
  · exact fun _ hp => hp

end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionInverseBit

/-! # Inverting the physical transmission bit handlers

Arithmetic address safety alone is assumed. For a sending team, a successful native
return itself establishes equality of the actual source and link words. The only
handler consuming a private bit is the locally shared case.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Whether a fragment has neither stores nor private burst writes. -/
def Code.storeFree : Code → Bool
  | .store .. | .call .. => false
  | .seq a b | .ifEq _ _ a b | .ifLt _ _ a b | .choose a b => a.storeFree && b.storeFree
  | .whileLt _ _ a => a.storeFree
  | _ => true

/-- A store-free returning fragment leaves the entire actual memory unchanged. -/
theorem Runs.memory_eq_of_storeFree {w : ℕ} {pub : Arg → Word w} {macros : TeamOpcode.Macros w 8}
    {c s m es t mt} (r : Runs pub macros c s m es t mt) (h : c.storeFree = true) : mt = m := by
  induction r with
  | @atom c s m a t z bits atomic ha hb =>
    cases c <;> simp only [Code.isAtom, Code.storeFree] at atomic h <;> try contradiction
    case binary op d i j =>
      simp only [Code.atom] at ha
      split at ha <;> simp [TeamRAM.Instr.action] at ha
      subst a; rfl
    all_goals simp [Code.atom, TeamRAM.Instr.action] at ha
    all_goals subst a; rfl
  | seq _ _ ih jh =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact (jh hr).trans (ih hl)
  | ifEq _ ih | ifLt _ ih | choose _ _ ih =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp h
    exact ih (by split <;> assumption)
  | whileDone => rfl
  | whileStep _ _ _ ih jh => exact (jh h).trans (ih h)

namespace Transmission

variable {w : ℕ}

/-- Address arithmetic hypotheses for a bit handler. A sender's data check is a
separate assertion that is forced by successful native execution. -/
def Role.addressSafe (mode : Role) (pub : Arg → Word w) (s : Bank w) (m : Memory w) : Prop :=
  match mode with
  | .sharedHere | .dataHere => True
  | .sendData | .receiveA => (endpoint 10).safeReadOnly w (readings pub) (readings m) (readings s)
  | .receiveB => (endpoint 9).safeReadOnly w (readings pub) (readings m) (readings s)

/-- Choices of one bit interval, empty at every transmitting or receiving endpoint. -/
def Role.bits (mode : Role) (b : Bool) : List Bool := if mode = .sharedHere then [b] else []

/-- A canonical step has precisely the specified choices and physical effects. -/
theorem role_runs_bits (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (b : Bool) (ok : mode.permits pub s m) :
    ∃ es t, Runs pub macros mode.bitCode s m es t (mode.output pub s m b) ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  by_cases hs : mode = .sharedHere
  · subst mode
    obtain ⟨es,t,r,_,hb,hl⟩ := localShared_runs pub macros s m b
    exact ⟨es,t,r,by simpa [Role.bits] using hb,hl,r.cost_le_slots (by decide)⟩
  · obtain ⟨es,t,r,hc,hl⟩ := role_runs mode pub macros s m b ok
    have hd : mode.bitCode.deterministic = true := by cases mode <;> first | decide | contradiction
    exact ⟨es,t,r, by simpa [Role.bits, hs] using Pins.noChoices r hd, hl, hc⟩

/-- A successful bit-handler return determines its permittedness, its exact memory
update, and its choice string. Sender agreement is inferred from the physical comparison. -/
theorem role_sound (mode : Role) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (s : Bank w) (m : Memory w) (safe : mode.addressSafe pub s m) {es t mt}
    (r : Runs pub macros mode.bitCode s m es t mt) :
    let b := (es.flatMap TeamRAM.Event.choices).headD false
    mode.permits pub s m ∧ mt = mode.output pub s m b ∧
      es.flatMap TeamRAM.Event.choices = mode.bits b ∧ sameRange s t ∧ traceCost es ≤ mode.bitCode.slots := by
  let b := (es.flatMap TeamRAM.Event.choices).headD false
  have hp : mode.permits pub s m := by
    cases mode with
    | sendData =>
      have hm := r.memory_eq_of_storeFree (by decide)
      exact ⟨safe, (send_runs_iff pub macros s m safe).mp ⟨es,t, hm ▸ r⟩⟩
    | sharedHere | dataHere | receiveA | receiveB => exact safe
  obtain ⟨fs,u,rr,hbits,hu,hcost⟩ := role_runs_bits mode pub macros s m b hp
  have compat : ∃ tail tail' : List Bool, fs.flatMap TeamRAM.Event.choices ++ tail =
      es.flatMap TeamRAM.Event.choices ++ tail' := by
    rw [hbits, Role.bits]
    by_cases h : mode = .sharedHere
    · simp only [h, ite_true]
      cases he : es.flatMap TeamRAM.Event.choices with
      | nil => exact ⟨[], [b], by simp⟩
      | cons v vs => exact ⟨vs, [], by simp [b, he]⟩
    · exact ⟨es.flatMap TeamRAM.Event.choices, [], by simp [h]⟩
  obtain ⟨u',v',he⟩ := compat
  obtain ⟨etr, eb, em⟩ := DiagonalResidueRAM.unique_returns (by cases mode <;> decide) rr r he
  exact ⟨hp, em.symm, (congrArg (List.flatMap TeamRAM.Event.choices) etr.symm).trans hbits, eb ▸ hu, etr ▸ hcost⟩

end Transmission
end RoutingISA

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionPinsIdentity

/-! # Native identity check on all secondary pins of the designated team -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Pins

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Each live and reference bit read by the identity loop has a representable address. -/
structure IdentityFits (L : Layout) (w : ℕ) : Prop where
  /-- The processor layout permits division by the literal width. -/
  literal : 0 < L.literal
  /-- The flattened physical pin address fits. -/
  live : ∀ i < L.width, livePinAddress L.teams L.literal L.link i < 2^w
  /-- The advised reference array address fits. -/
  reference : ∀ i < L.width, L.starbase+i < 2^w

/-- Equality of the physical live and advised reference words at one genuine position. -/
def pinMatch (L : Layout) (m : Memory w) (i : ℕ) : Prop :=
  m (livePinAddress L.teams L.literal L.link i) = m (L.starbase+i)

private theorem identityLoop_runs (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width)
    (matched : ∀ i, x ≤ i → i < L.width → pinMatch L m i) :
    ∃ es t, Runs pub macros (.whileLt 6 8 identityPinStep) s m es t m ∧
      traceCost es ≤ 1+k*(1+identityPinStep.slots) ∧ Ready L L.width t := by
  induction k generalizing x s with
  | zero =>
    have he : x = L.width := by simpa using remaining
    have eq : s 6 = s 8 := Fin.ext (ready.cursor.trans (he.trans ready.width.symm))
    exact ⟨_,s,.whileDone (by simp [eq]),by change 1 ≤ 1+0*(1+identityPinStep.slots); simp, he ▸ ready⟩
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    obtain ⟨es,t,step,cost,post⟩ := identityPinStep_run L x pub macros m s ready fit.literal
      (fit.live x hx) (fit.reference x hx) (by omega) (matched x le_rfl hx)
    obtain ⟨fs,u,loop,time,finish⟩ := ih (x+1) t post (by omega)
      (fun i hi hj ↦ matched i (by omega) hj)
    refine ⟨_,u,.whileStep guard step loop,?_,finish⟩
    change 1 + traceCost (es++fs) ≤ _
    rw [Transmission.cost_append, Nat.succ_mul]
    omega

private theorem identityLoop_sound (L : Layout) (fit : IdentityFits L w) (pub : Arg → Word w)
    (macros : TeamOpcode.Macros w 8) (m : Memory w) (k x : ℕ) (s : Bank w)
    (ready : Ready L x s) (remaining : x+k = L.width) {es t mt}
    (r : Runs pub macros (.whileLt 6 8 identityPinStep) s m es t mt) :
    ∀ i, x ≤ i → i < L.width → pinMatch L m i := by
  induction k generalizing x s es with
  | zero => omega
  | succ k ih =>
    have hx : x < L.width := by omega
    have guard : s 6 < s 8 := by
      change readings s 6 < readings s 8
      rwa [ready.cursor,ready.width]
    have hw : L.width < 2^w := ready.width ▸ (s 8).isLt
    cases r with
    | atom h => cases h
    | whileDone h => contradiction
    | whileStep _ step loop =>
      obtain ⟨here, rfl, post, _⟩ := identityPinStep_sound L x pub macros m s ready fit.literal
        (fit.live x hx) (fit.reference x hx) (by omega) step
      intro i hi hj
      rcases eq_or_lt_of_le hi with he | ht
      · exact he ▸ here
      · exact ih (x+1) _ post (by omega) loop i ht hj

/-- The designated team must match its actual pin with the advised pin at every genuine
position. The remaining teams skip this comparison. -/
def IdentityMatches (L : Layout) (m : Memory w) : Prop :=
  L.team = 0 → ∀ i < L.width, pinMatch L m i

/-- Matching inputs return within the fixed setup cost and one bounded native step per bit. -/
theorem checkIdentityPins_run (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) (matched : IdentityMatches L m) :
    ∃ es t, Runs pub macros checkIdentityPins s m es t m ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  obtain ⟨fs, a, setup, bound, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  by_cases h0 : L.team = 0
  · obtain ⟨gs,t,loop,cost,_⟩ := identityLoop_runs L (fit h0) pub macros m L.width 0 a ready
      (Nat.zero_add _) (fun i _ hi ↦ matched h0 i hi)
    refine ⟨_,t,.seq setup (.ifEq (by rw [ite_eq_left (test.mpr h0)]; exact loop)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + (1 + traceCost gs) ≤ _
    omega
  · refine ⟨_,a,.seq setup (.ifEq (by rw [ite_eq_right (test.not.mpr h0)]; exact Runs.localStep _ rfl rfl)), ?_⟩
    rw [Transmission.cost_append]
    change traceCost fs + 2 ≤ _
    omega

/-- Exact normal-return condition for the full native pin check, including its frame
initialization and its branch on the team number. -/
theorem checkIdentityPins_iff (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) :
    (∃ es t mt, Runs pub macros checkIdentityPins s m es t mt) ↔ IdentityMatches L m := by
  obtain ⟨es, a, setup, _, ready⟩ := pinSetup_run L pub macros m s frame hframe ht hs hc
  have test : a 0 = a 2 ↔ L.team = 0 := by
    rw [Fin.ext_iff]
    exact ready.team ▸ ready.zero ▸ Iff.rfl
  constructor
  · rintro ⟨gs,t,mt,r⟩ ht0
    have eq := test.mpr ht0
    unfold checkIdentityPins at r
    cases r with
    | atom h => cases h
    | seq initRun branch =>
      obtain ⟨_, rfl, rfl⟩ := setup.unique_of_deterministic (by decide) initRun
      cases branch with
      | atom h => cases h
      | ifEq tail =>
        rw [ite_eq_left eq] at tail
        exact fun i hi ↦ identityLoop_sound L (fit ht0) pub macros m L.width 0 a ready
          (Nat.zero_add _) tail i (Nat.zero_le _) hi
  · intro matched
    obtain ⟨fs,u,run,_⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
    exact ⟨fs,u,m,run⟩

/-- On every returning native check the original memory is intact, the trace has no
private choices and the charged ticks are linear in the genuine width. -/
theorem checkIdentityPins_effects (L : Layout) (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (m : Memory w) (s : Bank w) (frame : Frame L (readings pub) (readings m))
    (hframe : readings pub 0 + 24 < 2^w) (ht : 0 < L.teams) (hs : L.stride < 2^w)
    (hc : L.count < 2^w) (fit : L.team = 0 → IdentityFits L w) {es t mt}
    (r : Runs pub macros checkIdentityPins s m es t mt) :
    mt = m ∧ es.flatMap TeamRAM.Event.choices = [] ∧
      traceCost es ≤ pinSetup.slots + 2 + L.width*(1+identityPinStep.slots) := by
  have matched := (checkIdentityPins_iff L pub macros m s frame hframe ht hs hc fit).mp ⟨_,_,_,r⟩
  obtain ⟨gs,u,rr,bound⟩ := checkIdentityPins_run L pub macros m s frame hframe ht hs hc fit matched
  obtain ⟨rfl,_,rfl⟩ := rr.unique_of_deterministic (by decide) r
  exact ⟨rfl,noChoices r (by decide),bound⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.TransmissionReadPreservation

/-! # Read-only memory across a physical transmission range

Only an endpoint locally selected for writing needs an address-fit or disjointness
bound. A sending team performs no writes, even to its nominal destination addresses.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA.Transmission

open VPVNP.BurstRAM

variable {w : ℕ}

/-- Registers whose destination intervals a team actually writes in the selected role. -/
def Role.destinations : Role → List Reg
  | .sharedHere => [13,14]
  | .receiveA => [13]
  | .dataHere | .receiveB => [14]
  | .sendData => []

private theorem dest_ne_cursor {mode : Role} {d : Reg} (h : d ∈ mode.destinations) : d ≠ 16 := by
  intro he
  subst d
  cases mode <;> revert h <;> decide

/-- A single transmission update preserves every word outside its actual physical writes. -/
theorem Role.output_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (b : Bool) (a : ℕ)
    (outside : ∀ d ∈ mode.destinations, a ≠ (s d + s 16).val) :
    mode.output pub s m b a = m a := by
  cases mode with
  | sharedHere =>
    rw [Role.output,write,Function.update_of_ne (outside 14 (by decide)),
      write,Function.update_of_ne (outside 13 (by decide))]
  | dataHere | receiveB =>
    exact Function.update_of_ne (outside 14 (by decide)) ..
  | receiveA =>
    exact Function.update_of_ne (outside 13 (by decide)) ..
  | sendData => rfl

/-- A prefix of an addressed range leaves every word outside the selected destination
intervals unchanged. The endpoint sums may equal the word capacity at the exclusive end. -/
theorem rangeMemory_eq_of_outside (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k a : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (outside : ∀ d ∈ mode.destinations, a < (s d).val ∨ (s d).val+k ≤ a) :
    rangeMemory mode pub s m bits k a = m a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [rangeMemory,Role.output_eq_of_outside]
    · exact ih (fun d hd ↦ by have := fit d hd; omega)
        (fun d hd ↦ by have := outside d hd; omega)
    · intro d hd
      have hb := fit d hd
      have hk : k < 2^w := by omega
      have hs : (s d).val+k < 2^w := by omega
      rw [Function.update_of_ne (dest_ne_cursor hd),Function.update_self,
        Fin.val_add,Fin.val_ofNat,Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt hs]
      have := outside d hd
      omega

/-- A protected consecutive array is unchanged after the range. This applies equally
to frame words, prefix tables, offset tables, source literals, and the two pin arrays. -/
theorem rangeMemory_segment (mode : Role) (pub : Arg → Word w) (s : Bank w)
    (m : Memory w) (bits : ℕ → Bool) (k base len : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations, base+len ≤ (s d).val ∨ (s d).val+k ≤ base) :
    ∀ i < len, rangeMemory mode pub s m bits k (base+i) = m (base+i) := by
  intro i hi
  apply rangeMemory_eq_of_outside _ _ _ _ _ _ _ fit
  intro d hd
  have := disjoint d hd
  omega

end RoutingISA.Transmission

namespace RoutingISA.Pins

open VPVNP.BurstRAM Transmission

variable {w : ℕ} {L : Layout}

/-- All original processor literal, exterior, and pin words survive every partial range
whose local destination intervals lie above the actual initialized header. -/
theorem ProcessorFields.ContainsInput.rangeMemory {r : ProcessorFields L} {m : Memory w}
    (h : r.ContainsInput m) (mode : Role) (pub : Arg → Word w) (s : Bank w) (bits : ℕ → Bool)
    (k : ℕ) (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (above : ∀ d ∈ mode.destinations, r.header.length ≤ (s d).val) :
    r.ContainsInput (Transmission.rangeMemory mode pub s m bits k) := by
  intro a ha
  rw [rangeMemory_eq_of_outside mode pub s m bits k a fit
    (fun d hd ↦ Or.inl (ha.trans_le (above d hd)))]
  exact h a ha

/-- Protecting the 25 consecutive public descriptor words preserves the pin layout read
from the real memory, for every prefix of the selected transmission interval. -/
theorem Frame.rangeMemory {pub : Arg → Word w} {m : Memory w} (h : Frame L (readings pub) (readings m))
    (mode : Role) (s : Bank w) (bits : ℕ → Bool) (k : ℕ)
    (fit : ∀ d ∈ mode.destinations, (s d).val+k ≤ 2^w)
    (disjoint : ∀ d ∈ mode.destinations,
      (pub 0).val+25 ≤ (s d).val ∨ (s d).val+k ≤ (pub 0).val) :
    Frame L (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) := by
  have fields (i : ℕ) (hi : i < 25) :
      frameField (readings pub) (readings (Transmission.rangeMemory mode pub s m bits k)) i =
        frameField (readings pub) (readings m) i :=
    congrArg Fin.val (rangeMemory_segment mode pub s m bits k (pub 0).val 25 fit disjoint i hi)
  exact ⟨(fields 0 (by decide)).trans h.team, (fields 1 (by decide)).trans h.teams,
    (fields 2 (by decide)).trans h.processors, (fields 3 (by decide)).trans h.literal,
    (fields 4 (by decide)).trans h.link, (fields 21 (by decide)).trans h.ibase,
    (fields 22 (by decide)).trans h.hbase, (fields 23 (by decide)).trans h.width,
    (fields 24 (by decide)).trans h.starbase⟩

end RoutingISA.Pins

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.ResidueAdviceBudget

/-! # Uniform gate bound for the actual arithmetic-branch advice equations

Numbering the table coordinates and clearing its deformation parameter leaves a
degree-five bound, uniform in the advice field and the selected affine chart.
-/

namespace OAI
namespace Computability
namespace BorderVNP

namespace Branch

open VPVNP ParseTable

/-- A concrete common majorant for every arithmetic-branch advice equation. -/
theorem adviceGateBudget_le {v k s M : ℕ} (hv : v ≤ M) (hk : k ≤ M) (hs : s ≤ M) :
    adviceGateBudget v k s ≤ 64 * (M+1)^5 := by
  have hcount : parameterCount v k s ≤ (v+s+1)*v + (k+1)^2*(v+s+1)^3 := by
    simpa only [parameterCount, Fintype.card_fin] using parameter_count_le (Fin v) k s
  unfold adviceGateBudget tableGateBudget
  calc
    _ ≤ (k+1)*(v+s+1)*(2*v+3*((k+1)*(v+s+1)*(v+s+1))) +
        2*((v+s+1)*v + (k+1)^2*(v+s+1)^3 + 1) + 7 := by gcongr
    _ ≤ (M+1)*(M+M+1)*(2*M+3*((M+1)*(M+M+1)*(M+M+1))) +
        2*((M+M+1)*M + (M+1)^2*(M+M+1)^3 + 1) + 7 := by gcongr
    _ ≤ _ := by ring_nf; omega

/-- Polynomial coordinate, degree and circuit-size parameters give polynomial advice
gate counts, with the same exponent five in their common majorant. -/
theorem polynomiallyBounded_adviceGateBudget {v k s : ℕ → ℕ}
    (hv : PolynomiallyBounded v) (hk : PolynomiallyBounded k) (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => adviceGateBudget (v n) (k n) (s n)) := by
  let h := ((hv.add hk).add hs).add (.const 1)
  apply ((PolynomiallyBounded.const 64).mul (h.pow 5)).of_le
  intro n
  exact adviceGateBudget_le (M := v n+k n+s n) (by omega) (by omega) (by omega)

end Branch

end BorderVNP
end Computability
end OAI

end

section
-- Source: OAI.Computability.BorderVNP.RoutingISATableIntervalPass

/-! # Linear-time native compilation of every transmission interval -/

namespace OAI
namespace Computability
namespace BorderVNP

namespace RoutingISA

open VPVNP.BurstRAM VPVNP.BurstRAM.PrivateRAM

/-- Clearing just the square table establishes the initial width and ordinal invariant. -/
theorem intervalImage_cleared (l : TableLayout) (row : ℕ → TableRow) (m : ℕ → ℕ) :
    l.IntervalImage row m 0 (zeroPrefix l.widths (l.teams^2) m) := by
  constructor
  · intro k hk
    simp [zeroPrefix, TableLayout.pairWidth, hk]
  · intro i hi
    omega
  · intro x hx _
    change ¬ (l.widths ≤ x ∧ x < l.widths+l.teams^2) at hx
    simp [zeroPrefix, hx]

/-- The fixed interval pass visits one whole seven-word descriptor per iteration.
The terminal square table and every interval ordinal are certified against the mathematical
prefix counts, including records with zero width and co-located endpoints. -/
theorem run_intervalPass {w : ℕ} (pub : Arg → Word w) (macros : TeamOpcode.Macros w 8)
    (l : TableLayout) (row : ℕ → TableRow) (al : l.Allocated w) (fit : l.RowsFit w row)
    (before : ℕ → ℕ) (initial : l.recordsMatch row before)
    (s : Bank w) (m : Memory w) (ready : l.ready (.ofWords s m))
    (start : l.IntervalImage row before 0 (readings m)) :
    BoundedRun pub macros intervalPass s m (l.count*(tabulateInterval.slots+1)+2)
      (fun z => l.ready z ∧ l.IntervalImage row before l.count z.mem) := by
  let P (i : ℕ) (z : NatState) := l.ready z ∧ z.reg 13 = i ∧ l.IntervalImage row before i z.mem
  have regs (i : ℕ) (z : NatState) (h : P i z) : z.reg 13 = i ∧ z.reg 7 = l.count :=
    ⟨h.2.1, h.1 7 (by decide)⟩
  have step (i : ℕ) (hi : i < l.count) (u : Bank w) (mu : Memory w)
      (h : P i (.ofWords u mu)) : BoundedRun pub macros tabulateInterval u mu tabulateInterval.slots (P (i+1)) :=
    (run_tabulateInterval pub macros l row al fit before initial i hi u mu h.1 h.2.1 h.2.2).mono le_rfl
      (fun _ hz => ⟨hz.1,hz.2.1,hz.2.2 ▸ h.2.2.store al fit hi⟩)
  have init := (Code.copy 13 0).runFixed pub macros s m trivial
  have run := init.seq (b := .whileLt 13 7 tabulateInterval)
    (t := (l.count-0)*(tabulateInterval.slots+1)+1) (Q := P l.count)
    (fun u mu hu => run_counted_loop pub macros 13 7 tabulateInterval l.count tabulateInterval.slots
      P regs step 0 (Nat.zero_le _) u mu (by
        rw [hu]
        refine ⟨TableLayout.ready_fixed ready (c := .copy 13 0) (by decide) _, ?_, start⟩
        simp [Code.fixedEval,Code.evalNat, show (NatState.ofWords s m).reg 0 = 0 from ready 0 (by decide)]))
  exact run.mono (by change 1+((l.count-0)*(tabulateInterval.slots+1)+1) ≤ _; rw [Nat.sub_zero]; omega)
    fun _ h => ⟨h.1,h.2.2⟩

end RoutingISA

end BorderVNP
end Computability
end OAI

end
